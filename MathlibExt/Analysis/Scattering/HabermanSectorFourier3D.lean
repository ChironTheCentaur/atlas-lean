/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemma33Strichartz3D
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.LpSpace
public import MathlibExt.Analysis.Scattering.HabermanLemma41Bilinear3D
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Haberman's sector bound, rung SP1: Fourier-support separation for triple products

`integral_fourierInv_triple_eq_zero`: if `a η ≠ 0` and `b ζ ≠ 0` force `H (ζ − η) = 0`, then
`∫ 𝓕⁻H · 𝓕⁻a · conj 𝓕⁻b = 0`. Route: `𝓕⁻H · 𝓕⁻a = 𝓕⁻(H ⋆ a)`, `H ⋆ a ∈ L¹ ∩ L^∞ ⊂ L²`, Parseval
for integrable `L²` functions (`integral_conj_fourier_mul`, via the `L²` Fourier isometry), and
`H ⋆ a` vanishes on the support of `b`.

SP2 `eLpNorm_fourierInv_six_le`: `‖𝓕⁻ g‖₆ ≤ vol(E)^{1/3} ‖𝓕⁻ g‖₂` for `g ∈ L¹ ∩ L²`
vanishing off `E` (`‖𝓕⁻ g‖_∞ ≤ ‖g‖₁ ≤ vol(E)^{1/2} ‖g‖₂`, then `‖·‖₆⁶ ≤ ‖·‖_∞⁴ ‖·‖₂²`).
SP3 `volume_habCube_inter_le`: a cube of side `ℓ` in frame coordinates meets `{habMod ≤ μ}` in
volume `≤ 48 ℓ (μ/2π)²` (no curvature condition).

Plan: `haberman-mag-stab-3d/ms2/sector/HANDOFF_SECTOR.md`.
-/

@[expose] public noncomputable section
open MeasureTheory FourierTransform
open scoped ENNReal ComplexConjugate

namespace MathlibExt.Analysis.Scattering.HabermanSectorFourier3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- An integrable function bounded by `K` is in `L²`. -/
theorem memLp_two_of_integrable_bdd {c : R3 → ℂ} (hc : Integrable c) {K : ℝ}
    (hK : ∀ x, ‖c x‖ ≤ K) : MemLp c 2 := by
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
  refine (hc.norm.const_mul K).mono' (hc.aestronglyMeasurable.norm.pow 2) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  have h0 := norm_nonneg (c x)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right (hK x) h0

/-- **Parseval** for integrable `L²` functions: `∫ conj (𝓕 f) · 𝓕 g = ∫ conj f · g`. -/
theorem integral_conj_fourier_mul {f g : R3 → ℂ} (hf : Integrable f) (hf2 : MemLp f 2)
    (hg : Integrable g) (hg2 : MemLp g 2) :
    ∫ x, conj (𝓕 f x) * 𝓕 g x = ∫ x, conj (f x) * g x := by
  have key := Lp.inner_fourier_eq (hf2.toLp f) (hg2.toLp g)
  rw [L2.inner_def, L2.inner_def] at key
  have e1 := fourier_ae_eq_toLp_fourier hf hf2
  have e2 := fourier_ae_eq_toLp_fourier hg hg2
  calc ∫ x, conj (𝓕 f x) * 𝓕 g x
      = ∫ x, inner ℂ ((𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure R3)) x)
          ((𝓕 (hg2.toLp g) : Lp ℂ 2 (volume : Measure R3)) x) := by
        refine integral_congr_ae ?_
        filter_upwards [e1, e2] with x h1 h2
        rw [← h1, ← h2]; simp [mul_comm]
    _ = ∫ x, inner ℂ ((hf2.toLp f) x) ((hg2.toLp g) x) := key
    _ = ∫ x, conj (f x) * g x := by
        refine integral_congr_ae ?_
        filter_upwards [hf2.coeFn_toLp, hg2.coeFn_toLp] with x h1 h2
        rw [h1, h2]; simp [mul_comm]

/-- **SP1: Fourier-support separation.** If `a η ≠ 0` and `b ζ ≠ 0` force `H (ζ − η) = 0`, then
`∫ 𝓕⁻H · 𝓕⁻a · conj 𝓕⁻b = 0` (`H, a` integrable, `a` bounded, `b` integrable and `L²`). -/
theorem integral_fourierInv_triple_eq_zero {H a b : R3 → ℂ} (hH : Integrable H)
    (ha : Integrable a) {K : ℝ} (haK : ∀ ξ, ‖a ξ‖ ≤ K) (hb : Integrable b) (hb2 : MemLp b 2)
    (hsep : ∀ η ζ, a η ≠ 0 → b ζ ≠ 0 → H (ζ - η) = 0) :
    ∫ x, 𝓕⁻ H x * 𝓕⁻ a x * conj (𝓕⁻ b x) = 0 := by
  set c : R3 → ℂ := convolution H a (ContinuousLinearMap.mul ℂ ℂ) volume with hcdef
  have hc : Integrable c := hH.integrable_convolution _ ha
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (haK 0)
  have hcK : ∀ ζ, ‖c ζ‖ ≤ (∫ t, ‖H t‖) * K := by
    intro ζ
    calc ‖c ζ‖ = ‖∫ t, H t * a (ζ - t)‖ := rfl
      _ ≤ ∫ t, ‖H t * a (ζ - t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, ‖H t‖ * K := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (hH.norm.mul_const K) (Filter.Eventually.of_forall fun t => ?_)
          simp only [norm_mul]; exact mul_le_mul_of_nonneg_left (haK _) (norm_nonneg _)
      _ = (∫ t, ‖H t‖) * K := integral_mul_const _ _
  have hc2 : MemLp c 2 := memLp_two_of_integrable_bdd hc hcK
  -- the product of the inverse transforms is the inverse transform of the convolution
  have hprod : ∀ x, 𝓕⁻ H x * 𝓕⁻ a x = 𝓕 c (-x) := by
    intro x
    rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
    exact (Real.fourier_mul_convolution_eq hH ha (-x)).symm
  -- the convolution vanishes on the support of `b`
  have hcb : ∀ ζ, conj (b ζ) * c ζ = 0 := by
    intro ζ
    by_cases hbz : b ζ = 0
    · simp [hbz]
    · have : c ζ = 0 := by
        change ∫ t, H t * a (ζ - t) = 0
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => ?_)
        by_cases hat : a (ζ - t) = 0
        · simp [hat]
        · have := hsep (ζ - t) ζ hat hbz
          simp only [sub_sub_cancel] at this
          simp [this]
      simp [this]
  calc ∫ x, 𝓕⁻ H x * 𝓕⁻ a x * conj (𝓕⁻ b x)
      = ∫ x, conj (𝓕 b (-x)) * 𝓕 c (-x) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        beta_reduce; rw [hprod x, Real.fourierInv_eq_fourier_neg b x]; ring
    _ = ∫ x, conj (𝓕 b x) * 𝓕 c x := integral_neg_eq_self (fun x => conj (𝓕 b x) * 𝓕 c x) volume
    _ = ∫ x, conj (b x) * c x := integral_conj_fourier_mul hb hb2 hc hc2
    _ = 0 := by simp [hcb]

/-- `∫ ‖g‖ ≤ vol(E)^{1/2} ‖g‖₂` for `g` vanishing off `E`. -/
theorem lintegral_enorm_le_volume_mul {g : R3 → ℂ} {E : Set R3} (hE : MeasurableSet E)
    (hg : AEStronglyMeasurable g volume) (hgE : ∀ ξ, ξ ∉ E → g ξ = 0) :
    ∫⁻ ξ, ‖g ξ‖ₑ ≤ volume E ^ (1 / 2 : ℝ) * eLpNorm g 2 volume := by
  have hind : ∀ ξ, ‖g ξ‖ₑ = E.indicator 1 ξ * ‖g ξ‖ₑ := by
    intro ξ
    by_cases h : ξ ∈ E
    · simp [h]
    · simp [h, hgE ξ h]
  rw [show (fun ξ => ‖g ξ‖ₑ) = fun ξ => E.indicator 1 ξ * ‖g ξ‖ₑ from funext hind]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    ((measurable_one.indicator hE).aemeasurable) hg.eNorm
  refine hH.trans (le_of_eq ?_)
  congr 1
  · congr 1
    rw [← lintegral_indicator_one hE]
    congr 1; funext ξ
    by_cases h : ξ ∈ E <;> simp [h]
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg]
    norm_num

/-- **SP2, volume Bernstein**: if `g ∈ L¹ ∩ L²` vanishes off `E`, then
`‖𝓕⁻ g‖₆ ≤ vol(E)^{1/3} ‖𝓕⁻ g‖₂`. -/
theorem eLpNorm_fourierInv_six_le {g : R3 → ℂ} {E : Set R3} (hE : MeasurableSet E)
    (hg : Integrable g) (hg2 : MemLp g 2) (hgE : ∀ ξ, ξ ∉ E → g ξ = 0) :
    eLpNorm (𝓕⁻ g) 6 volume ≤ volume E ^ (1 / 3 : ℝ) * eLpNorm (𝓕⁻ g) 2 volume := by
  set φ := 𝓕⁻ g
  set V := volume E
  set N := eLpNorm φ 2 volume
  have hφc : Continuous φ := by
    have : φ = fun x => 𝓕 g (-x) := funext fun x => Real.fourierInv_eq_fourier_neg g x
    rw [this]
    exact (continuous_fourier_of_integrable hg).comp continuous_neg
  have hφm : AEStronglyMeasurable φ volume := hφc.aestronglyMeasurable
  have hsup : ∀ x, ‖φ x‖ₑ ≤ V ^ (1 / 2 : ℝ) * N := by
    intro x
    have h1 : ‖φ x‖ₑ ≤ ∫⁻ ξ, ‖g ξ‖ₑ := by
      rw [show φ x = 𝓕 g (-x) from Real.fourierInv_eq_fourier_neg g x]
      rw [← ofReal_norm, ← ofReal_integral_norm_eq_lintegral_eNorm hg]
      exact ENNReal.ofReal_le_ofReal (Real.norm_fourier_le_integral_norm g _)
    refine h1.trans ((lintegral_enorm_le_volume_mul hE hg.aestronglyMeasurable hgE).trans ?_)
    rw [show N = eLpNorm g 2 volume from eLpNorm_fourierInv_two_eq hg hg2]
  have h6 : eLpNorm φ 6 volume ^ 6 ≤ V ^ 2 * (N ^ 2) ^ 3 := by
    rw [eLpNorm_six_pow hφm]
    calc ∫⁻ x, ‖φ x‖ₑ ^ 6 ≤ ∫⁻ x, (V ^ (1 / 2 : ℝ) * N) ^ 4 * ‖φ x‖ₑ ^ 2 := by
          refine lintegral_mono fun x => ?_
          calc ‖φ x‖ₑ ^ 6 = ‖φ x‖ₑ ^ 4 * ‖φ x‖ₑ ^ 2 := by ring
            _ ≤ (V ^ (1 / 2 : ℝ) * N) ^ 4 * ‖φ x‖ₑ ^ 2 := by gcongr; exact hsup x
      _ = (V ^ (1 / 2 : ℝ) * N) ^ 4 * N ^ 2 := by
          rw [lintegral_const_mul _ ((hφc.measurable.eNorm).pow_const 2), ← eLpNorm_two_pow hφm]
      _ = V ^ 2 * (N ^ 2) ^ 3 := by
          have hV : (V ^ (1 / 2 : ℝ)) ^ 4 = V ^ 2 := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
          rw [mul_pow, hV]; ring
  have := le_of_pow_six_le h6
  have hB : (V ^ 2) ^ (1 / 6 : ℝ) = V ^ (1 / 3 : ℝ) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hX : (N ^ 2) ^ (1 / 2 : ℝ) = N := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rwa [hB, hX] at this

section Cubes
open Set Real

/-- An orthonormal frame basis with first vector `e₁`. -/
def habFrameBasis (F : HabFrame) : OrthonormalBasis (Fin 3) ℝ R3 :=
  (exists_basis_0 F.norm_e1).choose

theorem habFrameBasis_zero (F : HabFrame) : habFrameBasis F 0 = F.e1 :=
  (exists_basis_0 F.norm_e1).choose_spec

/-- Frame coordinates of `ξ − (τ/2π) e₂`. -/
def cubeCoord (τ : ℝ) (F : HabFrame) (ξ : R3) : Fin 3 → ℝ :=
  coordEquiv (habFrameBasis F) (ξ - (τ / (2 * π)) • F.e2)

/-- The index of the cube of side `ℓ` containing `ξ`. -/
def cubeIdx (τ : ℝ) (F : HabFrame) (ℓ : ℝ) (ξ : R3) : Fin 3 → ℤ :=
  fun i => ⌊cubeCoord τ F ξ i / ℓ⌋

/-- The cube of side `ℓ` with index `c`. -/
def habCube (τ : ℝ) (F : HabFrame) (ℓ : ℝ) (c : Fin 3 → ℤ) : Set R3 :=
  {ξ | cubeIdx τ F ℓ ξ = c}

theorem mem_Ann3_cubeCoord {τ μ : ℝ} (hμ : 0 < μ) (h8 : 8 * μ ≤ τ) (F : HabFrame) {ξ : R3}
    (h : habMod τ F (freq ξ) ≤ μ) :
    cubeCoord τ F ξ ∈ Ann3 (τ / (2 * π)) (μ / (2 * π)) := by
  have hm := sub_mem_habCyl0_of_habMod_le h8 hμ F h
  rw [freq_sub_smul] at hm
  have hm' := mem_habCyl0_of_smul (by positivity : (0 : ℝ) < 2 * π) hm
  exact (mem_habCyl0_iff (habFrameBasis F) (habFrameBasis_zero F) _).1 hm'

theorem cubeCoord_mem_Ico {τ ℓ : ℝ} (hℓ : 0 < ℓ) (F : HabFrame) {c : Fin 3 → ℤ} {ξ : R3}
    (h : ξ ∈ habCube τ F ℓ c) (i : Fin 3) :
    cubeCoord τ F ξ i ∈ Ico ((c i : ℝ) * ℓ) ((c i + 1 : ℝ) * ℓ) := by
  have hi : ⌊cubeCoord τ F ξ i / ℓ⌋ = c i := congrFun h i
  have h1 := Int.floor_le (cubeCoord τ F ξ i / ℓ)
  have h2 := Int.lt_floor_add_one (cubeCoord τ F ξ i / ℓ)
  rw [hi] at h1 h2
  constructor
  · rwa [le_div_iff₀ hℓ] at h1
  · rwa [div_lt_iff₀ hℓ] at h2

theorem measurable_cubeCoord (τ : ℝ) (F : HabFrame) : Measurable (cubeCoord τ F) :=
  (coordEquiv (habFrameBasis F)).measurable.comp (measurable_id.sub_const _)

theorem measurable_cubeIdx (τ : ℝ) (F : HabFrame) (ℓ : ℝ) : Measurable (cubeIdx τ F ℓ) :=
  Measurable.of_eval fun i =>
    (Int.measurable_floor (R := ℝ)).comp
      (((measurable_pi_apply i).comp (measurable_cubeCoord τ F)).div_const ℓ)

theorem measurableSet_habCube (τ : ℝ) (F : HabFrame) (ℓ : ℝ) (c : Fin 3 → ℤ) :
    MeasurableSet (habCube τ F ℓ c) :=
  measurable_cubeIdx τ F ℓ (measurableSet_singleton c)

/-- **SP3: shell ∩ cube.** `vol(Q_c ∩ {habMod ≤ μ}) ≤ 48 ℓ (μ/2π)²`. -/
theorem volume_habCube_inter_le {τ μ ℓ : ℝ} (hμ : 0 < μ) (h8 : 8 * μ ≤ τ) (hℓ : 0 < ℓ)
    (F : HabFrame) (c : Fin 3 → ℤ) :
    volume (habCube τ F ℓ c ∩ {ξ | habMod τ F (freq ξ) ≤ μ}) ≤
      ENNReal.ofReal (48 * ℓ * (μ / (2 * π)) ^ 2) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set a := τ / (2 * π)
  set δ := μ / (2 * π)
  have hδ : 0 < δ := by positivity
  have haδ : 8 * δ ≤ a := by
    simp only [a, δ]; rw [mul_div_assoc']; exact div_le_div_of_nonneg_right h8 h2π.le
  set I : Fin 3 → Set ℝ := fun i => Icc ((c i : ℝ) * ℓ) ((c i + 1 : ℝ) * ℓ)
  set Φ : ℝ → ℝ → ℝ≥0∞ := fun y z => (I 1).indicator 1 y * (I 2).indicator 1 z
  set Ψ : (Fin 3 → ℝ) → ℝ≥0∞ := fun y => (Ann3 a δ).indicator 1 y * Φ (y 1) (y 2)
  have hpt : ∀ ξ, (habCube τ F ℓ c ∩ {ξ | habMod τ F (freq ξ) ≤ μ}).indicator 1 ξ ≤
      Ψ (cubeCoord τ F ξ) := by
    intro ξ
    by_cases h : ξ ∈ habCube τ F ℓ c ∩ {ξ | habMod τ F (freq ξ) ≤ μ}
    · have hA : cubeCoord τ F ξ ∈ Ann3 a δ := mem_Ann3_cubeCoord hμ h8 F h.2
      have h1 := cubeCoord_mem_Ico hℓ F h.1 1
      have h2 := cubeCoord_mem_Ico hℓ F h.1 2
      simp [Ψ, Φ, I, indicator_of_mem h, indicator_of_mem hA,
        indicator_of_mem (Ico_subset_Icc_self h1),
        indicator_of_mem (Ico_subset_Icc_self h2)]
    · simp [indicator_of_notMem h]
  have hIm : ∀ i, MeasurableSet (I i) := fun i => measurableSet_Icc
  have hΦm : Measurable (Function.uncurry Φ) :=
    ((measurable_one.indicator (hIm 1)).comp measurable_fst).mul
      ((measurable_one.indicator (hIm 2)).comp measurable_snd)
  have hvol : ∀ i, ∫⁻ y in Icc (-(4 * a / 5)) (4 * a / 5), (I i).indicator 1 y ≤
      ENNReal.ofReal ℓ := by
    intro i
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_indicator_one (hIm i), Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal; linarith
  have key := lintegral_Ann3_le (Φ := Φ) hδ haδ hΦm (measurable_one.indicator (hIm 1))
    (measurable_one.indicator (hIm 2))
    (fun y z => mul_le_of_le_one_right' (by unfold Set.indicator; split_ifs <;> simp))
    (fun y z => mul_le_of_le_one_left' (by unfold Set.indicator; split_ifs <;> simp))
  calc volume (habCube τ F ℓ c ∩ {ξ | habMod τ F (freq ξ) ≤ μ})
      = ∫⁻ ξ, (habCube τ F ℓ c ∩ {ξ | habMod τ F (freq ξ) ≤ μ}).indicator 1 ξ := by
        rw [lintegral_indicator_one ((measurableSet_habCube τ F ℓ c).inter
          (measurableSet_le (continuous_habMod τ F).measurable measurable_const))]
    _ ≤ ∫⁻ ξ, Ψ (cubeCoord τ F ξ) := lintegral_mono hpt
    _ = ∫⁻ y, Ψ y := by
        simp only [cubeCoord]
        rw [lintegral_sub_right_eq_self (fun k => Ψ (coordEquiv (habFrameBasis F) k)),
          lintegral_comp_coordEquiv]
    _ ≤ _ := key
    _ ≤ ENNReal.ofReal (2 * δ) * ENNReal.ofReal ℓ * ENNReal.ofReal (12 * δ) +
          ENNReal.ofReal (2 * δ) * ENNReal.ofReal ℓ * ENNReal.ofReal (12 * δ) := by
        gcongr <;> exact hvol _
    _ = ENNReal.ofReal (48 * ℓ * δ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end Cubes

end MathlibExt.Analysis.Scattering.HabermanSectorFourier3D

