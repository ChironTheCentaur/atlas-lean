/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
public import MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D

/-!
# #1542's factorized operator as a bounded symmetric operator on `L²(ℝ³)` (BR-11b-6)

#1542 (`VariableCoeffFactorizedL2ToH1_3D`) bounds the factorized remainder
`T u = Σ_k c_k · genOp(W_k, D)(u)` and its formal adjoint `T* u = Σ_k genOp(W_k, D)(c_k u)` weakly,
against Schwartz test functions. #1548 (`WeakDerivToFourierH1_3D`) needs a bounded symmetric
operator on `L²`. This file builds it.

* `lineL2`: each line operator `genOp(W, D)` is a Fourier multiplier with the real part of its
  symbol, so it is a bounded operator on `L²` (`inner_lineL2`, by Parseval, with #1542's
  `fourier_genOp'`, when the symbol is real);
* `TL2`, `TadjL2`, `RL2 = (TL2 + TadjL2) / 2`: the family on `L²`, with `⟨T a, b⟩ = ⟨a, T* b⟩`
  (`inner_TL2`) and `‖T u‖, ‖T* u‖ ≤ Σ_k B_k ‖W_k‖₁ ‖u‖` (`norm_TL2_le`, `norm_TadjL2_le`);
* `inner_TL2_schwartz`, `inner_TadjL2_schwartz`: on Schwartz functions they are #1542's
  integral forms;
* for #1542's anisotropic family (`AnisoAdm`): `factL2`, `factAdjL2`, `factSymL2`, with
  `inner_factL2` / `inner_factAdjL2` identifying them with `factOp` and `AnisoAdm.factAdj`,
  symmetry `inner_factSymL2`, the bound `norm_factSymL2_le`, and the weak bound
  `weak_factSymL2_le` from #1542's two weak bounds;
* headline `norm_inner_factSymL2_le_halfSobolev`: the symmetric part of #1542's remainder
  satisfies `|⟨R f, f⟩| ≤ ε ∫ |𝓕 f|² / √(λ + π²|ξ|²)` for Schwartz `f`, with
  `ε = √(λ C₀² + 3 C₁² / 4)`, `C₀ = Σ_k B_k ‖W_k‖₁` and `C₁ = weakConst`.

## Scope

BR-11b-6 without B-2 (the open check prices the angular expansion B-2 at 2 to 4 more sessions, so it
is not built here; `c` and `φ` are real, so #1554's complex modes need the `±(k, m)` pairing before
they feed in). Absorbing `R` needs `ε` small: the amplitude terms of `weakConst` are `O(Σ_k B_k)`,
but its gradient term `C₁ · 3π² / (2 √(λ κ_min))` is `O(1) · λ^{-1/2}`, so smallness needs small
coefficients and large `λ`. NOT done: the same for #1539's kernel operator; the pairing of
`H^{-1/2}_w` with `H¹` (BR-11g); the wiring into #1541's `LensCapCoercivity`. The result stays
conditional on the curved-minus-frozen identification (B-4 / BR-9b-2b), the model-to-cap
comparison (#1538, #1541) and the secant- versus launch-slope step (#1545). Mathematics classical
(Plancherel, Fourier multipliers); first formalization here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D

open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MeasureTheory Real SchwartzMap LineDeriv
open scoped ComplexInnerProductSpace FourierTransform ComplexConjugate

local notation "L2" => Lp (α := E3) ℂ 2
local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

variable {W : ℝ × ℝ × ℝ → ℝ} {D : ℝ → ℝ → E3}

/-- The real part of the symbol. -/
def symRe (W : ℝ × ℝ × ℝ → ℝ) (D : ℝ → ℝ → E3) (ξ : E3) : ℝ := (genSymbol W D ξ).re

/-- `∫ |W|`, the bound of the symbol. -/
def wNorm (W : ℝ × ℝ × ℝ → ℝ) : ℝ := ∫ p, ‖W p‖ ∂paramMeasure

theorem continuous_genPhase_left (p : ℝ × ℝ × ℝ) : Continuous fun ξ : E3 => genPhase D ξ p := by
  unfold genPhase
  fun_prop

theorem continuous_genSymbol (hWc : Continuous W) (hWi : Integrable W paramMeasure)
    (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2) : Continuous (genSymbol W D) := by
  unfold genSymbol
  refine continuous_of_dominated (bound := fun p => ‖W p‖) (fun ξ => ?_)
    (fun ξ => Filter.Eventually.of_forall fun p => ?_) hWi.norm
    (Filter.Eventually.of_forall fun p => ?_)
  · exact ((Complex.continuous_ofReal.comp hWc).mul
      (continuous_genPhase hDc ξ)).aestronglyMeasurable
  · rw [norm_mul, norm_genPhase, mul_one, Complex.norm_real]
  · exact continuous_const.mul (continuous_genPhase_left p)

theorem measurable_symRe (hWc : Continuous W) (hWi : Integrable W paramMeasure)
    (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2) : Measurable (symRe W D) :=
  (Complex.continuous_re.comp (continuous_genSymbol hWc hWi hDc)).measurable

theorem abs_symRe_le (ξ : E3) : |symRe W D ξ| ≤ wNorm W := by
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold genSymbol wNorm
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1; funext p
  rw [norm_mul, norm_genPhase, mul_one, Complex.norm_real]


/-- The Fourier multiplier on `L²(ℝ³)` by the real part `Re σ` of the symbol of `genOp W D`.
It equals `genOp W D` on Schwartz functions only when the symbol is real (`inner_lineL2`; for
#1542's family, `genSymbol_phi_real`); otherwise it is the symmetric part of `genOp W D`. -/
def lineL2 (hWc : Continuous W) (hWi : Integrable W paramMeasure)
    (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2) : L2 →ₗ[ℂ] L2 :=
  fmul (measurable_symRe hWc hWi hDc) abs_symRe_le

theorem fourier_toLp_ae (f : 𝓢(E3, ℂ)) :
    ((𝓕₂ (f.toLp 2) : L2) : E3 → ℂ) =ᵐ[volume] 𝓕 (f : E3 → ℂ) := by
  have e : (𝓕₂ (f.toLp 2) : L2) = (𝓕 f).toLp 2 := SchwartzMap.toLp_fourier_eq f
  rw [e]
  filter_upwards [(𝓕 f).coeFn_toLp 2 volume] with ξ hξ
  rw [hξ, SchwartzMap.fourier_coe]

/-- Fourier side of the `L²` realization. -/
theorem inner_lineL2_fourier (hWc : Continuous W) (hWi : Integrable W paramMeasure)
    (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2) (f g : 𝓢(E3, ℂ)) :
    ⟪g.toLp 2, lineL2 hWc hWi hDc (f.toLp 2)⟫ =
      ∫ ξ, conj (𝓕 (g : E3 → ℂ) ξ) * ((symRe W D ξ : ℂ) * 𝓕 (f : E3 → ℂ) ξ) := by
  rw [lineL2, fmul_apply, ← (𝓕₂).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fourier_toLp_ae g, fourier_toLp_ae f,
    mulOp_ae (measurable_symRe hWc hWi hDc) abs_symRe_le (𝓕₂ (f.toLp 2))] with ξ h1 h2 h3
  rw [h3, h1, h2]
  simp [RCLike.inner_apply, mul_comm]

/-- **The `L²` realization agrees with `genOp` against Schwartz test functions** (real symbol). -/
theorem inner_lineL2 (hWc : Continuous W) (hWi : Integrable W paramMeasure)
    (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2)
    (hreal : ∀ ξ, genSymbol W D ξ = (symRe W D ξ : ℂ)) (f g : 𝓢(E3, ℂ)) :
    ⟪g.toLp 2, lineL2 hWc hWi hDc (f.toLp 2)⟫ = ∫ x, conj (g x) * genOp W D (f : E3 → ℂ) x := by
  rw [inner_lineL2_fourier]
  have hP := integral_conj_mul_eq_fourier (integrable_genOp' hWc hWi hDc f) g
  have e1 : ∫ x, conj (g x) * genOp W D (f : E3 → ℂ) x =
      conj (∫ x, conj (genOp W D (f : E3 → ℂ) x) * g x) := by
    rw [← integral_conj]; congr 1; funext x; simp [mul_comm]
  rw [e1, hP, ← integral_conj]
  congr 1; funext ξ
  rw [fourier_genOp' hWc hWi hDc f ξ, hreal ξ]
  simp [mul_comm, mul_left_comm]


section Half
variable {LV : Type*} [NormedAddCommGroup LV] [InnerProductSpace ℂ LV]

/-- The symmetric part of a pair `T, T'` with `⟨T a, b⟩ = ⟨a, T' b⟩` is symmetric. -/
theorem inner_half_symm (T T' : LV →ₗ[ℂ] LV) (hT : ∀ a b, ⟪T a, b⟫ = ⟪a, T' b⟫)
    (a b : LV) :
    ⟪((1 / 2 : ℂ) • (T + T')) a, b⟫ = ⟪a, ((1 / 2 : ℂ) • (T + T')) b⟫ := by
  have hT' : ∀ a b, ⟪T' a, b⟫ = ⟪a, T b⟫ := fun a b => by
    rw [← inner_conj_symm, ← hT, inner_conj_symm]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, hT, hT']
  simp only [map_div₀, map_one, map_ofNat]
  ring

theorem norm_half_le (T T' : LV →ₗ[ℂ] LV) {C : ℝ} (hT : ∀ u, ‖T u‖ ≤ C * ‖u‖)
    (hT' : ∀ u, ‖T' u‖ ≤ C * ‖u‖) (u : LV) : ‖((1 / 2 : ℂ) • (T + T')) u‖ ≤ C * ‖u‖ := by
  simp only [LinearMap.smul_apply, LinearMap.add_apply, norm_smul]
  have h3 := norm_add_le (T u) (T' u)
  have e : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [e]
  linarith [hT u, hT' u]

end Half

section Family

variable {ι : Type*} (S : Finset ι) {Wk : ι → ℝ × ℝ × ℝ → ℝ} {c : ι → E3 → ℝ} {B : ι → ℝ}
  (hWc : ∀ k, Continuous (Wk k)) (hWi : ∀ k, Integrable (Wk k) paramMeasure)
  (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2) (hcm : ∀ k, Measurable (c k))
  (hB : ∀ k x, |c k x| ≤ B k)

/-- `T = Σ_k c_k K_k` on `L²`, with `K_k = lineL2`; it is #1542's `T` when every symbol is
real, and otherwise built from the symmetric parts of the line operators. -/
def TL2 : L2 →ₗ[ℂ] L2 :=
  ∑ k ∈ S, mulOp (hcm k) (hB k) ∘ₗ lineL2 (hWc k) (hWi k) hDc

/-- `T* = Σ_k K_k (c_k ·)` on `L²`, with `K_k = lineL2`; it is #1542's adjoint when every
symbol is real, and otherwise built from the symmetric parts of the line operators. -/
def TadjL2 : L2 →ₗ[ℂ] L2 :=
  ∑ k ∈ S, lineL2 (hWc k) (hWi k) hDc ∘ₗ mulOp (hcm k) (hB k)

/-- The symmetric part `R = (T + T*) / 2` (the symmetric part of #1542's remainder when every
symbol is real). -/
def RL2 : L2 →ₗ[ℂ] L2 := (1 / 2 : ℂ) • (TL2 S hWc hWi hDc hcm hB + TadjL2 S hWc hWi hDc hcm hB)

theorem inner_TL2 (a b : L2) :
    ⟪TL2 S hWc hWi hDc hcm hB a, b⟫ = ⟪a, TadjL2 S hWc hWi hDc hcm hB b⟫ := by
  simp only [TL2, TadjL2, LinearMap.sum_apply, LinearMap.comp_apply,
    sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_mulOp]; exact inner_fmul _ _ _ _

theorem inner_TadjL2 (a b : L2) :
    ⟪TadjL2 S hWc hWi hDc hcm hB a, b⟫ = ⟪a, TL2 S hWc hWi hDc hcm hB b⟫ := by
  rw [← inner_conj_symm, ← inner_TL2, inner_conj_symm]

theorem inner_RL2 (a b : L2) :
    ⟪RL2 S hWc hWi hDc hcm hB a, b⟫ = ⟪a, RL2 S hWc hWi hDc hcm hB b⟫ := by
  simp only [RL2, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, inner_TL2, inner_TadjL2]
  simp only [map_div₀, map_one, map_ofNat]
  ring

theorem norm_TL2_le (u : L2) :
    ‖TL2 S hWc hWi hDc hcm hB u‖ ≤ (∑ k ∈ S, B k * wNorm (Wk k)) * ‖u‖ := by
  simp only [TL2, LinearMap.sum_apply, LinearMap.comp_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (norm_mulOp_le _ _ _).trans ?_
  rw [mul_assoc]
  have hBk : 0 ≤ B k := (abs_nonneg _).trans (hB k 0)
  exact mul_le_mul_of_nonneg_left (norm_fmul_le _ _ _) hBk

theorem norm_TadjL2_le (u : L2) :
    ‖TadjL2 S hWc hWi hDc hcm hB u‖ ≤ (∑ k ∈ S, B k * wNorm (Wk k)) * ‖u‖ := by
  simp only [TadjL2, LinearMap.sum_apply, LinearMap.comp_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [lineL2]
  refine (norm_fmul_le _ _ _).trans ?_
  have hW0 : 0 ≤ wNorm (Wk k) := integral_nonneg fun _ => norm_nonneg _
  calc wNorm (Wk k) * ‖mulOp (hcm k) (hB k) u‖ ≤ wNorm (Wk k) * (B k * ‖u‖) :=
        mul_le_mul_of_nonneg_left (norm_mulOp_le _ _ _) hW0
    _ = B k * wNorm (Wk k) * ‖u‖ := by ring

theorem norm_RL2_le (u : L2) :
    ‖RL2 S hWc hWi hDc hcm hB u‖ ≤ (∑ k ∈ S, B k * wNorm (Wk k)) * ‖u‖ := by
  simp only [RL2, LinearMap.smul_apply, LinearMap.add_apply, norm_smul]
  have h1 := norm_TL2_le S hWc hWi hDc hcm hB u
  have h2 := norm_TadjL2_le S hWc hWi hDc hcm hB u
  have h3 := norm_add_le (TL2 S hWc hWi hDc hcm hB u) (TadjL2 S hWc hWi hDc hcm hB u)
  have e : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [e]
  linarith

/-- `T` against Schwartz functions is the integral form of #1542. -/
theorem inner_TL2_schwartz (hc : ∀ k, (c k).HasTemperateGrowth)
    (hreal : ∀ k ξ, genSymbol (Wk k) D ξ = (symRe (Wk k) D ξ : ℂ)) (u w : 𝓢(E3, ℂ)) :
    ⟪w.toLp 2, TL2 S hWc hWi hDc hcm hB (u.toLp 2)⟫ =
      ∫ x, conj (w x) * ∑ k ∈ S, (c k x : ℂ) * genOp (Wk k) D (u : E3 → ℂ) x := by
  have hI : ∀ k, Integrable fun x =>
      conj ((smulLeftCLM ℂ (c k) w : 𝓢(E3, ℂ)) x) * genOp (Wk k) D (u : E3 → ℂ) x := fun k =>
    integrable_conj_mul _ (integrable_genOp' (hWc k) (hWi k) hDc u)
  simp only [TL2, LinearMap.sum_apply, LinearMap.comp_apply, inner_sum]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun k _ => (hI k).congr (Filter.Eventually.of_forall fun x => by
    simp only [smulLeftCLM_apply_apply (hc k), Complex.real_smul, map_mul, Complex.conj_ofReal]
    ring)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← inner_mulOp, ← toLp_smulLeft_eq (hc k) (hcm k) (hB k),
    inner_lineL2 (hWc k) (hWi k) hDc (hreal k)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smulLeftCLM_apply_apply (hc k), Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

/-- `T*` against Schwartz functions is the integral form of #1542's adjoint. -/
theorem inner_TadjL2_schwartz (hc : ∀ k, (c k).HasTemperateGrowth)
    (hreal : ∀ k ξ, genSymbol (Wk k) D ξ = (symRe (Wk k) D ξ : ℂ)) (u w : 𝓢(E3, ℂ)) :
    ⟪w.toLp 2, TadjL2 S hWc hWi hDc hcm hB (u.toLp 2)⟫ =
      ∫ x, conj (w x) * ∑ k ∈ S,
        genOp (Wk k) D ((smulLeftCLM ℂ (c k) u : 𝓢(E3, ℂ)) : E3 → ℂ) x := by
  have hI : ∀ k, Integrable fun x => conj (w x) *
      genOp (Wk k) D ((smulLeftCLM ℂ (c k) u : 𝓢(E3, ℂ)) : E3 → ℂ) x := fun k =>
    integrable_conj_mul _ (integrable_genOp' (hWc k) (hWi k) hDc _)
  simp only [TadjL2, LinearMap.sum_apply, LinearMap.comp_apply, inner_sum]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun k _ => hI k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← toLp_smulLeft_eq (hc k) (hcm k) (hB k), inner_lineL2 (hWc k) (hWi k) hDc (hreal k)]

end Family


theorem norm_toLp_eq (f : 𝓢(E3, ℂ)) : ‖f.toLp 2‖ = √(∫ x, ‖f x‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_L2]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp 2 volume] with x hx
  rw [hx]

/-- The weak constant of `R`. -/
noncomputable def weakConst {ι : Type*} (lam κm K a₀ C₁ : ℝ) (S : Finset ι) (B : ι → ℝ) : ℝ :=
  6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) * ∑ k ∈ S, B k +
    C₁ * (3 * π ^ 2 / √(lam * κm)) / 2

theorem weakConst_nonneg {ι : Type*} {lam κm K a₀ C₁ : ℝ} (S : Finset ι) {B : ι → ℝ}
    (hC₁ : 0 ≤ C₁) (hB0 : ∀ k, 0 ≤ B k) : 0 ≤ weakConst lam κm K a₀ C₁ S B := by
  have hs : 0 ≤ ∑ k ∈ S, B k := Finset.sum_nonneg fun k _ => hB0 k
  have h1 : 0 ≤ 6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) := by positivity
  have h2 : 0 ≤ 3 * π ^ 2 / √(lam * κm) := by positivity
  unfold weakConst
  have := mul_nonneg h1 hs
  have := mul_nonneg hC₁ h2
  linarith

section Aniso

variable {ι : Type*} (S : Finset ι) {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ)
  {c : ι → E3 → ℝ} {φ : ι → ℝ → ℝ → ℝ} {B : ι → ℝ}
  (hφc : ∀ k, Continuous fun q : ℝ × ℝ => φ k q.1 q.2) (hφ1 : ∀ k θ s, |φ k θ s| ≤ 1)
  (hc : ∀ k, (c k).HasTemperateGrowth) (hB : ∀ k x, |c k x| ≤ B k)
  (A : Matrix (Fin 2) (Fin 2) ℝ)

include h hφc hφ1 in
theorem genSymbol_phi_real (k : ι) (ξ : E3) :
    genSymbol (phiWeight lam κ χ (φ k)) (anisoDir A) ξ =
      (symRe (phiWeight lam κ χ (φ k)) (anisoDir A) ξ : ℂ) := by
  unfold symRe
  rw [AnisoAdm.genSymbol_phi_eq h (hφc k) (hφ1 k) A ξ, Complex.ofReal_re]

/-- `T` on `L²`, for #1542's family. -/
def factL2 : L2 →ₗ[ℂ] L2 :=
  TL2 S (Wk := fun k => phiWeight lam κ χ (φ k)) (fun k => AnisoAdm.continuous_phiWeight h (hφc k))
    (fun k => AnisoAdm.integrable_phiWeight h (hφc k) (hφ1 k)) (continuous_anisoDir A)
    (fun k => (hc k).1.continuous.measurable) hB

/-- `T*` on `L²`, for #1542's family. -/
def factAdjL2 : L2 →ₗ[ℂ] L2 :=
  TadjL2 S (Wk := fun k => phiWeight lam κ χ (φ k))
    (fun k => AnisoAdm.continuous_phiWeight h (hφc k))
    (fun k => AnisoAdm.integrable_phiWeight h (hφc k) (hφ1 k)) (continuous_anisoDir A)
    (fun k => (hc k).1.continuous.measurable) hB

/-- The symmetric part `R = (T + T*) / 2` on `L²`, for #1542's family. -/
def factSymL2 : L2 →ₗ[ℂ] L2 :=
  (1 / 2 : ℂ) • (factL2 S h hφc hφ1 hc hB A + factAdjL2 S h hφc hφ1 hc hB A)

theorem inner_factL2 (u w : 𝓢(E3, ℂ)) :
    ⟪w.toLp 2, factL2 S h hφc hφ1 hc hB A (u.toLp 2)⟫ =
      ∫ x, conj (w x) * factOp lam κ χ A S c φ (u : E3 → ℂ) x :=
  inner_TL2_schwartz S _ _ _ _ hB hc (genSymbol_phi_real h hφc hφ1 A) u w

theorem inner_factAdjL2 (u w : 𝓢(E3, ℂ)) :
    ⟪w.toLp 2, factAdjL2 S h hφc hφ1 hc hB A (u.toLp 2)⟫ =
      ∫ x, conj (w x) * AnisoAdm.factAdj (lam := lam) (κ := κ) (χ := χ) A S c φ u x :=
  inner_TadjL2_schwartz S _ _ _ _ hB hc (genSymbol_phi_real h hφc hφ1 A) u w

/-- **The weak derivative of `R u`**, from #1542's two weak bounds. -/
theorem weak_factSymL2_le {B' : ι → ℝ} (hB' : ∀ k x w, |fderiv ℝ (c k) x w| ≤ B' k * ‖w‖)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (v : E3) (hgrad : ∀ x p, |gradAmp S c φ v x p| ≤ C₁ * ‖v‖)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2) (u ψ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{v} ψ).toLp 2, factSymL2 S h hφc hφ1 hc hB A (u.toLp 2)⟫‖ ≤
      weakConst lam κm K a₀ C₁ S B * ‖v‖ * ‖u.toLp 2‖ * ‖ψ.toLp 2‖ := by
  rw [weakConst, factSymL2, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_right,
    inner_add_right, inner_factL2, inner_factAdjL2, norm_mul]
  have h1 := AnisoAdm.weak_lineDeriv_factOp_le h S hφc hφ1 hc hB hB' v hC₁ hgrad A ha₀ hA u ψ
  have h2 := AnisoAdm.weak_lineDeriv_factAdj_le h S hφc hφ1 hc hB A ha₀ hA u ψ v
  rw [← norm_toLp_eq, ← norm_toLp_eq] at h1 h2
  have h3 := norm_add_le
    (∫ x, conj ((∂_{v} ψ : 𝓢(E3, ℂ)) x) * factOp lam κ χ A S c φ (u : E3 → ℂ) x)
    (∫ x, conj ((∂_{v} ψ : 𝓢(E3, ℂ)) x) *
      AnisoAdm.factAdj (lam := lam) (κ := κ) (χ := χ) A S c φ u x)
  have e2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [e2]
  nlinarith [norm_nonneg v, norm_nonneg (u.toLp 2), norm_nonneg (ψ.toLp 2)]

theorem inner_factSymL2 (a b : L2) :
    ⟪factSymL2 S h hφc hφ1 hc hB A a, b⟫ = ⟪a, factSymL2 S h hφc hφ1 hc hB A b⟫ :=
  inner_half_symm _ _ (inner_TL2 S _ _ _ _ hB) a b

theorem norm_factSymL2_le (u : L2) :
    ‖factSymL2 S h hφc hφ1 hc hB A u‖ ≤
      (∑ k ∈ S, B k * wNorm (phiWeight lam κ χ (φ k))) * ‖u‖ :=
  norm_half_le _ _ (norm_TL2_le S _ _ _ _ hB) (norm_TadjL2_le S _ _ _ _ hB) u

/-- The weak bound of `R` along each coordinate direction. -/
theorem weak_factSymL2_ej {B' : ι → ℝ} (hB' : ∀ k x w, |fderiv ℝ (c k) x w| ≤ B' k * ‖w‖)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hgrad : ∀ v x p, |gradAmp S c φ v x p| ≤ C₁ * ‖v‖)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2) (j : Fin 3)
    (u ψ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{ej j} ψ).toLp 2, factSymL2 S h hφc hφ1 hc hB A (u.toLp 2)⟫‖ ≤
      weakConst lam κm K a₀ C₁ S B * ‖u.toLp 2‖ * ‖ψ.toLp 2‖ := by
  have h1 := weak_factSymL2_le S h hφc hφ1 hc hB A hB' hC₁ (ej j) (hgrad (ej j)) ha₀ hA u ψ
  have e : ‖ej j‖ = 1 := by simp
  refine h1.trans_eq ?_
  rw [e, mul_one]

/-- **Headline.** #1542's symmetric part `R = (T + T*)/2`, realized on `L²(ℝ³)`, satisfies
the half-Sobolev form bound `|⟨R f, f⟩| ≤ ε ∫ |𝓕 f|² / (λ + π²|ξ|²)^{1/2}`. -/
theorem norm_inner_factSymL2_le_halfSobolev {B' : ι → ℝ}
    (hB' : ∀ k x w, |fderiv ℝ (c k) x w| ≤ B' k * ‖w‖)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hgrad : ∀ v x p, |gradAmp S c φ v x p| ≤ C₁ * ‖v‖)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2) (f : 𝓢(E3, ℂ)) :
    ‖⟪factSymL2 S h hφc hφ1 hc hB A (f.toLp 2), f.toLp 2⟫‖ ≤
      √(lam * (∑ k ∈ S, B k * wNorm (phiWeight lam κ χ (φ k))) ^ 2 +
          3 * weakConst lam κm K a₀ C₁ S B ^ 2 / 4) *
        ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  have hK := weakConst_nonneg (lam := lam) (κm := κm) (K := K) (a₀ := a₀) S hC₁
    (fun k => (abs_nonneg _).trans (hB k 0))
  exact norm_inner_le_halfSobolev_of_weak h.lam_pos (factSymL2 S h hφc hφ1 hc hB A)
    (inner_factSymL2 S h hφc hφ1 hc hB A) hK (norm_factSymL2_le S h hφc hφ1 hc hB A)
    (weak_factSymL2_ej S h hφc hφ1 hc hB A hB' hC₁ hgrad ha₀ hA) f

end Aniso

end MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D
