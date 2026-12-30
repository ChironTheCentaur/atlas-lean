/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D

/-!
# Fixed-`λ` frozen 2-tensor normal symbol in 3D: positivity and the potential-mode degeneracy

The frozen symmetric 2-tensor counterpart of
`MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D` (BR-9a).
Same line family
`x + t D`, `D = (cos θ, sin θ, s)`, weight `e^{-s²} e^{-λ t²}`. The 2-tensor normal operator is
`N⁽²⁾_λ h (x) = ∫ e^{-s²-λt²} ⟨h (x + t D), D ⊗ D⟩ D ⊗ D`; after the `t`-integral
(`gaussian_t_integral`) its Fourier symbol is the bilinear form on symmetric matrices
`Q_λ(ξ; H, K) = ∫_0^{2π} ∫_ℝ e^{-s²} √(π/λ) e^{-π² ⟨D, ξ⟩² / λ} ⟨H D, D⟩ ⟨K D, D⟩ ds dθ`,
i.e. the `6 × 6` matrix `σ_2(ξ)` on `Sym²(ℝ³) ≅ ℝ⁶`, written as a bilinear form.

## Main results
* `tensorSymbol_self_nonneg`: `Q_λ(ξ; H, H) ≥ 0`.
* `integrable_symbolIntegrand` / `tensorSymbol_eq_integral` / `tensorSymbol_one_pos`: the
  integrand is absolutely integrable on `(0, 2π] × ℝ`, so `Q_λ` is a genuine integral (not
  Mathlib's junk `0`), and `Q_λ(0; 1, 1) > 0`.
* `tensorPair_symProd`: `⟨(ξ ⊙ w) D, D⟩ = ⟨D, ξ⟩ ⟨D, w⟩`.
* `tensorSymbol_symProd_le`: **potential modes lose order.**
  `Q_λ(ξ; ξ ⊙ w, ξ ⊙ w) ≤ (4√2 √λ / e) ‖w‖²`
  for EVERY `ξ`, while `‖ξ ⊙ w‖²_F ≥ ‖ξ‖² ‖w‖² / 2` (`frobSq_symProd_ge`): order `≤ -2`, not `-1`.
* `symProd_normalGauge` / `eq_zero_of_symProd_normalGauge`: `ξ ⊙ w` is in the normal gauge
  (`H e₃ = 0`) when `ξ₃ = w₃ = 0`, and only for `w = 0` when `ξ₃ ≠ 0`. So the degenerate potential
  modes lie in the normal gauge at TANGENTIAL frequencies.
* `not_uniform_order_neg_one_normalGauge` (headline): at any fixed `λ > 0` there is no `c > 0` with
  `c ‖H‖²_F / √(λ + π² ‖ξ‖²) ≤ Q_λ(ξ; H, H)` for all `ξ` and all symmetric `H` with `H e₃ = 0`.
  So ellipticity on the normal gauge cannot come from the frozen `N⁽²⁾_λ` alone; SUV reduce to
  the solenoidal gauge instead, and do prove rigidity in the normal gauge that way.

## Scope
Symbol level only. The fixed-`λ` symbol has NO exact potential kernel (the Gaussian `e^{-λt²}` is
not `t`-invariant, so potential tensors are not annihilated); what fails is the ORDER on potential
modes. NOT in this file: the operator identity `⟨h, N⁽²⁾_λ h⟩ = ∫ Q_λ(ξ; ĥ ξ, ĥ ξ)`, positive
definiteness at each `ξ`, and solenoidal coercivity on `{H ξ = 0}` (open check
`herglotz-d1/br10a/OPEN_CHECK.md`). The proved constant `4√2` is not sharp: the computation gives
`3√λ / e`. Mathematics: P. Stefanov, G. Uhlmann, A. Vasy, "Local and global boundary rigidity
and the geodesic X-ray transform in the normal gauge", Ann. of Math. 194 (2021), arXiv 1702.03638.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.Sym2TensorFrozenNormalSymbol3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MeasureTheory Real

/-! ## Definitions -/

/-- The quadratic value `⟨H v, v⟩ = ∑ᵢⱼ Hᵢⱼ vᵢ vⱼ` of a matrix on a vector. -/
def tensorPair (H : Matrix (Fin 3) (Fin 3) ℝ) (v : E3) : ℝ :=
  ∑ i, ∑ j, H i j * v i * v j

/-- The weight of the frozen 2-tensor symbol after the `t`-integral:
`e^{-s²} √(π/λ) e^{-π² ⟨D(θ,s), ξ⟩² / λ}`. -/
def symbolWeight (lam : ℝ) (ξ : E3) (θ s : ℝ) : ℝ :=
  Real.exp (-s ^ 2) * (√(π / lam) * Real.exp (-π ^ 2 * inner ℝ (lineDir θ s) ξ ^ 2 / lam))

/-- **The frozen 2-tensor normal symbol** `σ_2(ξ)` at fixed `λ`, as a bilinear form on matrices:
`Q_λ(ξ; H, K) = ∫_0^{2π} ∫_ℝ e^{-s²} √(π/λ) e^{-π² ⟨D,ξ⟩²/λ} ⟨H D, D⟩ ⟨K D, D⟩ ds dθ`. -/
def tensorSymbol (lam : ℝ) (ξ : E3) (H K : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), ∫ s : ℝ,
    symbolWeight lam ξ θ s * (tensorPair H (lineDir θ s) * tensorPair K (lineDir θ s))

/-- Symmetric product `ξ ⊙ w = (ξ wᵀ + w ξᵀ) / 2`: the symbol of a potential tensor `d^s v`. -/
def symProd (ξ w : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (ξ i * w j + w i * ξ j) / 2

/-- Squared Frobenius norm `‖H‖²_F = ∑ᵢⱼ Hᵢⱼ²`. -/
def frobSq (H : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i, ∑ j, H i j ^ 2

/-! ## Elementary properties -/

theorem symbolWeight_nonneg (lam : ℝ) (ξ : E3) (θ s : ℝ) : 0 ≤ symbolWeight lam ξ θ s := by
  unfold symbolWeight; positivity

/-- `symbolWeight` is the `t`-integral of #1531's line weight times the line phase:
`∫ e^{-s²} e^{-λt²} e^{2πi t ⟨D,ξ⟩} dt = e^{-s²} √(π/λ) e^{-π²⟨D,ξ⟩²/λ}`. So `tensorSymbol` is the
Fourier side of `N⁽²⁾_λ` with the `t`-integral done. -/
theorem integral_lineWeight_linePhase {lam : ℝ} (hlam : 0 < lam) (ξ : E3) (θ s : ℝ) :
    ∫ t : ℝ, (lineWeight lam (θ, s, t) : ℂ) * linePhase ξ (θ, s, t) =
      (symbolWeight lam ξ θ s : ℂ) := by
  have h := gaussian_t_integral hlam (inner ℝ (lineDir θ s) ξ)
  simp only [lineWeight, linePhase, symbolWeight]
  rw [Complex.ofReal_mul, ← h, ← MeasureTheory.integral_const_mul]
  congr 1; funext t; push_cast; ring

theorem tensorSymbol_comm (lam : ℝ) (ξ : E3) (H K : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorSymbol lam ξ H K = tensorSymbol lam ξ K H := by
  unfold tensorSymbol
  congr 1; funext θ; congr 1; funext s; ring

/-- **Positivity:** `Q_λ(ξ; H, H) ≥ 0`. -/
theorem tensorSymbol_self_nonneg (lam : ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ tensorSymbol lam ξ H H := by
  unfold tensorSymbol
  refine intervalIntegral.integral_nonneg (by positivity) fun θ _ => ?_
  refine integral_nonneg fun s => ?_
  have := symbolWeight_nonneg lam ξ θ s
  have h2 : 0 ≤ tensorPair H (lineDir θ s) * tensorPair H (lineDir θ s) := mul_self_nonneg _
  positivity

theorem inner_E3 (v w : E3) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- `⟨(ξ ⊙ w) v, v⟩ = ⟨v, ξ⟩ ⟨v, w⟩`. -/
theorem tensorPair_symProd (ξ w v : E3) :
    tensorPair (symProd ξ w) v = inner ℝ v ξ * inner ℝ v w := by
  simp only [tensorPair, symProd, Fin.sum_univ_three, inner_E3]; ring

/-- `‖ξ ⊙ w‖²_F = (‖ξ‖² ‖w‖² + ⟨ξ, w⟩²) / 2`. -/
theorem frobSq_symProd (ξ w : E3) :
    frobSq (symProd ξ w) = (‖ξ‖ ^ 2 * ‖w‖ ^ 2 + inner ℝ ξ w ^ 2) / 2 := by
  simp only [frobSq, symProd, Fin.sum_univ_three, norm_sq_E3, inner_E3]; ring

theorem frobSq_symProd_ge (ξ w : E3) : ‖ξ‖ ^ 2 * ‖w‖ ^ 2 / 2 ≤ frobSq (symProd ξ w) := by
  rw [frobSq_symProd]; have := sq_nonneg (inner ℝ ξ w); linarith

theorem norm_sq_lineDir (θ s : ℝ) : ‖lineDir θ s‖ ^ 2 = 1 + s ^ 2 := by
  rw [norm_sq_E3]; simp [lineDir]

/-! ## The symbol integral is a genuine (absolutely convergent) integral -/

/-- The integrand of `tensorSymbol`, as a function of `q = (θ, s)`. -/
def symbolIntegrand (lam : ℝ) (ξ : E3) (H K : Matrix (Fin 3) (Fin 3) ℝ) (q : ℝ × ℝ) : ℝ :=
  symbolWeight lam ξ q.1 q.2 * (tensorPair H (lineDir q.1 q.2) * tensorPair K (lineDir q.1 q.2))

/-- The `(θ, s)` measure: `θ ∈ (0, 2π]`, `s ∈ ℝ`. -/
def angleMeasure : Measure (ℝ × ℝ) := (volume.restrict (Set.Ioc (0 : ℝ) (2 * π))).prod volume

theorem sq_apply_le_norm_sq (v : E3) (i : Fin 3) : v i ^ 2 ≤ ‖v‖ ^ 2 := by
  have h0 := sq_nonneg (v 0); have h1 := sq_nonneg (v 1); have h2 := sq_nonneg (v 2)
  rw [norm_sq_E3]
  fin_cases i <;> simp <;> linarith

theorem abs_tensorPair_le (H : Matrix (Fin 3) (Fin 3) ℝ) (v : E3) :
    |tensorPair H v| ≤ (∑ i, ∑ j, |H i j|) * ‖v‖ ^ 2 := by
  unfold tensorPair
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [mul_assoc, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hi := sq_apply_le_norm_sq v i
  have hj := sq_apply_le_norm_sq v j
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (v i - v j), sq_nonneg (v i + v j)]

theorem continuous_tensorPair (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous fun v : E3 => tensorPair H v := by
  have hc : ∀ i : Fin 3, Continuous fun v : E3 => v i := fun i => PiLp.continuous_apply 2 _ i
  unfold tensorPair
  fun_prop

theorem continuous_symbolIntegrand (lam : ℝ) (ξ : E3) (H K : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (symbolIntegrand lam ξ H K) := by
  unfold symbolIntegrand symbolWeight
  have h1 : Continuous fun q : ℝ × ℝ => inner ℝ (lineDir q.1 q.2) ξ :=
    continuous_lineDir.inner continuous_const
  have h2 := (continuous_tensorPair H).comp continuous_lineDir
  have h3 := (continuous_tensorPair K).comp continuous_lineDir
  simp only [Function.comp_def] at h2 h3
  fun_prop

theorem one_add_sq_sq_mul_exp_le (s : ℝ) : (1 + s ^ 2) ^ 2 * Real.exp (-s ^ 2) ≤
    16 * Real.exp (-(1 / 2) * s ^ 2) := by
  have h1 : 1 + s ^ 2 / 4 ≤ Real.exp (s ^ 2 / 4) := by
    have := Real.add_one_le_exp (s ^ 2 / 4); linarith
  have h2 : (1 + s ^ 2) ^ 2 ≤ 16 * Real.exp (s ^ 2 / 2) := by
    have h3 : (1 + s ^ 2) ^ 2 ≤ 16 * (1 + s ^ 2 / 4) ^ 2 := by nlinarith [sq_nonneg s]
    have h4 : (1 + s ^ 2 / 4) ^ 2 ≤ Real.exp (s ^ 2 / 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [← Real.exp_nat_mul] at h4
    have h5 : ((2 : ℕ) : ℝ) * (s ^ 2 / 4) = s ^ 2 / 2 := by push_cast; ring
    rw [h5] at h4
    linarith
  calc (1 + s ^ 2) ^ 2 * Real.exp (-s ^ 2) ≤ 16 * Real.exp (s ^ 2 / 2) * Real.exp (-s ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 16 * Real.exp (-(1 / 2) * s ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **The integrand is absolutely integrable** on `(0, 2π] × ℝ` for every `λ > 0`, `ξ`, `H`, `K`:
`|integrand| ≤ 16 √(π/λ) ‖H‖₁ ‖K‖₁ e^{-s²/2}`. So `tensorSymbol` is not a junk value. -/
theorem integrable_symbolIntegrand {lam : ℝ} (hlam : 0 < lam) (ξ : E3)
    (H K : Matrix (Fin 3) (Fin 3) ℝ) : Integrable (symbolIntegrand lam ξ H K) angleMeasure := by
  set a : ℝ := ∑ i, ∑ j, |H i j| with ha
  set b : ℝ := ∑ i, ∑ j, |K i j| with hb
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have h1 : Integrable (fun _ : ℝ => (16 * √(π / lam) * (a * b) : ℝ))
      (volume.restrict (Set.Ioc (0 : ℝ) (2 * π))) := integrable_const _
  have h2 : Integrable fun s : ℝ => Real.exp (-(1 / 2) * s ^ 2) :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine (h1.mul_prod h2).mono' (continuous_symbolIntegrand lam ξ H K).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => ?_)
  have hH := abs_tensorPair_le H (lineDir q.1 q.2)
  have hK := abs_tensorPair_le K (lineDir q.1 q.2)
  rw [norm_sq_lineDir] at hH hK
  have hexp : Real.exp (-π ^ 2 * inner ℝ (lineDir q.1 q.2) ξ ^ 2 / lam) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ π ^ 2 * inner ℝ (lineDir q.1 q.2) ξ ^ 2 / lam := by positivity
    rw [neg_mul, neg_div]; linarith
  have hs := one_add_sq_sq_mul_exp_le q.2
  have hw0 := symbolWeight_nonneg lam ξ q.1 q.2
  have hw : symbolWeight lam ξ q.1 q.2 ≤ √(π / lam) * Real.exp (-q.2 ^ 2) := by
    unfold symbolWeight
    calc Real.exp (-q.2 ^ 2) * (√(π / lam) * Real.exp (-π ^ 2 * inner ℝ (lineDir q.1 q.2) ξ ^ 2 /
          lam)) ≤ Real.exp (-q.2 ^ 2) * (√(π / lam) * 1) := by gcongr
      _ = _ := by ring
  have hprod : |tensorPair H (lineDir q.1 q.2) * tensorPair K (lineDir q.1 q.2)| ≤
      a * b * (1 + q.2 ^ 2) ^ 2 := by
    rw [abs_mul]
    calc |tensorPair H (lineDir q.1 q.2)| * |tensorPair K (lineDir q.1 q.2)|
        ≤ (a * (1 + q.2 ^ 2)) * (b * (1 + q.2 ^ 2)) :=
          mul_le_mul hH hK (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [Real.norm_eq_abs]
  unfold symbolIntegrand
  rw [abs_mul, abs_of_nonneg hw0]
  calc symbolWeight lam ξ q.1 q.2 *
        |tensorPair H (lineDir q.1 q.2) * tensorPair K (lineDir q.1 q.2)|
      ≤ (√(π / lam) * Real.exp (-q.2 ^ 2)) * (a * b * (1 + q.2 ^ 2) ^ 2) :=
        mul_le_mul hw hprod (abs_nonneg _) (by positivity)
    _ = √(π / lam) * (a * b) * ((1 + q.2 ^ 2) ^ 2 * Real.exp (-q.2 ^ 2)) := by ring
    _ ≤ √(π / lam) * (a * b) * (16 * Real.exp (-(1 / 2) * q.2 ^ 2)) := by gcongr
    _ = 16 * √(π / lam) * (a * b) * Real.exp (-(1 / 2) * q.2 ^ 2) := by ring

/-- `tensorSymbol` is the absolutely convergent integral over `(0, 2π] × ℝ` (Fubini). -/
theorem tensorSymbol_eq_integral {lam : ℝ} (hlam : 0 < lam) (ξ : E3)
    (H K : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorSymbol lam ξ H K = ∫ q, symbolIntegrand lam ξ H K q ∂angleMeasure := by
  unfold tensorSymbol angleMeasure
  rw [intervalIntegral.integral_of_le (by positivity),
    integral_prod _ (integrable_symbolIntegrand hlam ξ H K)]
  rfl

/-- **Non-vacuity:** at `ξ = 0`, `H = K = 1`, `Q_λ = ∫∫ e^{-s²} √(π/λ) (1 + s²)² ≥ 2π²/√λ > 0`.
So `tensorSymbol` is not identically zero. -/
theorem tensorSymbol_one_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < tensorSymbol lam 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 := by
  rw [tensorSymbol_eq_integral hlam]
  have hint := integrable_symbolIntegrand hlam 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) 1
  have hpos : ∀ q : ℝ × ℝ, 0 < symbolIntegrand lam 0 1 1 q := by
    intro q
    have hp : tensorPair (1 : Matrix (Fin 3) (Fin 3) ℝ) (lineDir q.1 q.2) = 1 + q.2 ^ 2 := by
      rw [← norm_sq_lineDir q.1 q.2, norm_sq_E3]
      simp [tensorPair, Fin.sum_univ_three, Matrix.one_apply]; ring
    unfold symbolIntegrand symbolWeight
    rw [hp]
    have : 0 < √(π / lam) := Real.sqrt_pos.2 (by positivity)
    positivity
  rw [integral_pos_iff_support_of_nonneg (fun q => (hpos q).le) hint]
  have hsupp : Function.support (symbolIntegrand lam 0 1 1) = Set.univ :=
    Set.eq_univ_of_forall fun q => (hpos q).ne'
  rw [hsupp, angleMeasure, ← Set.univ_prod_univ, Measure.prod_prod]
  simp [Real.pi_pos]

/-! ## Normal gauge -/

/-- Normal gauge: `H e₃ = 0`, i.e. `Hᵢ₃ = 0` for every `i` (`e₃` = boundary normal). -/
def IsNormalGauge (H : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ i, H i 2 = 0

/-- At a tangential frequency (`ξ₃ = 0`) and tangential `w` (`w₃ = 0`), the potential mode `ξ ⊙ w`
is in the normal gauge. -/
theorem symProd_normalGauge {ξ w : E3} (hξ : ξ 2 = 0) (hw : w 2 = 0) :
    IsNormalGauge (symProd ξ w) := by
  intro i; simp [symProd, hξ, hw]

/-- At a frequency with `ξ₃ ≠ 0`, the only potential mode in the normal gauge is `0`. -/
theorem eq_zero_of_symProd_normalGauge {ξ w : E3} (hξ : ξ 2 ≠ 0)
    (h : IsNormalGauge (symProd ξ w)) : w = 0 := by
  have h2 := h 2
  simp only [symProd] at h2
  have hw2 : w 2 = 0 := by
    have : ξ 2 * w 2 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hξ
  ext i
  have hi := h i
  simp only [symProd, hw2, mul_zero, zero_add] at hi
  have : w i * ξ 2 = 0 := by linarith
  simpa using (mul_eq_zero.1 this).resolve_right hξ

/-! ## Potential modes lose order -/

/-- `b² e^{-π² b²/λ} ≤ λ / (e π²)`. -/
theorem sq_mul_exp_le {lam : ℝ} (hlam : 0 < lam) (b : ℝ) :
    b ^ 2 * Real.exp (-π ^ 2 * b ^ 2 / lam) ≤ lam / (Real.exp 1 * π ^ 2) := by
  set x : ℝ := π ^ 2 * b ^ 2 / lam with hx
  have hpi : 0 < π ^ 2 := by positivity
  have hb : b ^ 2 = lam / π ^ 2 * x := by rw [hx]; field_simp
  have h1 : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
  have h2 : x * Real.exp (-x) ≤ Real.exp (-1) := by
    calc x * Real.exp (-x) ≤ Real.exp (x - 1) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
  have hneg : -π ^ 2 * b ^ 2 / lam = -x := by rw [hx]; ring
  rw [hneg, hb, mul_assoc]
  calc lam / π ^ 2 * (x * Real.exp (-x)) ≤ lam / π ^ 2 * Real.exp (-1) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = lam / (Real.exp 1 * π ^ 2) := by rw [Real.exp_neg]; field_simp

/-- `(1 + s²) e^{-s²} ≤ 2 e^{-s²/2}`. -/
theorem one_add_sq_mul_exp_le (s : ℝ) :
    (1 + s ^ 2) * Real.exp (-s ^ 2) ≤ 2 * Real.exp (-(1 / 2) * s ^ 2) := by
  have h := Real.add_one_le_exp (s ^ 2 / 2)
  have hsplit : Real.exp (-s ^ 2) = Real.exp (-(1 / 2) * s ^ 2) * Real.exp (-(s ^ 2 / 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsplit]
  have he : Real.exp (s ^ 2 / 2) * Real.exp (-(s ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos := (Real.exp_pos (-(1 / 2) * s ^ 2)).le
  have hpos2 := (Real.exp_pos (-(s ^ 2 / 2))).le
  calc (1 + s ^ 2) * (Real.exp (-(1 / 2) * s ^ 2) * Real.exp (-(s ^ 2 / 2)))
      ≤ (2 * Real.exp (s ^ 2 / 2)) * (Real.exp (-(1 / 2) * s ^ 2) * Real.exp (-(s ^ 2 / 2))) := by
        gcongr; linarith
    _ = 2 * Real.exp (-(1 / 2) * s ^ 2) * (Real.exp (s ^ 2 / 2) * Real.exp (-(s ^ 2 / 2))) := by
        ring
    _ = 2 * Real.exp (-(1 / 2) * s ^ 2) := by rw [he, mul_one]

/-- Pointwise bound on the potential-mode integrand. -/
theorem symProd_integrand_le {lam : ℝ} (hlam : 0 < lam) (ξ w : E3) (θ s : ℝ) :
    symbolWeight lam ξ θ s *
        (tensorPair (symProd ξ w) (lineDir θ s) * tensorPair (symProd ξ w) (lineDir θ s)) ≤
      √(π / lam) * (lam / (Real.exp 1 * π ^ 2)) * ‖w‖ ^ 2 *
        (2 * Real.exp (-(1 / 2) * s ^ 2)) := by
  rw [tensorPair_symProd]
  set b : ℝ := inner ℝ (lineDir θ s) ξ
  set c : ℝ := inner ℝ (lineDir θ s) w
  have hb := sq_mul_exp_le hlam b
  have hc : c ^ 2 ≤ (1 + s ^ 2) * ‖w‖ ^ 2 := by
    have := abs_real_inner_le_norm (lineDir θ s) w
    rw [← norm_sq_lineDir θ s, ← mul_pow, ← sq_abs c]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hs := one_add_sq_mul_exp_le s
  have hE : 0 ≤ Real.exp (-π ^ 2 * b ^ 2 / lam) := (Real.exp_pos _).le
  have hS : 0 ≤ Real.exp (-s ^ 2) := (Real.exp_pos _).le
  have hq : 0 ≤ √(π / lam) := Real.sqrt_nonneg _
  have hL : 0 ≤ lam / (Real.exp 1 * π ^ 2) := by positivity
  unfold symbolWeight
  calc Real.exp (-s ^ 2) * (√(π / lam) * Real.exp (-π ^ 2 * b ^ 2 / lam)) * (b * c * (b * c))
      = √(π / lam) * (b ^ 2 * Real.exp (-π ^ 2 * b ^ 2 / lam)) * (c ^ 2 * Real.exp (-s ^ 2)) := by
        ring
    _ ≤ √(π / lam) * (lam / (Real.exp 1 * π ^ 2)) *
          ((1 + s ^ 2) * ‖w‖ ^ 2 * Real.exp (-s ^ 2)) := by
        gcongr
    _ = √(π / lam) * (lam / (Real.exp 1 * π ^ 2)) * ‖w‖ ^ 2 *
          ((1 + s ^ 2) * Real.exp (-s ^ 2)) := by
        ring
    _ ≤ _ := by gcongr

/-- **Potential modes lose order.** For every frequency `ξ` and every `w`,
`Q_λ(ξ; ξ ⊙ w, ξ ⊙ w) ≤ (4√2 √λ / e) ‖w‖²`: bounded in `ξ`, although `‖ξ ⊙ w‖²_F` grows like
`‖ξ‖²` (`frobSq_symProd_ge`). The constant is not sharp (`3√λ / e` by direct computation). -/
theorem tensorSymbol_symProd_le {lam : ℝ} (hlam : 0 < lam) (ξ w : E3) :
    tensorSymbol lam ξ (symProd ξ w) (symProd ξ w) ≤
      4 * √2 * √lam / Real.exp 1 * ‖w‖ ^ 2 := by
  set A : ℝ := √(π / lam) * (lam / (Real.exp 1 * π ^ 2)) * ‖w‖ ^ 2 with hA
  have hAnn : 0 ≤ A := by positivity
  have hg : Integrable fun s : ℝ => A * (2 * Real.exp (-(1 / 2) * s ^ 2)) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2).const_mul A
  have hgint : ∫ s : ℝ, A * (2 * Real.exp (-(1 / 2) * s ^ 2)) = A * (2 * √(2 * π)) := by
    rw [integral_const_mul, integral_const_mul, integral_gaussian]
    congr 3; rw [div_div_eq_mul_div, div_one]; ring_nf
  have hinner : ∀ θ : ℝ, ∫ s : ℝ, symbolWeight lam ξ θ s *
      (tensorPair (symProd ξ w) (lineDir θ s) * tensorPair (symProd ξ w) (lineDir θ s)) ≤
        A * (2 * √(2 * π)) := by
    intro θ
    rw [← hgint]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun s => ?_) hg
      (Filter.Eventually.of_forall fun s => ?_)
    · have := symbolWeight_nonneg lam ξ θ s
      have h2 := mul_self_nonneg (tensorPair (symProd ξ w) (lineDir θ s))
      exact mul_nonneg this h2
    · simpa [hA, mul_assoc] using symProd_integrand_le hlam ξ w θ s
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  unfold tensorSymbol
  rw [intervalIntegral.integral_of_le h2pi]
  calc (∫ θ in Set.Ioc 0 (2 * π), ∫ s : ℝ, symbolWeight lam ξ θ s *
        (tensorPair (symProd ξ w) (lineDir θ s) * tensorPair (symProd ξ w) (lineDir θ s)))
      ≤ ∫ θ in Set.Ioc 0 (2 * π), A * (2 * √(2 * π)) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun θ => ?_)
          (integrableOn_const (by simp [ENNReal.mul_eq_top])) (Filter.Eventually.of_forall hinner)
        refine integral_nonneg fun s => ?_
        exact mul_nonneg (symbolWeight_nonneg lam ξ θ s) (mul_self_nonneg _)
    _ = 4 * √2 * √lam / Real.exp 1 * ‖w‖ ^ 2 := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le h2pi, sub_zero, smul_eq_mul, hA]
        have hl : √(π / lam) * lam = √π * √lam := by
          rw [Real.sqrt_div' π hlam.le]
          have := Real.mul_self_sqrt hlam.le
          field_simp
          nlinarith [Real.sqrt_pos.2 hlam]
        have h2 : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
        have hpi : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
        have hk : √(π / lam) * lam * √π = π * √lam := by
          rw [hl, mul_right_comm, hpi]
        have he : 0 < Real.exp 1 := Real.exp_pos 1
        have hp : 0 < π := Real.pi_pos
        rw [h2]
        calc 2 * π * (√(π / lam) * (lam / (Real.exp 1 * π ^ 2)) * ‖w‖ ^ 2 * (2 * (√2 * √π)))
            = 4 * √2 * ‖w‖ ^ 2 / (Real.exp 1 * π) * (√(π / lam) * lam * √π) := by
              field_simp; ring
          _ = _ := by rw [hk]; field_simp

/-- Ratio form: `Q_λ(ξ; ξ⊙w, ξ⊙w) · ‖ξ‖² ≤ (8√2 √λ / e) ‖ξ ⊙ w‖²_F`. -/
theorem tensorSymbol_symProd_mul_le {lam : ℝ} (hlam : 0 < lam) (ξ w : E3) :
    tensorSymbol lam ξ (symProd ξ w) (symProd ξ w) * ‖ξ‖ ^ 2 ≤
      8 * √2 * √lam / Real.exp 1 * frobSq (symProd ξ w) := by
  have h1 := tensorSymbol_symProd_le hlam ξ w
  have h2 := frobSq_symProd_ge ξ w
  have hK : 0 ≤ 4 * √2 * √lam / Real.exp 1 := by positivity
  have hξ : 0 ≤ ‖ξ‖ ^ 2 := by positivity
  calc tensorSymbol lam ξ (symProd ξ w) (symProd ξ w) * ‖ξ‖ ^ 2
      ≤ 4 * √2 * √lam / Real.exp 1 * ‖w‖ ^ 2 * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right h1 hξ
    _ = 8 * √2 * √lam / Real.exp 1 * (‖ξ‖ ^ 2 * ‖w‖ ^ 2 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ## The headline: no order `-1` ellipticity in the normal gauge -/

/-- **BR-10a: no uniform order `-1` lower bound for the frozen 2-tensor symbol on the normal
gauge.** At any fixed `λ > 0` there is
no `c > 0` such that `c ‖H‖²_F / √(λ + π² ‖ξ‖²) ≤ Q_λ(ξ; H, H)` for every frequency `ξ` and every
symmetric `H` in the normal gauge `H e₃ = 0`. Witness: `H = ξ ⊙ e₂` at `ξ = r e₁`, `r → ∞`. -/
theorem not_uniform_order_neg_one_normalGauge {lam : ℝ} (hlam : 0 < lam) :
    ¬ ∃ c > 0, ∀ ξ : E3, ∀ H : Matrix (Fin 3) (Fin 3) ℝ, H.IsSymm → IsNormalGauge H →
      c * frobSq H / √(lam + π ^ 2 * ‖ξ‖ ^ 2) ≤ tensorSymbol lam ξ H H := by
  rintro ⟨c, hc, hall⟩
  set K : ℝ := 4 * √2 * √lam / Real.exp 1 with hK
  have hKnn : 0 ≤ K := by positivity
  set B : ℝ := √(lam + 10) with hB
  have hBpos : 0 < B := Real.sqrt_pos.2 (by linarith)
  set r : ℝ := 2 * K * B / c + 1 with hr
  have hr1 : 1 ≤ r := by
    have : 0 ≤ 2 * K * B / c := by positivity
    linarith
  have hr0 : 0 < r := by linarith
  set ξ : E3 := !₂[r, 0, 0] with hξ
  set w : E3 := !₂[0, 1, 0] with hw
  have hξ2 : ξ 2 = 0 := by simp [hξ]
  have hw2 : w 2 = 0 := by simp [hw]
  have hsymm : (symProd ξ w).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, symProd]; ring
  have hH := hall ξ (symProd ξ w) hsymm (symProd_normalGauge hξ2 hw2)
  have hnξ : ‖ξ‖ ^ 2 = r ^ 2 := by rw [norm_sq_E3]; simp [hξ]
  have hnw : ‖w‖ ^ 2 = 1 := by rw [norm_sq_E3]; simp [hw]
  have hfrob : frobSq (symProd ξ w) = r ^ 2 / 2 := by
    rw [frobSq_symProd, hnξ, hnw]; simp [inner_E3, hξ, hw]
  have hup := tensorSymbol_symProd_le hlam ξ w
  rw [hnw, mul_one] at hup
  rw [hfrob, hnξ] at hH
  have hsq : √(lam + π ^ 2 * r ^ 2) ≤ B * r := by
    have hpi : π ^ 2 ≤ 10 := by
      have h := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (two_ne_zero)
      norm_num at h; linarith
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    have h1 : lam + π ^ 2 * r ^ 2 ≤ (lam + 10) * r ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hr2 hlam.le,
        mul_le_mul_of_nonneg_right hpi (sq_nonneg r)]
    calc √(lam + π ^ 2 * r ^ 2) ≤ √((lam + 10) * r ^ 2) := Real.sqrt_le_sqrt h1
      _ = B * r := by rw [Real.sqrt_mul (by linarith), Real.sqrt_sq hr0.le]
  have hSpos : 0 < √(lam + π ^ 2 * r ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hmain : c * (r ^ 2 / 2) ≤ K * (B * r) := by
    have := (div_le_iff₀ hSpos).1 (hH.trans hup)
    calc c * (r ^ 2 / 2) ≤ K * √(lam + π ^ 2 * r ^ 2) := this
      _ ≤ K * (B * r) := mul_le_mul_of_nonneg_left hsq hKnn
  -- `c r / 2 ≤ K B`, but `r > 2 K B / c`
  have h3 : c * r ≤ 2 * K * B := by nlinarith
  have h4 : 2 * K * B < c * r := by
    rw [hr, mul_add, mul_one, mul_div_cancel₀ _ hc.ne']; linarith
  linarith

end MathlibExt.Analysis.Scattering.Sym2TensorFrozenNormalSymbol3D
