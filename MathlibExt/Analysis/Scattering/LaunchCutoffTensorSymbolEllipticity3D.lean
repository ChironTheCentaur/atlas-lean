/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D
public import MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D

/-!
# Augmented ellipticity of a chord-model frozen 2-tensor symbol, launch-slope cut-off (BR-10f)

The 2-tensor counterpart of `BasePointCutoffFrozenEllipticity3D` (BR-11f). There the scalar
frozen operator is written in launch variables: rays `(t A (cos θ, sin θ), l t + α(θ) t²)`, launch
weight `e^{-l²/(2α(θ))} ψ(l)` and conjugation `e^{-(l t + α t²)}`; with `s = l + α t` its
symbol is `∫ bpWeight α ψ (θ, s, t) e^{2πi t ⟨D_A(θ,s), ξ⟩}`, `D_A(θ, s) = (A (cos θ, sin θ), s)`.
This file studies the CHORD MODEL for symmetric 2-tensors: as a quadratic form,
`Q_bp(ξ, H) = ∫ bpWeight α ψ (θ, s, t) e^{2πi t ⟨D_A, ξ⟩} ⟨H D_A, D_A⟩² dθ ds dt`
(`tensorBpSymbol`), where `D_A = (A e_θ, s)` is the CHORD direction of the ray between its two
ends. It is complex, since `ψ (s - α t)` is not even in `t`.

This is NOT the bent-ray tensor normal-operator symbol. The tensors are contracted with the
ray's tangents at the two ends, `D_∓ = (A e_θ, s ∓ α t)` (Stefanov–Uhlmann–Vasy 2018 §3, the
factors `S` and `S + 2α|Y|` at the initial slope `S`), giving `⟨H D₋, D₋⟩ ⟨H D₊, D₊⟩` in place of
`⟨H D_A, D_A⟩²`; that factor depends on `t` and is not a square. For the tangent factor the
inequality below is FALSE at `ξ = 0` for every `ψ`: with `s ∓ α t = l∓` the weight is
`ψ(l₋) e^{-(l₋² + l₊²)/(4α)}`, and for `H = e₁ ⊗ e₃ + e₃ ⊗ e₁` the `l₊` factor
`∫ e^{-l²/(4α)} 2 l (A e_θ)₁ dl` vanishes, so the form is `0` at `ξ = 0`, as is the penalty.
The tangent version needs the conjugated gauge penalty of SUV (`ξ` shifted by `i z` in the
normal direction); not done here.

## Main results
* `BendBounds.integrable_tensorBpIntegrand`: the integrand is absolutely integrable.
* `BendBounds.tensorBpSymbol_re_lower` (headline): for `α` continuous with `0 < α₀ ≤ α ≤ α₁`,
  an invertible frame `A` and a `C²` launch cut-off `ψ` equal to `1` on `[-S, S]` whose tail
  constant is small, for every `ξ ∈ ℝ³` and every symmetric `H`,
  `c / √(1 + ‖ξ‖²) · ‖H‖²_F ≤ Re Q_bp(ξ, H) + ‖H ξ‖² / (1 + ‖ξ‖²)^{3/2}`,
  `c = launchTensorConst α₀ α₁ A / 2 > 0` explicit.
* `exists_launch_cutoff_tensor_elliptic`: for every large `S` one `C_c^∞` cut-off, `1` on
  `[-S, S]` and `0` off `(-2S, 2S)`, works for all bendings `α₀ ≤ α ≤ α₁`.

## Proof
1. Split `ψ = 1 - (1 - ψ)`. The factor `⟨H D_A, D_A⟩²` does not depend on `t`, so the `ψ ≡ 1`
   part has the closed `t`-integral of `gaussian_t_integral`: it is the integral of
   `e^{-s²/(2α)} √(π/(α/2)) e^{-π²⟨D_A, ξ⟩²/(α/2)} ⟨H D_A, D_A⟩²`, the integrand of #1567's
   `anisoTensorForm (1/2) α` with the slope weight `e^{-s²/(2α)}`.
2. `e^{-s²/(2α)} ≥ e^{-18/α₀}` on `|s| ≤ 6`, the support of `gaussCutoff` with `S = 3`, so
   this part is at least `e^{-18/α₀}` times #1567's form with that cut-off, which #1567 bounds
   below (`aniso_cutoff_tensor_symbol_augmented_lower`, `λ = 1/2`, `κ = α`).
3. The removed part: at each `(θ, s)` it is `⟨H D_A, D_A⟩²` times #1545's scalar tail, which
   decays quadratically in `⟨D_A, ξ⟩`; with `⟨H D_A, D_A⟩² ≤ ‖H‖²_F (‖A‖²_F + s²)²` and #1545's
   average over `(θ, s)` it is at most a small multiple of `‖H‖²_F / √(1 + |Aᵀξ'|² + ξ₃²)`.
4. `det A ≠ 0` gives `1 + ‖ξ‖² ≤ F (1 + |Aᵀξ'|² + ξ₃²)`, so for a large radius the removed part
   is absorbed.

## Credits
Stefanov–Uhlmann–Vasy, *Inverting the local geodesic X-ray transform on tensors*, J. Anal. Math.
136 (2018), arXiv:1410.5145, Prop. 3.3 (the augmented operator, `M ∈ Ψ^{-3}`); Uhlmann–Vasy,
Invent. Math. 205 (2016), arXiv:1210.2084, §3 (Gaussian model, compact cut-offs, Lemma 3.6);
Vasy, arXiv:2012.14307, §3 (launch slopes at scale `√h`). The mathematics is known; this file
is its formalization in the frozen chord model, with our own elementary route and constants.

## Scope
* Chord model only (see above): the tangent correction is NOT done.
* Frozen model: `A`, `α` constant in the base point, `t ∈ ℝ`, no cap. Only `Re Q_bp` is bounded.
* The operator (Plancherel) form on Schwartz tensor fields is NOT done here.
* The radius `S` must be large, depending on `α₀, α₁, A`; nothing is claimed for small `S`.
* The constant `c`, the tail constant (through `√(1 + ‖A⁻¹‖²_F)` and `(‖A‖²_F + 16 α₁)²`), `S₀`
  and `ψ` all depend on `A`: unlike #1545, one cut-off does not serve every frame. Some
  dependence is forced, since every singular `A` fails (#1567 `not_lower_of_singular_frame`);
  uniformity on compact subsets of `GL₂(ℝ)` is not proved here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D

open MeasureTheory Real Set Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D

/-! ## Part 1: pointwise bounds -/

/-- `⟨H D_A, D_A⟩²` at a parameter `(θ, s, t)`; it does not depend on `t`. -/
def tensorFactor (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (θ s : ℝ) : ℝ :=
  bil H (anisoDir A θ s) (anisoDir A θ s) ^ 2

theorem tensorFactor_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (θ s : ℝ) : 0 ≤ tensorFactor A H θ s := sq_nonneg _

theorem continuous_tensorFactor (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous fun q : ℝ × ℝ => tensorFactor A H q.1 q.2 :=
  ((continuous_bil H).comp (continuous_anisoDir A)).pow 2

theorem norm_anisoDir_sq_le (A : Matrix (Fin 2) (Fin 2) ℝ) (θ s : ℝ) :
    ‖anisoDir A θ s‖ ^ 2 ≤ frobSq A + s ^ 2 := by
  rw [norm_sq_E3]
  simp only [anisoDir]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hcs := Real.cos_sq_add_sin_sq θ
  unfold frobSq
  nlinarith [sq_nonneg (A 0 0 * Real.sin θ - A 0 1 * Real.cos θ),
    sq_nonneg (A 1 0 * Real.sin θ - A 1 1 * Real.cos θ)]

theorem tensorFactor_le (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (θ s : ℝ) : tensorFactor A H θ s ≤ frob H * (frobSq A + s ^ 2) ^ 2 := by
  have h := bil_sq_le_frob H (anisoDir A θ s) (anisoDir A θ s)
  have hd := norm_anisoDir_sq_le A θ s
  have hf := frob_nonneg H
  have h0 : 0 ≤ ‖anisoDir A θ s‖ ^ 2 := sq_nonneg _
  unfold tensorFactor
  calc _ ≤ frob H * (‖anisoDir A θ s‖ ^ 2 * ‖anisoDir A θ s‖ ^ 2) := h
    _ ≤ frob H * ((frobSq A + s ^ 2) * (frobSq A + s ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hd hd h0 (h0.trans hd)) hf
    _ = _ := by ring

/-- A polynomial weight is dominated by a Gaussian of a quarter of the width:
`(G + s²)² ≤ (G + 8c)² e^{s²/(4c)}`. -/
theorem poly_le_exp {c G : ℝ} (hc : 0 < c) (hG : 0 ≤ G) (s : ℝ) :
    (G + s ^ 2) ^ 2 ≤ (G + 8 * c) ^ 2 * Real.exp (s ^ 2 / (4 * c)) := by
  have h8 := le_eight_mul_exp (s ^ 2 / c)
  have he : Real.exp (s ^ 2 / c / 8) = Real.exp (s ^ 2 / (8 * c)) := by
    congr 1; field_simp
  rw [he] at h8
  have hE1 : 1 ≤ Real.exp (s ^ 2 / (8 * c)) := Real.one_le_exp (by positivity)
  have hs : s ^ 2 ≤ 8 * c * Real.exp (s ^ 2 / (8 * c)) := by
    have := mul_le_mul_of_nonneg_left h8 hc.le
    rw [mul_div_cancel₀ _ hc.ne'] at this; linarith
  have h1 : G + s ^ 2 ≤ (G + 8 * c) * Real.exp (s ^ 2 / (8 * c)) := by nlinarith
  have hsq : Real.exp (s ^ 2 / (8 * c)) ^ 2 = Real.exp (s ^ 2 / (4 * c)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp; ring
  calc (G + s ^ 2) ^ 2 ≤ ((G + 8 * c) * Real.exp (s ^ 2 / (8 * c))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
    _ = _ := by rw [mul_pow, hsq]

/-- `‖ξ‖² ≤ F ‖Mᵀ ξ‖²` for an invertible frame, `F = invConst A`. -/
theorem norm_sq_le_liftT {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) (ξ : E3) :
    ‖ξ‖ ^ 2 ≤ invConst A * ‖liftT A ξ‖ ^ 2 := by
  have hd : 0 < A.det ^ 2 := by positivity
  set e0 := etaX A ξ with he0
  set e1 := etaY A ξ with he1
  have hx0 : ξ 0 * A.det = A 1 1 * e0 - A 1 0 * e1 := by
    rw [Matrix.det_fin_two, he0, he1, etaX, etaY]; ring
  have hx1 : ξ 1 * A.det = -(A 0 1) * e0 + A 0 0 * e1 := by
    rw [Matrix.det_fin_two, he0, he1, etaX, etaY]; ring
  have key : (A 1 1 * e0 - A 1 0 * e1) ^ 2 + (-(A 0 1) * e0 + A 0 0 * e1) ^ 2 ≤
      frobSq A * (e0 ^ 2 + e1 ^ 2) := by
    unfold frobSq
    nlinarith [sq_nonneg (A 1 1 * e1 + A 1 0 * e0), sq_nonneg (A 0 1 * e1 + A 0 0 * e0),
      sq_nonneg (A 0 0 * e0), sq_nonneg (A 1 1 * e1), sq_nonneg (A 0 1 * e0),
      sq_nonneg (A 1 0 * e1), sq_nonneg (A 0 0 * e1), sq_nonneg (A 1 1 * e0),
      sq_nonneg (A 0 1 * e1), sq_nonneg (A 1 0 * e0)]
  have hsum : (ξ 0 ^ 2 + ξ 1 ^ 2) * A.det ^ 2 ≤ frobSq A * (e0 ^ 2 + e1 ^ 2) := by
    calc (ξ 0 ^ 2 + ξ 1 ^ 2) * A.det ^ 2 = (ξ 0 * A.det) ^ 2 + (ξ 1 * A.det) ^ 2 := by ring
      _ ≤ _ := by rw [hx0, hx1]; exact key
  have h01 : ξ 0 ^ 2 + ξ 1 ^ 2 ≤ frobSq A / A.det ^ 2 * (e0 ^ 2 + e1 ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]; exact hsum
  have hF0 : 0 ≤ frobSq A / A.det ^ 2 := div_nonneg (by unfold frobSq; positivity) hd.le
  rw [norm_sq_E3, norm_sq_E3]
  simp only [liftT, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [← he0, ← he1]
  unfold invConst
  nlinarith [sq_nonneg e0, sq_nonneg e1, sq_nonneg (ξ 2), mul_nonneg hF0 (sq_nonneg (ξ 2))]

/-- `1 + ‖ξ‖² ≤ F · freqSq A ξ`. -/
theorem one_add_sq_le_freqSq {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) (ξ : E3) :
    1 + ‖ξ‖ ^ 2 ≤ invConst A * freqSq A ξ := by
  have h := norm_sq_le_liftT hA ξ
  have hF := one_le_invConst A
  have hl : ‖liftT A ξ‖ ^ 2 = etaX A ξ ^ 2 + etaY A ξ ^ 2 + ξ 2 ^ 2 := by
    rw [norm_sq_E3]; simp [liftT]
  rw [hl] at h
  unfold freqSq
  nlinarith

/-! ## Part 2: the symbol and its integrability -/

/-- The integrand of the 2-tensor symbol for a weight `W` in `(θ, s, t)`. -/
def tensorBpIntegrand (W : ℝ × ℝ × ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ × ℝ) : ℂ :=
  (W p : ℂ) * genPhase (anisoDir A) ξ p * (tensorFactor A H p.1 p.2.1 : ℂ)

/-- **The frozen 2-tensor symbol with the launch-slope cut-off**, as a quadratic form in `H`:
`Q_bp(ξ, H) = ∫ bpWeight α ψ (θ, s, t) e^{2πi t ⟨D_A, ξ⟩} ⟨H D_A, D_A⟩²`. -/
def tensorBpSymbol (α ψ : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) : ℂ :=
  ∫ p, tensorBpIntegrand (bpWeight α ψ) A ξ H p ∂paramMeasure

theorem exp_mul_exp_quarter {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Real.exp (-(1 / (2 * a)) * s ^ 2) * Real.exp (s ^ 2 / (4 * a)) =
      Real.exp (-(1 / (4 * a)) * s ^ 2) := by
  rw [← Real.exp_add]; congr 1; field_simp; ring

namespace BendBounds

variable {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
include hα

/-- The dominating function: `‖H‖²_F (‖A‖²_F + 8α₁)² e^{-s²/(4α₁)} e^{-α₀ t²/2}`. -/
theorem norm_tensorBpIntegrand_le {χ : ℝ → ℝ} (hχ0 : ∀ l, 0 ≤ χ l) (hχ1 : ∀ l, χ l ≤ 1)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ × ℝ) :
    ‖tensorBpIntegrand (bpWeight α χ) A ξ H p‖ ≤ frob H * (frobSq A + 8 * α₁) ^ 2 *
      (Real.exp (-(1 / (4 * α₁)) * p.2.1 ^ 2) * Real.exp (-(α₀ / 2) * p.2.2 ^ 2)) := by
  have h1 := hα.pos₁
  have hG : 0 ≤ frobSq A := by unfold frobSq; positivity
  have hW0 : 0 ≤ bpWeight α χ p := mul_nonneg (Real.exp_pos _).le (hχ0 _)
  have hW : bpWeight α χ p ≤
      Real.exp (-(1 / (2 * α₁)) * p.2.1 ^ 2) * Real.exp (-(α₀ / 2) * p.2.2 ^ 2) := by
    unfold bpWeight
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (hχ1 _)).trans (hα.gauss_le _ _ _)
  have hw := tensorFactor_le A H p.1 p.2.1
  have hP := poly_le_exp h1 hG p.2.1
  have hf := frob_nonneg H
  have hE := exp_mul_exp_quarter h1 p.2.1
  unfold tensorBpIntegrand
  rw [norm_mul, norm_mul, norm_genPhase, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hW0, Real.norm_of_nonneg (tensorFactor_nonneg A H _ _)]
  calc bpWeight α χ p * tensorFactor A H p.1 p.2.1
      ≤ (Real.exp (-(1 / (2 * α₁)) * p.2.1 ^ 2) * Real.exp (-(α₀ / 2) * p.2.2 ^ 2)) *
          (frob H * ((frobSq A + 8 * α₁) ^ 2 * Real.exp (p.2.1 ^ 2 / (4 * α₁)))) :=
        mul_le_mul hW (hw.trans (mul_le_mul_of_nonneg_left hP hf))
          (tensorFactor_nonneg A H _ _) (by positivity)
    _ = frob H * (frobSq A + 8 * α₁) ^ 2 * ((Real.exp (-(1 / (2 * α₁)) * p.2.1 ^ 2) *
          Real.exp (p.2.1 ^ 2 / (4 * α₁))) * Real.exp (-(α₀ / 2) * p.2.2 ^ 2)) := by ring
    _ = _ := by rw [hE]

theorem integrable_quarterGauss : Integrable (fun q : ℝ × ℝ =>
    Real.exp (-(1 / (4 * α₁)) * q.1 ^ 2) * Real.exp (-(α₀ / 2) * q.2 ^ 2)) :=
  (integrable_exp_neg_mul_sq (by have := hα.pos₁; positivity)).mul_prod
    (integrable_exp_neg_mul_sq (by have := hα.pos; positivity))

theorem continuous_tensorBpIntegrand {χ : ℝ → ℝ} (hχc : Continuous χ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (tensorBpIntegrand (bpWeight α χ) A ξ H) := by
  have hw : Continuous fun p : ℝ × ℝ × ℝ => tensorFactor A H p.1 p.2.1 := by
    have e : (fun p : ℝ × ℝ × ℝ => tensorFactor A H p.1 p.2.1) =
        (fun q : ℝ × ℝ => tensorFactor A H q.1 q.2) ∘ (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) := rfl
    rw [e]
    exact (continuous_tensorFactor A H).comp (continuous_fst.prodMk continuous_snd.fst)
  have hW := hα.continuous_bpWeight hχc
  have hP := continuous_genPhase (continuous_anisoDir A) ξ
  unfold tensorBpIntegrand
  refine Continuous.mul (Continuous.mul ?_ hP) ?_
  · exact Complex.continuous_ofReal.comp hW
  · exact Complex.continuous_ofReal.comp hw

/-- The integrand is absolutely integrable, so `Q_bp` is a genuine integral. -/
theorem integrable_tensorBpIntegrand {χ : ℝ → ℝ} (hχc : Continuous χ) (hχ0 : ∀ l, 0 ≤ χ l)
    (hχ1 : ∀ l, χ l ≤ 1) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Integrable (tensorBpIntegrand (bpWeight α χ) A ξ H) paramMeasure := by
  have hb := ((integrable_const (μ := volume.restrict (Ioc (0 : ℝ) (2 * π))) (1 : ℝ)).mul_prod
    (integrable_quarterGauss hα)).const_mul (frob H * (frobSq A + 8 * α₁) ^ 2)
  refine hb.mono' (continuous_tensorBpIntegrand hα hχc A ξ H).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [one_mul]
  exact norm_tensorBpIntegrand_le hα hχ0 hχ1 A ξ H p

/-- Integrability at one angle. -/
theorem integrable_tensor_section {χ : ℝ → ℝ} (hχc : Continuous χ) (hχ0 : ∀ l, 0 ≤ χ l)
    (hχ1 : ∀ l, χ l ≤ 1) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (θ : ℝ) : Integrable fun q : ℝ × ℝ => tensorBpIntegrand (bpWeight α χ) A ξ H (θ, q) := by
  refine ((integrable_quarterGauss hα).const_mul (frob H * (frobSq A + 8 * α₁) ^ 2)).mono'
    ((continuous_tensorBpIntegrand hα hχc A ξ H).comp
      (by fun_prop : Continuous fun q : ℝ × ℝ => (θ, q))).aestronglyMeasurable
    (Eventually.of_forall fun q => norm_tensorBpIntegrand_le hα hχ0 hχ1 A ξ H (θ, q))

end BendBounds

/-! ## Part 3: the `ψ ≡ 1` part is #1567's form -/

/-- The `ψ ≡ 1` part after the `t`-integral, at `(θ, s)`. -/
def gaussTensorIntegrand (α : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.exp (-(q.2 ^ 2 / (2 * α q.1))) * (√(π / (1 / 2 * α q.1)) *
    Real.exp (-π ^ 2 * inner ℝ (anisoDir A q.1 q.2) ξ ^ 2 / (1 / 2 * α q.1))) *
    tensorFactor A H q.1 q.2

/-- The `e^{-18/α₀}` that the slope weight loses on `|s| ≤ 6`. -/
def slopeLoss (α₀ : ℝ) : ℝ := Real.exp (-(18 / α₀))

/-- `gaussCutoff` with `S = 3`. -/
abbrev cut3 : ℝ → ℝ := gaussCutoff (by norm_num : (0 : ℝ) < 3)

namespace BendBounds

variable {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
include hα

omit hα in
theorem gaussTensorIntegrand_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (q : ℝ × ℝ) : 0 ≤ gaussTensorIntegrand α A ξ H q := by
  unfold gaussTensorIntegrand
  have := tensorFactor_nonneg A H q.1 q.2
  positivity

/-- The `t`-integral of the `ψ ≡ 1` part at `(θ, s)`. -/
theorem integral_t_gauss (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (θ s : ℝ) :
    ∫ t : ℝ, tensorBpIntegrand (bpWeight α fun _ => 1) A ξ H (θ, s, t) =
      (gaussTensorIntegrand α A ξ H (θ, s) : ℂ) := by
  have ha := hα.pos' θ
  set a := α θ with hadef
  set m := inner ℝ (anisoDir A θ s) ξ with hm
  set c : ℝ := Real.exp (-(s ^ 2 / (2 * a))) * tensorFactor A H θ s with hc
  have hg := gaussian_t_integral (lam := 1 / 2 * a) (by positivity) m
  have e : ∀ t : ℝ, tensorBpIntegrand (bpWeight α fun _ => 1) A ξ H (θ, s, t) =
      (c : ℂ) * (((Real.exp (-(1 / 2 * a) * t ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * (t * m))) := by
    intro t
    have hx : Real.exp (-(s ^ 2 / (2 * a)) - a / 2 * t ^ 2) =
        Real.exp (-(s ^ 2 / (2 * a))) * Real.exp (-(1 / 2 * a) * t ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [tensorBpIntegrand, bpWeight, genPhase, mul_one]
    rw [← hadef, hx, hc, ← hm]
    push_cast; ring
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul, hg, hc]
  unfold gaussTensorIntegrand
  simp only
  rw [← hadef, ← hm]
  push_cast; ring

theorem continuous_gaussTensorIntegrand (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) : Continuous (gaussTensorIntegrand α A ξ H) := by
  have hc := hα.cont
  have h0 : ∀ q : ℝ × ℝ, 2 * α q.1 ≠ 0 := fun q => by have := hα.pos' q.1; positivity
  have h1 : ∀ q : ℝ × ℝ, 1 / 2 * α q.1 ≠ 0 := fun q => by have := hα.pos' q.1; positivity
  have hi : Continuous fun q : ℝ × ℝ => inner ℝ (anisoDir A q.1 q.2) ξ :=
    (continuous_anisoDir A).inner continuous_const
  have hL : Continuous fun q : ℝ × ℝ => 1 / 2 * α q.1 :=
    continuous_const.mul (hc.comp continuous_fst)
  have h2 : Continuous fun q : ℝ × ℝ => Real.exp (-(q.2 ^ 2 / (2 * α q.1))) :=
    Real.continuous_exp.comp ((continuous_snd.pow 2).div
      (continuous_const.mul (hc.comp continuous_fst)) h0).neg
  have h3 : Continuous fun q : ℝ × ℝ => √(π / (1 / 2 * α q.1)) :=
    (continuous_const.div hL h1).sqrt
  have h4 : Continuous fun q : ℝ × ℝ =>
      Real.exp (-π ^ 2 * inner ℝ (anisoDir A q.1 q.2) ξ ^ 2 / (1 / 2 * α q.1)) :=
    Real.continuous_exp.comp ((continuous_const.mul (hi.pow 2)).div hL h1)
  exact (h2.mul (h3.mul h4)).mul (continuous_tensorFactor A H)

theorem integrable_gaussTensorIntegrand (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) : Integrable (gaussTensorIntegrand α A ξ H) angleMeasure := by
  have h1 := hα.pos₁
  have hp := hα.pos
  have hG : 0 ≤ frobSq A := by unfold frobSq; positivity
  have hb := ((integrable_const (μ := volume.restrict (Ioc (0 : ℝ) (2 * π))) (1 : ℝ)).mul_prod
    (integrable_exp_neg_mul_sq (b := 1 / (4 * α₁)) (by positivity))).const_mul
    (√(π / (1 / 2 * α₀)) * (frob H * (frobSq A + 8 * α₁) ^ 2))
  refine hb.mono' (continuous_gaussTensorIntegrand hα A ξ H).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (gaussTensorIntegrand_nonneg A ξ H q), one_mul]
  have ha := hα.pos' q.1
  have hE1 : Real.exp (-(q.2 ^ 2 / (2 * α q.1))) ≤ Real.exp (-(1 / (2 * α₁)) * q.2 ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    have : 1 / (2 * α₁) * q.2 ^ 2 ≤ q.2 ^ 2 / (2 * α q.1) := by
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hα.hi q.1])
    linarith
  have hS : √(π / (1 / 2 * α q.1)) ≤ √(π / (1 / 2 * α₀)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      (by linarith [hα.lo q.1]))
  have hE2 : Real.exp (-π ^ 2 * inner ℝ (anisoDir A q.1 q.2) ξ ^ 2 / (1 / 2 * α q.1)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ π ^ 2 * inner ℝ (anisoDir A q.1 q.2) ξ ^ 2 / (1 / 2 * α q.1) := by positivity
    rw [neg_mul, neg_div]; linarith
  have hw := tensorFactor_le A H q.1 q.2
  have hP := poly_le_exp h1 hG q.2
  have hE := exp_mul_exp_quarter h1 q.2
  have hf := frob_nonneg H
  unfold gaussTensorIntegrand
  calc Real.exp (-(q.2 ^ 2 / (2 * α q.1))) * (√(π / (1 / 2 * α q.1)) *
        Real.exp (-π ^ 2 * inner ℝ (anisoDir A q.1 q.2) ξ ^ 2 / (1 / 2 * α q.1))) *
        tensorFactor A H q.1 q.2
      ≤ Real.exp (-(1 / (2 * α₁)) * q.2 ^ 2) * (√(π / (1 / 2 * α₀)) * 1) *
          (frob H * ((frobSq A + 8 * α₁) ^ 2 * Real.exp (q.2 ^ 2 / (4 * α₁)))) := by
        refine mul_le_mul (mul_le_mul hE1 (mul_le_mul hS hE2 (by positivity) (by positivity))
          (by positivity) (by positivity)) (hw.trans (mul_le_mul_of_nonneg_left hP hf))
          (tensorFactor_nonneg A H _ _) (by positivity)
    _ = √(π / (1 / 2 * α₀)) * (frob H * (frobSq A + 8 * α₁) ^ 2) *
          (Real.exp (-(1 / (2 * α₁)) * q.2 ^ 2) * Real.exp (q.2 ^ 2 / (4 * α₁))) := by ring
    _ = _ := by rw [hE]

/-- **The `ψ ≡ 1` part of the symbol** is the real integral of `gaussTensorIntegrand`. -/
theorem tensorGauss_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    ∫ p, tensorBpIntegrand (bpWeight α fun _ => 1) A ξ H p ∂paramMeasure =
      ((∫ q, gaussTensorIntegrand α A ξ H q ∂angleMeasure : ℝ) : ℂ) := by
  have hi1 := integrable_tensorBpIntegrand hα continuous_const (fun _ => zero_le_one)
    (fun _ => le_rfl) A ξ H
  have hgi := integrable_gaussTensorIntegrand hα A ξ H
  have hθ : ∀ θ : ℝ, ∫ q : ℝ × ℝ, tensorBpIntegrand (bpWeight α fun _ => 1) A ξ H (θ, q) =
      ((∫ s : ℝ, gaussTensorIntegrand α A ξ H (θ, s) : ℝ) : ℂ) := by
    intro θ
    have hsec := integrable_tensor_section hα continuous_const (fun _ => zero_le_one)
      (fun _ => le_rfl) A ξ H θ
    rw [Measure.volume_eq_prod, integral_prod _ hsec]
    simp_rw [integral_t_gauss hα A ξ H θ]
    rw [integral_complex_ofReal]
  unfold paramMeasure at hi1 ⊢
  unfold angleMeasure at hgi ⊢
  rw [integral_prod _ hi1]
  simp_rw [hθ]
  rw [integral_complex_ofReal, integral_prod _ hgi]

/-- Pointwise, the `ψ ≡ 1` part dominates `e^{-18/α₀}` times #1567's integrand with `λ = 1/2`,
`κ = α` and the cut-off `gaussCutoff` of radius `3`. -/
theorem slopeLoss_mul_le (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (q : ℝ × ℝ) :
    slopeLoss α₀ * anisoIntegrand (1 / 2) α cut3 A ξ H q ≤ gaussTensorIntegrand α A ξ H q := by
  have hp := hα.pos
  have ha := hα.pos' q.1
  have hadm := anisoAdm_gaussCutoff (lam := 1 / 2) (by norm_num) hα.cont hp hα.lo hα.hi
    (S := 3) (by norm_num)
  have hχ0 := hadm.χ_nonneg q.2
  have hχ1 : cut3 q.2 ≤ 1 := (hadm.χ_le q.2).trans
    (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg q.2]))
  have hkey : slopeLoss α₀ * cut3 q.2 ≤ Real.exp (-(q.2 ^ 2 / (2 * α q.1))) := by
    rcases le_or_gt 6 |q.2| with hs | hs
    · rw [show cut3 q.2 = 0 from gaussCutoff_eq_zero _ (by linarith), mul_zero]
      exact (Real.exp_pos _).le
    · have hs2 : q.2 ^ 2 ≤ 36 := by
        have := sq_abs q.2
        nlinarith [abs_nonneg q.2]
      have hle : q.2 ^ 2 / (2 * α q.1) ≤ 18 / α₀ := by
        rw [div_le_div_iff₀ (by positivity) hp]
        nlinarith [hα.lo q.1, sq_nonneg q.2]
      calc slopeLoss α₀ * cut3 q.2 ≤ slopeLoss α₀ * 1 :=
            mul_le_mul_of_nonneg_left hχ1 (Real.exp_pos _).le
        _ = Real.exp (-(18 / α₀)) := by rw [slopeLoss, mul_one]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hY : 0 ≤ (√(π / (1 / 2 * α q.1)) *
      Real.exp (-π ^ 2 * inner ℝ (anisoDir A q.1 q.2) ξ ^ 2 / (1 / 2 * α q.1))) *
      tensorFactor A H q.1 q.2 := by
    have := tensorFactor_nonneg A H q.1 q.2; positivity
  unfold anisoIntegrand gaussTensorIntegrand
  calc slopeLoss α₀ * (cut3 q.2 * (√(π / (1 / 2 * α q.1)) *
        Real.exp (-π ^ 2 * inner ℝ (anisoDir A q.1 q.2) ξ ^ 2 / (1 / 2 * α q.1))) *
        bil H (anisoDir A q.1 q.2) (anisoDir A q.1 q.2) ^ 2)
      = (slopeLoss α₀ * cut3 q.2) * ((√(π / (1 / 2 * α q.1)) *
        Real.exp (-π ^ 2 * inner ℝ (anisoDir A q.1 q.2) ξ ^ 2 / (1 / 2 * α q.1))) *
        tensorFactor A H q.1 q.2) := by unfold tensorFactor; ring
    _ ≤ Real.exp (-(q.2 ^ 2 / (2 * α q.1))) * ((√(π / (1 / 2 * α q.1)) *
        Real.exp (-π ^ 2 * inner ℝ (anisoDir A q.1 q.2) ξ ^ 2 / (1 / 2 * α q.1))) *
        tensorFactor A H q.1 q.2) := mul_le_mul_of_nonneg_right hkey hY
    _ = _ := by ring

theorem slopeLoss_mul_form_le (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) :
    slopeLoss α₀ * anisoTensorForm (1 / 2) α cut3 A ξ H ≤
      ∫ q, gaussTensorIntegrand α A ξ H q ∂angleMeasure := by
  have hadm := anisoAdm_gaussCutoff (lam := 1 / 2) (by norm_num) hα.cont hα.pos hα.lo hα.hi
    (S := 3) (by norm_num)
  have hi := AnisoCutoffTensorSymbolEllipticity3D.AnisoAdm.integrable_anisoIntegrand hadm A ξ H
  unfold anisoTensorForm
  rw [← integral_const_mul]
  exact integral_mono (hi.const_mul _) (integrable_gaussTensorIntegrand hα A ξ H)
    fun q => slopeLoss_mul_le hα A ξ H q

end BendBounds

/-! ## Part 4: the part removed by the launch cut-off -/

theorem exp_mul_exp_eighth {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Real.exp (-(1 / (4 * a)) * s ^ 2) * Real.exp (s ^ 2 / (8 * a)) =
      Real.exp (-(1 / (8 * a)) * s ^ 2) := by
  rw [← Real.exp_add]; congr 1; field_simp; ring

/-- Constant of the removed part, besides #1545's `tailConst`:
`(‖A‖²_F + 16 α₁)² · decayConst (1/(8α₁)) · √F`. -/
def tensorTailConst (α₁ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (frobSq A + 16 * α₁) ^ 2 * decayConst (1 / (8 * α₁)) * √(invConst A)

namespace BendBounds

variable {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
include hα

/-- The removed part at one `(θ, s)`. -/
theorem norm_tail_slope_le (h : SlopeCutoff S M ψ) (hS : 0 ≤ S) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) (θ s : ℝ) :
    ‖∫ t : ℝ, tensorBpIntegrand (bpWeight α fun l => 1 - ψ l) A ξ H (θ, s, t)‖ ≤
      tailConst α₀ α₁ S M * (frob H * (frobSq A + 16 * α₁) ^ 2) *
        decayProfile (1 / (8 * α₁)) (etaX A ξ) (etaY A ξ) (ξ 2) (θ, s) := by
  have h1 := hα.pos₁
  have hG : 0 ≤ frobSq A := by unfold frobSq; positivity
  have hT : 0 ≤ tailConst α₀ α₁ S M := by
    have := h.M_nonneg; unfold tailConst tailPoly; positivity
  set a := α θ with hadef
  set m := inner ℝ (anisoDir A θ s) ξ with hm
  set w := tensorFactor A H θ s with hw
  have e : ∀ t : ℝ, tensorBpIntegrand (bpWeight α fun l => 1 - ψ l) A ξ H (θ, s, t) =
      (w : ℂ) * (((Real.exp (-(s ^ 2 / (2 * a)) - a / 2 * t ^ 2) * (1 - ψ (s - a * t)) : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * (t * m))) := by
    intro t
    simp only [tensorBpIntegrand, bpWeight, genPhase]
    rw [← hadef, ← hm, ← hw]
    ring
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (tensorFactor_nonneg A H θ s)]
  have ht := norm_tail_integral_le h hS hα.pos (hα.lo θ) (hα.hi θ) s m
  have hwle := (tensorFactor_le A H θ s).trans
    (mul_le_mul_of_nonneg_left (poly_le_exp (c := 2 * α₁) (by positivity) hG s) (frob_nonneg H))
  have hE := exp_mul_exp_eighth h1 s
  have hm' : m = etaDir (etaX A ξ) (etaY A ξ) θ + s * ξ 2 := by
    rw [hm, inner_anisoDir, etaDir]
  have hden : 0 < 1 + (2 * π * m) ^ 2 := by positivity
  calc w * ‖∫ t : ℝ, ((Real.exp (-(s ^ 2 / (2 * a)) - a / 2 * t ^ 2) * (1 - ψ (s - a * t)) : ℝ) :
        ℂ) * Complex.exp (2 * π * Complex.I * (t * m))‖
      ≤ (frob H * ((frobSq A + 8 * (2 * α₁)) ^ 2 * Real.exp (s ^ 2 / (4 * (2 * α₁))))) *
          (tailConst α₀ α₁ S M * (Real.exp (-(1 / (4 * α₁)) * s ^ 2) /
            (1 + (2 * π * m) ^ 2))) :=
        mul_le_mul hwle ht (norm_nonneg _) (by have := frob_nonneg H; positivity)
    _ = tailConst α₀ α₁ S M * (frob H * (frobSq A + 16 * α₁) ^ 2) *
          ((Real.exp (-(1 / (4 * α₁)) * s ^ 2) * Real.exp (s ^ 2 / (8 * α₁))) /
            (1 + (2 * π * m) ^ 2)) := by
        rw [show 8 * (2 * α₁) = 16 * α₁ by ring, show 4 * (2 * α₁) = 8 * α₁ by ring]; ring
    _ = _ := by rw [hE, decayProfile, hm']

/-- **The part removed by the launch cut-off** is at most a small multiple of
`‖H‖²_F / √(1 + |Aᵀξ'|² + ξ₃²)`. -/
theorem norm_tensorTail_le (h : SlopeCutoff S M ψ) (hS : 0 ≤ S) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖∫ p, tensorBpIntegrand (bpWeight α fun l => 1 - ψ l) A ξ H p ∂paramMeasure‖ ≤
      tailConst α₀ α₁ S M * (frob H * (frobSq A + 16 * α₁) ^ 2) *
        decayConst (1 / (8 * α₁)) / √(freqSq A ξ) := by
  have h1 := hα.pos₁
  have hψc := h.smooth.continuous
  have hη0 : ∀ l, 0 ≤ 1 - ψ l := fun l => by linarith [h.le_one l]
  have hη1 : ∀ l, 1 - ψ l ≤ 1 := fun l => by linarith [h.nonneg l]
  have hi2 := integrable_tensorBpIntegrand hα (χ := fun l => 1 - ψ l)
    (continuous_const.sub hψc) hη0 hη1 A ξ H
  have hT : 0 ≤ tailConst α₀ α₁ S M := by
    have := h.M_nonneg; unfold tailConst tailPoly; positivity
  set K := tailConst α₀ α₁ S M * (frob H * (frobSq A + 16 * α₁) ^ 2) with hK
  have hK0 : 0 ≤ K := by have := frob_nonneg H; positivity
  have hdi := integrable_decayProfile (p := 1 / (8 * α₁)) (by positivity)
    (etaX A ξ) (etaY A ξ) (ξ 2)
  have hθ : ∀ θ : ℝ,
      ‖∫ q : ℝ × ℝ, tensorBpIntegrand (bpWeight α fun l => 1 - ψ l) A ξ H (θ, q)‖ ≤
        K * ∫ s : ℝ, decayProfile (1 / (8 * α₁)) (etaX A ξ) (etaY A ξ) (ξ 2) (θ, s) := by
    intro θ
    have hsec := integrable_tensor_section hα (χ := fun l => 1 - ψ l)
      (continuous_const.sub hψc) hη0 hη1 A ξ H θ
    rw [Measure.volume_eq_prod, integral_prod _ hsec, ← MeasureTheory.integral_const_mul]
    refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun s =>
      norm_tail_slope_le hα h hS A ξ H θ s)
    refine Integrable.const_mul ?_ _
    refine (integrable_exp_neg_mul_sq (b := 1 / (8 * α₁)) (by positivity)).mono' ?_
      (Eventually.of_forall fun s => ?_)
    · unfold decayProfile
      exact (Continuous.div (by fun_prop) (by fun_prop)
        fun q => by positivity).aestronglyMeasurable
    · unfold decayProfile
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_self (Real.exp_pos _).le (by
        linarith [sq_nonneg (2 * π * (etaDir (etaX A ξ) (etaY A ξ) θ + s * ξ 2))])
  unfold paramMeasure at hi2 ⊢
  rw [integral_prod _ hi2]
  refine (norm_integral_le_of_norm_le (hdi.integral_prod_left.const_mul K)
    (Eventually.of_forall hθ)).trans ?_
  rw [MeasureTheory.integral_const_mul, ← integral_prod _ hdi, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (integral_decayProfile_le (by positivity) _ _ _) hK0

end BendBounds

/-! ## Part 5: the headline -/

/-- The constant of the launch-slope tensor bound (before halving):
`e^{-18/α₀} · anisoConst (1/2) α₀ α₁ A / π`, with #1567's `anisoConst`. -/
def launchTensorConst (α₀ α₁ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  slopeLoss α₀ * anisoConst (1 / 2) α₀ α₁ A / π

theorem launchTensorConst_pos {α₀ α₁ : ℝ} (h0 : 0 < α₀) (h01 : α₀ ≤ α₁)
    (A : Matrix (Fin 2) (Fin 2) ℝ) : 0 < launchTensorConst α₀ α₁ A := by
  unfold launchTensorConst slopeLoss
  have := anisoConst_pos (lam := 1 / 2) (by norm_num) h0 (h0.trans_le h01) A
  positivity

theorem tensorTailConst_nonneg {α₁ : ℝ} (h1 : 0 < α₁) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ tensorTailConst α₁ A := by
  unfold tensorTailConst decayConst
  positivity

theorem sqrt_half_le (X : ℝ) : √(1 / 2 + π ^ 2 * X ^ 2) ≤ π * √(1 + X ^ 2) := by
  have hpi : 1 < π := by linarith [Real.pi_gt_three]
  calc √(1 / 2 + π ^ 2 * X ^ 2) ≤ √(π ^ 2 * (1 + X ^ 2)) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg X])
    _ = π * √(1 + X ^ 2) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]

namespace BendBounds

variable {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
include hα

/-- `Q_bp = (ψ ≡ 1 part) − (removed part)`. -/
theorem tensorBpSymbol_split (h : SlopeCutoff S M ψ) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorBpSymbol α ψ A ξ H =
      ((∫ q, gaussTensorIntegrand α A ξ H q ∂angleMeasure : ℝ) : ℂ) -
        ∫ p, tensorBpIntegrand (bpWeight α fun l => 1 - ψ l) A ξ H p ∂paramMeasure := by
  have hψc := h.smooth.continuous
  have hi1 := integrable_tensorBpIntegrand hα continuous_const (fun _ => zero_le_one)
    (fun _ => le_rfl) A ξ H
  have hi2 := integrable_tensorBpIntegrand hα (χ := fun l => 1 - ψ l)
    (continuous_const.sub hψc) (fun l => by linarith [h.le_one l])
    (fun l => by linarith [h.nonneg l]) A ξ H
  rw [← tensorGauss_eq hα A ξ H, ← integral_sub hi1 hi2]
  unfold tensorBpSymbol
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [tensorBpIntegrand, bpWeight]; push_cast; ring

/-- **BR-10f: augmented ellipticity of the frozen 2-tensor symbol with a launch-slope cut-off.**
For a bending `α` with `0 < α₀ ≤ α ≤ α₁`, an INVERTIBLE frame `A`, and a `C²` launch cut-off `ψ`,
`1` on `[-S, S]`, whose tail constant is small (`hsmall`): for every `ξ ∈ ℝ³` and every
symmetric `H`,
`c / √(1 + ‖ξ‖²) · ‖H‖²_F ≤ Re Q_bp(ξ, H) + ‖H ξ‖² / (1 + ‖ξ‖²)^{3/2}`,
`c = launchTensorConst α₀ α₁ A / 2 > 0`. -/
theorem tensorBpSymbol_re_lower (h : SlopeCutoff S M ψ) (hS : 0 ≤ S)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    (hsmall : tailConst α₀ α₁ S M * tensorTailConst α₁ A ≤ launchTensorConst α₀ α₁ A / 2)
    {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsSymm) (ξ : E3) :
    launchTensorConst α₀ α₁ A / 2 / √(1 + ‖ξ‖ ^ 2) * frob H ≤
      (tensorBpSymbol α ψ A ξ H).re + mulVecSq H ξ / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) := by
  have hp := hα.pos
  have h1 := hα.pos₁
  have h01 : α₀ ≤ α₁ := (hα.lo 0).trans (hα.hi 0)
  set X := ‖ξ‖ with hX
  set Wv := √(1 + X ^ 2) with hWv
  have hWv0 : 0 < Wv := Real.sqrt_pos.2 (by positivity)
  set pen := mulVecSq H ξ / ((1 + X ^ 2) * √(1 + X ^ 2)) with hpen
  have hpen0 : 0 ≤ pen := by
    rw [hpen]; unfold mulVecSq; positivity
  have hf := frob_nonneg H
  set L := launchTensorConst α₀ α₁ A with hL
  have hL0 : 0 < L := launchTensorConst_pos hp h01 A
  set c₁ := anisoConst (1 / 2) α₀ α₁ A with hc₁
  have hc₁0 : 0 < c₁ := anisoConst_pos (lam := 1 / 2) (by norm_num) hp h1 A
  set r₀ := slopeLoss α₀ with hr₀
  have hr₀0 : 0 < r₀ := Real.exp_pos _
  have hr₀1 : r₀ ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  -- the `ψ ≡ 1` part
  set Qg := ∫ q, gaussTensorIntegrand α A ξ H q ∂angleMeasure with hQg
  have hQ := slopeLoss_mul_form_le hα A ξ H
  rw [← hr₀, ← hQg] at hQ
  have h67 := aniso_cutoff_tensor_symbol_augmented_lower (lam := 1 / 2) (κ := α) (by norm_num)
    hα.cont hp hα.lo hα.hi hA hH ξ
  rw [← hc₁, ← hX] at h67
  have hsq := sqrt_half_le X
  have hW1 : 0 < √(1 / 2 + π ^ 2 * X ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hmain : L / Wv * frob H ≤ Qg + pen := by
    have e1 : L / Wv * frob H = r₀ * (c₁ / (π * Wv) * frob H) := by
      rw [hL, launchTensorConst, ← hr₀, ← hc₁]; field_simp
    have e2 : c₁ / (π * Wv) * frob H ≤ c₁ / √(1 / 2 + π ^ 2 * X ^ 2) * frob H :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hc₁0.le hW1 (by rw [hWv]; exact hsq)) hf
    have hpen' : r₀ * pen ≤ pen := mul_le_of_le_one_left hpen0 hr₀1
    calc L / Wv * frob H = r₀ * (c₁ / (π * Wv) * frob H) := e1
      _ ≤ r₀ * (c₁ / √(1 / 2 + π ^ 2 * X ^ 2) * frob H) :=
          mul_le_mul_of_nonneg_left e2 hr₀0.le
      _ ≤ r₀ * (anisoTensorForm (1 / 2) α cut3 A ξ H + pen) :=
          mul_le_mul_of_nonneg_left h67 hr₀0.le
      _ = r₀ * anisoTensorForm (1 / 2) α cut3 A ξ H + r₀ * pen := by ring
      _ ≤ Qg + pen := add_le_add hQ hpen'
  -- the removed part
  set Tl := ∫ p, tensorBpIntegrand (bpWeight α fun l => 1 - ψ l) A ξ H p ∂paramMeasure with hTl
  have hT := norm_tensorTail_le hα h hS A ξ H
  rw [← hTl] at hT
  have hfreq := one_add_sq_le_freqSq hA ξ
  rw [← hX] at hfreq
  have hFq : 0 < freqSq A ξ := freqSq_pos A ξ
  have hF1 := one_le_invConst A
  have hsF : 0 < √(invConst A) := Real.sqrt_pos.2 (by linarith)
  have hsQ : 0 < √(freqSq A ξ) := Real.sqrt_pos.2 hFq
  have hWle : Wv ≤ √(invConst A) * √(freqSq A ξ) := by
    rw [hWv, ← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt hfreq
  have hinv : 1 / √(freqSq A ξ) ≤ √(invConst A) / Wv := by
    rw [div_le_div_iff₀ hsQ hWv0]; linarith
  have hTc : 0 ≤ tailConst α₀ α₁ S M := by
    have := h.M_nonneg; unfold tailConst tailPoly; positivity
  have hTl' : ‖Tl‖ ≤ L / 2 / Wv * frob H := by
    have hdc : 0 ≤ decayConst (1 / (8 * α₁)) := by unfold decayConst; positivity
    calc ‖Tl‖ ≤ tailConst α₀ α₁ S M * (frob H * (frobSq A + 16 * α₁) ^ 2) *
          decayConst (1 / (8 * α₁)) / √(freqSq A ξ) := hT
      _ = tailConst α₀ α₁ S M * (frob H * (frobSq A + 16 * α₁) ^ 2) *
          decayConst (1 / (8 * α₁)) * (1 / √(freqSq A ξ)) := by ring
      _ ≤ tailConst α₀ α₁ S M * (frob H * (frobSq A + 16 * α₁) ^ 2) *
          decayConst (1 / (8 * α₁)) * (√(invConst A) / Wv) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = tailConst α₀ α₁ S M * tensorTailConst α₁ A / Wv * frob H := by
          unfold tensorTailConst; ring
      _ ≤ L / 2 / Wv * frob H :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsmall hWv0.le) hf
  -- assembly
  have hsplit := tensorBpSymbol_split hα h A ξ H
  rw [← hQg, ← hTl] at hsplit
  have hre : (tensorBpSymbol α ψ A ξ H).re = Qg - Tl.re := by
    rw [hsplit, Complex.sub_re, Complex.ofReal_re]
  have hTre : Tl.re ≤ ‖Tl‖ := Complex.re_le_norm Tl
  rw [hre]
  have e3 : L / 2 / Wv * frob H = L / Wv * frob H - L / 2 / Wv * frob H := by ring
  linarith

end BendBounds

/-- **BR-10f with an explicit `C_c^∞` cut-off.** For every large radius `S` there is one smooth
cut-off `ψ`, `1` on `[-S, S]` and `0` off `(-2S, 2S)`, that gives the augmented bound for every
bending `α₀ ≤ α ≤ α₁`, every symmetric `H` and every `ξ`, for the given invertible frame `A`. -/
theorem exists_launch_cutoff_tensor_elliptic {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (h01 : α₀ ≤ α₁)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
      (∀ l, |l| ≤ S → ψ l = 1) ∧ (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧
      ∀ α : ℝ → ℝ, BendBounds α₀ α₁ α → ∀ (H : Matrix (Fin 3) (Fin 3) ℝ), H.IsSymm → ∀ ξ : E3,
        launchTensorConst α₀ α₁ A / 2 / √(1 + ‖ξ‖ ^ 2) * frob H ≤
          (tensorBpSymbol α ψ A ξ H).re + mulVecSq H ξ / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) := by
  have hα₁ : 0 < α₁ := hα₀.trans_le h01
  obtain ⟨M, hM⟩ := exists_slopeCutoff
  have hlim : Tendsto (fun S => tailConst α₀ α₁ S M * tensorTailConst α₁ A) atTop (𝓝 0) := by
    have h1 : Tendsto (fun S : ℝ => S ^ 2 / (8 * α₁)) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
      (tailPoly α₁ M * √(π / (α₀ / 8)))
    simpa [tailConst, Function.comp_def] using h2.mul_const (tensorTailConst α₁ A)
  have hev := (hlim.eventually (ge_mem_nhds (half_pos (launchTensorConst_pos hα₀ h01 A)))).and
    (eventually_ge_atTop (1 : ℝ))
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1 hev
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨hsmall, hS1⟩ := hS₀ S hS
  obtain ⟨ψ, hψ, hs, h0⟩ := hM S hS1
  exact ⟨ψ, hs, fun l => ⟨hψ.nonneg l, hψ.le_one l⟩, hψ.eq_one, h0, fun α hα H hH ξ =>
    BendBounds.tensorBpSymbol_re_lower hα hψ (by linarith) hA hsmall hH ξ⟩

end MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D
