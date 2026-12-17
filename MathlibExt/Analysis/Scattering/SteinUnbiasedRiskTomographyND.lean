/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Probability.Statistics.SteinLemma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Stein Unbiased Risk Estimation, GCV and the SURE Oracle Inequality for Linear Tomography (`ℝⁿ`)

Track X rung **X4** (`SteinUnbiasedRiskTomographyND`). A discretised tomography problem with
`n` data channels is observed as `y = θ + e`, where `θ ∈ ℝⁿ` is the noise-free data and `e` is
measurement noise. A regularised reconstruction acts on the data through a linear *influence
matrix* `H` (for Tikhonov: `H_λ = A (AᵀA + λI)⁻¹ Aᵀ`), and its prediction risk is
`E‖H y − θ‖²`. The point of SURE is that this risk can be estimated **from the data alone**.

## Main results

**Incumbent (not re-proved).** `MathlibExt.Probability.Statistics.SteinLemma` already has Stein's
lemma on `ℝ` (`integrable_and_integral_sub_mul_gaussianReal`), its coordinate form on `ℝᵖ`, the
general SURE identity for `X + g(X)` with `X ∼ 𝒩(θ, Iₚ)`
(`integral_sum_sq_add_sub_pi_gaussianReal`) and James–Stein. This module uses that Stein lemma
and adds what it does not contain:

1. **Scalar SURE with any variance `v`** (`sure_scalar`, `sure_scalar_gaussian`):
   `E(h(X) − m)² = E(h(X) − X)² − v + 2v·E h'(X)` for `X ∼ 𝒩(m, v)`, `h ∈ L²` differentiable with
   integrable `h'` (the incumbent SURE is stated for unit variance).
2. **Separable SURE in `ℝⁿ` with variance `v`** (`sure_separable_gaussVec`): for
   `y ∼ 𝒩(θ, v Iₙ)` (`gaussVec θ v`) and `g(y)ᵢ = hᵢ(yᵢ)`,
   `E‖g(y) − θ‖² = E[‖g(y) − y‖² − n v + 2 v Σᵢ hᵢ'(yᵢ)]`.
3. **SURE for linear estimators** (`WhiteNoise.sure_linear`): under *any* centred white noise
   (`E eᵢ = 0`, `E eᵢeⱼ = σ² δᵢⱼ`, no Gaussianity) and any matrix `H`,
   `E‖H y − θ‖² = E[‖H y − y‖² − n σ² + 2σ² tr H]`, together with the exact bias–variance formula
   `E‖H y − θ‖² = ‖(H − I)θ‖² + σ² tr(HᵀH)` (`WhiteNoise.risk_linear`). Instantiated for Gaussian
   data in `sure_linear_gaussVec` (`whiteNoise_gaussVec`).
4. **Tikhonov spectral / GCV trace formulas** (`tikhonovInfluence_eq`, `trace_tikhonovInfluence`,
   `sqNorm_tikhonovResidual`, `gcv_tikhonov_spectral`, `sureLinear_tikhonov_spectral`): for a square
   forward matrix with SVD `A = U diag(s) Vᵀ` (`U, V` orthogonal) and `λ > 0`,
   `H_λ = U diag(s²/(s²+λ)) Uᵀ`, `tr H_λ = Σ s²/(s²+λ)`,
   `‖(I − H_λ) y‖² = Σ (λ/(s²+λ))² bᵢ²` with `b = Uᵀ y`, hence the closed forms of
   `GCV(λ) = n‖(I − H_λ)y‖² / (tr(I − H_λ))²` and of `SURE(λ)`.
5. **Oracle inequality on a finite grid** (`sure_oracle_deterministic`, `sure_oracle_prob`,
   `sure_oracle_linear_gaussVec`): the SURE-minimising parameter `λ̂` satisfies, pointwise,
   `L(λ̂) ≤ L(λ) + 2 maxⱼ |SURE(j) − L(j)|`, and, by Chebyshev and a union bound over the grid,
   `P(∃ λ, L(λ̂) > L(λ) + 2t) ≤ Σⱼ Var(SURE(j) − L(j)) / t²` (variances as `evariance`, i.e. in
   `ℝ≥0∞`; mean-zero of `SURE − L` is exactly item 3).
6. **Capstone** `stein_unbiased_risk_tomography_ND`.

## Honest scope

* Gaussian noise is i.i.d. `𝒩(0, v)` per channel (`gaussVec`); the linear-estimator SURE needs only
  second moments and is stated for any `WhiteNoise`.
* Nonlinear SURE with variance `v` is proved here only for **separable** differentiable
  estimators; non-separable everywhere-differentiable estimators at unit variance are the
  incumbent's `integral_sum_sq_add_sub_pi_gaussianReal`; weakly differentiable estimators (soft
  thresholding with kinks, Stein 1981 "almost differentiable") are NOT ATTACKED.
* The Tikhonov/GCV formulas are for a **square** forward matrix with a given SVD; the SVD's
  existence is not re-proved, and rectangular `A` is NOT ATTACKED.
* The oracle inequality bounds the failure probability by `Σ Var(D_j)/t²`; finiteness/explicit
  values of these variances (Gaussian fourth moments) and the asymptotic optimality of GCV
  (Li 1987) are NOT ATTACKED.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND

open MeasureTheory ProbabilityTheory Real Matrix Finset
open scoped NNReal ENNReal

/-! ## Section 1: scalar SURE with variance `v`, from the incumbent Stein lemma

Stein's lemma itself is **not re-proved here**: it is
`ProbabilityTheory.integrable_and_integral_sub_mul_gaussianReal`
(module `MathlibExt.Probability.Statistics.SteinLemma`)
(any `v`, only `g'` integrable). -/

/-- The second central moment of `𝒩(m, v)` is `v`. -/
theorem integral_sub_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ x, (x - m) ^ 2 ∂gaussianReal m v = v := by
  have h := variance_eq_integral (X := id) (μ := gaussianReal m v) aemeasurable_id
  simp only [id_eq] at h
  rw [variance_id_gaussianReal, integral_id_gaussianReal] at h
  exact h.symm

theorem integrable_sub_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x => (x - m) ^ 2) (gaussianReal m v) :=
  ((memLp_id_gaussianReal 2).sub (memLp_const m)).integrable_sq

theorem integrable_id_gaussianReal' (m : ℝ) (v : ℝ≥0) : Integrable id (gaussianReal m v) :=
  (memLp_id_gaussianReal 1).integrable le_rfl

theorem integrable_sub_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x => x - m) (gaussianReal m v) :=
  (integrable_id_gaussianReal' m v).sub (integrable_const m)

theorem integral_sub_gaussianReal (m : ℝ) (v : ℝ≥0) : ∫ x, (x - m) ∂gaussianReal m v = 0 := by
  rw [integral_sub (f := fun x => x) (g := fun _ => m) (integrable_id_gaussianReal' m v)
    (integrable_const _), integral_id_gaussianReal]
  simp

theorem integrable_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x => x ^ 2) (gaussianReal m v) :=
  (memLp_id_gaussianReal 2).integrable_sq

/-- `(h − x)²` is integrable as soon as `h`, `(x − m) h` and `h²` are. -/
theorem integrable_sub_self_sq {m : ℝ} {v : ℝ≥0} {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal m v))
    (hxh : Integrable (fun x => (x - m) * h x) (gaussianReal m v))
    (hh2 : Integrable (fun x => h x ^ 2) (gaussianReal m v)) :
    Integrable (fun x => (h x - x) ^ 2) (gaussianReal m v) := by
  have e : (fun x => (h x - x) ^ 2) =
      fun x => (h x ^ 2 - 2 * ((x - m) * h x) - 2 * m * h x) + x ^ 2 := by funext x; ring
  rw [e]
  exact ((hh2.sub (hxh.const_mul 2)).sub (hh.const_mul (2 * m))).add
    (integrable_sq_gaussianReal m v)

/-- `(h − m)²` is integrable as soon as `h²` is. -/
theorem integrable_sub_mean_sq {m : ℝ} {v : ℝ≥0} {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal m v))
    (hh2 : Integrable (fun x => h x ^ 2) (gaussianReal m v)) :
    Integrable (fun x => (h x - m) ^ 2) (gaussianReal m v) := by
  have e : (fun x => (h x - m) ^ 2) = fun x => (h x ^ 2 - 2 * m * h x) + m ^ 2 := by
    funext x; ring
  rw [e]
  exact (hh2.sub (hh.const_mul (2 * m))).add (integrable_const _)

/-- Algebraic SURE step: given Stein's identity for `h`, the risk equals the SURE expectation. -/
theorem sure_scalar {m : ℝ} {v : ℝ≥0} {h : ℝ → ℝ} (h' : ℝ → ℝ)
    (hh : Integrable h (gaussianReal m v))
    (hxh : Integrable (fun x => (x - m) * h x) (gaussianReal m v))
    (hh2 : Integrable (fun x => h x ^ 2) (gaussianReal m v))
    (hstein : ∫ x, (x - m) * h x ∂gaussianReal m v = v * ∫ x, h' x ∂gaussianReal m v) :
    ∫ x, (h x - m) ^ 2 ∂gaussianReal m v =
      ∫ x, (h x - x) ^ 2 ∂gaussianReal m v - v + 2 * v * ∫ x, h' x ∂gaussianReal m v := by
  have i1 := integrable_sub_sq_gaussianReal m v
  have i2 := integrable_sub_self_sq hh hxh hh2
  have i3 : Integrable (fun x => (x - m) ^ 2 + 2 * m * (x - m)) (gaussianReal m v) :=
    i1.add ((integrable_sub_gaussianReal m v).const_mul (2 * m))
  have e : (fun x => (h x - m) ^ 2) =
      fun x => ((h x - x) ^ 2 + 2 * ((x - m) * h x)) - ((x - m) ^ 2 + 2 * m * (x - m)) := by
    funext x; ring
  rw [e, integral_sub (f := fun x => (h x - x) ^ 2 + 2 * ((x - m) * h x))
    (g := fun x => (x - m) ^ 2 + 2 * m * (x - m)) (i2.add (hxh.const_mul 2)) i3,
    integral_add (f := fun x => (h x - x) ^ 2) (g := fun x => 2 * ((x - m) * h x)) i2
      (hxh.const_mul 2),
    integral_add (f := fun x => (x - m) ^ 2) (g := fun x => 2 * m * (x - m)) i1
      ((integrable_sub_gaussianReal m v).const_mul (2 * m))]
  simp only [integral_const_mul]
  rw [integral_sub_gaussianReal, hstein, integral_sub_sq_gaussianReal]
  ring

/-- **Scalar SURE** for `X ∼ 𝒩(m, v)` (any variance `v`): `E(h − m)² = E(h − X)² − v + 2v E h'`
for every differentiable `h ∈ L²` with integrable derivative. -/
theorem sure_scalar_gaussian {m : ℝ} {v : ℝ≥0} {h h' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt h (h' x) x) (hh2 : MemLp h 2 (gaussianReal m v))
    (hh' : Integrable h' (gaussianReal m v)) :
    ∫ x, (h x - m) ^ 2 ∂gaussianReal m v =
      ∫ x, (h x - x) ^ 2 ∂gaussianReal m v - v + 2 * v * ∫ x, h' x ∂gaussianReal m v :=
  have hs := integrable_and_integral_sub_mul_gaussianReal m v hd hh'
  sure_scalar h' (hh2.integrable one_le_two) hs.1 hh2.integrable_sq hs.2

/-! ## Section 3: Gaussian data vectors `y ∼ 𝒩(θ, v Iₙ)` -/

/-- The law of the data vector `y = θ + e`, `e` i.i.d. `𝒩(0, v)` per channel. -/
noncomputable def gaussVec {n : ℕ} (θ : Fin n → ℝ) (v : ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => gaussianReal (θ i) v

instance {n : ℕ} (θ : Fin n → ℝ) (v : ℝ≥0) : IsProbabilityMeasure (gaussVec θ v) := by
  unfold gaussVec; infer_instance

theorem memLp_coord_gaussVec {n : ℕ} (θ : Fin n → ℝ) (v : ℝ≥0) (i : Fin n) (p : ℝ≥0) :
    MemLp (fun y : Fin n → ℝ => y i - θ i) p (gaussVec θ v) :=
  (((memLp_id_gaussianReal p).sub (memLp_const (θ i))).comp_measurePreserving
    (measurePreserving_eval (fun i => gaussianReal (θ i) v) i) :)

theorem integral_coord_gaussVec {n : ℕ} (θ : Fin n → ℝ) (v : ℝ≥0) (i : Fin n) :
    ∫ y, (y i - θ i) ∂gaussVec θ v = 0 := by
  have := integral_comp_eval (μ := fun j => gaussianReal (θ j) v) (i := i)
    (f := fun x : ℝ => x - θ i) (by fun_prop)
  rw [gaussVec, this, integral_sub_gaussianReal]

theorem integral_coord_mul_gaussVec {n : ℕ} (θ : Fin n → ℝ) (v : ℝ≥0) (i j : Fin n) :
    ∫ y, (y i - θ i) * (y j - θ j) ∂gaussVec θ v = if i = j then (v : ℝ) else 0 := by
  split_ifs with hij
  · subst hij
    have := integral_comp_eval (μ := fun j => gaussianReal (θ j) v) (i := i)
      (f := fun x : ℝ => (x - θ i) * (x - θ i)) (by fun_prop)
    rw [gaussVec, this]
    simpa [sq] using integral_sub_sq_gaussianReal (θ i) v
  · have hind := (iIndepFun_pi (μ := fun i => gaussianReal (θ i) v) (X := fun i x => x - θ i)
      (fun i => by fun_prop)).indepFun hij
    have := hind.integral_mul_eq_mul_integral
      ((measurable_pi_apply i).sub_const _).aestronglyMeasurable
      ((measurable_pi_apply j).sub_const _).aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [gaussVec, this]
    have h0 := integral_coord_gaussVec θ v i
    rw [gaussVec] at h0
    rw [h0, zero_mul]

theorem integrable_coord_mul_gaussVec {n : ℕ} (θ : Fin n → ℝ) (v : ℝ≥0) (i j : Fin n) :
    Integrable (fun y : Fin n → ℝ => (y i - θ i) * (y j - θ j)) (gaussVec θ v) :=
  (memLp_coord_gaussVec θ v i 2).integrable_mul (memLp_coord_gaussVec θ v j 2) (p := 2) (q := 2)

/-! ## Section 4: separable nonlinear SURE in `ℝⁿ` -/

/-- Linearity of the integral in the shape used by every SURE statistic. -/
theorem integral_sub_const_add_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Ω → ℝ} (hA : Integrable A P) (hB : Integrable B P)
    (c k : ℝ) : ∫ ω, (A ω - c + k * B ω) ∂P = ∫ ω, A ω ∂P - c + k * ∫ ω, B ω ∂P := by
  rw [integral_add (f := fun ω => A ω - c) (g := fun ω => k * B ω)
    (hA.sub (integrable_const c)) (hB.const_mul k),
    integral_sub (f := A) (g := fun _ => c) hA (integrable_const c), integral_const_mul,
    integral_const]
  simp

/-- Squared Euclidean norm on `ℝⁿ = Fin n → ℝ`. -/
def sqNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ k, x k ^ 2

/-- **Separable SURE**: for `y ∼ 𝒩(θ, v Iₙ)` and `g(y)ᵢ = hᵢ(yᵢ)` with each `hᵢ` differentiable,
`E‖g(y) − θ‖² = E[‖g(y) − y‖² − n v + 2 v Σᵢ hᵢ'(yᵢ)]`. -/
theorem sure_separable_gaussVec {n : ℕ} (θ : Fin n → ℝ) {v : ℝ≥0}
    {h h' : Fin n → ℝ → ℝ} (hd : ∀ i x, HasDerivAt (h i) (h' i x) x)
    (hh2 : ∀ i, MemLp (h i) 2 (gaussianReal (θ i) v))
    (hh' : ∀ i, Integrable (h' i) (gaussianReal (θ i) v)) :
    ∫ y, sqNorm (fun i => h i (y i) - θ i) ∂gaussVec θ v =
      ∫ y, (sqNorm (fun i => h i (y i) - y i) - n * v + 2 * v * ∑ i, h' i (y i))
        ∂gaussVec θ v := by
  have ce : ∀ (i : Fin n) (f : ℝ → ℝ), Integrable f (gaussianReal (θ i) v) →
      Integrable (fun y : Fin n → ℝ => f (y i)) (gaussVec θ v) :=
    fun i f hf => integrable_comp_eval (μ := fun j => gaussianReal (θ j) v) hf
  have ie : ∀ (i : Fin n) (f : ℝ → ℝ), Integrable f (gaussianReal (θ i) v) →
      ∫ y, f (y i) ∂gaussVec θ v = ∫ x, f x ∂gaussianReal (θ i) v :=
    fun i f hf => integral_comp_eval (μ := fun j => gaussianReal (θ j) v) hf.1
  have hh : ∀ i, Integrable (h i) (gaussianReal (θ i) v) :=
    fun i => (hh2 i).integrable one_le_two
  have hxh : ∀ i, Integrable (fun x => (x - θ i) * h i x) (gaussianReal (θ i) v) :=
    fun i => (integrable_and_integral_sub_mul_gaussianReal (θ i) v (hd i) (hh' i)).1
  have iA : ∀ i, Integrable (fun x => (h i x - x) ^ 2) (gaussianReal (θ i) v) :=
    fun i => integrable_sub_self_sq (hh i) (hxh i) (hh2 i).integrable_sq
  have iB : ∀ i, Integrable (fun x => (h i x - θ i) ^ 2) (gaussianReal (θ i) v) :=
    fun i => integrable_sub_mean_sq (hh i) (hh2 i).integrable_sq
  have hA : Integrable (fun y : Fin n → ℝ => sqNorm (fun i => h i (y i) - y i)) (gaussVec θ v) :=
    integrable_finsetSum _ fun i _ => ce i _ (iA i)
  have hD : Integrable (fun y : Fin n → ℝ => ∑ i, h' i (y i)) (gaussVec θ v) :=
    integrable_finsetSum _ fun i _ => ce i _ (hh' i)
  rw [integral_sub_const_add_mul hA hD, integral_finsetSum _ fun i _ => ce i _ (hh' i)]
  simp only [sqNorm]
  rw [integral_finsetSum _ fun i _ => ce i _ (iB i),
    integral_finsetSum _ fun i _ => ce i _ (iA i)]
  simp only [fun i => ie i _ (iB i), fun i => ie i _ (iA i), fun i => ie i _ (hh' i)]
  have hsc := fun i => sure_scalar_gaussian (hd i) (hh2 i) (hh' i)
  simp only [hsc, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

/-! ## Section 5: SURE for linear estimators under white noise -/

theorem sqNorm_affine {n : ℕ} (b x : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    sqNorm (b + A *ᵥ x) = sqNorm b + (∑ j, (∑ k, 2 * b k * A k j) * x j +
      ∑ j, ∑ l, (∑ k, A k j * A k l) * (x j * x l)) := by
  have hk : ∀ k, (b k + ∑ j, A k j * x j) ^ 2 = b k ^ 2 + (∑ j, 2 * b k * A k j * x j +
      ∑ j, ∑ l, A k j * A k l * (x j * x l)) := by
    intro k
    calc (b k + ∑ j, A k j * x j) ^ 2 = b k ^ 2 + (2 * b k * ∑ j, A k j * x j +
        (∑ j, A k j * x j) * ∑ j, A k j * x j) := by ring
      _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul_sum]
        congr 2
        · exact Finset.sum_congr rfl fun j _ => by ring
        · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [sqNorm, Pi.add_apply, mulVec, dotProduct, hk, Finset.sum_add_distrib]
  congr 1; congr 1
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]

/-- Centred, uncorrelated, homoscedastic (variance `σ2`) noise with finite second moments. -/
structure WhiteNoise {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Ω → Fin n → ℝ) (σ2 : ℝ) : Prop where
  integrable : ∀ i, Integrable (fun ω => e ω i) P
  integrable_mul : ∀ i j, Integrable (fun ω => e ω i * e ω j) P
  mean_zero : ∀ i, ∫ ω, e ω i ∂P = 0
  cov : ∀ i j, ∫ ω, e ω i * e ω j ∂P = if i = j then σ2 else 0

theorem WhiteNoise.integrable_quad {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : Ω → Fin n → ℝ} {σ2 : ℝ} (hW : WhiteNoise P e σ2) (c : Fin n → ℝ)
    (C : Fin n → Fin n → ℝ) :
    Integrable (fun ω => ∑ j, c j * e ω j + ∑ j, ∑ l, C j l * (e ω j * e ω l)) P :=
  (integrable_finsetSum _ fun j _ => (hW.integrable j).const_mul _).add
    (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
      (hW.integrable_mul j l).const_mul _)

theorem WhiteNoise.integral_quad {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : Ω → Fin n → ℝ} {σ2 : ℝ} (hW : WhiteNoise P e σ2) (c : Fin n → ℝ)
    (C : Fin n → Fin n → ℝ) :
    ∫ ω, (∑ j, c j * e ω j + ∑ j, ∑ l, C j l * (e ω j * e ω l)) ∂P = σ2 * ∑ j, C j j := by
  rw [integral_add (integrable_finsetSum _ fun j _ => (hW.integrable j).const_mul _)
    (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
      (hW.integrable_mul j l).const_mul _),
    integral_finsetSum _ fun j _ => (hW.integrable j).const_mul _,
    integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
      (hW.integrable_mul j l).const_mul _]
  simp only [integral_const_mul, hW.mean_zero, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun l _ => (hW.integrable_mul j l).const_mul _]
  simp only [integral_const_mul, hW.cov, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  ring

theorem trace_transpose_mul_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    trace (Aᵀ * A) = ∑ j, ∑ k, A k j * A k j := by
  simp [Matrix.trace, Matrix.mul_apply]

/-- **Bias–variance** for an affine image of white noise: `E‖b + A e‖² = ‖b‖² + σ² tr(AᵀA)`. -/
theorem WhiteNoise.integral_sqNorm_affine {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → Fin n → ℝ} {σ2 : ℝ}
    (hW : WhiteNoise P e σ2) (b : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun ω => sqNorm (b + A *ᵥ e ω)) P ∧
    ∫ ω, sqNorm (b + A *ᵥ e ω) ∂P = sqNorm b + σ2 * trace (Aᵀ * A) := by
  simp only [sqNorm_affine]
  refine ⟨(integrable_const _).add (hW.integrable_quad _ _), ?_⟩
  rw [integral_add (integrable_const _) (hW.integrable_quad _ _), hW.integral_quad,
    trace_transpose_mul_self]
  simp

/-- The SURE statistic of a linear estimator `y ↦ H y` (computable from the data `y`). -/
def sureLinear {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (σ2 : ℝ) (y : Fin n → ℝ) : ℝ :=
  sqNorm (H *ᵥ y - y) - n * σ2 + 2 * σ2 * trace H

theorem trace_sub_one_sq {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    trace ((H - 1)ᵀ * (H - 1)) = trace (Hᵀ * H) - 2 * trace H + n := by
  have : (H - 1)ᵀ * (H - 1) = Hᵀ * H - Hᵀ - H + 1 := by
    rw [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [this, trace_add, trace_sub, trace_sub, trace_transpose, trace_one, Fintype.card_fin]
  ring

theorem linear_error_eq {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (θ x : Fin n → ℝ) :
    H *ᵥ (θ + x) - θ = (H - 1) *ᵥ θ + H *ᵥ x := by
  rw [mulVec_add, sub_mulVec, one_mulVec]; abel

theorem linear_residual_eq {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (θ x : Fin n → ℝ) :
    H *ᵥ (θ + x) - (θ + x) = (H - 1) *ᵥ θ + (H - 1) *ᵥ x := by
  rw [mulVec_add, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]; abel

/-- Exact risk of a linear estimator: `E‖H y − θ‖² = ‖(H − I)θ‖² + σ² tr(HᵀH)`. -/
theorem WhiteNoise.risk_linear {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → Fin n → ℝ} {σ2 : ℝ}
    (hW : WhiteNoise P e σ2) (H : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    Integrable (fun ω => sqNorm (H *ᵥ (θ + e ω) - θ)) P ∧
    ∫ ω, sqNorm (H *ᵥ (θ + e ω) - θ) ∂P = sqNorm ((H - 1) *ᵥ θ) + σ2 * trace (Hᵀ * H) := by
  simp only [linear_error_eq]
  exact hW.integral_sqNorm_affine _ _

/-- Expected residual: `E‖H y − y‖² = ‖(H − I)θ‖² + σ² tr((H − I)ᵀ(H − I))`. -/
theorem WhiteNoise.residual_linear {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → Fin n → ℝ} {σ2 : ℝ}
    (hW : WhiteNoise P e σ2) (H : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    Integrable (fun ω => sqNorm (H *ᵥ (θ + e ω) - (θ + e ω))) P ∧
    ∫ ω, sqNorm (H *ᵥ (θ + e ω) - (θ + e ω)) ∂P =
      sqNorm ((H - 1) *ᵥ θ) + σ2 * trace ((H - 1)ᵀ * (H - 1)) := by
  simp only [linear_residual_eq]
  exact hW.integral_sqNorm_affine _ _

/-- **SURE for linear estimators** (white noise, no Gaussianity):
`E‖H y − θ‖² = E[‖H y − y‖² − n σ² + 2σ² tr H]`. -/
theorem WhiteNoise.sure_linear {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → Fin n → ℝ} {σ2 : ℝ}
    (hW : WhiteNoise P e σ2) (H : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    Integrable (fun ω => sureLinear H σ2 (θ + e ω)) P ∧
    ∫ ω, sqNorm (H *ᵥ (θ + e ω) - θ) ∂P = ∫ ω, sureLinear H σ2 (θ + e ω) ∂P := by
  obtain ⟨i1, h1⟩ := hW.risk_linear H θ
  obtain ⟨i2, h2⟩ := hW.residual_linear H θ
  have i3 : Integrable (fun ω => sureLinear H σ2 (θ + e ω)) P :=
    (i2.sub (integrable_const _)).add (integrable_const _)
  refine ⟨i3, ?_⟩
  rw [h1]
  simp only [sureLinear]
  have := integral_sub_const_add_mul i2 (integrable_const (1 : ℝ)) (n * σ2) (2 * σ2 * trace H)
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at this
  rw [this, h2, trace_sub_one_sq]
  ring

/-- Gaussian data are white noise around `θ` with variance `v`. -/
theorem whiteNoise_gaussVec {n : ℕ} (θ : Fin n → ℝ) (v : ℝ≥0) :
    WhiteNoise (gaussVec θ v) (fun y => y - θ) v where
  integrable i := (memLp_coord_gaussVec θ v i 1).integrable le_rfl
  integrable_mul i j := integrable_coord_mul_gaussVec θ v i j
  mean_zero i := integral_coord_gaussVec θ v i
  cov i j := integral_coord_mul_gaussVec θ v i j

/-- **Gaussian SURE for linear estimators**: for `y ∼ 𝒩(θ, v Iₙ)`,
`E‖H y − θ‖² = E[SURE(y)]` and `E‖H y − θ‖² = ‖(H − I)θ‖² + v tr(HᵀH)`. -/
theorem sure_linear_gaussVec {n : ℕ} (θ : Fin n → ℝ) (v : ℝ≥0)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun y => sqNorm (H *ᵥ y - θ)) (gaussVec θ v) ∧
    Integrable (fun y => sureLinear H v y) (gaussVec θ v) ∧
    ∫ y, sqNorm (H *ᵥ y - θ) ∂gaussVec θ v = ∫ y, sureLinear H v y ∂gaussVec θ v ∧
    ∫ y, sqNorm (H *ᵥ y - θ) ∂gaussVec θ v = sqNorm ((H - 1) *ᵥ θ) + v * trace (Hᵀ * H) := by
  have hW := whiteNoise_gaussVec θ v
  have hs := hW.sure_linear H θ
  have hr := hW.risk_linear H θ
  simp only [add_sub_cancel] at hs hr
  exact ⟨hr.1, hs.1, hs.2, hr.2⟩

/-! ## Section 6: Tikhonov influence matrix, spectral SURE and the GCV trace formula -/

/-- Tikhonov influence (hat) matrix `H_λ = A (AᵀA + λ I)⁻¹ Aᵀ`. -/
noncomputable def tikhonovInfluence {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A * (Aᵀ * A + lam • 1)⁻¹ * Aᵀ

/-- Generalized cross-validation: `GCV(λ) = n ‖(I − H_λ) y‖² / (tr (I − H_λ))²`. -/
noncomputable def gcv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (y : Fin n → ℝ) : ℝ :=
  n * sqNorm ((1 - tikhonovInfluence A lam) *ᵥ y) / trace (1 - tikhonovInfluence A lam) ^ 2

/-- Spectral filter `s² / (s² + λ)`. -/
noncomputable def tikFilter (lam s : ℝ) : ℝ := s ^ 2 / (s ^ 2 + lam)

theorem one_sub_tikFilter {lam s : ℝ} (hl : 0 < lam) :
    1 - tikFilter lam s = lam / (s ^ 2 + lam) := by
  have : s ^ 2 + lam ≠ 0 := by positivity
  rw [tikFilter]; field_simp; ring

/-- Orthogonal matrices preserve `sqNorm`. -/
theorem sqNorm_mulVec_of_orthogonal {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (x : Fin n → ℝ) : sqNorm (U *ᵥ x) = sqNorm x := by
  have h : ∀ z : Fin n → ℝ, sqNorm z = z ⬝ᵥ z := fun z => by
    simp [sqNorm, dotProduct, sq]
  rw [h, h, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hU, vecMul_one]

/-- **Spectral form of the Tikhonov hat matrix**: if `A = U diag(s) Vᵀ` with `U, V` orthogonal
and `λ > 0`, then `H_λ = U diag(s²/(s²+λ)) Uᵀ`. -/
theorem tikhonovInfluence_eq {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1) {lam : ℝ} (hl : 0 < lam) :
    tikhonovInfluence (U * diagonal s * Vᵀ) lam =
      U * diagonal (fun i => tikFilter lam (s i)) * Uᵀ := by
  have hpos : ∀ i, s i ^ 2 + lam ≠ 0 := fun i => by positivity
  have hAtA : (U * diagonal s * Vᵀ)ᵀ * (U * diagonal s * Vᵀ) + lam • 1 =
      V * diagonal (fun i => s i ^ 2 + lam) * Vᵀ := by
    have e1 : (U * diagonal s * Vᵀ)ᵀ * (U * diagonal s * Vᵀ) =
        V * diagonal (fun i => s i ^ 2) * Vᵀ := by
      simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal s),
        diagonal_mul_diagonal]
      simp [sq]
    have e2 : (lam • 1 : Matrix (Fin n) (Fin n) ℝ) = V * diagonal (fun _ => lam) * Vᵀ := by
      rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hV']
    rw [e1, e2, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  have hinv : (V * diagonal (fun i => s i ^ 2 + lam) * Vᵀ)⁻¹ =
      V * diagonal (fun i => (s i ^ 2 + lam)⁻¹) * Vᵀ := by
    apply inv_eq_right_inv
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal]
    have : (fun i => (s i ^ 2 + lam) * (s i ^ 2 + lam)⁻¹) = fun _ => (1 : ℝ) := by
      funext i; exact mul_inv_cancel₀ (hpos i)
    rw [this, diagonal_one, Matrix.one_mul, hV']
  rw [tikhonovInfluence, hAtA, hinv]
  simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul, ← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal _) (diagonal s), diagonal_mul_diagonal,
    ← Matrix.mul_assoc (diagonal s), diagonal_mul_diagonal]
  congr 2
  congr 1
  funext i
  rw [tikFilter]; field_simp

/-- `I − H_λ = U diag(λ/(s²+λ)) Uᵀ`. -/
theorem one_sub_tikhonovInfluence_eq {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1) {lam : ℝ}
    (hl : 0 < lam) :
    1 - tikhonovInfluence (U * diagonal s * Vᵀ) lam =
      U * diagonal (fun i => lam / (s i ^ 2 + lam)) * Uᵀ := by
  rw [tikhonovInfluence_eq hU hV hV' hl]
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = U * diagonal (fun _ => (1 : ℝ)) * Uᵀ := by
    rw [diagonal_one, Matrix.mul_one, hU']
  nth_rewrite 1 [h1]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  congr 3
  funext i
  exact one_sub_tikFilter hl

/-- **Trace formula**: `tr H_λ = Σᵢ sᵢ²/(sᵢ²+λ)` (effective degrees of freedom). -/
theorem trace_tikhonovInfluence {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1) {lam : ℝ} (hl : 0 < lam) :
    trace (tikhonovInfluence (U * diagonal s * Vᵀ) lam) = ∑ i, tikFilter lam (s i) := by
  rw [tikhonovInfluence_eq hU hV hV' hl, trace_mul_comm, ← Matrix.mul_assoc, hU,
    Matrix.one_mul, trace_diagonal]

/-- `tr (I − H_λ) = Σᵢ λ/(sᵢ²+λ)`. -/
theorem trace_one_sub_tikhonovInfluence {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    {s : Fin n → ℝ} (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1)
    {lam : ℝ} (hl : 0 < lam) :
    trace (1 - tikhonovInfluence (U * diagonal s * Vᵀ) lam) = ∑ i, lam / (s i ^ 2 + lam) := by
  rw [one_sub_tikhonovInfluence_eq hU hU' hV hV' hl, trace_mul_comm, ← Matrix.mul_assoc, hU,
    Matrix.one_mul, trace_diagonal]

/-- **Residual formula**: `‖(I − H_λ) y‖² = Σᵢ (λ/(sᵢ²+λ))² bᵢ²` with `b = Uᵀ y`. -/
theorem sqNorm_tikhonovResidual {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1) {lam : ℝ}
    (hl : 0 < lam) (y : Fin n → ℝ) :
    sqNorm ((1 - tikhonovInfluence (U * diagonal s * Vᵀ) lam) *ᵥ y) =
      ∑ i, (lam / (s i ^ 2 + lam)) ^ 2 * (Uᵀ *ᵥ y) i ^ 2 := by
  rw [one_sub_tikhonovInfluence_eq hU hU' hV hV' hl, ← mulVec_mulVec, ← mulVec_mulVec,
    sqNorm_mulVec_of_orthogonal hU, sqNorm]
  simp [mulVec_diagonal, mul_pow]

/-- **GCV spectral formula** for Tikhonov:
`GCV(λ) = n Σᵢ (λ/(sᵢ²+λ))² bᵢ² / (Σᵢ λ/(sᵢ²+λ))²`, `b = Uᵀ y`; it needs no knowledge of `σ`. -/
theorem gcv_tikhonov_spectral {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1) {lam : ℝ}
    (hl : 0 < lam) (y : Fin n → ℝ) :
    gcv (U * diagonal s * Vᵀ) lam y =
      n * (∑ i, (lam / (s i ^ 2 + lam)) ^ 2 * (Uᵀ *ᵥ y) i ^ 2) /
        (∑ i, lam / (s i ^ 2 + lam)) ^ 2 := by
  rw [gcv, sqNorm_tikhonovResidual hU hU' hV hV' hl,
    trace_one_sub_tikhonovInfluence hU hU' hV hV' hl]

/-- **SURE spectral formula** for Tikhonov:
`SURE(λ) = Σᵢ (λ/(sᵢ²+λ))² bᵢ² − n σ² + 2σ² Σᵢ sᵢ²/(sᵢ²+λ)`. -/
theorem sureLinear_tikhonov_spectral {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1) {lam : ℝ}
    (hl : 0 < lam) (σ2 : ℝ) (y : Fin n → ℝ) :
    sureLinear (tikhonovInfluence (U * diagonal s * Vᵀ) lam) σ2 y =
      ∑ i, (lam / (s i ^ 2 + lam)) ^ 2 * (Uᵀ *ᵥ y) i ^ 2 - n * σ2 +
        2 * σ2 * ∑ i, tikFilter lam (s i) := by
  have hneg : ∀ z : Fin n → ℝ, sqNorm (-z) = sqNorm z := fun z => by simp [sqNorm]
  have : tikhonovInfluence (U * diagonal s * Vᵀ) lam *ᵥ y - y =
      -((1 - tikhonovInfluence (U * diagonal s * Vᵀ) lam) *ᵥ y) := by
    rw [sub_mulVec, one_mulVec]; abel
  rw [sureLinear, this, hneg, sqNorm_tikhonovResidual hU hU' hV hV' hl,
    trace_tikhonovInfluence hU hV hV' hl]

/-! ## Section 7: the SURE oracle inequality on a finite parameter grid -/

/-- The SURE-selected index: a minimiser over the finite grid `ι` of the data-driven criterion
`S j ω` (e.g. `SURE(λⱼ)` evaluated on the observed data). -/
noncomputable def sureSelect {ι Ω : Type*} [Finite ι] [Nonempty ι] (S : ι → Ω → ℝ) (ω : Ω) : ι :=
  Classical.choose (Finite.exists_min fun k => S k ω)

theorem sureSelect_le {ι Ω : Type*} [Finite ι] [Nonempty ι] (S : ι → Ω → ℝ) (ω : Ω) (k : ι) :
    S (sureSelect S ω) ω ≤ S k ω :=
  Classical.choose_spec (Finite.exists_min fun k => S k ω) k

/-- **Deterministic oracle inequality**: if the criterion is uniformly `t`-close to the loss on the
grid, the selected parameter's loss is within `2t` of every grid loss (in particular the oracle). -/
theorem sure_oracle_deterministic {ι Ω : Type*} [Finite ι] [Nonempty ι] (S L : ι → Ω → ℝ)
    (ω : Ω) {t : ℝ} (h : ∀ j, |S j ω - L j ω| ≤ t) (k : ι) :
    L (sureSelect S ω) ω ≤ L k ω + 2 * t := by
  have h0 := sureSelect_le S ω k
  have h1 := abs_le.1 (h (sureSelect S ω))
  have h2 := abs_le.1 (h k)
  linarith [h1.1, h2.2]

/-- **Probabilistic oracle inequality** (Chebyshev + union bound over the grid): if every
`Dⱼ = S j − L j` has mean zero (SURE unbiasedness), then
`P(∃ k, L(λ̂) > L(k) + 2t) ≤ Σⱼ Var(Dⱼ) / t²` (variances in `ℝ≥0∞`). -/
theorem sure_oracle_prob {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (S L : ι → Ω → ℝ)
    (hm : ∀ j, AEStronglyMeasurable (fun ω => S j ω - L j ω) P)
    (hmean : ∀ j, ∫ ω, (S j ω - L j ω) ∂P = 0) {t : ℝ≥0} (ht : t ≠ 0) :
    P {ω | ∃ k, L k ω + 2 * t < L (sureSelect S ω) ω} ≤
      ∑ j, evariance (fun ω => S j ω - L j ω) P / (t : ℝ≥0∞) ^ 2 := by
  calc P {ω | ∃ k, L k ω + 2 * t < L (sureSelect S ω) ω}
      ≤ P (⋃ j, {ω | (t : ℝ) ≤ |(S j ω - L j ω) - ∫ ω, (S j ω - L j ω) ∂P|}) := by
        apply measure_mono
        intro ω ⟨k, hk⟩
        by_contra hne
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le, hmean, sub_zero] at hne
        have := sure_oracle_deterministic S L ω (fun j => (hne j).le) k
        linarith
    _ ≤ ∑ j, P {ω | (t : ℝ) ≤ |(S j ω - L j ω) - ∫ ω, (S j ω - L j ω) ∂P|} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ j, evariance (fun ω => S j ω - L j ω) P / (t : ℝ≥0∞) ^ 2 :=
        Finset.sum_le_sum fun j _ => meas_ge_le_evariance_div_sq (hm j) ht

/-- **SURE oracle inequality for a finite family of linear estimators under Gaussian noise**:
selecting `Hⱼ` by minimising `SURE` on the data, `y ∼ 𝒩(θ, v Iₙ)`,
`P(∃ k, ‖H_k y − θ‖² + 2t < ‖H_{λ̂} y − θ‖²) ≤ Σⱼ Var(SUREⱼ − ‖Hⱼ y − θ‖²)/t²`. -/
theorem sure_oracle_linear_gaussVec {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (θ : Fin n → ℝ) (v : ℝ≥0) (H : ι → Matrix (Fin n) (Fin n) ℝ) {t : ℝ≥0} (ht : t ≠ 0) :
    gaussVec θ v {y | ∃ k, sqNorm (H k *ᵥ y - θ) + 2 * t <
        sqNorm (H (sureSelect (fun j y => sureLinear (H j) v y) y) *ᵥ y - θ)} ≤
      ∑ j, evariance (fun y => sureLinear (H j) v y - sqNorm (H j *ᵥ y - θ)) (gaussVec θ v) /
        (t : ℝ≥0∞) ^ 2 := by
  have hs := fun j => sure_linear_gaussVec θ v (H j)
  exact sure_oracle_prob (fun j y => sureLinear (H j) v y) (fun j y => sqNorm (H j *ᵥ y - θ))
    (fun j => ((hs j).2.1.sub (hs j).1).aestronglyMeasurable)
    (fun j => by rw [integral_sub (hs j).2.1 (hs j).1, (hs j).2.2.1, sub_self]) ht

/-! ## Section 8: capstone -/

/-- **Stein unbiased risk tomography (capstone).** Data `y ∼ 𝒩(θ, v Iₙ)` of a square
forward matrix `A = U diag(s) Vᵀ` (`U, V` orthogonal), Tikhonov reconstructions on a finite grid of
positive parameters `lam j`:
1. scalar SURE (from the incumbent Stein lemma) on every channel, for every differentiable
   `h ∈ L²` with integrable derivative;
2. for every grid point, `SURE` is an unbiased estimate of the prediction risk;
3. `SURE` and `GCV` have the closed spectral forms in `b = Uᵀ y`;
4. the SURE-selected parameter satisfies the oracle inequality with failure probability
   `≤ Σⱼ Var(SUREⱼ − Lossⱼ)/t²`. -/
theorem stein_unbiased_risk_tomography_ND {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (θ : Fin n → ℝ) (v : ℝ≥0) {U V : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1)
    (lam : ι → ℝ) (hl : ∀ j, 0 < lam j) {t : ℝ≥0} (ht : t ≠ 0) :
    (∀ (i : Fin n) (h h' : ℝ → ℝ), (∀ x, HasDerivAt h (h' x) x) →
      MemLp h 2 (gaussianReal (θ i) v) → Integrable h' (gaussianReal (θ i) v) →
      ∫ x, (h x - θ i) ^ 2 ∂gaussianReal (θ i) v =
        ∫ x, (h x - x) ^ 2 ∂gaussianReal (θ i) v - v +
          2 * v * ∫ x, h' x ∂gaussianReal (θ i) v) ∧
    (∀ j, ∫ y, sqNorm (tikhonovInfluence (U * diagonal s * Vᵀ) (lam j) *ᵥ y - θ) ∂gaussVec θ v =
      ∫ y, sureLinear (tikhonovInfluence (U * diagonal s * Vᵀ) (lam j)) v y ∂gaussVec θ v) ∧
    (∀ j y, sureLinear (tikhonovInfluence (U * diagonal s * Vᵀ) (lam j)) v y =
      ∑ i, (lam j / (s i ^ 2 + lam j)) ^ 2 * (Uᵀ *ᵥ y) i ^ 2 - n * v +
        2 * v * ∑ i, tikFilter (lam j) (s i)) ∧
    (∀ j y, gcv (U * diagonal s * Vᵀ) (lam j) y =
      n * (∑ i, (lam j / (s i ^ 2 + lam j)) ^ 2 * (Uᵀ *ᵥ y) i ^ 2) /
        (∑ i, lam j / (s i ^ 2 + lam j)) ^ 2) ∧
    gaussVec θ v {y | ∃ k,
        sqNorm (tikhonovInfluence (U * diagonal s * Vᵀ) (lam k) *ᵥ y - θ) + 2 * t <
        sqNorm (tikhonovInfluence (U * diagonal s * Vᵀ) (lam (sureSelect
          (fun j y => sureLinear (tikhonovInfluence (U * diagonal s * Vᵀ) (lam j)) v y) y)) *ᵥ y
            - θ)} ≤
      ∑ j, evariance (fun y => sureLinear (tikhonovInfluence (U * diagonal s * Vᵀ) (lam j)) v y -
          sqNorm (tikhonovInfluence (U * diagonal s * Vᵀ) (lam j) *ᵥ y - θ)) (gaussVec θ v) /
        (t : ℝ≥0∞) ^ 2 :=
  ⟨fun _ _ _ hd hh2 hh' => sure_scalar_gaussian hd hh2 hh',
    fun _ => (sure_linear_gaussVec θ v _).2.2.1,
    fun j y => sureLinear_tikhonov_spectral hU hU' hV hV' (hl j) v y,
    fun j y => gcv_tikhonov_spectral hU hU' hV hV' (hl j) y,
    sure_oracle_linear_gaussVec θ v (fun j => tikhonovInfluence (U * diagonal s * Vᵀ) (lam j)) ht⟩

end MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND
