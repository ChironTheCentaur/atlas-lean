/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The forward sampling map of Fourier interpolation

Cohn, Kumar, Miller, Radchenko and Viazovska (Ann. of Math. 196 (2022), Theorem 1.9) show that in
dimensions `8` and `24` a radial Schwartz function is determined by the values and radial
derivatives of the function and of its Fourier transform at the radii `√(2k)`, and that every
rapidly decreasing quadruple of sample sequences occurs. This file proves the easy direction:
the samples of *any* Schwartz function are rapidly decreasing, so the sampling map is a
well-defined map from radial Schwartz functions to rapidly decreasing sample data. It also
proves that the Fourier transform of a radial Schwartz function is radial and that the radial
profile `r ↦ f (r e₁)` of a radial function is even.

The definitions `Radial`, `realIncl`, `coeffs`, `RapidlyDecreasing`,
`RapidlyDecreasingSamples`, `RadialSchwartz`, `RapidSampleData` and `CKMRV` repeat, word for
word, those of `WantedExt/Analysis/CKMRVInterpolationWanted.lean`, which `MathlibExt` may not
import. `ckmrv_iff_bijective_forwardMap` reduces the statement there to the bijectivity of
`forwardMap`.

## Main results

* `Radial.fourier`: the Fourier transform of a radial Schwartz function is radial.
* `Radial.comp_realIncl_even`: the radial profile of a radial function is even.
* `coeffs_rapidlyDecreasing`: the four sample sequences of a Schwartz function are rapidly
  decreasing.
* `forwardMap`: the sampling map `RadialSchwartz n → RapidSampleData k₀`.
* `ckmrv_iff_bijective_forwardMap`: `CKMRV n k₀` holds exactly when `forwardMap` is bijective.
-/

@[expose] public section

open Filter Topology
open scoped FourierTransform SchwartzMap

namespace MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim

/-- A function is radial if it takes the same value at points with the same norm. -/
def Radial {E F : Type*} [Norm E] (f : E → F) : Prop :=
  ∀ e e' : E, ‖e‖ = ‖e'‖ → f e = f e'

/-- **Embedding of the first coordinate axis.** For a positive integer $n$, this is the map
$\mathbb{R} \to \mathbb{R}^n$ sending $r$ to $(r, 0, \dots, 0)$, whose image is the first
coordinate axis. -/
abbrev realIncl {n : ℕ} [NeZero n] (r : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (if · = 0 then r else 0)

/-- **Fourier sample sequences.** Let $n \ge 1$ and $k_0 \ge 0$ be integers, let $f$ be a
complex-valued Schwartz function on $\mathbb{R}^n$ with Fourier transform
$\hat f(\xi) = \int f(x) e^{-2\pi i \langle x, \xi \rangle}\,dx$, let $e_1$ be the first
standard basis vector and let $r_k = \sqrt{2k}$. The samples of $f$ are the four complex
sequences indexed by the integers $k \ge k_0$ whose $k$-th terms are, in this order,
$f(r_k e_1)$, $\hat f(r_k e_1)$, the derivative at $r = r_k$ of $r \mapsto f(r e_1)$, and the
derivative at $r = r_k$ of $r \mapsto \hat f(r e_1)$. -/
noncomputable def coeffs (n k₀ : ℕ) [NeZero n]
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (Set.Ici k₀ × Fin 4) → ℂ :=
  Function.uncurry fun k ↦
    let r := Real.sqrt (2 * k)
    let fhat :=
      FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) f
    ![f (realIncl r), fhat (realIncl r),
      deriv (f ∘ realIncl) r, deriv (fhat ∘ realIncl) r]

/-- **Rapidly decreasing sequences.** For a natural number $k_0$, a complex sequence
$(a_k)_{k \ge k_0}$ indexed by the integers $k \ge k_0$ is rapidly decreasing if
$k^m |a_k| \to 0$ as $k \to \infty$ for every natural number $m$. -/
def RapidlyDecreasing {k₀ : ℕ} (a : Set.Ici k₀ → ℂ) : Prop :=
  ∀ m : ℕ,
    Tendsto (fun k ↦ (k.1 : ℝ) ^ m * ‖a k‖) atTop (𝓝 0)

/-- **Rapidly decreasing sample quadruples.** For a natural number $k_0$, a family $(a_{k,j})$
of complex numbers indexed by the integers $k \ge k_0$ and $j \in \{0, 1, 2, 3\}$ is a rapidly
decreasing quadruple if each of its four sequences $(a_{k,j})_{k \ge k_0}$ is rapidly
decreasing. -/
def RapidlyDecreasingSamples {k₀ : ℕ}
    (a : (Set.Ici k₀ × Fin 4) → ℂ) : Prop :=
  ∀ j, RapidlyDecreasing fun k ↦ a (k, j)

/-- **Radial Schwartz functions.** For a natural number $n$, this is the set of complex-valued
Schwartz functions $f$ on $\mathbb{R}^n$ that are radial: $f(x) = f(y)$ whenever $|x| = |y|$. -/
abbrev RadialSchwartz (n : ℕ) :=
  {f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) // Radial f}

/-- **Rapidly decreasing sample data.** For a natural number $k_0$, this is the set of families
$(a_{k,j})$ of complex numbers indexed by the integers $k \ge k_0$ and $j \in \{0, 1, 2, 3\}$
whose four sequences are all rapidly decreasing. -/
abbrev RapidSampleData (k₀ : ℕ) :=
  {a : (Set.Ici k₀ × Fin 4) → ℂ // RapidlyDecreasingSamples a}

/-- **Radial Fourier interpolation property.** $\mathrm{CKMRV}(n, k_0)$ holds when the sampling
map from index $k_0$ is a bijection from the radial Schwartz functions on $\mathbb{R}^n$ onto
the quadruples of rapidly decreasing sequences indexed by $k \ge k_0$. -/
def CKMRV (n k₀ : ℕ) [NeZero n] : Prop :=
  ∃ e : RadialSchwartz n ≃ RapidSampleData k₀,
    ∀ f, (e f).1 = coeffs n k₀ f.1

/-! ### The first coordinate axis -/

section realIncl

variable {n : ℕ} [NeZero n]

/-- **The axis embedding is scalar multiplication.** For every real $r$, $r e_1 = r \cdot e_1$,
where $e_1$ is the first standard basis vector of $\mathbb{R}^n$. -/
theorem realIncl_eq_smul (r : ℝ) : (realIncl r : EuclideanSpace ℝ (Fin n)) = r • realIncl 1 := by
  ext i
  by_cases hi : i = 0 <;> simp [hi]

/-- **Negation on the axis.** For every real $r$, $(-r) e_1 = -(r e_1)$. -/
theorem realIncl_neg (r : ℝ) : (realIncl (-r) : EuclideanSpace ℝ (Fin n)) = -realIncl r := by
  ext i
  by_cases hi : i = 0 <;> simp [hi]

/-- **Norm on the axis.** For every real $r$, the Euclidean norm of $r e_1$ is $|r|$. -/
theorem norm_realIncl (r : ℝ) : ‖(realIncl r : EuclideanSpace ℝ (Fin n))‖ = |r| := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin n, ‖(realIncl r : EuclideanSpace ℝ (Fin n)).ofLp i‖ ^ 2) = r ^ 2 := by
    rw [Finset.sum_eq_single (0 : Fin n)]
    · simp
    · intro i _ hi
      simp [hi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum, Real.sqrt_sq_eq_abs]

/-- **The axis embedding is differentiable.** The map $r \mapsto r e_1$ has derivative $e_1$
at every real $r$. -/
theorem hasDerivAt_realIncl (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (realIncl s : EuclideanSpace ℝ (Fin n))) (realIncl 1) r := by
  have h := (hasDerivAt_id r).smul_const (realIncl 1 : EuclideanSpace ℝ (Fin n))
  simp only [id, one_smul] at h
  convert h using 1
  funext s
  exact realIncl_eq_smul s

end realIncl

/-! ### Radial functions -/

/-- **The radial profile is even.** If $f$ is a radial function on $\mathbb{R}^n$ then
$r \mapsto f(r e_1)$ is even. -/
theorem Radial.comp_realIncl_even {n : ℕ} [NeZero n] {F : Type*}
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : Radial f) (r : ℝ) :
    (f ∘ realIncl) (-r) = (f ∘ realIncl) r :=
  hf _ _ (by simp only [realIncl_neg, norm_neg])

/-- **A radial function is invariant under linear isometries.** If $f$ is radial on a real
inner product space and $A$ is a linear isometry of that space, then $f \circ A = f$. -/
theorem Radial.comp_linearIsometryEquiv {V F : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {f : V → F} (hf : Radial f) (A : V ≃ₗᵢ[ℝ] V) : f ∘ A = f := by
  funext x
  exact hf _ _ (A.norm_map x)

/-- **Radiality is invariance under reflections.** On a real inner product space, if
$\|x\| = \|y\|$ then the reflection in the hyperplane orthogonal to $x - y$ is a linear
isometry sending $x$ to $y$; hence a function invariant under all linear isometries is
radial. -/
theorem radial_of_comp_linearIsometryEquiv {V F : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {f : V → F} (hf : ∀ A : V ≃ₗᵢ[ℝ] V, ∀ x, f (A x) = f x) :
    Radial f := by
  intro x y hxy
  have h := hf (Submodule.reflection (ℝ ∙ (x - y))ᗮ) x
  rw [Submodule.reflection_sub hxy] at h
  exact h.symm

/-- **The Fourier transform of a radial function is radial.** Let $V$ be a finite-dimensional
real inner product space and $f : V \to E$ radial. Then
$\hat f(\xi) = \int f(x) e^{-2\pi i \langle x, \xi \rangle}\,dx$ is radial. No integrability is
needed, by the totalized Bochner integral. -/
theorem Radial.fourier_fun {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : V → E} (hf : Radial f) :
    Radial (𝓕 f) := by
  refine radial_of_comp_linearIsometryEquiv fun A x ↦ ?_
  rw [← Real.fourier_comp_linearIsometry A f x, hf.comp_linearIsometryEquiv A]

/-- **The Fourier transform of a radial Schwartz function is radial.** If $f$ is a radial
complex-valued Schwartz function on $\mathbb{R}^n$, then so is its Fourier transform. -/
theorem Radial.fourier {n : ℕ} {f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hf : Radial f) :
    Radial (FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) f) := by
  rw [FourierTransform.fourierCLM_apply, SchwartzMap.fourier_coe]
  exact hf.fourier_fun

/-! ### Rapid decrease of the samples -/

/-- **A polynomial weight bound gives rapid decrease.** If for every $m$ the products
$(2k)^m |a_k|$ are bounded, then $(a_k)_{k \ge k_0}$ is rapidly decreasing. -/
theorem rapidlyDecreasing_of_bound {k₀ : ℕ} {a : Set.Ici k₀ → ℂ}
    (h : ∀ m : ℕ, ∃ C : ℝ, ∀ k : Set.Ici k₀, (2 * (k.1 : ℝ)) ^ m * ‖a k‖ ≤ C) :
    RapidlyDecreasing a := by
  intro m
  obtain ⟨C, hC⟩ := h (m + 1)
  have hk : Tendsto (fun k : Set.Ici k₀ ↦ ((k.1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_Ici_atTop.mp tendsto_id)
  have hup : Tendsto (fun k : Set.Ici k₀ ↦ C / 2 ^ (m + 1) * ((k.1 : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hk).const_mul (C / 2 ^ (m + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun k ↦ by positivity) ?_
  filter_upwards [hk.eventually_gt_atTop 0] with k hkpos
  have hkey : ((k.1 : ℝ)) ^ m * ‖a k‖ =
      (2 * (k.1 : ℝ)) ^ (m + 1) * ‖a k‖ * ((2 ^ (m + 1))⁻¹ * ((k.1 : ℝ))⁻¹) := by
    field_simp
    ring
  rw [hkey, show C / 2 ^ (m + 1) * ((k.1 : ℝ))⁻¹ = C * ((2 ^ (m + 1))⁻¹ * ((k.1 : ℝ))⁻¹) by ring]
  exact mul_le_mul_of_nonneg_right (hC k) (by positivity)

section samples

variable {n : ℕ} [NeZero n] {k₀ : ℕ}

/-- **Weights at the sample radii.** For every natural number $k$ and every $m$, the point
$x = \sqrt{2k}\, e_1$ satisfies $\|x\|^{2m} = (2k)^m$. -/
theorem norm_realIncl_sqrt_pow (k m : ℕ) :
    ‖(realIncl (Real.sqrt (2 * (k : ℝ))) : EuclideanSpace ℝ (Fin n))‖ ^ (2 * m) =
      (2 * (k : ℝ)) ^ m := by
  rw [norm_realIncl, abs_of_nonneg (Real.sqrt_nonneg _), pow_mul,
    Real.sq_sqrt (by positivity)]

/-- **Values of a Schwartz function at the sample radii decrease rapidly.** For every
Schwartz function $g$ on $\mathbb{R}^n$, the sequence $g(\sqrt{2k}\, e_1)$, $k \ge k_0$, is
rapidly decreasing. -/
theorem rapidlyDecreasing_apply (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    RapidlyDecreasing (k₀ := k₀) fun k ↦ g (realIncl (Real.sqrt (2 * (k.1 : ℝ)))) := by
  refine rapidlyDecreasing_of_bound fun m ↦ ?_
  obtain ⟨C, -, hC⟩ := g.decay (2 * m) 0
  refine ⟨C, fun k ↦ ?_⟩
  have h := hC (realIncl (Real.sqrt (2 * (k.1 : ℝ))))
  rwa [norm_iteratedFDeriv_zero, norm_realIncl_sqrt_pow] at h

/-- **Radial derivatives of a Schwartz function along the axis.** For every Schwartz function
$g$ on $\mathbb{R}^n$ and every real $r$, the derivative of $s \mapsto g(s e_1)$ at $r$ is
$Dg(r e_1)\, e_1$. -/
theorem deriv_comp_realIncl (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (r : ℝ) :
    deriv (g ∘ realIncl) r = fderiv ℝ g (realIncl r) (realIncl 1) :=
  ((g.differentiableAt.hasFDerivAt).comp_hasDerivAt r (hasDerivAt_realIncl r)).deriv

/-- **Radial derivatives at the sample radii decrease rapidly.** For every Schwartz function
$g$ on $\mathbb{R}^n$, the sequence of derivatives of $r \mapsto g(r e_1)$ at
$r = \sqrt{2k}$, $k \ge k_0$, is rapidly decreasing. -/
theorem rapidlyDecreasing_deriv (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    RapidlyDecreasing (k₀ := k₀) fun k ↦ deriv (g ∘ realIncl) (Real.sqrt (2 * (k.1 : ℝ))) := by
  refine rapidlyDecreasing_of_bound fun m ↦ ?_
  obtain ⟨C, -, hC⟩ := g.decay (2 * m) 1
  refine ⟨C, fun k ↦ ?_⟩
  set x : EuclideanSpace ℝ (Fin n) := realIncl (Real.sqrt (2 * (k.1 : ℝ)))
  have h := hC x
  rw [norm_iteratedFDeriv_one, norm_realIncl_sqrt_pow] at h
  have hle : ‖deriv (g ∘ realIncl) (Real.sqrt (2 * (k.1 : ℝ)))‖ ≤ ‖fderiv ℝ g x‖ := by
    rw [deriv_comp_realIncl]
    refine ((fderiv ℝ g x).le_opNorm _).trans ?_
    rw [norm_realIncl, abs_one, mul_one]
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans h

/-- **The samples of a Schwartz function are rapidly decreasing.** For every complex-valued
Schwartz function $f$ on $\mathbb{R}^n$ (radial or not) and every $k_0$, the four sample
sequences $f(r_k e_1)$, $\hat f(r_k e_1)$, $\frac{d}{dr} f(r e_1)|_{r_k}$ and
$\frac{d}{dr} \hat f(r e_1)|_{r_k}$, with $r_k = \sqrt{2k}$ and $k \ge k_0$, are rapidly
decreasing. -/
theorem coeffs_rapidlyDecreasing (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    RapidlyDecreasingSamples (coeffs n k₀ f) := by
  intro j
  fin_cases j
  · exact rapidlyDecreasing_apply f
  · exact rapidlyDecreasing_apply _
  · exact rapidlyDecreasing_deriv f
  · exact rapidlyDecreasing_deriv _

end samples

/-! ### The forward map -/

/-- **The CKMRV forward map.** For $n \ge 1$ and $k_0 \ge 0$, the sampling map sends a radial
Schwartz function $f$ on $\mathbb{R}^n$ to its four rapidly decreasing sample sequences
$(f(r_k e_1), \hat f(r_k e_1), \frac{d}{dr} f(r e_1)|_{r_k}, \frac{d}{dr} \hat f(r e_1)|_{r_k})$,
$r_k = \sqrt{2k}$, $k \ge k_0$. -/
noncomputable def forwardMap (n k₀ : ℕ) [NeZero n] : RadialSchwartz n → RapidSampleData k₀ :=
  fun f ↦ ⟨coeffs n k₀ f.1, coeffs_rapidlyDecreasing f.1⟩

/-- The forward map is the sampling map. -/
@[simp]
theorem forwardMap_apply_coe {n k₀ : ℕ} [NeZero n] (f : RadialSchwartz n) :
    (forwardMap n k₀ f).1 = coeffs n k₀ f.1 :=
  rfl

/-- **The interpolation property is bijectivity of the forward map.** For $n \ge 1$ and
$k_0 \ge 0$, $\mathrm{CKMRV}(n, k_0)$ holds if and only if the sampling map from radial Schwartz
functions to rapidly decreasing sample data is bijective. -/
theorem ckmrv_iff_bijective_forwardMap {n k₀ : ℕ} [NeZero n] :
    CKMRV n k₀ ↔ Function.Bijective (forwardMap n k₀) := by
  constructor
  · rintro ⟨e, he⟩
    have : forwardMap n k₀ = e := funext fun f ↦ Subtype.ext (he f).symm
    rw [this]
    exact e.bijective
  · intro h
    exact ⟨Equiv.ofBijective _ h, fun f ↦ rfl⟩

/-- **Injectivity of the forward map is uniqueness.** The forward map is injective exactly
when two radial Schwartz functions with the same samples are equal. -/
theorem injective_forwardMap_iff {n k₀ : ℕ} [NeZero n] :
    Function.Injective (forwardMap n k₀) ↔
      ∀ f g : RadialSchwartz n, coeffs n k₀ f.1 = coeffs n k₀ g.1 → f = g := by
  refine ⟨fun h f g hfg ↦ h (Subtype.ext hfg), fun h f g hfg ↦ h f g ?_⟩
  simpa using congrArg Subtype.val hfg

end MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim
