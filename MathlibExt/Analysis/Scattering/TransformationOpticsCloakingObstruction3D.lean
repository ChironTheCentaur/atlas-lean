/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Transformation Optics, Pushforward Invariance & the Anisotropic Cloaking Obstruction (3D)

Track AA rung AA2. For a coefficient pair `(A, q)` on `ℝⁿ` (conductivity/inverse-density matrix
field `A`, potential `q`) and a change of variables `Φ`, the **pushforward**
`(Φ_* A)(y) = |det DΦ(x)|⁻¹ DΦ(x) A(x) DΦ(x)ᵀ`, `(Φ_* q)(y) = |det DΦ(x)|⁻¹ q(x)` (`x = Φ⁻¹ y`)
leaves the weak form `∫ ⟪A∇u,∇v⟫ - k² q u v` of `∇·(A∇u) + k² q u = 0` invariant. When `Φ` fixes
everything outside a closed set `K`, the pushed medium agrees with `(A, q)` outside `K`, and all
exterior measurements coincide: this is the transformation-optics cloaking obstruction to
uniqueness for **anisotropic** media.

## Main results

1. `form_push_image`, `Diffeo1.form_push`: exact weak-form invariance by Mathlib's change of
   variables `integral_image_eq_integral_abs_det_fderiv_smul` and the gradient chain rule
   `gradient_comp` (`∇(u∘Φ) = DΦᵀ ∇u∘Φ`). No integrability hypotheses (Bochner convention).
2. `Diffeo1.pushA_eq_of_not_mem`, `Diffeo1.pushq_eq_of_not_mem`: the pushed medium is unchanged
   outside `K`.
3. `Diffeo1.isWeakSol_push_iff`, `Diffeo1.exteriorData_push`, `Diffeo1.dtnData_push`: weak
   solutions correspond (`u ↦ u ∘ Φ⁻¹`), the exterior Cauchy data on `S \ K` and the weak
   Dirichlet-to-Neumann data (exterior values of `u`, `w` and the weak flux pairing) coincide,
   for every measurable `S ⊇ K` (`S = univ`: whole-space scattering; `S = B_R`: boundary data).
4. `radialDiffeo`: the explicit smooth radial gauge family `Φ_ε(x) = λ_ε(‖x‖²) x`,
   `λ_ε(t) = 1 - ε + ε · smoothTransition(t/ρ²)` (`= f_ε(‖x‖) x/‖x‖`, `f_ε(r) = r λ_ε(r²)`),
   proved to be a differentiable bijection with differentiable inverse fixing `‖x‖ > ρ`;
   `Φ_0 = id` (`radialMap_zero_eps`).
5. `cloaking_obstruction_3D`: for `0 < ε < 1`, `0 < ρ < R`, every `k`, the medium
   `(A_ε, q_ε) = (Φ_ε)_*(I, 1)` differs from `(I, 1)` (`A_ε(0) = (1-ε)⁻¹ I`, `q_ε(0) = (1-ε)⁻³`),
   is strictly anisotropic (`cloakA_not_isotropic`), equals `(I, 1)` outside `closedBall 0 ρ`,
   and has the same whole-space exterior data and the same weak DtN data on `B_R`.

## Scope

* Fields are real-valued (real coefficients: real and imaginary parts of a time-harmonic field
  decouple). Weak solutions are differentiable functions tested against differentiable
  compactly supported functions with `tsupport ⊆ S`; no Sobolev or PDE solution theory, and no
  radiation condition is needed since the exterior fields are literally equal.
* `Diffeo1` asks for a differentiable bijection with differentiable inverse; every `C¹`/`C²`
  diffeomorphism qualifies. No singular (blow-up) cloak is used: a smooth boundary-fixing gauge
  already gives non-uniqueness. The obstruction is anisotropic, so it is consistent with
  isotropic uniqueness and with Step 48's non-invisibility of absorbing scatterers
  (`no_invisible_absorbing_scatterer_3D`, a different, lossy class).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TransformationOpticsCloaking

open MeasureTheory InnerProductSpace Set Metric Filter Topology
open scoped RealInnerProductSpace

/-- Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-! ## 1. Pointwise pushforward -/

/-- Pushforward of a conductivity matrix by a Jacobian `J`: `|det J|⁻¹ • J A Jᵀ`. -/
def pushMat (J A : E n →L[ℝ] E n) : E n →L[ℝ] E n :=
  |J.det|⁻¹ • (J ∘L A ∘L ContinuousLinearMap.adjoint J)

/-- Pushforward conductivity `(Φ_* A)(y) = |det DΦ(x)|⁻¹ DΦ(x) A(x) DΦ(x)ᵀ`, `x = Ψ y`. -/
def pushA (Ψ : E n → E n) (D : E n → E n →L[ℝ] E n) (A : E n → E n →L[ℝ] E n) :
    E n → E n →L[ℝ] E n :=
  fun y => pushMat (D (Ψ y)) (A (Ψ y))

/-- Pushforward potential `(Φ_* q)(y) = |det DΦ(x)|⁻¹ q(x)`, `x = Ψ y`. -/
def pushq (Ψ : E n → E n) (D : E n → E n →L[ℝ] E n) (q : E n → ℝ) : E n → ℝ :=
  fun y => |(D (Ψ y)).det|⁻¹ * q (Ψ y)

/-- Density of the weak (Helmholtz/Schrödinger-type) form
`⟪A ∇u, ∇v⟫ - k² q u v`. -/
def formDensity (A : E n → E n →L[ℝ] E n) (q : E n → ℝ) (k : ℝ) (u v : E n → ℝ)
    (x : E n) : ℝ :=
  ⟪A x (gradient u x), gradient v x⟫ - k ^ 2 * q x * u x * v x

/-- The weak form `∫_S ⟪A ∇u, ∇v⟫ - k² q u v`. -/
def form (A : E n → E n →L[ℝ] E n) (q : E n → ℝ) (k : ℝ) (u v : E n → ℝ)
    (S : Set (E n)) : ℝ :=
  ∫ x in S, formDensity A q k u v x

theorem pushMat_inner (J A : E n →L[ℝ] E n) (g h : E n) :
    ⟪pushMat J A g, h⟫ =
      |J.det|⁻¹ * ⟪A (ContinuousLinearMap.adjoint J g), ContinuousLinearMap.adjoint J h⟫ := by
  simp only [pushMat, smul_apply, ContinuousLinearMap.comp_apply,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_right]

/-- Chain rule for gradients: `∇(u ∘ Φ)(x) = DΦ(x)ᵀ ∇u(Φ x)`. -/
theorem gradient_comp {u : E n → ℝ} {Φ : E n → E n} {J : E n →L[ℝ] E n} {x : E n}
    (hu : DifferentiableAt ℝ u (Φ x)) (hΦ : HasFDerivAt Φ J x) :
    gradient (u ∘ Φ) x = ContinuousLinearMap.adjoint J (gradient u (Φ x)) := by
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [gradient, toDual_symm_apply]
  rw [(hu.hasFDerivAt.comp x hΦ).fderiv]
  rfl

/-- Pointwise transformation law of the weak-form density. -/
theorem formDensity_push {Φ Ψ : E n → E n} {D : E n → E n →L[ℝ] E n}
    {A : E n → E n →L[ℝ] E n} {q : E n → ℝ} {k : ℝ} {u v : E n → ℝ} {x : E n}
    (hΨ : Ψ (Φ x) = x) (hdet : (D x).det ≠ 0) (hΦ : HasFDerivAt Φ (D x) x)
    (hu : DifferentiableAt ℝ u (Φ x)) (hv : DifferentiableAt ℝ v (Φ x)) :
    |(D x).det| * formDensity (pushA Ψ D A) (pushq Ψ D q) k u v (Φ x) =
      formDensity A q k (u ∘ Φ) (v ∘ Φ) x := by
  have ha : |(D x).det| ≠ 0 := abs_ne_zero.mpr hdet
  simp only [formDensity, pushA, pushq, hΨ, pushMat_inner, gradient_comp hu hΦ,
    gradient_comp hv hΦ, Function.comp_apply]
  field_simp

/-- **Weak-form invariance (change of variables).** For `Φ` differentiable on a measurable set
`S` with a left inverse `Ψ` and nonvanishing Jacobian, the pushed-forward weak form on `Φ '' S`
equals the original weak form of the pulled-back functions on `S`. -/
theorem form_push_image {S : Set (E n)} (hS : MeasurableSet S) {Φ Ψ : E n → E n}
    {D : E n → E n →L[ℝ] E n} (A : E n → E n →L[ℝ] E n) (q : E n → ℝ) (k : ℝ)
    {u v : E n → ℝ} (hΦ : ∀ x ∈ S, HasFDerivAt Φ (D x) x) (hΨ : ∀ x ∈ S, Ψ (Φ x) = x)
    (hdet : ∀ x ∈ S, (D x).det ≠ 0) (hu : ∀ x ∈ S, DifferentiableAt ℝ u (Φ x))
    (hv : ∀ x ∈ S, DifferentiableAt ℝ v (Φ x)) :
    form (pushA Ψ D A) (pushq Ψ D q) k u v (Φ '' S) = form A q k (u ∘ Φ) (v ∘ Φ) S := by
  have hinj : InjOn Φ S := fun x hx y hy hxy => by rw [← hΨ x hx, hxy, hΨ y hy]
  rw [form, integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun x hx => (hΦ x hx).hasFDerivWithinAt) hinj]
  refine setIntegral_congr_fun hS (fun x hx => ?_)
  simp only [smul_eq_mul]
  exact formDensity_push (hΨ x hx) (hdet x hx) (hΦ x hx) (hu x hx) (hv x hx)

/-! ## 2. Differentiable changes of variables fixing the exterior of a closed set -/

/-- A bijection `Φ : ℝⁿ → ℝⁿ` differentiable everywhere with differentiable inverse (a
`C¹`/`C²` diffeomorphism is one). `D`, `Dinv` are the Jacobians of `Φ`, `Φ⁻¹`. -/
structure Diffeo1 (n : ℕ) where
  /-- The underlying bijection. -/
  toEquiv : E n ≃ E n
  /-- Jacobian of `Φ`. -/
  D : E n → E n →L[ℝ] E n
  /-- Jacobian of `Φ⁻¹`. -/
  Dinv : E n → E n →L[ℝ] E n
  hasFDerivAt : ∀ x, HasFDerivAt toEquiv (D x) x
  hasFDerivAt_symm : ∀ y, HasFDerivAt toEquiv.symm (Dinv y) y

namespace Diffeo1

variable (Φ : Diffeo1 n)

/-- Pushforward conductivity `Φ_* A`. -/
def pushA (A : E n → E n →L[ℝ] E n) : E n → E n →L[ℝ] E n :=
  TransformationOpticsCloaking.pushA Φ.toEquiv.symm Φ.D A

/-- Pushforward potential `Φ_* q`. -/
def pushq (q : E n → ℝ) : E n → ℝ :=
  TransformationOpticsCloaking.pushq Φ.toEquiv.symm Φ.D q

theorem det_ne_zero (x : E n) : (Φ.D x).det ≠ 0 := by
  have h1 : HasFDerivAt (Φ.toEquiv.symm ∘ Φ.toEquiv) ((Φ.Dinv (Φ.toEquiv x)).comp (Φ.D x)) x :=
    (Φ.hasFDerivAt_symm _).comp x (Φ.hasFDerivAt x)
  have hid : (Φ.toEquiv.symm ∘ Φ.toEquiv) = id := funext Φ.toEquiv.symm_apply_apply
  rw [hid] at h1
  have hc : (Φ.Dinv (Φ.toEquiv x)).comp (Φ.D x) = ContinuousLinearMap.id ℝ (E n) :=
    h1.unique (hasFDerivAt_id x)
  have h2 : (Φ.Dinv (Φ.toEquiv x)).det * (Φ.D x).det = 1 := by
    have := congrArg ContinuousLinearMap.det hc
    simpa [ContinuousLinearMap.det, ContinuousLinearMap.coe_comp, LinearMap.det_comp] using this
  exact right_ne_zero_of_mul_eq_one h2

theorem continuous_toEquiv : Continuous Φ.toEquiv :=
  continuous_iff_continuousAt.2 fun x => (Φ.hasFDerivAt x).continuousAt

theorem continuous_toEquiv_symm : Continuous Φ.toEquiv.symm :=
  continuous_iff_continuousAt.2 fun y => (Φ.hasFDerivAt_symm y).continuousAt

/-- `Φ` as a homeomorphism. -/
def toHomeomorph : E n ≃ₜ E n where
  toEquiv := Φ.toEquiv
  continuous_toFun := Φ.continuous_toEquiv
  continuous_invFun := Φ.continuous_toEquiv_symm

theorem differentiable_comp {u : E n → ℝ} (hu : Differentiable ℝ u) :
    Differentiable ℝ (u ∘ Φ.toEquiv) :=
  fun x => (hu _).comp x (Φ.hasFDerivAt x).differentiableAt

theorem differentiable_comp_symm {u : E n → ℝ} (hu : Differentiable ℝ u) :
    Differentiable ℝ (u ∘ Φ.toEquiv.symm) :=
  fun y => (hu _).comp y (Φ.hasFDerivAt_symm y).differentiableAt

/-- **Weak-form invariance** on any measurable `S` with `Φ '' S = S`. -/
theorem form_push {S : Set (E n)} (hS : MeasurableSet S) (hΦS : Φ.toEquiv '' S = S)
    (A : E n → E n →L[ℝ] E n) (q : E n → ℝ) (k : ℝ) {u v : E n → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    form (Φ.pushA A) (Φ.pushq q) k u v S =
      form A q k (u ∘ Φ.toEquiv) (v ∘ Φ.toEquiv) S := by
  conv_lhs => rw [← hΦS]
  exact form_push_image hS A q k (fun x _ => Φ.hasFDerivAt x)
    (fun x _ => Φ.toEquiv.symm_apply_apply x) (fun x _ => Φ.det_ne_zero x)
    (fun x _ => hu _) (fun x _ => hv _)

/-- If `Φ` fixes every point outside a closed set `K`, its Jacobian is the identity there. -/
theorem D_eq_id_of_not_mem {K : Set (E n)} (hK : IsClosed K)
    (hfix : ∀ x ∉ K, Φ.toEquiv x = x) {x : E n} (hx : x ∉ K) :
    Φ.D x = ContinuousLinearMap.id ℝ (E n) := by
  have hev : (Φ.toEquiv : E n → E n) =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds hx) fun y hy => hfix y hy
  exact (Φ.hasFDerivAt x).unique ((hasFDerivAt_id x).congr_of_eventuallyEq hev)

theorem symm_eq_of_not_mem {K : Set (E n)} (hfix : ∀ x ∉ K, Φ.toEquiv x = x) {y : E n}
    (hy : y ∉ K) : Φ.toEquiv.symm y = y := by
  rw [Equiv.symm_apply_eq, hfix y hy]

/-- **The pushed-forward medium is unchanged outside `K`.** -/
theorem pushA_eq_of_not_mem {K : Set (E n)} (hK : IsClosed K)
    (hfix : ∀ x ∉ K, Φ.toEquiv x = x) (A : E n → E n →L[ℝ] E n) {y : E n} (hy : y ∉ K) :
    Φ.pushA A y = A y := by
  simp only [pushA, TransformationOpticsCloaking.pushA, pushMat, Φ.symm_eq_of_not_mem hfix hy,
    Φ.D_eq_id_of_not_mem hK hfix hy, ContinuousLinearMap.adjoint_id]
  ext v
  simp [ContinuousLinearMap.det]

theorem pushq_eq_of_not_mem {K : Set (E n)} (hK : IsClosed K)
    (hfix : ∀ x ∉ K, Φ.toEquiv x = x) (q : E n → ℝ) {y : E n} (hy : y ∉ K) :
    Φ.pushq q y = q y := by
  simp [pushq, TransformationOpticsCloaking.pushq, Φ.symm_eq_of_not_mem hfix hy,
    Φ.D_eq_id_of_not_mem hK hfix hy, ContinuousLinearMap.det]

/-- A bijection fixing `Kᶜ` maps every superset of `K` onto itself. -/
theorem image_eq_of_subset {K S : Set (E n)} (hfix : ∀ x ∉ K, Φ.toEquiv x = x)
    (hKS : K ⊆ S) : Φ.toEquiv '' S = S := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_contra hy
    have hyK : Φ.toEquiv x ∉ K := fun h => hy (hKS h)
    have := hfix _ hyK
    rw [Φ.toEquiv.apply_eq_iff_eq] at this
    exact hy (by rw [this]; exact hx)
  · intro hy
    refine ⟨Φ.toEquiv.symm y, ?_, Φ.toEquiv.apply_symm_apply y⟩
    by_cases h : Φ.toEquiv.symm y ∈ K
    · exact hKS h
    · have := hfix _ h
      rw [Φ.toEquiv.apply_symm_apply] at this
      rw [← this]
      exact hy

theorem preimage_eq_of_subset {K S : Set (E n)} (hfix : ∀ x ∉ K, Φ.toEquiv x = x)
    (hKS : K ⊆ S) : Φ.toEquiv ⁻¹' S = S := by
  conv_lhs => rw [← Φ.image_eq_of_subset hfix hKS]
  exact Φ.toEquiv.preimage_image S

end Diffeo1

/-! ## 3. Weak solutions, exterior (Cauchy) data and the weak Dirichlet-to-Neumann pairing -/

/-- Test functions supported in `S`: differentiable, compactly supported, `tsupport ⊆ S`. -/
def IsTest (S : Set (E n)) (v : E n → ℝ) : Prop :=
  Differentiable ℝ v ∧ HasCompactSupport v ∧ tsupport v ⊆ S

/-- `u` is a weak solution of `∇·(A∇u) + k² q u = 0` in `S`. -/
def IsWeakSol (A : E n → E n →L[ℝ] E n) (q : E n → ℝ) (k : ℝ) (S : Set (E n))
    (u : E n → ℝ) : Prop :=
  Differentiable ℝ u ∧ ∀ v, IsTest S v → form A q k u v S = 0

/-- Exterior (Cauchy) data: restrictions to `S \ K` of the weak solutions in `S`. -/
def exteriorData (A : E n → E n →L[ℝ] E n) (q : E n → ℝ) (k : ℝ) (S K : Set (E n)) :
    Set ((S \ K : Set (E n)) → ℝ) :=
  {f | ∃ u, IsWeakSol A q k S u ∧ (S \ K).domRestrict u = f}

/-- Weak Dirichlet-to-Neumann data: for every weak solution `u` and every differentiable `w`,
the exterior values of `u`, `w` together with the weak flux pairing `∫_S ⟪A∇u,∇w⟫ - k²quw`
(Green's formula: `= ∫_{∂S} (A∇u·ν) w` for a classical solution). -/
def dtnData (A : E n → E n →L[ℝ] E n) (q : E n → ℝ) (k : ℝ) (S K : Set (E n)) :
    Set (((S \ K : Set (E n)) → ℝ) × ((S \ K : Set (E n)) → ℝ) × ℝ) :=
  {t | ∃ u w, IsWeakSol A q k S u ∧ Differentiable ℝ w ∧
    t = ((S \ K).domRestrict u, (S \ K).domRestrict w, form A q k u w S)}

namespace Diffeo1

variable (Φ : Diffeo1 n)

theorem isTest_comp {K S : Set (E n)} (hfix : ∀ x ∉ K, Φ.toEquiv x = x) (hKS : K ⊆ S)
    {v : E n → ℝ} (hv : IsTest S v) : IsTest S (v ∘ Φ.toEquiv) := by
  refine ⟨Φ.differentiable_comp hv.1, hv.2.1.comp_homeomorph Φ.toHomeomorph, ?_⟩
  have h := tsupport_comp_eq_preimage v Φ.toHomeomorph
  change tsupport (v ∘ Φ.toHomeomorph) ⊆ S
  rw [h]
  calc Φ.toHomeomorph ⁻¹' tsupport v ⊆ Φ.toEquiv ⁻¹' S := preimage_mono hv.2.2
    _ = S := Φ.preimage_eq_of_subset hfix hKS

theorem isTest_comp_symm {K S : Set (E n)} (hfix : ∀ x ∉ K, Φ.toEquiv x = x) (hKS : K ⊆ S)
    {v : E n → ℝ} (hv : IsTest S v) : IsTest S (v ∘ Φ.toEquiv.symm) := by
  refine ⟨Φ.differentiable_comp_symm hv.1, hv.2.1.comp_homeomorph Φ.toHomeomorph.symm, ?_⟩
  have h := tsupport_comp_eq_preimage v Φ.toHomeomorph.symm
  change tsupport (v ∘ Φ.toHomeomorph.symm) ⊆ S
  rw [h]
  calc Φ.toHomeomorph.symm ⁻¹' tsupport v ⊆ Φ.toEquiv.symm ⁻¹' S := preimage_mono hv.2.2
    _ = Φ.toEquiv '' S := (Φ.toEquiv.image_eq_preimage_symm S).symm
    _ = S := Φ.image_eq_of_subset hfix hKS

/-- **Weak solutions correspond.** `u` solves the original problem in `S` iff `u ∘ Φ⁻¹` solves
the pushed-forward one, for every measurable `S ⊇ K`. -/
theorem isWeakSol_push_iff {K S : Set (E n)} (hS : MeasurableSet S)
    (hfix : ∀ x ∉ K, Φ.toEquiv x = x) (hKS : K ⊆ S) (A : E n → E n →L[ℝ] E n)
    (q : E n → ℝ) (k : ℝ) (u : E n → ℝ) :
    IsWeakSol (Φ.pushA A) (Φ.pushq q) k S (u ∘ Φ.toEquiv.symm) ↔ IsWeakSol A q k S u := by
  have hSS := Φ.image_eq_of_subset hfix hKS
  have hcomp : (u ∘ Φ.toEquiv.symm) ∘ Φ.toEquiv = u := by
    funext x; simp
  constructor
  · rintro ⟨hd, h⟩
    have hu : Differentiable ℝ u := by
      have := Φ.differentiable_comp hd; rwa [hcomp] at this
    refine ⟨hu, fun v hv => ?_⟩
    have hv' := Φ.isTest_comp_symm hfix hKS hv
    have := h _ hv'
    rw [Φ.form_push hS hSS A q k hd hv'.1, hcomp] at this
    have hvv : (v ∘ Φ.toEquiv.symm) ∘ Φ.toEquiv = v := by funext x; simp
    rwa [hvv] at this
  · rintro ⟨hu, h⟩
    refine ⟨Φ.differentiable_comp_symm hu, fun v hv => ?_⟩
    rw [Φ.form_push hS hSS A q k (Φ.differentiable_comp_symm hu) hv.1, hcomp]
    exact h _ (Φ.isTest_comp hfix hKS hv)

theorem restrict_comp_symm {K S : Set (E n)} (hfix : ∀ x ∉ K, Φ.toEquiv x = x)
    (u : E n → ℝ) : (S \ K).domRestrict (u ∘ Φ.toEquiv.symm) = (S \ K).domRestrict u := by
  funext ⟨y, hy⟩
  change u (Φ.toEquiv.symm y) = u y
  rw [Φ.symm_eq_of_not_mem hfix hy.2]

theorem restrict_comp {K S : Set (E n)} (hfix : ∀ x ∉ K, Φ.toEquiv x = x)
    (u : E n → ℝ) : (S \ K).domRestrict (u ∘ Φ.toEquiv) = (S \ K).domRestrict u := by
  funext ⟨y, hy⟩
  change u (Φ.toEquiv y) = u y
  rw [hfix y hy.2]

/-- **Exterior-data invariance**: the Cauchy data of weak solutions on `S \ K` coincide. -/
theorem exteriorData_push {K S : Set (E n)} (hS : MeasurableSet S)
    (hfix : ∀ x ∉ K, Φ.toEquiv x = x) (hKS : K ⊆ S) (A : E n → E n →L[ℝ] E n)
    (q : E n → ℝ) (k : ℝ) :
    exteriorData (Φ.pushA A) (Φ.pushq q) k S K = exteriorData A q k S K := by
  ext f
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w ∘ Φ.toEquiv, ?_, Φ.restrict_comp hfix w⟩
    rw [← Φ.isWeakSol_push_iff hS hfix hKS]
    have : (w ∘ Φ.toEquiv) ∘ Φ.toEquiv.symm = w := by funext x; simp
    rwa [this]
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u ∘ Φ.toEquiv.symm, (Φ.isWeakSol_push_iff hS hfix hKS A q k u).2 hu,
      Φ.restrict_comp_symm hfix u⟩

/-- **Weak DtN invariance**: the weak Dirichlet-to-Neumann data coincide. -/
theorem dtnData_push {K S : Set (E n)} (hS : MeasurableSet S)
    (hfix : ∀ x ∉ K, Φ.toEquiv x = x) (hKS : K ⊆ S) (A : E n → E n →L[ℝ] E n)
    (q : E n → ℝ) (k : ℝ) :
    dtnData (Φ.pushA A) (Φ.pushq q) k S K = dtnData A q k S K := by
  have hSS := Φ.image_eq_of_subset hfix hKS
  ext t
  constructor
  · rintro ⟨u, w, hu, hw, rfl⟩
    refine ⟨u ∘ Φ.toEquiv, w ∘ Φ.toEquiv, ?_, Φ.differentiable_comp hw, ?_⟩
    · rw [← Φ.isWeakSol_push_iff hS hfix hKS]
      have : (u ∘ Φ.toEquiv) ∘ Φ.toEquiv.symm = u := by funext x; simp
      rwa [this]
    · rw [Φ.restrict_comp hfix u, Φ.restrict_comp hfix w, Φ.form_push hS hSS A q k hu.1 hw]
  · rintro ⟨u, w, hu, hw, rfl⟩
    refine ⟨u ∘ Φ.toEquiv.symm, w ∘ Φ.toEquiv.symm,
      (Φ.isWeakSol_push_iff hS hfix hKS A q k u).2 hu, Φ.differentiable_comp_symm hw, ?_⟩
    have h1 : (u ∘ Φ.toEquiv.symm) ∘ Φ.toEquiv = u := by funext x; simp
    have h2 : (w ∘ Φ.toEquiv.symm) ∘ Φ.toEquiv = w := by funext x; simp
    rw [Φ.restrict_comp_symm hfix u, Φ.restrict_comp_symm hfix w,
      Φ.form_push hS hSS A q k (Φ.differentiable_comp_symm hu.1)
        (Φ.differentiable_comp_symm hw), h1, h2]

end Diffeo1

/-! ## 4. The explicit smooth radial gauge family `Φ_ε(x) = λ_ε(‖x‖²) x` -/

/-- Radial scaling factor `λ_ε(t) = 1 - ε + ε · smoothTransition(t/ρ²)`: equals `1 - ε` at
`t = 0`, `1` for `t ≥ ρ²`, smooth and nondecreasing. -/
def lam (ε ρ t : ℝ) : ℝ := 1 - ε + ε * Real.smoothTransition (t / ρ ^ 2)

/-- Derivative of `lam` in `t`. -/
def lamD (ε ρ t : ℝ) : ℝ := ε * (deriv Real.smoothTransition (t / ρ ^ 2) * (ρ ^ 2)⁻¹)

/-- The radial gauge map `Φ_ε(x) = λ_ε(‖x‖²) • x` (`= f_ε(‖x‖) x/‖x‖` with
`f_ε(r) = r λ_ε(r²)`). -/
def radialMap (ε ρ : ℝ) (x : E n) : E n := lam ε ρ (‖x‖ ^ 2) • x

/-- Radial profile `f_ε(r) = r λ_ε(r²)`. -/
def profile (ε ρ r : ℝ) : ℝ := r * lam ε ρ (r ^ 2)

/-- Jacobian of the radial map: `λ I + 2 λ' x xᵀ`. -/
def radialD (ε ρ : ℝ) (x : E n) : E n →L[ℝ] E n :=
  lam ε ρ (‖x‖ ^ 2) • ContinuousLinearMap.id ℝ (E n) +
    (lamD ε ρ (‖x‖ ^ 2) • (2 • innerSL ℝ x)).smulRight x

section Radial

variable {ε ρ : ℝ}

theorem lam_ge (hε : 0 ≤ ε) (t : ℝ) : 1 - ε ≤ lam ε ρ t := by
  have := Real.smoothTransition.nonneg (t / ρ ^ 2)
  unfold lam; nlinarith

theorem lam_pos (hε : 0 ≤ ε) (hε1 : ε < 1) (t : ℝ) : 0 < lam ε ρ t :=
  lt_of_lt_of_le (by linarith) (lam_ge hε t)

theorem lam_zero : lam ε ρ 0 = 1 - ε := by
  simp [lam, Real.smoothTransition.zero]

theorem lam_eq_one (hρ : 0 < ρ) {t : ℝ} (ht : ρ ^ 2 ≤ t) : lam ε ρ t = 1 := by
  have h : 1 ≤ t / ρ ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  simp [lam, Real.smoothTransition.one_of_one_le h]

theorem lam_mono (hε : 0 ≤ ε) (hρ : 0 < ρ) : Monotone (lam ε ρ) := by
  intro s t hst
  have h1 : s / ρ ^ 2 ≤ t / ρ ^ 2 := div_le_div_of_nonneg_right hst (by positivity)
  have := Real.smoothTransition.monotone h1
  unfold lam; nlinarith

theorem lamD_nonneg (hε : 0 ≤ ε) (t : ℝ) : 0 ≤ lamD ε ρ t := by
  have := Real.smoothTransition.monotone.deriv_nonneg (x := t / ρ ^ 2)
  unfold lamD; positivity

theorem hasDerivAt_lam (t : ℝ) : HasDerivAt (lam ε ρ) (lamD ε ρ t) t := by
  have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (t / ρ ^ 2))
      (t / ρ ^ 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hdiv : HasDerivAt (fun s : ℝ => s / ρ ^ 2) (1 / ρ ^ 2) t := (hasDerivAt_id t).div_const _
  have := ((hst.comp t hdiv).const_mul ε).const_add (1 - ε)
  have h : lamD ε ρ t = ε * (deriv Real.smoothTransition (t / ρ ^ 2) * (1 / ρ ^ 2)) := by
    rw [one_div]; rfl
  rw [h]
  exact this

theorem hasFDerivAt_radialMap (x : E n) :
    HasFDerivAt (radialMap ε ρ) (radialD ε ρ x) x := by
  have hc : HasFDerivAt (fun y : E n => lam ε ρ (‖y‖ ^ 2))
      (lamD ε ρ (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
    (hasDerivAt_lam _).comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  exact hc.smul (hasFDerivAt_id x)

theorem radialD_apply (x v : E n) :
    radialD ε ρ x v = lam ε ρ (‖x‖ ^ 2) • v + (lamD ε ρ (‖x‖ ^ 2) * (2 * ⟪x, v⟫)) • x := by
  simp [radialD, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

/-- Coercivity `⟪DΦ v, v⟫ ≥ λ ‖v‖²`: the Jacobian is positive definite. -/
theorem inner_radialD_self_ge (hε : 0 ≤ ε) (x v : E n) :
    lam ε ρ (‖x‖ ^ 2) * ‖v‖ ^ 2 ≤ ⟪radialD ε ρ x v, v⟫ := by
  rw [radialD_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  have := lamD_nonneg (ρ := ρ) hε (‖x‖ ^ 2)
  nlinarith [sq_nonneg ⟪x, v⟫]

theorem radialD_injective (hε : 0 ≤ ε) (hε1 : ε < 1) (x : E n) :
    Function.Injective (radialD ε ρ x) := by
  refine (injective_iff_map_eq_zero (radialD ε ρ x)).2 fun v hv => ?_
  have h := inner_radialD_self_ge (ρ := ρ) hε x v
  have hv' : radialD ε ρ x v = 0 := hv
  rw [hv', inner_zero_left] at h
  have hl := lam_pos (ρ := ρ) hε hε1 (‖x‖ ^ 2)
  have : ‖v‖ ^ 2 ≤ 0 := by nlinarith
  have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
  exact norm_eq_zero.mp this

/-- The Jacobian as a continuous linear equivalence. -/
def radialDEquiv (hε : 0 ≤ ε) (hε1 : ε < 1) (x : E n) : E n ≃L[ℝ] E n :=
  (LinearEquiv.ofInjectiveEndo (radialD ε ρ x : E n →ₗ[ℝ] E n)
    (radialD_injective hε hε1 x)).toContinuousLinearEquiv

theorem coe_radialDEquiv (hε : 0 ≤ ε) (hε1 : ε < 1) (x : E n) :
    (radialDEquiv (ρ := ρ) hε hε1 x : E n →L[ℝ] E n) = radialD ε ρ x := by
  ext v; rfl

theorem profile_strictMono (hε : 0 ≤ ε) (hε1 : ε < 1) (hρ : 0 < ρ) :
    StrictMono (profile ε ρ) := by
  intro r r' hr
  have hm := lam_mono (ρ := ρ) hε hρ
  have hp' := lam_pos (ρ := ρ) hε hε1 (r' ^ 2)
  have hp := lam_pos (ρ := ρ) hε hε1 (r ^ 2)
  unfold profile
  rcases le_or_gt 0 r with h0 | h0
  · have : lam ε ρ (r ^ 2) ≤ lam ε ρ (r' ^ 2) := hm (by nlinarith)
    nlinarith
  · rcases le_or_gt r' 0 with h1 | h1
    · have : lam ε ρ (r' ^ 2) ≤ lam ε ρ (r ^ 2) := hm (by nlinarith)
      nlinarith
    · nlinarith

theorem profile_eq_self (hρ : 0 < ρ) {r : ℝ} (hr : ρ ≤ |r|) : profile ε ρ r = r := by
  have : ρ ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs r]; exact pow_le_pow_left₀ hρ.le hr 2
  simp [profile, lam_eq_one hρ this]

theorem continuous_lam : Continuous (lam ε ρ) := by
  unfold lam; fun_prop (disch := exact Real.smoothTransition.continuous)

theorem continuous_profile : Continuous (profile ε ρ) := by
  unfold profile
  exact continuous_id.mul (continuous_lam.comp (continuous_pow 2))

theorem profile_surjective (hρ : 0 < ρ) : Function.Surjective (profile ε ρ) := by
  intro y
  set a := |y| + ρ
  have ha : ρ ≤ a := by have := abs_nonneg y; simp only [a]; linarith
  have hapos : 0 < a := lt_of_lt_of_le hρ ha
  have ha1 : ρ ≤ |-a| := by rw [abs_neg, abs_of_pos hapos]; exact ha
  have ha2 : ρ ≤ |a| := by rw [abs_of_pos hapos]; exact ha
  have h1 : profile ε ρ (-a) = -a := profile_eq_self hρ ha1
  have h2 : profile ε ρ a = a := profile_eq_self hρ ha2
  have hy : y ∈ Icc (profile ε ρ (-a)) (profile ε ρ a) := by
    rw [h1, h2]
    exact ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc (by linarith : -a ≤ a)
    continuous_profile.continuousOn hy
  exact ⟨r, hr⟩

theorem profile_zero : profile ε ρ 0 = 0 := by simp [profile]

theorem radialMap_eq_self {x : E n} (hρ : 0 < ρ)
    (hx : x ∉ closedBall (0 : E n) ρ) : radialMap ε ρ x = x := by
  rw [mem_closedBall, dist_zero_right, not_le] at hx
  have : ρ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hρ.le hx.le 2
  simp [radialMap, lam_eq_one hρ this]

/-- The radial profile as an order isomorphism of `ℝ`. -/
def profileIso (hε : 0 ≤ ε) (hε1 : ε < 1) (hρ : 0 < ρ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (profile ε ρ) (profile_strictMono hε hε1 hρ)
    (profile_surjective hρ)

/-- Inverse radial map `Ψ_ε(y) = (f_ε⁻¹(‖y‖)/‖y‖) • y`. -/
def radialInv (hε : 0 ≤ ε) (hε1 : ε < 1) (hρ : 0 < ρ) (y : E n) : E n :=
  ((profileIso hε hε1 hρ).symm ‖y‖ / ‖y‖) • y

variable (hε : 0 ≤ ε) (hε1 : ε < 1) (hρ : 0 < ρ)
include hε hε1 hρ

theorem profileIso_symm_zero : (profileIso hε hε1 hρ).symm 0 = 0 := by
  rw [OrderIso.symm_apply_eq]; exact (profile_zero).symm

theorem profileIso_symm_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ (profileIso hε hε1 hρ).symm s := by
  rw [← profileIso_symm_zero hε hε1 hρ]; exact (profileIso hε hε1 hρ).symm.monotone hs

theorem profileIso_apply (r : ℝ) : profileIso hε hε1 hρ r = profile ε ρ r := rfl

omit hρ in
theorem norm_radialMap (x : E n) : ‖radialMap ε ρ x‖ = profile ε ρ ‖x‖ := by
  rw [radialMap, norm_smul, Real.norm_eq_abs, abs_of_pos (lam_pos hε hε1 _), profile,
    mul_comm]

theorem norm_radialInv (y : E n) : ‖radialInv hε hε1 hρ y‖ = (profileIso hε hε1 hρ).symm ‖y‖ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [radialInv, profileIso_symm_zero hε hε1 hρ]
  · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    rw [radialInv, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (profileIso_symm_nonneg hε hε1 hρ (norm_nonneg y))
        (norm_nonneg y))]
    field_simp

theorem radialInv_radialMap (x : E n) : radialInv hε hε1 hρ (radialMap ε ρ x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialInv, radialMap]
  · have hl := lam_pos (ρ := ρ) hε hε1 (‖x‖ ^ 2)
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have h1 : (profileIso hε hε1 hρ).symm ‖radialMap ε ρ x‖ = ‖x‖ := by
      rw [norm_radialMap hε hε1, ← profileIso_apply hε hε1 hρ, OrderIso.symm_apply_apply]
    rw [radialInv, h1, norm_radialMap hε hε1, radialMap, smul_smul, profile]
    have : ‖x‖ / (‖x‖ * lam ε ρ (‖x‖ ^ 2)) * lam ε ρ (‖x‖ ^ 2) = 1 := by field_simp
    rw [this, one_smul]

theorem radialMap_radialInv (y : E n) : radialMap ε ρ (radialInv hε hε1 hρ y) = y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [radialInv, radialMap]
  · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    set G := (profileIso hε hε1 hρ).symm ‖y‖
    have hG : profile ε ρ G = ‖y‖ := by
      rw [← profileIso_apply hε hε1 hρ]; exact OrderIso.apply_symm_apply _ _
    rw [radialMap, norm_radialInv hε hε1 hρ, radialInv, smul_smul]
    have : lam ε ρ (G ^ 2) * (G / ‖y‖) = 1 := by
      rw [profile] at hG
      rw [mul_div_assoc', mul_comm, hG, div_self hn]
    rw [this, one_smul]

theorem continuous_radialInv : Continuous (radialInv (n := n) hε hε1 hρ) := by
  rw [continuous_iff_continuousAt]
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h0 : radialInv (n := n) hε hε1 hρ 0 = 0 := by simp [radialInv]
    simp only [h0, sub_zero, norm_radialInv hε hε1 hρ]
    have := ((profileIso hε hε1 hρ).symm.continuous.comp continuous_norm).tendsto (0 : E n)
    simpa [Function.comp_def, profileIso_symm_zero hε hε1 hρ] using this
  · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    unfold radialInv
    exact ((((profileIso hε hε1 hρ).symm.continuous.comp continuous_norm).continuousAt).div
      continuous_norm.continuousAt hn).smul continuousAt_id

theorem hasFDerivAt_radialInv (y : E n) :
    HasFDerivAt (radialInv hε hε1 hρ)
      ((radialDEquiv (ρ := ρ) hε hε1 (radialInv hε hε1 hρ y)).symm : E n →L[ℝ] E n) y := by
  refine HasFDerivAt.of_local_left_inverse (f := radialMap ε ρ)
    (continuous_radialInv hε hε1 hρ).continuousAt ?_
    (Eventually.of_forall (radialMap_radialInv hε hε1 hρ))
  rw [coe_radialDEquiv]
  exact hasFDerivAt_radialMap _

/-- **The radial gauge `Φ_ε` is a differentiable bijection with differentiable inverse.** -/
def radialDiffeo : Diffeo1 n where
  toEquiv :=
    { toFun := radialMap ε ρ
      invFun := radialInv hε hε1 hρ
      left_inv := radialInv_radialMap hε hε1 hρ
      right_inv := radialMap_radialInv hε hε1 hρ }
  D := radialD ε ρ
  Dinv := fun y => ((radialDEquiv (ρ := ρ) hε hε1 (radialInv hε hε1 hρ y)).symm : E n →L[ℝ] E n)
  hasFDerivAt := hasFDerivAt_radialMap
  hasFDerivAt_symm := hasFDerivAt_radialInv hε hε1 hρ

theorem radialDiffeo_apply (x : E n) : (radialDiffeo hε hε1 hρ).toEquiv x = radialMap ε ρ x :=
  rfl

theorem radialDiffeo_fix (x : E n) (hx : x ∉ closedBall (0 : E n) ρ) :
    (radialDiffeo hε hε1 hρ).toEquiv x = x :=
  radialMap_eq_self hρ hx

theorem radialDiffeo_symm_zero : (radialDiffeo (n := n) hε hε1 hρ).toEquiv.symm 0 = 0 := by
  simp [radialDiffeo, radialInv]

omit hε hε1 hρ in
theorem radialD_zero : radialD (n := n) ε ρ 0 = (1 - ε) • ContinuousLinearMap.id ℝ (E n) := by
  ext v; simp [radialD_apply, lam_zero]

omit hε hε1 hρ in
theorem det_radialD_zero : (radialD (n := n) ε ρ 0).det = (1 - ε) ^ n := by
  rw [radialD_zero]
  simp [ContinuousLinearMap.det]

end Radial

/-! ## 5. The cloaking obstruction: `(Φ_* I, Φ_* 1) ≠ (I, 1)` with identical exterior data -/

/-- The homogeneous isotropic background conductivity `A ≡ I`. -/
def isoA (n : ℕ) : E n → E n →L[ℝ] E n := fun _ => ContinuousLinearMap.id ℝ (E n)

/-- The homogeneous background potential `q ≡ 1`. -/
def unitQ (n : ℕ) : E n → ℝ := fun _ => 1

section Obstruction

variable {ε ρ : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) (hρ : 0 < ρ)

/-- The cloaking conductivity `A_ε = (Φ_ε)_* I`. -/
def cloakA : E n → E n →L[ℝ] E n := (radialDiffeo hε hε1 hρ).pushA (isoA n)

/-- The cloaking potential `q_ε = (Φ_ε)_* 1`. -/
def cloakQ : E n → ℝ := (radialDiffeo hε hε1 hρ).pushq (unitQ n)

theorem adjoint_smul_id (c : ℝ) :
    ContinuousLinearMap.adjoint (c • ContinuousLinearMap.id ℝ (E n)) =
      c • ContinuousLinearMap.id ℝ (E n) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  simp [real_inner_smul_left, real_inner_smul_right]

include hε hε1 hρ

theorem cloakQ_zero : cloakQ (n := n) hε hε1 hρ 0 = ((1 - ε) ^ n)⁻¹ := by
  have h1 : 0 < 1 - ε := by linarith
  simp only [cloakQ, Diffeo1.pushq, TransformationOpticsCloaking.pushq, unitQ,
    radialDiffeo_symm_zero]
  change |(radialD (n := n) ε ρ 0).det|⁻¹ * 1 = _
  rw [det_radialD_zero, abs_of_pos (pow_pos h1 n), mul_one]

theorem inner_cloakA_zero (g : E n) :
    ⟪cloakA hε hε1 hρ 0 g, g⟫ = (1 - ε) ^ 2 / (1 - ε) ^ n * ‖g‖ ^ 2 := by
  have h1 : 0 < 1 - ε := by linarith
  simp only [cloakA, Diffeo1.pushA, TransformationOpticsCloaking.pushA, isoA,
    radialDiffeo_symm_zero]
  change ⟪pushMat (radialD ε ρ 0) (ContinuousLinearMap.id ℝ (E n)) g, g⟫ = _
  rw [pushMat_inner, det_radialD_zero, abs_of_pos (pow_pos h1 n), radialD_zero, adjoint_smul_id]
  simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1, mul_pow]
  field_simp

/-- **The cloak potential is not the background**: `q_ε(0) = (1-ε)⁻ⁿ ≠ 1` (every `n ≥ 1`). -/
theorem cloakQ_ne (hε0 : 0 < ε) (hn : n ≠ 0) : cloakQ (n := n) hε hε1 hρ ≠ unitQ n := by
  intro h
  have h0 := congrFun h 0
  rw [cloakQ_zero, unitQ] at h0
  have h1 : 0 < 1 - ε := by linarith
  have hlt : (1 - ε) ^ n < 1 := pow_lt_one₀ h1.le (by linarith) hn
  have := inv_eq_one.mp h0
  linarith

/-- **The 3D cloak conductivity is not the background**: `A_ε(0) = (1-ε)⁻¹ I ≠ I`. -/
theorem cloakA_ne_three (hε0 : 0 < ε) : cloakA (n := 3) hε hε1 hρ ≠ isoA 3 := by
  intro h
  have : Nontrivial (E 3) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  obtain ⟨g, hg⟩ := exists_ne (0 : E 3)
  have hi := inner_cloakA_zero hε hε1 hρ g
  rw [h] at hi
  simp only [isoA, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] at hi
  have h1 : 0 < 1 - ε := by linarith
  have hgn : 0 < ‖g‖ ^ 2 := by positivity
  have hc : (1 - ε) ^ 2 / (1 - ε) ^ 3 = 1 := by
    have := hi.symm
    field_simp at this ⊢
    nlinarith
  have : (1 - ε) ^ 2 = (1 - ε) ^ 3 := by
    rw [div_eq_one_iff_eq (pow_pos h1 3).ne'] at hc; exact hc
  have h3 : (1 - ε) ^ 2 * ε = 0 := by linear_combination this
  have h4 : 0 < (1 - ε) ^ 2 * ε := by positivity
  linarith

omit hε hε1 hρ in
/-- The radial Jacobian is symmetric. -/
theorem adjoint_radialD (x : E n) :
    ContinuousLinearMap.adjoint (radialD ε ρ x) = radialD ε ρ x := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  simp only [radialD_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm x v]
  ring

omit hε hε1 in
/-- There is a radius where the gauge actually bends: `λ_ε'(s) = ε/ρ² > 0` for some
`s ∈ (0, ρ²)` (mean value theorem). -/
theorem exists_lamD_pos (hε0 : 0 < ε) : ∃ s ∈ Ioo 0 (ρ ^ 2), 0 < lamD ε ρ s := by
  obtain ⟨s, hs, hd⟩ := exists_hasDerivAt_eq_slope (lam ε ρ) (lamD ε ρ)
    (by positivity : (0 : ℝ) < ρ ^ 2) continuous_lam.continuousOn
    (fun t _ => hasDerivAt_lam t)
  refine ⟨s, hs, ?_⟩
  rw [hd, lam_eq_one hρ le_rfl, lam_zero]
  have : 0 < ρ ^ 2 := by positivity
  apply div_pos <;> linarith

/-- **Strict anisotropy.** The 3D cloak conductivity `A_ε` is not isotropic: there is no
scalar field `a` with `A_ε = a • I`. So `(A_ε, q_ε)` is invisible without contradicting
isotropic uniqueness. -/
theorem cloakA_not_isotropic (hε0 : 0 < ε) :
    ¬ ∃ a : E 3 → ℝ, ∀ y, cloakA hε hε1 hρ y = a y • ContinuousLinearMap.id ℝ (E 3) := by
  rintro ⟨a, ha⟩
  obtain ⟨s, hs, hd⟩ := exists_lamD_pos hρ hε0
  set e0 : E 3 := EuclideanSpace.single 0 1
  set e1 : E 3 := EuclideanSpace.single 1 1
  have h01 : ⟪e0, e1⟫ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have h10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm]; exact h01
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have hs0 : 0 ≤ s := hs.1.le
  set x : E 3 := Real.sqrt s • e0
  have hx : ‖x‖ ^ 2 = s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg s), he0, mul_one,
      Real.sq_sqrt hs0]
  set Φ := radialDiffeo (n := 3) hε hε1 hρ
  have hΨ : Φ.toEquiv.symm (Φ.toEquiv x) = x := Φ.toEquiv.symm_apply_apply x
  have hdet := Φ.det_ne_zero x
  have hdet' : |(radialD ε ρ x).det|⁻¹ ≠ 0 := inv_ne_zero (abs_ne_zero.mpr hdet)
  have key : ∀ g, ⟪cloakA hε hε1 hρ (Φ.toEquiv x) g, g⟫ =
      |(radialD ε ρ x).det|⁻¹ * ‖radialD ε ρ x g‖ ^ 2 := by
    intro g
    simp only [cloakA, Diffeo1.pushA, TransformationOpticsCloaking.pushA, isoA]
    rw [hΨ]
    change ⟪pushMat (radialD ε ρ x) (ContinuousLinearMap.id ℝ (E 3)) g, g⟫ = _
    rw [pushMat_inner, adjoint_radialD, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  have hD0 : radialD ε ρ x e0 = (lam ε ρ s + 2 * lamD ε ρ s * s) • e0 := by
    rw [radialD_apply, hx]
    have : ⟪x, e0⟫ = Real.sqrt s := by
      simp only [x, real_inner_smul_left, real_inner_self_eq_norm_sq, he0]; ring
    rw [this, smul_smul, ← add_smul]
    congr 1
    have := Real.mul_self_sqrt hs0
    linear_combination (2 * lamD ε ρ s) * this
  have hD1 : radialD ε ρ x e1 = lam ε ρ s • e1 := by
    rw [radialD_apply, hx]
    have : ⟪x, e1⟫ = 0 := by simp only [x, real_inner_smul_left, h01, mul_zero]
    simp [this]
  have hl := lam_pos (ρ := ρ) hε hε1 s
  have i0 := key e0
  have i1 := key e1
  rw [ha] at i0 i1
  simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at i0 i1
  have hc : 0 < lam ε ρ s + 2 * lamD ε ρ s * s := by nlinarith [mul_pos hd hs.1]
  rw [hD0, norm_smul, he0, Real.norm_eq_abs, abs_of_pos hc] at i0
  rw [hD1, norm_smul, he1, Real.norm_eq_abs, abs_of_pos hl] at i1
  have heq : (lam ε ρ s + 2 * lamD ε ρ s * s) ^ 2 = lam ε ρ s ^ 2 := by
    have h := i0.symm.trans i1
    simp only [mul_one] at h
    exact mul_left_cancel₀ hdet' h
  have hgt : lam ε ρ s < lam ε ρ s + 2 * lamD ε ρ s * s := by
    have := mul_pos hd hs.1; linarith
  nlinarith

end Obstruction

/-! ## 6. Identical exterior data and the capstone -/

/-- At `ε = 0` the gauge family is the identity. -/
theorem radialMap_zero_eps (ρ : ℝ) (x : E n) : radialMap 0 ρ x = x := by
  simp [radialMap, lam]

section Capstone

variable {ε ρ : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) (hρ : 0 < ρ)
include hε hε1 hρ

/-- The cloak coincides with the background `(I, 1)` outside `closedBall 0 ρ`. -/
theorem cloak_eq_of_not_mem {y : E n} (hy : y ∉ closedBall (0 : E n) ρ) :
    cloakA hε hε1 hρ y = isoA n y ∧ cloakQ hε hε1 hρ y = unitQ n y :=
  ⟨(radialDiffeo hε hε1 hρ).pushA_eq_of_not_mem isClosed_closedBall
      (radialDiffeo_fix hε hε1 hρ) (isoA n) hy,
    (radialDiffeo hε hε1 hρ).pushq_eq_of_not_mem isClosed_closedBall
      (radialDiffeo_fix hε hε1 hρ) (unitQ n) hy⟩

/-- **Identical exterior (Cauchy) data** for the cloak and the background, on any measurable
`S ⊇ closedBall 0 ρ` (e.g. `S = univ`: the whole-space scattering problem). -/
theorem cloak_exteriorData {S : Set (E n)} (hS : MeasurableSet S)
    (hKS : closedBall (0 : E n) ρ ⊆ S) (k : ℝ) :
    exteriorData (cloakA hε hε1 hρ) (cloakQ hε hε1 hρ) k S (closedBall 0 ρ) =
      exteriorData (isoA n) (unitQ n) k S (closedBall 0 ρ) :=
  (radialDiffeo hε hε1 hρ).exteriorData_push hS (radialDiffeo_fix hε hε1 hρ) hKS _ _ k

/-- **Identical weak Dirichlet-to-Neumann data** for the cloak and the background. -/
theorem cloak_dtnData {S : Set (E n)} (hS : MeasurableSet S)
    (hKS : closedBall (0 : E n) ρ ⊆ S) (k : ℝ) :
    dtnData (cloakA hε hε1 hρ) (cloakQ hε hε1 hρ) k S (closedBall 0 ρ) =
      dtnData (isoA n) (unitQ n) k S (closedBall 0 ρ) :=
  (radialDiffeo hε hε1 hρ).dtnData_push hS (radialDiffeo_fix hε hε1 hρ) hKS _ _ k

end Capstone

/-- **Transformation-optics cloaking obstruction in 3D.** For every `0 < ε < 1`, `0 < ρ < R`
and wavenumber `k`, the smooth radial gauge `Φ_ε` produces a medium `(A_ε, q_ε)` that
* differs from the homogeneous background `(I, 1)` (both entries differ),
* is strictly anisotropic (not `a(y) • I` for any scalar field `a`),
* coincides with `(I, 1)` outside `closedBall 0 ρ`,
* has the same whole-space exterior field data (`S = univ`) and the same weak
  Dirichlet-to-Neumann data on the ball `B_R` as the background. -/
theorem cloaking_obstruction_3D {ε ρ R : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ)
    (hρR : ρ < R) (k : ℝ) :
    cloakA (n := 3) hε0.le hε1 hρ ≠ isoA 3 ∧ cloakQ (n := 3) hε0.le hε1 hρ ≠ unitQ 3 ∧
      (¬ ∃ a : E 3 → ℝ, ∀ y,
        cloakA hε0.le hε1 hρ y = a y • ContinuousLinearMap.id ℝ (E 3)) ∧
      (∀ y ∉ closedBall (0 : E 3) ρ,
        cloakA hε0.le hε1 hρ y = isoA 3 y ∧ cloakQ hε0.le hε1 hρ y = unitQ 3 y) ∧
      exteriorData (cloakA hε0.le hε1 hρ) (cloakQ hε0.le hε1 hρ) k univ (closedBall 0 ρ) =
        exteriorData (isoA 3) (unitQ 3) k univ (closedBall 0 ρ) ∧
      dtnData (cloakA hε0.le hε1 hρ) (cloakQ hε0.le hε1 hρ) k (ball 0 R) (closedBall 0 ρ) =
        dtnData (isoA 3) (unitQ 3) k (ball 0 R) (closedBall 0 ρ) :=
  ⟨cloakA_ne_three hε0.le hε1 hρ hε0, cloakQ_ne hε0.le hε1 hρ hε0 (by norm_num),
    cloakA_not_isotropic hε0.le hε1 hρ hε0,
    fun _ hy => cloak_eq_of_not_mem hε0.le hε1 hρ hy,
    cloak_exteriorData hε0.le hε1 hρ MeasurableSet.univ (subset_univ _) k,
    cloak_dtnData hε0.le hε1 hρ measurableSet_ball (closedBall_subset_ball hρR) k⟩

end TransformationOpticsCloaking
