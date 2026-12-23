/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ReflectionSemigroup
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Reflection Space of a Reflection-Positive Family of Variables

This file builds the pre-Hilbert space of Z. Qiu, *Universal rotational invariance of
three-dimensional spin models* (arXiv:2612.26587), Section `sec:rp`: "Form the Hilbert space `𝓗` by
quotient and completion for `(A, B) = 𝔼[(Θ Ā) B]` at `t = 0` … In particular `‖[A]‖ ≤ ‖A‖₂`",
and feeds it to `ReflectionSemigroup`.

Setting: `F` is a complex inner product space (in the application `L²(Ω, μ)`, see `reflL2`), `R` is
a linear isometry of `F` with `R ∘ R = id` (the reflection `A ↦ A ∘ Θ`), and `V` is a submodule
of `F` (the variables measurable in the open positive half-space). Reflection positivity is
`IsRP R V`: `0 ≤ Re ⟪R A, A⟫` for `A ∈ V`.

Main results:
* `OSVec R V` (a type synonym for `V`) carries the reflection form `⟪A, C⟫_Θ = ⟪R A, C⟫` as a
  pre-inner product; `norm_le` is Qiu's `‖[A]‖ ≤ ‖A‖₂`;
* `rpSemigroup`: shifts `τ t` of `F` that preserve `V`, are `L²` contractions, form a semigroup on
  `V`, are reflection-symmetric (`⟪R (τ A), C⟫ = ⟪R A, τ C⟫`) and are strongly continuous at `0`
  in `L²` give an `RPSemigroup`, hence (by `RPSemigroup.*`) a strongly continuous semigroup of
  self-adjoint positive contractions of the reflection space;
* `slab`: a slab insertion `D` with a reflected formal adjoint `D'`, both `L²` contractions
  preserving `V`, gives a contraction of the reflection space with form `⟪[A], D [C]⟫ = ⟪R A, D C⟫`
  (Qiu, Lemma `lem:slab`);
* `reflL2`, `reflL2_reflL2`: for a measure-preserving involution `Θ`, `A ↦ A ∘ Θ` on `L²(μ)` is
  such an `R`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.ReflectionSemigroup

open Filter Topology UniformSpace MeasureTheory
open scoped NNReal ComplexConjugate

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- An isometric involution is symmetric: `⟪R a, b⟫ = ⟪a, R b⟫`. -/
theorem inner_refl_left (R : F →ₗᵢ[ℂ] F) (hR : ∀ x, R (R x) = x) (a b : F) :
    ⟪R a, b⟫ = ⟪a, R b⟫ := by
  conv_lhs => rw [← hR b]
  rw [LinearIsometry.inner_map_map]

/-- Reflection positivity of `V` for the reflection `R`. -/
def IsRP (R : F →ₗᵢ[ℂ] F) (V : Submodule ℂ F) : Prop := ∀ a ∈ V, 0 ≤ (⟪R a, a⟫).re

/-- The positive-side variables `V`, to be equipped with the reflection form. -/
def OSVec (_R : F →ₗᵢ[ℂ] F) (V : Submodule ℂ F) : Type _ := V

namespace OSVec

variable {R : F →ₗᵢ[ℂ] F} {V : Submodule ℂ F}

instance : AddCommGroup (OSVec R V) := inferInstanceAs (AddCommGroup V)
instance : Module ℂ (OSVec R V) := inferInstanceAs (Module ℂ V)

/-- The underlying vector of `F`. -/
def vec (a : OSVec R V) : F := (show V from a).1

theorem vec_mem (a : OSVec R V) : a.vec ∈ V := (show V from a).2

/-- A vector of `V` as a local vector. -/
def mk (a : F) (ha : a ∈ V) : OSVec R V := (⟨a, ha⟩ : V)

@[simp] theorem vec_mk (a : F) (ha : a ∈ V) : (mk (R := R) a ha).vec = a := rfl
@[simp] theorem vec_add (a b : OSVec R V) : (a + b).vec = a.vec + b.vec := rfl
@[simp] theorem vec_sub (a b : OSVec R V) : (a - b).vec = a.vec - b.vec := rfl
@[simp] theorem vec_smul (c : ℂ) (a : OSVec R V) : (c • a).vec = c • a.vec := rfl

theorem ext' {a b : OSVec R V} (h : a.vec = b.vec) : a = b := Subtype.ext (p := (· ∈ V)) h

/-- The endomorphism of the local variables induced by a map of `F` that preserves `V`. -/
def lift (T : F →ₗ[ℂ] F) (hT : ∀ a ∈ V, T a ∈ V) : Module.End ℂ (OSVec R V) where
  toFun a := mk (T a.vec) (hT _ a.vec_mem)
  map_add' a b := ext' (by simp)
  map_smul' c a := ext' (by simp)

@[simp] theorem vec_lift (T : F →ₗ[ℂ] F) (hT : ∀ a ∈ V, T a ∈ V) (a : OSVec R V) :
    (lift T hT a).vec = T a.vec := rfl

theorem vec_lift_pow (T : F →ₗ[ℂ] F) (hT : ∀ a ∈ V, T a ∈ V) (n : ℕ) (a : OSVec R V) :
    (((lift (R := R) T hT) ^ n) a).vec = (T ^ n) a.vec := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, vec_lift, ih, pow_succ', mul_apply_eq_comp]


/-- The reflection form as a pre-inner product (`Fact` packages the hypotheses). -/
noncomputable instance core [hF : Fact ((∀ x, R (R x) = x) ∧ IsRP R V)] :
    PreInnerProductSpace.Core ℂ (OSVec R V) where
  inner a b := ⟪R a.vec, b.vec⟫
  conj_inner_symm a b := by
    rw [inner_conj_symm, inner_refl_left R hF.out.1]
  re_inner_nonneg a := hF.out.2 _ a.vec_mem
  add_left a b c := by simp [inner_add_left]
  smul_left a b c := by simp [inner_smul_left]

variable [hF : Fact ((∀ x, R (R x) = x) ∧ IsRP R V)]

noncomputable instance : SeminormedAddCommGroup (OSVec R V) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := core (R := R) (V := V))

noncomputable instance : InnerProductSpace ℂ (OSVec R V) :=
  InnerProductSpace.ofCore (core (R := R) (V := V))

theorem inner_def (a b : OSVec R V) : ⟪a, b⟫ = ⟪R a.vec, b.vec⟫ := rfl

/-- Qiu: `‖[A]‖ ≤ ‖A‖₂`. -/
theorem norm_le (a : OSVec R V) : ‖a‖ ≤ ‖a.vec‖ := by
  have h : ‖a‖ ^ 2 ≤ ‖a.vec‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_def]
    calc (⟪R a.vec, a.vec⟫).re ≤ ‖⟪R a.vec, a.vec⟫‖ := Complex.re_le_norm _
      _ ≤ ‖R a.vec‖ * ‖a.vec‖ := norm_inner_le_norm _ _
      _ = ‖a.vec‖ ^ 2 := by rw [LinearIsometry.norm_map]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

end OSVec

open OSVec

variable {R : F →ₗᵢ[ℂ] F} {V : Submodule ℂ F} [hF : Fact ((∀ x, R (R x) = x) ∧ IsRP R V)]

/-- **The reflection-positive semigroup** (Qiu, Section `sec:rp`): shifts of `F` into the
positive side that preserve `V`, are `L²` contractions, form a semigroup on `V`, are
reflection-symmetric and are strongly continuous in `L²` at `0`. The resulting `RPSemigroup` gives,
through `RPSemigroup.Q`, a strongly continuous semigroup of self-adjoint positive contractions of
the reflection space `Completion (OSVec R V)`. -/
noncomputable def rpSemigroup (τ : ℝ≥0 → F →ₗ[ℂ] F) (hV : ∀ t, ∀ a ∈ V, τ t a ∈ V)
    (hsym : ∀ t, ∀ a ∈ V, ∀ c ∈ V, ⟪R (τ t a), c⟫ = ⟪R a, τ t c⟫)
    (hzero : ∀ a ∈ V, τ 0 a = a) (hadd : ∀ s t, ∀ a ∈ V, τ (s + t) a = τ s (τ t a))
    (hcontr : ∀ t a, ‖τ t a‖ ≤ ‖a‖)
    (hcont : ∀ a ∈ V, Tendsto (fun t => τ t a) (𝓝 0) (𝓝 a)) : RPSemigroup (OSVec R V) where
  P t := lift (τ t) (hV t)
  symm t a c := by
    rw [inner_def, inner_def, vec_lift, vec_lift]
    exact hsym t _ a.vec_mem _ c.vec_mem
  zero := by
    ext a
    exact ext' (by rw [vec_lift, hzero _ a.vec_mem]; rfl)
  add s t := by
    ext a
    exact ext' (by
      rw [mul_apply_eq_comp, vec_lift, vec_lift, vec_lift, hadd s t _ a.vec_mem])
  bounded a := ⟨‖a.vec‖, fun t => (norm_le _).trans (by rw [vec_lift]; exact hcontr _ _)⟩
  tendsto a := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := (tendsto_iff_norm_sub_tendsto_zero.1 (hcont a.vec a.vec_mem))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h
    refine (norm_le _).trans ?_
    rw [vec_sub, vec_lift]

/-- **Slab operators** (Qiu, Lemma `lem:slab`): an insertion `D` (in the application
`C ↦ B · τ_l C` with `‖B‖_∞ ≤ 1`) whose reflected formal adjoint is `D'` (the same map with `B`
conjugated and reflected in `t = l/2`), both `L²` contractions preserving `V`, defines a
contraction of the reflection space. -/
noncomputable def slabOS (D D' : F →ₗ[ℂ] F) (hD : ∀ a ∈ V, D a ∈ V) (hD' : ∀ a ∈ V, D' a ∈ V)
    (hadj : ∀ a ∈ V, ∀ c ∈ V, ⟪R (D a), c⟫ = ⟪R a, D' c⟫)
    (hDc : ∀ a, ‖D a‖ ≤ ‖a‖) (hD'c : ∀ a, ‖D' a‖ ≤ ‖a‖) :
    Completion (OSVec R V) →L[ℂ] Completion (OSVec R V) :=
  slab (lift D hD) (lift D' hD')
    (fun a c => by
      rw [inner_def, inner_def, vec_lift, vec_lift]
      exact hadj _ a.vec_mem _ c.vec_mem)
    (fun a => ⟨‖a.vec‖, fun n => by
      refine (norm_le _).trans ?_
      have hw : ∀ n : ℕ,
          (((lift (R := R) D' hD' * lift (R := R) D hD : Module.End ℂ (OSVec R V)) ^ n) a).vec =
          ((D' ∘ₗ D) ^ n) a.vec := by
        intro n
        rw [show (lift (R := R) D' hD' * lift (R := R) D hD : Module.End ℂ (OSVec R V)) =
          lift (D' ∘ₗ D) (fun x hx => hD' _ (hD x hx)) from rfl, vec_lift_pow]
      rw [hw]
      clear hw
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, LinearMap.comp_apply]
        exact (hD'c _).trans ((hDc _).trans ih)⟩)

theorem norm_slabOS_le (D D' : F →ₗ[ℂ] F) (hD : ∀ a ∈ V, D a ∈ V) (hD' : ∀ a ∈ V, D' a ∈ V)
    (hadj : ∀ a ∈ V, ∀ c ∈ V, ⟪R (D a), c⟫ = ⟪R a, D' c⟫)
    (hDc : ∀ a, ‖D a‖ ≤ ‖a‖) (hD'c : ∀ a, ‖D' a‖ ≤ ‖a‖) :
    ‖slabOS (R := R) D D' hD hD' hadj hDc hD'c‖ ≤ 1 :=
  norm_slab_le _ _ _ _

/-- The form of a slab operator: `⟪[A], D [C]⟫ = ⟪R A, D C⟫ = 𝔼[(Θ Ā) B (τ_l C)]`. -/
theorem inner_slabOS (D D' : F →ₗ[ℂ] F) (hD : ∀ a ∈ V, D a ∈ V) (hD' : ∀ a ∈ V, D' a ∈ V)
    (hadj : ∀ a ∈ V, ∀ c ∈ V, ⟪R (D a), c⟫ = ⟪R a, D' c⟫)
    (hDc : ∀ a, ‖D a‖ ≤ ‖a‖) (hD'c : ∀ a, ‖D' a‖ ≤ ‖a‖) (a c : OSVec R V) :
    ⟪(a : Completion (OSVec R V)), slabOS D D' hD hD' hadj hDc hD'c c⟫ = ⟪R a.vec, D c.vec⟫ := by
  rw [slabOS, inner_slab_coe, inner_def, vec_lift]

/-! ## The reflection on `L²` -/

section L2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The reflection `A ↦ A ∘ Θ` on `L²(μ)` for a measure-preserving map `Θ`. -/
noncomputable def reflL2 (Θ : Ω → Ω) (hΘ : MeasurePreserving Θ μ μ) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ Θ hΘ

/-- For an involution `Θ` the reflection squares to the identity. -/
theorem reflL2_reflL2 (Θ : Ω → Ω) (hΘ : MeasurePreserving Θ μ μ) (hinv : Function.Involutive Θ)
    (f : Lp ℂ 2 μ) : reflL2 Θ hΘ (reflL2 Θ hΘ f) = f := by
  change Lp.compMeasurePreserving Θ hΘ (Lp.compMeasurePreserving Θ hΘ f) = f
  rw [← Lp.compMeasurePreserving_comp_apply]
  have key : ∀ (g : Ω → Ω) (hg : MeasurePreserving g μ μ), g = id →
      Lp.compMeasurePreserving g hg f = f := by
    rintro g hg rfl
    exact Lp.compMeasurePreserving_id_apply f
  exact key _ _ (funext hinv)

/-- The reflection form on `L²`: `⟪R A, C⟫ = 𝔼[conj (A ∘ Θ) · C]`. -/
theorem inner_reflL2 (Θ : Ω → Ω) (hΘ : MeasurePreserving Θ μ μ) (a c : Lp ℂ 2 μ) :
    ⟪reflL2 Θ hΘ a, c⟫ = ∫ ω, conj ((reflL2 Θ hΘ a : Ω → ℂ) ω) * c ω ∂μ := by
  rw [L2.inner_def]
  simp [RCLike.inner_apply, mul_comm]

end L2

end StatMech.Ising.Scaling.ReflectionSemigroup
