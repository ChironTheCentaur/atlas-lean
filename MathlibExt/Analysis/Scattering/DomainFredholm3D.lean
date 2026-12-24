/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
public import MathlibExt.Analysis.Normed.Operator.Compact.RieszSchauder
public import MathlibExt.Analysis.Scattering.DomainRellich3D

/-!
# Fredholm reduction of the Dirichlet problem on a bounded domain (`AH94-WP`, rung R4)

For a bounded measurable `Ω ⊆ (-L/2, L/2)³` and a bounded potential `q ∈ L∞(Ω)`, the weak
Dirichlet problem for `-Δ + q` on `H¹₀(Ω)` is well posed (`SchrodWellPosedDom hΩ q`) as soon as
`0` is not a Dirichlet eigenvalue, i.e. `S_q(u, v) = 0` for all `v ∈ H¹₀(Ω)` forces `u = 0`,
provided the inclusion `H¹₀(Ω) → L²(Ω)` is a compact operator (Rellich). Rellich is carried
here as the single hypothesis
`hK : IsCompactOperator ((h1ValLpDom Ω).comp (H10Dom hΩ).subtypeL)`, with the signature of
`DomainRellich3D.isCompactOperator_h10DomVal`.

## Route

The abstract statement `existsUnique_iff_injective_of_compact` needs no self-adjointness and
no renorm of `H¹₀(Ω)`: if `B + κ⟪j ·, j ·⟫` is coercive and `j` is compact, write
`a₀ = B + κ⟪j ·, j ·⟫`, let `A` be its Lax–Milgram isomorphism (`⟪A w, v⟫ = a₀ w v`) and
`R = κ j† j`, so `⟪R w, v⟫ = κ⟪j w, j v⟫` and `R` is compact. Then
`B w v = ⟪A ((1 - K) w), v⟫` with `K = A⁻¹ R` compact, uniqueness for `B` is injectivity of
`1 - K`, and the Riesz–Schauder Fredholm alternative
(`RieszSchauder.fredholm_alternative`) makes `1 - K` bijective.

For the Schrödinger form, `κ = ‖mulLinfCLM q‖` works with `α = 1 / (1 + L²/12)` by
`|⟪u, q u⟫| ≤ ‖q‖ ‖u‖²` and the Poincaré inequality `h10Dom_norm_sq_le_grad`.

## Main results

* `existsUnique_iff_injective_of_compact`: abstract Fredholm reduction on a real Hilbert space.
* `isDomWellPosedForm_iff_injective`: the same for a symmetric form on `H¹(Ω)` restricted to
  `H¹₀(Ω)`, with the compact perturbation through the value map.
* `schrodWellPosedDom_iff_noDirichletEigenvalueZero`: `SchrodWellPosedDom hΩ q` iff
  `SchrodNoDirichletEigenvalueZero hΩ q`, given Rellich.
* `SchrodNoDirichletEigenvalueZero.wellPosed`: the direction the AH91-F wiring uses.
* `schrodWellPosedDom_of_injective`, `schrodWellPosedDom_iff_noDirichletEigenvalueZero'`: the
  same with Rellich discharged by `DomainRellich3D.isCompactOperator_h10DomVal`, so with no
  hypothesis beyond uniqueness.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.DomainFredholm3D

open MeasureTheory Filter Topology Real Function
open scoped BigOperators RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.DomainRellich3D

noncomputable section

/-! ## Section 1: Abstract Fredholm reduction -/

section Abstract

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Fredholm reduction (abstract):** let `B` be a bounded bilinear form on a real Hilbert space
`E` and `j : E → F` a compact operator into a Hilbert space, such that `B + κ⟪j ·, j ·⟫` is
coercive. Then `B w v = ℓ v` is uniquely solvable for every bounded functional `ℓ` if and only if
`B u · = 0` forces `u = 0`. No symmetry of `B` is needed. -/
theorem existsUnique_iff_injective_of_compact (B : E →L[ℝ] E →L[ℝ] ℝ) (j : E →L[ℝ] F)
    (hj : IsCompactOperator j) {κ α : ℝ} (hα : 0 < α)
    (hco : ∀ u : E, α * ‖u‖ ^ 2 ≤ B u u + κ * ⟪j u, j u⟫) :
    (∀ ℓ : StrongDual ℝ E, ∃! w : E, ∀ v : E, B w v = ℓ v) ↔
      ∀ u : E, (∀ v : E, B u v = 0) → u = 0 := by
  constructor
  · intro h u hu
    obtain ⟨w, -, hw⟩ := h 0
    have h1 : u = w := hw u (by simpa using hu)
    have h2 : (0 : E) = w := hw 0 (by simp)
    rw [h1, ← h2]
  · intro hinj ℓ
    -- the coercive form `a₀ = B + κ ⟪j ·, j ·⟫` and its Lax–Milgram isomorphism
    let a₀ : E →L[ℝ] E →L[ℝ] ℝ := B + κ • pairCLM j j
    have ha₀ : ∀ w v : E, a₀ w v = B w v + κ * ⟪j w, j v⟫ := fun w v => by
      simp [a₀, pairCLM_apply]
    have hcoer : IsCoercive a₀ := ⟨α, hα, fun u => by
      rw [ha₀]
      have h := hco u
      calc α * ‖u‖ * ‖u‖ = α * ‖u‖ ^ 2 := by ring
        _ ≤ _ := h⟩
    let A : E ≃L[ℝ] E := hcoer.continuousLinearEquivOfBilin
    have hA : ∀ w v : E, ⟪A w, v⟫ = a₀ w v := fun w v =>
      hcoer.continuousLinearEquivOfBilin_apply w v
    -- the compact perturbation `R = κ j† j`
    let R : E →L[ℝ] E := (κ • ContinuousLinearMap.adjoint j).comp j
    have hR : ∀ w v : E, ⟪R w, v⟫ = κ * ⟪j w, j v⟫ := fun w v => by
      simp only [R, ContinuousLinearMap.comp_apply, smul_apply,
        real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
    have hRc : IsCompactOperator R := hj.clm_comp (κ • ContinuousLinearMap.adjoint j)
    let K : E →L[ℝ] E := (A.symm : E →L[ℝ] E).comp R
    have hKc : IsCompactOperator K := hRc.clm_comp (A.symm : E →L[ℝ] E)
    -- `B w v = ⟪A ((1 - K) w), v⟫`
    have hkey : ∀ w v : E, B w v = ⟪A ((1 - K) w), v⟫ := fun w v => by
      have hAK : A (K w) = R w := by
        simp [K]
      rw [sub_apply, one_apply_eq_self, map_sub, hAK,
        inner_sub_left, hA, hR, ha₀]
      ring
    -- `1 - K` is injective, hence bijective by the Fredholm alternative
    have hinjK : Function.Injective (1 - K : E →L[ℝ] E) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      refine hinj x fun v => ?_
      rw [hkey, hx, map_zero, inner_zero_left]
    have hbij : Function.Bijective (1 - K : E →L[ℝ] E) := by
      rcases MathlibExt.Analysis.Normed.Operator.Compact.RieszSchauder.fredholm_alternative hKc
        (one_ne_zero : (1 : ℝ) ≠ 0) with h | h
      · rwa [one_smul] at h
      · exfalso
        apply h.1
        rw [one_smul]
        exact LinearMap.ker_eq_bot.mpr hinjK
    -- existence and uniqueness
    obtain ⟨w, hw⟩ := hbij.2 (A.symm ((InnerProductSpace.toDual ℝ E).symm ℓ))
    refine ⟨w, fun v => ?_, fun w' hw' => ?_⟩
    · rw [hkey, hw, ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
    · have hd : ∀ v : E, B (w' - w) v = 0 := fun v => by
        have h1 := hw' v
        have h2 : B w v = ℓ v := by
          rw [hkey, hw, ContinuousLinearEquiv.apply_symm_apply,
            InnerProductSpace.toDual_symm_apply]
        rw [map_sub, sub_apply, h1, h2, sub_self]
      exact sub_eq_zero.mp (hinj _ hd)

end Abstract

/-! ## Section 2: Forms on `H¹(Ω)` restricted to `H¹₀(Ω)` -/

section Domain

variable {Ω : Set R3} (hΩ : MeasurableSet Ω)

/-- The restriction of a bounded bilinear form on `H¹(Ω)` to `H¹₀(Ω)`. -/
def restrictH10 (B : H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ) : H10Dom hΩ →L[ℝ] H10Dom hΩ →L[ℝ] ℝ :=
  ((B.comp (H10Dom hΩ).subtypeL).flip.comp (H10Dom hΩ).subtypeL).flip

theorem restrictH10_apply (B : H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ) (u v : H10Dom hΩ) :
    restrictH10 hΩ B u v = B u.1 v.1 := rfl

/-- The value map `H¹₀(Ω) → L²(Ω)`, `u ↦ u` (the operator Rellich makes compact). -/
def h10DomValLp : H10Dom hΩ →L[ℝ] Lp ℝ 2 (μDom Ω) :=
  (h1ValLpDom Ω).comp (H10Dom hΩ).subtypeL

/-- `0` is not a Dirichlet eigenvalue of the form `B` on `H¹₀(Ω)`: `B u v = 0` for every
`v ∈ H¹₀(Ω)` forces `u = 0` (uniqueness for the Dirichlet problem). -/
def IsDomDirichletInjective (B : H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ) : Prop :=
  ∀ u ∈ H10Dom hΩ, (∀ v ∈ H10Dom hΩ, B u v = 0) → u = 0

/-- **Fredholm reduction on `Ω`:** a symmetric form `B` on `H¹(Ω)` such that
`B + κ ⟪u, v⟫_{L²(Ω)}` is coercive on `H¹₀(Ω)` gives a well-posed Dirichlet problem if and only
if `0` is not a Dirichlet eigenvalue, provided `H¹₀(Ω) → L²(Ω)` is compact. -/
theorem isDomWellPosedForm_iff_injective (B : H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ)
    (hsym : ∀ u v : H1Dom Ω, B u v = B v u)
    (hK : IsCompactOperator ((h1ValLpDom Ω).comp (H10Dom hΩ).subtypeL)) {κ α : ℝ}
    (hα : 0 < α) (hco : ∀ u ∈ H10Dom hΩ,
      α * ‖u‖ ^ 2 ≤ B u u + κ * ⟪h1ValLpDom Ω u, h1ValLpDom Ω u⟫) :
    IsDomWellPosedForm hΩ B ↔ IsDomDirichletInjective hΩ B := by
  have habs := existsUnique_iff_injective_of_compact (restrictH10 hΩ B) (h10DomValLp hΩ) hK hα
    (κ := κ) fun u => hco u.1 u.2
  constructor
  · intro h u hu hv
    have := (habs.mp h.2) ⟨u, hu⟩ fun v => hv v.1 v.2
    exact congrArg Subtype.val this
  · intro h
    refine ⟨hsym, habs.mpr fun u hu => ?_⟩
    exact Subtype.ext (h u.1 u.2 fun v hv => hu ⟨v, hv⟩)

end Domain

/-! ## Section 3: The Schrödinger form -/

/-- `0` is not a Dirichlet eigenvalue of `-Δ + q` on `Ω`. -/
def SchrodNoDirichletEigenvalueZero {Ω : Set R3} (hΩ : MeasurableSet Ω)
    (q : Lp ℝ ∞ (μDom Ω)) : Prop :=
  IsDomDirichletInjective hΩ (schrodFormDom Ω q)

theorem schrodFormDom_eq_inner (Ω : Set R3) (q : Lp ℝ ∞ (μDom Ω)) (u v : H1Dom Ω) :
    schrodFormDom Ω q u v = ⟪h1GradLpDom Ω u, h1GradLpDom Ω v⟫ +
      ⟪h1ValLpDom Ω u, mulLinfCLM q (h1ValLpDom Ω v)⟫ := rfl

/-- **Gårding inequality for the Schrödinger form:** for `Ω ⊆ (-L/2, L/2)³` and `u ∈ H¹₀(Ω)`,
`‖u‖²_{H¹} / (1 + L²/12) ≤ S_q(u, u) + ‖q‖ ‖u‖²_{L²}`, with `‖q‖` the operator norm of
multiplication by `q` on `L²(Ω)`. -/
theorem schrodFormDom_garding {Ω : Set R3} (hΩ : MeasurableSet Ω) {L : ℝ} (hL : 0 < L)
    (hΩL : Ω ⊆ openCube3 L) (q : Lp ℝ ∞ (μDom Ω)) {u : H1Dom Ω} (hu : u ∈ H10Dom hΩ) :
    1 / (1 + L ^ 2 / 12) * ‖u‖ ^ 2 ≤ schrodFormDom Ω q u u +
      ‖mulLinfCLM q‖ * ⟪h1ValLpDom Ω u, h1ValLpDom Ω u⟫ := by
  have hn := h10Dom_norm_sq_le_grad hΩ hL hΩL hu
  have hpos : 0 < 1 + L ^ 2 / 12 := by positivity
  set x := h1ValLpDom Ω u
  have hM : -(‖mulLinfCLM q‖ * ‖x‖ ^ 2) ≤ ⟪x, mulLinfCLM q x⟫ := by
    have h1 := abs_real_inner_le_norm x (mulLinfCLM q x)
    have h2 := (mulLinfCLM q).le_opNorm x
    have h3 : ‖x‖ * ‖mulLinfCLM q x‖ ≤ ‖x‖ * (‖mulLinfCLM q‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg x)
    have h4 := neg_abs_le ⟪x, mulLinfCLM q x⟫
    nlinarith
  rw [schrodFormDom_eq_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  change _ ≤ h1GradNormSqDom Ω u + _ + _
  rw [one_div, inv_mul_le_iff₀ hpos]
  have hG : 0 ≤ h1GradNormSqDom Ω u := sq_nonneg _
  nlinarith

/-- **Fredholm reduction for `-Δ + q` on `Ω`:** given Rellich compactness of
`H¹₀(Ω) → L²(Ω)`, the Dirichlet problem for `-Δ + q` on `Ω ⊆ (-L/2, L/2)³` is well posed if and
only if `0` is not a Dirichlet eigenvalue. -/
theorem schrodWellPosedDom_iff_noDirichletEigenvalueZero {Ω : Set R3} (hΩ : MeasurableSet Ω)
    {L : ℝ} (hL : 0 < L) (hΩL : Ω ⊆ openCube3 L) (q : Lp ℝ ∞ (μDom Ω))
    (hK : IsCompactOperator ((h1ValLpDom Ω).comp (H10Dom hΩ).subtypeL)) :
    SchrodWellPosedDom hΩ q ↔ SchrodNoDirichletEigenvalueZero hΩ q :=
  isDomWellPosedForm_iff_injective hΩ (schrodFormDom Ω q) (schrodFormDom_symm Ω q) hK
    (by positivity) fun _ hu => schrodFormDom_garding hΩ hL hΩL q hu

/-- **Uniqueness implies existence** for the Dirichlet problem of `-Δ + q` on `Ω`, given Rellich
compactness: the form the AH91-F wiring consumes. -/
theorem SchrodNoDirichletEigenvalueZero.wellPosed {Ω : Set R3} {hΩ : MeasurableSet Ω} {L : ℝ}
    (hL : 0 < L) (hΩL : Ω ⊆ openCube3 L) {q : Lp ℝ ∞ (μDom Ω)}
    (hK : IsCompactOperator ((h1ValLpDom Ω).comp (H10Dom hΩ).subtypeL))
    (h : SchrodNoDirichletEigenvalueZero hΩ q) : SchrodWellPosedDom hΩ q :=
  (schrodWellPosedDom_iff_noDirichletEigenvalueZero hΩ hL hΩL q hK).mpr h

/-- A coercive Schrödinger form has no Dirichlet eigenvalue `0` (no compactness needed). -/
theorem SchrodCoerciveDom.noDirichletEigenvalueZero {Ω : Set R3} {hΩ : MeasurableSet Ω}
    {q : Lp ℝ ∞ (μDom Ω)} (h : SchrodCoerciveDom hΩ q) : SchrodNoDirichletEigenvalueZero hΩ q := by
  intro u hu hv
  obtain ⟨-, α, hα, hco⟩ := h
  have h1 := hco u hu
  rw [hv u hu] at h1
  have h2 : ‖u‖ ^ 2 ≤ 0 := by nlinarith
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg u, sq_nonneg ‖u‖])


/-! ## Section 4: Rellich discharged -/

/-- **Well-posedness of the Dirichlet problem for `-Δ + q` from uniqueness alone:** for a
measurable `Ω ⊆ (-L/2, L/2)³` and `q ∈ L∞(Ω)`, if `S_q(u, v) = 0` for every `v ∈ H¹₀(Ω)` forces
`u = 0`, then the Dirichlet problem is well posed. Rellich compactness is
`DomainRellich3D.isCompactOperator_h10DomVal`. -/
theorem schrodWellPosedDom_of_injective {Ω : Set R3} (hΩ : MeasurableSet Ω) {L : ℝ} (hL : 0 < L)
    (hΩL : Ω ⊆ openCube3 L) (q : Lp ℝ ∞ (μDom Ω))
    (hinj : ∀ u ∈ H10Dom hΩ, (∀ v ∈ H10Dom hΩ, schrodFormDom Ω q u v = 0) → u = 0) :
    SchrodWellPosedDom hΩ q :=
  SchrodNoDirichletEigenvalueZero.wellPosed hL hΩL (isCompactOperator_h10DomVal hΩ hL hΩL) hinj

/-- **Fredholm alternative for `-Δ + q` on `Ω`, unconditional:** the Dirichlet problem is well
posed if and only if `0` is not a Dirichlet eigenvalue. -/
theorem schrodWellPosedDom_iff_noDirichletEigenvalueZero' {Ω : Set R3} (hΩ : MeasurableSet Ω)
    {L : ℝ} (hL : 0 < L) (hΩL : Ω ⊆ openCube3 L) (q : Lp ℝ ∞ (μDom Ω)) :
    SchrodWellPosedDom hΩ q ↔ SchrodNoDirichletEigenvalueZero hΩ q :=
  schrodWellPosedDom_iff_noDirichletEigenvalueZero hΩ hL hΩL q
    (isCompactOperator_h10DomVal hΩ hL hΩL)

end

end MathlibExt.Analysis.Scattering.DomainFredholm3D
