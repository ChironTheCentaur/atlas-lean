/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Kadison–Singer: the pure-state side of the reduction

The Kadison–Singer problem asks whether every pure state on the diagonal operators (the atomic
masa `ℓ^∞`) of `B(ℓ²(ℕ))` extends uniquely to a state on `B(ℓ²(ℕ))`. This file proves the parts of
the reduction to paving that need no paving:

* `diagOp`, `diagProj`, `diagExpect`: the diagonal operator of a bounded sequence, the diagonal
  projection `P_S` onto `S ⊆ ℕ`, and the diagonal expectation `E(T) = diag(⟪e_i, T e_i⟫)`.
* `exists_state_extension`: every diagonal state `φ` extends to the state `φ ∘ E` (existence,
  with no Hahn–Banach).
* `IsPureDiagonalState.diagProj_eq_zero_or_one`: a pure diagonal state is `{0,1}`-valued on
  diagonal projections.
* `IsStateOn.norm_map_star_mul_sq_le` (Cauchy–Schwarz), `IsStateOn.map_eq_map_compress`
  (`ψ T = ψ (P T P)` when `ψ P = 1`) and `IsStateOn.norm_map_le_of_isSelfAdjoint`
  (`‖ψ S‖ ≤ ‖S‖`) for a state given as a bare linear map, through
  `CStarAlgebra.nonneg_iff_eq_star_mul_self` and Mathlib's pre-GNS Cauchy–Schwarz; no GNS
  construction or Hahn–Banach.
* `state_extension_compress`: an extension of a diagonal state with `φ (P_S) = 1` is unchanged by
  compressing with `P_S`.

The definitions `Ell2`, `basisVec`, `IsDiagonal`, `IsState`, `IsDiagonalState` and
`IsPureDiagonalState` repeat, word for word, those of
`WantedExt/Analysis/KadisonSingerPureStateExtensionOWR4807Problem001Wanted.lean`, so that the
uniqueness half can be stated against that entry.

Source: R. V. Kadison and I. M. Singer, Extensions of pure states, Amer. J. Math. 81 (1959),
383–400; the reduction to paving follows J. Anderson, Extensions, restrictions, and
representations of states on C*-algebras, Trans. Amer. Math. Soc. 249 (1979), 303–329.
-/

@[expose] public section

open scoped ComplexOrder ENNReal

namespace MathlibExt.Analysis.CStarAlgebra.KadisonSinger.PureState

/-- The Hilbert space `ℓ²(ℕ)`. -/
abbrev Ell2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- The `i`-th standard basis vector of `ℓ²(ℕ)`. -/
noncomputable def basisVec (i : ℕ) : Ell2 := lp.single 2 i 1

/-- Bounded operators on `ℓ²(ℕ)`. -/
abbrev Op : Type := Ell2 →L[ℂ] Ell2

/-- `T` is a diagonal operator: `⟪e_i, T e_j⟫ = 0` for `i ≠ j`. -/
def IsDiagonal (T : Op) : Prop :=
  ∀ i j, i ≠ j → inner ℂ (basisVec i) (T (basisVec j)) = 0

/-- A state on `B(ℓ²)`: a linear functional `ψ` with `ψ 1 = 1` and `ψ (T* T) ≥ 0` for all `T`. -/
def IsState (ψ : Op →ₗ[ℂ] ℂ) : Prop :=
  ψ 1 = 1 ∧ ∀ T, 0 ≤ ψ (star T * T)

/-- A state on the diagonal operators, given by its values on them. -/
def IsDiagonalState (φ : Op → ℂ) : Prop :=
  (∀ S T, IsDiagonal S → IsDiagonal T → φ (S + T) = φ S + φ T) ∧
    (∀ (a : ℂ) T, IsDiagonal T → φ (a • T) = a * φ T) ∧ φ 1 = 1 ∧
    ∀ T, IsDiagonal T → 0 ≤ φ (star T * T)

/-- A pure state on the diagonal operators: an extreme point of the diagonal states. -/
def IsPureDiagonalState (φ : Op → ℂ) : Prop :=
  IsDiagonalState φ ∧
    ∀ φ₁ φ₂ : Op → ℂ, IsDiagonalState φ₁ → IsDiagonalState φ₂ →
      ∀ t : ℝ, 0 < t → t < 1 → (∀ T, IsDiagonal T → φ T = t * φ₁ T + (1 - t) * φ₂ T) →
        ∀ T, IsDiagonal T → φ₁ T = φ T

/-! ### The standard basis -/

theorem basisVec_apply (i j : ℕ) : basisVec i j = if j = i then 1 else 0 := by
  simp [basisVec, lp.single_apply, Pi.single_apply]

theorem inner_basisVec_left (i : ℕ) (x : Ell2) : inner ℂ (basisVec i) x = x i := by
  simp [basisVec, lp.inner_single_left]

theorem norm_basisVec (i : ℕ) : ‖basisVec i‖ = 1 := by
  rw [basisVec, lp.norm_single (by norm_num)]
  simp

theorem single_eq_smul_basisVec (i : ℕ) (a : ℂ) : lp.single 2 i a = a • basisVec i := by
  rw [basisVec, ← lp.single_smul]
  simp

/-- Two bounded operators on `ℓ²(ℕ)` that agree on the standard basis are equal. -/
theorem ext_basisVec {S T : Op} (h : ∀ j, S (basisVec j) = T (basisVec j)) : S = T := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hx := lp.hasSum_single (E := fun _ : ℕ => ℂ) (p := 2) (by norm_num) x
  have h1 := hx.mapL S
  have h2 := hx.mapL T
  have hfun : (fun i => S (lp.single 2 i (x i))) = fun i => T (lp.single 2 i (x i)) := by
    funext i
    rw [single_eq_smul_basisVec, map_smul, map_smul, h i]
  exact h1.unique (hfun ▸ h2)

/-- A diagonal operator sends `e_j` to a multiple of `e_j`. -/
theorem IsDiagonal.apply_basisVec {T : Op} (hT : IsDiagonal T) (j : ℕ) :
    T (basisVec j) = (T (basisVec j) j) • basisVec j := by
  ext i
  rw [lp.coeFn_smul, Pi.smul_apply, basisVec_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have := hT i j hij
    rw [inner_basisVec_left] at this
    simp [this, hij]

theorem isDiagonal_of_apply_basisVec {T : Op} (d : ℕ → ℂ)
    (h : ∀ j, T (basisVec j) = d j • basisVec j) : IsDiagonal T := by
  intro i j hij
  rw [h j, inner_basisVec_left, lp.coeFn_smul, Pi.smul_apply, basisVec_apply]
  simp [hij]

/-- The diagonal entry `⟪e_j, T e_j⟫`. -/
noncomputable def diagEntry (T : Op) (j : ℕ) : ℂ := T (basisVec j) j

theorem norm_diagEntry_le (T : Op) (j : ℕ) : ‖diagEntry T j‖ ≤ ‖T‖ := by
  calc ‖diagEntry T j‖ ≤ ‖T (basisVec j)‖ := lp.norm_apply_le_norm (by norm_num) _ _
    _ ≤ ‖T‖ * ‖basisVec j‖ := T.le_opNorm _
    _ = ‖T‖ := by rw [norm_basisVec, mul_one]

/-! ### Diagonal operators from bounded sequences -/

/-- The sequence `a` packaged as an element of `ℓ^∞`, given a uniform bound. -/
def toLinfty (a : ℕ → ℂ) (C : ℝ) (h : ∀ i, ‖a i‖ ≤ C) : lp (fun _ : ℕ => ℂ) ∞ :=
  ⟨a, memℓp_infty_iff.mpr ⟨C, by rintro _ ⟨i, rfl⟩; exact h i⟩⟩

theorem memℓp_mul (a : lp (fun _ : ℕ => ℂ) ∞) (x : Ell2) :
    Memℓp (fun i => a i * x i) 2 := by
  refine Memℓp.mono ((lp.memℓp x).norm.const_mul ‖a‖) fun i => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by simp) a i) (norm_nonneg _)

/-- The diagonal (multiplication) operator `x ↦ (a i * x i)ᵢ` of a bounded sequence `a`. -/
noncomputable def diagOp (a : lp (fun _ : ℕ => ℂ) ∞) : Op :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => a i * x i, memℓp_mul a x⟩
      map_add' := fun x y => by ext i; simp [mul_add]; rfl
      map_smul' := fun c x => by ext i; simp; ring }
    ‖a‖ fun x => by
      have hle : ‖(⟨fun i => a i * x i, memℓp_mul a x⟩ : Ell2)‖ ≤ ‖(‖a‖ : ℂ) • x‖ := by
        refine lp.norm_mono (by simp) fun i => ?_
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          norm_norm]
        exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by simp) a i) (norm_nonneg _)
      refine hle.trans ?_
      rw [lp.norm_const_smul (by simp)]
      simp

@[simp] theorem diagOp_apply_apply (a : lp (fun _ : ℕ => ℂ) ∞) (x : Ell2) (i : ℕ) :
    diagOp a x i = a i * x i := rfl

theorem diagOp_basisVec (a : lp (fun _ : ℕ => ℂ) ∞) (j : ℕ) :
    diagOp a (basisVec j) = a j • basisVec j := by
  ext i
  rw [diagOp_apply_apply, lp.coeFn_smul, Pi.smul_apply, basisVec_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

@[simp] theorem diagEntry_diagOp (a : lp (fun _ : ℕ => ℂ) ∞) (j : ℕ) :
    diagEntry (diagOp a) j = a j := by
  simp [diagEntry, basisVec_apply]

theorem isDiagonal_diagOp (a : lp (fun _ : ℕ => ℂ) ∞) : IsDiagonal (diagOp a) :=
  isDiagonal_of_apply_basisVec _ (diagOp_basisVec a)

/-! ### Algebra of diagonal operators -/

theorem isDiagonal_one : IsDiagonal (1 : Op) :=
  isDiagonal_of_apply_basisVec (fun _ => 1) fun j => by simp

theorem IsDiagonal.add {S T : Op} (hS : IsDiagonal S) (hT : IsDiagonal T) :
    IsDiagonal (S + T) := by
  intro i j hij
  change inner ℂ _ (S _ + T _) = 0
  rw [inner_add_right, hS i j hij, hT i j hij, add_zero]

theorem IsDiagonal.smul {T : Op} (hT : IsDiagonal T) (c : ℂ) : IsDiagonal (c • T) := by
  intro i j hij
  change inner ℂ _ (c • T _) = 0
  rw [inner_smul_right, hT i j hij, mul_zero]

theorem IsDiagonal.neg {T : Op} (hT : IsDiagonal T) : IsDiagonal (-T) := by
  have := hT.smul (-1 : ℂ)
  rwa [neg_one_smul ℂ T] at this

theorem IsDiagonal.sub {S T : Op} (hS : IsDiagonal S) (hT : IsDiagonal T) :
    IsDiagonal (S - T) := by
  simpa [sub_eq_add_neg] using hS.add hT.neg

theorem IsDiagonal.mul_apply_basisVec {S T : Op} (hS : IsDiagonal S) (hT : IsDiagonal T)
    (j : ℕ) : (S * T) (basisVec j) = (diagEntry S j * diagEntry T j) • basisVec j := by
  change S (T _) = _
  rw [hT.apply_basisVec j, map_smul, hS.apply_basisVec j,
    smul_smul, mul_comm]
  rfl

theorem IsDiagonal.mul {S T : Op} (hS : IsDiagonal S) (hT : IsDiagonal T) :
    IsDiagonal (S * T) :=
  isDiagonal_of_apply_basisVec _ (hS.mul_apply_basisVec hT)

/-- Diagonal operators commute. -/
theorem IsDiagonal.commute {S T : Op} (hS : IsDiagonal S) (hT : IsDiagonal T) :
    S * T = T * S :=
  ext_basisVec fun j => by
    rw [hS.mul_apply_basisVec hT, hT.mul_apply_basisVec hS, mul_comm]

theorem inner_basisVec_basisVec (i j : ℕ) :
    inner ℂ (basisVec i) (basisVec j) = if i = j then 1 else 0 := by
  rw [inner_basisVec_left, basisVec_apply]

/-- The adjoint of a diagonal operator is diagonal, with conjugate entries. -/
theorem IsDiagonal.star_apply_basisVec {T : Op} (hT : IsDiagonal T) (j : ℕ) :
    (star T) (basisVec j) = (starRingEnd ℂ (diagEntry T j)) • basisVec j := by
  have key : ∀ i, inner ℂ (basisVec i) ((star T) (basisVec j)) =
      inner ℂ (T (basisVec i)) (basisVec j) := fun i => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  ext i
  have hi := key i
  rw [inner_basisVec_left, hT.apply_basisVec i, inner_smul_left, inner_basisVec_basisVec] at hi
  rw [hi, lp.coeFn_smul, Pi.smul_apply, basisVec_apply]
  by_cases h : i = j
  · subst h; simp [diagEntry]
  · simp [h]

theorem IsDiagonal.star {T : Op} (hT : IsDiagonal T) : IsDiagonal (star T) :=
  isDiagonal_of_apply_basisVec _ hT.star_apply_basisVec

/-! ### The diagonal projections and the diagonal expectation -/

/-- The diagonal projection `P_S` onto the coordinates in `S ⊆ ℕ`. -/
noncomputable def diagProj (S : Set ℕ) : Op :=
  diagOp (toLinfty (S.indicator 1) 1 fun i => by
    by_cases h : i ∈ S <;> simp [Set.indicator, h])

theorem diagProj_basisVec (S : Set ℕ) (j : ℕ) :
    diagProj S (basisVec j) = (S.indicator 1 j : ℂ) • basisVec j :=
  diagOp_basisVec _ j

theorem isDiagonal_diagProj (S : Set ℕ) : IsDiagonal (diagProj S) := isDiagonal_diagOp _

theorem diagProj_mul_self (S : Set ℕ) : diagProj S * diagProj S = diagProj S :=
  ext_basisVec fun j => by
    change diagProj S (diagProj S _) = _
    rw [diagProj_basisVec, map_smul, diagProj_basisVec, smul_smul]
    by_cases h : j ∈ S <;> simp [Set.indicator, h]

theorem star_diagProj (S : Set ℕ) : star (diagProj S) = diagProj S :=
  ext_basisVec fun j => by
    rw [(isDiagonal_diagProj S).star_apply_basisVec, diagProj_basisVec, diagEntry,
      diagProj_basisVec]
    by_cases h : j ∈ S <;> simp [Set.indicator, h, basisVec_apply]

/-- The diagonal expectation `E(T) = diag(⟪e_i, T e_i⟫)`, the conditional expectation of
`B(ℓ²)` onto the diagonal masa. -/
noncomputable def diagExpect : Op →ₗ[ℂ] Op where
  toFun T := diagOp (toLinfty (diagEntry T) ‖T‖ (norm_diagEntry_le T))
  map_add' S T := ext_basisVec fun j => by
    change diagOp _ _ = diagOp _ _ + diagOp _ _
    rw [diagOp_basisVec, diagOp_basisVec, diagOp_basisVec]
    change ((S + T) (basisVec j) j) • basisVec j = (S (basisVec j) j) • basisVec j +
      (T (basisVec j) j) • basisVec j
    rw [← add_smul]
    rfl
  map_smul' c T := ext_basisVec fun j => by
    change diagOp _ _ = c • diagOp _ _
    rw [diagOp_basisVec, diagOp_basisVec, smul_smul]
    change ((c • T) (basisVec j) j) • basisVec j = (c * T (basisVec j) j) • basisVec j
    rfl

theorem diagExpect_basisVec (T : Op) (j : ℕ) :
    diagExpect T (basisVec j) = diagEntry T j • basisVec j :=
  diagOp_basisVec _ j

theorem isDiagonal_diagExpect (T : Op) : IsDiagonal (diagExpect T) := isDiagonal_diagOp _

/-- `E` fixes diagonal operators. -/
theorem diagExpect_of_isDiagonal {T : Op} (hT : IsDiagonal T) : diagExpect T = T :=
  ext_basisVec fun j => by rw [diagExpect_basisVec, diagEntry, ← hT.apply_basisVec j]

theorem diagExpect_one : diagExpect 1 = 1 := diagExpect_of_isDiagonal isDiagonal_one

/-- `E(T* T)` is `D* D` for the diagonal operator `D = diag(‖T e_i‖)`. -/
theorem diagExpect_star_mul_self (T : Op) :
    ∃ D : Op, IsDiagonal D ∧ diagExpect (star T * T) = star D * D := by
  have hb : ∀ i, ‖((‖T (basisVec i)‖ : ℝ) : ℂ)‖ ≤ ‖T‖ := fun i => by
    rw [Complex.norm_real, norm_norm]
    simpa [norm_basisVec] using T.le_opNorm (basisVec i)
  set D := diagOp (toLinfty (fun i => ((‖T (basisVec i)‖ : ℝ) : ℂ)) ‖T‖ hb)
  have hD : IsDiagonal D := isDiagonal_diagOp _
  refine ⟨D, hD, ext_basisVec fun j => ?_⟩
  rw [diagExpect_basisVec, hD.star.mul_apply_basisVec hD]
  congr 1
  have hs : diagEntry (star D) j = starRingEnd ℂ (diagEntry D j) := by
    rw [diagEntry, hD.star_apply_basisVec, lp.coeFn_smul, Pi.smul_apply, basisVec_apply]
    simp
  rw [hs, diagEntry_diagOp, diagEntry]
  have h1 : (star T * T) (basisVec j) j = inner ℂ (T (basisVec j)) (T (basisVec j)) := by
    rw [← inner_basisVec_left]
    change inner ℂ _ ((star T) (T _)) = _
    rw [ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  rw [h1, inner_self_eq_norm_sq_to_K]
  simp [toLinfty, sq]

/-! ### Existence of a state extension -/

/-- **Existence half of Kadison–Singer.** Every state `φ` on the diagonal operators extends
to the state `φ ∘ E` on `B(ℓ²)`. No Hahn–Banach is needed. -/
theorem exists_state_extension (φ : Op → ℂ) (hφ : IsDiagonalState φ) :
    ∃ ψ : Op →ₗ[ℂ] ℂ, IsState ψ ∧ ∀ T, IsDiagonal T → ψ T = φ T := by
  obtain ⟨hadd, hsmul, hone, hpos⟩ := hφ
  let ψ : Op →ₗ[ℂ] ℂ :=
    { toFun := fun T => φ (diagExpect T)
      map_add' := fun S T => by
        rw [map_add]
        exact hadd _ _ (isDiagonal_diagExpect S) (isDiagonal_diagExpect T)
      map_smul' := fun c T => by
        rw [map_smul]
        exact hsmul _ _ (isDiagonal_diagExpect T) }
  refine ⟨ψ, ⟨?_, fun T => ?_⟩, fun T hT => ?_⟩
  · change φ (diagExpect 1) = 1
    rw [diagExpect_one, hone]
  · change 0 ≤ φ (diagExpect (star T * T))
    obtain ⟨D, hD, hE⟩ := diagExpect_star_mul_self T
    rw [hE]
    exact hpos D hD
  · change φ (diagExpect T) = φ T
    rw [diagExpect_of_isDiagonal hT]

/-! ### States on `B(H)`: Cauchy–Schwarz, compression and the norm bound

This section is stated for an arbitrary complex Hilbert space `H` and applied to `H = ℓ²(ℕ)`. -/

section StateOn

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A state on `B(H)`, as a bare linear functional: `ψ 1 = 1` and `ψ (T* T) ≥ 0`. For
`H = ℓ²(ℕ)` this is `IsState`. -/
def IsStateOn (ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ) : Prop :=
  ψ 1 = 1 ∧ ∀ T, 0 ≤ ψ (star T * T)


/-- A state on `B(ℓ²)`, given as a bare linear map, is a positive linear map: a positive
operator is `b* b` (`CStarAlgebra.nonneg_iff_eq_star_mul_self`). -/
noncomputable def IsStateOn.toPositiveLinearMap {ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (hψ : IsStateOn ψ) :
    (H →L[ℂ] H) →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ ψ fun x hx => by
    obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    exact hψ.2 b

@[simp] theorem IsStateOn.toPositiveLinearMap_apply {ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (hψ : IsStateOn ψ) (T : H →L[ℂ] H) :
    hψ.toPositiveLinearMap T = ψ T := rfl

/-- **Cauchy–Schwarz** for a state given as a bare linear map:
`|ψ(S* T)|² ≤ |ψ(S* S)| |ψ(T* T)|`. -/
theorem IsStateOn.norm_map_star_mul_sq_le {ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (hψ : IsStateOn ψ) (S T : H →L[ℂ] H) :
    ‖ψ (star S * T)‖ ^ 2 ≤ ‖ψ (star S * S)‖ * ‖ψ (star T * T)‖ :=
  PositiveLinearMap.norm_map_star_mul_sq_le hψ.toPositiveLinearMap S T

/-- A state kills `X (1 - P)` when it gives the projection `P` the value `1`. -/
theorem IsStateOn.map_mul_one_sub_eq_zero {ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (hψ : IsStateOn ψ) {P : H →L[ℂ] H}
    (hPs : star P = P) (hPP : P * P = P) (hP1 : ψ P = 1) (X : H →L[ℂ] H) : ψ (X * (1 - P)) = 0 := by
  have hQ : star (1 - P) * (1 - P) = 1 - P := by
    rw [star_sub, star_one, hPs, sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
  have hQ0 : ψ (star (1 - P) * (1 - P)) = 0 := by
    rw [hQ, map_sub, hψ.1, hP1, sub_self]
  have h := hψ.norm_map_star_mul_sq_le (star X) (1 - P)
  rw [hQ0, norm_zero, mul_zero, star_star] at h
  exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h (by positivity)))

/-- A state kills `(1 - P) X` when it gives the projection `P` the value `1`. -/
theorem IsStateOn.map_one_sub_mul_eq_zero {ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (hψ : IsStateOn ψ) {P : H →L[ℂ] H}
    (hPs : star P = P) (hPP : P * P = P) (hP1 : ψ P = 1) (X : H →L[ℂ] H) : ψ ((1 - P) * X) = 0 := by
  have hQ : star (1 - P) * (1 - P) = 1 - P := by
    rw [star_sub, star_one, hPs, sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
  have hQ0 : ψ (star (1 - P) * (1 - P)) = 0 := by
    rw [hQ, map_sub, hψ.1, hP1, sub_self]
  have h := hψ.norm_map_star_mul_sq_le (1 - P) X
  rw [hQ0, norm_zero, zero_mul, star_sub, star_one, hPs] at h
  exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h (by positivity)))

/-- **Compression.** If a state `ψ` gives the projection `P` the value `1`, then
`ψ T = ψ (P T P)` for every operator `T`. -/
theorem IsStateOn.map_eq_map_compress {ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (hψ : IsStateOn ψ) {P : H →L[ℂ] H}
    (hPs : star P = P) (hPP : P * P = P) (hP1 : ψ P = 1) (T : H →L[ℂ] H) :
    ψ T = ψ (P * T * P) := by
  have hdec : T = P * T * P + (P * T) * (1 - P) + (1 - P) * T := by
    simp only [mul_sub, sub_mul, mul_one, one_mul]
    abel
  conv_lhs => rw [hdec]
  rw [map_add, map_add, hψ.map_mul_one_sub_eq_zero hPs hPP hP1,
    hψ.map_one_sub_mul_eq_zero hPs hPP hP1, add_zero, add_zero]

/-- **Norm bound.** A state satisfies `‖ψ S‖ ≤ ‖S‖` on self-adjoint operators. -/
theorem IsStateOn.norm_map_le_of_isSelfAdjoint {ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (hψ : IsStateOn ψ) {S : H →L[ℂ] H}
    (hS : IsSelfAdjoint S) : ‖ψ S‖ ≤ ‖S‖ := by
  set f := hψ.toPositiveLinearMap
  have hval : f (algebraMap ℝ (H →L[ℂ] H) ‖S‖) = (‖S‖ : ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul]
    simp [f, hψ.1]
  have hup : ψ S ≤ (‖S‖ : ℂ) := by
    simpa [f, hval] using PositiveLinearMap.apply_le_of_isSelfAdjoint f S hS
  have hlo : ψ (-S) ≤ (‖S‖ : ℂ) := by
    simpa [f, hval, norm_neg] using PositiveLinearMap.apply_le_of_isSelfAdjoint f (-S) hS.neg
  rw [map_neg] at hlo
  obtain ⟨hre1, him1⟩ := Complex.le_def.mp hup
  obtain ⟨hre2, -⟩ := Complex.le_def.mp hlo
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re] at hre1 him1 hre2
  have hreal : ψ S = ((ψ S).re : ℂ) := Complex.ext rfl (by simp [him1])
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

end StateOn

theorem isState_iff (ψ : Op →ₗ[ℂ] ℂ) : IsState ψ ↔ IsStateOn ψ := Iff.rfl

/-! ### Pure diagonal states take only the values `0` and `1` on diagonal projections -/

theorem diagProj_add_compl (S : Set ℕ) : diagProj S + diagProj Sᶜ = 1 :=
  ext_basisVec fun j => by
    change diagProj S (basisVec j) + diagProj Sᶜ (basisVec j) = basisVec j
    rw [diagProj_basisVec, diagProj_basisVec, ← add_smul]
    by_cases h : j ∈ S <;> simp [Set.indicator, h]

/-- Compressing a diagonal state by a diagonal projection `R` with `φ R = c > 0` and
renormalizing gives a diagonal state. -/
theorem IsDiagonalState.compress {φ : Op → ℂ} (hφ : IsDiagonalState φ) {R : Op}
    (hRd : IsDiagonal R) (hRs : star R = R) (hRR : R * R = R) {c : ℝ} (hc : 0 < c)
    (hRc : φ R = c) : IsDiagonalState fun T => φ (R * T) / c := by
  obtain ⟨hadd, hsmul, hone, hpos⟩ := hφ
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  refine ⟨fun S T hS hT => ?_, fun a T hT => ?_, ?_, fun T hT => ?_⟩
  · simp only [mul_add]
    rw [hadd _ _ (hRd.mul hS) (hRd.mul hT), add_div]
  · simp only [mul_smul_comm]
    rw [hsmul _ _ (hRd.mul hT), mul_div_assoc]
  · simp only [mul_one]
    rw [hRc, div_self hc']
  · have hTT : IsDiagonal (star T * T) := hT.star.mul hT
    have heq : R * (star T * T) = star (T * R) * (T * R) := by
      calc R * (star T * T) = (R * R) * (star T * T) := by rw [hRR]
        _ = R * ((star T * T) * R) := by rw [mul_assoc, hTT.commute hRd]
        _ = star (T * R) * (T * R) := by rw [star_mul, hRs]; simp only [mul_assoc]
    simp only
    rw [heq]
    have h0 := hpos (T * R) (hT.mul hRd)
    have hc0 : (0 : ℂ) < c := by exact_mod_cast hc
    exact div_nonneg h0 hc0.le

/-- **Pure diagonal states are `{0,1}`-valued on diagonal projections.** If `φ` is a pure state
on the diagonal operators, then `φ (P_S) ∈ {0, 1}` for every `S ⊆ ℕ`. -/
theorem IsPureDiagonalState.diagProj_eq_zero_or_one {φ : Op → ℂ} (hφ : IsPureDiagonalState φ)
    (S : Set ℕ) : φ (diagProj S) = 0 ∨ φ (diagProj S) = 1 := by
  obtain ⟨hst, hext⟩ := hφ
  have hst' := hst
  obtain ⟨hadd, hsmul, hone, hpos⟩ := hst'
  set P := diagProj S with hPdef
  set Q := diagProj Sᶜ with hQdef
  have hPd : IsDiagonal P := isDiagonal_diagProj S
  have hQd : IsDiagonal Q := isDiagonal_diagProj Sᶜ
  have hP0 : 0 ≤ φ P := by
    have := hpos P hPd
    rwa [star_diagProj, diagProj_mul_self] at this
  have hQ0 : 0 ≤ φ Q := by
    have := hpos Q hQd
    rwa [star_diagProj, diagProj_mul_self] at this
  have hsum : φ P + φ Q = 1 := by
    rw [← hadd _ _ hPd hQd, diagProj_add_compl, hone]
  by_contra hne
  push Not at hne
  obtain ⟨hne0, hne1⟩ := hne
  set r := (φ P).re with hr
  obtain ⟨hre0, him0⟩ := Complex.le_def.mp hP0
  obtain ⟨hreQ, -⟩ := Complex.le_def.mp hQ0
  have htr : φ P = (r : ℂ) := Complex.ext (by simp [hr]) (by simpa using him0.symm)
  have hQr : φ Q = ((1 - r : ℝ) : ℂ) := by
    rw [eq_sub_of_add_eq' hsum, htr]
    push_cast
    ring
  have hr0 : 0 < r := by
    rcases (show (0 : ℝ) ≤ r by simpa using hre0).lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [htr, ← h]; simp) hne0
  have hr1 : r < 1 := by
    have h1 : 0 ≤ 1 - r := by
      have := hQ0
      rw [hQr] at this
      exact_mod_cast this
    rcases (sub_nonneg.mp h1).lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [htr, h]; simp) hne1
  have h1 := hst.compress hPd (star_diagProj S) (diagProj_mul_self S) hr0 htr
  have h2 := hst.compress hQd (star_diagProj Sᶜ) (diagProj_mul_self Sᶜ) (sub_pos.mpr hr1) hQr
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hr1' : ((1 - r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hr1).ne'
  have hdec : ∀ T, IsDiagonal T →
      φ T = r * (φ (P * T) / r) + (1 - r) * (φ (Q * T) / ((1 - r : ℝ) : ℂ)) := by
    intro T hT
    have e1 : (r : ℂ) * (φ (P * T) / r) = φ (P * T) := by field_simp
    have e2 : ((1 - r : ℝ) : ℂ) * (φ (Q * T) / ((1 - r : ℝ) : ℂ)) = φ (Q * T) := by
      field_simp
    push_cast at e2 ⊢
    rw [e1, e2, ← hadd _ _ (hPd.mul hT) (hQd.mul hT), ← add_mul, diagProj_add_compl, one_mul]
  have key := hext _ _ h1 h2 r hr0 hr1 hdec P hPd
  have hPP : P * P = P := diagProj_mul_self S
  beta_reduce at key
  rw [hPP] at key
  rw [htr, div_self hr'] at key
  exact hne1 (by rw [htr, ← key])

/-! ### The pure-state reduction -/

/-- **Existence for pure states.** Every pure state on the diagonal operators has a state
extension to `B(ℓ²)`. -/
theorem IsPureDiagonalState.exists_state_extension {φ : Op → ℂ} (hφ : IsPureDiagonalState φ) :
    ∃ ψ : Op →ₗ[ℂ] ℂ, IsState ψ ∧ ∀ T, IsDiagonal T → ψ T = φ T :=
  PureState.exists_state_extension φ hφ.1

/-- **Compression of an extension of a pure state.** If `ψ` is a state on `B(ℓ²)` extending a
diagonal state `φ` and `φ (P_S) = 1`, then `ψ T = ψ (P_S T P_S)` for every operator `T`. -/
theorem state_extension_compress {φ : Op → ℂ} {ψ : Op →ₗ[ℂ] ℂ} (hψ : IsState ψ)
    (hext : ∀ T, IsDiagonal T → ψ T = φ T) {S : Set ℕ} (hS : φ (diagProj S) = 1) (T : Op) :
    ψ T = ψ (diagProj S * T * diagProj S) :=
  IsStateOn.map_eq_map_compress (H := Ell2) hψ (star_diagProj S) (diagProj_mul_self S)
    (by rw [hext _ (isDiagonal_diagProj S), hS]) T

/-- **Norm bound for extensions.** A state extension `ψ` satisfies `‖ψ S‖ ≤ ‖S‖` on
self-adjoint operators. -/
theorem state_norm_le_of_isSelfAdjoint {ψ : Op →ₗ[ℂ] ℂ} (hψ : IsState ψ) {S : Op}
    (hS : IsSelfAdjoint S) : ‖ψ S‖ ≤ ‖S‖ :=
  IsStateOn.norm_map_le_of_isSelfAdjoint (H := Ell2) hψ hS

end MathlibExt.Analysis.CStarAlgebra.KadisonSinger.PureState
