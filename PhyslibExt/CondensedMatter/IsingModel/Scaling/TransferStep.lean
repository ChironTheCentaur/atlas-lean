/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ReflectionSpace
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.HolomorphicSemigroup

/-!
# The one-step transfer operator and the mesh identity (abstract form)

This file proves, in abstract Hilbert-space form, the operator facts that open Section `sec:raw`
("Pointwise angular comparison on the lattice") of Z. Qiu, *Universal rotational invariance of
three-dimensional spin models* (arXiv:2612.26587):

* "`T[A] = [τ_b A]` is a self-adjoint contraction by the iteration in Section `sec:rp`. Moreover,
  by stationarity, `([A], T[A]) = 𝔼[(Θ_h Ā) τ_b A] = 𝔼[(Θ_{h-d/2} Ā) A] ≥ 0`";
* the mesh identity `eq:mesh`, `F_n(X + j v) = (A, T^{2ℓ+j} B)` with
  `A = [τ_{-ℓb} Θ_h P_L]`, `B = [τ_{-ℓb} P_R]`;
* the holomorphic interpolation `z ↦ (A, T^{z} B)` on `Re z > 0`, bounded by `‖A‖₂ ‖B‖₂` and equal
  to the mesh data at positive integers (Qiu: "the multiplier `t^{2ℓ+nz}` on `0 < t ≤ 1` … gives a
  uniformly bounded holomorphic interpolation").

The setting: `F` a complex inner product space (in the application `L²` of the critical free
state), `R` an involutive reflection that is reflection positive on `V` (observables of the closed
half `p_b ≥ h`), and a unitary step `U` (translation by `b`, inverse `U'`) with
`R U = U' R`, mapping `V` into itself, and with the *one-step positivity*
`0 ≤ Re ⟪R a, U a⟫` on `V`. In the lattice
application the last hypothesis is bond-plane reflection positivity at `h - 1/2` for an axial `b`
and site-plane positivity at `h - 1` for a face-diagonal `b`; it is the only place where the
choice of plane enters.

Main results (namespace `StatMech.Ising.Scaling.TransferStep`):
* `StepData`, `StepData.T`, `StepData.isSymm_T`, `StepData.norm_T_apply_le`;
* `StepData.S` (the transfer operator on the reflection space `Completion (OSVec R V)`),
  `isSelfAdjoint_S`, `norm_S_le`, `isPositive_S`, `nonneg_S`;
* `StepData.inner_S_pow_mk` (**the mesh identity**);
* `StepData.Sc`, `differentiableOn_inner_Sc`, `norm_inner_Sc_le`, `inner_Sc_natCast`
  (**holomorphic interpolation** of the mesh data).
-/

@[expose] public section

open UniformSpace

namespace StatMech.Ising.Scaling.TransferStep

open StatMech.Ising.Scaling.ReflectionSemigroup
open StatMech.Ising.Scaling.ReflectionSemigroup.OSVec

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **The data of a transfer step**: a unitary step `U` with inverse `U'`, conjugated to its
inverse by the reflection `R`, preserving the local variables `V`, and positive for the reflection
form (`0 ≤ Re ⟪R a, U a⟫`, Qiu: `([A], T[A]) ≥ 0`). -/
structure StepData (R : F →ₗᵢ[ℂ] F) (V : Submodule ℂ F) where
  /-- The step `τ_b`. -/
  U : F →ₗᵢ[ℂ] F
  /-- Its inverse `τ_{-b}`. -/
  U' : F →ₗᵢ[ℂ] F
  U_U' : ∀ x, U (U' x) = x
  U'_U : ∀ x, U' (U x) = x
  /-- `Θ_h τ_b Θ_h = τ_{-b}`. -/
  refl_U : ∀ x, R (U x) = U' (R x)
  mapsTo : ∀ a ∈ V, U a ∈ V
  /-- One-step positivity: `𝔼[(Θ_h Ā) τ_b A] ≥ 0`. -/
  pos : ∀ a ∈ V, 0 ≤ (⟪R a, U a⟫).re

namespace StepData

variable {R : F →ₗᵢ[ℂ] F} {V : Submodule ℂ F} (D : StepData R V)

theorem refl_U' (x : F) : R (D.U' x) = D.U (R x) := by
  have h := D.refl_U (D.U' x)
  rw [D.U_U'] at h
  rw [← D.U_U' (R (D.U' x)), ← h]

theorem inner_U'_left (x y : F) : ⟪D.U' x, y⟫ = ⟪x, D.U y⟫ := by
  conv_lhs => rw [← D.U'_U y]
  exact LinearIsometry.inner_map_map D.U' x (D.U y)

theorem pow_U_apply (n : ℕ) (x : F) : (D.U.toLinearMap ^ n) x = (⇑D.U)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, ih, Function.iterate_succ_apply]; rfl

theorem pow_U'_apply (n : ℕ) (x : F) : (D.U'.toLinearMap ^ n) x = (⇑D.U')^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, ih, Function.iterate_succ_apply]; rfl

theorem refl_iterate_U' (n : ℕ) (x : F) : R ((⇑D.U')^[n] x) = (⇑D.U)^[n] (R x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply, D.refl_U']

theorem norm_iterate_U (n : ℕ) (x : F) : ‖(⇑D.U)^[n] x‖ = ‖x‖ := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, LinearIsometry.norm_map]

theorem norm_iterate_U' (n : ℕ) (x : F) : ‖(⇑D.U')^[n] x‖ = ‖x‖ := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, LinearIsometry.norm_map]

variable [hF : Fact ((∀ x, R (R x) = x) ∧ IsRP R V)]

/-- The step on the local variables, `[A] ↦ [τ_b A]`. -/
noncomputable def T : Module.End ℂ (OSVec R V) := lift D.U.toLinearMap D.mapsTo

omit hF in
@[simp] theorem vec_T (a : OSVec R V) : (D.T a).vec = D.U a.vec := rfl

omit hF in
theorem vec_T_pow (n : ℕ) (a : OSVec R V) : ((D.T ^ n) a).vec = (⇑D.U)^[n] a.vec := by
  rw [T, vec_lift_pow, pow_U_apply]

/-- `T` is symmetric for the reflection form: `⟪R (U a), c⟫ = ⟪U' (R a), c⟫ = ⟪R a, U c⟫`. -/
theorem isSymm_T : IsSymm D.T := by
  intro a c
  rw [inner_def, inner_def, vec_T, vec_T, D.refl_U, D.inner_U'_left]

/-- **`T` is a contraction of the reflection seminorm** (the iteration of Section `sec:rp`). -/
theorem norm_T_apply_le (a : OSVec R V) : ‖D.T a‖ ≤ ‖a‖ :=
  norm_apply_le_of_isSymm_of_bounded D.isSymm_T a (C := ‖a.vec‖)
    (fun n => (norm_le _).trans (by rw [vec_T_pow, norm_iterate_U]))

/-- **The transfer operator** on the reflection space. -/
noncomputable def S : Completion (OSVec R V) →L[ℂ] Completion (OSVec R V) :=
  extend D.T D.norm_T_apply_le

@[simp] theorem S_coe (a : OSVec R V) : D.S a = (D.T a : Completion (OSVec R V)) :=
  extend_coe _ _ _

theorem S_pow_coe (n : ℕ) (a : OSVec R V) :
    (D.S ^ n) a = ((D.T ^ n) a : Completion (OSVec R V)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, S_coe, ih, pow_succ, mul_apply_eq_comp]

theorem norm_S_le : ‖D.S‖ ≤ 1 := norm_extend_le _ _

theorem isSelfAdjoint_S : IsSelfAdjoint D.S := isSelfAdjoint_extend _ D.isSymm_T

theorem re_inner_T_self_nonneg (a : OSVec R V) : 0 ≤ (⟪D.T a, a⟫).re := by
  rw [inner_def, vec_T, D.refl_U, D.inner_U'_left]
  exact D.pos _ a.vec_mem

/-- **`T` is positive** (Qiu: `([A], T[A]) = 𝔼[(Θ_{h-d/2} Ā) A] ≥ 0`). -/
theorem isPositive_S : D.S.IsPositive := by
  refine ⟨D.isSelfAdjoint_S.isSymmetric, fun y => ?_⟩
  induction y using Completion.induction_on with
  | hp =>
    exact isClosed_le continuous_const
      (Complex.continuous_re.comp (Completion.continuous_inner.comp
        (D.S.continuous.prodMk continuous_id)))
  | ih a =>
    change 0 ≤ (⟪D.S a, (a : Completion (OSVec R V))⟫).re
    rw [S_coe, Completion.inner_coe]
    exact D.re_inner_T_self_nonneg a

theorem nonneg_S : 0 ≤ D.S := (ContinuousLinearMap.nonneg_iff_isPositive).2 D.isPositive_S

/-- **The mesh identity** (Qiu, `eq:mesh`). For `a, b` whose translates `τ_{-ℓb} Θ_h a` and
`τ_{-ℓb} b` are local variables, with classes `A`, `B`:
`(A, T^m B) = ⟪τ_{ℓb} a, τ_{mb} τ_{-ℓb} b⟫`. With stationarity this is `𝔼[ā · τ_{(m-2ℓ)b} b]`. -/
theorem inner_S_pow_mk (a b : F) (ℓ m : ℕ) (ha : (⇑D.U')^[ℓ] (R a) ∈ V)
    (hb : (⇑D.U')^[ℓ] b ∈ V) :
    ⟪((OSVec.mk _ ha : OSVec R V) : Completion (OSVec R V)),
        (D.S ^ m) ((OSVec.mk _ hb : OSVec R V) : Completion (OSVec R V))⟫ =
      ⟪(⇑D.U)^[ℓ] a, (⇑D.U)^[m] ((⇑D.U')^[ℓ] b)⟫ := by
  rw [S_pow_coe, Completion.inner_coe, inner_def, vec_T_pow]
  change ⟪R ((⇑D.U')^[ℓ] (R a)), (⇑D.U)^[m] ((⇑D.U')^[ℓ] b)⟫ = _
  rw [refl_iterate_U', hF.out.1]

/-! ### Holomorphic interpolation -/

/-- The holomorphic powers `S^z`, `Re z > 0` (Qiu's multiplier `t^z` on `0 < t ≤ 1`, zero at
`0`). -/
noncomputable def Sc (z : ℂ) : Completion (OSVec R V) →L[ℂ] Completion (OSVec R V) := hol D.S z

theorem norm_Sc_le {z : ℂ} (hz : 0 < z.re) : ‖D.Sc z‖ ≤ 1 :=
  norm_hol_le D.nonneg_S D.norm_S_le hz

theorem Sc_one : D.Sc 1 = D.S := by
  have h := nnrpow_eq_hol D.nonneg_S D.norm_S_le (t := 1) one_pos
  rw [CFC.nnrpow_one _ D.nonneg_S] at h
  simpa [Sc] using h.symm

/-- At positive integers the interpolation is the mesh data: `S^m` for `m ≥ 1`. -/
theorem Sc_natCast (m : ℕ) (hm : 0 < m) : D.Sc m = D.S ^ m := by
  have h := hol_natMul D.nonneg_S D.norm_S_le (z := 1) (by simp) m hm
  rw [mul_one] at h
  rw [Sc, h, ← Sc, Sc_one]

theorem differentiableOn_inner_Sc (u w : Completion (OSVec R V)) :
    DifferentiableOn ℂ (fun z => ⟪u, D.Sc z w⟫) {z | 0 < z.re} :=
  ((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ _ w)).differentiable.comp_differentiableOn
    (differentiableOn_hol D.nonneg_S D.norm_S_le)

theorem norm_inner_Sc_le (u w : Completion (OSVec R V)) {z : ℂ} (hz : 0 < z.re) :
    ‖⟪u, D.Sc z w⟫‖ ≤ ‖u‖ * ‖w‖ := by
  calc ‖⟪u, D.Sc z w⟫‖ ≤ ‖u‖ * ‖D.Sc z w‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * ‖w‖ := by
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      simpa using (D.Sc z).le_of_opNorm_le (D.norm_Sc_le hz) w

/-- **The bounded holomorphic interpolation of the mesh data** (Qiu, after `eq:mesh`): the function
`z ↦ (A, S^z B)` is holomorphic on `Re z > 0`, bounded there by `‖a‖ ‖b‖` (the ordinary `L²`
norms of the representatives), and equals `⟪τ_{ℓb} a, τ_{mb} τ_{-ℓb} b⟫` at every integer
`m ≥ 1`. -/
theorem mesh_interpolation (a b : F) (ℓ : ℕ) (ha : (⇑D.U')^[ℓ] (R a) ∈ V)
    (hb : (⇑D.U')^[ℓ] b ∈ V) :
    DifferentiableOn ℂ (fun z => ⟪((OSVec.mk _ ha : OSVec R V) : Completion (OSVec R V)),
        D.Sc z ((OSVec.mk _ hb : OSVec R V) : Completion (OSVec R V))⟫) {z | 0 < z.re} ∧
    (∀ z : ℂ, 0 < z.re → ‖⟪((OSVec.mk _ ha : OSVec R V) : Completion (OSVec R V)),
        D.Sc z ((OSVec.mk _ hb : OSVec R V) : Completion (OSVec R V))⟫‖ ≤ ‖a‖ * ‖b‖) ∧
    (∀ m : ℕ, 0 < m → ⟪((OSVec.mk _ ha : OSVec R V) : Completion (OSVec R V)),
        D.Sc m ((OSVec.mk _ hb : OSVec R V) : Completion (OSVec R V))⟫ =
      ⟪(⇑D.U)^[ℓ] a, (⇑D.U)^[m] ((⇑D.U')^[ℓ] b)⟫) := by
  refine ⟨D.differentiableOn_inner_Sc _ _, fun z hz => ?_, fun m hm => ?_⟩
  · refine (D.norm_inner_Sc_le _ _ hz).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
    · rw [Completion.norm_coe]
      refine (norm_le _).trans (le_of_eq ?_)
      change ‖(⇑D.U')^[ℓ] (R a)‖ = ‖a‖
      exact (LinearIsometry.norm_map R _).symm.trans (by
        rw [refl_iterate_U', hF.out.1, norm_iterate_U])
    · rw [Completion.norm_coe]
      refine (norm_le _).trans (le_of_eq ?_)
      change ‖(⇑D.U')^[ℓ] b‖ = ‖b‖
      exact D.norm_iterate_U' ℓ b
  · rw [D.Sc_natCast m hm]; exact D.inner_S_pow_mk a b ℓ m ha hb

end StepData

end StatMech.Ising.Scaling.TransferStep
