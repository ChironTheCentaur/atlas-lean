/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OddOrderVectors
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# One Hilbert Space for Every Frame: the Direct Sum over Mirror Classes (rung M4a)

Rung M4a of the operator model for `ShiftOrbitTests.eq_one_of_tests` (Z. Qiu, *Universal
rotational invariance of three-dimensional spin models*, arXiv:2612.26587, `angle.tex`,
`sec:odd`). `eq_one_of_tests` takes ONE transfer operator `S` and ONE family of tangential
shifts `U(y)` for all frames `α ∈ (π/4)ℤ`, but coordinate frames and diagonal frames reflect in
different mirrors (`x_i = 0` against `x_i = x_j`), so their OS spaces differ. Here the operators of
finitely many mirror classes are put on the `ℓ²` direct sum `PiLp 2 E`:

* `diag T`: the diagonal operator of a family `T i : E i →L[ℂ] E i`, `diagHom` the continuous
  star-algebra homomorphism `(∀ i, E i →L E i) →⋆ₐ (PiLp 2 E →L PiLp 2 E)`.
* `cfc_diag`: the continuous functional calculus of a diagonal of normal operators is diagonal
  (`StarAlgHom.map_cfc` and `cfc_map_pi`).
* `diag_spec`: `0 ≤ S`, `‖S‖ ≤ 1`, `Commute S (U y)` and `‖U y w‖ ≤ ‖w‖` pass to the diagonals.
* `inj i`: the isometric inclusion of a summand; `stripVector_inj`: a strip vector of `S i`
  is a strip vector of `diag S`; the derivative law `∂_y U(y) V_j = U(y) V_{j+1}` passes too.
* `sum_inputs`: with a class map `cls : ℝ → ι` (frame `α` to its mirror class), per-class strip
  vectors and derivative laws give every operator-and-vector input of `eq_one_of_tests` on the
  direct sum.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.MirrorSum

open Complex Set
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.OddOrder

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]

/-! ## Diagonal operators -/

/-- The diagonal operator, as a linear map. -/
noncomputable def diagL (T : ∀ i, E i →L[ℂ] E i) : PiLp 2 E →ₗ[ℂ] PiLp 2 E where
  toFun x := WithLp.toLp 2 (fun i => T i (x i))
  map_add' x y := by ext i; simp
  map_smul' r x := by ext i; simp

omit [∀ i, CompleteSpace (E i)] in
theorem norm_diagL_le (T : ∀ i, E i →L[ℂ] E i) (x : PiLp 2 E) : ‖diagL T x‖ ≤ ‖T‖ * ‖x‖ := by
  have h : ‖diagL T x‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : ‖T i (x i)‖ ≤ ‖T‖ * ‖x i‖ :=
      ((T i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm T i) (norm_nonneg _))
    change ‖T i (x i)‖ ^ 2 ≤ _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

/-- **The diagonal operator** `⊕ᵢ T i` on the `ℓ²` direct sum. -/
noncomputable def diag (T : ∀ i, E i →L[ℂ] E i) : PiLp 2 E →L[ℂ] PiLp 2 E :=
  (diagL T).mkContinuous ‖T‖ (norm_diagL_le T)

omit [∀ i, CompleteSpace (E i)] in
@[simp]
theorem diag_apply (T : ∀ i, E i →L[ℂ] E i) (x : PiLp 2 E) (i : ι) : diag T x i = T i (x i) :=
  rfl

omit [∀ i, CompleteSpace (E i)] in
theorem norm_diag_le (T : ∀ i, E i →L[ℂ] E i) : ‖diag T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

theorem adjoint_diag (T : ∀ i, E i →L[ℂ] E i) :
    ContinuousLinearMap.adjoint (diag T) = diag (fun i => ContinuousLinearMap.adjoint (T i)) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  simp only [PiLp.inner_apply, diag_apply, ContinuousLinearMap.adjoint_inner_left]

/-- **The diagonal star-algebra homomorphism.** -/
noncomputable def diagHom : (∀ i, E i →L[ℂ] E i) →⋆ₐ[ℂ] (PiLp 2 E →L[ℂ] PiLp 2 E) where
  toFun := diag
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    ext x i
    simp [Algebra.algebraMap_eq_smul_one]
  map_star' T := by
    change diag (star T) = star (diag T)
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_diag]
    rfl

@[simp]
theorem diagHom_apply (T : ∀ i, E i →L[ℂ] E i) : diagHom T = diag T := rfl

theorem continuous_diagHom : Continuous (diagHom (E := E)) :=
  AddMonoidHomClass.continuous_of_bound (diagHom (E := E)) 1
    (fun T => by simpa using norm_diag_le T)

omit [Fintype ι] in
theorem isStarNormal_pi {T : ∀ i, E i →L[ℂ] E i} (hT : ∀ i, IsStarNormal (T i)) :
    IsStarNormal T :=
  ⟨funext fun i => (hT i).star_comm_self⟩

theorem isStarNormal_diag {T : ∀ i, E i →L[ℂ] E i} (hT : ∀ i, IsStarNormal (T i)) :
    IsStarNormal (diag T) := by
  have h := (isStarNormal_pi hT).star_comm_self
  refine ⟨?_⟩
  change Commute (star (diagHom T)) (diagHom T)
  rw [← map_star]
  exact h.map diagHom

/-- **The functional calculus of a diagonal of normal operators is diagonal.** -/
theorem cfc_diag {f : ℂ → ℂ} (hf : Continuous f) {T : ∀ i, E i →L[ℂ] E i}
    (hT : ∀ i, IsStarNormal (T i)) : cfc f (diag T) = diag (fun i => cfc f (T i)) := by
  have hT' := isStarNormal_pi hT
  have h1 : cfc f T = fun i => cfc f (T i) :=
    cfc_map_pi (S := ℂ) f T hf.continuousOn hT' hT
  have h2 := (diagHom (E := E)).map_cfc f T hf.continuousOn continuous_diagHom hT'
    (isStarNormal_diag hT)
  rw [diagHom_apply, diagHom_apply, h1] at h2
  exact h2.symm

/-- **Positivity, contraction and commutation pass to the diagonals.** -/
theorem diag_spec {S : ∀ i, E i →L[ℂ] E i} {U : ℝ → ∀ i, E i →L[ℂ] E i}
    (h : ∀ i, 0 ≤ S i ∧ ‖S i‖ ≤ 1 ∧ (∀ y, Commute (S i) (U y i)) ∧ ∀ y w, ‖U y i w‖ ≤ ‖w‖) :
    0 ≤ diag S ∧ ‖diag S‖ ≤ 1 ∧ (∀ y, Commute (diag S) (diag (U y))) ∧
      ∀ y w, ‖diag (U y) w‖ ≤ ‖w‖ := by
  refine ⟨?_, ?_, fun y => ?_, fun y w => ?_⟩
  · have h0 : (0 : ∀ i, E i →L[ℂ] E i) ≤ S := fun i => (h i).1
    have := OrderHomClass.mono (diagHom (E := E)) h0
    rw [map_zero] at this
    exact this
  · exact (norm_diag_le S).trans (pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun i => (h i).2.1)
  · have hc : Commute S (U y) := funext fun i => ((h i).2.2.1 y).eq
    have := hc.map (diagHom (E := E))
    simpa using this
  · have hU : ‖U y‖ ≤ 1 := pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun i =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
        rw [one_mul]; exact (h i).2.2.2 y w
    calc ‖diag (U y) w‖ ≤ ‖diag (U y)‖ * ‖w‖ := (diag (U y)).le_opNorm w
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ((norm_diag_le _).trans hU) (norm_nonneg _)
      _ = ‖w‖ := one_mul _

/-! ## The summands -/

variable [DecidableEq ι]

/-- **The inclusion of a summand.** -/
noncomputable def inj (i : ι) : E i →L[ℂ] PiLp 2 E :=
  (PiLp.continuousLinearEquiv 2 ℂ E).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ E i

omit [Fintype ι] [∀ i, CompleteSpace (E i)] in
theorem inj_apply (i : ι) (v : E i) : inj i v = PiLp.single 2 i v := rfl

omit [∀ i, CompleteSpace (E i)] in
@[simp]
theorem norm_inj (i : ι) (v : E i) : ‖inj (E := E) i v‖ = ‖v‖ := by
  rw [inj_apply, PiLp.norm_single]

omit [∀ i, CompleteSpace (E i)] in
theorem diag_inj (T : ∀ i, E i →L[ℂ] E i) (i : ι) (v : E i) :
    diag T (inj i v) = inj i (T i v) := by
  ext j
  rw [diag_apply, inj_apply, inj_apply]
  by_cases hj : j = i
  · subst hj; rw [PiLp.single_eq_same, PiLp.single_eq_same]
  · rw [PiLp.single_eq_of_ne 2 hj, PiLp.single_eq_of_ne 2 hj, map_zero]

theorem cfc_diag_inj {f : ℂ → ℂ} (hf : Continuous f) {T : ∀ i, E i →L[ℂ] E i}
    (hT : ∀ i, IsStarNormal (T i)) (i : ι) (v : E i) :
    cfc f (diag T) (inj i v) = inj i (cfc f (T i) v) := by
  rw [cfc_diag hf hT, diag_inj]

/-- **A strip vector of a summand is a strip vector of the diagonal.** -/
theorem stripVector_inj {S : ∀ i, E i →L[ℂ] E i} (hS : ∀ i, 0 ≤ S i) {i : ι} {a C c : ℝ}
    {V : ℂ → E i} (hV : StripVector (S i) a C c V) :
    StripVector (diag S) a C c (fun z => inj i (V z)) where
  hd := (inj (E := E) i).differentiable.comp_differentiableOn hV.hd
  hcont := (inj (E := E) i).continuous.comp_continuousOn hV.hcont
  hbd z hz := by rw [norm_inj]; exact hV.hbd z hz
  hreal x hx L hL := by
    have hN : ∀ j, IsStarNormal (S j) := fun j => (IsSelfAdjoint.of_nonneg (hS j)).isStarNormal
    rw [cfc_diag_inj (continuous_cut L) hN, norm_inj]
    exact hV.hreal x hx L hL

/-- The zero vector is a strip vector (for the frames outside the chart set). -/
theorem stripVector_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : H →L[ℂ] H) (a : ℝ) {C : ℝ} (hC : 0 ≤ C) (c : ℝ) :
    StripVector S a C c (fun _ => 0) where
  hd := differentiableOn_const 0
  hcont := continuousOn_const
  hbd _ _ := by rw [norm_zero]; exact hC
  hreal _ _ L _ := by rw [map_zero, norm_zero]; positivity

omit [∀ i, CompleteSpace (E i)] in
/-- The derivative law passes to the summand inclusion. -/
theorem hasDerivAt_inj {U : ℝ → ∀ i, E i →L[ℂ] E i} {i : ι} {w w' : E i} {y : ℝ}
    (h : HasDerivAt (fun y => U y i w) (U y i w') y) :
    HasDerivAt (fun y => diag (U y) (inj i w)) (diag (U y) (inj i w')) y := by
  simp_rw [diag_inj]
  exact (((inj (E := E) i).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt y h

omit [∀ i, CompleteSpace (E i)] in
theorem continuous_inj {U : ℝ → ∀ i, E i →L[ℂ] E i} {i : ι} {w : E i}
    (h : Continuous fun y => U y i w) : Continuous fun y => diag (U y) (inj i w) := by
  simp_rw [diag_inj]
  exact (inj (E := E) i).continuous.comp h

/-! ## The inputs of `eq_one_of_tests` on the direct sum -/

/-- **The operator and vector inputs of `eq_one_of_tests` on the direct sum over mirror
classes.** Each frame `α` has a class `cls α`; its vectors `W α j z` live in the summand of that
class and satisfy the strip, derivative and continuity conditions there. Then
`V α j z := inj (cls α) (W α j z)` satisfies them on `PiLp 2 E` for the single pair
`S = diag S`, `U(y) = diag (U y)`, which is a positive contraction commuting with the
contractions `U(y)`.

**Not usable for rotated tests**: `hW` at `j = 1, 2` asks for vectors bounded on the strip, but
the differentiated tests of a rotated tuple grow like `e^{j|Im z|}` (model case:
`WeightedStrip.not_stripVector_cos_smul`, #1243). Use `LawStripRep.exists_vectorInputs_heights`
(#1243). -/
theorem sum_inputs {S : ∀ i, E i →L[ℂ] E i} {U : ℝ → ∀ i, E i →L[ℂ] E i}
    (h : ∀ i, 0 ≤ S i ∧ ‖S i‖ ≤ 1 ∧ (∀ y, Commute (S i) (U y i)) ∧ ∀ y w, ‖U y i w‖ ≤ ‖w‖)
    (cls : ℝ → ι) {W : ∀ α : ℝ, ℕ → ℂ → E (cls α)} {aV CV cV : ℝ}
    (hW : ∀ α, ∀ j ≤ 2, StripVector (S (cls α)) aV CV cV (W α j))
    (hdW : ∀ α, ∀ j < 2, ∀ z y,
      HasDerivAt (fun y => U y (cls α) (W α j z)) (U y (cls α) (W α (j + 1) z)) y)
    (hcW : ∀ α z, Continuous fun y => U y (cls α) (W α 2 z)) :
    (0 ≤ diag S ∧ ‖diag S‖ ≤ 1 ∧ (∀ y, Commute (diag S) (diag (U y))) ∧
      ∀ y w, ‖diag (U y) w‖ ≤ ‖w‖) ∧
    (∀ α, ∀ j ≤ 2, StripVector (diag S) aV CV cV (fun z => inj (cls α) (W α j z))) ∧
    (∀ α, ∀ j < 2, ∀ z y, HasDerivAt (fun y => diag (U y) (inj (cls α) (W α j z)))
      (diag (U y) (inj (cls α) (W α (j + 1) z))) y) ∧
    (∀ α z, Continuous fun y => diag (U y) (inj (cls α) (W α 2 z))) :=
  ⟨diag_spec h, fun α j hj => stripVector_inj (fun i => (h i).1) (hW α j hj),
    fun α j hj z y => hasDerivAt_inj (hdW α j hj z y), fun α z => continuous_inj (hcW α z)⟩

end StatMech.Ising.Scaling.MirrorSum
