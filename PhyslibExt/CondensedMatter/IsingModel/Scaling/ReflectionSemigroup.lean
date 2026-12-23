/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Reflection-Positive Semigroup and Slab Operators

This file proves, in abstract form, the operator facts of Z. Qiu, *Universal rotational invariance
of three-dimensional spin models* (arXiv:2612.26587), Section `sec:rp`, subsection "Reflection
space and bounded insertions", including Lemma `lem:slab`.

Qiu forms the reflection Hilbert space `𝓗` "by quotient and completion for `(A, B) = 𝔼[(Θ Ā) B]`",
and shows that "translations `P(t)` into the positive half-space give a strongly continuous
self-adjoint contraction semigroup. Indeed on local variables the shifts are symmetric and
`‖P(t)v‖² ≤ ‖v‖ ‖P(2t)v‖`. Iteration and the ordinary `L²` bound give contraction, including on
null vectors." For a slab observable `B` with `‖B‖_∞ ≤ 1` the map `C ↦ B τ_l C` has a formal
adjoint, "thus `‖DC‖² ≤ ‖[C]‖ ‖D*DC‖` … every iterated word has ordinary `L²` norm at most
`‖C‖₂`. Repeating the argument for `D*D` and its successive squares proves contraction on the
quotient."

Here the local variables are an arbitrary complex pre-inner-product space `E` (a
`SeminormedAddCommGroup` with `InnerProductSpace ℂ E`: the reflection form, possibly degenerate),
and the "ordinary `L²` bound" is the hypothesis that every power of the operator keeps a vector in
a bounded set. The reflection space is `UniformSpace.Completion E` (Mathlib's completion of a
seminormed space is separated, so it is the quotient-and-completion).

Main results:
* `norm_pow_two_pow_mul_le`: for a symmetric `T`,
  `‖T x‖^(2^k) · ‖x‖ ≤ ‖x‖^(2^k) · ‖T^(2^k) x‖` (the iterated Cauchy–Schwarz step);
* `norm_apply_le_of_isSymmetric_of_bounded`: a symmetric `T` all of whose powers keep `x` bounded
  satisfies `‖T x‖ ≤ ‖x‖` (Qiu's contraction argument, including on null vectors);
* `norm_apply_le_of_adjoint_of_bounded`: the slab version, with a formal adjoint `D'` and bounded
  words `(D' D)^n x` (Lemma `lem:slab`, norm bound);
* `extend`, `norm_extend_le`, `isSelfAdjoint_extend`, `extend_mul`: contractions on `E` extend to
  contractions on the reflection space, keeping symmetry and composition (slab concatenation);
* `RPSemigroup.*`: for shifts `P : ℝ≥0 → Module.End ℂ E` that are symmetric, form a semigroup, are
  bounded on each vector, and are strongly right-continuous at `0` on `E`, the extensions
  `Q t` form a strongly continuous semigroup of self-adjoint, positive contractions on the
  reflection space (`norm_Q_le`, `isSelfAdjoint_Q`, `Q_add`, `Q_zero`, `nonneg_Q`,
  `continuous_Q_apply`).

The probabilistic hypotheses (symmetry of the shifts by invariance of the law, the `L²` bound by
stationarity and `‖[A]‖ ≤ ‖A‖₂`) are inputs here; the holomorphic extension `P(z)`, `Re z > 0`,
is not part of this file.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.ReflectionSemigroup

open Filter Topology UniformSpace
open scoped NNReal

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-! ## Iterated Cauchy–Schwarz -/

/-- A linear map is symmetric for the (possibly degenerate) reflection form. -/
def IsSymm (T : Module.End ℂ E) : Prop := ∀ x y : E, ⟪T x, y⟫ = ⟪x, T y⟫

theorem IsSymm.pow {T : Module.End ℂ E} (hT : IsSymm T) (n : ℕ) : IsSymm (T ^ n) := by
  induction n with
  | zero => intro x y; simp
  | succ n ih =>
    intro x y
    rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, hT, ← mul_apply_eq_comp,
      ← mul_apply_eq_comp, ← pow_succ, ← pow_succ']

theorem IsSymm.mul_self {T : Module.End ℂ E} (hT : IsSymm T) : IsSymm (T * T) := by
  simpa [pow_two] using hT.pow 2

/-- `‖T^m x‖² ≤ ‖x‖ ‖T^(2m) x‖` for a symmetric `T` (Qiu: `‖P(t)v‖² ≤ ‖v‖ ‖P(2t)v‖`). -/
theorem norm_pow_apply_sq_le {T : Module.End ℂ E} (hT : IsSymm T) (m : ℕ) (x : E) :
    ‖(T ^ m) x‖ ^ 2 ≤ ‖x‖ * ‖(T ^ (2 * m)) x‖ := by
  have h1 : ‖(T ^ m) x‖ ^ 2 = (⟪x, (T ^ (2 * m)) x⟫).re := by
    rw [two_mul, pow_add, mul_apply_eq_comp, ← hT.pow m, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  rw [h1]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

/-- The iterated Cauchy–Schwarz step: `‖T x‖^(2^k) · ‖x‖ ≤ ‖x‖^(2^k) · ‖T^(2^k) x‖`. -/
theorem norm_pow_two_pow_mul_le {T : Module.End ℂ E} (hT : IsSymm T) (x : E) (k : ℕ) :
    ‖T x‖ ^ (2 ^ k) * ‖x‖ ≤ ‖x‖ ^ (2 ^ k) * ‖(T ^ (2 ^ k)) x‖ := by
  induction k with
  | zero => simp [mul_comm]
  | succ k ih =>
    set a := ‖T x‖
    set b := ‖x‖
    set n := 2 ^ k
    rcases (norm_nonneg x).eq_or_lt with hb | hb
    · have hb0 : b = 0 := hb.symm
      rw [hb0]; simp
    have hn : 2 ^ (k + 1) = 2 * n := by rw [pow_succ, mul_comm]
    have hc := norm_pow_apply_sq_le hT n x
    rw [← hn] at hc
    have ha : 0 ≤ a ^ n * b := by positivity
    -- square the induction hypothesis
    have hsq : (a ^ n * b) ^ 2 ≤ (b ^ n * ‖(T ^ n) x‖) ^ 2 := pow_le_pow_left₀ ha ih 2
    have key : a ^ (2 ^ (k + 1)) * b * b ≤ b ^ (2 ^ (k + 1)) * ‖(T ^ (2 ^ (k + 1))) x‖ * b := by
      calc a ^ (2 ^ (k + 1)) * b * b = (a ^ n * b) ^ 2 := by rw [hn]; ring
        _ ≤ (b ^ n * ‖(T ^ n) x‖) ^ 2 := hsq
        _ = b ^ (2 * n) * ‖(T ^ n) x‖ ^ 2 := by ring
        _ ≤ b ^ (2 * n) * (b * ‖(T ^ (2 ^ (k + 1))) x‖) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
        _ = b ^ (2 ^ (k + 1)) * ‖(T ^ (2 ^ (k + 1))) x‖ * b := by rw [hn]; ring
    exact le_of_mul_le_mul_right key hb

/-- **Contraction from bounded orbits** (Qiu, Section `sec:rp`): a symmetric operator whose powers
keep `x` in a bounded set does not increase the reflection seminorm of `x`. This includes null
vectors (`‖x‖ = 0`). -/
theorem norm_apply_le_of_isSymm_of_bounded {T : Module.End ℂ E} (hT : IsSymm T) (x : E) {C : ℝ}
    (hC : ∀ n : ℕ, ‖(T ^ n) x‖ ≤ C) : ‖T x‖ ≤ ‖x‖ := by
  rcases (norm_nonneg x).eq_or_lt with hb | hb
  · -- null vector: `‖T x‖² ≤ ‖x‖ ‖T² x‖ = 0`
    have h := norm_pow_apply_sq_le hT 1 x
    rw [← hb, zero_mul, pow_one] at h
    rw [← hb]
    nlinarith [norm_nonneg (T x)]
  by_contra hlt'
  have hlt := not_le.1 hlt'
  set a := ‖T x‖
  set b := ‖x‖
  set r := a / b
  have hr : 1 < r := (one_lt_div hb).2 hlt
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨k, hk⟩ := exists_nat_gt (C / b / (r - 1))
  have hbern : 1 + (k : ℝ) * (r - 1) ≤ r ^ k := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith) k
    rwa [add_sub_cancel] at h
  have hpow : r ^ k ≤ r ^ (2 ^ k) :=
    pow_le_pow_right₀ hr.le (Nat.lt_two_pow_self).le
  have hstep := norm_pow_two_pow_mul_le hT x k
  -- `r^(2^k) ≤ C / b`
  have hrC : r ^ (2 ^ k) ≤ C / b := by
    have : r ^ (2 ^ k) * b ^ (2 ^ k) * b ≤ b ^ (2 ^ k) * C := by
      calc r ^ (2 ^ k) * b ^ (2 ^ k) * b = a ^ (2 ^ k) * b := by
            rw [← mul_pow, div_mul_cancel₀ _ hb.ne']
        _ ≤ b ^ (2 ^ k) * ‖(T ^ (2 ^ k)) x‖ := hstep
        _ ≤ b ^ (2 ^ k) * C := mul_le_mul_of_nonneg_left (hC _) (by positivity)
    rw [le_div_iff₀ hb]
    have hbk : 0 < b ^ (2 ^ k) := by positivity
    nlinarith
  have : (k : ℝ) * (r - 1) > C / b := by
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < r - 1)).1 hk
    linarith
  linarith

/-- **The slab bound** (Qiu, Lemma `lem:slab`): an operator `D` with a formal adjoint `D'` for the
reflection form, whose words `(D' D)^n` keep `x` bounded, does not increase the reflection seminorm
of `x`. -/
theorem norm_apply_le_of_adjoint_of_bounded {D D' : Module.End ℂ E}
    (hD : ∀ x y : E, ⟪D x, y⟫ = ⟪x, D' y⟫) (x : E) {C : ℝ}
    (hC : ∀ n : ℕ, ‖((D' * D) ^ n) x‖ ≤ C) : ‖D x‖ ≤ ‖x‖ := by
  have hD' : ∀ x y : E, ⟪D' x, y⟫ = ⟪x, D y⟫ := fun x y => by
    rw [← inner_conj_symm, ← hD, inner_conj_symm]
  have hsym : IsSymm (D' * D) := fun x y => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hD', hD]
  have h1 := norm_apply_le_of_isSymm_of_bounded hsym x hC
  have h2 : ‖D x‖ ^ 2 ≤ ‖x‖ * ‖(D' * D) x‖ := by
    have : ‖D x‖ ^ 2 = (⟪x, (D' * D) x⟫).re := by
      rw [mul_apply_eq_comp, ← hD, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      rfl
    rw [this]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h3 : ‖D x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg x, norm_nonneg (D x)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

/-! ## Extension to the reflection space -/

/-- A contraction of the reflection seminorm on `E`, extended to the reflection space
`Completion E` (quotient and completion). -/
noncomputable def extend (T : Module.End ℂ E) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) :
    Completion E →L[ℂ] Completion E :=
  (T.mkContinuous 1 (fun x => by simpa using hT x)).completion

@[simp]
theorem extend_coe (T : Module.End ℂ E) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (x : E) :
    extend T hT x = (T x : Completion E) := by
  simp [extend]

theorem norm_extend_le (T : Module.End ℂ E) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) : ‖extend T hT‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
  induction y using Completion.induction_on with
  | hp =>
    exact isClosed_le (continuous_norm.comp (extend T hT).continuous)
      (continuous_const.mul continuous_norm)
  | ih x => simpa [Completion.norm_coe] using hT x

theorem norm_extend_apply_le (T : Module.End ℂ E) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (y : Completion E) :
    ‖extend T hT y‖ ≤ ‖y‖ := by
  simpa using (extend T hT).le_of_opNorm_le (norm_extend_le T hT) y

/-- A symmetric contraction extends to a self-adjoint operator on the reflection space. -/
theorem isSelfAdjoint_extend {T : Module.End ℂ E} (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (hs : IsSymm T) :
    IsSelfAdjoint (extend T hT) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro y z
  induction y, z using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq
      (Completion.continuous_inner.comp (((extend T hT).continuous.comp continuous_fst).prodMk
        continuous_snd))
      (Completion.continuous_inner.comp (continuous_fst.prodMk
        ((extend T hT).continuous.comp continuous_snd)))
  | ih x y =>
    simp only [ContinuousLinearMap.coe_coe, extend_coe, Completion.inner_coe]
    exact hs x y

/-- Extension respects composition (concatenation of slabs and gaps). -/
theorem extend_mul {S T : Module.End ℂ E} (hS : ∀ x, ‖S x‖ ≤ ‖x‖) (hT : ∀ x, ‖T x‖ ≤ ‖x‖)
    (hST : ∀ x, ‖(S * T) x‖ ≤ ‖x‖) :
    extend (S * T) hST = extend S hS * extend T hT := by
  ext y
  induction y using Completion.induction_on with
  | hp =>
    exact isClosed_eq (extend (S * T) hST).continuous (extend S hS * extend T hT).continuous
  | ih x => simp [mul_apply_eq_comp]

theorem extend_one (h1 : ∀ x : E, ‖(1 : Module.End ℂ E) x‖ ≤ ‖x‖) :
    extend (1 : Module.End ℂ E) h1 = 1 := by
  ext y
  induction y using Completion.induction_on with
  | hp =>
    exact isClosed_eq (extend (1 : Module.End ℂ E) h1).continuous continuous_id
  | ih x => simp

/-! ## The reflection-positive semigroup -/

/-- Shifts into the positive half-space on the local variables: symmetric for the reflection form,
a semigroup, with bounded orbits (the ordinary `L²` bound) and strongly right-continuous at `0`. -/
structure RPSemigroup (E : Type*) [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] where
  /-- The shift by `t ≥ 0` in the normal direction. -/
  P : ℝ≥0 → Module.End ℂ E
  symm : ∀ t, IsSymm (P t)
  zero : P 0 = 1
  add : ∀ s t, P (s + t) = P s * P t
  bounded : ∀ x : E, ∃ C, ∀ t, ‖P t x‖ ≤ C
  tendsto : ∀ x : E, Tendsto (fun t => P t x) (𝓝 0) (𝓝 x)

namespace RPSemigroup

variable (S : RPSemigroup E)

theorem pow_eq (t : ℝ≥0) (n : ℕ) : S.P t ^ n = S.P (n * t) := by
  induction n with
  | zero => simp [S.zero]
  | succ n ih => rw [pow_succ, ih, ← S.add]; push_cast; ring_nf

/-- Contraction on the local variables, including null vectors. -/
theorem norm_P_apply_le (t : ℝ≥0) (x : E) : ‖S.P t x‖ ≤ ‖x‖ := by
  obtain ⟨C, hC⟩ := S.bounded x
  exact norm_apply_le_of_isSymm_of_bounded (S.symm t) x (C := C)
    (fun n => by rw [S.pow_eq]; exact hC _)

/-- The semigroup on the reflection space. -/
noncomputable def Q (t : ℝ≥0) : Completion E →L[ℂ] Completion E :=
  extend (S.P t) (S.norm_P_apply_le t)

@[simp]
theorem Q_coe (t : ℝ≥0) (x : E) : S.Q t x = (S.P t x : Completion E) := extend_coe _ _ _

theorem norm_Q_le (t : ℝ≥0) : ‖S.Q t‖ ≤ 1 := norm_extend_le _ _

theorem norm_Q_apply_le (t : ℝ≥0) (y : Completion E) : ‖S.Q t y‖ ≤ ‖y‖ :=
  norm_extend_apply_le _ _ y

theorem isSelfAdjoint_Q (t : ℝ≥0) : IsSelfAdjoint (S.Q t) :=
  isSelfAdjoint_extend _ (S.symm t)

theorem Q_add (s t : ℝ≥0) : S.Q (s + t) = S.Q s * S.Q t := by
  unfold Q
  simp_rw [S.add s t]
  exact extend_mul _ _ _

theorem Q_zero : S.Q 0 = 1 := by
  unfold Q
  simp_rw [S.zero]
  exact extend_one _

/-- Each `Q t` is a positive operator: `Q t = Q (t/2)† Q (t/2)`. -/
theorem isPositive_Q (t : ℝ≥0) : (S.Q t).IsPositive := by
  have h : S.Q t = ContinuousLinearMap.adjoint (S.Q (t / 2)) ∘L S.Q (t / 2) := by
    rw [(S.isSelfAdjoint_Q (t / 2)).adjoint_eq, ← ContinuousLinearMap.mul_def, ← S.Q_add,
      add_halves]
  rw [h]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

/-- Strong right-continuity at `0` on the whole reflection space. -/
theorem tendsto_Q_zero (y : Completion E) : Tendsto (fun t => S.Q t y) (𝓝 0) (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨x, hx⟩ := Completion.denseRange_coe.exists_dist_lt y (by positivity : 0 < ε / 3)
  have hP := Metric.tendsto_nhds.1 (S.tendsto x) (ε / 3) (by positivity)
  filter_upwards [hP] with t ht
  have h1 : dist (S.Q t y) (S.Q t x) ≤ dist y x := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact S.norm_Q_apply_le t _
  have h2 : dist (S.Q t (x : Completion E)) (x : Completion E) < ε / 3 := by
    rw [S.Q_coe, Completion.dist_eq]; exact ht
  calc dist (S.Q t y) y ≤ dist (S.Q t y) (S.Q t x) + dist (S.Q t (x : Completion E)) x +
        dist (x : Completion E) y := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [dist_comm (x : Completion E) y]; linarith
    _ = ε := by ring

/-- **Strong continuity** of the reflection-positive semigroup on `[0, ∞)`. -/
theorem continuous_Q_apply (y : Completion E) : Continuous (fun t => S.Q t y) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set g : ℝ≥0 → ℝ := fun s => dist (S.Q s y) y
  have hg : Tendsto g (𝓝 0) (𝓝 0) := by
    have := (S.tendsto_Q_zero y)
    simpa [g] using (tendsto_iff_dist_tendsto_zero.1 this)
  have h1 : Tendsto (fun t : ℝ≥0 => t - t₀) (𝓝 t₀) (𝓝 0) := by
    have := (by fun_prop : Continuous fun t : ℝ≥0 => t - t₀).tendsto t₀
    simpa using this
  have h2 : Tendsto (fun t : ℝ≥0 => t₀ - t) (𝓝 t₀) (𝓝 0) := by
    have := (by fun_prop : Continuous fun t : ℝ≥0 => t₀ - t).tendsto t₀
    simpa using this
  have hb : ∀ t, dist (S.Q t y) (S.Q t₀ y) ≤ g (t - t₀) + g (t₀ - t) := by
    intro t
    rcases le_total t₀ t with h | h
    · have ht : t = t₀ + (t - t₀) := (add_tsub_cancel_of_le h).symm
      have hz : t₀ - t = 0 := tsub_eq_zero_of_le h
      have : dist (S.Q t y) (S.Q t₀ y) ≤ g (t - t₀) := by
        rw [ht, S.Q_add, mul_apply_eq_comp, dist_eq_norm, ← map_sub,
          add_tsub_cancel_left]
        exact (S.norm_Q_apply_le _ _).trans (by rw [← dist_eq_norm])
      have h0 : 0 ≤ g (t₀ - t) := dist_nonneg
      linarith
    · have ht : t₀ = t + (t₀ - t) := (add_tsub_cancel_of_le h).symm
      have hz : t - t₀ = 0 := tsub_eq_zero_of_le h
      have : dist (S.Q t y) (S.Q t₀ y) ≤ g (t₀ - t) := by
        rw [dist_comm, ht, S.Q_add, mul_apply_eq_comp, dist_eq_norm, ← map_sub,
          add_tsub_cancel_left]
        exact (S.norm_Q_apply_le _ _).trans (by rw [← dist_eq_norm])
      have h0 : 0 ≤ g (t - t₀) := dist_nonneg
      linarith
  have hlim : Tendsto (fun t => g (t - t₀) + g (t₀ - t)) (𝓝 t₀) (𝓝 0) := by
    simpa using (hg.comp h1).add (hg.comp h2)
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) hb hlim)

end RPSemigroup

/-! ## Slab operators on the reflection space -/

/-- **Slab operators** (Qiu, Lemma `lem:slab`): an insertion `D` with a formal adjoint `D'` for the
reflection form and bounded words `(D' D)^n x` extends to a contraction of the reflection space. -/
noncomputable def slab (D D' : Module.End ℂ E) (hD : ∀ x y : E, ⟪D x, y⟫ = ⟪x, D' y⟫)
    (hW : ∀ x : E, ∃ C, ∀ n : ℕ, ‖((D' * D) ^ n) x‖ ≤ C) : Completion E →L[ℂ] Completion E :=
  extend D (fun x => by
    obtain ⟨C, hC⟩ := hW x
    exact norm_apply_le_of_adjoint_of_bounded hD x hC)

theorem norm_slab_le (D D' : Module.End ℂ E) (hD : ∀ x y : E, ⟪D x, y⟫ = ⟪x, D' y⟫)
    (hW : ∀ x : E, ∃ C, ∀ n : ℕ, ‖((D' * D) ^ n) x‖ ≤ C) : ‖slab D D' hD hW‖ ≤ 1 :=
  norm_extend_le _ _

@[simp]
theorem slab_coe (D D' : Module.End ℂ E) (hD : ∀ x y : E, ⟪D x, y⟫ = ⟪x, D' y⟫)
    (hW : ∀ x : E, ∃ C, ∀ n : ℕ, ‖((D' * D) ^ n) x‖ ≤ C) (x : E) :
    slab D D' hD hW x = (D x : Completion E) :=
  extend_coe _ _ _

/-- The form of a slab operator on local vectors: `⟪[A], D [C]⟫ = ⟪A, D C⟫` (Qiu: `𝓑([A],
D_l(B)[C]) = 𝔼[(Θ A) B (τ_l C)]` once `⟪·,·⟫` is the reflection form). -/
theorem inner_slab_coe (D D' : Module.End ℂ E) (hD : ∀ x y : E, ⟪D x, y⟫ = ⟪x, D' y⟫)
    (hW : ∀ x : E, ∃ C, ∀ n : ℕ, ‖((D' * D) ^ n) x‖ ≤ C) (a c : E) :
    ⟪(a : Completion E), slab D D' hD hW c⟫ = ⟪a, D c⟫ := by
  simp [Completion.inner_coe]

end StatMech.Ising.Scaling.ReflectionSemigroup
