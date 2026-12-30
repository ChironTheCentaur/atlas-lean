/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContactRotInv
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumLaw
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Rotation Invariance of the 3D Ising Field in Law

`latticeLaw T n` is the joint law on `ℕ → ℝ` of the smeared critical fields `Φ_n(f_j)`, `j : ℕ`,
at scale `n`. For an orthogonal matrix `O`, let `T'` be the family of rotated tests `f_j ∘ Oᵀ`.

* `tendsto_charFn_rot_sub`: `⟨e^{i Φ_n(f ∘ Oᵀ)}⟩ - ⟨e^{i Φ_n(f)}⟩ → 0` along all scales, for every
  continuous box-supported `f`;
* `tendsto_latticeLaw_rot`: **along every sequence of scales on which the joint law of the fields
  `Φ(f_j)` converges weakly, the joint law of the rotated fields converges to the same law**;
* `isingLaw_rot`: `isingLaw T' = isingLaw T` for every `MomentScales 3`;
* `exists_rotFamily`: the rotated family exists for every `O` and `T`;
* `isingLaw_second_moment_ge`: the limit law is not that of the zero field, for every
  `MomentScales 3`: a test `0 ≤ f` with `f = 1` on `[-2, 2]³` has second moment at least `8`. This
  does not exclude white noise or a random constant field.

Not proved: that the law converges along all scales, or that different sequences of scales have the
same limit law.

The moments determine the law here because the `2m`-th moment of a smeared field is at most
`2 (C m)^m`, uniformly in the scale (`latticeField_moment_le`), which is much smaller than `(2m)!`.

Invariance in law is part of Qiu's theorem (credit: Z. Qiu, arXiv:2612.26587).
-/

@[expose] public section

-- `[MomentScales 3]` is a parameter; a global instance would fix one sequence of scales.
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.Contact

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law
open StatMech.Ising.Scaling.AngularInduction (two_lt_three)

variable {d : ℕ}

/-! ## The Taylor remainder of `e^{ix}` -/

/-- The Taylor polynomial of `exp` with `J` terms. -/
noncomputable def expPoly (J : ℕ) (w : ℂ) : ℂ := ∑ m ∈ Finset.range J, w ^ m / (m.factorial : ℂ)

lemma hasDerivAt_expPoly (J : ℕ) (w : ℂ) : HasDerivAt (expPoly (J + 1)) (expPoly J w) w := by
  induction J with
  | zero =>
    have : expPoly 1 = fun _ => 1 := by funext w; simp [expPoly]
    rw [this]
    simpa [expPoly] using hasDerivAt_const w (1 : ℂ)
  | succ J ih =>
    have h1 : expPoly (J + 1 + 1) =
        fun w => expPoly (J + 1) w + w ^ (J + 1) / ((J + 1).factorial : ℂ) := by
      funext w; exact Finset.sum_range_succ _ _
    have h2 : expPoly (J + 1) w = expPoly J w + w ^ J / (J.factorial : ℂ) :=
      Finset.sum_range_succ _ _
    rw [h1, h2]
    refine ih.add ?_
    have h3 := (hasDerivAt_pow (J + 1) w).div_const ((J + 1).factorial : ℂ)
    refine h3.congr_deriv ?_
    have hJ : (J.factorial : ℂ) ≠ 0 := by exact_mod_cast J.factorial_ne_zero
    have hJ' : ((J : ℂ) + 1) ≠ 0 := by exact_mod_cast J.succ_ne_zero
    rw [Nat.factorial_succ]
    push_cast
    field_simp

lemma norm_exp_sub_expPoly_le_aux {s : ℂ} (hs : ‖s‖ = 1) (hs0 : s.re = 0) (J : ℕ) :
    ∀ x : ℝ, 0 ≤ x → ‖Complex.exp (x * s) - expPoly J (x * s)‖ ≤ x ^ J / (J.factorial : ℝ) := by
  induction J with
  | zero =>
    intro x _
    have : expPoly 0 (x * s) = 0 := by simp [expPoly]
    rw [this, sub_zero, Complex.norm_exp]
    simp [hs0]
  | succ J ih =>
    intro x hx
    have hlin : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (y : ℂ) * s) s y := fun y => by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const s
    have hf : ∀ y : ℝ, HasDerivAt
        (fun y : ℝ => Complex.exp (y * s) - expPoly (J + 1) (y * s))
        ((Complex.exp (y * s) - expPoly J (y * s)) * s) y := fun y => by
      have h1 := (hlin y).cexp
      have h2 := (hasDerivAt_expPoly J ((y : ℂ) * s)).comp y (hlin y)
      exact (h1.sub h2).congr_deriv (by ring)
    have hB : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y ^ (J + 1) / ((J + 1).factorial : ℝ))
        (y ^ J / (J.factorial : ℝ)) y := fun y => by
      refine ((hasDerivAt_pow (J + 1) y).div_const _).congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := x)
      (fun y _ => (hf y).continuousAt.continuousWithinAt) (fun y _ => (hf y).hasDerivWithinAt)
      ?_ hB (fun y hy => ?_) ⟨hx, le_rfl⟩
    · simp [expPoly, Finset.sum_range_succ']
    · rw [norm_mul, hs, mul_one]
      exact ih y hy.1

/-- `|e^{ix} - ∑_{m<J} (ix)^m / m!| ≤ |x|^J / J!`. -/
lemma norm_exp_sub_expPoly_le (J : ℕ) (x : ℝ) :
    ‖Complex.exp (x * Complex.I) - expPoly J (x * Complex.I)‖ ≤ |x| ^ J / (J.factorial : ℝ) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact norm_exp_sub_expPoly_le_aux Complex.norm_I Complex.I_re J x hx
  · have h := norm_exp_sub_expPoly_le_aux (s := -Complex.I) (by simp) (by simp) J (-x)
      (by linarith)
    rw [abs_of_nonpos hx]
    convert h using 4 <;> push_cast <;> ring

/-! ## The moments control the characteristic function, uniformly in the scale -/

/-- The uniform bound of `⟨Φ_n(f)^{2m}⟩ / (2m)!`. -/
noncomputable def tailBound (d A : ℕ) (M : ℝ) (m : ℕ) : ℝ :=
  2 * ((16 * ((4 * (2 * A) + 2 : ℕ) : ℝ) ^ d * ((2 * A + 1 : ℕ) : ℝ) ^ d * M ^ 2) ^ m /
    (m.factorial : ℝ))

lemma tendsto_tailBound (d A : ℕ) (M : ℝ) : Tendsto (tailBound d A M) atTop (𝓝 0) := by
  have := (FloorSemiring.tendsto_pow_div_factorial_atTop
    (16 * ((4 * (2 * A) + 2 : ℕ) : ℝ) ^ d * ((2 * A + 1 : ℕ) : ℝ) ^ d * M ^ 2)).const_mul 2
  rwa [mul_zero] at this

lemma integral_abs_pow_div_le (hd : 2 < d) (A : ℕ) {n : ℕ} (hn : 2 ≤ n) {f : (Fin d → ℝ) → ℝ}
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, |latticeField d A n f ω| ^ (2 * m) / ((2 * m).factorial : ℝ) ∂(critFree d) ≤
      tailBound d A M m := by
  have hp : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have h := latticeField_moment_le hd A hn hM hp
  simp only [Real.rpow_natCast] at h
  set C : ℝ := ((4 * (2 * A) + 2 : ℕ) : ℝ) ^ d
  set D : ℝ := ((2 * A + 1 : ℕ) : ℝ) ^ d
  have hC : 0 ≤ C := by positivity
  have hD : 0 ≤ D := by positivity
  have e : (Real.sqrt (8 * C * D * ((2 * m : ℕ) : ℝ)) * M) ^ (2 * m) =
      (16 * C * D * M ^ 2) ^ m * (m : ℝ) ^ m := by
    rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity), ← mul_pow]
    congr 1; push_cast; ring
  rw [e] at h
  rw [integral_div, div_le_iff₀ (by positivity)]
  refine h.trans ?_
  have hfac : (m.factorial : ℝ) * (m : ℝ) ^ m ≤ ((2 * m).factorial : ℝ) := by
    have h1 : m.factorial * (m + 1) ^ m ≤ (m + m).factorial := Nat.factorial_mul_pow_le_factorial
    rw [two_mul]
    refine le_trans ?_ (by exact_mod_cast h1 : (m.factorial : ℝ) * ((m : ℝ) + 1) ^ m ≤ _)
    gcongr; linarith
  have hm0 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  unfold tailBound
  have hK : 0 ≤ (16 * C * D * M ^ 2) ^ m := by positivity
  rw [mul_assoc 2, div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [le_div_iff₀ hm0]
  nlinarith [mul_le_mul_of_nonneg_left hfac hK]

/-- The characteristic function of the smeared field, `⟨e^{i Φ_n(f)}⟩`. -/
noncomputable def charFn (d A n : ℕ) (f : (Fin d → ℝ) → ℝ) : ℂ :=
  ∫ ω, Complex.exp (latticeField d A n f ω * Complex.I) ∂(critFree d)

lemma integrable_cont {F : ConfigSpace (Site d) → ℂ} (hF : Continuous F) :
    Integrable F (critFree d) :=
  (BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩).integrable _

lemma continuous_fieldC (A n : ℕ) (f : (Fin d → ℝ) → ℝ) :
    Continuous fun ω => (latticeField d A n f ω : ℂ) * Complex.I :=
  (Complex.continuous_ofReal.comp (continuous_latticeField A n f)).mul continuous_const

lemma norm_charFn_sub_le (hd : 2 < d) (A : ℕ) {n : ℕ} (hn : 2 ≤ n) {f : (Fin d → ℝ) → ℝ}
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) {m : ℕ} (hm : 1 ≤ m) :
    ‖charFn d A n f - ∑ k ∈ Finset.range (2 * m), Complex.I ^ k / (k.factorial : ℂ) *
      ((fieldMoment d n k (fun _ => A) fun _ => f : ℝ) : ℂ)‖ ≤ tailBound d A M m := by
  have hc := continuous_fieldC (d := d) A n f
  have hpoly : ∫ ω, expPoly (2 * m) (latticeField d A n f ω * Complex.I) ∂(critFree d) =
      ∑ k ∈ Finset.range (2 * m), Complex.I ^ k / (k.factorial : ℂ) *
        ((fieldMoment d n k (fun _ => A) fun _ => f : ℝ) : ℂ) := by
    simp only [expPoly]
    rw [integral_finsetSum (Finset.range (2 * m)) (f := fun k ω =>
      ((latticeField d A n f ω : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))
      fun k _ => integrable_cont ((hc.pow k).div_const _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fieldMoment, ← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  have hce : Continuous fun ω => Complex.exp (latticeField d A n f ω * Complex.I) :=
    Complex.continuous_exp.comp hc
  have hcp : Continuous fun ω => expPoly (2 * m) (latticeField d A n f ω * Complex.I) :=
    continuous_finsetSum _ fun k _ => (hc.pow k).div_const _
  rw [← hpoly, charFn, ← integral_sub (integrable_cont hce) (integrable_cont hcp)]
  refine (norm_integral_le_of_norm_le (g := fun ω => |latticeField d A n f ω| ^ (2 * m) /
    ((2 * m).factorial : ℝ)) (integrable_of_continuous
      (((continuous_latticeField A n f).abs.pow _).div_const _))
    (Eventually.of_forall fun ω => norm_exp_sub_expPoly_le _ _)).trans ?_
  exact integral_abs_pow_div_le hd A hn hM hm

/-- **Asymptotically equal moments give asymptotically equal characteristic functions.** -/
theorem tendsto_charFn_sub (hd : 2 < d) {A A' : ℕ} {f f' : (Fin d → ℝ) → ℝ} {M M' : ℝ}
    (hM : ∀ y, |f y| ≤ M) (hM' : ∀ y, |f' y| ≤ M') {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop atTop)
    (hmom : ∀ k, Tendsto (fun n => fieldMoment d (b n) k (fun _ => A') (fun _ => f') -
      fieldMoment d (a n) k (fun _ => A) fun _ => f) atTop (𝓝 0)) :
    Tendsto (fun n => charFn d A' (b n) f' - charFn d A (a n) f) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop']
  intro ε hε
  have ht := (tendsto_tailBound d A M).add (tendsto_tailBound d A' M')
  rw [add_zero] at ht
  obtain ⟨m, hm1, hm⟩ := ((eventually_ge_atTop 1).and
    (ht.eventually_lt_const (half_pos hε))).exists
  have hsum : Tendsto (fun n => ∑ k ∈ Finset.range (2 * m), Complex.I ^ k / (k.factorial : ℂ) *
      (((fieldMoment d (b n) k (fun _ => A') (fun _ => f') -
        fieldMoment d (a n) k (fun _ => A) fun _ => f : ℝ)) : ℂ)) atTop (𝓝 0) := by
    have : (0 : ℂ) = ∑ k ∈ Finset.range (2 * m), Complex.I ^ k / (k.factorial : ℂ) *
        ((0 : ℝ) : ℂ) := by simp
    rw [this]
    exact tendsto_finsetSum _ fun k _ =>
      ((Complex.continuous_ofReal.tendsto 0).comp (hmom k)).const_mul _
  have hsum' := (tendsto_zero_iff_norm_tendsto_zero.mp hsum).eventually_lt_const (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((ha.eventually_ge_atTop 2).and ((hb.eventually_ge_atTop 2).and hsum'))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN n hn.le
  rw [dist_zero_right, norm_norm]
  have e1 := norm_charFn_sub_le hd A h1 hM hm1
  have e2 := norm_charFn_sub_le hd A' h2 hM' hm1
  set S := ∑ k ∈ Finset.range (2 * m), Complex.I ^ k / (k.factorial : ℂ) *
      ((fieldMoment d (a n) k (fun _ => A) fun _ => f : ℝ) : ℂ)
  set S' := ∑ k ∈ Finset.range (2 * m), Complex.I ^ k / (k.factorial : ℂ) *
      ((fieldMoment d (b n) k (fun _ => A') fun _ => f' : ℝ) : ℂ)
  have e3 : ∑ k ∈ Finset.range (2 * m), Complex.I ^ k / (k.factorial : ℂ) *
      (((fieldMoment d (b n) k (fun _ => A') (fun _ => f') -
        fieldMoment d (a n) k (fun _ => A) fun _ => f : ℝ)) : ℂ) = S' - S := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  rw [e3] at h3
  have e4 : charFn d A' (b n) f' - charFn d A (a n) f =
      (charFn d A' (b n) f' - S') + (S' - S) - (charFn d A (a n) f - S) := by ring
  rw [e4]
  calc _ ≤ ‖charFn d A' (b n) f' - S'‖ + ‖S' - S‖ + ‖charFn d A (a n) f - S‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by linarith

lemma exists_abs_le {A : ℝ} {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) (hs : SupportedIn A f) :
    ∃ M, ∀ y, |f y| ≤ M :=
  hf.bounded_above_of_compact_support (hasCompactSupport_of_supportedIn hs)

/-- **The characteristic function of the smeared critical 3D Ising field is asymptotically rotation
invariant**, along all scales. -/
theorem tendsto_charFn_rot_sub {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : IsOrth O) {A A' : ℕ}
    {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) (hs : SupportedIn (A : ℝ) f)
    (hs' : SupportedIn (A' : ℝ) fun z => f (O.transpose.mulVec z)) :
    Tendsto (fun n => charFn 3 A' n (fun z => f (O.transpose.mulVec z)) - charFn 3 A n f) atTop
      (𝓝 0) := by
  obtain ⟨M, hM⟩ := exists_abs_le hf hs
  exact tendsto_charFn_sub two_lt_three hM (fun y => hM _) tendsto_id tendsto_id fun k =>
    tendsto_fieldMoment_rot_sub_all hO (fun _ => hf) (fun _ => hs) fun _ => hs'

/-! ## Joint laws -/

/-- The linear combination `∑_{j ∈ I} c_j f_j` of the tests. -/
noncomputable def combo (T : TestFamily d) (I : Finset ℕ) (c : ℕ → ℝ) (y : Fin d → ℝ) : ℝ :=
  ∑ j ∈ I, c j * T.f j y

/-- A box radius containing the boxes of the tests in `I`. -/
def comboBox (T : TestFamily d) (I : Finset ℕ) : ℕ := (∑ j ∈ I, T.A j) + 1

lemma le_comboBox (T : TestFamily d) {I : Finset ℕ} {j : ℕ} (hj : j ∈ I) :
    T.A j ≤ comboBox T I :=
  (Finset.single_le_sum (f := T.A) (fun _ _ => Nat.zero_le _) hj).trans (Nat.le_succ _)

lemma continuous_combo (T : TestFamily d) (I : Finset ℕ) (c : ℕ → ℝ) : Continuous (combo T I c) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (T.cont j)

lemma supportedIn_combo {T : TestFamily d} (hs : ∀ j, SupportedIn (T.A j : ℝ) (T.f j))
    (I : Finset ℕ) (c : ℕ → ℝ) : SupportedIn (comboBox T I : ℝ) (combo T I c) := fun y hy i => by
  obtain ⟨j, hj, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  exact (hs j y (right_ne_zero_of_mul hj0) i).trans (by exact_mod_cast le_comboBox T hj)

lemma latticeField_combo {T : TestFamily d} (hs : ∀ j, SupportedIn (T.A j : ℝ) (T.f j))
    (I : Finset ℕ) (c : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : ConfigSpace (Site d)) :
    latticeField d (comboBox T I) n (combo T I c) ω = ∑ j ∈ I, c j * latticeVec T n ω j := by
  have key : ∀ (B : ℕ) (J : Finset ℕ), latticeField d B n (combo T J c) ω =
      ∑ j ∈ J, c j * latticeField d B n (T.f j) ω := fun B J => by
    classical
    induction J using Finset.induction_on with
    | empty =>
      have : combo T ∅ c = (0 : ℝ) • T.f 0 := by funext y; simp [combo]
      rw [this, latticeField_smul]; simp
    | insert a J ha ih =>
      have : combo T (insert a J) c = c a • T.f a + combo T J c := by
        funext y; simp [combo, Finset.sum_insert ha]
      rw [this, latticeField_add, latticeField_smul, ih, Finset.sum_insert ha]
  rw [key]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [latticeVec, latticeField_eq_of_le (le_comboBox T hj) hn (hs j)]

/-- The bounded continuous function `x ↦ exp(i ∑_{j ∈ I} c_j x_j)`. -/
noncomputable def expFun (I : Finset ℕ) (c : ℕ → ℝ) : (ℕ → ℝ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Complex.exp (((∑ j ∈ I, c j * x j : ℝ) : ℂ) * Complex.I))
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))).mul
        continuous_const)) 1 fun _ => (Complex.norm_exp_ofReal_mul_I _).le

lemma expFun_apply (I : Finset ℕ) (c : ℕ → ℝ) (x : ℕ → ℝ) :
    expFun I c x = Complex.exp (((∑ j ∈ I, c j * x j : ℝ) : ℂ) * Complex.I) := rfl

lemma integral_expFun_latticeLaw {T : TestFamily d}
    (hs : ∀ j, SupportedIn (T.A j : ℝ) (T.f j)) (I : Finset ℕ) (c : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, expFun I c x ∂(latticeLaw T n : Measure (ℕ → ℝ)) =
      charFn d (comboBox T I) n (combo T I c) := by
  rw [latticeLaw_toMeasure, integral_map (measurable_latticeVec T n).aemeasurable
    (expFun I c).continuous.aestronglyMeasurable, charFn]
  exact integral_congr_ae (Eventually.of_forall fun ω => by
    beta_reduce
    rw [expFun_apply, latticeField_combo hs I c hn])

/-- Probability measures on `ℕ → ℝ` are determined by the integrals of `expFun`. -/
theorem eq_of_expFun {μ ν : ProbabilityMeasure (ℕ → ℝ)}
    (h : ∀ I c, ∫ x, expFun I c x ∂(μ : Measure (ℕ → ℝ)) =
      ∫ x, expFun I c x ∂(ν : Measure (ℕ → ℝ))) : μ = ν := by
  classical
  refine Subtype.ext ?_
  let P : (I : Finset ℕ) → Measure (∀ _ : I, ℝ) := fun I =>
    (ν : Measure (ℕ → ℝ)).map (I.restrict (π := fun _ : ℕ => ℝ))
  have hmeas : ∀ I : Finset ℕ, Measurable (I.restrict (π := fun _ : ℕ => ℝ)) := fun I =>
    Finset.measurable_restrict I
  have hfin : ∀ (ρ : ProbabilityMeasure (ℕ → ℝ)) (I : Finset ℕ), IsFiniteMeasure
      ((ρ : Measure (ℕ → ℝ)).map (I.restrict (π := fun _ : ℕ => ℝ))) := fun ρ I =>
    Measure.isFiniteMeasure_map _ _
  have hP : ∀ I, IsFiniteMeasure (P I) := hfin ν
  refine IsProjectiveLimit.unique (P := P) (fun I => ?_) fun I => rfl
  have := hfin μ I
  have := hP I
  change (μ : Measure (ℕ → ℝ)).map (I.restrict (π := fun _ : ℕ => ℝ)) = P I
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have e : ∀ v : I → ℝ, L v = ∑ j ∈ I, (if hj : j ∈ I then L (Pi.single ⟨j, hj⟩ 1) else 0) *
      (if hj : j ∈ I then v ⟨j, hj⟩ else 0) := fun v => by
    rw [← Finset.sum_attach]
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (Pi.single j (v j) : I → ℝ) = v j • Pi.single j 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
    simp
  have key : ∀ ρ : ProbabilityMeasure (ℕ → ℝ),
      charFunDual ((ρ : Measure (ℕ → ℝ)).map (I.restrict (π := fun _ : ℕ => ℝ))) L =
        ∫ x, expFun I (fun j => if hj : j ∈ I then L (Pi.single ⟨j, hj⟩ 1) else 0) x
          ∂(ρ : Measure (ℕ → ℝ)) := fun ρ => by
    have hcL : Continuous fun v : I → ℝ => Complex.exp (L v * Complex.I) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul
        continuous_const)
    rw [charFunDual_apply, integral_map (hmeas I).aemeasurable hcL.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [expFun_apply]
    rw [e]
    congr 3
    exact Finset.sum_congr rfl fun j hj => by simp [hj]
  exact (key μ).trans ((h _ _).trans (key ν).symm)

/-- **Limits of the lattice laws agree** as soon as the characteristic functions of the linear
combinations of the tests do so asymptotically. -/
theorem limit_law_eq {T T' : TestFamily d} (hs : ∀ j, SupportedIn (T.A j : ℝ) (T.f j))
    (hs' : ∀ j, SupportedIn (T'.A j : ℝ) (T'.f j)) {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop atTop) {μ μ' : ProbabilityMeasure (ℕ → ℝ)}
    (hμ : Tendsto (fun n => latticeLaw T (a n)) atTop (𝓝 μ))
    (hμ' : Tendsto (fun n => latticeLaw T' (b n)) atTop (𝓝 μ'))
    (h : ∀ I c, Tendsto (fun n => charFn d (comboBox T' I) (b n) (combo T' I c) -
      charFn d (comboBox T I) (a n) (combo T I c)) atTop (𝓝 0)) : μ' = μ := by
  refine eq_of_expFun fun I c => sub_eq_zero.mp (tendsto_nhds_unique ?_ (h I c))
  have t := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ (expFun I c)
  have t' := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ' (expFun I c)
  refine (t'.sub t).congr' ?_
  filter_upwards [ha.eventually_ge_atTop 1, hb.eventually_ge_atTop 1] with n h1 h2
  rw [integral_expFun_latticeLaw hs I c h1, integral_expFun_latticeLaw hs' I c h2]

/-- Inside every sequence of scales the lattice laws have a weakly convergent subsequence. -/
theorem exists_subseq_latticeLaw (hd : 2 < d) (T : TestFamily d) {a : ℕ → ℕ}
    (ha : Tendsto a atTop atTop) :
    ∃ μ : ProbabilityMeasure (ℕ → ℝ), ∃ θ : ℕ → ℕ, StrictMono θ ∧
      Tendsto (fun n => latticeLaw T (a (θ n))) atTop (𝓝 μ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha.eventually_ge_atTop 2)
  set x : ℕ → ProbabilityMeasure (ℕ → ℝ) := fun m => latticeLaw T (a (m + N))
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ)) | μ ∈ Set.range x} := by
    refine isTight_latticeLaw T hd ?_
    rintro μ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨a (m + N), hN _ (Nat.le_add_left _ _), rfl⟩
  obtain ⟨μ, -, ψ, hψ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    (x := x) fun m => subset_closure ⟨m, rfl⟩
  exact ⟨μ, fun n => ψ n + N, fun _ _ h => Nat.add_lt_add_right (hψ h) N, hlim⟩

section Rotation

variable {O : Matrix (Fin 3) (Fin 3) ℝ} {T T' : TestFamily 3}

lemma combo_rot (hT : ∀ j, T'.f j = fun z => T.f j (O.transpose.mulVec z)) (I : Finset ℕ)
    (c : ℕ → ℝ) : combo T' I c = fun z => combo T I c (O.transpose.mulVec z) := by
  funext z; simp only [combo, hT]

/-- **Rotation invariance in law of the critical 3D Ising field, along every sequence of scales.**
Let `O` be orthogonal, `T` a countable family of continuous box-supported tests, and `T'` the family
of rotated tests. If the joint law of the smeared fields of `T` converges weakly to `μ` along
`φ → ∞`, then so does the joint law of the smeared fields of `T'`. The supports are arbitrary. -/
theorem tendsto_latticeLaw_rot (hO : IsOrth O)
    (hT : ∀ j, T'.f j = fun z => T.f j (O.transpose.mulVec z))
    (hs : ∀ j, SupportedIn (T.A j : ℝ) (T.f j)) (hs' : ∀ j, SupportedIn (T'.A j : ℝ) (T'.f j))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure (ℕ → ℝ)}
    (hμ : Tendsto (fun n => latticeLaw T (φ n)) atTop (𝓝 μ)) :
    Tendsto (fun n => latticeLaw T' (φ n)) atTop (𝓝 μ) := by
  refine tendsto_of_subseq_tendsto fun ψ hψ => ?_
  obtain ⟨μ', θ, hθ, hμ'⟩ := exists_subseq_latticeLaw two_lt_three T' (hφ.comp hψ)
  have hlim : Tendsto (fun n => φ (ψ (θ n))) atTop atTop :=
    (hφ.comp hψ).comp hθ.tendsto_atTop
  have e : μ' = μ := limit_law_eq hs hs' hlim hlim
    (hμ.comp (hψ.comp hθ.tendsto_atTop)) hμ' fun I c => by
      have h' := supportedIn_combo hs' I c
      rw [combo_rot hT] at h' ⊢
      exact (tendsto_charFn_rot_sub hO (continuous_combo T I c) (supportedIn_combo hs I c) h').comp
        hlim
  exact ⟨θ, e ▸ hμ'⟩

/-- **The limit law of the critical 3D Ising field is rotation invariant**, for every sequence of
scales along which the moments converge. -/
theorem isingLaw_rot [MomentScales 3] (hO : IsOrth O)
    (hT : ∀ j, T'.f j = fun z => T.f j (O.transpose.mulVec z))
    (hs : ∀ j, SupportedIn (T.A j : ℝ) (T.f j)) (hs' : ∀ j, SupportedIn (T'.A j : ℝ) (T'.f j)) :
    isingLaw T' two_lt_three = isingLaw T two_lt_three := by
  have ha := tendsto_lawSubseq_atTop T two_lt_three
  have hb := tendsto_lawSubseq_atTop T' two_lt_three
  refine limit_law_eq hs hs' ha hb (tendsto_lawSubseq T two_lt_three)
    (tendsto_lawSubseq T' two_lt_three) fun I c => ?_
  have hc := continuous_combo T I c
  have h1 := supportedIn_combo hs I c
  have h2 := supportedIn_combo hs' I c
  rw [combo_rot hT] at h2 ⊢
  obtain ⟨M, hM⟩ := exists_abs_le hc h1
  refine tendsto_charFn_sub two_lt_three hM (fun y => hM _) ha hb fun k => ?_
  have hA : 1 ≤ comboBox T I := Nat.le_add_left _ _
  have hA' : 1 ≤ comboBox T' I := Nat.le_add_left _ _
  have hidx : ∀ S : TestFamily 3,
      Tendsto (fun n => lawIndex S two_lt_three n + 2) atTop atTop := fun S =>
    (tendsto_add_atTop_nat 2).comp (strictMono_lawIndex S two_lt_three).tendsto_atTop
  have t1 := (tendsto_isingMoment two_lt_three (k := k) (fun _ => hc) fun _ => hA).comp (hidx T)
  have t2 := (tendsto_isingMoment two_lt_three (k := k) (f := fun _ z =>
    combo T I c (O.transpose.mulVec z)) (fun _ => hc.comp (Continuous.matrix_mulVec
      continuous_const continuous_id)) fun _ => hA').comp (hidx T')
  have t := t2.sub t1
  rw [isingMoment_rot_all hO (fun _ => hA) (fun _ => hA') (fun _ => hc) (fun _ => h1)
    fun _ => h2, sub_self] at t
  exact t

/-- The rotated tests form a test family with supports in its boxes. -/
theorem exists_rotFamily (hO : IsOrth O) (T : TestFamily 3)
    (hs : ∀ j, SupportedIn (T.A j : ℝ) (T.f j)) :
    ∃ T' : TestFamily 3, (∀ j, T'.f j = fun z => T.f j (O.transpose.mulVec z)) ∧
      ∀ j, SupportedIn (T'.A j : ℝ) (T'.f j) := by
  have h : ∀ j, ∃ B : ℕ, 1 ≤ B ∧
      SupportedIn (B : ℝ) fun z => T.f j (O.transpose.mulVec z) := fun j => by
    obtain ⟨B, hB1, hB⟩ := exists_supportedIn (ι := Unit)
      (f := fun _ z => T.f j (O.transpose.mulVec z)) fun _ =>
        (hasCompactSupport_of_supportedIn (hs j)).comp_homeomorph (rotHomeo hO)
    exact ⟨B, hB1, hB ()⟩
  choose B hB1 hB using h
  exact ⟨⟨B, fun j z => T.f j (O.transpose.mulVec z), hB1, fun j =>
    (T.cont j).comp (Continuous.matrix_mulVec continuous_const continuous_id), fun j =>
      (T.bdd j).imp fun _ hM _ => hM _⟩, fun _ => rfl, hB⟩

/-- **The limit field is not the zero field**, for every `MomentScales 3`: no growth condition on
the scales. -/
theorem isingLaw_second_moment_ge [MomentScales 3] (T : TestFamily 3) {j : ℕ} (hA : 2 ≤ T.A j)
    (h0 : ∀ y, 0 ≤ T.f j y) (h1 : ∀ y, (∀ i, |y i| ≤ 2) → T.f j y = 1) :
    8 ≤ ∫ x, x j ^ 2 ∂(isingLaw T two_lt_three : Measure (ℕ → ℝ)) := by
  have h := integral_prod_eval T two_lt_three (k := 2) fun _ => j
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  refine le_trans (by norm_num) (limit_second_moment_ge two_lt_three
    (tendsto_isingSubseq two_lt_three) hA h0 h1
    (tendsto_isingMoment two_lt_three (fun _ => T.cont j) fun _ => T.one_le j))

end Rotation

end StatMech.Ising.Scaling.Contact
