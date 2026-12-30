/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth box tensors: Fourier decay and injectivity from finite-mode coercivity

This module passes from finite-mode coercivity estimates for a (weighted) geodesic X-ray transform
on a box `[0, 2π]³` to injectivity on `C⁴` tensors.

* `fourierCoeff3D`: the real Fourier coefficients `(a_m, b_m)` on `[0, 2π]³`, indexed by the
  lexicographic half-lattice `m = 0 ∨ m >_lex 0`.
* `fourier_coeff_decay_of_C4_3D`: for `f ∈ C⁴` that is `2π`-periodic, or compactly supported in
  `(0, 2π)³`, integration by parts gives
  `|a_m|, |b_m| ≤ C (1 + |m_r| + |m₁| + |m₂|)⁻⁴`, and the cubic partial sums satisfy
  `‖f - S_N f‖_{L^∞(box)} ≤ C / N`.
* `smooth_tensor_box_injectivity_from_multimode_coercivity_3D`: a tensor `h ∈ C_c⁴((0, 2π)³)` in
  the kernel of the transform vanishes, given finite-mode coercivity at every truncation level `N`
  and an `L^∞` operator bound.
* `smooth_tensor_box_injectivity_gaussian_family_3D`: the same for the weights
  `c₀ / (√(λ² + ξ_r²) (1 + κ ξ_t / λ)^{5/2})` modelled on a Gaussian-localised normal
  operator, with an
  arbitrary `N`-dependent choice `λ_N ≥ 1`.

## Scope

The coercivity estimate is a *hypothesis* (`hcoer`): this module does not prove it for any geodesic
transform. It is asked for a family of parameters `λ_N`, one for each truncation level, since
finite-mode coercivity thresholds in general grow with the frequencies involved; a statement with
one fixed parameter for all `N` would ask for more than such estimates provide.
`evalOracle_injective` checks that the hypotheses are jointly satisfiable, on an evaluation
operator (not an X-ray transform).

**Gauge.** By the conclusion, `T` has no nonzero kernel element in `C_c⁴((0, 2π)³)`. The hypotheses
are therefore unsatisfiable for the ray transform of full symmetric 2-tensors, whose kernel contains
the potential tensors `d^s v`, and of 1-forms, whose kernel contains `dφ`. The index set `ι` and the
transform `T` must be scalar or gauge-reduced, for example the tangential components in a normal
gauge.

**Not claimed.** This is a standalone density lemma. It is not fed by the finite-mode coercivity
estimates for curved metrics in `MathlibExt.Analysis.Scattering`, and it does not turn travel-time
data into injectivity:

* `hker` asks for `T N h = 0` for one fixed tensor `h`. Vanishing ray data gives instead that the
  conjugated transform with parameter `λ` vanishes on `exp (λ Φ) h`, a tensor that depends on `λ`.
  For large `λ` this tensor varies on the scale `1 / λ`, so its Fourier tail beyond
  level `N` need not be small when `λ_N` grows with `N`.
* `hbd` asks that `T N f` depend only on the values of `f` on the box.
* `hcoer` asks for coercivity on one fixed box for all `N`, with constants independent of `N` in the
  Gaussian form below.

The decay and convergence statements are classical; see L. Grafakos, *Classical Fourier Analysis*,
3rd ed., Graduate Texts in Mathematics 249, Springer, 2014, Chapter 3. The Gaussian-localised normal
operator goes back to G. Uhlmann and A. Vasy, *The inverse problem for the local geodesic ray
transform*, Invent. Math. 205 (2016), 83–120. Mathlib's
`UnitAddTorus.hasSum_mFourier_series_apply_of_summable` gives the inversion.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real Pointwise

noncomputable section

namespace MathlibExt.Analysis.Scattering.SmoothBoxFourierDensityCoercivity3D

/-! ## Modes, phases and the box -/

/-- Lattice modes `(m_r, m₁, m₂)`. -/
abbrev Mode := ℤ × ℤ × ℤ

/-- The coordinates of a mode, as a function on `Fin 3`. -/
def modeVec (m : Mode) : Fin 3 → ℤ := ![m.1, m.2.1, m.2.2]

/-- The phase `m · y = m_r y₀ + m₁ y₁ + m₂ y₂`. -/
def phase (m : Mode) (y : Fin 3 → ℝ) : ℝ := ∑ j, (modeVec m j : ℝ) * y j

/-- The closed box `[0, 2π]³`. -/
def box3D : Set (Fin 3 → ℝ) := Icc 0 (fun _ => 2 * π)

/-- `f` is `2π`-periodic in each of the three coordinates. -/
def Periodic3D {F : Type*} (f : (Fin 3 → ℝ) → F) : Prop :=
  ∀ (j : Fin 3) (y : Fin 3 → ℝ), f (y + Pi.single j (2 * π)) = f y

/-- The frequency size `|m_r| + |m₁| + |m₂|`. -/
def modeSize (m : Mode) : ℝ := |(m.1 : ℝ)| + |(m.2.1 : ℝ)| + |(m.2.2 : ℝ)|

lemma isCompact_box3D : IsCompact box3D := isCompact_Icc

lemma measurableSet_box3D : MeasurableSet box3D := measurableSet_Icc

lemma volume_box3D : volume.real box3D = (2 * π) ^ 3 := by
  have h : (0 : Fin 3 → ℝ) ≤ fun _ => 2 * π := fun _ => by simp [pi_pos.le]
  rw [box3D, Measure.real, Real.volume_Icc_pi_toReal h]
  simp

lemma phase_contDiff (m : Mode) {n : WithTop ℕ∞} : ContDiff ℝ n (phase m) := by
  unfold phase; fun_prop

lemma phase_continuous (m : Mode) : Continuous (phase m) := by
  unfold phase; fun_prop

lemma phase_neg (m : Mode) (y : Fin 3 → ℝ) : phase (-m) y = -phase m y := by
  simp [phase, modeVec, Fin.sum_univ_three]; ring

lemma phase_add_single (m : Mode) (j : Fin 3) (y : Fin 3 → ℝ) (t : ℝ) :
    phase m (y + Pi.single j t) = phase m y + modeVec m j * t := by
  simp only [phase, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single j] <;> simp +contextual

/-! ## Integration by parts on the periodic box -/

/-- Partial derivative in the `j`-th coordinate. -/
def pd (j : Fin 3) (g : (Fin 3 → ℝ) → ℂ) : (Fin 3 → ℝ) → ℂ :=
  fun y => fderiv ℝ g y (Pi.single j 1)

lemma Periodic3D.pd {g : (Fin 3 → ℝ) → ℂ} (hp : Periodic3D g) (j : Fin 3) :
    Periodic3D (pd j g) := by
  intro i y
  have h : (fun z => g (z + Pi.single i (2 * π))) = g := funext (hp i)
  unfold SmoothBoxFourierDensityCoercivity3D.pd
  rw [← fderiv_comp_add_right, h]

lemma contDiff_pd {g : (Fin 3 → ℝ) → ℂ} {n : ℕ} (hg : ContDiff ℝ (n + 1 : ℕ) g) (j : Fin 3) :
    ContDiff ℝ n (pd j g) := by
  unfold pd
  exact (hg.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

/-- The integral of a partial derivative of a periodic `C¹` function over the box vanishes. -/
theorem integral_pd_eq_zero {u : (Fin 3 → ℝ) → ℂ} (hu : ContDiff ℝ 1 u) (hp : Periodic3D u)
    (j : Fin 3) : ∫ y in box3D, pd j u y = 0 := by
  have hle : (0 : Fin 3 → ℝ) ≤ fun _ => 2 * π := fun _ => by simp [pi_pos.le]
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hc : Continuous (pd j u) :=
    (contDiff_pd (n := 0) (by simpa using hu) j).continuous
  have hsum : ∀ x : Fin 3 → ℝ,
      (∑ i, (if i = j then fderiv ℝ u x else 0 : (Fin 3 → ℝ) →L[ℝ] ℂ) (Pi.single i 1))
        = pd j u x := by
    intro x
    rw [Finset.sum_eq_single j]
    · simp [pd]
    · intro i _ hi; simp [hi]
    · simp
  have key := integral_divergence_of_hasFDerivAt_off_countable' (n := 2) (E := ℂ)
    (0 : Fin 3 → ℝ) (fun _ => 2 * π) hle
    (fun i x => if i = j then u x else 0) (fun i x => if i = j then fderiv ℝ u x else 0)
    ∅ countable_empty
    (fun i => by
      by_cases h : i = j
      · simpa [h] using hu.continuous.continuousOn
      · simp only [h, ite_false]; exact continuousOn_const)
    (fun x _ i => by
      by_cases h : i = j
      · simpa [h] using (hd x).hasFDerivAt
      · simp only [h, ite_false]; exact hasFDerivAt_const (0 : ℂ) x)
    (by
      simp_rw [hsum]
      exact hc.continuousOn.integrableOn_compact isCompact_Icc)
  simp_rw [hsum] at key
  rw [box3D, key]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    rw [sub_eq_zero]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    have : (Fin.insertNth i (2 * π) x : Fin 3 → ℝ)
        = Fin.insertNth i ((0 : Fin 3 → ℝ) i) x + Pi.single i (2 * π) := by
      funext k
      refine Fin.succAboveCases i ?_ (fun l => ?_) k
      · simp
      · simp
    simp only [this]
    exact hp i _
  · simp [h]

/-- The character `e^{-i m · y}`. -/
def charNeg (m : Mode) (y : Fin 3 → ℝ) : ℂ := Complex.exp (-(phase m y : ℂ) * Complex.I)

/-- The complex box coefficient `∫_{[0,2π]³} g(y) e^{-i m · y} dy` (not normalised). -/
def boxCoeff (g : (Fin 3 → ℝ) → ℂ) (m : Mode) : ℂ := ∫ y in box3D, g y * charNeg m y

lemma norm_charNeg (m : Mode) (y : Fin 3 → ℝ) : ‖charNeg m y‖ = 1 := by
  rw [charNeg, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

lemma contDiff_charNeg (m : Mode) {n : WithTop ℕ∞} : ContDiff ℝ n (charNeg m) := by
  unfold charNeg
  exact ((Complex.ofRealCLM.contDiff.comp (phase_contDiff m)).neg.mul contDiff_const).cexp

lemma periodic_charNeg (m : Mode) : Periodic3D (charNeg m) := by
  intro j y
  unfold charNeg
  rw [phase_add_single]
  rw [show -((phase m y + (modeVec m j : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I
      = -(phase m y : ℂ) * Complex.I + ((-modeVec m j : ℤ) : ℂ) * (2 * π * Complex.I) by
    push_cast; ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma hasFDerivAt_phase (m : Mode) (y : Fin 3 → ℝ) (j : Fin 3) :
    fderiv ℝ (phase m) y (Pi.single j 1) = modeVec m j := by
  have h : HasFDerivAt (phase m)
      (∑ i, (modeVec m i : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)
      y := by
    unfold phase
    exact HasFDerivAt.fun_sum fun i _ =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).const_mul _
  rw [h.fderiv]
  simp [Pi.single_apply]

lemma pd_charNeg (m : Mode) (j : Fin 3) (y : Fin 3 → ℝ) :
    pd j (charNeg m) y = -(modeVec m j : ℂ) * Complex.I * charNeg m y := by
  have h1 : HasFDerivAt (phase m) (fderiv ℝ (phase m) y) y :=
    ((phase_contDiff m (n := 1)).differentiable (by norm_num) y).hasFDerivAt
  have h2 := (((Complex.ofRealCLM.hasFDerivAt (x := phase m y)).comp y h1).neg.mul_const
    Complex.I).cexp
  have h3 : fderiv ℝ (charNeg m) y = _ := HasFDerivAt.fderiv h2
  rw [pd, h3]
  simp [hasFDerivAt_phase, charNeg]
  ring

lemma continuous_charNeg (m : Mode) : Continuous (charNeg m) :=
  (contDiff_charNeg m (n := 0)).continuous

/-- One integration by parts: `∫ (∂_j g) e^{-i m·y} = i m_j ∫ g e^{-i m·y}`. -/
theorem boxCoeff_pd {g : (Fin 3 → ℝ) → ℂ} (hg : ContDiff ℝ 1 g) (hp : Periodic3D g)
    (j : Fin 3) (m : Mode) :
    boxCoeff (pd j g) m = (modeVec m j : ℂ) * Complex.I * boxCoeff g m := by
  have h0 := integral_pd_eq_zero (u := fun y => g y * charNeg m y)
    (hg.mul (contDiff_charNeg m)) (fun i y => by simp only [hp i y, periodic_charNeg m i y]) j
  have hgd := hg.differentiable (by norm_num)
  have hcd := (contDiff_charNeg m (n := 1)).differentiable (by norm_num)
  have hprod : ∀ y, pd j (fun y => g y * charNeg m y) y
      = pd j g y * charNeg m y - (modeVec m j : ℂ) * Complex.I * (g y * charNeg m y) := by
    intro y
    have := pd_charNeg m j y
    unfold pd at this ⊢
    rw [fderiv_fun_mul (hgd y) (hcd y)]
    simp only [_root_.add_apply, _root_.smul_apply, this, smul_eq_mul]
    ring
  simp_rw [hprod] at h0
  have hcg : Continuous (pd j g) := (contDiff_pd (n := 0) (by simpa using hg) j).continuous
  rw [integral_sub, integral_const_mul, sub_eq_zero] at h0
  · exact h0
  · exact (hcg.mul (continuous_charNeg m)).continuousOn.integrableOn_compact isCompact_box3D
  · exact (continuous_const.mul (hg.continuous.mul
      (continuous_charNeg m))).continuousOn.integrableOn_compact isCompact_box3D

/-- Four integrations by parts in the same coordinate. -/
theorem boxCoeff_pd_four {g : (Fin 3 → ℝ) → ℂ} (hg : ContDiff ℝ 4 g) (hp : Periodic3D g)
    (j : Fin 3) (m : Mode) :
    boxCoeff (pd j (pd j (pd j (pd j g)))) m = (modeVec m j : ℂ) ^ 4 * boxCoeff g m := by
  have h1 : ContDiff ℝ 3 (pd j g) := contDiff_pd (n := 3) (by exact_mod_cast hg) j
  have h2 : ContDiff ℝ 2 (pd j (pd j g)) := contDiff_pd (n := 2) (by exact_mod_cast h1) j
  have h3 : ContDiff ℝ 1 (pd j (pd j (pd j g))) := contDiff_pd (n := 1) (by exact_mod_cast h2) j
  rw [boxCoeff_pd h3 (((hp.pd j).pd j).pd j),
    boxCoeff_pd (h2.of_le (by norm_num)) ((hp.pd j).pd j),
    boxCoeff_pd (h1.of_le (by norm_num)) (hp.pd j), boxCoeff_pd (hg.of_le (by norm_num)) hp]
  linear_combination (modeVec m j : ℂ) ^ 4 * boxCoeff g m * (Complex.I ^ 2 - 1) * Complex.I_sq

lemma norm_boxCoeff_le {g : (Fin 3 → ℝ) → ℂ} {K : ℝ} (hK : ∀ y ∈ box3D, ‖g y‖ ≤ K) (m : Mode) :
    ‖boxCoeff g m‖ ≤ K * (2 * π) ^ 3 := by
  rw [← volume_box3D]
  refine norm_setIntegral_le_of_norm_le_const isCompact_box3D.measure_lt_top fun y hy => ?_
  rw [norm_mul, norm_charNeg, mul_one]
  exact hK y hy

lemma exists_box_bound {g : (Fin 3 → ℝ) → ℂ} (hg : Continuous g) :
    ∃ K, 0 ≤ K ∧ ∀ y ∈ box3D, ‖g y‖ ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_box3D.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨max K 0, le_max_right _ _, fun y hy => (hK y hy).trans (le_max_left _ _)⟩

/-- Quartic decay of the complex box coefficients of a periodic `C⁴` function. -/
theorem exists_boxCoeff_decay {g : (Fin 3 → ℝ) → ℂ} (hg : ContDiff ℝ 4 g) (hp : Periodic3D g) :
    ∃ C, 0 ≤ C ∧ ∀ m, ‖boxCoeff g m‖ ≤ C / (1 + modeSize m) ^ 4 := by
  obtain ⟨K₀, hK₀, h₀⟩ := exists_box_bound hg.continuous
  have hc4 : ∀ j, Continuous (pd j (pd j (pd j (pd j g)))) := fun j => by
    have h1 : ContDiff ℝ 3 (pd j g) := contDiff_pd (n := 3) (by exact_mod_cast hg) j
    have h2 : ContDiff ℝ 2 (pd j (pd j g)) := contDiff_pd (n := 2) (by exact_mod_cast h1) j
    have h3 : ContDiff ℝ 1 (pd j (pd j (pd j g))) :=
      contDiff_pd (n := 1) (by exact_mod_cast h2) j
    exact (contDiff_pd (n := 0) (by simpa using h3) j).continuous
  choose K hK hKb using fun j => exists_box_bound (hc4 j)
  set L := K₀ + ∑ j, K j with hL
  have hKL : ∀ j, K j ≤ L := fun j =>
    (Finset.single_le_sum (fun i _ => hK i) (Finset.mem_univ j)).trans (by linarith)
  have hL0 : 0 ≤ L := add_nonneg hK₀ (Finset.sum_nonneg fun i _ => hK i)
  have hV : (0 : ℝ) < (2 * π) ^ 3 := by positivity
  refine ⟨256 * (L * (2 * π) ^ 3), by positivity, fun m => ?_⟩
  have hj : ∀ j, |(modeVec m j : ℝ)| ^ 4 * ‖boxCoeff g m‖ ≤ L * (2 * π) ^ 3 := by
    intro j
    have h := norm_boxCoeff_le (hKb j) m
    rw [boxCoeff_pd_four hg hp, norm_mul, norm_pow, Complex.norm_intCast] at h
    exact h.trans (by gcongr; exact hKL j)
  have hz : ‖boxCoeff g m‖ ≤ L * (2 * π) ^ 3 := (norm_boxCoeff_le h₀ m).trans (by
    gcongr; exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hK i))
  have hs0 : 0 ≤ modeSize m := by unfold modeSize; positivity
  rw [le_div_iff₀ (by positivity)]
  obtain ⟨j, hjm⟩ : ∃ j, modeSize m ≤ 3 * |(modeVec m j : ℝ)| := by
    by_contra hcon
    push Not at hcon
    have h0 := hcon 0
    have h1 := hcon 1
    have h2 := hcon 2
    simp only [modeVec, modeSize, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2
    linarith
  rcases le_or_gt 1 |(modeVec m j : ℝ)| with h1 | h1
  · calc ‖boxCoeff g m‖ * (1 + modeSize m) ^ 4
        ≤ ‖boxCoeff g m‖ * (4 * |(modeVec m j : ℝ)|) ^ 4 := by gcongr; linarith
      _ = 256 * (|(modeVec m j : ℝ)| ^ 4 * ‖boxCoeff g m‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hj j) (by norm_num)
  · calc ‖boxCoeff g m‖ * (1 + modeSize m) ^ 4
        ≤ ‖boxCoeff g m‖ * 4 ^ 4 := by gcongr; linarith
      _ ≤ (L * (2 * π) ^ 3) * 4 ^ 4 := by gcongr
      _ = _ := by ring

/-! ## The Fourier series of a periodic function on the box -/

/-- `modeVec` as an equivalence. -/
def modeEquiv : Mode ≃ (Fin 3 → ℤ) where
  toFun := modeVec
  invFun n := (n 0, n 1, n 2)
  left_inv _ := rfl
  right_inv n := by funext j; fin_cases j <;> rfl

lemma periodic_zsmul {F : Type*} {g : (Fin 3 → ℝ) → F} (hp : Periodic3D g) (n : Fin 3 → ℤ)
    (y : Fin 3 → ℝ) : g (y + fun j => (n j : ℝ) * (2 * π)) = g y := by
  have h1 : ∀ (j : Fin 3) (k : ℤ) (z : Fin 3 → ℝ),
      g (z + Pi.single j ((k : ℝ) * (2 * π))) = g z := by
    intro j k z
    have hper : Function.Periodic (fun t : ℝ => g (z + Pi.single j t)) (2 * π) := by
      intro t
      simp only [Pi.single_add, ← add_assoc]
      exact hp j _
    simpa using hper.int_mul k 0
  have h2 : (y + fun j => (n j : ℝ) * (2 * π))
      = y + Pi.single 0 ((n 0 : ℝ) * (2 * π)) + Pi.single 1 ((n 1 : ℝ) * (2 * π))
        + Pi.single 2 ((n 2 : ℝ) * (2 * π)) := by
    funext j; fin_cases j <;> simp
  rw [h2, h1, h1, h1]

/-- A continuous periodic function descends to the unit torus. -/
lemma exists_torus_lift {g : (Fin 3 → ℝ) → ℂ} (hg : Continuous g) (hp : Periodic3D g) :
    ∃ F : C(UnitAddTorus (Fin 3), ℂ),
      ∀ x : Fin 3 → ℝ, F (fun i => (x i : UnitAddCircle)) = g ((2 * π) • x) := by
  have hq : IsOpenQuotientMap
      (fun (x : Fin 3 → ℝ) (i : Fin 3) => (x i : UnitAddCircle)) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  let F : UnitAddTorus (Fin 3) → ℂ := fun t => g ((2 * π) • fun i => (t i).out)
  have hF : ∀ x : Fin 3 → ℝ, F (fun i => (x i : UnitAddCircle)) = g ((2 * π) • x) := by
    intro x
    have hx : ∀ i, ∃ n : ℤ, ((x i : UnitAddCircle)).out = x i + n := by
      intro i
      have h : (((x i : UnitAddCircle)).out : UnitAddCircle) = (x i : UnitAddCircle) :=
        QuotientAddGroup.out_eq' _
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h.symm)
      exact ⟨n, by simp only [zsmul_eq_mul, mul_one] at hn; linarith⟩
    choose n hn using hx
    simp only [F, hn]
    refine Eq.trans (congrArg g ?_) (periodic_zsmul hp n ((2 * π) • x))
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  refine ⟨⟨F, hq.isQuotientMap.continuous_iff.2 ?_⟩, hF⟩
  have : F ∘ (fun (x : Fin 3 → ℝ) (i : Fin 3) => (x i : UnitAddCircle))
      = fun x => g ((2 * π) • x) := funext hF
  rw [this]
  exact hg.comp (continuous_const_smul _)

lemma mFourier_coe (n : Fin 3 → ℤ) (x : Fin 3 → ℝ) :
    UnitAddTorus.mFourier n (fun i => (x i : UnitAddCircle))
      = Complex.exp ((∑ j, (n j : ℝ) * ((2 * π) • x) j : ℝ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

lemma mFourierCoeff_lift {g : (Fin 3 → ℝ) → ℂ} {F : C(UnitAddTorus (Fin 3), ℂ)}
    (hF : ∀ x : Fin 3 → ℝ, F (fun i => (x i : UnitAddCircle)) = g ((2 * π) • x)) (m : Mode) :
    UnitAddTorus.mFourierCoeff F (modeVec m) = ((2 * π) ^ 3 : ℝ)⁻¹ • boxCoeff g m := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ 0]
  have hset : ({x : Fin 3 → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin 3 → ℝ) i) ((0 : Fin 3 → ℝ) i + 1)})
      =ᵐ[volume] Icc (0 : Fin 3 → ℝ) (fun _ => 1) := by
    have h := Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 3 => (volume : Measure ℝ))
      (f := (0 : Fin 3 → ℝ)) (g := fun _ => (1 : ℝ))
    rw [← volume_pi] at h
    convert h using 1
    ext x; simp
  rw [setIntegral_congr_set hset]
  have hint : ∀ x : Fin 3 → ℝ,
      UnitAddTorus.mFourier (-modeVec m) (fun i => (x i : UnitAddCircle))
        • F (fun i => (x i : UnitAddCircle))
      = (fun y => g y * charNeg m y) ((2 * π) • x) := by
    intro x
    rw [mFourier_coe, hF, smul_eq_mul, mul_comm]
    simp [charNeg, phase, Finset.sum_neg_distrib]
  simp_rw [hint]
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun y => g y * charNeg m y) _ h2]
  have hs : (2 * π) • Icc (0 : Fin 3 → ℝ) (fun _ => 1) = box3D := by
    rw [box3D]
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ h2.ne']
    simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
    · rw [inv_mul_eq_div, le_div_iff₀ h2, zero_mul]
    · rw [inv_mul_eq_div, div_le_iff₀ h2, one_mul]
  rw [hs]
  simp [boxCoeff]

/-- Pointwise Fourier inversion on `ℝ³` for a continuous periodic function with summable
box coefficients. -/
theorem hasSum_boxCoeff {g : (Fin 3 → ℝ) → ℂ} (hg : Continuous g) (hp : Periodic3D g)
    (hs : Summable (boxCoeff g)) (y : Fin 3 → ℝ) :
    HasSum (fun m => ((2 * π) ^ 3 : ℝ)⁻¹ • (boxCoeff g m * Complex.exp (phase m y * Complex.I)))
      (g y) := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨F, hF⟩ := exists_torus_lift hg hp
  have hsF : Summable (UnitAddTorus.mFourierCoeff F) := by
    rw [← modeEquiv.summable_iff]
    exact (hs.const_smul ((2 * π) ^ 3 : ℝ)⁻¹).congr fun m => (mFourierCoeff_lift hF m).symm
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsF
    (fun i => (((2 * π)⁻¹ • y) i : UnitAddCircle))
  rw [hF, smul_inv_smul₀ h2.ne', ← modeEquiv.hasSum_iff] at h
  refine h.congr_fun fun m => ?_
  change _ = UnitAddTorus.mFourierCoeff F (modeVec m) • UnitAddTorus.mFourier (modeVec m) _
  rw [mFourierCoeff_lift hF, mFourier_coe, smul_inv_smul₀ h2.ne', smul_eq_mul, smul_mul_assoc]
  rfl

/-! ## Lattice sums -/

/-- The cube of modes `|m_r|, |m₁|, |m₂| ≤ N`. -/
def boxModes (N : ℕ) : Finset Mode :=
  Finset.Icc (-(N : ℤ)) N ×ˢ (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N)

/-- The mode `m` is lexicographically positive. -/
def IsPosMode (m : Mode) : Prop :=
  0 < m.1 ∨ (m.1 = 0 ∧ (0 < m.2.1 ∨ (m.2.1 = 0 ∧ 0 < m.2.2)))

instance : DecidablePred IsPosMode := fun m => by unfold IsPosMode; infer_instance

/-- The modes of `boxModes N` on the lexicographic half-lattice, together with `m = 0`. -/
def halfModes (N : ℕ) : Finset Mode := (boxModes N).filter fun m => m = 0 ∨ IsPosMode m

lemma mem_boxModes {N : ℕ} {m : Mode} :
    m ∈ boxModes N ↔ |m.1| ≤ N ∧ |m.2.1| ≤ N ∧ |m.2.2| ≤ N := by
  simp [boxModes, abs_le]

lemma boxModes_mono {M N : ℕ} (h : M ≤ N) : boxModes M ⊆ boxModes N := by
  intro m hm
  rw [mem_boxModes] at hm ⊢
  have h' : (M : ℤ) ≤ N := by exact_mod_cast h
  exact ⟨hm.1.trans h', hm.2.1.trans h', hm.2.2.trans h'⟩

lemma exists_mem_boxModes (m : Mode) : ∃ N, m ∈ boxModes N := by
  refine ⟨(|m.1| + |m.2.1| + |m.2.2|).toNat, ?_⟩
  rw [mem_boxModes]
  have h1 := abs_nonneg m.1
  have h2 := abs_nonneg m.2.1
  have h3 := abs_nonneg m.2.2
  omega

lemma tendsto_boxModes : Tendsto boxModes atTop atTop :=
  tendsto_atTop_finset_of_monotone (fun _ _ h => boxModes_mono h) exists_mem_boxModes

lemma sum_Icc_succ (F : ℤ → ℝ) (M : ℕ) :
    ∑ p ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ), F p
      = ∑ p ∈ Finset.Icc (-(M : ℤ)) M, F p + (F (M + 1) + F (-(M + 1))) := by
  have h : Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ)
      = insert ((M : ℤ) + 1) (insert (-((M : ℤ) + 1)) (Finset.Icc (-(M : ℤ)) M)) := by
    ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
  rw [h, Finset.sum_insert, Finset.sum_insert]
  · ring
  · simp
  · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

/-- `∑_{|p| ≤ M} (K + |p|)⁻² ≤ 3 / K` for `K ≥ 1`. -/
lemma sum_inv_sq_le {K : ℝ} (hK : 1 ≤ K) (M : ℕ) :
    ∑ p ∈ Finset.Icc (-(M : ℤ)) M, 1 / (K + |(p : ℝ)|) ^ 2 ≤ 3 / K := by
  have hK0 : 0 < K := by linarith
  have key : ∑ p ∈ Finset.Icc (-(M : ℤ)) M, 1 / (K + |(p : ℝ)|) ^ 2
      ≤ 1 / K ^ 2 + 2 * (1 / K - 1 / (K + M)) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_Icc_succ]
      have e1 : |(((M : ℤ) + 1 : ℤ) : ℝ)| = (M : ℝ) + 1 := by
        push_cast; exact abs_of_nonneg (by positivity)
      have e2 : |((-((M : ℤ) + 1) : ℤ) : ℝ)| = (M : ℝ) + 1 := by
        push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
      rw [e1, e2]
      have hs : 1 / (K + (M + 1)) ^ 2 ≤ 1 / (K + M) - 1 / (K + (M + 1)) := by
        have hM : 0 < K + (M : ℝ) := by positivity
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      linarith
  have h1 : 1 / K ^ 2 ≤ 1 / K := by
    apply one_div_le_one_div_of_le hK0; nlinarith
  have h2 : 0 ≤ 1 / (K + (M : ℝ)) := by positivity
  have h3 : 3 / K = 1 / K + 2 * (1 / K) := by ring
  rw [h3]; linarith

/-- `∑_{N < |p| ≤ M} (1 + |p|)⁻² ≤ 2 / N`. -/
lemma sum_inv_sq_tail_le {N : ℕ} (hN : 1 ≤ N) (M : ℕ) :
    ∑ p ∈ Finset.Icc (-(M : ℤ)) M, (if (N : ℤ) < |p| then 1 / (1 + |(p : ℝ)|) ^ 2 else (0 : ℝ))
      ≤ 2 / (N : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Finset.Icc (-(M : ℤ)) M,
      (if (N : ℤ) < |p| then 1 / (1 + |(p : ℝ)|) ^ 2 else (0 : ℝ))
      ≤ if N ≤ M then 2 * (1 / (N : ℝ) - 1 / (M + 1)) else 0 := by
    induction M with
    | zero => rw [ite_eq_right (by omega)]; simp [show ¬ ((N : ℤ) < 0) by omega]
    | succ M ih =>
      rw [sum_Icc_succ]
      have e1 : |((M : ℤ) + 1 : ℤ)| = (M : ℤ) + 1 := abs_of_nonneg (by positivity)
      have e2 : |(-((M : ℤ) + 1) : ℤ)| = (M : ℤ) + 1 := by rw [abs_neg, e1]
      have e3 : |(((M : ℤ) + 1 : ℤ) : ℝ)| = (M : ℝ) + 1 := by
        push_cast; exact abs_of_nonneg (by positivity)
      have e4 : |((-((M : ℤ) + 1) : ℤ) : ℝ)| = (M : ℝ) + 1 := by
        push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
      rw [e1, e2, e3, e4]
      have hM0 : (0 : ℝ) ≤ M := by positivity
      have hs : 1 / (1 + ((M : ℝ) + 1)) ^ 2 ≤ 1 / (M + 1) - 1 / (M + 1 + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      by_cases h : N ≤ M
      · rw [ite_eq_left h] at ih
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        push_cast
        linarith
      · rw [ite_eq_right h] at ih
        rw [ite_eq_right (by omega)]
        split_ifs with h2
        · have h3 : (N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) + 1 := by
            have : (N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast h2
            linarith
          have h4 := one_div_le_one_div_of_le hN0 h3
          linarith
        · linarith
  refine key.trans ?_
  split_ifs
  · have : (0 : ℝ) ≤ 1 / (M + 1) := by positivity
    have h3 : 2 / (N : ℝ) = 2 * (1 / N) := by ring
    rw [h3]; linarith
  · positivity

/-- `∑_{|p|, |q| ≤ M} (K + |p| + |q|)⁻⁴ ≤ 9 / K²` for `K ≥ 1`. -/
lemma sum_inv_four_le {K : ℝ} (hK : 1 ≤ K) (M : ℕ) :
    ∑ p ∈ Finset.Icc (-(M : ℤ)) M, ∑ q ∈ Finset.Icc (-(M : ℤ)) M,
      1 / (K + |(p : ℝ)| + |(q : ℝ)|) ^ 4 ≤ 9 / K ^ 2 := by
  have hK0 : 0 < K := by linarith
  calc _ ≤ ∑ p ∈ Finset.Icc (-(M : ℤ)) M, ∑ q ∈ Finset.Icc (-(M : ℤ)) M,
        1 / (K + |(p : ℝ)|) ^ 2 * (1 / (K + |(q : ℝ)|) ^ 2) := by
        gcongr with p _ q _
        have hp := abs_nonneg (p : ℝ)
        have hq := abs_nonneg (q : ℝ)
        have h : (K + |(p : ℝ)|) * (K + |(q : ℝ)|) ≤ (K + |(p : ℝ)| + |(q : ℝ)|) ^ 2 := by
          nlinarith [mul_nonneg hp hq]
        rw [one_div_mul_one_div]
        apply one_div_le_one_div_of_le (by positivity)
        calc _ = ((K + |(p : ℝ)|) * (K + |(q : ℝ)|)) ^ 2 := by ring
          _ ≤ ((K + |(p : ℝ)| + |(q : ℝ)|) ^ 2) ^ 2 := by gcongr
          _ = _ := by ring
    _ = (∑ p ∈ Finset.Icc (-(M : ℤ)) M, 1 / (K + |(p : ℝ)|) ^ 2) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
    _ ≤ (3 / K) ^ 2 := by
        gcongr
        exact sum_inv_sq_le hK M
    _ = 9 / K ^ 2 := by ring

/-- The decay weight `(1 + |m_r| + |m₁| + |m₂|)⁻⁴`. -/
def decayWeight (m : Mode) : ℝ := 1 / (1 + modeSize m) ^ 4

lemma modeSize_nonneg (m : Mode) : 0 ≤ modeSize m := by unfold modeSize; positivity

lemma decayWeight_nonneg (m : Mode) : 0 ≤ decayWeight m := by
  have := modeSize_nonneg m
  unfold decayWeight; positivity

/-- The decay weights are uniformly summable. -/
lemma sum_decayWeight_le (M : ℕ) : ∑ m ∈ boxModes M, decayWeight m ≤ 27 := by
  unfold boxModes decayWeight modeSize
  rw [Finset.sum_product]
  calc _ ≤ ∑ a ∈ Finset.Icc (-(M : ℤ)) M, 9 * (1 / (1 + |(a : ℝ)|) ^ 2) := by
        gcongr with a _
        rw [Finset.sum_product]
        have h := sum_inv_four_le (K := 1 + |(a : ℝ)|) (by linarith [abs_nonneg (a : ℝ)]) M
        simp only [← add_assoc, mul_one_div]
        exact h
    _ ≤ 9 * (3 / 1) := by
        rw [← Finset.mul_sum]; gcongr; exact sum_inv_sq_le le_rfl M
    _ = 27 := by norm_num

lemma summable_decayWeight : Summable decayWeight := by
  refine summable_of_sum_le decayWeight_nonneg (c := 27) fun u => ?_
  obtain ⟨N, hN⟩ := (tendsto_boxModes.eventually (eventually_ge_atTop u)).exists
  exact (Finset.sum_le_sum_of_subset_of_nonneg hN fun m _ _ => decayWeight_nonneg m).trans
    (sum_decayWeight_le N)

/-- The tail of the decay weights outside `boxModes N` is at most `54 / N`. -/
lemma sum_decayWeight_tail_le {N : ℕ} (hN : 1 ≤ N) (M : ℕ) :
    ∑ m ∈ boxModes M \ boxModes N, decayWeight m ≤ 54 / N := by
  set I := Finset.Icc (-(M : ℤ)) M with hI
  have hone : ∀ a : ℤ, (1 : ℝ) ≤ 1 + |(a : ℝ)| := fun a => by linarith [abs_nonneg (a : ℝ)]
  have base : ∑ a ∈ I, (if (N : ℤ) < |a| then
      ∑ p ∈ I, ∑ q ∈ I, 1 / (1 + |(a : ℝ)| + |(p : ℝ)| + |(q : ℝ)|) ^ 4 else (0 : ℝ))
        ≤ 18 / (N : ℝ) := by
    calc _ ≤ ∑ a ∈ I, 9 * (if (N : ℤ) < |a| then 1 / (1 + |(a : ℝ)|) ^ 2 else (0 : ℝ)) := by
          gcongr with a _
          split_ifs
          · rw [mul_one_div]; exact sum_inv_four_le (hone a) M
          · simp
      _ ≤ 9 * (2 / (N : ℝ)) := by
          rw [← Finset.mul_sum]; gcongr; exact sum_inv_sq_tail_le hN M
      _ = 18 / N := by ring
  have hpt : ∀ m ∈ boxModes M \ boxModes N, decayWeight m
      ≤ (if (N : ℤ) < |m.1| then decayWeight m else 0)
        + (if (N : ℤ) < |m.2.1| then decayWeight m else 0)
        + (if (N : ℤ) < |m.2.2| then decayWeight m else 0) := by
    intro m hm
    have h0 := decayWeight_nonneg m
    have hm2 := (Finset.mem_sdiff.1 hm).2
    rw [mem_boxModes] at hm2
    split_ifs <;> first | linarith | (exfalso; apply hm2; refine ⟨?_, ?_, ?_⟩ <;> omega)
  refine (Finset.sum_le_sum hpt).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun m _ _ => by
    have h0 := decayWeight_nonneg m
    split_ifs <;> positivity).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ m ∈ boxModes M, (if (N : ℤ) < |m.1| then decayWeight m else 0) ≤ 18 / (N : ℝ) := by
    refine le_of_eq_of_le ?_ base
    unfold boxModes decayWeight modeSize
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_product]
    split_ifs
    · simp only [add_assoc, hI]
    · simp
  have h2 : ∑ m ∈ boxModes M, (if (N : ℤ) < |m.2.1| then decayWeight m else 0) ≤ 18 / (N : ℝ) := by
    refine le_of_eq_of_le ?_ base
    unfold boxModes decayWeight modeSize
    rw [Finset.sum_product]
    simp only [Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      ring
    · simp
  have h3 : ∑ m ∈ boxModes M, (if (N : ℤ) < |m.2.2| then decayWeight m else 0) ≤ 18 / (N : ℝ) := by
    refine le_of_eq_of_le ?_ base
    unfold boxModes decayWeight modeSize
    rw [Finset.sum_product]
    simp only [Finset.sum_product]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      ring
    · simp
  have h4 : (54 : ℝ) / N = 18 / N + 18 / N + 18 / N := by ring
  rw [h4]; linarith

/-! ## Real Fourier coefficients on the half-lattice -/

/-- The cosine coefficient of `f` on `[0, 2π]³`, normalised so that
`f = ∑_{m = 0 ∨ m >_lex 0} (a_m cos (m · y) + b_m sin (m · y))`. -/
def fourierCoeffA3D (f : (Fin 3 → ℝ) → ℝ) (m : Mode) : ℝ :=
  (if m = 0 then 1 else 2) / (2 * π) ^ 3 * ∫ y in box3D, f y * cos (phase m y)

/-- The sine coefficient of `f` on `[0, 2π]³`. -/
def fourierCoeffB3D (f : (Fin 3 → ℝ) → ℝ) (m : Mode) : ℝ :=
  (if m = 0 then 1 else 2) / (2 * π) ^ 3 * ∫ y in box3D, f y * sin (phase m y)

/-- The pair `(a_m, b_m)` of real Fourier coefficients of `f` on `[0, 2π]³`. -/
def fourierCoeff3D (f : (Fin 3 → ℝ) → ℝ) (m : Mode) : ℝ × ℝ :=
  (fourierCoeffA3D f m, fourierCoeffB3D f m)

/-- The real trigonometric polynomial `∑_{m ∈ s} (A_m cos (m · y) + B_m sin (m · y))`. -/
def trigPoly (s : Finset Mode) (A B : Mode → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  ∑ m ∈ s, (A m * cos (phase m y) + B m * sin (phase m y))

/-- The cubic partial sum `S_N f`. -/
def partialSum3D (f : (Fin 3 → ℝ) → ℝ) (N : ℕ) : (Fin 3 → ℝ) → ℝ :=
  trigPoly (halfModes N) (fourierCoeffA3D f) (fourierCoeffB3D f)

lemma continuous_trigPoly (s : Finset Mode) (A B : Mode → ℝ) : Continuous (trigPoly s A B) := by
  unfold trigPoly
  have := phase_continuous
  fun_prop

lemma boxCoeff_ofReal {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) (m : Mode) :
    boxCoeff (fun y => (f y : ℂ)) m
      = ((∫ y in box3D, f y * cos (phase m y) : ℝ) : ℂ)
        - ((∫ y in box3D, f y * sin (phase m y) : ℝ) : ℂ) * Complex.I := by
  have hph := phase_continuous m
  have hc : IntegrableOn (fun y => ((f y * cos (phase m y) : ℝ) : ℂ)) box3D :=
    (by fun_prop : Continuous fun y => ((f y * cos (phase m y) : ℝ) : ℂ)).continuousOn
      |>.integrableOn_compact isCompact_box3D
  have hs : IntegrableOn (fun y => ((f y * sin (phase m y) : ℝ) : ℂ) * Complex.I) box3D :=
    (by fun_prop : Continuous fun y => ((f y * sin (phase m y) : ℝ) : ℂ) * Complex.I).continuousOn
      |>.integrableOn_compact isCompact_box3D
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_sub hc hs]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [charNeg]
  rw [← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

lemma abs_cosInt_le {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) (m : Mode) :
    |∫ y in box3D, f y * cos (phase m y)| ≤ ‖boxCoeff (fun y => (f y : ℂ)) m‖ := by
  have h := Complex.abs_re_le_norm (boxCoeff (fun y => (f y : ℂ)) m)
  rw [boxCoeff_ofReal hf] at h ⊢
  simpa using h

lemma abs_sinInt_le {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) (m : Mode) :
    |∫ y in box3D, f y * sin (phase m y)| ≤ ‖boxCoeff (fun y => (f y : ℂ)) m‖ := by
  have h := Complex.abs_im_le_norm (boxCoeff (fun y => (f y : ℂ)) m)
  rw [boxCoeff_ofReal hf] at h ⊢
  simpa using h

/-- The symmetrised real term `(2π)⁻³ (cos (m·y) ∫ f cos + sin (m·y) ∫ f sin)`. -/
def realTerm (f : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) (m : Mode) : ℝ :=
  ((2 * π) ^ 3)⁻¹ * ((∫ z in box3D, f z * cos (phase m z)) * cos (phase m y)
    + (∫ z in box3D, f z * sin (phase m z)) * sin (phase m y))

lemma realTerm_neg (f : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) (m : Mode) :
    realTerm f y (-m) = realTerm f y m := by
  simp [realTerm, phase_neg, integral_neg]

lemma realTerm_eq_re {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) (y : Fin 3 → ℝ) (m : Mode) :
    realTerm f y m = (((2 * π) ^ 3 : ℝ)⁻¹ • (boxCoeff (fun y => (f y : ℂ)) m
      * Complex.exp (phase m y * Complex.I))).re := by
  rw [Complex.smul_re, boxCoeff_ofReal hf, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [realTerm, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, smul_eq_mul]
  ring

lemma abs_realTerm_le {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) (y : Fin 3 → ℝ) (m : Mode) :
    |realTerm f y m| ≤ ((2 * π) ^ 3)⁻¹ * ‖boxCoeff (fun y => (f y : ℂ)) m‖ := by
  rw [realTerm_eq_re hf]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg]
  positivity

lemma isPosMode_neg_iff (m : Mode) : IsPosMode (-m) ↔ ¬ (m = 0 ∨ IsPosMode m) := by
  obtain ⟨a, b, c⟩ := m
  simp only [IsPosMode, Prod.fst_neg, Prod.snd_neg, Prod.mk_eq_zero]
  omega

lemma not_isPosMode_zero : ¬ IsPosMode 0 := by simp [IsPosMode]

lemma neg_mem_boxModes {N : ℕ} {m : Mode} : -m ∈ boxModes N ↔ m ∈ boxModes N := by
  simp [mem_boxModes]

/-- An even sum over the cube of modes folds onto the half-lattice. -/
lemma sum_boxModes_eq (t : Mode → ℝ) (ht : ∀ m, t (-m) = t m) (N : ℕ) :
    ∑ m ∈ boxModes N, t m = ∑ m ∈ halfModes N, (if m = 0 then 1 else 2) * t m := by
  have h1 := Finset.sum_filter_add_sum_filter_not (boxModes N)
    (fun m => m = 0 ∨ IsPosMode m) t
  have h2 : ∑ m ∈ (boxModes N).filter (fun m => ¬ (m = 0 ∨ IsPosMode m)), t m
      = ∑ m ∈ (halfModes N).filter (fun m => m ≠ 0), t m := by
    refine Finset.sum_nbij' (fun m => -m) (fun m => -m) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter] at hm
      have hp := (isPosMode_neg_iff m).2 hm.2
      simp only [halfModes, Finset.mem_filter]
      exact ⟨⟨neg_mem_boxModes.2 hm.1, Or.inr hp⟩, fun h0 => not_isPosMode_zero (h0 ▸ hp)⟩
    · intro m hm
      simp only [halfModes, Finset.mem_filter] at hm ⊢
      refine ⟨neg_mem_boxModes.2 hm.1.1, ?_⟩
      rw [← isPosMode_neg_iff, neg_neg]
      exact hm.1.2.resolve_left hm.2
    · intro m _; exact neg_neg m
    · intro m _; exact neg_neg m
    · intro m _; exact (ht m).symm
  rw [← h1, h2, Finset.sum_filter (fun m => m ≠ 0)]
  change ∑ m ∈ halfModes N, t m + _ = _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : m = 0
  · simp [h]
  · simp only [h, ne_eq, not_false_eq_true, ite_true, ite_false]; ring

lemma sum_realTerm_eq (f : (Fin 3 → ℝ) → ℝ) (N : ℕ) (y : Fin 3 → ℝ) :
    ∑ m ∈ boxModes N, realTerm f y m = partialSum3D f N y := by
  rw [sum_boxModes_eq _ (realTerm_neg f y), partialSum3D, trigPoly]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [realTerm, fourierCoeffA3D, fourierCoeffB3D]
  ring

/-- `f` agrees on the closed box with a `2π`-periodic `C⁴` function. Both `2π`-periodic `C⁴`
functions and `C⁴` functions compactly supported in `(0, 2π)³` qualify, see
`Periodic3D.hasPeriodicC4Extension` and `hasPeriodicC4Extension_of_tsupport_subset`. -/
def HasPeriodicC4Extension (f : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∃ g : (Fin 3 → ℝ) → ℝ, ContDiff ℝ 4 g ∧ Periodic3D g ∧ EqOn f g box3D

lemma Periodic3D.hasPeriodicC4Extension {f : (Fin 3 → ℝ) → ℝ} (hp : Periodic3D f)
    (hf : ContDiff ℝ 4 f) : HasPeriodicC4Extension f :=
  ⟨f, hf, hp, fun _ _ => rfl⟩

lemma coeffA_congr {f g : (Fin 3 → ℝ) → ℝ} (h : EqOn f g box3D) :
    fourierCoeffA3D f = fourierCoeffA3D g := by
  funext m
  unfold fourierCoeffA3D
  congr 1
  exact setIntegral_congr_fun measurableSet_box3D fun y hy => by simp only [h hy]

lemma coeffB_congr {f g : (Fin 3 → ℝ) → ℝ} (h : EqOn f g box3D) :
    fourierCoeffB3D f = fourierCoeffB3D g := by
  funext m
  unfold fourierCoeffB3D
  congr 1
  exact setIntegral_congr_fun measurableSet_box3D fun y hy => by simp only [h hy]

lemma exists_boxCoeff_ofReal_decay {g : (Fin 3 → ℝ) → ℝ} (hg : ContDiff ℝ 4 g)
    (hp : Periodic3D g) :
    ∃ C, 0 ≤ C ∧ ∀ m, ‖boxCoeff (fun y => (g y : ℂ)) m‖ ≤ C / (1 + modeSize m) ^ 4 :=
  exists_boxCoeff_decay (Complex.ofRealCLM.contDiff.comp hg)
    (fun j y => by simp only [hp j y])

/-- **Quartic decay and `O(1/N)` uniform approximation.** If `f` has a periodic `C⁴` extension
from the box (in particular if `f ∈ C⁴` is `2π`-periodic, or `f ∈ C_c⁴((0, 2π)³)`), then its real
Fourier coefficients are `O((1 + |m_r| + |m₁| + |m₂|)⁻⁴)` and the cubic partial sums converge
uniformly on `[0, 2π]³` at rate `1 / N`. -/
theorem fourier_coeff_decay_of_C4_3D {f : (Fin 3 → ℝ) → ℝ} (hf : HasPeriodicC4Extension f) :
    ∃ C, 0 ≤ C ∧
      (∀ m, |fourierCoeffA3D f m| ≤ C / (1 + modeSize m) ^ 4 ∧
        |fourierCoeffB3D f m| ≤ C / (1 + modeSize m) ^ 4) ∧
      ∀ N : ℕ, 1 ≤ N → ∀ y ∈ box3D, |f y - partialSum3D f N y| ≤ C / N := by
  obtain ⟨g, hg, hp, hfg⟩ := hf
  obtain ⟨C, hC, hdec⟩ := exists_boxCoeff_ofReal_decay hg hp
  have hgc := hg.continuous
  set V : ℝ := ((2 * π) ^ 3)⁻¹ with hV
  have hV0 : 0 ≤ V := by positivity
  have hnn : ∀ m, 0 ≤ C / (1 + modeSize m) ^ 4 := fun m => by
    have := modeSize_nonneg m; positivity
  have hcoef : ∀ (m : Mode) (J : ℝ), |J| ≤ C / (1 + modeSize m) ^ 4 →
      |(if m = 0 then 1 else 2) / (2 * π) ^ 3 * J| ≤ 54 * (V * C) / (1 + modeSize m) ^ 4 := by
    intro m J hJ
    have h2 : |(if m = 0 then (1 : ℝ) else 2) / (2 * π) ^ 3| ≤ 2 * V := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 * π) ^ 3), div_eq_mul_inv]
      gcongr
      split_ifs <;> norm_num
    rw [abs_mul]
    calc _ ≤ 2 * V * (C / (1 + modeSize m) ^ 4) := by gcongr
      _ ≤ 54 * V * (C / (1 + modeSize m) ^ 4) := by
          have := hnn m
          gcongr; norm_num
      _ = _ := by ring
  refine ⟨54 * (V * C), by positivity, fun m => ?_, fun N hN y hy => ?_⟩
  · rw [coeffA_congr hfg, coeffB_congr hfg]
    exact ⟨hcoef m _ ((abs_cosInt_le hgc m).trans (hdec m)),
      hcoef m _ ((abs_sinInt_le hgc m).trans (hdec m))⟩
  · rw [partialSum3D, coeffA_congr hfg, coeffB_congr hfg, ← partialSum3D, hfg hy]
    have hsum : Summable (boxCoeff fun y => (g y : ℂ)) := by
      refine Summable.of_norm_bounded (summable_decayWeight.mul_left C) fun m => ?_
      rw [decayWeight, mul_one_div]
      exact hdec m
    have h1 := hasSum_boxCoeff (g := fun y => (g y : ℂ)) (Complex.continuous_ofReal.comp hgc)
      (fun j y => by simp only [hp j y]) hsum y
    have h2 : HasSum (realTerm g y) (g y) := by
      have h3 := Complex.hasSum_re h1
      simp only [← realTerm_eq_re hgc, Complex.ofReal_re] at h3
      exact h3
    have hlim : Tendsto (fun M => ∑ m ∈ boxModes M, realTerm g y m - partialSum3D g N y) atTop
        (𝓝 (g y - partialSum3D g N y)) :=
      (Tendsto.comp h2 tendsto_boxModes).sub_const _
    refine le_of_tendsto hlim.abs ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    rw [← sum_realTerm_eq, ← Finset.sum_sdiff (boxModes_mono hM), add_sub_cancel_right]
    calc _ ≤ ∑ m ∈ boxModes M \ boxModes N, |realTerm g y m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ boxModes M \ boxModes N, V * C * decayWeight m := by
          gcongr with m _
          refine (abs_realTerm_le hgc y m).trans ?_
          rw [decayWeight, mul_assoc, mul_one_div]
          gcongr
          exact hdec m
      _ ≤ V * C * (54 / N) := by
          rw [← Finset.mul_sum]
          gcongr
          exact sum_decayWeight_tail_le hN M
      _ = _ := by ring

/-! ## Compactly supported functions extend periodically -/

/-- The periodisation `∑_n f(y + 2π n)`. -/
def periodize3D (f : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  ∑ᶠ n : Fin 3 → ℤ, f (y + fun j => (n j : ℝ) * (2 * π))

/-- The open box `(0, 2π)³`. -/
def openBox3D : Set (Fin 3 → ℝ) := Set.pi univ fun _ => Ioo 0 (2 * π)

lemma contDiff_periodize3D {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ openBox3D) : ContDiff ℝ 4 (periodize3D f) := by
  rw [← contMDiff_iff_contDiff]
  refine contMDiff_finsum (fun n => ?_) ?_
  · rw [contMDiff_iff_contDiff]
    exact hf.comp (contDiff_id.add contDiff_const)
  · intro x
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
    refine (Set.Finite.pi' fun j : Fin 3 =>
      Set.finite_Icc (-(⌈|x j|⌉ + 1)) (⌈|x j|⌉ + 2)).subset ?_
    rintro n ⟨z, hz, hzx⟩ j
    have h1 := hs hz j (mem_univ j)
    simp only [Pi.add_apply, mem_Ioo] at h1
    have h2 : |z j - x j| < 1 := by
      have := (dist_le_pi_dist z x j).trans_lt hzx
      rwa [Real.dist_eq] at this
    have h3 := abs_lt.1 h2
    have h4 := Int.le_ceil |x j|
    have h5 := neg_abs_le (x j)
    have h6 := le_abs_self (x j)
    have h7 := abs_nonneg (x j)
    have hpi := Real.two_le_pi
    have hc : (0 : ℝ) ≤ (⌈|x j|⌉ : ℤ) := h7.trans h4
    constructor
    · by_contra hcon
      have h8 : (n j : ℝ) + 1 ≤ -((⌈|x j|⌉ : ℤ) + 1 : ℝ) := by
        have : n j + 1 ≤ -(⌈|x j|⌉ + 1) := by omega
        exact_mod_cast this
      nlinarith
    · by_contra hcon
      have h8 : ((⌈|x j|⌉ : ℤ) : ℝ) + 2 + 1 ≤ n j := by
        have : ⌈|x j|⌉ + 2 + 1 ≤ n j := by omega
        exact_mod_cast this
      nlinarith

lemma periodic_periodize3D (f : (Fin 3 → ℝ) → ℝ) : Periodic3D (periodize3D f) := by
  intro j y
  unfold periodize3D
  refine finsum_eq_of_bijective (fun n => n + Pi.single j 1)
    (Equiv.addRight (Pi.single j (1 : ℤ) : Fin 3 → ℤ)).bijective fun n => ?_
  congr 1
  funext i
  by_cases h : i = j
  · subst h; simp; ring
  · simp [h]

lemma periodize3D_eqOn {f : (Fin 3 → ℝ) → ℝ} (hs : Function.support f ⊆ openBox3D) :
    EqOn f (periodize3D f) box3D := by
  intro y hy
  unfold periodize3D
  rw [finsum_eq_single _ (0 : Fin 3 → ℤ)]
  · congr 1; funext i; simp
  · intro n hn
    by_contra hne
    apply hn
    funext j
    have h1 := hs hne j (mem_univ j)
    have h2 := hy.1 j
    have h3 := hy.2 j
    simp only [Pi.add_apply, mem_Ioo, Pi.zero_apply] at h1 h2 h3
    have hpi := Real.pi_pos
    have h4 : (n j : ℝ) < 1 := by nlinarith
    have h5 : (-1 : ℝ) < n j := by nlinarith
    have h6 : n j < 1 := by exact_mod_cast h4
    have h7 : -1 < n j := by exact_mod_cast h5
    simp only [Pi.zero_apply]
    omega

/-- A `C⁴` function compactly supported in the open box has a periodic `C⁴` extension. -/
theorem hasPeriodicC4Extension_of_tsupport_subset {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 4 f)
    (hs : tsupport f ⊆ openBox3D) : HasPeriodicC4Extension f :=
  have hs' := (subset_tsupport f).trans hs
  ⟨periodize3D f, contDiff_periodize3D hf hs', periodic_periodize3D f, periodize3D_eqOn hs'⟩

/-! ## Orthogonality on the half-lattice -/

lemma phase_add (m n : Mode) (y : Fin 3 → ℝ) : phase (m + n) y = phase m y + phase n y := by
  simp [phase, modeVec, Fin.sum_univ_three]; ring

lemma phase_sub (m n : Mode) (y : Fin 3 → ℝ) : phase (m - n) y = phase m y - phase n y := by
  rw [sub_eq_add_neg, phase_add, phase_neg]; ring

lemma phase_zero (y : Fin 3 → ℝ) : phase 0 y = 0 := by
  simp [phase, modeVec, Fin.sum_univ_three]

lemma boxCoeff_one_eq_zero {k : Mode} (hk : k ≠ 0) :
    boxCoeff (fun _ => ((1 : ℝ) : ℂ)) k = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, modeVec k j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hk (modeEquiv.injective (by funext j; rw [show modeEquiv k = modeVec k from rfl, hcon j]
                                      fin_cases j <;> rfl))
  have h := boxCoeff_pd (g := fun _ => ((1 : ℝ) : ℂ)) contDiff_const (fun _ _ => rfl) j k
  have h0 : pd j (fun _ => ((1 : ℝ) : ℂ)) = fun _ => 0 := by
    funext y; simp [pd]
  rw [h0] at h
  have h1 : boxCoeff (fun _ => 0) k = 0 := by simp [boxCoeff]
  rw [h1] at h
  have h2 : (modeVec k j : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hj) Complex.I_ne_zero
  exact (mul_eq_zero.1 h.symm).resolve_left h2

lemma integral_cos_phase (k : Mode) :
    ∫ y in box3D, cos (phase k y) = if k = 0 then (2 * π) ^ 3 else 0 := by
  split_ifs with h
  · subst h
    simp only [phase_zero, cos_zero, setIntegral_const, smul_eq_mul, mul_one, volume_box3D]
  · have h1 := abs_cosInt_le (f := fun _ => 1) continuous_const k
    rw [boxCoeff_one_eq_zero h, norm_zero] at h1
    simpa using h1

lemma integral_sin_phase (k : Mode) : ∫ y in box3D, sin (phase k y) = 0 := by
  by_cases h : k = 0
  · subst h; simp [phase_zero]
  · have h1 := abs_sinInt_le (f := fun _ => 1) continuous_const k
    rw [boxCoeff_one_eq_zero h, norm_zero] at h1
    simpa using h1

lemma integrableOn_box {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) : IntegrableOn f box3D :=
  hf.continuousOn.integrableOn_compact isCompact_box3D

lemma integral_cos_mul_cos (n m : Mode) :
    ∫ y in box3D, cos (phase n y) * cos (phase m y)
      = ((if n - m = 0 then (2 * π) ^ 3 else 0) + if n + m = 0 then (2 * π) ^ 3 else 0) / 2 := by
  have hc := phase_continuous
  rw [← integral_cos_phase, ← integral_cos_phase, ← integral_add (integrableOn_box (by fun_prop))
    (integrableOn_box (by fun_prop)), ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [phase_sub, phase_add, cos_sub, cos_add]; ring

lemma integral_sin_mul_sin (n m : Mode) :
    ∫ y in box3D, sin (phase n y) * sin (phase m y)
      = ((if n - m = 0 then (2 * π) ^ 3 else 0) - if n + m = 0 then (2 * π) ^ 3 else 0) / 2 := by
  have hc := phase_continuous
  rw [← integral_cos_phase, ← integral_cos_phase, ← integral_sub (integrableOn_box (by fun_prop))
    (integrableOn_box (by fun_prop)), ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [phase_sub, phase_add, cos_sub, cos_add]; ring

lemma integral_sin_mul_cos (n m : Mode) :
    ∫ y in box3D, sin (phase n y) * cos (phase m y) = 0 := by
  have hc := phase_continuous
  have h : ∫ y in box3D, (sin (phase (n - m) y) + sin (phase (n + m) y)) / 2 = 0 := by
    rw [integral_div, integral_add (integrableOn_box (by fun_prop))
      (integrableOn_box (by fun_prop)), integral_sin_phase, integral_sin_phase]
    simp
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [phase_sub, phase_add, sin_sub, sin_add]; ring

lemma add_eq_zero_iff_of_half {n m : Mode} (hn : n = 0 ∨ IsPosMode n)
    (hm : m = 0 ∨ IsPosMode m) : n + m = 0 ↔ n = m ∧ m = 0 := by
  obtain ⟨a, b, c⟩ := n
  obtain ⟨a', b', c'⟩ := m
  simp only [IsPosMode, Prod.mk_add_mk, Prod.mk_eq_zero, Prod.mk.injEq] at *
  omega

/-- The coefficients of a trigonometric polynomial on the half-lattice are its amplitudes. -/
theorem fourierCoeffA3D_trigPoly {N : ℕ} (A B : Mode → ℝ) {m : Mode} (hm : m ∈ halfModes N) :
    fourierCoeffA3D (trigPoly (halfModes N) A B) m = A m := by
  have hc := phase_continuous
  have hm' := (Finset.mem_filter.1 hm).2
  have h1 : ∫ y in box3D, trigPoly (halfModes N) A B y * cos (phase m y)
      = ∑ n ∈ halfModes N, A n * ∫ y in box3D, cos (phase n y) * cos (phase m y) := by
    simp only [trigPoly, Finset.sum_mul]
    rw [integral_finsetSum _ fun n _ => integrableOn_box (by fun_prop)]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h2 : ∀ y, (A n * cos (phase n y) + B n * sin (phase n y)) * cos (phase m y)
        = A n * (cos (phase n y) * cos (phase m y))
          + B n * (sin (phase n y) * cos (phase m y)) := fun y => by ring
    simp_rw [h2]
    rw [integral_add (integrableOn_box (by fun_prop)) (integrableOn_box (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_sin_mul_cos, mul_zero, add_zero]
  rw [fourierCoeffA3D, h1, Finset.sum_eq_single m]
  · rw [integral_cos_mul_cos, sub_self]
    have hV : (2 * π) ^ 3 ≠ 0 := by positivity
    simp only [ite_true, add_eq_zero_iff_of_half hm' hm', true_and]
    split_ifs <;> field_simp <;> ring
  · intro n hn hne
    rw [integral_cos_mul_cos, ite_eq_right (sub_ne_zero.2 hne), ite_eq_right]
    · simp
    · rw [add_eq_zero_iff_of_half (Finset.mem_filter.1 hn).2 hm']; exact fun h => hne h.1
  · exact fun h => absurd hm h

theorem fourierCoeffB3D_trigPoly {N : ℕ} (A B : Mode → ℝ) {m : Mode} (hm : m ∈ halfModes N)
    (hm0 : m ≠ 0) : fourierCoeffB3D (trigPoly (halfModes N) A B) m = B m := by
  have hc := phase_continuous
  have hm' := (Finset.mem_filter.1 hm).2
  have h1 : ∫ y in box3D, trigPoly (halfModes N) A B y * sin (phase m y)
      = ∑ n ∈ halfModes N, B n * ∫ y in box3D, sin (phase n y) * sin (phase m y) := by
    simp only [trigPoly, Finset.sum_mul]
    rw [integral_finsetSum _ fun n _ => integrableOn_box (by fun_prop)]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h2 : ∀ y, (A n * cos (phase n y) + B n * sin (phase n y)) * sin (phase m y)
        = A n * (sin (phase m y) * cos (phase n y))
          + B n * (sin (phase n y) * sin (phase m y)) := fun y => by ring
    simp_rw [h2]
    rw [integral_add (integrableOn_box (by fun_prop)) (integrableOn_box (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_sin_mul_cos, mul_zero, zero_add]
  rw [fourierCoeffB3D, h1, Finset.sum_eq_single m]
  · rw [integral_sin_mul_sin, sub_self]
    have hV : (2 * π) ^ 3 ≠ 0 := by positivity
    simp only [ite_true, add_eq_zero_iff_of_half hm' hm', true_and, hm0, ite_false]
    field_simp; ring
  · intro n hn hne
    rw [integral_sin_mul_sin, ite_eq_right (sub_ne_zero.2 hne), ite_eq_right]
    · simp
    · rw [add_eq_zero_iff_of_half (Finset.mem_filter.1 hn).2 hm']; exact fun h => hne h.1
  · exact fun h => absurd hm h

/-! ## Injectivity from a family of finite-mode coercivity estimates -/

section Injectivity

variable {ι : Type*} [Fintype ι]

/-- The tensor-valued trigonometric polynomial with amplitudes `A m, B m : ι → ℝ`. -/
def tensorTrigPoly (s : Finset Mode) (A B : Mode → ι → ℝ) : (Fin 3 → ℝ) → ι → ℝ :=
  fun y i => trigPoly s (fun m => A m i) (fun m => B m i) y

/-- The squared Euclidean norm `‖a‖² + ‖b‖²` of a pair of amplitudes. -/
def ampSq (a b : ι → ℝ) : ℝ := ∑ i, (a i ^ 2 + b i ^ 2)

omit [Fintype ι] in
lemma continuous_tensorTrigPoly (s : Finset Mode) (A B : Mode → ι → ℝ) :
    Continuous (tensorTrigPoly s A B) :=
  continuous_pi fun _ => continuous_trigPoly _ _ _

lemma halfModes_eventually {m : Mode} (hm : m = 0 ∨ IsPosMode m) :
    ∀ᶠ N in atTop, m ∈ halfModes N := by
  obtain ⟨N₀, h₀⟩ := exists_mem_boxModes m
  filter_upwards [eventually_ge_atTop N₀] with N hN
  exact Finset.mem_filter.2 ⟨boxModes_mono hN h₀, hm⟩

/-- **Injectivity on `C⁴` box tensors from finite-mode coercivity.**

`T N` is the transform used at truncation level `N` (in the application `I_{λ_N}` with a
Carleman or Gaussian parameter `λ_N` that is allowed to depend on `N`, because the finite-mode
coercivity thresholds do), and `μ N` is the finite measure on the parameter space. Assume

* `hsub`: `T N` is additive on continuous tensors;
* `hbd`: the operator bound `|T N f| ≤ M N · ‖f‖_{L^∞(box)}`;
* `hcoer`: finite-mode coercivity on the half-lattice cube `halfModes N`, with weight `w N m`;
* `hrate`: `μ N(Ω) (M N)² / (w N m · N²) → 0` for each fixed mode `m`.

If `h` is continuous, its components have periodic `C⁴` extensions from the box, and
`T N h = 0` for all `N`, then every Fourier coefficient of `h` vanishes, and `h ≡ 0` on the box. -/
theorem injectivity_of_multimode_coercivity {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ N, IsFiniteMeasure (μ N)]
    (T : ℕ → ((Fin 3 → ℝ) → ι → ℝ) → Ω → ℝ) (M : ℕ → ℝ) (w : ℕ → Mode → ℝ)
    (hw : ∀ N m, 0 < w N m)
    (hsub : ∀ N f g, Continuous f → Continuous g → ∀ ω, T N (f - g) ω = T N f ω - T N g ω)
    (hbd : ∀ N (f : (Fin 3 → ℝ) → ι → ℝ) (B : ℝ), Continuous f →
      (∀ y ∈ box3D, ∀ i, |f y i| ≤ B) → ∀ ω, |T N f ω| ≤ M N * B)
    (hcoer : ∀ N (A B : Mode → ι → ℝ), B 0 = 0 →
      ∑ m ∈ halfModes N, w N m * ampSq (A m) (B m)
        ≤ ∫ ω, (T N (tensorTrigPoly (halfModes N) A B) ω) ^ 2 ∂μ N)
    (hrate : ∀ m, Tendsto (fun N : ℕ => (μ N).real univ * M N ^ 2 / (w N m * (N : ℝ) ^ 2)) atTop
      (𝓝 0))
    {h : (Fin 3 → ℝ) → ι → ℝ} (hcont : Continuous h)
    (hext : ∀ i, HasPeriodicC4Extension fun y => h y i)
    (hker : ∀ N ω, T N h ω = 0) :
    (∀ m i, fourierCoeff3D (fun y => h y i) m = 0) ∧ ∀ y ∈ box3D, h y = 0 := by
  choose C hC _ happ using fun i => fourier_coeff_decay_of_C4_3D (hext i)
  set D := ∑ i, C i
  have hD : ∀ i, C i ≤ D := fun i => Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  set a : Mode → ι → ℝ := fun m i => fourierCoeffA3D (fun y => h y i) m with ha
  set b : Mode → ι → ℝ := fun m i => fourierCoeffB3D (fun y => h y i) m with hb
  have hb0 : b 0 = 0 := by funext i; simp [hb, fourierCoeffB3D, phase_zero]
  have hS : ∀ N, 1 ≤ N → ∀ y ∈ box3D, ∀ i,
      |(h - tensorTrigPoly (halfModes N) a b) y i| ≤ D / N := fun N hN y hy i =>
    (happ i N hN y hy).trans (by gcongr; exact hD i)
  have hTN : ∀ N, 1 ≤ N → ∀ ω, |T N (tensorTrigPoly (halfModes N) a b) ω| ≤ M N * (D / N) := by
    intro N hN ω
    have hct := continuous_tensorTrigPoly (halfModes N) a b
    have h1 := hbd N _ _ (hcont.sub hct) (hS N hN) ω
    rwa [hsub N h _ hcont hct, hker, zero_sub, abs_neg] at h1
  have hzero : ∀ m, m = 0 ∨ IsPosMode m → ampSq (a m) (b m) = 0 := by
    intro m hm
    have hnn : ∀ n, 0 ≤ ampSq (a n) (b n) := fun n => Finset.sum_nonneg fun i _ => by positivity
    refine le_antisymm ?_ (hnn m)
    have hlim := (hrate m).mul_const (D ^ 2)
    rw [zero_mul] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [halfModes_eventually hm, eventually_ge_atTop 1] with N hmN hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : w N m * ampSq (a m) (b m) ≤ (M N * (D / N)) ^ 2 * (μ N).real univ := by
      calc _ ≤ ∑ n ∈ halfModes N, w N n * ampSq (a n) (b n) :=
            Finset.single_le_sum (f := fun n => w N n * ampSq (a n) (b n))
              (fun n _ => mul_nonneg (hw N n).le (hnn n)) hmN
        _ ≤ _ := hcoer N a b hb0
        _ ≤ ‖∫ ω, (T N (tensorTrigPoly (halfModes N) a b) ω) ^ 2 ∂μ N‖ := Real.le_norm_self _
        _ ≤ _ := norm_integral_le_of_norm_le_const (Eventually.of_forall fun ω => by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hTN N hN ω) 2)
    have hwm := hw N m
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc _ = (w N m * ampSq (a m) (b m)) * (N : ℝ) ^ 2 := by ring
      _ ≤ (M N * (D / N)) ^ 2 * (μ N).real univ * (N : ℝ) ^ 2 := by gcongr
      _ = _ := by field_simp
  have hab : ∀ m, m = 0 ∨ IsPosMode m → ∀ i, a m i = 0 ∧ b m i = 0 := by
    intro m hm i
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 (hzero m hm) i
      (Finset.mem_univ i)
    constructor <;> nlinarith [sq_nonneg (a m i), sq_nonneg (b m i)]
  have hbox : ∀ y ∈ box3D, h y = 0 := by
    intro y hy
    funext i
    have hP : ∀ N, partialSum3D (fun y => h y i) N y = 0 := fun N =>
      Finset.sum_eq_zero fun m hm => by
        obtain ⟨h1, h2⟩ := hab m (Finset.mem_filter.1 hm).2 i
        simp only [ha, hb] at h1 h2
        rw [h1, h2]; ring
    have hle : |h y i| ≤ 0 := by
      refine ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (C i)) ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have h1 := happ i N hN y hy
      rwa [hP, sub_zero] at h1
    simpa using hle
  refine ⟨fun m i => ?_, hbox⟩
  have h1 : EqOn (fun y => h y i) (fun _ => 0) box3D := fun y hy => by simp [hbox y hy]
  rw [fourierCoeff3D, coeffA_congr h1, coeffB_congr h1]
  simp [fourierCoeffA3D, fourierCoeffB3D]

/-- **`smooth_tensor_box_injectivity`, compactly supported form.** Under the hypotheses of
`injectivity_of_multimode_coercivity`, a tensor `h ∈ C_c⁴((0, 2π)³)` with `T N h = 0` for all `N`
has all Fourier coefficients zero and vanishes identically on `ℝ³`.

The components `ι` and the transforms `T N` must be scalar or gauge-reduced: for the ray transform
of full symmetric 2-tensors or of 1-forms the hypotheses are unsatisfiable, because potential
tensors lie in the kernel. The tensor `h` is the same for every `N`. -/
theorem smooth_tensor_box_injectivity_from_multimode_coercivity_3D {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ N, IsFiniteMeasure (μ N)]
    (T : ℕ → ((Fin 3 → ℝ) → ι → ℝ) → Ω → ℝ) (M : ℕ → ℝ) (w : ℕ → Mode → ℝ)
    (hw : ∀ N m, 0 < w N m)
    (hsub : ∀ N f g, Continuous f → Continuous g → ∀ ω, T N (f - g) ω = T N f ω - T N g ω)
    (hbd : ∀ N (f : (Fin 3 → ℝ) → ι → ℝ) (B : ℝ), Continuous f →
      (∀ y ∈ box3D, ∀ i, |f y i| ≤ B) → ∀ ω, |T N f ω| ≤ M N * B)
    (hcoer : ∀ N (A B : Mode → ι → ℝ), B 0 = 0 →
      ∑ m ∈ halfModes N, w N m * ampSq (A m) (B m)
        ≤ ∫ ω, (T N (tensorTrigPoly (halfModes N) A B) ω) ^ 2 ∂μ N)
    (hrate : ∀ m, Tendsto (fun N : ℕ => (μ N).real univ * M N ^ 2 / (w N m * (N : ℝ) ^ 2)) atTop
      (𝓝 0))
    {h : (Fin 3 → ℝ) → ι → ℝ} (hC4 : ContDiff ℝ 4 h) (hsupp : tsupport h ⊆ openBox3D)
    (hker : ∀ N ω, T N h ω = 0) :
    (∀ m i, fourierCoeff3D (fun y => h y i) m = 0) ∧ h = 0 := by
  have hext : ∀ i, HasPeriodicC4Extension fun y => h y i := fun i =>
    hasPeriodicC4Extension_of_tsupport_subset (contDiff_pi.1 hC4 i)
      ((closure_mono (Function.support_subset_iff.2 fun y (hy : h y i ≠ 0) (h0 : h y = 0) =>
        hy (by simp [h0]))).trans hsupp)
  obtain ⟨h1, h2⟩ := injectivity_of_multimode_coercivity μ T M w hw hsub hbd hcoer hrate
    hC4.continuous hext hker
  refine ⟨h1, funext fun y => ?_⟩
  by_cases hy : y ∈ tsupport h
  · refine h2 y ⟨fun j => ?_, fun j => ?_⟩
    · exact (hsupp hy j (mem_univ j)).1.le
    · exact (hsupp hy j (mem_univ j)).2.le
  · exact image_eq_zero_of_notMem_tsupport hy

/-- The rate condition holds for the coercivity weights
`c₀ / (√(λ² + ξ_r²) (1 + κ ξ_t / λ)^{5/2})` and the operator bound `M₀ / √λ`, modelled on the
symbol of a Gaussian-localised normal operator, with `c₀`, `κ`, `M₀` independent of `N`,
for **any** choice `λ_N ≥ 1`: no growth restriction on the `N`-dependent coercivity threshold is
needed. Here `ξr m`, `ξt m ≥ 0` are the radial and
tangential sizes of the mode. -/
theorem tendsto_rate_of_gaussian_weights {c₀ κ V M₀ : ℝ} (hc₀ : 0 < c₀) (hκ : 0 ≤ κ) (hV : 0 ≤ V)
    {lam : ℕ → ℝ} (hlam : ∀ N, 1 ≤ lam N) (ξr ξt : Mode → ℝ) (hξt : ∀ m, 0 ≤ ξt m) (m : Mode) :
    Tendsto (fun N : ℕ => V * (M₀ / √(lam N)) ^ 2 /
      (c₀ / (√(lam N ^ 2 + ξr m ^ 2) * (1 + κ * ξt m / lam N) ^ (5 / 2 : ℝ)) * (N : ℝ) ^ 2))
      atTop (𝓝 0) := by
  set K := V * M₀ ^ 2 / c₀ * (√(1 + ξr m ^ 2) * (1 + κ * ξt m) ^ (5 / 2 : ℝ)) with hK
  have hlimN : Tendsto (fun N : ℕ => K * (1 / (N : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => 1 / (N : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ) |>.pow 2 |>.congr fun N => by
        simp
    simpa using h1.const_mul K
  have hξ := hξt m
  refine squeeze_zero' (Eventually.of_forall fun N => ?_) ?_ hlimN
  · have := hlam N
    positivity
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hl := hlam N
  have hl0 : 0 < lam N := by linarith
  have h1 : √(lam N ^ 2 + ξr m ^ 2) ≤ lam N * √(1 + ξr m ^ 2) := by
    rw [← Real.sqrt_sq hl0.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl0.le]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sq_nonneg (ξr m)) (by nlinarith : (0 : ℝ) ≤ lam N ^ 2 - 1)]
  have h2 : (1 + κ * ξt m / lam N) ^ (5 / 2 : ℝ) ≤ (1 + κ * ξt m) ^ (5 / 2 : ℝ) := by
    gcongr
    exact div_le_self (by positivity) hl
  have h3 : (M₀ / √(lam N)) ^ 2 = M₀ ^ 2 / lam N := by rw [div_pow, Real.sq_sqrt hl0.le]
  have hpos1 : 0 < √(lam N ^ 2 + ξr m ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hpos2 : 0 < (1 + κ * ξt m / lam N) ^ (5 / 2 : ℝ) := by positivity
  rw [h3]
  calc _ = V * M₀ ^ 2 / c₀ * (√(lam N ^ 2 + ξr m ^ 2) / lam N *
        (1 + κ * ξt m / lam N) ^ (5 / 2 : ℝ)) * (1 / (N : ℝ) ^ 2) := by field_simp
    _ ≤ _ := by
        rw [hK]
        gcongr
        rw [div_le_iff₀ hl0, mul_comm]; exact h1

/-- **Injectivity from Gaussian-weight oracles with an `N`-dependent parameter.** The transform
`T λ` satisfies `|T λ f| ≤ (M₀ / √λ) ‖f‖_∞`, and at truncation level `N` the finite-mode
coercivity holds at some `lam N ≥ 1`, possibly depending on `N` in an arbitrary way, with the
weight `c₀ / (√(λ² + ξ_r²) (1 + κ ξ_t / λ)^{5/2})`. The constants `c₀`, `κ`, `M₀` do
not depend on `N`. Then `T (lam N) h = 0` for all `N` forces `h ≡ 0` for `h ∈ C_c⁴((0, 2π)³)`. -/
theorem smooth_tensor_box_injectivity_gaussian_family_3D {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T : ℝ → ((Fin 3 → ℝ) → ι → ℝ) → Ω → ℝ)
    {c₀ κ M₀ : ℝ} (hc₀ : 0 < c₀) (hκ : 0 ≤ κ) (lam : ℕ → ℝ) (hlam : ∀ N, 1 ≤ lam N)
    (ξr ξt : Mode → ℝ) (hξt : ∀ m, 0 ≤ ξt m)
    (hsub : ∀ l f g, Continuous f → Continuous g → ∀ ω, T l (f - g) ω = T l f ω - T l g ω)
    (hbd : ∀ l, 1 ≤ l → ∀ (f : (Fin 3 → ℝ) → ι → ℝ) (B : ℝ), Continuous f →
      (∀ y ∈ box3D, ∀ i, |f y i| ≤ B) → ∀ ω, |T l f ω| ≤ M₀ / √l * B)
    (hcoer : ∀ N (A B : Mode → ι → ℝ), B 0 = 0 →
      ∑ m ∈ halfModes N, c₀ / (√(lam N ^ 2 + ξr m ^ 2) * (1 + κ * ξt m / lam N) ^ (5 / 2 : ℝ))
          * ampSq (A m) (B m)
        ≤ ∫ ω, (T (lam N) (tensorTrigPoly (halfModes N) A B) ω) ^ 2 ∂μ)
    {h : (Fin 3 → ℝ) → ι → ℝ} (hC4 : ContDiff ℝ 4 h) (hsupp : tsupport h ⊆ openBox3D)
    (hker : ∀ N ω, T (lam N) h ω = 0) : h = 0 := by
  refine (smooth_tensor_box_injectivity_from_multimode_coercivity_3D (fun _ => μ)
    (fun N => T (lam N)) (fun N => M₀ / √(lam N)) _ (fun N m => ?_) (fun N => hsub (lam N))
    (fun N => hbd _ (hlam N)) hcoer
    (tendsto_rate_of_gaussian_weights hc₀ hκ measureReal_nonneg hlam ξr ξt hξt) hC4 hsupp
    hker).2
  have h1 := hlam N
  have h2 := hξt m
  have h3 : 0 < √(lam N ^ 2 + ξr m ^ 2) := Real.sqrt_pos.2 (by positivity)
  positivity

end Injectivity

/-! ## A concrete bump tensor and a concrete oracle -/

/-- A smooth bump equal to `1` on the unit cube-ball around `(π, π, π)`, supported in `(0, 2π)³`. -/
def boxBump : ContDiffBump (fun _ : Fin 3 => π) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The six-component bump tensor `h_k(y) = (k + 1) χ(y)`. -/
def bumpTensor : (Fin 3 → ℝ) → Fin 6 → ℝ := fun y k => ((k : ℕ) + 1 : ℝ) * boxBump y

lemma bumpTensor_contDiff : ContDiff ℝ 4 bumpTensor :=
  contDiff_pi.2 fun _ => contDiff_const.mul boxBump.contDiff

lemma bumpTensor_tsupport : tsupport bumpTensor ⊆ openBox3D := by
  have h1 : tsupport bumpTensor ⊆ tsupport boxBump :=
    closure_mono fun y hy h0 => hy (by funext k; simp [bumpTensor, h0])
  refine h1.trans ?_
  rw [boxBump.tsupport_eq]
  intro y hy j _
  have h2 := (dist_le_pi_dist y (fun _ : Fin 3 => π) j).trans hy
  rw [Real.dist_eq] at h2
  have h3 := abs_le.1 (h2.trans (le_refl (2 : ℝ)))
  have h4 := Real.pi_gt_d2
  rw [mem_Ioo]
  constructor <;> linarith [h3.1, h3.2]

lemma bumpTensor_center : bumpTensor (fun _ => π) = fun k : Fin 6 => ((k : ℕ) + 1 : ℝ) := by
  funext k
  have : boxBump (fun _ : Fin 3 => π) = 1 := boxBump.one_of_mem_closedBall
    (Metric.mem_closedBall_self zero_le_one)
  simp [bumpTensor, this]

/-- The evaluation oracle `(T f)(y, k) = 1_{box}(y) f_k(y)` on `ℝ³ × Fin 6`. -/
def evalOracle (f : (Fin 3 → ℝ) → Fin 6 → ℝ) (ω : (Fin 3 → ℝ) × Fin 6) : ℝ :=
  box3D.indicator (fun y => f y ω.2) ω.1

/-- The parameter measure of `evalOracle`: Lebesgue measure on the box times counting measure. -/
def evalMeasure : Measure ((Fin 3 → ℝ) × Fin 6) := (volume.restrict box3D).prod Measure.count

instance : IsFiniteMeasure (volume.restrict box3D) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_box3D.measure_lt_top⟩

instance : IsFiniteMeasure evalMeasure := by unfold evalMeasure; infer_instance

/-- Parseval's lower bound for a real trigonometric polynomial on the half-lattice. -/
lemma parseval_trigPoly_le {N : ℕ} (A B : Mode → ℝ) (hB : B 0 = 0) :
    ∑ m ∈ halfModes N, (2 * π) ^ 3 / 2 * (A m ^ 2 + B m ^ 2)
      ≤ ∫ y in box3D, trigPoly (halfModes N) A B y ^ 2 := by
  have hc := phase_continuous
  set P := trigPoly (halfModes N) A B with hP
  have hPc : Continuous P := continuous_trigPoly _ _ _
  have hV : (0 : ℝ) < (2 * π) ^ 3 := by positivity
  have h1 : ∫ y in box3D, P y ^ 2 = ∑ m ∈ halfModes N,
      (A m * ∫ y in box3D, P y * cos (phase m y)) +
        ∑ m ∈ halfModes N, (B m * ∫ y in box3D, P y * sin (phase m y)) := by
    rw [← Finset.sum_add_distrib]
    have h2 : ∀ y, P y ^ 2 = ∑ m ∈ halfModes N,
        (A m * (P y * cos (phase m y)) + B m * (P y * sin (phase m y))) := by
      intro y
      rw [sq]
      nth_rewrite 2 [hP]
      rw [trigPoly, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    simp_rw [h2]
    rw [integral_finsetSum _ fun n _ => integrableOn_box (by fun_prop)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_add (integrableOn_box (by fun_prop)) (integrableOn_box (by fun_prop)),
      integral_const_mul, integral_const_mul]
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m hm => ?_
  have hA := fourierCoeffA3D_trigPoly A B hm
  rw [fourierCoeffA3D, ← hP] at hA
  by_cases h0 : m = 0
  · subst h0
    simp only [ite_true] at hA
    have h3 : ∫ y in box3D, P y * cos (phase 0 y) = (2 * π) ^ 3 * A 0 := by
      rw [← hA]; field_simp
    rw [h3, hB]
    nlinarith [mul_nonneg hV.le (sq_nonneg (A 0))]
  · have hB' := fourierCoeffB3D_trigPoly A B hm h0
    rw [fourierCoeffB3D, ← hP] at hB'
    simp only [h0, ite_false] at hA hB'
    have h3 : ∫ y in box3D, P y * cos (phase m y) = (2 * π) ^ 3 / 2 * A m := by
      rw [← hA]; field_simp
    have h4 : ∫ y in box3D, P y * sin (phase m y) = (2 * π) ^ 3 / 2 * B m := by
      rw [← hB']; field_simp
    rw [h3, h4]
    exact le_of_eq (by ring)

lemma integral_evalOracle_sq {f : (Fin 3 → ℝ) → Fin 6 → ℝ} (hf : Continuous f) :
    ∫ ω, evalOracle f ω ^ 2 ∂evalMeasure = ∑ i, ∫ y in box3D, f y i ^ 2 := by
  have hfi : ∀ i, Continuous fun y => f y i := fun i => (continuous_apply i).comp hf
  have hcong : (fun ω : (Fin 3 → ℝ) × Fin 6 => evalOracle f ω ^ 2)
      = fun ω => box3D.indicator (fun y => f y ω.2 ^ 2) ω.1 := by
    funext ω
    by_cases h : ω.1 ∈ box3D <;> simp [evalOracle, h]
  have hmeas : Measurable fun ω : (Fin 3 → ℝ) × Fin 6 =>
      box3D.indicator (fun y => f y ω.2 ^ 2) ω.1 :=
    measurable_from_prod_countable_left fun i =>
      ((hfi i).pow 2).measurable.indicator measurableSet_box3D
  have hint : Integrable (fun ω : (Fin 3 → ℝ) × Fin 6 =>
      box3D.indicator (fun y => f y ω.2 ^ 2) ω.1) evalMeasure := by
    choose K hK using fun i => isCompact_box3D.exists_bound_of_continuousOn
      ((hfi i).pow 2).continuousOn
    refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ i, |K i|)
      (Eventually.of_forall fun ω => ?_)
    have h0 : |K ω.2| ≤ ∑ i, |K i| :=
      Finset.single_le_sum (f := fun i => |K i|) (fun i _ => abs_nonneg _) (Finset.mem_univ _)
    by_cases h : ω.1 ∈ box3D
    · rw [indicator_of_mem h]
      exact ((hK ω.2 ω.1 h).trans (le_abs_self _)).trans h0
    · rw [indicator_of_notMem h, norm_zero]; positivity
  rw [hcong, evalMeasure, integral_prod_symm _ hint, integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∫ y in box3D, box3D.indicator (fun y => f y i ^ 2) y = ∫ y in box3D, f y i ^ 2 :=
    setIntegral_congr_fun measurableSet_box3D fun y hy => indicator_of_mem hy _
  simp [h1]

/-- **The hypotheses are jointly satisfiable.** The evaluation oracle on the box satisfies every
hypothesis of the injectivity theorem with weight `(2π)³/2`, `M = 1` and no `N`-dependence. It
therefore recovers: a `C_c⁴` tensor whose oracle data vanish is identically zero. -/
theorem evalOracle_injective {h : (Fin 3 → ℝ) → Fin 6 → ℝ} (hC4 : ContDiff ℝ 4 h)
    (hsupp : tsupport h ⊆ openBox3D) (hker : ∀ ω, evalOracle h ω = 0) : h = 0 := by
  have hV : (0 : ℝ) < (2 * π) ^ 3 / 2 := by positivity
  refine (smooth_tensor_box_injectivity_from_multimode_coercivity_3D (fun _ => evalMeasure)
    (fun _ => evalOracle) (fun _ => 1) (fun _ _ => (2 * π) ^ 3 / 2) (fun _ _ => hV)
    ?_ ?_ ?_ ?_ hC4 hsupp fun _ => hker).2
  · intro _ f g _ _ ω
    by_cases hω : ω.1 ∈ box3D <;> simp [evalOracle, hω]
  · intro _ f B _ hB ω
    by_cases hω : ω.1 ∈ box3D
    · simpa [evalOracle, hω] using hB ω.1 hω ω.2
    · have h1 : 0 ≤ B := (abs_nonneg _).trans
        (hB 0 ⟨le_rfl, fun _ => by simp [pi_pos.le]⟩ 0)
      simpa [evalOracle, hω] using h1
  · intro N A B hB
    rw [integral_evalOracle_sq (continuous_tensorTrigPoly _ _ _)]
    simp only [ampSq, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ =>
      parseval_trigPoly_le (fun m => A m i) (fun m => B m i) (by simp [hB])
  · intro _
    have h1 : Tendsto (fun N : ℕ => 1 / (N : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ) |>.pow 2 |>.congr fun N => by simp
    have h2 := h1.const_mul (evalMeasure.real univ * 1 ^ 2 / ((2 * π) ^ 3 / 2))
    rw [mul_zero] at h2
    refine h2.congr fun N => ?_
    rw [div_mul_div_comm, mul_one]

/-- The bump tensor is a nonzero `C_c⁴` tensor, so its oracle data do not vanish. -/
theorem evalOracle_bumpTensor_ne_zero : ∃ ω, evalOracle bumpTensor ω ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := evalOracle_injective bumpTensor_contDiff bumpTensor_tsupport hcon
  have h2 := congrFun (bumpTensor_center.symm.trans (congrFun h1 _)) 0
  norm_num at h2

end MathlibExt.Analysis.Scattering.SmoothBoxFourierDensityCoercivity3D
