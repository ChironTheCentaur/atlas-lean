/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawMonoApprox

/-!
# Smeared Fields of Arbitrary Box Tests on the Limit Law (rung R2 of the strip-vector bounds)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`: the moved outer vectors are classes of products of smeared fields of
rotated and shifted tests, which are not family tests. On the limit law `isingLaw T hd` only the
family coordinates `x_j` exist, so a smeared field of an arbitrary continuous test is built as an
`Lᵖ` limit of family coordinates:

* `lintegral_abs_combo_rpow_le`: **the sup-norm moment bound on the law**: for family indices
  `a i` of one box radius `A`, `𝔼 |∑ c_i x_{a i}|^p ≤ (K A p · ε)^p` once
  `|∑ c_i f_{a i}| ≤ ε` on the cube `[-A, A]^d` (the lattice field is linear and reads its test
  only on its cube, `latticeField_moment_le`, then Fatou along the weak limit);
* `eLpNorm_combo_le`: the same as an `Lᵖ` bound `‖∑ c_i x_{a i}‖_p ≤ K A p · ε`;
* `smeared hT hA g`: for a supported-dense family (`IsSuppDense`), the smeared field of a continuous
  test `g` supported in its cube `[-A, A]^d` and in the closed positive half: the a.e. limit of
  `x_{j_n}` along family tests `f_{j_n} → g` uniformly on the cube;
* `eLpNorm_sub_smeared_le`: **its characterisation**: `‖x_j - X(g)‖_p ≤ K A p · ε` for every family
  index `j` of radius `A` with `|f_j - g| ≤ ε` on the cube;
* `memLp_smeared`: `X(g)` has every finite moment.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.LawL4

open Filter Topology MeasureTheory Set
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing
open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open MeasureTheory.Lp
open scoped ENNReal

variable {d : ℕ}

/-! ## The lattice field of a combination -/

/-- The moment constant `K A p = 2 √(8 (8A+2)^d (2A+1)^d p)` of the sup-norm bound. -/
noncomputable def momK (d A : ℕ) (p : ℝ) : ℝ :=
  2 * Real.sqrt (8 * ((4 * (2 * A) + 2 : ℕ) : ℝ) ^ d * ((2 * A + 1 : ℕ) : ℝ) ^ d * p)

theorem momK_nonneg (d A : ℕ) (p : ℝ) : 0 ≤ momK d A p := by unfold momK; positivity

theorem momK_pos (d A : ℕ) {p : ℝ} (hp : 0 < p) : 0 < momK d A p := by
  unfold momK
  have h1 : (0 : ℝ) < ((4 * (2 * A) + 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have h2 : (0 : ℝ) < ((2 * A + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have : 0 < Real.sqrt (8 * ((4 * (2 * A) + 2 : ℕ) : ℝ) ^ d * ((2 * A + 1 : ℕ) : ℝ) ^ d * p) :=
    Real.sqrt_pos.2 (by positivity)
  positivity

theorem latticeField_zero (A n : ℕ) (ω : ConfigSpace (Site d)) :
    latticeField d A n (0 : (Fin d → ℝ) → ℝ) ω = 0 := by
  have h := latticeField_smul A n 0 (0 : (Fin d → ℝ) → ℝ) ω
  simpa using h

/-- The lattice field is linear in the test. -/
theorem latticeField_sum (A n : ℕ) {m : ℕ} (c : Fin m → ℝ) (f : Fin m → (Fin d → ℝ) → ℝ)
    (ω : ConfigSpace (Site d)) :
    latticeField d A n (∑ i, c i • f i) ω = ∑ i, c i * latticeField d A n (f i) ω := by
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simpa using latticeField_zero A n ω
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, latticeField_add, latticeField_smul, ih]

/-- **Lattice sup-norm moment bound** for a test that is small on its cube: for `n ≥ 2`,
`p ≥ 1`, `𝔼 |Φ_n^A(h)|^p ≤ (K A p ε)^p` once `|h| ≤ ε` on `[-A, A]^d`. -/
theorem latticeField_moment_le_cube (hd : 2 < d) (A : ℕ) {n : ℕ} (hn : 2 ≤ n)
    {h : (Fin d → ℝ) → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hh : ∀ z ∈ Law.cube d A, |h z| ≤ ε) {p : ℝ}
    (hp : 1 ≤ p) :
    ∫ ω, |latticeField d A n h ω| ^ p ∂(critFree d) ≤ (momK d A p * ε) ^ p := by
  set h' : (Fin d → ℝ) → ℝ := fun z => h (cubeClamp A z)
  have hcongr : ∀ ω, latticeField d A n h ω = latticeField d A n h' ω := fun ω =>
    latticeField_congr_cube (by omega) (fun z hz => by simp only [h', cubeClamp_of_mem hz]) ω
  have hM : ∀ y, |h' y| ≤ ε := fun y => hh _ (cubeClamp_mem A y)
  have h1 := latticeField_moment_le hd A hn hM (by linarith : 0 < p)
  simp only [← hcongr] at h1
  refine h1.trans ?_
  set s := Real.sqrt (8 * ((4 * (2 * A) + 2 : ℕ) : ℝ) ^ d * ((2 * A + 1 : ℕ) : ℝ) ^ d * p)
  have hs : 0 ≤ s * ε := mul_nonneg (Real.sqrt_nonneg _) hε
  have h2 : (2 : ℝ) ≤ 2 ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
  calc 2 * (s * ε) ^ p ≤ 2 ^ p * (s * ε) ^ p :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hs p)
    _ = (momK d A p * ε) ^ p := by
        rw [← Real.mul_rpow (by norm_num) hs, momK, mul_assoc]

/-! ## The bound on the limit law -/

variable (T : TestFamily d) (hd : 2 < d)

theorem contEval (j : ℕ) : Continuous fun x : ℕ → ℝ => x j := continuous_apply j

theorem continuous_combo {m : ℕ} (c : Fin m → ℝ) (a : Fin m → ℕ) :
    Continuous fun x : ℕ → ℝ => ∑ i, c i * x (a i) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply (a i))

/-- **The sup-norm moment bound on the limit law** for a combination of family coordinates of one
box radius. -/
theorem lintegral_abs_combo_rpow_le [MomentScales d] {A : ℕ} {m : ℕ} (c : Fin m → ℝ) (a : Fin m → ℕ)
    (hA : ∀ i, T.A (a i) = A) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ∀ z ∈ Law.cube d A, |∑ i, c i * T.f (a i) z| ≤ ε) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x, ENNReal.ofReal (|∑ i, c i * x (a i)| ^ p) ∂(isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal ((momK d A p * ε) ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  have hcont : Continuous fun x : ℕ → ℝ => |∑ i, c i * x (a i)| ^ p :=
    (continuous_combo c a).abs.rpow_const fun _ => Or.inr hp0
  refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μs := fun n => (latticeLaw T (lawSubseq T hd n) : Measure (ℕ → ℝ))) hcont
    (fun x => by positivity)
    fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto (tendsto_lawSubseq T hd) hG
    ).trans ?_
  refine liminf_le_of_frequently_le (Eventually.of_forall fun n => ?_).frequently
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_latticeLaw T _ hcont)
    (Eventually.of_forall fun x => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_latticeLaw T _ hcont]
  have hsum : ∀ ω, ∑ i, c i * latticeVec T (lawSubseq T hd n) ω (a i) =
      latticeField d A (lawSubseq T hd n) (∑ i, c i • T.f (a i)) ω := fun ω => by
    rw [latticeField_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [latticeVec, hA i]
  simp only [hsum]
  refine latticeField_moment_le_cube hd A (two_le_lawSubseq T hd n) hε (fun z hz => ?_) hp
  simpa [Finset.sum_apply, smul_eq_mul] using hsmall z hz

/-- The same bound as an `Lᵖ` bound, `p` a natural number `≥ 1`. -/
theorem eLpNorm_combo_le [MomentScales d] {A : ℕ} {m : ℕ} (c : Fin m → ℝ) (a : Fin m → ℕ)
    (hA : ∀ i, T.A (a i) = A) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ∀ z ∈ Law.cube d A, |∑ i, c i * T.f (a i) z| ≤ ε) {p : ℕ} (hp : 1 ≤ p) :
    eLpNorm (fun x : ℕ → ℝ => ∑ i, c i * x (a i)) p (isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (momK d A p * ε) := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hKε : 0 ≤ momK d A p * ε := mul_nonneg (momK_nonneg _ _ _) hε
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 (ENNReal.natCast_ne_top p)
    (continuous_combo c a).aestronglyMeasurable]
  simp only [ENNReal.toReal_natCast]
  have hl : ∫⁻ x, ‖∑ i, c i * x (a i)‖ₑ ^ (p : ℝ) ∂(isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal ((momK d A p * ε) ^ (p : ℝ)) := by
    refine (lintegral_mono fun x => ?_).trans
      (lintegral_abs_combo_rpow_le T hd c a hA hε hsmall hpr)
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]
  calc (∫⁻ x, ‖∑ i, c i * x (a i)‖ₑ ^ (p : ℝ) ∂(isingLaw T hd : Measure (ℕ → ℝ))) ^ (1 / (p : ℝ))
      ≤ (ENNReal.ofReal ((momK d A p * ε) ^ (p : ℝ))) ^ (1 / (p : ℝ)) :=
        ENNReal.rpow_le_rpow hl (by positivity)
    _ = ENNReal.ofReal (momK d A p * ε) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hKε _) (by positivity),
          ← Real.rpow_mul hKε, mul_one_div_cancel (by linarith), Real.rpow_one]

/-- Two indices: `‖x_a - x_b‖_p ≤ K A p ε` once `|f_a - f_b| ≤ ε` on the cube. -/
theorem eLpNorm_sub_eval_le [MomentScales d]
    {A : ℕ} {a b : ℕ} (ha : T.A a = A) (hb : T.A b = A) {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ∀ z ∈ Law.cube d A, |T.f a z - T.f b z| ≤ ε) {p : ℕ} (hp : 1 ≤ p) :
    eLpNorm (fun x : ℕ → ℝ => x a - x b) p (isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (momK d A p * ε) := by
  have h := eLpNorm_combo_le T hd (A := A) (m := 2) ![1, -1] ![a, b]
    (fun i => by fin_cases i <;> simp [ha, hb]) hε
    (fun z hz => by simpa [Fin.sum_univ_two, sub_eq_add_neg] using hsmall z hz) hp
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using h

/-- Every family coordinate has every finite moment. -/
theorem memLp_eval [MomentScales d] (j : ℕ) (p : ℕ) :
    MemLp (fun x : ℕ → ℝ => x j) p (isingLaw T hd : Measure (ℕ → ℝ)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [Nat.cast_zero]
    exact memLp_zero_iff_aestronglyMeasurable.2 (contEval j).aestronglyMeasurable
  refine memLp_iff.2 ?_
  have h := eLpNorm_combo_le T hd (A := T.A j) (m := 1) ![1] ![j]
    (fun i => by fin_cases i; rfl)
    (ε := T.bound j) (T.bound_nonneg j)
    (fun z _ => by simpa using T.abs_le_bound j z) hp
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul] at h
  exact h.trans_lt ENNReal.ofReal_lt_top

/-! ## The smeared field of a box test -/

variable {Rs : LatticeReflection.SiteReflection d} {ρ : RealReflection Rs} {T hd}

/-- **A supported-dense test family**: every continuous test supported in `[-A, A]^d` and in the
closed positive half is a uniform limit (on all of `ℝ^d`) of family tests of box radius `A` that are
supported in their box and in the positive half. -/
def IsSuppDense (T : TestFamily d) (ρ : RealReflection Rs) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∀ g : (Fin d → ℝ) → ℝ, Continuous g → (∀ z, g z ≠ 0 → 0 ≤ ρ.L z) →
    SupportedIn (A : ℝ) g → ∀ ε : ℝ, 0 < ε → ∃ j, T.A j = A ∧
      (∀ z, T.f j z ≠ 0 → 0 ≤ ρ.L z) ∧ SupportedIn (A : ℝ) (T.f j) ∧ ∀ z, |T.f j z - g z| ≤ ε

/-- The approximating family indices: `T.A j = A`, positive-half support, and `|f_j - g| ≤ 2^{-n}`
on the cube. -/
theorem exists_fieldIdx (hT : IsSuppDense T ρ) {A : ℕ} (hA : 1 ≤ A) {g : (Fin d → ℝ) → ℝ}
    (hg : Continuous g) (hs : ∀ z, g z ≠ 0 → 0 ≤ ρ.L z)
    (hsupp : SupportedIn (A : ℝ) g) (n : ℕ) :
    ∃ j, T.A j = A ∧ (∀ z, T.f j z ≠ 0 → 0 ≤ ρ.L z) ∧
      ∀ z ∈ Law.cube d A, |T.f j z - g z| ≤ (1 / 2 : ℝ) ^ n :=
  let ⟨j, h1, h2, _, h3⟩ := hT A hA g hg hs hsupp _ (by positivity)
  ⟨j, h1, h2, fun z _ => h3 z⟩

/-- The `n`-th approximating index. -/
noncomputable def fieldIdx (hT : IsSuppDense T ρ) {A : ℕ} (hA : 1 ≤ A) {g : (Fin d → ℝ) → ℝ}
    (hg : Continuous g) (hs : ∀ z, g z ≠ 0 → 0 ≤ ρ.L z)
    (hsupp : SupportedIn (A : ℝ) g) (n : ℕ) : ℕ :=
  (exists_fieldIdx hT hA hg hs hsupp n).choose

theorem fieldIdx_spec (hT : IsSuppDense T ρ) {A : ℕ} (hA : 1 ≤ A) {g : (Fin d → ℝ) → ℝ}
    (hg : Continuous g) (hs : ∀ z, g z ≠ 0 → 0 ≤ ρ.L z)
    (hsupp : SupportedIn (A : ℝ) g) (n : ℕ) :
    T.A (fieldIdx hT hA hg hs hsupp n) = A ∧
      (∀ z, T.f (fieldIdx hT hA hg hs hsupp n) z ≠ 0 → 0 ≤ ρ.L z) ∧
      ∀ z ∈ Law.cube d A, |T.f (fieldIdx hT hA hg hs hsupp n) z - g z| ≤ (1 / 2 : ℝ) ^ n :=
  (exists_fieldIdx hT hA hg hs hsupp n).choose_spec

/-- **The smeared field** `X(g)` on the limit law: the pointwise limit of `x_{j_n}` (it exists
almost everywhere, `tendsto_smeared`). -/
noncomputable def smeared (hT : IsSuppDense T ρ) {A : ℕ} (hA : 1 ≤ A) {g : (Fin d → ℝ) → ℝ}
    (hg : Continuous g) (hs : ∀ z, g z ≠ 0 → 0 ≤ ρ.L z)
    (hsupp : SupportedIn (A : ℝ) g) (x : ℕ → ℝ) : ℝ :=
  limUnder atTop fun n => x (fieldIdx hT hA hg hs hsupp n)

theorem sub_le_two_pow {g a b : ℝ} {n m : ℕ} (hn : |a - g| ≤ (1 / 2 : ℝ) ^ n)
    (hm : |b - g| ≤ (1 / 2 : ℝ) ^ m) {N : ℕ} (hNn : N ≤ n) (hNm : N ≤ m) :
    |a - b| ≤ 2 * (1 / 2 : ℝ) ^ N := by
  have h1 : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hNn
  have h2 : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hNm
  have := abs_sub_le a g b
  rw [abs_sub_comm g b] at this
  linarith

theorem tendsto_smeared [MomentScales d]
    (hT : IsSuppDense T ρ) {A : ℕ} (hA : 1 ≤ A) {g : (Fin d → ℝ) → ℝ}
    (hg : Continuous g) (hs : ∀ z, g z ≠ 0 → 0 ≤ ρ.L z)
    (hsupp : SupportedIn (A : ℝ) g) :
    ∀ᵐ x ∂(isingLaw T hd : Measure (ℕ → ℝ)),
      Tendsto (fun n => x (fieldIdx hT hA hg hs hsupp n)) atTop
        (𝓝 (smeared hT hA hg hs hsupp x)) := by
  set j := fieldIdx hT hA hg hs hsupp
  have hj := fieldIdx_spec hT hA hg hs hsupp
  set B : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal (momK d A 1 * (4 * (1 / 2 : ℝ) ^ N))
  have hB : ∑' i, B i ≠ ∞ := by
    have hsum : Summable fun N : ℕ => momK d A 1 * (4 * (1 / 2 : ℝ) ^ N) :=
      (summable_geometric_two.mul_left 4).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => by
      have := momK_nonneg d A 1; positivity) hsum]
    exact ENNReal.ofReal_ne_top
  have hcau : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eLpNorm ((fun n (x : ℕ → ℝ) => x (j n)) n - (fun n (x : ℕ → ℝ) => x (j n)) m) 1
        (isingLaw T hd : Measure (ℕ → ℝ)) < B N := by
    intro N n m hn hm
    have hle := eLpNorm_sub_eval_le T hd (hj n).1 (hj m).1 (ε := 2 * (1 / 2 : ℝ) ^ N)
      (by positivity) (fun z hz => sub_le_two_pow ((hj n).2.2 z hz) ((hj m).2.2 z hz) hn hm)
      (p := 1) le_rfl
    refine (lt_of_le_of_lt (by simpa [Pi.sub_def] using hle) ?_)
    refine (ENNReal.ofReal_lt_ofReal_iff ?_).2 ?_
    · have := momK_pos d A (p := 1) one_pos
      positivity
    · have := momK_pos d A (p := 1) one_pos
      have : (0 : ℝ) < (2 ^ N)⁻¹ := by positivity
      simp only [one_div, inv_pow, Nat.cast_one] at *
      nlinarith
  have h := ae_tendsto_of_cauchy_eLpNorm (p := 1)
    (fun n => (contEval (j n)).aestronglyMeasurable) le_rfl hB (by simpa using hcau)
  filter_upwards [h] with x ⟨l, hl⟩
  exact hl.trans (by rw [smeared, hl.limUnder_eq])

theorem aestronglyMeasurable_smeared [MomentScales d] (hT : IsSuppDense T ρ) {A : ℕ} (hA : 1 ≤ A)
    {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) (hs : ∀ z, g z ≠ 0 → 0 ≤ ρ.L z)
    (hsupp : SupportedIn (A : ℝ) g) :
    AEStronglyMeasurable (smeared hT hA hg hs hsupp) (isingLaw T hd : Measure (ℕ → ℝ)) :=
  aestronglyMeasurable_of_tendsto_ae _
    (fun n => (contEval (fieldIdx hT hA hg hs hsupp n)).aestronglyMeasurable)
    (tendsto_smeared hT hA hg hs hsupp)

/-- **The characterisation of the smeared field**: `‖x_j - X(g)‖_p ≤ K A p ε` for every family
index `j` of box radius `A` with `|f_j - g| ≤ ε` on the cube. -/
theorem eLpNorm_sub_smeared_le [MomentScales d] (hT : IsSuppDense T ρ) {A : ℕ} (hA : 1 ≤ A)
    {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) (hs : ∀ z, g z ≠ 0 → 0 ≤ ρ.L z)
    (hsupp : SupportedIn (A : ℝ) g) {i : ℕ}
    (hi : T.A i = A) {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ∀ z ∈ Law.cube d A, |T.f i z - g z| ≤ ε)
    {p : ℕ} (hp : 1 ≤ p) :
    eLpNorm (fun x => x i - smeared hT hA hg hs hsupp x) p (isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (momK d A p * ε) := by
  set j := fieldIdx hT hA hg hs hsupp
  have hj := fieldIdx_spec hT hA hg hs hsupp
  have hlim : ∀ᵐ x ∂(isingLaw T hd : Measure (ℕ → ℝ)),
      Tendsto (fun n => x i - x (j n)) atTop (𝓝 (x i - smeared hT hA hg hs hsupp x)) :=
    (tendsto_smeared hT hA hg hs hsupp).mono fun x hx => tendsto_const_nhds.sub hx
  refine (eLpNorm_lim_le_liminf_eLpNorm (p := p)
    (fun n => ((contEval i).sub (contEval (j n))).aestronglyMeasurable) _
    (((contEval i).aestronglyMeasurable).sub
      (aestronglyMeasurable_smeared hT hA hg hs hsupp))
    hlim).trans ?_
  have hK := momK_nonneg d A p
  have hbd : ∀ n, eLpNorm (fun x : ℕ → ℝ => x i - x (j n)) p (isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (momK d A p * (ε + (1 / 2 : ℝ) ^ n)) := fun n =>
    eLpNorm_sub_eval_le T hd hi (hj n).1 (by positivity) (fun z hz => by
      have h1 := hsmall z hz
      have h2 := (hj n).2.2 z hz
      have := abs_sub_le (T.f i z) (g z) (T.f (j n) z)
      rw [abs_sub_comm (g z)] at this
      linarith) hp
  have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (momK d A p * (ε + (1 / 2 : ℝ) ^ n))) atTop
      (𝓝 (ENNReal.ofReal (momK d A p * ε))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)
    simpa using (h0.const_add ε).const_mul (momK d A p)
  calc atTop.liminf (fun n => eLpNorm (fun x : ℕ → ℝ => x i - x (j n)) p
        (isingLaw T hd : Measure (ℕ → ℝ)))
      ≤ atTop.liminf (fun n : ℕ => ENNReal.ofReal (momK d A p * (ε + (1 / 2 : ℝ) ^ n))) :=
        liminf_le_liminf (Eventually.of_forall hbd)
    _ = ENNReal.ofReal (momK d A p * ε) := htend.liminf_eq

/-- The smeared field has every finite moment. -/
theorem memLp_smeared [MomentScales d] (hT : IsSuppDense T ρ) {A : ℕ} (hA : 1 ≤ A)
    {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) (hs : ∀ z, g z ≠ 0 → 0 ≤ ρ.L z)
    (hsupp : SupportedIn (A : ℝ) g) (p : ℕ) :
    MemLp (smeared hT hA hg hs hsupp) p (isingLaw T hd : Measure (ℕ → ℝ)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [Nat.cast_zero]
    exact memLp_zero_iff_aestronglyMeasurable.2 (aestronglyMeasurable_smeared hT hA hg hs hsupp)
  set i := fieldIdx hT hA hg hs hsupp 0
  have hi := fieldIdx_spec hT hA hg hs hsupp 0
  have h1 : MemLp (fun x => x i - smeared hT hA hg hs hsupp x) p
      (isingLaw T hd : Measure (ℕ → ℝ)) :=
    memLp_iff.2 ((eLpNorm_sub_smeared_le hT hA hg hs hsupp hi.1 (by positivity) hi.2.2 hp).trans_lt
        ENNReal.ofReal_lt_top)
  have h2 := (memLp_eval T hd i p).sub h1
  have he : ((fun x : ℕ → ℝ => x i) - fun x => x i - smeared hT hA hg hs hsupp x) =
      smeared hT hA hg hs hsupp := by
    funext x; simp
  rwa [he] at h2

end StatMech.Ising.Scaling.LawL4
