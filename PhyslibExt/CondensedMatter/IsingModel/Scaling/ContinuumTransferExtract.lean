/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferLattice

/-!
# Extraction of Moment Limits

Rung T2 of the continuum transfer (Qiu, arXiv:2612.26587, `prop:transfer`): along a subsequence of
scales, every mixed test moment of the rescaled critical field converges. Qiu obtains this from
tightness in `H^{-s}_loc`; here the limit is carried by its moments, and tightness is replaced by
uniform local moment bounds, `L^{2m}` equicontinuity in the test and a diagonal argument.

## Abstract part
* `GoodFamily Y`: a family `Y n x` (`n : ℕ`, `x` in a topological space) of bounded random
  variables whose even moments are bounded uniformly in `n` near every `x`, and with
  `∫ (Y n x - Y n y)^{2m} → 0` as `y → x`, uniformly in `n`.
* `GoodFamily.mul`: products of good families are good (on the product space).
* `goodFamily_prod`: so are the `k`-fold products `∏ i, Y n (x i)` on `Fin k → X`.
* `exists_subseq_tendsto_of_countable`: bounded sequences indexed by a countable set have a
  subsequence converging at every index (sequential compactness of `∏ [-B_i, B_i]`).
* `tendsto_of_equicontinuous_of_dense`: equicontinuity spreads convergence from a dense set.
* `exists_subseq_mixedMoment_tendsto`: for a good family on a separable space, one subsequence
  makes every mixed moment `∫ ∏_{i<k} Y n (x i)` converge, for all `k` and all `x`.

## The critical Ising field
Tests are pairs `(A, g)` with `g ∈ C([-1,1]^d, ℝ)`; the field is `Φ_n(f)` for
`f(y) = g(y / A)` (clamped), so `C([-1,1]^d, ℝ)` (separable) carries the tests of `[-A, A]^d`.
* `testField_restrictTest`: for continuous `f` and `A ≥ 1` the test field of `(A, f(A ·))` is
  `latticeField d A n f`.
* `goodFamily_testField`: the shifted field `n ↦ Φ_{n+2}` is good (from T1).
* `exists_subseq_ising_moments_tendsto`: Qiu's "all mixed test moments converge along each
  convergent subsequence", in the form: there is one subsequence along which all of them converge.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open MeasureTheory Filter Topology Set

/-! ## A. Good families of random variables -/

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Bounded measurable random variables `Y n x`, with even moments bounded uniformly in `n` near
every point, and `L^{2m}`-equicontinuous in `x` uniformly in `n`. -/
structure GoodFamily {X : Type*} [TopologicalSpace X] (Y : ℕ → X → Ω → ℝ) (μ : Measure Ω) :
    Prop where
  meas : ∀ n x, AEStronglyMeasurable (Y n x) μ
  bdd : ∀ n x, ∃ C, ∀ ω, |Y n x ω| ≤ C
  mom : ∀ m x, ∃ B, ∀ᶠ y in 𝓝 x, ∀ n, ∫ ω, Y n y ω ^ (2 * m) ∂μ ≤ B
  cont : ∀ m, 1 ≤ m → ∀ x, ∀ ε, 0 < ε →
    ∀ᶠ y in 𝓝 x, ∀ n, ∫ ω, (Y n x ω - Y n y ω) ^ (2 * m) ∂μ ≤ ε

omit [IsProbabilityMeasure μ] in
lemma integrable_of_bdd {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {C : ℝ}
    (hC : ∀ ω, |f ω| ≤ C) [IsFiniteMeasure μ] : Integrable f μ :=
  Integrable.of_bound hf C (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC ω)

/-- `u w ≤ (t u² + w² / t) / 2` for `t > 0`. -/
lemma mul_le_young {t : ℝ} (ht : 0 < t) (u w : ℝ) : u * w ≤ (t * u ^ 2 + w ^ 2 / t) / 2 := by
  have h : 0 ≤ (t * u - w) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
  have e : (t * u - w) ^ 2 / t = t * u ^ 2 + w ^ 2 / t - 2 * (u * w) := by
    field_simp; ring
  linarith

/-- Even powers of a sum: `(a + b)^{2m} ≤ 2^{2m-1} (a^{2m} + b^{2m})`. -/
lemma add_pow_even_le (a b : ℝ) (m : ℕ) :
    (a + b) ^ (2 * m) ≤ 2 ^ (2 * m - 1) * (a ^ (2 * m) + b ^ (2 * m)) := by
  have he : Even (2 * m) := even_two_mul m
  rw [← he.pow_abs (a + b), ← he.pow_abs a, ← he.pow_abs b]
  calc |a + b| ^ (2 * m) ≤ (|a| + |b|) ^ (2 * m) :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_add_le a b) _
    _ ≤ _ := add_pow_le (abs_nonneg _) (abs_nonneg _) _

lemma GoodFamily.integrable_pow {X : Type*} [TopologicalSpace X] {Y : ℕ → X → Ω → ℝ}
    (hY : GoodFamily Y μ) (n : ℕ) (x : X) (k : ℕ) : Integrable (fun ω => Y n x ω ^ k) μ := by
  obtain ⟨C, hC⟩ := hY.bdd n x
  refine integrable_of_bdd ((hY.meas n x).pow k) (C := C ^ k) fun ω => ?_
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) k

/-- `∫ u w ≤ (t ∫ u² + ∫ w² / t) / 2` for bounded measurable `u, w`. -/
lemma integral_mul_le_young {u w : Ω → ℝ} (hu : AEStronglyMeasurable u μ)
    (hw : AEStronglyMeasurable w μ) {Cu Cw : ℝ} (hCu : ∀ ω, |u ω| ≤ Cu) (hCw : ∀ ω, |w ω| ≤ Cw)
    {t : ℝ} (ht : 0 < t) :
    ∫ ω, u ω * w ω ∂μ ≤ (t * ∫ ω, u ω ^ 2 ∂μ + (∫ ω, w ω ^ 2 ∂μ) / t) / 2 := by
  have i1 : Integrable (fun ω => u ω * w ω) μ := integrable_of_bdd (hu.mul hw)
    (C := Cu * Cw) fun ω => by
      rw [abs_mul]; exact mul_le_mul (hCu ω) (hCw ω) (abs_nonneg _) ((abs_nonneg _).trans (hCu ω))
  have i2 : Integrable (fun ω => u ω ^ 2) μ := integrable_of_bdd (hu.pow 2) (C := Cu ^ 2)
    fun ω => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCu ω) 2
  have i3 : Integrable (fun ω => w ω ^ 2) μ := integrable_of_bdd (hw.pow 2) (C := Cw ^ 2)
    fun ω => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCw ω) 2
  calc ∫ ω, u ω * w ω ∂μ ≤ ∫ ω, (t * u ω ^ 2 + w ω ^ 2 / t) / 2 ∂μ :=
        integral_mono i1 (((i2.const_mul t).add (i3.div_const t)).div_const 2)
          fun ω => mul_le_young ht _ _
    _ = _ := by
        rw [integral_div, integral_add (i2.const_mul t) (i3.div_const t), integral_const_mul,
          integral_div]

/-- A bounded, almost everywhere strongly measurable random variable. -/
def BddRV (μ : Measure Ω) (f : Ω → ℝ) : Prop := AEStronglyMeasurable f μ ∧ ∃ C, ∀ ω, |f ω| ≤ C

omit [IsProbabilityMeasure μ] in
lemma BddRV.mul {f g : Ω → ℝ} (hf : BddRV μ f) (hg : BddRV μ g) :
    BddRV μ (fun ω => f ω * g ω) := by
  obtain ⟨hfm, C, hC⟩ := hf
  obtain ⟨hgm, D, hD⟩ := hg
  exact ⟨hfm.mul hgm, C * D, fun ω => by
    rw [abs_mul]; exact mul_le_mul (hC ω) (hD ω) (abs_nonneg _) ((abs_nonneg _).trans (hC ω))⟩

omit [IsProbabilityMeasure μ] in
lemma BddRV.sub {f g : Ω → ℝ} (hf : BddRV μ f) (hg : BddRV μ g) :
    BddRV μ (fun ω => f ω - g ω) := by
  obtain ⟨hfm, C, hC⟩ := hf
  obtain ⟨hgm, D, hD⟩ := hg
  exact ⟨hfm.sub hgm, C + D, fun ω => (abs_sub _ _).trans (add_le_add (hC ω) (hD ω))⟩

omit [IsProbabilityMeasure μ] in
lemma BddRV.pow {f : Ω → ℝ} (hf : BddRV μ f) (k : ℕ) : BddRV μ (fun ω => f ω ^ k) := by
  obtain ⟨hfm, C, hC⟩ := hf
  exact ⟨hfm.pow k, C ^ k, fun ω => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) k⟩

omit [IsProbabilityMeasure μ] in
lemma BddRV.const_mul {f : Ω → ℝ} (hf : BddRV μ f) (c : ℝ) : BddRV μ (fun ω => c * f ω) := by
  obtain ⟨hfm, C, hC⟩ := hf
  exact ⟨hfm.const_mul c, |c| * C, fun ω => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC ω) (abs_nonneg _)⟩

omit [IsProbabilityMeasure μ] in
lemma BddRV.add {f g : Ω → ℝ} (hf : BddRV μ f) (hg : BddRV μ g) :
    BddRV μ (fun ω => f ω + g ω) := by
  obtain ⟨hfm, C, hC⟩ := hf
  obtain ⟨hgm, D, hD⟩ := hg
  exact ⟨hfm.add hgm, C + D, fun ω => (abs_add_le _ _).trans (add_le_add (hC ω) (hD ω))⟩

lemma BddRV.integrable {f : Ω → ℝ} (hf : BddRV μ f) : Integrable f μ :=
  integrable_of_bdd hf.1 hf.2.choose_spec

omit [IsProbabilityMeasure μ] in
lemma GoodFamily.bddRV {X : Type*} [TopologicalSpace X] {Y : ℕ → X → Ω → ℝ}
    (hY : GoodFamily Y μ) (n : ℕ) (x : X) : BddRV μ (Y n x) := ⟨hY.meas n x, hY.bdd n x⟩

/-- The `L^{2m}` continuity estimate for a product. -/
lemma cont_mul_aux {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    {Y : ℕ → X → Ω → ℝ} {Z : ℕ → X' → Ω → ℝ} (hY : GoodFamily Y μ) (hZ : GoodFamily Z μ)
    {m : ℕ} (hm : 1 ≤ m) (x : X) (x' : X') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 (x, x'), ∀ n,
      ∫ ω, (Y n x ω * Z n x' ω - Y n q.1 ω * Z n q.2 ω) ^ (2 * m) ∂μ ≤ ε := by
  obtain ⟨B1, hB1⟩ := hY.mom (2 * m) x
  obtain ⟨B2, hB2⟩ := hZ.mom (2 * m) x'
  have hB2c := hB2.self_of_nhds
  set c : ℝ := 2 ^ (2 * m - 1)
  have hc : 0 < c := by positivity
  set K : ℝ := |B1| + |B2| + 1
  have hK : 0 < K := by positivity
  set t : ℝ := c * K / ε
  have ht : 0 < t := by positivity
  set δ : ℝ := ε / (2 * c * t)
  have hδ : 0 < δ := by positivity
  have h1 := hY.cont (2 * m) (by omega) x δ hδ
  have h2 := hZ.cont (2 * m) (by omega) x' δ hδ
  filter_upwards [(hB1.and h1).prod_nhds h2] with q hq n
  obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
  set a := Y n x; set a' := Y n q.1; set b := Z n x'; set b' := Z n q.2
  have ha := hY.bddRV n x; have ha' := hY.bddRV n q.1
  have hb := hZ.bddRV n x'; have hb' := hZ.bddRV n q.2
  have hu1 := (ha.sub ha').pow (2 * m)
  have hw1 := hb.pow (2 * m)
  have hu2 := (hb.sub hb').pow (2 * m)
  have hw2 := ha'.pow (2 * m)
  have hpt : ∀ ω, (a ω * b ω - a' ω * b' ω) ^ (2 * m) ≤
      c * ((a ω - a' ω) ^ (2 * m) * b ω ^ (2 * m) +
        (b ω - b' ω) ^ (2 * m) * a' ω ^ (2 * m)) := fun ω => by
    have e : a ω * b ω - a' ω * b' ω = (a ω - a' ω) * b ω + a' ω * (b ω - b' ω) := by ring
    rw [e]
    refine (add_pow_even_le _ _ m).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow]; ring
  have Y1 := integral_mul_le_young hu1.1 hw1.1 hu1.2.choose_spec hw1.2.choose_spec ht
  have Y2 := integral_mul_le_young hu2.1 hw2.1 hu2.2.choose_spec hw2.2.choose_spec ht
  have e4 : ∀ f : Ω → ℝ, (fun ω => (f ω ^ (2 * m)) ^ 2) = fun ω => f ω ^ (2 * (2 * m)) := by
    intro f; funext ω; ring
  simp only [e4] at Y1 Y2
  have i1 := (hu1.mul hw1).integrable
  have i2 := (hu2.mul hw2).integrable
  have hnn : 0 ≤ᵐ[μ] fun ω => (a ω * b ω - a' ω * b' ω) ^ (2 * m) :=
    Eventually.of_forall fun ω => (even_two_mul m).pow_nonneg _
  calc ∫ ω, (a ω * b ω - a' ω * b' ω) ^ (2 * m) ∂μ
      ≤ ∫ ω, c * ((a ω - a' ω) ^ (2 * m) * b ω ^ (2 * m) +
          (b ω - b' ω) ^ (2 * m) * a' ω ^ (2 * m)) ∂μ :=
        integral_mono_of_nonneg hnn ((i1.add i2).const_mul c) (Eventually.of_forall hpt)
    _ = c * ((∫ ω, (a ω - a' ω) ^ (2 * m) * b ω ^ (2 * m) ∂μ) +
          ∫ ω, (b ω - b' ω) ^ (2 * m) * a' ω ^ (2 * m) ∂μ) := by
        rw [integral_const_mul, integral_add i1 i2]
    _ ≤ c * ((t * δ + B2 / t) / 2 + (t * δ + B1 / t) / 2) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (Y1.trans ?_) (Y2.trans ?_)) hc.le
        · gcongr
          · exact hq2 n
          · exact hB2c n
        · gcongr
          · exact hq3 n
          · exact hq1 n
    _ ≤ ε := by
        have hB : B1 + B2 ≤ K := by
          simp only [K]; linarith [le_abs_self B1, le_abs_self B2]
        have e1 : c * (t * δ) = ε / 2 := by
          simp only [δ]; field_simp
        have e2 : c * ((B1 + B2) / t) ≤ ε := by
          simp only [t]
          rw [div_div_eq_mul_div, mul_div_assoc', div_le_iff₀ (by positivity)]
          have : c * (B1 + B2) * ε ≤ c * K * ε :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hc.le) hε.le
          linarith
        have e3 : c * ((t * δ + B2 / t) / 2 + (t * δ + B1 / t) / 2) =
            c * (t * δ) + c * ((B1 + B2) / t) / 2 := by ring
        rw [e3, e1]; linarith

/-- Products of good families are good. -/
theorem GoodFamily.mul {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    {Y : ℕ → X → Ω → ℝ} {Z : ℕ → X' → Ω → ℝ} (hY : GoodFamily Y μ) (hZ : GoodFamily Z μ) :
    GoodFamily (fun n (p : X × X') ω => Y n p.1 ω * Z n p.2 ω) μ where
  meas n p := (hY.meas n p.1).mul (hZ.meas n p.2)
  bdd n p := by
    obtain ⟨C, hC⟩ := hY.bdd n p.1
    obtain ⟨D, hD⟩ := hZ.bdd n p.2
    exact ⟨C * D, fun ω => by
      rw [abs_mul]; exact mul_le_mul (hC ω) (hD ω) (abs_nonneg _) ((abs_nonneg _).trans (hC ω))⟩
  mom m p := by
    obtain ⟨B, hB⟩ := hY.mom (2 * m) p.1
    obtain ⟨B', hB'⟩ := hZ.mom (2 * m) p.2
    refine ⟨(B + B') / 2, ?_⟩
    have h := hB.prod_nhds hB'
    rw [← Prod.mk.eta (p := p)]
    filter_upwards [h] with q hq n
    have hpt : ∀ ω, (Y n q.1 ω * Z n q.2 ω) ^ (2 * m) ≤
        (Y n q.1 ω ^ (2 * (2 * m)) + Z n q.2 ω ^ (2 * (2 * m))) / 2 := fun ω => by
      have := two_mul_le_add_sq (Y n q.1 ω ^ (2 * m)) (Z n q.2 ω ^ (2 * m))
      rw [mul_pow]
      have e1 : (Y n q.1 ω ^ (2 * m)) ^ 2 = Y n q.1 ω ^ (2 * (2 * m)) := by ring
      have e2 : (Z n q.2 ω ^ (2 * m)) ^ 2 = Z n q.2 ω ^ (2 * (2 * m)) := by ring
      rw [e1, e2] at this; linarith
    have i1 := hY.integrable_pow n q.1 (2 * (2 * m))
    have i2 := hZ.integrable_pow n q.2 (2 * (2 * m))
    have i0 : Integrable (fun ω => (Y n q.1 ω * Z n q.2 ω) ^ (2 * m)) μ := by
      simp_rw [mul_pow]
      obtain ⟨C, hC⟩ := hY.bdd n q.1
      obtain ⟨D, hD⟩ := hZ.bdd n q.2
      refine integrable_of_bdd (((hY.meas n q.1).pow _).mul ((hZ.meas n q.2).pow _))
        (C := C ^ (2 * m) * D ^ (2 * m)) fun ω => ?_
      rw [abs_mul, abs_pow, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hC ω) _)
        (pow_le_pow_left₀ (abs_nonneg _) (hD ω) _) (by positivity)
        (pow_nonneg ((abs_nonneg _).trans (hC ω)) _)
    calc ∫ ω, (Y n q.1 ω * Z n q.2 ω) ^ (2 * m) ∂μ
        ≤ ∫ ω, (Y n q.1 ω ^ (2 * (2 * m)) + Z n q.2 ω ^ (2 * (2 * m))) / 2 ∂μ :=
          integral_mono i0 ((i1.add i2).div_const 2) hpt
      _ = ((∫ ω, Y n q.1 ω ^ (2 * (2 * m)) ∂μ) + ∫ ω, Z n q.2 ω ^ (2 * (2 * m)) ∂μ) / 2 := by
          rw [integral_div, integral_add i1 i2]
      _ ≤ (B + B') / 2 := by linarith [hq.1 n, hq.2 n]
  cont m hm p ε hε := by
    rw [← Prod.mk.eta (p := p)]
    exact cont_mul_aux hY hZ hm p.1 p.2 hε

omit [IsProbabilityMeasure μ] in
/-- Good families pull back along continuous maps. -/
theorem GoodFamily.comp {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    {Y : ℕ → X → Ω → ℝ} (hY : GoodFamily Y μ) {h : X' → X} (hh : Continuous h) :
    GoodFamily (fun n x ω => Y n (h x) ω) μ where
  meas n x := hY.meas n (h x)
  bdd n x := hY.bdd n (h x)
  mom m x := by
    obtain ⟨B, hB⟩ := hY.mom m (h x)
    exact ⟨B, (hh.tendsto x).eventually hB⟩
  cont m hm x ε hε := (hh.tendsto x).eventually (hY.cont m hm (h x) ε hε)

omit [IsProbabilityMeasure μ] in
theorem GoodFamily.congr {X : Type*} [TopologicalSpace X] {Y Y' : ℕ → X → Ω → ℝ}
    (hY : GoodFamily Y μ) (h : ∀ n x ω, Y n x ω = Y' n x ω) : GoodFamily Y' μ := by
  have e : Y = Y' := funext fun n => funext fun x => funext fun ω => h n x ω
  exact e ▸ hY

/-- The `k`-fold product family `∏_{i < k} Y n (x i)` on `Fin k → X`. -/
noncomputable def prodFam {X : Type*} (Y : ℕ → X → Ω → ℝ) (k : ℕ) :
    ℕ → (Fin k → X) → Ω → ℝ :=
  fun n xs ω => ∏ i, Y n (xs i) ω

theorem goodFamily_prod {X : Type*} [TopologicalSpace X] {Y : ℕ → X → Ω → ℝ}
    (hY : GoodFamily Y μ) : ∀ k, GoodFamily (prodFam Y k) μ
  | 0 => by
    refine ⟨fun n x => ?_, fun n x => ⟨1, fun ω => by simp [prodFam]⟩, fun m x => ⟨1, ?_⟩,
      fun m hm x ε hε => ?_⟩
    · have e : prodFam Y 0 n x = fun _ => (1 : ℝ) := by funext ω; simp [prodFam]
      rw [e]; exact aestronglyMeasurable_const
    · exact Eventually.of_forall fun y n => by simp [prodFam]
    · refine Eventually.of_forall fun y n => ?_
      have : 2 * m ≠ 0 := by omega
      simp [prodFam, zero_pow this, hε.le]
  | k + 1 => by
    have h := (hY.mul (goodFamily_prod hY k)).comp
      (h := fun xs : Fin (k + 1) → X => (xs 0, Fin.tail xs))
      ((continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ))
    refine h.congr fun n xs ω => ?_
    simp only [prodFam, Fin.prod_univ_succ, Fin.tail]

/-- **Diagonal extraction.** A bounded sequence indexed by a countable set has a subsequence
converging at every index. -/
theorem exists_subseq_tendsto_of_countable {ι : Type*} [Countable ι] (a : ℕ → ι → ℝ)
    (ha : ∀ i, ∃ B, ∀ n, |a n i| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ L, Tendsto (fun n => a (φ n) i) atTop (𝓝 L) := by
  choose B hB using ha
  have hs : IsCompact (Set.pi univ fun i => Icc (-B i) (B i)) :=
    isCompact_univ_pi fun i => isCompact_Icc
  have hmem : ∀ n, a n ∈ Set.pi univ fun i => Icc (-B i) (B i) := fun n i _ =>
    abs_le.mp (hB i n)
  obtain ⟨L, -, φ, hφ, hT⟩ := hs.tendsto_subseq hmem
  exact ⟨φ, hφ, fun i => ⟨L i, tendsto_pi_nhds.mp hT i⟩⟩

/-- **Equicontinuity spreads convergence from a dense set.** -/
theorem tendsto_of_equicontinuous_of_dense {X : Type*} [TopologicalSpace X] (F : ℕ → X → ℝ)
    {D : Set X} (hD : Dense D)
    (heq : ∀ x, ∀ ε, 0 < ε → ∀ᶠ y in 𝓝 x, ∀ n, |F n x - F n y| ≤ ε)
    (hconv : ∀ d ∈ D, ∃ L, Tendsto (fun n => F n d) atTop (𝓝 L)) (x : X) :
    ∃ L, Tendsto (fun n => F n x) atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
  obtain ⟨d, hdU, hdD⟩ := mem_closure_iff_nhds.mp (hD x) _ (heq x (ε / 4) (by positivity))
  obtain ⟨L, hL⟩ := hconv d hdD
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hL.cauchySeq (ε / 4) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h1 := hdU m
  have h2 := hdU n
  have h3 := hN m hm n hn
  rw [Real.dist_eq] at h3 ⊢
  calc |F m x - F n x| ≤ |F m x - F m d| + |F m d - F n d| + |F n d - F n x| := by
        have := abs_sub_le (F m x) (F m d) (F n x)
        have := abs_sub_le (F m d) (F n d) (F n x)
        linarith
    _ < ε := by rw [abs_sub_comm (F n d)]; linarith

/-- `|∫ g| ≤ (t + ∫ g² / t) / 2` for bounded measurable `g` and `t > 0`. -/
lemma abs_integral_le_young {g : Ω → ℝ} (hg : BddRV μ g) {t : ℝ} (ht : 0 < t) :
    |∫ ω, g ω ∂μ| ≤ (t + (∫ ω, g ω ^ 2 ∂μ) / t) / 2 := by
  have i2 := (hg.pow 2).integrable
  refine (abs_integral_le_integral_abs).trans ?_
  have hpt : ∀ ω, |g ω| ≤ (t + g ω ^ 2 / t) / 2 := fun ω => by
    have := mul_le_young ht 1 |g ω|
    rw [one_mul, one_pow, mul_one, sq_abs] at this; exact this
  calc ∫ ω, |g ω| ∂μ ≤ ∫ ω, (t + g ω ^ 2 / t) / 2 ∂μ :=
        integral_mono hg.integrable.abs (((integrable_const t).add (i2.div_const t)).div_const 2)
          hpt
    _ = _ := by
        rw [integral_div, integral_add (integrable_const t) (i2.div_const t), integral_div]
        simp

/-- **Extraction of mixed moment limits.** For a good family on a separable space, one
subsequence makes every mixed moment `∫ ∏_{i < k} Y n (x i)` converge, for all `k`, `x`. -/
theorem exists_subseq_mixedMoment_tendsto {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] {Y : ℕ → X → Ω → ℝ} (hY : GoodFamily Y μ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k (xs : Fin k → X),
      ∃ L, Tendsto (fun n => ∫ ω, ∏ i, Y (φ n) (xs i) ω ∂μ) atTop (𝓝 L) := by
  set M : ℕ → (k : ℕ) → (Fin k → X) → ℝ := fun n k xs => ∫ ω, prodFam Y k n xs ω ∂μ
  have hP := goodFamily_prod hY
  choose D hDc hDd using fun k => TopologicalSpace.exists_countable_dense (Fin k → X)
  have : ∀ k, Countable (D k) := fun k => (hDc k).to_subtype
  have hbd : ∀ k (xs : Fin k → X), ∃ B, ∀ n, |M n k xs| ≤ B := fun k xs => by
    obtain ⟨B, hB⟩ := (hP k).mom 1 xs
    refine ⟨(1 + B) / 1 / 2, fun n => ?_⟩
    refine (abs_integral_le_young ((hP k).bddRV n xs) one_pos).trans ?_
    have := hB.self_of_nhds n
    simp only [mul_one] at this
    simp only [div_one]; linarith
  have heq : ∀ k (xs : Fin k → X) ε, 0 < ε →
      ∀ᶠ ys in 𝓝 xs, ∀ n, |M n k xs - M n k ys| ≤ ε := fun k xs ε hε => by
    filter_upwards [(hP k).cont 1 le_rfl xs (ε ^ 2) (by positivity)] with ys hys n
    have hg := ((hP k).bddRV n xs).sub ((hP k).bddRV n ys)
    have e : M n k xs - M n k ys = ∫ ω, (prodFam Y k n xs ω - prodFam Y k n ys ω) ∂μ := by
      simp only [M]
      rw [integral_sub ((hP k).bddRV n xs).integrable ((hP k).bddRV n ys).integrable]
    rw [e]
    refine (abs_integral_le_young hg hε).trans ?_
    have := hys n
    simp only [mul_one] at this
    have h2 : (∫ ω, (prodFam Y k n xs ω - prodFam Y k n ys ω) ^ 2 ∂μ) / ε ≤ ε := by
      rw [div_le_iff₀ hε]; nlinarith
    linarith
  obtain ⟨φ, hφ, hconv⟩ := exists_subseq_tendsto_of_countable
    (ι := Σ k, D k) (fun n p => M n p.1 p.2) fun p => hbd p.1 p.2
  refine ⟨φ, hφ, fun k xs => ?_⟩
  exact tendsto_of_equicontinuous_of_dense (fun n => M (φ n) k) (hDd k)
    (fun x ε hε => (heq k x ε hε).mono fun y hy n => hy (φ n))
    (fun d hd => hconv ⟨k, d, hd⟩) xs

end Abstract

/-! ## B. The rescaled critical Ising field -/

section Ising

open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ}

/-- The cube `[-1, 1]^d` as a compact space. -/
abbrev UnitCube (d : ℕ) := Fin d → Icc (-1 : ℝ) 1

/-- Tests: a box radius `A` and `g ∈ C([-1, 1]^d, ℝ)`, standing for `f(y) = g(y / A)`. -/
abbrev TestSpace (d : ℕ) := ℕ × C(UnitCube d, ℝ)

/-- The test function `y ↦ g(clamp(y / A))` on `ℝ^d`. -/
noncomputable def clampTest (A : ℕ) (g : C(UnitCube d, ℝ)) : (Fin d → ℝ) → ℝ :=
  fun y => g fun i => Set.projIcc (-1) 1 (by norm_num) (y i / A)

/-- The rescaled field on tests `(A, g)`. -/
noncomputable def testField (d n : ℕ) (T : TestSpace d) (ω : ConfigSpace (Site d)) : ℝ :=
  latticeField d T.1 n (clampTest T.1 T.2) ω

lemma abs_clampTest_le (A : ℕ) (g : C(UnitCube d, ℝ)) (y : Fin d → ℝ) :
    |clampTest A g y| ≤ ‖g‖ := by
  have := g.norm_coe_le_norm (fun i => Set.projIcc (-1) 1 (by norm_num) (y i / A))
  rw [Real.norm_eq_abs] at this
  exact this

lemma abs_clampTest_sub_le (A : ℕ) (g g' : C(UnitCube d, ℝ)) (y : Fin d → ℝ) :
    |clampTest A g y - clampTest A g' y| ≤ ‖g - g'‖ := by
  simpa [Real.norm_eq_abs, clampTest] using (g - g').norm_coe_le_norm
    (fun i => Set.projIcc (-1) 1 (by norm_num) (y i / A))

/-- The restriction `u ↦ f(A u)` of a continuous test to the unit cube. -/
noncomputable def restrictTest (A : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    C(UnitCube d, ℝ) :=
  ⟨fun u => f fun i => (A : ℝ) * u i, hf.comp (continuous_pi fun i =>
    continuous_const.mul (continuous_subtype_val.comp (continuous_apply i)))⟩

/-- On the box `Q_{An}` the test field of `(A, f(A ·))` is the lattice field of `f`. -/
theorem testField_restrictTest (A n : ℕ) (hA : 1 ≤ A) (hn : 1 ≤ n) {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) (ω : ConfigSpace (Site d)) :
    testField d n (A, restrictTest A hf) ω = latticeField d A n f ω := by
  simp only [testField, latticeField, rescaledSum, latticeWeighted, testWeights]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  congr 1
  simp only [clampTest, restrictTest, ContinuousMap.coe_mk]
  congr 1
  funext i
  rw [mem_symBox] at hx
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hxi : |(x i : ℝ)| ≤ (A : ℝ) * n := by
    have := hx i
    have : ((|x i| : ℤ) : ℝ) ≤ ((A * n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; exact this
  have hmem : scalePt n x i / A ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, scalePt, abs_div, abs_div, Nat.abs_cast, Nat.abs_cast,
      div_div, div_le_one (by positivity)]
    linarith
  rw [Set.projIcc_of_mem _ hmem]
  simp only [scalePt]
  field_simp

lemma abs_latticeWeighted_le (A : Finset (Site d)) (c : Site d → ℝ) (ω : ConfigSpace (Site d)) :
    |latticeWeighted A c ω| ≤ ∑ x ∈ A, |c x| := by
  unfold latticeWeighted
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  have : |spin ω x| = 1 := by unfold spin; split_ifs <;> norm_num
  rw [this, mul_one]

/-- The even moments of the field, as `rpow` moments. -/
lemma integral_pow_eq_rpow (F : ConfigSpace (Site d) → ℝ) (m : ℕ) (μ : Measure _) :
    ∫ ω, F ω ^ (2 * m) ∂μ = ∫ ω, |F ω| ^ ((2 * m : ℕ) : ℝ) ∂μ := by
  congr 1; funext ω
  rw [Real.rpow_natCast, (even_two_mul m).pow_abs]

lemma testField_bdd (hd : 2 < d) (n : ℕ) (T : TestSpace d) :
    ∃ C, ∀ ω, |testField d (n + 2) T ω| ≤ C := by
  have hD := fieldNorm_pos (d := d) (by omega) (n := n + 2) (by omega)
  refine ⟨(∑ x ∈ symBox d (T.1 * (n + 2)), |testWeights (n + 2) (clampTest T.1 T.2) x|) /
      fieldNorm d (n + 2), fun ω => ?_⟩
  rw [testField, latticeField, abs_div, abs_of_pos hD]
  exact div_le_div_of_nonneg_right (abs_latticeWeighted_le _ _ _) hD.le

lemma testField_mom (hd : 2 < d) (m : ℕ) (T : TestSpace d) :
    ∃ B, ∀ᶠ S in 𝓝 T, ∀ n, ∫ ω, testField d (n + 2) S ω ^ (2 * m) ∂(critFree d) ≤ B := by
    refine ⟨max 1 (2 * (Real.sqrt (8 * ((4 * (2 * T.1) + 2 : ℕ) : ℝ) ^ d *
      ((2 * T.1 + 1 : ℕ) : ℝ) ^ d *
      ((2 * m : ℕ) : ℝ)) * (‖T.2‖ + 1)) ^
      ((2 * m : ℕ) : ℝ)), ?_⟩
    rw [← Prod.mk.eta (p := T)]
    filter_upwards [(show ∀ᶠ B in 𝓝 T.1, B = T.1 by
      rw [nhds_discrete]; exact Filter.eventually_pure.mpr rfl).prod_nhds
      (Metric.ball_mem_nhds T.2 one_pos)] with S hS n
    obtain ⟨h1, h2⟩ := hS
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rw [integral_pow_eq_rpow, ← Prod.mk.eta (p := S), h1]
    refine le_trans ?_ (le_max_right _ _)
    unfold testField
    refine latticeField_moment_le hd T.1 (n := n + 2) (by omega) (fun y => ?_)
      (p := ((2 * m : ℕ) : ℝ)) (Nat.cast_pos.mpr (by omega))
    refine (abs_clampTest_le _ _ y).trans ?_
    have := norm_le_norm_add_norm_sub' S.2 T.2
    have h2' : ‖S.2 - T.2‖ < 1 := by simpa [dist_eq_norm] using h2
    linarith

lemma testField_cont (hd : 2 < d) (m : ℕ) (hm : 1 ≤ m) (T : TestSpace d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S in 𝓝 T, ∀ n, ∫ ω, (testField d (n + 2) T ω - testField d (n + 2) S ω) ^ (2 * m)
      ∂(critFree d) ≤ ε := by
    set K : ℝ := Real.sqrt (8 * ((4 * (2 * T.1) + 2 : ℕ) : ℝ) ^ d * ((2 * T.1 + 1 : ℕ) : ℝ) ^ d *
      ((2 * m : ℕ) : ℝ))
    have hK : 0 ≤ K := Real.sqrt_nonneg _
    set δ : ℝ := min (1 / (K + 1)) (ε / (2 * (K + 1)))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    rw [← Prod.mk.eta (p := T)]
    filter_upwards [(show ∀ᶠ B in 𝓝 T.1, B = T.1 by
      rw [nhds_discrete]; exact Filter.eventually_pure.mpr rfl).prod_nhds
      (Metric.ball_mem_nhds T.2 hδ)] with S hS n
    obtain ⟨h1, h2⟩ := hS
    rw [integral_pow_eq_rpow, ← Prod.mk.eta (p := S), h1]
    have h2' : ‖S.2 - T.2‖ < δ := by simpa [dist_eq_norm] using h2
    have hb := latticeField_sub_moment_le hd T.1 (n := n + 2) (by omega)
      (f := clampTest T.1 T.2) (g := clampTest T.1 S.2) (M := δ)
      (fun y => by
        refine (abs_clampTest_sub_le _ _ _ y).trans ?_
        rw [norm_sub_rev]; exact h2'.le)
      (p := ((2 * m : ℕ) : ℝ)) (Nat.cast_pos.mpr (by omega))
    refine le_trans hb ?_
    rw [Real.rpow_natCast]
    have hKδ1 : K * δ ≤ 1 := by
      have : δ ≤ 1 / (K + 1) := min_le_left _ _
      calc K * δ ≤ K * (1 / (K + 1)) := mul_le_mul_of_nonneg_left this hK
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    have hKδε : K * δ ≤ ε / 2 := by
      have : δ ≤ ε / (2 * (K + 1)) := min_le_right _ _
      calc K * δ ≤ (K + 1) * δ := by nlinarith
        _ ≤ (K + 1) * (ε / (2 * (K + 1))) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = ε / 2 := by field_simp
    have hpow : (K * δ) ^ (2 * m) ≤ K * δ :=
      pow_le_of_le_one (by positivity) hKδ1 (by omega)
    linarith

/-- **The shifted critical field `n ↦ Φ_{n+2}` is a good family** on `TestSpace d`. -/
theorem goodFamily_testField (hd : 2 < d) :
    GoodFamily (fun n T ω => testField d (n + 2) T ω) (critFree d) where
  meas _ _ := (continuous_latticeField _ _ _).aestronglyMeasurable
  bdd n T := testField_bdd hd n T
  mom m T := testField_mom hd m T
  cont m hm T _ hε := testField_cont hd m hm T hε

/-- **Moment limits for the critical Ising field.** There is one subsequence of scales along
which, for every `k`, every box radii `A i ≥ 1` and all continuous tests `f i`, the mixed moment
`⟨∏_{i<k} Φ_n(f_i)⟩_{β_c}` converges. -/
theorem exists_subseq_ising_moments_tendsto (hd : 2 < d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k (A : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ),
      (∀ i, Continuous (f i)) → (∀ i, 1 ≤ A i) →
      ∃ L, Tendsto (fun n => ∫ ω, ∏ i, latticeField d (A i) (φ n) (f i) ω ∂(critFree d))
        atTop (𝓝 L) := by
  obtain ⟨φ, hφ, hconv⟩ := exists_subseq_mixedMoment_tendsto (goodFamily_testField (d := d) hd)
  refine ⟨fun n => φ n + 2, fun a b hab => by simpa using hφ hab, fun k A f hf hA => ?_⟩
  obtain ⟨L, hL⟩ := hconv k fun i => (A i, restrictTest (A i) (hf i))
  refine ⟨L, hL.congr fun n => ?_⟩
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  refine Finset.prod_congr rfl fun i _ => ?_
  exact testField_restrictTest (A i) (φ n + 2) (hA i) (by omega) (hf i) ω

end Ising

end StatMech.Ising.Scaling.Transfer
