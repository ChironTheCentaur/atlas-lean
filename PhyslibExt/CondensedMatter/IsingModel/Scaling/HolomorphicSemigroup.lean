/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ReflectionSemigroup
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# The Holomorphic Extension of the Reflection-Positive Semigroup

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:rp`: "Write `P(t) = e^{-tH}` with `H ≥ 0`. It extends contractively and holomorphically
to `Re t > 0`."

Mathlib has no unbounded generator, so the extension is built from the single positive contraction
`S = P(1)` by the continuous functional calculus: `P(z) = S^z := cfc (x ↦ x^z) S`.

Generic part (any C⋆-algebra `A`, `S ≥ 0`, `‖S‖ ≤ 1`):
* `norm_hol_le`: `‖S^z‖ ≤ 1` for `Re z > 0`;
* `hol_add`: `S^(z+w) = S^z S^w`;
* `hasDerivAt_hol`, `differentiableOn_hol`: `z ↦ S^z` is holomorphic on `Re z > 0` (operator norm),
  with derivative `cfc (x ↦ x^z log x) S`; the key scalar estimate is
  `‖x^(z+h) - x^z - h x^z log x‖ ≤ (4/Re z)² ‖h‖²` on `[0, 1]` for `‖h‖ ≤ Re z / 2`;
* `nnrpow_eq_hol`: on real exponents `S^z` is Mathlib's `CFC.nnrpow`.

Semigroup part (`RPSemigroup`): `Q_eq_hol`: `Q t = (Q 1)^t` for `t > 0`, so `z ↦ (Q 1)^z` is the
holomorphic contraction semigroup extending `Q` to `Re z > 0` (`RPSemigroup.Qc`).

Continuous spectral cutoffs (replacing `𝟙_{[L,∞)}(H) = 𝟙_{[0,e^{-L}]}(S)`, Borel functional calculus
being unavailable): `norm_cfc_mul_hol_le`: if `‖ψ‖ ≤ 1` on `[0,1]` and `ψ = 0` on `(e^{-L}, 1]`,
then `‖ψ(S) S^c‖ ≤ e^{-cL}` (the free-time tail bound used in Qiu's Lemma `lem:wide`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.ReflectionSemigroup

open Filter Topology Complex Asymptotics
open scoped NNReal ComplexOrder

/-! ## Scalar facts -/

/-- The complex power of the real part (`0 ↦ 0` for `z ≠ 0`). -/
noncomputable def cpowRe (z : ℂ) : ℂ → ℂ := fun w => (w.re : ℂ) ^ z

/-- Its `z`-derivative `x^z log x`. -/
noncomputable def cpowReLog (z : ℂ) : ℂ → ℂ := fun w => (w.re : ℂ) ^ z * (Real.log w.re : ℂ)

theorem continuous_cpowRe {z : ℂ} (hz : 0 < z.re) : Continuous (cpowRe z) := by
  have : Continuous (fun x : ℝ => (x : ℂ) ^ z) :=
    continuous_iff_continuousAt.2 fun x =>
      (continuousAt_ofReal_cpow x z (Or.inl hz)).comp (f := fun t : ℝ => (t, z)) (by fun_prop)
  exact this.comp continuous_re

/-- `x ↦ x^z log x` is continuous on `[0, ∞)` for `Re z > 0`. -/
theorem continuousOn_ofReal_cpow_mul_log {z : ℂ} (hz : 0 < z.re) :
    ContinuousOn (fun x : ℝ => (x : ℂ) ^ z * (Real.log x : ℂ)) (Set.Ici 0) := by
  intro x hx
  rcases (Set.mem_Ici.1 hx).eq_or_lt with h0 | hpos
  · subst h0
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    rw [ContinuousWithinAt, Real.log_zero, Complex.ofReal_zero, mul_zero]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hgt := (tendsto_log_mul_rpow_nhdsGT_zero hz).norm
    rw [norm_zero] at hgt
    have hI : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
      ext t; simp [le_iff_eq_or_lt, eq_comm]
    rw [hI, nhdsWithin_insert, tendsto_sup]
    refine ⟨?_, ?_⟩
    · rw [tendsto_pure_left]
      intro s hs
      simpa [Complex.zero_cpow hz0] using mem_of_mem_nhds hs
    · refine hgt.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real, mul_comm,
        Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  · have h1 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ z) x :=
      (continuousAt_ofReal_cpow x z (Or.inr hpos.ne')).comp (f := fun t : ℝ => (t, z))
        (by fun_prop)
    have h2 : ContinuousAt (fun x : ℝ => (Real.log x : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hpos.ne')
    exact (h1.mul h2).continuousWithinAt

/-- The key scalar estimate. -/
theorem norm_cpow_sub_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {z h : ℂ} (hz : 0 < z.re)
    (hh : ‖h‖ ≤ z.re / 2) :
    ‖(x : ℂ) ^ (z + h) - (x : ℂ) ^ z - h * ((x : ℂ) ^ z * (Real.log x : ℂ))‖ ≤
      (4 / z.re) ^ 2 * ‖h‖ ^ 2 := by
  rcases hx0.eq_or_lt with h0 | hpos
  · subst h0
    have hzh : z + h ≠ 0 := by
      intro e
      have : (z + h).re = 0 := by rw [e]; simp
      have hre : |h.re| ≤ ‖h‖ := Complex.abs_re_le_norm h
      simp only [Complex.add_re] at this
      have := abs_le.1 hre
      linarith
    have hz0 : z ≠ 0 := fun e => by simp [e] at hz
    have hl : ((0 : ℝ) : ℂ) ^ (z + h) - ((0 : ℝ) : ℂ) ^ z -
        h * (((0 : ℝ) : ℂ) ^ z * (Real.log 0 : ℂ)) = 0 := by
      simp only [Complex.ofReal_zero, Complex.zero_cpow hzh, Complex.zero_cpow hz0, Real.log_zero,
        sub_zero, mul_zero]
    rw [hl, norm_zero]
    positivity
  · set ℓ := Real.log x
    have hℓ : ℓ ≤ 0 := Real.log_nonpos hx0 hx1
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hlog : Complex.log (x : ℂ) = (ℓ : ℂ) := (Complex.ofReal_log hx0).symm
    have hc : ∀ w : ℂ, (x : ℂ) ^ w = Complex.exp (ℓ * w) := fun w => by
      rw [Complex.cpow_def_of_ne_zero hx', hlog]
    rw [hc, hc]
    have hexp : Complex.exp (ℓ * (z + h)) - Complex.exp (ℓ * z) - h * (Complex.exp (ℓ * z) * ℓ) =
        Complex.exp (ℓ * z) * (Complex.exp (ℓ * h) - ∑ m ∈ Finset.range 2,
          (ℓ * h) ^ m / (m.factorial : ℂ)) := by
      simp [Finset.sum_range_succ, mul_add, Complex.exp_add]
      ring
    rw [hexp, norm_mul]
    have hE : ‖Complex.exp (ℓ * z)‖ = Real.exp (ℓ * z.re) := by
      rw [Complex.norm_exp]; simp
    rw [hE]
    have hT := Complex.norm_exp_sub_sum_le_norm_mul_exp ((ℓ : ℂ) * h) 2
    have hn : ‖(ℓ : ℂ) * h‖ = |ℓ| * ‖h‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hn] at hT
    have habs : |ℓ| = -ℓ := abs_of_nonpos hℓ
    -- `|ℓ| x^{z.re/4} < 4 / z.re`
    have hkey : |ℓ| * Real.exp (ℓ * (z.re / 4)) < 4 / z.re := by
      have := Real.abs_log_mul_self_rpow_lt x (z.re / 4) hpos hx1 (by positivity)
      rw [abs_mul, Real.rpow_def_of_pos hpos, abs_of_pos (Real.exp_pos _)] at this
      exact this.trans_eq (by field_simp)
    have hk0 : 0 ≤ |ℓ| * Real.exp (ℓ * (z.re / 4)) := by positivity
    calc Real.exp (ℓ * z.re) * ‖Complex.exp (ℓ * h) -
          ∑ m ∈ Finset.range 2, (ℓ * h) ^ m / (m.factorial : ℂ)‖
        ≤ Real.exp (ℓ * z.re) * ((|ℓ| * ‖h‖) ^ 2 * Real.exp (|ℓ| * ‖h‖)) := by
          gcongr
      _ ≤ Real.exp (ℓ * z.re) * ((|ℓ| * ‖h‖) ^ 2 * Real.exp (-ℓ * (z.re / 2))) := by
          have hle : |ℓ| * ‖h‖ ≤ -ℓ * (z.re / 2) := by rw [habs]; nlinarith [norm_nonneg h]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle)
            (by positivity)) (by positivity)
      _ = (|ℓ| * Real.exp (ℓ * (z.re / 4))) ^ 2 * ‖h‖ ^ 2 := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul (ℓ * (z.re / 4)) 2]
          have : Real.exp (ℓ * z.re) * Real.exp (-ℓ * (z.re / 2)) =
              Real.exp (((2 : ℕ) : ℝ) * (ℓ * (z.re / 4))) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          rw [← this]; ring
      _ ≤ (4 / z.re) ^ 2 * ‖h‖ ^ 2 := by
          gcongr

/-! ## Complex powers of a positive contraction -/

section Generic

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- `S^z := cfc (x ↦ x^z) S`. -/
noncomputable def hol (S : A) (z : ℂ) : A := cfc (cpowRe z) S

variable {S : A}

theorem mem_spectrum_facts (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {w : ℂ} (hw : w ∈ spectrum ℂ S) :
    w = (w.re : ℂ) ∧ 0 ≤ w.re ∧ w.re ≤ 1 := by
  have hsa : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg hS
  refine ⟨hsa.mem_spectrum_eq_re hw, ?_, ?_⟩
  · have h0 : (0 : ℂ) ≤ w := spectrum_nonneg_of_nonneg hS hw
    exact (Complex.nonneg_iff.1 h0).1
  · rcases subsingleton_or_nontrivial A with hA | hA
    · simp [spectrum.of_subsingleton] at hw
    · exact (Complex.re_le_norm w).trans ((spectrum.norm_le_norm_of_mem hw).trans hS1)

theorem norm_cpowRe_le_one {z : ℂ} (hz : 0 < z.re) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖(x : ℂ) ^ z‖ ≤ 1 := by
  rcases hx0.eq_or_lt with h0 | hpos
  · subst h0
    have hz0 : z ≠ 0 := fun e => by simp [e] at hz
    simp [Complex.zero_cpow hz0]
  · rw [norm_cpow_eq_rpow_re_of_pos hpos]
    exact Real.rpow_le_one hpos.le hx1 hz.le

/-- **Contraction** for `Re z > 0`. -/
theorem norm_hol_le (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {z : ℂ} (hz : 0 < z.re) : ‖hol S z‖ ≤ 1 := by
  refine norm_cfc_le zero_le_one (fun w hw => ?_)
  obtain ⟨-, h0, h1⟩ := mem_spectrum_facts hS hS1 hw
  exact norm_cpowRe_le_one hz h0 h1

/-- **Semigroup law** `S^(z+w) = S^z S^w`. -/
theorem hol_add (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    hol S (z + w) = hol S z * hol S w := by
  have hsa : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg hS
  unfold hol
  rw [← cfc_mul (cpowRe z) (cpowRe w) S (continuous_cpowRe hz).continuousOn
    (continuous_cpowRe hw).continuousOn]
  refine cfc_congr (fun v hv => ?_)
  obtain ⟨-, h0, -⟩ := mem_spectrum_facts hS hS1 hv
  simp only [cpowRe]
  rcases h0.eq_or_lt with e | hpos
  · rw [← e]
    have hz0 : z ≠ 0 := fun e => by simp [e] at hz
    have hw0 : w ≠ 0 := fun e => by simp [e] at hw
    have hzw : z + w ≠ 0 := fun e => by
      have := congrArg Complex.re e; simp at this; linarith
    simp [Complex.zero_cpow hz0, Complex.zero_cpow hw0, Complex.zero_cpow hzw]
  · exact Complex.cpow_add _ _ (by exact_mod_cast hpos.ne')

theorem continuousOn_cpowReLog (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {z : ℂ} (hz : 0 < z.re) :
    ContinuousOn (cpowReLog z) (spectrum ℂ S) :=
  (continuousOn_ofReal_cpow_mul_log hz).comp continuous_re.continuousOn
    (fun _ hw => Set.mem_Ici.2 (mem_spectrum_facts hS hS1 hw).2.1)

/-- **Holomorphy**: `z ↦ S^z` has derivative `cfc (x ↦ x^z log x) S` at every `Re z > 0`. -/
theorem hasDerivAt_hol (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (hol S) (cfc (cpowReLog z) S) z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO (g := fun h : ℂ => h ^ 2) ?_ (isLittleO_pow_id one_lt_two)
  refine IsBigO.of_bound ((4 / z.re) ^ 2) ?_
  have hball : Metric.ball (0 : ℂ) (z.re / 2) ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [hball] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hzh : 0 < (z + h).re := by
    have := Complex.abs_re_le_norm h
    have := abs_le.1 this
    simp only [Complex.add_re]; linarith
  have hc1 := (continuous_cpowRe hzh).continuousOn (s := spectrum ℂ S)
  have hc2 := (continuous_cpowRe hz).continuousOn (s := spectrum ℂ S)
  have hc3 := continuousOn_cpowReLog hS hS1 hz
  have heq : hol S (z + h) - hol S z - h • cfc (cpowReLog z) S =
      cfc (fun w => cpowRe (z + h) w - cpowRe z w - h * cpowReLog z w) S := by
    unfold hol
    rw [cfc_sub (fun w => cpowRe (z + h) w - cpowRe z w) (fun w => h * cpowReLog z w) S
      (hc1.sub hc2) (continuousOn_const.mul hc3), cfc_sub _ _ S hc1 hc2, cfc_const_mul h _ S hc3]
  rw [heq, norm_pow]
  refine norm_cfc_le (by positivity) (fun w hw => ?_)
  obtain ⟨-, h0, h1⟩ := mem_spectrum_facts hS hS1 hw
  exact norm_cpow_sub_sub_le h0 h1 hz hh.le

theorem differentiableOn_hol (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) :
    DifferentiableOn ℂ (hol S) {z | 0 < z.re} :=
  fun _ hz => (hasDerivAt_hol hS hS1 hz).differentiableAt.differentiableWithinAt

theorem continuousOn_hol (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) : ContinuousOn (hol S) {z | 0 < z.re} :=
  (differentiableOn_hol hS hS1).continuousOn

/-- On real exponents `S^z` is Mathlib's `CFC.nnrpow`. -/
theorem nnrpow_eq_hol (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {t : ℝ≥0} (ht : 0 < t) :
    S ^ t = hol S ((t : ℝ) : ℂ) := by
  have hsa : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg hS
  rw [CFC.nnrpow_eq_cfcₙ_real S t,
    cfcₙ_eq_cfc (f := fun x : ℝ => x ^ (t : ℝ)) (hf0 := Real.zero_rpow
    (by exact_mod_cast ht.ne' : (t : ℝ) ≠ 0)), cfc_real_eq_complex _ hsa, hol]
  refine cfc_congr (fun v hv => ?_)
  obtain ⟨-, h0, -⟩ := mem_spectrum_facts hS hS1 hv
  simp only [cpowRe]
  exact Complex.ofReal_cpow h0 _

/-- **Continuous spectral cutoffs**: if `ψ` is bounded by `1` on `[0, 1]` and vanishes on
`(e^{-L}, 1]`, then `‖ψ(S) S^c‖ ≤ e^{-cL}`. This is the free-time tail bound of Qiu's
Lemma `lem:wide`, with `ψ(S)` in place of the spectral projection `𝟙_{[L,∞)}(H)`. -/
theorem norm_cfc_mul_hol_le (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {ψ : ℂ → ℂ}
    (hψc : ContinuousOn ψ (spectrum ℂ S))
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ‖ψ x‖ ≤ 1)
    {L : ℝ} (hψ0 : ∀ x : ℝ, Real.exp (-L) < x → x ≤ 1 → ψ x = 0) {c : ℝ} (hc : 0 < c) :
    ‖cfc ψ S * hol S (c : ℂ)‖ ≤ Real.exp (-(c * L)) := by
  have hcr : 0 < ((c : ℂ)).re := by simpa using hc
  rw [hol, ← cfc_mul ψ (cpowRe (c : ℂ)) S hψc (continuous_cpowRe hcr).continuousOn]
  refine norm_cfc_le (Real.exp_pos _).le (fun w hw => ?_)
  obtain ⟨hw, h0, h1⟩ := mem_spectrum_facts hS hS1 hw
  rw [hw]
  simp only [cpowRe, Complex.ofReal_re]
  by_cases hL : Real.exp (-L) < w.re
  · rw [hψ0 _ hL h1, zero_mul, norm_zero]; exact (Real.exp_pos _).le
  · push Not at hL
    rw [norm_mul]
    rcases h0.eq_or_lt with e | hpos
    · rw [← e]
      have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      rw [Complex.ofReal_zero, Complex.zero_cpow hc0, norm_zero, mul_zero]
      exact (Real.exp_pos _).le
    · rw [norm_cpow_eq_rpow_re_of_pos hpos, Complex.ofReal_re]
      calc ‖ψ w.re‖ * w.re ^ c ≤ 1 * (Real.exp (-L)) ^ c :=
            mul_le_mul (hψ1 _ h0 h1) (Real.rpow_le_rpow h0 hL hc.le) (by positivity) zero_le_one
        _ = Real.exp (-(c * L)) := by rw [one_mul, ← Real.exp_mul]; ring_nf

end Generic

section Generic2

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {S : A}

theorem hol_natMul (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {z : ℂ} (hz : 0 < z.re) (m : ℕ) (hm : 0 < m) :
    hol S (m * z) = hol S z ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; simp
    · have hmz : 0 < ((m : ℂ) * z).re := by simpa using mul_pos (by exact_mod_cast hpos) hz
      rw [pow_succ, ← ih hpos, ← hol_add hS hS1 hmz hz]
      push_cast; ring_nf

theorem nnrpow_natCast (b : A) (hb : 0 ≤ b) (n : ℕ) (hn : 0 < n) :
    CFC.nnrpow b (n : ℝ≥0) = b ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simpa using CFC.nnrpow_one b hb
    · rw [CFC.nnrpow_eq_pow, Nat.cast_succ, CFC.nnrpow_add (by exact_mod_cast hpos) one_pos,
        ← CFC.nnrpow_eq_pow, ih hpos, CFC.nnrpow_one b hb, pow_succ]

/-- **Derivative bounds** (Qiu: `‖H^j P(s)‖ ≤ C_j (Re s)^{-j}`,
with `H^j P(s) = (-1)^j P^{(j)}(s)`):
by Cauchy's estimate on the circle of radius `Re z / 2`, `‖(d/dz)^j S^z‖ ≤ j! (2 / Re z)^j`. -/
theorem norm_iteratedDeriv_hol_le (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {z : ℂ} (hz : 0 < z.re)
    (j : ℕ) :
    ‖iteratedDeriv j (hol S) z‖ ≤ j.factorial * (2 / z.re) ^ j := by
  have hR : 0 < z.re / 2 := by positivity
  have hsub : Metric.closedBall z (z.re / 2) ⊆ {w : ℂ | 0 < w.re} := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have h1 := Complex.abs_re_le_norm (w - z)
    have h2 := (abs_le.1 h1).1
    simp only [Complex.sub_re] at h2
    exact (by linarith : 0 < w.re)
  have hf : DiffContOnCl ℂ (hol S) (Metric.ball z (z.re / 2)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z hR.ne']
    exact (differentiableOn_hol hS hS1).mono hsub
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR hf
    (C := 1) (fun w hw => norm_hol_le hS hS1 (hsub (Metric.sphere_subset_closedBall hw)))
  calc ‖iteratedDeriv j (hol S) z‖ ≤ j.factorial * 1 / (z.re / 2) ^ j := h
    _ = j.factorial * (2 / z.re) ^ j := by
      rw [mul_one, div_pow, div_pow, div_div_eq_mul_div]; ring

end Generic2

/-! ## The holomorphic reflection-positive semigroup -/

namespace RPSemigroup

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] (G : RPSemigroup E)

open UniformSpace

theorem nonneg_Q (t : ℝ≥0) : 0 ≤ G.Q t :=
  (ContinuousLinearMap.nonneg_iff_isPositive).2 (G.isPositive_Q t)

theorem Q_pow (t : ℝ≥0) (n : ℕ) : G.Q t ^ n = G.Q (n * t) := by
  induction n with
  | zero => simp [G.Q_zero]
  | succ n ih => rw [pow_succ, ih, ← G.Q_add]; push_cast; ring_nf

/-- The holomorphic extension `Qc z = (Q 1)^z`, `Re z > 0`. -/
noncomputable def Qc (z : ℂ) : Completion E →L[ℂ] Completion E := hol (G.Q 1) z

theorem norm_Qc_le {z : ℂ} (hz : 0 < z.re) : ‖G.Qc z‖ ≤ 1 :=
  norm_hol_le (G.nonneg_Q 1) (G.norm_Q_le 1) hz

theorem Qc_add {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) : G.Qc (z + w) = G.Qc z * G.Qc w :=
  hol_add (G.nonneg_Q 1) (G.norm_Q_le 1) hz hw

theorem differentiableOn_Qc : DifferentiableOn ℂ G.Qc {z | 0 < z.re} :=
  differentiableOn_hol (G.nonneg_Q 1) (G.norm_Q_le 1)

/-- `‖H^j P(z)‖ ≤ j! (2 / Re z)^j`. -/
theorem norm_iteratedDeriv_Qc_le {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    ‖iteratedDeriv j G.Qc z‖ ≤ j.factorial * (2 / z.re) ^ j :=
  norm_iteratedDeriv_hol_le (G.nonneg_Q 1) (G.norm_Q_le 1) hz j

theorem Q_inv_nat (n : ℕ) (hn : 0 < n) : G.Q (n : ℝ≥0)⁻¹ = G.Qc (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := by
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Qc, ← nnrpow_eq_hol (G.nonneg_Q 1) (G.norm_Q_le 1) (by positivity)]
  symm
  refine (CFC.nnrpow_inv_eq (G.Q 1) (G.Q (n : ℝ≥0)⁻¹) hn' (G.nonneg_Q 1) (G.nonneg_Q _)).2 ?_
  rw [← CFC.nnrpow_eq_pow, nnrpow_natCast _ (G.nonneg_Q _) n hn, G.Q_pow, mul_inv_cancel₀ hn']

theorem Q_rat (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    G.Q ((m : ℝ≥0) / n) = G.Qc ((((m : ℝ≥0) / n : ℝ≥0) : ℝ) : ℂ) := by
  have hinv : 0 < (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := by positivity
  rw [div_eq_mul_inv, ← G.Q_pow, G.Q_inv_nat n hn, Qc, Qc,
    ← hol_natMul (G.nonneg_Q 1) (G.norm_Q_le 1) (by simpa using hinv) m hm]
  congr 1
  push_cast; ring

/-- **Identification on the real axis**: `Q t = (Q 1)^t` for `t > 0`. -/
theorem Q_eq_Qc (t : ℝ≥0) (ht : 0 < t) : G.Q t = G.Qc ((t : ℝ) : ℂ) := by
  ext y
  -- rational approximations `q k = (⌊(k+1) t⌋₊ + 1) / (k+1)` from above
  set q : ℕ → ℝ≥0 := fun k => ((⌊((k : ℝ≥0) + 1) * t⌋₊ + 1 : ℕ) : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0)
  have hq : Tendsto q atTop (𝓝 t) := by
    rw [← NNReal.tendsto_coe]
    have hlo : ∀ k : ℕ, (t : ℝ) ≤ q k := by
      intro k
      simp only [q, NNReal.coe_div, NNReal.coe_natCast]
      rw [le_div_iff₀ (by positivity)]
      have := Nat.lt_floor_add_one (((k : ℝ≥0) + 1) * t)
      have h2 : ((((k : ℝ≥0) + 1) * t : ℝ≥0) : ℝ) < ⌊((k : ℝ≥0) + 1) * t⌋₊ + 1 := by
        exact_mod_cast this
      push_cast at h2 ⊢; nlinarith
    have hhi : ∀ k : ℕ, (q k : ℝ) ≤ t + 1 / ((k : ℝ) + 1) := by
      intro k
      simp only [q, NNReal.coe_div, NNReal.coe_natCast]
      rw [div_le_iff₀ (by positivity)]
      have h1 := Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ ((k : ℝ≥0) + 1) * t)
      have h2 : ((⌊((k : ℝ≥0) + 1) * t⌋₊ : ℝ≥0) : ℝ) ≤ (((k : ℝ≥0) + 1) * t : ℝ≥0) := by
        exact_mod_cast h1
      push_cast at h2 ⊢
      field_simp
      nlinarith
    have hlim : Tendsto (fun k : ℕ => (t : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 t) := by
      have := (tendsto_const_nhds (x := (t : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlo hhi
  have h1 : Tendsto (fun k => G.Q (q k) y) atTop (𝓝 (G.Q t y)) :=
    ((G.continuous_Q_apply y).tendsto t).comp hq
  have hcont : ContinuousAt (fun s : ℝ≥0 => G.Qc ((s : ℝ) : ℂ)) t := by
    have hC : ContinuousAt G.Qc ((t : ℝ) : ℂ) :=
      (G.differentiableOn_Qc.differentiableAt (IsOpen.mem_nhds
        (isOpen_lt continuous_const Complex.continuous_re) (by simpa using ht))).continuousAt
    exact hC.comp (f := fun s : ℝ≥0 => ((s : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp NNReal.continuous_coe).continuousAt
  have h2 : Tendsto (fun k => G.Qc ((q k : ℝ) : ℂ) y) atTop (𝓝 (G.Qc ((t : ℝ) : ℂ) y)) :=
    ((ContinuousLinearMap.apply ℂ _ y).continuous.tendsto _).comp (hcont.tendsto.comp hq)
  have heq : ∀ k, G.Q (q k) y = G.Qc ((q k : ℝ) : ℂ) y := by
    intro k
    simp only [q]
    rw [G.Q_rat _ _ (Nat.succ_pos _) (Nat.succ_pos _)]
  exact tendsto_nhds_unique h1 (h2.congr (fun k => (heq k).symm))

/-- Matrix elements of the holomorphic semigroup are holomorphic on `Re z > 0`. -/
theorem differentiableOn_inner_Qc (u w : Completion E) :
    DifferentiableOn ℂ (fun z => inner ℂ u (G.Qc z w)) {z | 0 < z.re} := by
  exact ((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ _ w)).differentiable.comp_differentiableOn
    G.differentiableOn_Qc

end RPSemigroup

end StatMech.Ising.Scaling.ReflectionSemigroup
