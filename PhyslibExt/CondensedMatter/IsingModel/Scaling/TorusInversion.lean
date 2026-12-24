/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TorusFourierDecay
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Fourier Inversion on the Torus of Period Four (for the contraction rule of `sec:two`)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:two`, proof of eq. `(contraction)`: "Fourier inversion in the first two variables
thus converges absolutely and uniformly, including on the diagonal."

For a continuous `F : (Fin k → ℝ) → E` vanishing off `[-c,c]^k`, `c < 2`, with summable torus
coefficients (`TorusFourierDecay.torusCoeff`), the Fourier series converges to `F` at every point
of the open box `(-2,2)^k`:

* `summable_prodWeight`: `∑_{n ∈ ℤ^k} ∏_i (1+|n_i|)^{-2} < ∞`;
* `perF`: the periodization of `F` as a function on Mathlib's `UnitAddTorus (Fin k)`
  (rescaled by `4`), `continuous_perF`;
* `mFourierCoeff_perF`: its Mathlib coefficients are the `torusCoeff F`;
* `hasSum_torusCoeff`: `HasSum (fun n => torusChar (-n) x • torusCoeff F n) (F x)` for `|x_i| < 2`,
  `E` any complete normed `ℂ`-space (via `hasSum_mFourier_series_apply_of_summable` and duality);
* `hasSum_torusCoeff_of_contDiff`: the same from `2k` bounded derivatives (rung 2 decay).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.TorusInversion

open Complex MeasureTheory Set UnitAddTorus
open StatMech.Ising.Scaling.TorusFourierDecay
open scoped Real

/-! ### Summability of the product weight -/

theorem summable_weight1 : Summable (fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹) := by
  have h1 : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_int_pow.2 one_lt_two
  have h2 : Summable (fun n : ℤ => if n = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h1.add h2)
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ite_false, add_zero]
    have hn' : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
    rw [one_div, ← sq_abs (n : ℝ)]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hn'.le (by linarith) 2)

theorem summable_prodWeight (k : ℕ) :
    Summable (fun n : Fin k → ℤ => (∏ i, (1 + |(n i : ℝ)|) ^ 2)⁻¹) := by
  induction k with
  | zero => exact Summable.of_finite
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => ℤ)
    rw [← e.summable_iff]
    have h := summable_weight1.mul_of_nonneg ih (fun n => by positivity) (fun n => by positivity)
    convert h using 1
    funext p
    simp only [Function.comp_apply, e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, mul_inv]

/-! ### Periodization -/

/-- The representative in `(-1/2, 1/2]` of a point of the unit circle. -/
noncomputable def rep (s : UnitAddCircle) : ℝ := (AddCircle.equivIoc 1 (-1 / 2) s : ℝ)

theorem rep_mem (s : UnitAddCircle) : rep s ∈ Ioc (-1 / 2 : ℝ) (1 / 2) := by
  have := (AddCircle.equivIoc 1 (-1 / 2) s).2
  rw [rep]; convert this using 2; norm_num

theorem rep_coe {y : ℝ} (hy : y ∈ Ioc (-1 / 2 : ℝ) (1 / 2)) : rep (y : UnitAddCircle) = y := by
  rw [rep, AddCircle.equivIoc_coe_of_mem]
  convert hy using 2; norm_num

theorem coe_rep (s : UnitAddCircle) : ((rep s : ℝ) : UnitAddCircle) = s :=
  AddCircle.coe_equivIoc

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The box `[-c,c]^k`. -/
def cBox (k : ℕ) (c : ℝ) : Set (Fin k → ℝ) := Icc (fun _ => -c) (fun _ => c)

/-- The periodization of `F` (period four), as a function on `UnitAddTorus (Fin k)`. -/
noncomputable def perF (F : (Fin k → ℝ) → E) (t : UnitAddTorus (Fin k)) : E :=
  F (fun i => 4 * rep (t i))

theorem not_mem_cBox_of {c : ℝ} {x : Fin k → ℝ} {i : Fin k} (h : c < |x i|) : x ∉ cBox k c := by
  intro hx
  have h1 := hx.1 i
  have h2 := hx.2 i
  simp only at h1 h2
  rw [lt_abs] at h
  rcases h with h | h <;> linarith

/-- The coordinate representative avoids `[-c/4, c/4]` near the cut point `1/2`. -/
theorem eventually_abs_rep_gt {c : ℝ} (hc : c < 2) :
    ∀ᶠ s in nhds (((1 / 2 : ℝ)) : UnitAddCircle), c / 4 < |rep s| := by
  -- a representative continuous at the cut point
  let r₀ : UnitAddCircle → ℝ := fun s => (AddCircle.equivIoc 1 0 s : ℝ)
  have hne : (((1 / 2 : ℝ)) : UnitAddCircle) ≠ ((0 : ℝ) : UnitAddCircle) := by
    intro h
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨m, hm⟩ := h
    simp only [zsmul_eq_mul, mul_one, sub_zero] at hm
    have h1 : (0 : ℝ) < m := by linarith
    have h2 : (m : ℝ) < 1 := by linarith
    have h1' : 0 < m := by exact_mod_cast h1
    have h2' : m < 1 := by exact_mod_cast h2
    omega
  have hcont : ContinuousAt r₀ (((1 / 2 : ℝ)) : UnitAddCircle) :=
    continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIoc 1 0 hne)
  have hr₀ : r₀ (((1 / 2 : ℝ)) : UnitAddCircle) = 1 / 2 := by
    simp only [r₀]
    rw [AddCircle.equivIoc_coe_of_mem]; norm_num
  have hev : ∀ᶠ s in nhds (((1 / 2 : ℝ)) : UnitAddCircle), r₀ s ∈ Ioo (c / 4) (1 - c / 4) :=
    hcont.preimage_mem_nhds (by rw [hr₀]; exact Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hev] with s hs
  -- `rep s - r₀ s` is an integer in `(-3/2, 1/2)`
  have hcoe : ((rep s : ℝ) : UnitAddCircle) = ((r₀ s : ℝ) : UnitAddCircle) := by
    rw [coe_rep]; exact (AddCircle.coe_equivIoc).symm
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hcoe
  obtain ⟨m, hm⟩ := hcoe
  simp only [zsmul_eq_mul, mul_one] at hm
  have hrep := rep_mem s
  have hr0 : r₀ s ∈ Ioc (0 : ℝ) (0 + 1) := (AddCircle.equivIoc 1 0 s).2
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨hp1, hp2⟩ := hrep
  obtain ⟨hq1, hq2⟩ := hr0
  have hm1' : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
  have hm2' : -2 < m := by exact_mod_cast (show (-2 : ℝ) < m by linarith)
  have hcases : m = 0 ∨ m = -1 := by omega
  rcases hcases with rfl | rfl
  · simp only [Int.cast_zero] at hm
    exact lt_abs.2 (Or.inl (by linarith))
  · push_cast at hm
    exact lt_abs.2 (Or.inr (by linarith))

omit [NormedSpace ℂ E] in
theorem continuous_perF {F : (Fin k → ℝ) → E} (hF : Continuous F) {c : ℝ} (hc : c < 2)
    (hs : Function.support F ⊆ cBox k c) : Continuous (perF F) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases h : ∀ i, t i ≠ (((-1 / 2 : ℝ)) : UnitAddCircle)
  · have hrep : ∀ i, ContinuousAt (fun t : UnitAddTorus (Fin k) => rep (t i)) t := fun i =>
      ContinuousAt.comp (f := fun t : UnitAddTorus (Fin k) => t i) (g := rep)
        (continuous_subtype_val.continuousAt.comp
          (AddCircle.continuousAt_equivIoc 1 (-1 / 2) (h i)))
        (continuous_apply i).continuousAt
    have : ContinuousAt (fun t : UnitAddTorus (Fin k) => fun i => 4 * rep (t i)) t :=
      continuousAt_pi.2 fun i => continuousAt_const.mul (hrep i)
    exact hF.continuousAt.comp this
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hi' : t i = (((1 / 2 : ℝ)) : UnitAddCircle) := by
      rw [hi, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨-1, by norm_num⟩
    have hzero : ∀ᶠ t' in nhds t, perF F t' = 0 := by
      have hev := (continuous_apply i).continuousAt.preimage_mem_nhds
        (hi' ▸ eventually_abs_rep_gt hc : _ ∈ nhds (t i))
      filter_upwards [hev] with t' ht'
      simp only [mem_preimage, mem_ofPred_eq] at ht'
      have hx : (fun j => 4 * rep (t' j)) ∉ cBox k c := by
        apply not_mem_cBox_of (i := i)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      by_contra hne
      exact hx (hs hne)
    exact (continuousAt_const (y := (0 : E))).congr (hzero.mono fun t' h' => h'.symm)

/-! ### Coefficients -/

theorem mFourier_coe (n : Fin k → ℤ) (x : Fin k → ℝ) :
    mFourier n (fun i => ((x i / 4 : ℝ) : UnitAddCircle)) = torusChar (-n) x := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, torusChar]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.neg_apply, Int.cast_neg]
  ring

theorem subset_of_cBox {c : ℝ} (hc : c < 2) : cBox k c ⊆ torusBox k := by
  intro x hx
  exact ⟨fun i => by have := hx.1 i; simp only at this ⊢; linarith,
    fun i => by have := hx.2 i; simp only at this ⊢; linarith⟩

theorem mFourierCoeff_perF {F : (Fin k → ℝ) → E} {c : ℝ} (hc : c < 2)
    (hs : Function.support F ⊆ cBox k c) (n : Fin k → ℤ) :
    mFourierCoeff (perF F) n = torusCoeff F n := by
  rw [mFourierCoeff_eq_integral (perF F) n (fun _ => -1 / 2)]
  set S := {x : Fin k → ℝ | ∀ i, x i ∈ Ioc ((fun _ : Fin k => (-1 / 2 : ℝ)) i)
    ((fun _ : Fin k => (-1 / 2 : ℝ)) i + 1)} with hS
  -- on `S` the periodization is `F (4 x)`
  have hon : ∀ x ∈ S, mFourier (-n) (fun i => (x i : UnitAddCircle)) •
      perF F (fun i => (x i : UnitAddCircle)) =
      mFourier (-n) (fun i => ((((4 : ℝ) • x) i / 4 : ℝ) : UnitAddCircle)) • F ((4 : ℝ) • x) := by
    intro x hx
    have hx' : ∀ i, x i ∈ Ioc (-1 / 2 : ℝ) (1 / 2) := fun i => by
      have := hx i; simp only at this; convert this using 2; norm_num
    simp only [perF, rep_coe (hx' _), Pi.smul_apply, smul_eq_mul]
    congr 2
    funext i; congr 1; ring
  rw [setIntegral_congr_fun (by
      exact MeasurableSet.univ_pi' (fun i => measurableSet_Ioc) |> fun h => by
        simpa [hS, Set.pi, Set.univ] using h) hon]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)]
  · rw [Measure.integral_comp_smul (μ := volume) (f := fun y : Fin k → ℝ =>
        mFourier (-n) (fun i => ((y i / 4 : ℝ) : UnitAddCircle)) • F y) (R := (4 : ℝ))]
    simp only [mFourier_coe, neg_neg, Module.finrank_fin_fun]
    rw [torusCoeff, abs_of_pos (by positivity)]
  · have : (4 : ℝ) • x ∉ cBox k c := by
      simp only [hS, mem_ofPred_eq, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      apply not_mem_cBox_of (i := i)
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hi
      rcases hi with hi | hi
      · have : 1 / 2 ≤ |x i| := by rw [abs_of_neg (by linarith)]; linarith
        linarith
      · have : 1 / 2 < |x i| := by rw [abs_of_pos (by linarith)]; linarith
        linarith
    have hF0 : F ((4 : ℝ) • x) = 0 := by
      by_contra h; exact this (hs h)
    simp [hF0]

/-! ### Inversion -/

theorem integrable_char_smul {F : (Fin k → ℝ) → E} (hF : Continuous F) {c : ℝ}
    (hs : Function.support F ⊆ cBox k c) (n : Fin k → ℤ) :
    Integrable (fun x => torusChar n x • F x) :=
  ((continuous_torusChar n).smul hF).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs).smul_left

theorem hasSum_torusCoeff_complex {F : (Fin k → ℝ) → ℂ} (hF : Continuous F) {c : ℝ} (hc : c < 2)
    (hs : Function.support F ⊆ cBox k c) (hsum : Summable (fun n => ‖torusCoeff F n‖))
    {x : Fin k → ℝ} (hx : ∀ i, |x i| < 2) :
    HasSum (fun n => torusChar (-n) x • torusCoeff F n) (F x) := by
  let f : C(UnitAddTorus (Fin k), ℂ) := ⟨perF F, continuous_perF hF hc hs⟩
  have hcoef : ∀ n, mFourierCoeff f n = torusCoeff F n := fun n => mFourierCoeff_perF hc hs n
  have hsum' : Summable (mFourierCoeff f) := by
    rw [show mFourierCoeff f = torusCoeff F from funext hcoef]; exact hsum.of_norm
  have h := hasSum_mFourier_series_apply_of_summable hsum'
    (fun i => ((x i / 4 : ℝ) : UnitAddCircle))
  have hval : f (fun i => ((x i / 4 : ℝ) : UnitAddCircle)) = F x := by
    change perF F _ = F x
    simp only [perF]
    congr 1
    funext i
    have hxi := abs_lt.1 (hx i)
    rw [rep_coe ⟨by linarith, by linarith⟩]; ring
  rw [hval] at h
  convert h using 1
  funext n
  rw [hcoef, mFourier_coe, smul_eq_mul, smul_eq_mul, mul_comm]

/-- **Fourier inversion on the torus of period four**, `E`-valued. -/
theorem hasSum_torusCoeff [CompleteSpace E] {F : (Fin k → ℝ) → E} (hF : Continuous F) {c : ℝ}
    (hc : c < 2) (hs : Function.support F ⊆ cBox k c)
    (hsum : Summable (fun n => ‖torusCoeff F n‖)) {x : Fin k → ℝ} (hx : ∀ i, |x i| < 2) :
    HasSum (fun n => torusChar (-n) x • torusCoeff F n) (F x) := by
  have hS : Summable (fun n => torusChar (-n) x • torusCoeff F n) := by
    refine Summable.of_norm ?_
    simpa [norm_smul, norm_torusChar] using hsum
  convert hS.hasSum using 1
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun φ => ?_
  have hφF : Continuous (fun y => φ (F y)) := φ.continuous.comp hF
  have hφs : Function.support (fun y => φ (F y)) ⊆ cBox k c := by
    intro y hy; apply hs; intro h0; apply hy; simp [h0]
  have hcoef : ∀ n, torusCoeff (fun y => φ (F y)) n = φ (torusCoeff F n) := by
    intro n
    rw [torusCoeff, torusCoeff, φ.map_smul_of_tower,
      ← φ.integral_comp_comm (integrable_char_smul hF hs n)]
    simp
  have hsumφ : Summable (fun n => ‖torusCoeff (fun y => φ (F y)) n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hsum.mul_left ‖φ‖)
    rw [hcoef]; exact φ.le_opNorm _
  have h := hasSum_torusCoeff_complex hφF hc hφs hsumφ hx
  simp_rw [hcoef] at h
  exact h.unique (by simpa [map_smul] using (φ.hasSum hS.hasSum))

/-- **Inversion from `2k` bounded derivatives** (rung 2 decay with `m = 2`). -/
theorem hasSum_torusCoeff_of_contDiff [CompleteSpace E] {F : (Fin k → ℝ) → E}
    (hF : ContDiff ℝ (k * 2) F) {c : ℝ} (hc : c < 2) (hs : Function.support F ⊆ cBox k c)
    {M₀ M : ℝ} (hM₀ : ∀ x, ‖F x‖ ≤ M₀) (hM : ∀ x, ‖iteratedFDeriv ℝ (k * 2) F x‖ ≤ M)
    {x : Fin k → ℝ} (hx : ∀ i, |x i| < 2) :
    HasSum (fun n => torusChar (-n) x • torusCoeff F n) (F x) := by
  refine hasSum_torusCoeff hF.continuous hc hs ?_ hx
  have hb := fun n => norm_torusCoeff_le_prod 2 hF ((hs.trans (subset_of_cBox hc))) hM₀ hM n
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (hb n).trans_eq ?_)
    ((summable_prodWeight k).mul_left (max 1 (2 * (k + 1) / π) ^ (k * 2) * max M₀ M))
  rw [div_eq_mul_inv]

end StatMech.Ising.Scaling.TorusInversion
