/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceZdDiagramSumsProof2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Lace expansion, part G3b rung 3a: the `μ`-weighted bubble

Packet P37-G3b, rung 3a. Rung 2 (`LaceZdDiagramSumsProof2.lean`) re-specified the weighted halves
of the diagram bounds to carry `1 - μ_p D̂(k)`, the prefactor of `f₃`'s weight `U_{μ_p}`
(Sky's call, 2026-12-03). This file proves the first of them, `lz2_WeightedBubbleMu`, for
`d ≥ 32` and `A ≥ 288 + 256 K Q` with the explicit `d`-independent constant `Q = lwm_Q`.

## What is proved

* `lwm_integral_shift`, `lwm_integral_shift_Dhat`: **translation invariance of the torus
  measure** `htc_torus d` for functions that factor through `(ℝ/2πℤ)^d`: the covering map is
  measure preserving onto the product Haar measure (`AddCircle.measurePreserving_mk`,
  `measurePreserving_pi`), which is translation invariant. In particular
  `∫ Φ(D̂(l - k)) dl = ∫ Φ(D̂(l)) dl` for `Φ` continuous on `[-1, 1]`.
* `lwm_integral_ft_e`: **Fourier inversion** `∫ f̂ e_w = (2π)^d f(-w)` for summable `f ≥ 0`.
* `lwm_integral_ft_shift_mul`: **modulated Parseval**
  `∫ f̂(l + k) f̂(l) e_w(l) dl = (2π)^d ∑_y f(y) f(-y - w) e^{ik·y}`.
* `lwm_tsum_one_sub_cos_fh`: with `h = ∑_{|e|=|e'|=1} f(· - e - e')` and `F = Re f̂` (`f` even),
  `∑_y (1 - cos k·y) f(y) h(y) = -(1/2)(2π)^{-d} ∫ (2d D̂)² F Δ_k F`.
* `lwm_h_le`: `h(y) ≤ (2π)^{-d} ∫ (2d D̂)² |F|` (inversion).
* `lwm_integral_Dhat_sq_ge`, `lwm_beta_ge`: `∫ D̂² ≥ (2π)^d/(2d)`, hence `β_d ≥ 1/(8d)`.
* `lwm_J_le`: uniformly in `k`, for `d ≥ 32`, `0 ≤ μ < 1` and `|F|(1 - D̂) ≤ 8`,
  `∫ D̂² |F| [Ĉ_μ(l-k)Ĉ_μ(l) + Ĉ_μ(l)Ĉ_μ(l+k) + Ĉ_μ(l-k)Ĉ_μ(l+k)] ≤ (2π)^d Q / d`
  (pointwise AM-GM with weight `d`, then translation invariance for the shifted `Ĉ_μ⁴`).
* `lwm_weightedBubbleMu`: **`lz2_WeightedBubbleMu d K A`** for `d ≥ 32`, `A ≥ 288 + 256 K Q`.

## The argument

With `f = τ_p(0, ·)` and `f ≤ δ + p g`, `g = ∑_{|e|=1} f(· - e)` (`lz2_firstBond`, applied twice):
`(1 - cos k·x) f(x)² ≤ p (1 - cos k·x) f(x) [1{|x|=1} + p h(x)]`. The `1{|x|=1}` part is
`p ∑_e (1 - cos k·e) f(e) ≤ 2dp (1 - D̂(k)) (p + 64 β_d) ≤ 288 β_d (1 - μ_p D̂(k))`. The `h` part
is the Parseval pairing above with `|Δ_k F| ≤ f₃ U_{μ_p}(k, ·)`, and `U_{μ_p}` carries exactly the
factor `16 (1 - μ_p D̂(k))`; the remaining integral is `lwm_J_le`, `O(1/d) = O(β_d)`.
The two `D̂` factors from the two first bonds are what make the bound `O(β_d)` and not
`O(d^{-1/2})`.

## Scope

* `f₁ ≤ 2`, `f₂^{abs} ≤ 8` and `f₃ ≤ K` are used; the box sum is bounded by the `ℤ^d` sum.
* `d ≥ 32` comes from `∫ (1 - D̂)^{-4} < ∞` via `lsb_integral_Dhat_pow_div_le` (`8m ≤ d`).
* Still open: `lz2_DiagramSumsNMu` (R3b, the Hara–Slade core) and adapting the consumers
  (`ltb_DiagAt`, the `f₂`/`f₃` improvements) to the `μ` weight (R3c).

## References

* G. Slade, *The Lace Expansion and its Applications*, LNM 1879 (2006), Ch. 5.
* T. Hara, G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990) 333–391.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real

namespace StatMech.Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. Translation invariance of the torus measure -/

instance lwm_fact_two_pi : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The coordinatewise covering map `ℝ^d → (ℝ / 2πℤ)^d`. -/
def lwm_mk (l : Fin d → ℝ) : Fin d → AddCircle (2 * π) := fun i => (l i : AddCircle (2 * π))

theorem lwm_mp_mk : MeasurePreserving (lwm_mk (d := d)) (htc_torus d) volume := by
  have h1 : MeasurePreserving (fun t : ℝ => (t : AddCircle (2 * π)))
      (volume.restrict (Set.Ioc (-π) π)) volume := by
    have := AddCircle.measurePreserving_mk (2 * π) (-π)
    rwa [show -π + 2 * π = π by ring] at this
  exact measurePreserving_pi _ _ fun _ => h1

theorem lwm_mk_sub (l k : Fin d → ℝ) : lwm_mk (l - k) = lwm_mk l - lwm_mk k := by
  funext i
  simp [lwm_mk]

/-- **Translation invariance on the torus**, for a function that factors through the circle. -/
theorem lwm_integral_shift (G : (Fin d → AddCircle (2 * π)) → ℝ) (hG : Continuous G)
    (k : Fin d → ℝ) :
    ∫ l, G (lwm_mk (l - k)) ∂htc_torus d = ∫ l, G (lwm_mk l) ∂htc_torus d := by
  have h := lwm_mp_mk (d := d)
  simp_rw [lwm_mk_sub]
  have e1 : ∫ l, G (lwm_mk l - lwm_mk k) ∂htc_torus d = ∫ y, G (y - lwm_mk k) := by
    rw [← h.map_eq, integral_map h.measurable.aemeasurable]
    exact (hG.comp (continuous_sub_right _)).aestronglyMeasurable
  have e2 : ∫ l, G (lwm_mk l) ∂htc_torus d = ∫ y, G y := by
    rw [← h.map_eq, integral_map h.measurable.aemeasurable]
    exact hG.aestronglyMeasurable
  rw [e1, e2]
  exact integral_sub_right_eq_self G (lwm_mk k)

/-- `D̂` on the circle: `(1/d) ∑_i cos θ_i`. -/
def lwm_DA (θ : Fin d → AddCircle (2 * π)) : ℝ := (1 / (d : ℝ)) * ∑ i, Real.Angle.cos (θ i)

theorem lwm_continuous_DA : Continuous (lwm_DA (d := d)) := by
  have h : Continuous fun θ : Fin d → AddCircle (2 * π) => ∑ i, Real.Angle.cos (θ i) :=
    continuous_finsetSum _ fun i _ => Real.Angle.continuous_cos.comp (continuous_apply i)
  exact Continuous.mul (continuous_const (y := 1 / (d : ℝ))) h

theorem lwm_DA_mk (l : Fin d → ℝ) : lwm_DA (lwm_mk l) = htc_Dhat l := by
  simp only [lwm_DA, lwm_mk, htc_Dhat]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => Real.Angle.cos_coe (l i))

theorem lwm_DA_mem (hd : 0 < d) (θ : Fin d → AddCircle (2 * π)) :
    lwm_DA θ ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨l, rfl⟩ : ∃ l : Fin d → ℝ, lwm_mk l = θ :=
    ⟨fun i => Function.surjInv QuotientAddGroup.mk_surjective (θ i),
      funext fun i => Function.surjInv_eq QuotientAddGroup.mk_surjective (θ i)⟩
  rw [lwm_DA_mk]
  exact ⟨htc_neg_one_le_Dhat hd l, htc_Dhat_le_one hd l⟩

/-- **Translation invariance for functions of `D̂`.** -/
theorem lwm_integral_shift_Dhat (hd : 0 < d) {Φ : ℝ → ℝ} (hΦ : ContinuousOn Φ (Set.Icc (-1) 1))
    (k : Fin d → ℝ) :
    ∫ l, Φ (htc_Dhat (l - k)) ∂htc_torus d = ∫ l, Φ (htc_Dhat l) ∂htc_torus d := by
  have hG : Continuous fun θ => Φ (lwm_DA θ) :=
    hΦ.comp_continuous lwm_continuous_DA (lwm_DA_mem hd)
  have := lwm_integral_shift _ hG k
  simpa only [lwm_DA_mk] using this

/-! ## B. Fourier inversion and modulated Parseval on `ℤ^d` -/

theorem lwm_e_add_left (l k : Fin d → ℝ) (x : Site d) :
    htc_e (l + k) x = htc_e l x * htc_e k x := by
  rw [htc_e, htc_e, htc_e, ← Complex.exp_add]
  congr 1
  simp only [htc_dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  push_cast; ring

theorem lwm_re_e (k : Fin d → ℝ) (x : Site d) : (htc_e k x).re = Real.cos (htc_dot k x) := by
  rw [htc_e, Complex.exp_ofReal_mul_I_re]

section Inv

variable (f : Site d → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfs : Summable f)
include hf0 hfs

/-- **Fourier inversion.** `∫ f̂ e_w = (2π)^d f(-w)`. -/
theorem lwm_integral_ft_e (w : Site d) :
    ∫ l, htc_ft f l * htc_e l w ∂htc_torus d = ((2 * π : ℂ)) ^ d * (f (-w) : ℂ) := by
  set F : Site d → (Fin d → ℝ) → ℂ := fun x l => (f x : ℂ) * htc_e l (x + w)
  have hFint : ∀ x, Integrable (F x) (htc_torus d) := by
    intro x
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound (htc_continuous_e _).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun l => (htc_norm_e l _).le
  have hnorm : ∀ x, ∫ l, ‖F x l‖ ∂htc_torus d = f x * (htc_torus d).real Set.univ := by
    intro x
    have : ∀ l, ‖F x l‖ = f x := fun l => by
      simp only [F, norm_mul, htc_norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (hf0 x)]
    simp only [this, integral_const, smul_eq_mul, mul_comm]
  have hFsum : Summable fun x => ∫ l, ‖F x l‖ ∂htc_torus d := by
    simp_rw [hnorm]
    exact hfs.mul_right _
  have hpt : ∀ l, htc_ft f l * htc_e l w = ∑' x, F x l := by
    intro l
    rw [htc_ft, ← tsum_mul_right]
    refine tsum_congr fun x => ?_
    simp only [F, htc_e_add]
    ring
  simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm hFint hFsum]
  simp only [F, integral_const_mul, htc_integral_e]
  rw [tsum_eq_single (-w)]
  · simp only [neg_add_cancel, ite_true]; ring
  · intro x hx
    have : x + w ≠ 0 := fun h => hx (eq_neg_of_add_eq_zero_left h)
    simp [this]

/-- **Modulated Parseval.**
`∫ f̂(l + k) f̂(l) e_w(l) dl = (2π)^d ∑_y f(y) f(-y - w) e^{ik·y}`. -/
theorem lwm_integral_ft_shift_mul (k : Fin d → ℝ) (w : Site d) :
    ∫ l, htc_ft f (l + k) * htc_ft f l * htc_e l w ∂htc_torus d =
      ((2 * π : ℂ)) ^ d * ∑' y, ((f y * f (-y - w) : ℝ) : ℂ) * htc_e k y := by
  set F : Site d × Site d → (Fin d → ℝ) → ℂ := fun z l =>
    ((f z.1 * f z.2 : ℝ) : ℂ) * htc_e k z.1 * htc_e l (z.1 + z.2 + w)
  have hFint : ∀ z, Integrable (F z) (htc_torus d) := by
    intro z
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound (htc_continuous_e _).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun l => (htc_norm_e l _).le
  have hnorm : ∀ z, ∫ l, ‖F z l‖ ∂htc_torus d = f z.1 * f z.2 * (htc_torus d).real Set.univ := by
    intro z
    have : ∀ l, ‖F z l‖ = f z.1 * f z.2 := fun l => by
      simp only [F, norm_mul, htc_norm_e, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (hf0 z.1) (hf0 z.2))]
    simp only [this, integral_const, smul_eq_mul, mul_comm]
  have hFsum : Summable fun z => ∫ l, ‖F z l‖ ∂htc_torus d := by
    simp_rw [hnorm]
    exact (htc_summable_prod2 f hf0 hfs).mul_right _
  have hpt : ∀ l, htc_ft f (l + k) * htc_ft f l * htc_e l w = ∑' z, F z l := by
    intro l
    rw [htc_ft, htc_ft, tsum_mul_tsum_of_summable_norm (htc_summable_norm_term f hf0 hfs _)
      (htc_summable_norm_term f hf0 hfs _), ← tsum_mul_right]
    refine tsum_congr fun z => ?_
    simp only [F, htc_e_add, lwm_e_add_left]
    push_cast; ring
  simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm hFint hFsum]
  simp only [F, integral_const_mul, htc_integral_e]
  set T : Site d × Site d → ℂ := fun z => ((f z.1 * f z.2 : ℝ) : ℂ) * htc_e k z.1 *
    (if z.1 + z.2 + w = 0 then ((2 * π : ℂ)) ^ d else 0) with hT
  have hTn : ∀ z, ‖T z‖ ≤ f z.1 * f z.2 * (2 * π) ^ d := fun z => by
    simp only [T, norm_mul, htc_norm_e, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (hf0 z.1) (hf0 z.2))]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hf0 z.1) (hf0 z.2))
    split_ifs
    · rw [norm_pow, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    · rw [norm_zero]; positivity
  have hTs : Summable T :=
    Summable.of_norm_bounded ((htc_summable_prod2 f hf0 hfs).mul_right _) hTn
  rw [hTs.tsum_prod' (fun a => hTs.comp_injective (Prod.mk_right_injective a)), ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (-a - w)]
  · have h0 : a + (-a - w) + w = 0 := by abel
    simp only [T, h0, ite_true]
    ring
  · intro b hb
    have : a + b + w ≠ 0 := fun h => hb (by
      have h' : b = -a - w + (a + b + w) := by abel
      rw [h', h, add_zero])
    simp [T, this]

end Inv

/-! ## C. Two nearest-neighbour steps: `h = ∑_{|e|,|e'|=1} f(· - e - e')` -/

/-- `h(y) = ∑_{|e| = |e'| = 1} f(y - e - e')`, whose transform is `(2d D̂)² f̂`. -/
def lwm_h (f : Site d → ℝ) (y : Site d) : ℝ :=
  ∑ j : Fin d × Bool, ∑ j' : Fin d × Bool, f (y - lzs_nb j - lzs_nb j')

theorem lwm_integrable_of_bound {g : (Fin d → ℝ) → ℂ} (hg : Continuous g) (C : ℝ)
    (hC : ∀ l, ‖g l‖ ≤ C) : Integrable g (htc_torus d) :=
  Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)

theorem lwm_integrable_of_bound_re {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) (C : ℝ)
    (hC : ∀ l, |g l| ≤ C) : Integrable g (htc_torus d) :=
  Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun l => by
    rw [Real.norm_eq_abs]; exact hC l)

section H

variable (f : Site d → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hfs : Summable f)
  (heven : ∀ x, f (-x) = f x)

theorem lwm_norm_ft_le (hf0 : ∀ x, 0 ≤ f x) (hfs : Summable f) (l : Fin d → ℝ) :
    ‖htc_ft f l‖ ≤ ∑' x, f x := by
  refine (norm_tsum_le_tsum_norm (htc_summable_norm_term f hf0 hfs l)).trans (le_of_eq ?_)
  refine tsum_congr fun x => ?_
  rw [norm_mul, htc_norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (hf0 x)]

include hf0 hfs heven in
theorem lwm_ft_eq_re (l : Fin d → ℝ) : htc_ft f l = ((htc_ft f l).re : ℂ) :=
  Complex.ext (by simp) (by simp [htc_ft_im_eq_zero f hf0 hfs heven l])

include hf0 hfs heven in
theorem lwm_abs_re_ft_le (l : Fin d → ℝ) : |(htc_ft f l).re| ≤ ∑' x, f x := by
  have h := lwm_norm_ft_le f hf0 hfs l
  rwa [lwm_ft_eq_re f hf0 hfs heven l, Complex.norm_real, Real.norm_eq_abs] at h

theorem lwm_continuous_re_ft (hf0 : ∀ x, 0 ≤ f x) (hfs : Summable f) :
    Continuous fun l => (htc_ft f l).re :=
  Complex.continuous_re.comp (htc_continuous_ft f hf0 hfs)

include hf0 hf1 hfs heven in
/-- `∑_y h(y) f(y) e^{ik·y} = (2π)^{-d} ∫ f̂(l + k) f̂(l) (2d D̂(l))² dl`. -/
theorem lwm_tsum_h_e (hd : 0 < d) (k : Fin d → ℝ) :
    ∑' y, ((lwm_h f y * f y : ℝ) : ℂ) * htc_e k y =
      (((2 * π : ℂ)) ^ d)⁻¹ * ∫ l, htc_ft f (l + k) * htc_ft f l *
        (((2 * d * htc_Dhat l) ^ 2 : ℝ) : ℂ) ∂htc_torus d := by
  have hpi : ((2 * π : ℂ)) ^ d ≠ 0 := pow_ne_zero _ (by
    exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity))
  have hsj : ∀ w : Site d, Summable fun y => ((f y * f (-y - w) : ℝ) : ℂ) * htc_e k y := by
    intro w
    refine Summable.of_norm_bounded hfs fun y => ?_
    rw [norm_mul, htc_norm_e, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (hf0 _) (hf0 _))]
    exact mul_le_of_le_one_right (hf0 _) (hf1 _)
  have hterm : ∀ y, ((lwm_h f y * f y : ℝ) : ℂ) * htc_e k y = ∑ j : Fin d × Bool,
      ∑ j' : Fin d × Bool, ((f y * f (-y - (-lzs_nb j + -lzs_nb j')) : ℝ) : ℂ) * htc_e k y := by
    intro y
    simp only [lwm_h, Finset.sum_mul]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j' _ => ?_
    have : -y - (-lzs_nb j + -lzs_nb j') = -(y - lzs_nb j - lzs_nb j') := by abel
    rw [this, heven]
    ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum fun j _ => summable_sum fun j' _ => hsj _]
  simp_rw [Summable.tsum_finsetSum fun j' _ => hsj _]
  have hint : ∀ w : Site d, Integrable (fun l => htc_ft f (l + k) * htc_ft f l * htc_e l w)
      (htc_torus d) := fun w => by
    refine lwm_integrable_of_bound (((htc_continuous_ft f hf0 hfs).comp
      (continuous_id.add continuous_const)).mul (htc_continuous_ft f hf0 hfs)
        |>.mul (htc_continuous_e w))
      ((∑' x, f x) * (∑' x, f x)) fun l => ?_
    rw [norm_mul, norm_mul, htc_norm_e, mul_one]
    exact mul_le_mul (lwm_norm_ft_le f hf0 hfs _) (lwm_norm_ft_le f hf0 hfs _) (norm_nonneg _)
      (tsum_nonneg hf0)
  have hone : ∀ w : Site d, ∑' y, ((f y * f (-y - w) : ℝ) : ℂ) * htc_e k y =
      (((2 * π : ℂ)) ^ d)⁻¹ * ∫ l, htc_ft f (l + k) * htc_ft f l * htc_e l w ∂htc_torus d := by
    intro w
    rw [lwm_integral_ft_shift_mul f hf0 hfs k w, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  simp_rw [hone, ← Finset.mul_sum]
  congr 1
  calc ∑ j : Fin d × Bool, ∑ j' : Fin d × Bool, ∫ l, htc_ft f (l + k) * htc_ft f l *
          htc_e l (-lzs_nb j + -lzs_nb j') ∂htc_torus d
      = ∑ j : Fin d × Bool, ∫ l, ∑ j' : Fin d × Bool, htc_ft f (l + k) * htc_ft f l *
          htc_e l (-lzs_nb j + -lzs_nb j') ∂htc_torus d :=
        Finset.sum_congr rfl fun j _ => (integral_finsetSum _ fun j' _ => hint _).symm
    _ = ∫ l, ∑ j : Fin d × Bool, ∑ j' : Fin d × Bool, htc_ft f (l + k) * htc_ft f l *
          htc_e l (-lzs_nb j + -lzs_nb j') ∂htc_torus d :=
        (integral_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => hint _).symm
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun l => ?_)
      simp only
      simp_rw [htc_e_add, ← Finset.mul_sum, ← Finset.sum_mul, lzs_sum_e_neg_nb hd l]
      push_cast; ring

include hf0 hf1 hfs heven in
/-- `∑_y h(y) f(y) cos(k·y) = (2π)^{-d} ∫ (2d D̂(l))² F(l + k) F(l) dl`, `F = Re f̂`. -/
theorem lwm_tsum_h_cos (hd : 0 < d) (k : Fin d → ℝ) :
    ∑' y, lwm_h f y * f y * Real.cos (htc_dot k y) =
      ((2 * π) ^ d)⁻¹ * ∫ l, (2 * d * htc_Dhat l) ^ 2 * (htc_ft f (l + k)).re *
        (htc_ft f l).re ∂htc_torus d := by
  have h := congrArg Complex.re (lwm_tsum_h_e f hf0 hf1 hfs heven hd k)
  have hs : Summable fun y => ((lwm_h f y * f y : ℝ) : ℂ) * htc_e k y := by
    refine Summable.of_norm_bounded (g := fun y => lwm_h f y) ?_ fun y => ?_
    · exact summable_sum fun j _ => summable_sum fun j' _ => by
        simpa [Function.comp_def, sub_sub] using
          (Equiv.subRight (lzs_nb j + lzs_nb j')).summable_iff.mpr hfs
    · rw [norm_mul, htc_norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h0 : 0 ≤ lwm_h f y := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun j' _ => hf0 _
      rw [abs_of_nonneg (mul_nonneg h0 (hf0 y))]
      exact mul_le_of_le_one_right h0 (hf1 y)
  rw [Complex.re_tsum hs] at h
  simp only [Complex.re_ofReal_mul, lwm_re_e] at h
  rw [h]
  have hc : (((2 * π : ℂ)) ^ d)⁻¹ = ((((2 * π) ^ d)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.re_ofReal_mul]
  congr 1
  have hpt : ∀ l, htc_ft f (l + k) * htc_ft f l * (((2 * d * htc_Dhat l) ^ 2 : ℝ) : ℂ) =
      (((2 * d * htc_Dhat l) ^ 2 * (htc_ft f (l + k)).re * (htc_ft f l).re : ℝ) : ℂ) := by
    intro l
    rw [lwm_ft_eq_re f hf0 hfs heven (l + k), lwm_ft_eq_re f hf0 hfs heven l]
    simp only [Complex.ofReal_re]
    push_cast; ring
  simp_rw [hpt]
  rw [integral_complex_ofReal, Complex.ofReal_re]

theorem lwm_dot_zero (y : Site d) : htc_dot (0 : Fin d → ℝ) y = 0 := by simp [htc_dot]

theorem lwm_dot_neg_left (k : Fin d → ℝ) (y : Site d) : htc_dot (-k) y = -htc_dot k y := by
  simp [htc_dot, Finset.sum_neg_distrib]

theorem lwm_abs_Dhat_sq_le (hd : 0 < d) (l : Fin d → ℝ) :
    |(2 * d * htc_Dhat l) ^ 2| ≤ (2 * (d : ℝ)) ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _), mul_pow]
  have : htc_Dhat l ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (lsb_abs_Dhat_le hd l)
  nlinarith [sq_nonneg (2 * (d : ℝ))]

include hf0 hfs heven in
theorem lwm_integrable_G (hd : 0 < d) (k : Fin d → ℝ) :
    Integrable (fun l => (2 * d * htc_Dhat l) ^ 2 * (htc_ft f (l + k)).re * (htc_ft f l).re)
      (htc_torus d) := by
  refine lwm_integrable_of_bound_re (((continuous_const.mul lsb_continuous_Dhat).pow 2).mul
    ((lwm_continuous_re_ft f hf0 hfs).comp (continuous_id.add continuous_const))
      |>.mul (lwm_continuous_re_ft f hf0 hfs)) ((2 * (d : ℝ)) ^ 2 * (∑' x, f x) * (∑' x, f x))
    fun l => ?_
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul (lwm_abs_Dhat_sq_le hd l) (lwm_abs_re_ft_le f hf0 hfs heven _)
    (abs_nonneg _) (by positivity)) (lwm_abs_re_ft_le f hf0 hfs heven _) (abs_nonneg _)
    (mul_nonneg (by positivity) (tsum_nonneg hf0))

include hf0 hf1 hfs in
theorem lwm_summable_hf : Summable fun y => lwm_h f y * f y := by
  have hh : Summable (lwm_h f) := summable_sum fun j _ => summable_sum fun j' _ => by
    simpa [Function.comp_def, sub_sub] using
      (Equiv.subRight (lzs_nb j + lzs_nb j')).summable_iff.mpr hfs
  refine hh.of_nonneg_of_le (fun y => mul_nonneg (Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun j' _ => hf0 _) (hf0 y)) fun y => ?_
  exact mul_le_of_le_one_right (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun j' _ => hf0 _)
    (hf1 y)

include hf0 hf1 hfs heven in
/-- **The weighted pairing by Parseval.**
`∑_y (1 - cos k·y) f(y) h(y) = -(1/2)(2π)^{-d} ∫ (2d D̂)² F Δ_k F`, `F = Re f̂`. -/
theorem lwm_tsum_one_sub_cos_fh (hd : 0 < d) (k : Fin d → ℝ) :
    ∑' y, (1 - Real.cos (htc_dot k y)) * (f y * lwm_h f y) =
      -(1 / 2) * ((2 * π) ^ d)⁻¹ * ∫ l, (2 * d * htc_Dhat l) ^ 2 * (htc_ft f l).re *
        lsb_lap (fun l => (htc_ft f l).re) k l ∂htc_torus d := by
  have hs := lwm_summable_hf f hf0 hf1 hfs
  have hsc : ∀ k : Fin d → ℝ, Summable fun y => lwm_h f y * f y * Real.cos (htc_dot k y) :=
    fun k => hs.of_norm_bounded fun y => by
      have h0 : 0 ≤ lwm_h f y * f y := mul_nonneg (Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun j' _ => hf0 _) (hf0 y)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs (Real.cos _), abs_of_nonneg h0]
      exact mul_le_of_le_one_right h0 (Real.abs_cos_le_one _)
  have h0 := lwm_tsum_h_cos f hf0 hf1 hfs heven hd 0
  have hk := lwm_tsum_h_cos f hf0 hf1 hfs heven hd k
  have hk' := lwm_tsum_h_cos f hf0 hf1 hfs heven hd (-k)
  simp only [lwm_dot_zero, Real.cos_zero, mul_one, add_zero] at h0
  simp only [lwm_dot_neg_left, Real.cos_neg] at hk'
  have hsplit : ∑' y, (1 - Real.cos (htc_dot k y)) * (f y * lwm_h f y) =
      ∑' y, lwm_h f y * f y - ∑' y, lwm_h f y * f y * Real.cos (htc_dot k y) := by
    rw [← hs.tsum_sub (hsc k)]
    exact tsum_congr fun y => by ring
  rw [hsplit, h0, show ∑' y, lwm_h f y * f y * Real.cos (htc_dot k y) =
    (∑' y, lwm_h f y * f y * Real.cos (htc_dot k y) +
      ∑' y, lwm_h f y * f y * Real.cos (htc_dot k y)) / 2 by ring]
  nth_rewrite 2 [hk']
  rw [hk]
  have i0 := lwm_integrable_G f hf0 hfs heven hd 0
  have ik := lwm_integrable_G f hf0 hfs heven hd k
  have ik' := lwm_integrable_G f hf0 hfs heven hd (-k)
  simp only [add_zero] at i0
  have hR : ∫ l, (2 * d * htc_Dhat l) ^ 2 * (htc_ft f l).re *
      lsb_lap (fun l => (htc_ft f l).re) k l ∂htc_torus d =
      ∫ l, (2 * d * htc_Dhat l) ^ 2 * (htc_ft f (l + k)).re * (htc_ft f l).re ∂htc_torus d +
      ∫ l, (2 * d * htc_Dhat l) ^ 2 * (htc_ft f (l + -k)).re * (htc_ft f l).re ∂htc_torus d -
      2 * ∫ l, (2 * d * htc_Dhat l) ^ 2 * (htc_ft f l).re * (htc_ft f l).re ∂htc_torus d := by
    calc _ = ∫ l, ((2 * d * htc_Dhat l) ^ 2 * (htc_ft f (l + k)).re * (htc_ft f l).re +
            (2 * d * htc_Dhat l) ^ 2 * (htc_ft f (l + -k)).re * (htc_ft f l).re) -
            2 * ((2 * d * htc_Dhat l) ^ 2 * (htc_ft f l).re * (htc_ft f l).re) ∂htc_torus d := by
          refine integral_congr_ae (Eventually.of_forall fun l => ?_)
          simp only [lsb_lap, ← sub_eq_add_neg]
          ring
      _ = _ := by
          have e1 := integral_sub (ik.add ik') (i0.const_mul 2)
          have e2 := integral_add ik ik'
          simp only [Pi.add_apply] at e1
          rw [e1, e2, integral_const_mul]
  rw [hR]
  ring

include hf0 hfs heven in
/-- **Pointwise bound on `h` by inversion.** `h(y) ≤ (2π)^{-d} ∫ (2d D̂)² |F|`, `F = Re f̂`. -/
theorem lwm_h_le (hd : 0 < d) (y : Site d) :
    lwm_h f y ≤
      ((2 * π) ^ d)⁻¹ * ∫ l, (2 * d * htc_Dhat l) ^ 2 * |(htc_ft f l).re| ∂htc_torus d := by
  have hpi : (0 : ℝ) < (2 * π) ^ d := by positivity
  have hint : ∀ w : Site d, Integrable (fun l => htc_ft f l * htc_e l w) (htc_torus d) :=
    fun w => lwm_integrable_of_bound ((htc_continuous_ft f hf0 hfs).mul (htc_continuous_e w))
      (∑' x, f x) fun l => by
        rw [norm_mul, htc_norm_e, mul_one]; exact lwm_norm_ft_le f hf0 hfs l
  have hinv : ∀ z : Site d, f z = ((2 * π) ^ d)⁻¹ * (∫ l, htc_ft f l * htc_e l (-z)
      ∂htc_torus d).re := by
    intro z
    rw [lwm_integral_ft_e f hf0 hfs (-z), neg_neg]
    have : ((2 * π : ℂ)) ^ d * (f z : ℂ) = (((2 * π) ^ d * f z : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re, ← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul]
  have hsum : lwm_h f y = ((2 * π) ^ d)⁻¹ * (∫ l, htc_ft f l * htc_e l (-y) *
      (((2 * d * htc_Dhat l) ^ 2 : ℝ) : ℂ) ∂htc_torus d).re := by
    unfold lwm_h
    simp_rw [hinv, ← Finset.mul_sum, ← Complex.re_sum]
    congr 2
    calc ∑ j : Fin d × Bool, ∑ j' : Fin d × Bool, ∫ l, htc_ft f l *
          htc_e l (-(y - lzs_nb j - lzs_nb j')) ∂htc_torus d
        = ∑ j : Fin d × Bool, ∫ l, ∑ j' : Fin d × Bool, htc_ft f l *
          htc_e l (-(y - lzs_nb j - lzs_nb j')) ∂htc_torus d :=
          Finset.sum_congr rfl fun j _ => (integral_finsetSum _ fun j' _ => hint _).symm
      _ = ∫ l, ∑ j : Fin d × Bool, ∑ j' : Fin d × Bool, htc_ft f l *
          htc_e l (-(y - lzs_nb j - lzs_nb j')) ∂htc_torus d :=
          (integral_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => hint _).symm
      _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun l => ?_)
        simp only
        have he : ∀ j j' : Fin d × Bool, htc_e l (-(y - lzs_nb j - lzs_nb j')) =
            htc_e l (-y) * (htc_e l (lzs_nb j) * htc_e l (lzs_nb j')) := fun j j' => by
          rw [show -(y - lzs_nb j - lzs_nb j') = -y + (lzs_nb j + lzs_nb j') by abel,
            htc_e_add, htc_e_add]
        simp_rw [he, ← Finset.mul_sum, ← Finset.sum_mul, lzs_sum_e_nb hd l]
        push_cast; ring
  rw [hsum]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpi.le)
  refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans (le_of_eq ?_))
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  simp only
  rw [norm_mul, norm_mul, htc_norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
    lwm_ft_eq_re f hf0 hfs heven l, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  ring

end H

/-! ## D. Simple-random-walk integrals -/

theorem lwm_nb_add_flip (j : Fin d × Bool) : lzs_nb j + lzs_nb (j.1, !j.2) = 0 := by
  obtain ⟨i, b⟩ := j
  cases b <;> simp [lzs_nb]

/-- `∫ (2d D̂)² = (2π)^d #{(e, e') : e + e' = 0}`. -/
theorem lwm_integral_two_d_Dhat_sq (hd : 0 < d) :
    ∫ l, (2 * d * htc_Dhat l) ^ 2 ∂htc_torus d = ∑ j : Fin d × Bool, ∑ j' : Fin d × Bool,
      (if lzs_nb j + lzs_nb j' = 0 then (2 * π) ^ d else 0 : ℝ) := by
  have hint : ∀ w : Site d, Integrable (fun l => htc_e l w) (htc_torus d) := fun w =>
    lwm_integrable_of_bound (htc_continuous_e w) 1 fun l => (htc_norm_e l w).le
  have hpt : ∀ l, (((2 * d * htc_Dhat l) ^ 2 : ℝ) : ℂ) =
      ∑ j : Fin d × Bool, ∑ j' : Fin d × Bool, htc_e l (lzs_nb j + lzs_nb j') := by
    intro l
    simp_rw [htc_e_add]
    rw [← Finset.sum_mul_sum, lzs_sum_e_nb hd l]
    push_cast; ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hpt]
  calc ∫ l, ∑ j : Fin d × Bool, ∑ j' : Fin d × Bool, htc_e l (lzs_nb j + lzs_nb j') ∂htc_torus d
      = ∑ j : Fin d × Bool, ∫ l, ∑ j' : Fin d × Bool, htc_e l (lzs_nb j + lzs_nb j')
          ∂htc_torus d :=
        integral_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => hint _
    _ = ∑ j : Fin d × Bool, ∑ j' : Fin d × Bool, ∫ l, htc_e l (lzs_nb j + lzs_nb j')
          ∂htc_torus d :=
        Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun j' _ => hint _
    _ = _ := by
        simp_rw [htc_integral_e]
        push_cast
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
        split_ifs <;> simp

/-- **`∫ D̂² ≥ (2π)^d / (2d)`** (in fact equality: the SRW returns in two steps w.p. `1/(2d)`). -/
theorem lwm_integral_Dhat_sq_ge (hd : 0 < d) :
    (2 * π) ^ d / (2 * d) ≤ ∫ l, htc_Dhat l ^ 2 ∂htc_torus d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hpi : (0 : ℝ) < (2 * π) ^ d := by positivity
  have h1 := lwm_integral_two_d_Dhat_sq hd
  have hexp : ∫ l, (2 * d * htc_Dhat l) ^ 2 ∂htc_torus d =
      (2 * d) ^ 2 * ∫ l, htc_Dhat l ^ 2 ∂htc_torus d := by
    rw [← integral_const_mul]; congr 1; funext l; ring
  have hlow : ∑ j : Fin d × Bool, (2 * π) ^ d ≤ ∑ j : Fin d × Bool, ∑ j' : Fin d × Bool,
      (if lzs_nb j + lzs_nb j' = 0 then (2 * π) ^ d else 0 : ℝ) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have := Finset.single_le_sum (f := fun j' : Fin d × Bool =>
      (if lzs_nb j + lzs_nb j' = 0 then (2 * π) ^ d else 0 : ℝ))
      (fun j' _ => by positivity) (Finset.mem_univ (j.1, !j.2))
    simpa [lwm_nb_add_flip j] using this
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul] at hlow
  rw [← h1, hexp] at hlow
  rw [div_le_iff₀ (by positivity)]
  push_cast at hlow
  nlinarith

/-- **`β_d ≥ 1/(8d)`** for `d ≥ 16`. -/
theorem lwm_beta_ge (hd : 16 ≤ d) : 1 / (8 * d) ≤ lbc_beta d := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hpi : (0 : ℝ) < (2 * π) ^ d := by positivity
  obtain ⟨hI2, -⟩ := lsb_integral_Dhat_pow_div_le hd0 1 2 (by omega)
  have hI3 : 0 ≤ ∫ k, htc_Dhat k ^ (2 * 1) / (1 - htc_Dhat k) ^ 3 ∂htc_torus d :=
    integral_nonneg fun k => div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
      (pow_nonneg (ltb_one_sub_Dhat_nonneg hd0 k) _)
  have hq : Integrable (fun l => htc_Dhat l ^ 2 / 4) (htc_torus d) :=
    lwm_integrable_of_bound_re ((lsb_continuous_Dhat.pow 2).div_const 4) 1 fun l => by
      have : htc_Dhat l ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (lsb_abs_Dhat_le hd0 l)
      rw [abs_of_nonneg (by positivity)]; linarith
  have hmono : ∫ l, htc_Dhat l ^ 2 / 4 ∂htc_torus d ≤
      ∫ k, htc_Dhat k ^ (2 * 1) / (1 - htc_Dhat k) ^ 2 ∂htc_torus d := by
    refine integral_mono_ae hq hI2 ?_
    filter_upwards [lzs_ae_one_sub_Dhat_pos hd0] with l hl
    have h2 := ltb_one_sub_Dhat_le_two hd0 l
    change htc_Dhat l ^ 2 / 4 ≤ htc_Dhat l ^ (2 * 1) / (1 - htc_Dhat l) ^ 2
    rw [show 2 * 1 = 2 from rfl]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  have hge := lwm_integral_Dhat_sq_ge hd0
  rw [integral_div] at hmono
  unfold lbc_beta
  rw [div_le_div_iff₀ (by positivity) hpi]
  have : (2 * π) ^ d / (2 * d) / 4 ≤ ∫ k, htc_Dhat k ^ (2 * 1) / (1 - htc_Dhat k) ^ 2
      ∂htc_torus d := (div_le_div_of_nonneg_right hge (by norm_num)).trans hmono
  rw [div_div, div_le_iff₀ (by positivity)] at this
  nlinarith

/-! ## E. The shifted three-propagator integral -/

/-- The constant `Q = 32 C_{1,3} + 64 C_{2,2} + 16 C_{0,4}` (independent of `d`). -/
def lwm_Q : ℝ := 32 * lsb_C 1 3 + 64 * lsb_C 2 2 + 16 * lsb_C 0 4

theorem lwm_Q_nonneg : 0 ≤ lwm_Q := by
  unfold lwm_Q
  have := lsb_C_pos 1 3; have := lsb_C_pos 2 2; have := lsb_C_pos 0 4
  positivity

section Chat

variable {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
include hμ0 hμ1

theorem lwm_den_pos (hd : 0 < d) (l : Fin d → ℝ) : 0 < 1 - μ * htc_Dhat l := by
  have h := (lsb_den_ge (sub_pos.mpr hμ1) hμ0 le_rfl (htc_Dhat_le_one hd l)
    (htc_neg_one_le_Dhat hd l)).1
  linarith [sub_pos.mpr hμ1]

theorem lwm_Chat_pos (hd : 0 < d) (l : Fin d → ℝ) : 0 < lsb_Chat μ l := by
  unfold lsb_Chat; have := lwm_den_pos hμ0 hμ1 hd l; positivity

theorem lwm_Chat_le (hd : 0 < d) (l : Fin d → ℝ) : lsb_Chat μ l ≤ 1 / (1 - μ) := by
  have h := lsb_C_bound (sub_pos.mpr hμ1) hμ0 le_rfl (lsb_abs_Dhat_le hd l)
  have hp := lwm_Chat_pos hμ0 hμ1 hd l
  unfold lsb_Chat at hp ⊢
  rwa [abs_of_pos hp] at h

theorem lwm_continuousOn_inv_pow (n : ℕ) :
    ContinuousOn (fun x : ℝ => (1 / (1 - μ * x)) ^ n) (Set.Icc (-1) 1) := by
  have hden : ContinuousOn (fun x : ℝ => 1 - μ * x) (Set.Icc (-1) 1) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hne : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 1 - μ * x ≠ 0 := fun x hx => by
    have := (lsb_den_ge (sub_pos.mpr hμ1) hμ0 le_rfl hx.2 hx.1).1
    exact ne_of_gt (by linarith [sub_pos.mpr hμ1])
  exact (continuousOn_const.div hden hne).pow n

theorem lwm_continuous_Chat (hd : 0 < d) : Continuous (lsb_Chat (d := d) μ) := by
  have h := (lwm_continuousOn_inv_pow hμ0 hμ1 1).comp_continuous lsb_continuous_Dhat
    (fun l => ⟨htc_neg_one_le_Dhat hd l, htc_Dhat_le_one hd l⟩)
  have he : lsb_Chat (d := d) μ = fun l => (1 / (1 - μ * htc_Dhat l)) ^ 1 := by
    funext l; simp [lsb_Chat]
  rw [he]; exact h

/-- `Ĉ_μ(l) (1 - D̂(l)) ≤ 2`. -/
theorem lwm_Chat_mul_le (hd : 0 < d) (l : Fin d → ℝ) :
    lsb_Chat μ l * (1 - htc_Dhat l) ≤ 2 := by
  have h := lz2_one_sub_le_two_mul hμ0 hμ1.le (htc_Dhat_le_one hd l) (htc_neg_one_le_Dhat hd l)
  have hp := lwm_den_pos hμ0 hμ1 hd l
  unfold lsb_Chat
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hp]
  linarith

/-- `∫ Ĉ_μ⁴ ≤ 16 ∫ (1 - D̂)^{-4}`. -/
theorem lwm_integral_Chat_pow_four_le (hd : 32 ≤ d) :
    ∫ l, lsb_Chat μ l ^ 4 ∂htc_torus d ≤
      16 * ∫ l, htc_Dhat l ^ (2 * 0) / (1 - htc_Dhat l) ^ 4 ∂htc_torus d := by
  have hd0 : 0 < d := by omega
  obtain ⟨hI, -⟩ := lsb_integral_Dhat_pow_div_le hd0 0 4 (by omega)
  rw [← integral_const_mul]
  refine integral_mono_ae ?_ (hI.const_mul 16) ?_
  · refine lwm_integrable_of_bound_re ((lwm_continuous_Chat hμ0 hμ1 hd0).pow 4)
      ((1 / (1 - μ)) ^ 4) fun l => ?_
    rw [abs_of_nonneg (pow_nonneg (lwm_Chat_pos hμ0 hμ1 hd0 l).le _)]
    exact pow_le_pow_left₀ (lwm_Chat_pos hμ0 hμ1 hd0 l).le (lwm_Chat_le hμ0 hμ1 hd0 l) 4
  · filter_upwards [lzs_ae_one_sub_Dhat_pos hd0] with l hu
    have hb := lwm_Chat_mul_le hμ0 hμ1 hd0 l
    have hc := lwm_Chat_pos hμ0 hμ1 hd0 l
    change lsb_Chat μ l ^ 4 ≤ 16 * (htc_Dhat l ^ (2 * 0) / (1 - htc_Dhat l) ^ 4)
    rw [pow_zero, mul_one_div, le_div_iff₀ (by positivity)]
    calc lsb_Chat μ l ^ 4 * (1 - htc_Dhat l) ^ 4 = (lsb_Chat μ l * (1 - htc_Dhat l)) ^ 4 := by
          ring
      _ ≤ 2 ^ 4 := pow_le_pow_left₀ (by positivity) hb 4
      _ = 16 := by norm_num

/-- `∫ Ĉ_μ(l - k)⁴ dl = ∫ Ĉ_μ(l)⁴ dl` (translation invariance). -/
theorem lwm_integral_Chat_shift (hd : 0 < d) (k : Fin d → ℝ) :
    ∫ l, lsb_Chat μ (l - k) ^ 4 ∂htc_torus d = ∫ l, lsb_Chat μ l ^ 4 ∂htc_torus d :=
  lwm_integral_shift_Dhat hd (lwm_continuousOn_inv_pow hμ0 hμ1 4) k

end Chat

/-- AM-GM with weight `d`: `2 X a² ≤ d X² + a⁴ / d`. -/
theorem lwm_amgm {X a D : ℝ} (hD : 0 < D) : X * a ^ 2 ≤ (D * X ^ 2 + a ^ 4 / D) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have h : 0 ≤ (D * X - a ^ 2) ^ 2 / D := div_nonneg (sq_nonneg _) hD.le
  have e : (D * X - a ^ 2) ^ 2 / D = D * X ^ 2 + a ^ 4 / D - 2 * (X * a ^ 2) := by
    field_simp; ring
  linarith

/-- The three-propagator integrand is integrable. -/
theorem lwm_integrable_J (hd0 : 0 < d) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {F : (Fin d → ℝ) → ℝ} (hFc : Continuous F) {M : ℝ} (hFM : ∀ l, |F l| ≤ M)
    (k : Fin d → ℝ) :
    Integrable (fun l => htc_Dhat l ^ 2 * |F l| * (lsb_Chat μ (l - k) * lsb_Chat μ l +
      lsb_Chat μ l * lsb_Chat μ (l + k) + lsb_Chat μ (l - k) * lsb_Chat μ (l + k)))
      (htc_torus d) := by
  have hC := lwm_continuous_Chat hμ0 hμ1 hd0
  have hCp := lwm_Chat_pos hμ0 hμ1 hd0
  have hCl := lwm_Chat_le hμ0 hμ1 hd0
  have hsh : ∀ s : Fin d → ℝ, Continuous fun l => lsb_Chat μ (l - s) :=
    fun s => hC.comp (continuous_id.sub continuous_const)
  have hsh' : ∀ s : Fin d → ℝ, Continuous fun l => lsb_Chat μ (l + s) :=
    fun s => hC.comp (continuous_id.add continuous_const)
  refine lwm_integrable_of_bound_re (((lsb_continuous_Dhat.pow 2).mul hFc.abs).mul
    ((((hsh k).mul hC).add (hC.mul (hsh' k))).add ((hsh k).mul (hsh' k))))
    (1 * M * (3 * (1 / (1 - μ)) ^ 2)) fun l => ?_
  have hD2 : htc_Dhat l ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (lsb_abs_Dhat_le hd0 l)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hFM l)
  have hpq : ∀ x y : Fin d → ℝ, lsb_Chat μ x * lsb_Chat μ y ≤ (1 / (1 - μ)) ^ 2 :=
    fun x y => by
      rw [sq]; exact mul_le_mul (hCl x) (hCl y) (hCp y).le ((hCp x).le.trans (hCl x))
  have hS0 : 0 ≤ lsb_Chat μ (l - k) * lsb_Chat μ l + lsb_Chat μ l * lsb_Chat μ (l + k) +
      lsb_Chat μ (l - k) * lsb_Chat μ (l + k) := by
    have := hCp (l - k); have := hCp l; have := hCp (l + k); positivity
  rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hS0]
  refine mul_le_mul (mul_le_mul hD2 (hFM l) (abs_nonneg _) zero_le_one) ?_ hS0
    (mul_nonneg zero_le_one hM0)
  linarith [hpq (l - k) l, hpq l (l + k), hpq (l - k) (l + k)]

/-- **The shifted three-propagator integral.** For `d ≥ 32`, `0 ≤ μ < 1` and a continuous
bounded `F` with `|F|(1 - D̂) ≤ 8`, uniformly in `k`:
`∫ D̂(l)² |F(l)| [Ĉ_μ(l-k)Ĉ_μ(l) + Ĉ_μ(l)Ĉ_μ(l+k) + Ĉ_μ(l-k)Ĉ_μ(l+k)] dl ≤ (2π)^d Q / d`. -/
theorem lwm_J_le (hd : 32 ≤ d) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {F : (Fin d → ℝ) → ℝ} (hFc : Continuous F) {M : ℝ} (hFM : ∀ l, |F l| ≤ M)
    (hF8 : ∀ l, |F l| * (1 - htc_Dhat l) ≤ 8) (k : Fin d → ℝ) :
    ∫ l, htc_Dhat l ^ 2 * |F l| * (lsb_Chat μ (l - k) * lsb_Chat μ l +
      lsb_Chat μ l * lsb_Chat μ (l + k) + lsb_Chat μ (l - k) * lsb_Chat μ (l + k)) ∂htc_torus d ≤
      (2 * π) ^ d * lwm_Q / d := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hpi : (0 : ℝ) < (2 * π) ^ d := by positivity
  have hC := lwm_continuous_Chat hμ0 hμ1 hd0
  have hCp := lwm_Chat_pos hμ0 hμ1 hd0
  have hCl := lwm_Chat_le hμ0 hμ1 hd0
  obtain ⟨i13, b13⟩ := lsb_integral_Dhat_pow_div_le hd0 1 3 (by omega)
  obtain ⟨i22, b22⟩ := lsb_integral_Dhat_pow_div_le hd0 2 2 (by omega)
  obtain ⟨-, b04⟩ := lsb_integral_Dhat_pow_div_le hd0 0 4 (by omega)
  have hsh : ∀ s : Fin d → ℝ, Continuous fun l => lsb_Chat μ (l - s) :=
    fun s => hC.comp (continuous_id.sub continuous_const)
  have hsh' : ∀ s : Fin d → ℝ, Continuous fun l => lsb_Chat μ (l + s) :=
    fun s => hC.comp (continuous_id.add continuous_const)
  have i4 : ∀ g : (Fin d → ℝ) → (Fin d → ℝ), Continuous g →
      Integrable (fun l => lsb_Chat μ (g l) ^ 4) (htc_torus d) := fun g hg =>
    lwm_integrable_of_bound_re ((hC.comp hg).pow 4) ((1 / (1 - μ)) ^ 4) fun l => by
      rw [abs_of_nonneg (pow_nonneg (hCp _).le _)]
      exact pow_le_pow_left₀ (hCp _).le (hCl _) 4
  have i4m := i4 (fun l => l - k) (continuous_id.sub continuous_const)
  have i4p := i4 (fun l => l + k) (continuous_id.add continuous_const)
  set G : (Fin d → ℝ) → ℝ := fun l => 32 * (htc_Dhat l ^ (2 * 1) / (1 - htc_Dhat l) ^ 3) +
    64 * d * (htc_Dhat l ^ (2 * 2) / (1 - htc_Dhat l) ^ 2) +
    (lsb_Chat μ (l - k) ^ 4 + lsb_Chat μ (l + k) ^ 4) / (2 * d) with hG
  have iG : Integrable G (htc_torus d) :=
    ((i13.const_mul 32).add (i22.const_mul _)).add ((i4m.add i4p).div_const _)
  have iL := lwm_integrable_J hd0 hμ0 hμ1 hFc hFM k
  have hpt : ∀ᵐ l ∂htc_torus d, htc_Dhat l ^ 2 * |F l| * (lsb_Chat μ (l - k) * lsb_Chat μ l +
      lsb_Chat μ l * lsb_Chat μ (l + k) + lsb_Chat μ (l - k) * lsb_Chat μ (l + k)) ≤ G l := by
    filter_upwards [lzs_ae_one_sub_Dhat_pos hd0] with l hu
    set u := 1 - htc_Dhat l with hu_def
    set a := lsb_Chat μ (l - k)
    set b := lsb_Chat μ l
    set c := lsb_Chat μ (l + k)
    set X := htc_Dhat l ^ 2 * |F l| with hX
    have ha := hCp (l - k); have hb := hCp l; have hc := hCp (l + k)
    have hX0 : 0 ≤ X := by positivity
    have hbu : b * u ≤ 2 := lwm_Chat_mul_le hμ0 hμ1 hd0 l
    have hFu : |F l| * u ≤ 8 := hF8 l
    have s1 : a * b + b * c + a * c ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    have s2 : X * b ^ 2 ≤ 32 * (htc_Dhat l ^ (2 * 1) / u ^ 3) := by
      rw [show 2 * 1 = 2 from rfl, mul_div_assoc', le_div_iff₀ (by positivity)]
      calc X * b ^ 2 * u ^ 3 = htc_Dhat l ^ 2 * (|F l| * u) * (b * u) ^ 2 := by rw [hX]; ring
        _ ≤ htc_Dhat l ^ 2 * 8 * 2 ^ 2 := by
            gcongr
        _ = 32 * htc_Dhat l ^ 2 := by ring
    have s3 : X ^ 2 ≤ 64 * (htc_Dhat l ^ (2 * 2) / u ^ 2) := by
      rw [show 2 * 2 = 4 from rfl, mul_div_assoc', le_div_iff₀ (by positivity)]
      calc X ^ 2 * u ^ 2 = htc_Dhat l ^ 4 * (|F l| * u) ^ 2 := by rw [hX]; ring
        _ ≤ htc_Dhat l ^ 4 * 8 ^ 2 := by
            gcongr
        _ = 64 * htc_Dhat l ^ 4 := by ring
    have s4a := lwm_amgm (X := X) (a := a) hdR
    have s4c := lwm_amgm (X := X) (a := c) hdR
    calc X * (a * b + b * c + a * c) ≤ X * (a ^ 2 + b ^ 2 + c ^ 2) :=
          mul_le_mul_of_nonneg_left s1 hX0
      _ = X * b ^ 2 + X * a ^ 2 + X * c ^ 2 := by ring
      _ ≤ 32 * (htc_Dhat l ^ (2 * 1) / u ^ 3) + (d * X ^ 2 + a ^ 4 / d) / 2 +
          (d * X ^ 2 + c ^ 4 / d) / 2 := by linarith
      _ = 32 * (htc_Dhat l ^ (2 * 1) / u ^ 3) + d * X ^ 2 + (a ^ 4 + c ^ 4) / (2 * d) := by
          field_simp; ring
      _ ≤ G l := by
          simp only [hG]
          have := mul_le_mul_of_nonneg_left s3 hdR.le
          nlinarith
  refine (integral_mono_ae iL iG hpt).trans ?_
  have eG : ∫ l, G l ∂htc_torus d = 32 * ∫ l, htc_Dhat l ^ (2 * 1) / (1 - htc_Dhat l) ^ 3
      ∂htc_torus d + 64 * d * ∫ l, htc_Dhat l ^ (2 * 2) / (1 - htc_Dhat l) ^ 2 ∂htc_torus d +
      (∫ l, lsb_Chat μ (l - k) ^ 4 ∂htc_torus d + ∫ l, lsb_Chat μ (l + k) ^ 4 ∂htc_torus d) /
        (2 * d) := by
    simp only [hG]
    have e1 := integral_add ((i13.const_mul 32).add (i22.const_mul (64 * (d : ℝ))))
      ((i4m.add i4p).div_const (2 * (d : ℝ)))
    have e2 := integral_add (i13.const_mul 32) (i22.const_mul (64 * (d : ℝ)))
    have e3 := integral_add i4m i4p
    simp only [Pi.add_apply] at e1 e2 e3
    rw [e1, e2, integral_div, e3, integral_const_mul, integral_const_mul]
  have hm := lwm_integral_Chat_shift hμ0 hμ1 hd0 k
  have hp := lwm_integral_Chat_shift hμ0 hμ1 hd0 (-k)
  simp only [sub_neg_eq_add] at hp
  have h4 := lwm_integral_Chat_pow_four_le hμ0 hμ1 hd (d := d)
  rw [eG, hm, hp]
  have hC13 := lsb_C_pos 1 3; have hC22 := lsb_C_pos 2 2; have hC04 := lsb_C_pos 0 4
  rw [pow_one] at b13
  rw [pow_zero, div_one] at b04
  have e22 : 64 * (d : ℝ) * ((2 * π) ^ d * lsb_C 2 2 / (d : ℝ) ^ 2) =
      64 * ((2 * π) ^ d * lsb_C 2 2) / d := by field_simp
  have hI4 : (∫ l, lsb_Chat μ l ^ 4 ∂htc_torus d + ∫ l, lsb_Chat μ l ^ 4 ∂htc_torus d) /
      (2 * d) ≤ 16 * ((2 * π) ^ d * lsb_C 0 4) / d := by
    rw [div_le_div_iff₀ (by positivity) hdR]
    nlinarith
  have h13 : 32 * ∫ l, htc_Dhat l ^ (2 * 1) / (1 - htc_Dhat l) ^ 3 ∂htc_torus d ≤
      32 * ((2 * π) ^ d * lsb_C 1 3) / d := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left b13 (by norm_num)
  have h22 : 64 * (d : ℝ) * ∫ l, htc_Dhat l ^ (2 * 2) / (1 - htc_Dhat l) ^ 2 ∂htc_torus d ≤
      64 * ((2 * π) ^ d * lsb_C 2 2) / d :=
    (mul_le_mul_of_nonneg_left b22 (by positivity)).trans_eq e22
  calc _ ≤ 32 * ((2 * π) ^ d * lsb_C 1 3) / d + 64 * ((2 * π) ^ d * lsb_C 2 2) / d +
        16 * ((2 * π) ^ d * lsb_C 0 4) / d := by linarith
    _ = (2 * π) ^ d * lwm_Q / d := by unfold lwm_Q; ring

/-! ## F. The `μ`-weighted bubble -/

theorem lwm_nb_injective : Function.Injective (lzs_nb (d := d)) := by
  rintro ⟨i, b⟩ ⟨i', b'⟩ h
  have hi := congrFun h i
  by_cases hii : i = i'
  · subst hii
    cases b <;> cases b' <;> simp [lzs_nb] at hi ⊢
  · cases b <;> cases b' <;> simp [lzs_nb, hii] at hi

theorem lwm_nb_ne_zero (j : Fin d × Bool) : lzs_nb j ≠ 0 := by
  obtain ⟨i, b⟩ := j
  intro h
  have := congrFun h i
  cases b <;> simp [lzs_nb] at this

/-- `∑_{|e|=1} (1 - cos k·e) = 2d (1 - D̂(k))`. -/
theorem lwm_sum_one_sub_cos_nb (hd : 0 < d) (k : Fin d → ℝ) :
    ∑ j : Fin d × Bool, (1 - Real.cos (htc_dot k (lzs_nb j))) = 2 * d * (1 - htc_Dhat k) := by
  have h := congrArg Complex.re (lzs_sum_e_nb hd k)
  rw [Complex.re_sum, Complex.ofReal_re] at h
  simp only [lwm_re_e] at h
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast; ring

/-- `∫ D̂² |F| ≤ 16 ∫ D̂² / (1 - D̂)²` when `|F| (1 - D̂) ≤ 8`. -/
theorem lwm_integral_Dhat_sq_abs_le (hd : 16 ≤ d) {F : (Fin d → ℝ) → ℝ} (hFc : Continuous F)
    {M : ℝ} (hFM : ∀ l, |F l| ≤ M) (hF8 : ∀ l, |F l| * (1 - htc_Dhat l) ≤ 8) :
    ∫ l, htc_Dhat l ^ 2 * |F l| ∂htc_torus d ≤
      16 * ∫ l, htc_Dhat l ^ (2 * 1) / (1 - htc_Dhat l) ^ 2 ∂htc_torus d := by
  have hd0 : 0 < d := by omega
  obtain ⟨hI, -⟩ := lsb_integral_Dhat_pow_div_le hd0 1 2 (by omega)
  rw [← integral_const_mul]
  refine integral_mono_ae ?_ (hI.const_mul 16) ?_
  · refine lwm_integrable_of_bound_re ((lsb_continuous_Dhat.pow 2).mul hFc.abs) M fun l => ?_
    have hD2 : htc_Dhat l ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (lsb_abs_Dhat_le hd0 l)
    rw [abs_mul, abs_abs, abs_of_nonneg (sq_nonneg _)]
    calc htc_Dhat l ^ 2 * |F l| ≤ 1 * M :=
          mul_le_mul hD2 (hFM l) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  · filter_upwards [lzs_ae_one_sub_Dhat_pos hd0] with l hu
    have h2 := ltb_one_sub_Dhat_le_two hd0 l
    change htc_Dhat l ^ 2 * |F l| ≤ 16 * (htc_Dhat l ^ (2 * 1) / (1 - htc_Dhat l) ^ 2)
    rw [show 2 * 1 = 2 from rfl, mul_div_assoc', le_div_iff₀ (by positivity)]
    have := hF8 l
    calc htc_Dhat l ^ 2 * |F l| * (1 - htc_Dhat l) ^ 2 =
          htc_Dhat l ^ 2 * (|F l| * (1 - htc_Dhat l)) * (1 - htc_Dhat l) := by ring
      _ ≤ htc_Dhat l ^ 2 * 8 * 2 := by
          gcongr
      _ = 16 * htc_Dhat l ^ 2 := by ring

/-- **The `μ`-weighted bubble** (`lz2_WeightedBubbleMu`), for `d ≥ 32` and
`A ≥ 288 + 256 K Q`: under the two-sided bootstrap hypothesis, for every box and every `k`,
`∑_x (1 - cos k·x)(1 - δ_{0,x}) τ_p(0,x)² ≤ A β_d (1 - μ_p D̂(k))`. -/
theorem lwm_weightedBubbleMu (hd : 32 ≤ d) {K A : ℝ} (hA : 288 + 256 * K * lwm_Q ≤ A) :
    lz2_WeightedBubbleMu d K A := by
  classical
  intro p hp0 hp h1 h2 h3 n k
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hpi : (0 : ℝ) < (2 * π) ^ d := by positivity
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  set f := tri_conn d p (origin d) with hf
  have hf0 : ∀ x, 0 ≤ f x := tri_conn_nonneg d p _
  have hf1 : ∀ x, f x ≤ 1 := anT_conn_le_one p _
  have hfs : Summable f := tri_summable_conn hd0 hp0 hp
  have heven : ∀ x, f (-x) = f x := htc_conn_neg p
  set F : (Fin d → ℝ) → ℝ := fun l => (htc_ft f l).re with hF
  have hFc : Continuous F := lwm_continuous_re_ft f hf0 hfs
  have hFM : ∀ l, |F l| ≤ ∑' x, f x := lwm_abs_re_ft_le f hf0 hfs heven
  have hF8 : ∀ l, |F l| * (1 - htc_Dhat l) ≤ 8 := fun l =>
    (ltb_absG_le_f2_abs hd0 hp0 hp l).trans h2
  obtain ⟨hμ0, hμ⟩ := lsb_mu_facts hd0 hp0 hp
  have hχ := tri_chi_pos hd0 hp0 hp
  have hμ1 : lsb_mu d p < 1 := by
    have : 0 < 1 / tri_chi d p := by positivity
    linarith
  set μ := lsb_mu d p with hμdef
  set W := 1 - μ * htc_Dhat k with hW
  have hW0 : 0 ≤ W := (lwm_den_pos hμ0 hμ1 hd0 k).le
  have hDW : 1 - htc_Dhat k ≤ 2 * W :=
    lz2_one_sub_le_two_mul hμ0 hμ1.le (htc_Dhat_le_one hd0 k) (htc_neg_one_le_Dhat hd0 k)
  set β := lbc_beta d with hβ
  have hβd : 1 / (8 * d) ≤ β := lwm_beta_ge (by omega)
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβd
  have hpd : 2 * d * p ≤ 2 := h1
  have hpβ : p ≤ 8 * β := by
    have : p ≤ 1 / d := by rw [le_div_iff₀ hdR]; linarith
    have e : 8 * (1 / (8 * (d : ℝ))) = 1 / d := by field_simp
    linarith
  set c : ℝ := ((2 * π) ^ d)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.mpr hpi
  -- K ≥ 0
  have hK0 : 0 ≤ K := by
    have := lsb_g3_le_f3 hd0 hp0 hp (0, 0)
    have : 0 ≤ lsb_g3 d p (0, 0) := div_nonneg (abs_nonneg _)
      (le_trans (by positivity) (lsb_U_ge hd0 hp0 hp (c := 1 / tri_chi d p) (by positivity)
        le_rfl 0 0))
    linarith
  -- x-space: the weight and the first bond, twice
  set φ : Site d → ℝ := fun x => (1 - Real.cos (htc_dot k x)) * f x ^ 2 with hφ
  have hw0 : ∀ x, 0 ≤ 1 - Real.cos (htc_dot k x) := fun x => sub_nonneg.mpr (Real.cos_le_one _)
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => mul_nonneg (hw0 x) (sq_nonneg _)
  have hfδ : ∀ y, f y ≤ (if y = 0 then 1 else 0) + p * lzs_g f y := by
    intro y
    have hg0 : 0 ≤ lzs_g f y := Finset.sum_nonneg fun j _ => hf0 _
    split_ifs with hy
    · have := hf1 y; nlinarith
    · rw [zero_add]; exact lzs_firstBond_g lz2_firstBond hp0 hp1 hy
  have hg_le : ∀ x, lzs_g f x ≤ ∑ j : Fin d × Bool, (if x = lzs_nb j then 1 else 0) +
      p * lwm_h f x := by
    intro x
    unfold lzs_g lwm_h
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => (hfδ _).trans (le_of_eq ?_)
    simp only [sub_eq_zero, lzs_g]
  have hh0 : ∀ x, 0 ≤ lwm_h f x := fun x =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun j' _ => hf0 _
  set ψ : Site d → ℝ := fun x => ∑ j : Fin d × Bool,
    (if x = lzs_nb j then p * ((1 - Real.cos (htc_dot k x)) * f x) else 0) +
      p ^ 2 * ((1 - Real.cos (htc_dot k x)) * (f x * lwm_h f x)) with hψ
  have hφψ : ∀ x, φ x ≤ ψ x := by
    intro x
    by_cases hx : x = 0
    · have : htc_dot k x = 0 := by subst hx; simp [htc_dot]
      simp only [φ, ψ, this, Real.cos_zero, sub_self, zero_mul, mul_zero, ite_self,
        Finset.sum_const_zero, add_zero, le_refl]
    · have hfb := lzs_firstBond_g lz2_firstBond hp0 hp1 hx
      have hwf : 0 ≤ (1 - Real.cos (htc_dot k x)) * f x := mul_nonneg (hw0 x) (hf0 x)
      calc φ x = ((1 - Real.cos (htc_dot k x)) * f x) * f x := by simp only [φ]; ring
        _ ≤ ((1 - Real.cos (htc_dot k x)) * f x) * (p * lzs_g f x) :=
            mul_le_mul_of_nonneg_left hfb hwf
        _ ≤ ((1 - Real.cos (htc_dot k x)) * f x) *
            (p * (∑ j : Fin d × Bool, (if x = lzs_nb j then 1 else 0) + p * lwm_h f x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg_le x) hp0) hwf
        _ = ψ x := by
            simp only [ψ, mul_add, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun j _ => ?_
              split_ifs <;> ring
            · ring
  -- the box sum is at most the full sum of `φ`
  have hfh := lwm_summable_hf f hf0 hf1 hfs
  have hT2s : Summable fun x => (1 - Real.cos (htc_dot k x)) * (f x * lwm_h f x) :=
    (hfh.mul_left 2).of_nonneg_of_le (fun x => mul_nonneg (hw0 x) (mul_nonneg (hf0 x) (hh0 x)))
      fun x => by
        rw [mul_comm (f x)]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos (htc_dot k x)])
          (mul_nonneg (hh0 x) (hf0 x))
  have hsing : ∀ j : Fin d × Bool, (fun x => if x = lzs_nb j then
      p * ((1 - Real.cos (htc_dot k x)) * f x) else 0) = fun x => if x = lzs_nb j then
      p * ((1 - Real.cos (htc_dot k (lzs_nb j))) * f (lzs_nb j)) else 0 := fun j => by
    funext x; split_ifs with h
    · rw [h]
    · rfl
  have hψ1s : Summable fun x => ∑ j : Fin d × Bool, (if x = lzs_nb j then
      p * ((1 - Real.cos (htc_dot k x)) * f x) else 0) :=
    summable_sum fun j _ => by rw [hsing j]; exact (hasSum_ite_eq _ _).summable
  have hψ1 : ∑' x, ∑ j : Fin d × Bool, (if x = lzs_nb j then
      p * ((1 - Real.cos (htc_dot k x)) * f x) else 0) =
      ∑ j : Fin d × Bool, p * ((1 - Real.cos (htc_dot k (lzs_nb j))) * f (lzs_nb j)) := by
    rw [Summable.tsum_finsetSum fun j _ => by rw [hsing j]; exact (hasSum_ite_eq _ _).summable]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsing j, tsum_ite_eq]
  have hψs : Summable ψ := hψ1s.add (hT2s.mul_left _)
  have hφs : Summable φ := hψs.of_nonneg_of_le hφ0 hφψ
  have hbox : ∑ x : lbc_Box d n, (1 - Real.cos (htc_dot k x.1)) *
      ((1 - lei_delta (lzd_o d n) x) * lzd_t d p n (lzd_o d n) x ^ 2) ≤ ∑' x, φ x := by
    have hle : ∀ x : lbc_Box d n, (1 - Real.cos (htc_dot k x.1)) *
        ((1 - lei_delta (lzd_o d n) x) * lzd_t d p n (lzd_o d n) x ^ 2) ≤ φ x.1 := by
      intro x
      have ht : lzd_t d p n (lzd_o d n) x = f x.1 := rfl
      rw [ht]
      refine mul_le_mul_of_nonneg_left ?_ (hw0 _)
      have : 0 ≤ 1 - lei_delta (lzd_o d n) x ∧ 1 - lei_delta (lzd_o d n) x ≤ 1 := by
        unfold lei_delta; split_ifs <;> norm_num
      calc (1 - lei_delta (lzd_o d n) x) * f x.1 ^ 2 ≤ 1 * f x.1 ^ 2 :=
            mul_le_mul_of_nonneg_right this.2 (sq_nonneg _)
        _ = f x.1 ^ 2 := one_mul _
    refine (Finset.sum_le_sum fun x _ => hle x).trans ?_
    have hmap := Finset.sum_map (Finset.univ : Finset (lbc_Box d n))
      (Function.Embedding.subtype _) φ
    simp only [Function.Embedding.coe_subtype] at hmap
    rw [← hmap]
    exact hφs.sum_le_tsum _ fun x _ => hφ0 x
  have hsplit : ∑' x, φ x ≤ ∑ j : Fin d × Bool,
      p * ((1 - Real.cos (htc_dot k (lzs_nb j))) * f (lzs_nb j)) +
      p ^ 2 * ∑' x, (1 - Real.cos (htc_dot k x)) * (f x * lwm_h f x) := by
    refine (hφs.tsum_le_tsum hφψ hψs).trans (le_of_eq ?_)
    rw [show ψ = fun x => (∑ j : Fin d × Bool, (if x = lzs_nb j then
        p * ((1 - Real.cos (htc_dot k x)) * f x) else 0)) +
        p ^ 2 * ((1 - Real.cos (htc_dot k x)) * (f x * lwm_h f x)) from rfl,
      hψ1s.tsum_add (hT2s.mul_left _), hψ1, tsum_mul_left]
  -- the `δ` part: `f(e) ≤ p + 64 β`
  have hI12 := lsb_integral_Dhat_pow_div_le hd0 1 2 (by omega)
  have hI13 : 0 ≤ ∫ l, htc_Dhat l ^ (2 * 1) / (1 - htc_Dhat l) ^ 3 ∂htc_torus d :=
    integral_nonneg fun l => div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
      (pow_nonneg (ltb_one_sub_Dhat_nonneg hd0 l) _)
  have hcI : c * ∫ l, htc_Dhat l ^ (2 * 1) / (1 - htc_Dhat l) ^ 2 ∂htc_torus d ≤ β := by
    rw [hβ, lbc_beta, div_eq_inv_mul, ← hc]
    exact mul_le_mul_of_nonneg_left (by linarith) hc0.le
  have hhle : ∀ y, p ^ 2 * lwm_h f y ≤ 64 * β := by
    intro y
    have h := lwm_h_le f hf0 hfs heven hd0 y
    have hJ := lwm_integral_Dhat_sq_abs_le (by omega) hFc hFM hF8
    have hexp : ∫ l, (2 * d * htc_Dhat l) ^ 2 * |(htc_ft f l).re| ∂htc_torus d =
        (2 * d) ^ 2 * ∫ l, htc_Dhat l ^ 2 * |F l| ∂htc_torus d := by
      rw [← integral_const_mul]; congr 1; funext l; simp only [F]; ring
    rw [hexp, ← hc] at h
    have hp2 : p ^ 2 * (2 * d) ^ 2 ≤ 4 := by
      have h0 : 0 ≤ 2 * (d : ℝ) * p := by positivity
      calc p ^ 2 * (2 * d) ^ 2 = (2 * d * p) ^ 2 := by ring
        _ ≤ 2 ^ 2 := pow_le_pow_left₀ h0 hpd 2
        _ = 4 := by norm_num
    calc p ^ 2 * lwm_h f y ≤
          p ^ 2 * (c * ((2 * d) ^ 2 * ∫ l, htc_Dhat l ^ 2 * |F l| ∂htc_torus d)) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = (p ^ 2 * (2 * d) ^ 2) * (c * ∫ l, htc_Dhat l ^ 2 * |F l| ∂htc_torus d) := by ring
      _ ≤ 4 * (c * (16 * ∫ l, htc_Dhat l ^ (2 * 1) / (1 - htc_Dhat l) ^ 2 ∂htc_torus d)) := by
          refine mul_le_mul hp2 (mul_le_mul_of_nonneg_left hJ hc0.le) ?_ (by norm_num)
          exact mul_nonneg hc0.le (integral_nonneg fun l => by positivity)
      _ ≤ 64 * β := by nlinarith
  have hfe : ∀ j : Fin d × Bool, f (lzs_nb j) ≤ p + 64 * β := by
    intro j
    have hfb := lzs_firstBond_g lz2_firstBond hp0 hp1 (lwm_nb_ne_zero j)
    have hg := hg_le (lzs_nb j)
    have h1' : ∑ j' : Fin d × Bool, (if lzs_nb j = lzs_nb j' then (1 : ℝ) else 0) = 1 := by
      simp [lwm_nb_injective.eq_iff]
    rw [h1'] at hg
    calc f (lzs_nb j) ≤ p * (1 + p * lwm_h f (lzs_nb j)) :=
          hfb.trans (mul_le_mul_of_nonneg_left hg hp0)
      _ = p + p ^ 2 * lwm_h f (lzs_nb j) := by ring
      _ ≤ p + 64 * β := by linarith [hhle (lzs_nb j)]
  have hT1 : ∑ j : Fin d × Bool, p * ((1 - Real.cos (htc_dot k (lzs_nb j))) * f (lzs_nb j)) ≤
      288 * β * W := by
    calc _ ≤ ∑ j : Fin d × Bool, p * ((1 - Real.cos (htc_dot k (lzs_nb j))) * (p + 64 * β)) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hfe j) (hw0 _)) hp0
      _ = (2 * d * p) * (1 - htc_Dhat k) * (p + 64 * β) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, lwm_sum_one_sub_cos_nb hd0 k]; ring
      _ ≤ 2 * (2 * W) * (8 * β + 64 * β) := by
          have h0 : 0 ≤ 1 - htc_Dhat k := ltb_one_sub_Dhat_nonneg hd0 k
          gcongr
      _ = 288 * β * W := by ring
  -- the `h` part, by Parseval and `f₃`
  have hlap : ∀ l, |lsb_lap F k l| ≤ K * lsb_U μ k l := by
    intro l
    have hU := lsb_U_ge hd0 hp0 hp (c := 1 / tri_chi d p) (by positivity) le_rfl k l
    have hU0 : 0 < lsb_U μ k l := lt_of_lt_of_le (by positivity) hU
    have hg := (lsb_g3_le_f3 hd0 hp0 hp (k, l)).trans h3
    unfold lsb_g3 at hg
    rw [div_le_iff₀ hU0] at hg
    exact hg
  set Jf : (Fin d → ℝ) → ℝ := fun l => htc_Dhat l ^ 2 * |F l| *
    (lsb_Chat μ (l - k) * lsb_Chat μ l + lsb_Chat μ l * lsb_Chat μ (l + k) +
      lsb_Chat μ (l - k) * lsb_Chat μ (l + k)) with hJf
  have iJ : Integrable Jf (htc_torus d) := lwm_integrable_J hd0 hμ0 hμ1 hFc hFM k
  have hJ := lwm_J_le hd hμ0 hμ1 hFc hFM hF8 k
  have hT2 := lwm_tsum_one_sub_cos_fh f hf0 hf1 hfs heven hd0 k
  have hint2 : Integrable (fun l => (2 * d * htc_Dhat l) ^ 2 * F l * lsb_lap F k l)
      (htc_torus d) := by
    refine lwm_integrable_of_bound_re ((((continuous_const.mul lsb_continuous_Dhat).pow 2).mul
      hFc).mul ?_) ((2 * (d : ℝ)) ^ 2 * (∑' x, f x) * (4 * ∑' x, f x)) fun l => ?_
    · unfold lsb_lap
      exact ((hFc.comp (continuous_id.add continuous_const)).add
        (hFc.comp (continuous_id.sub continuous_const))).sub (continuous_const.mul hFc)
    · have hL : |lsb_lap F k l| ≤ 4 * ∑' x, f x := by
        unfold lsb_lap
        have a1 := hFM (l + k); have a2 := hFM (l - k); have a3 := hFM l
        rw [abs_le] at a1 a2 a3 ⊢
        constructor <;> linarith
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (lwm_abs_Dhat_sq_le hd0 l) (hFM l) (abs_nonneg _)
        (by positivity)) hL (abs_nonneg _) (mul_nonneg (by positivity) (tsum_nonneg hf0))
  have hT2le : ∑' x, (1 - Real.cos (htc_dot k x)) * (f x * lwm_h f x) ≤
      1 / 2 * c * ((2 * d) ^ 2 * (16 * K * W) * ((2 * π) ^ d * lwm_Q / d)) := by
    rw [hT2, ← hc]
    have hab : -(∫ l, (2 * d * htc_Dhat l) ^ 2 * (htc_ft f l).re *
        lsb_lap (fun l => (htc_ft f l).re) k l ∂htc_torus d) ≤
        ∫ l, (2 * d) ^ 2 * (16 * K * W) * Jf l ∂htc_torus d := by
      refine (neg_le_abs _).trans ((abs_integral_le_integral_abs).trans ?_)
      refine integral_mono hint2.abs (iJ.const_mul _) fun l => ?_
      simp only [Jf]
      have hUe : lsb_U μ k l = 16 * W * (lsb_Chat μ (l - k) * lsb_Chat μ l +
          lsb_Chat μ l * lsb_Chat μ (l + k) + lsb_Chat μ (l - k) * lsb_Chat μ (l + k)) := rfl
      have := hlap l
      rw [hUe] at this
      change |(2 * d * htc_Dhat l) ^ 2 * F l * lsb_lap F k l| ≤ _
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc (2 * d * htc_Dhat l) ^ 2 * |F l| * |lsb_lap F k l| ≤
            (2 * d * htc_Dhat l) ^ 2 * |F l| * (K * (16 * W * (lsb_Chat μ (l - k) * lsb_Chat μ l +
              lsb_Chat μ l * lsb_Chat μ (l + k) + lsb_Chat μ (l - k) * lsb_Chat μ (l + k)))) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    rw [integral_const_mul] at hab
    have hcoef : 0 ≤ (2 * (d : ℝ)) ^ 2 * (16 * K * W) := by positivity
    have := mul_le_mul_of_nonneg_left hJ hcoef
    have hc2 : 0 ≤ 1 / 2 * c := by positivity
    calc -(1 / 2) * c * (∫ l, (2 * d * htc_Dhat l) ^ 2 * (htc_ft f l).re *
          lsb_lap (fun l => (htc_ft f l).re) k l ∂htc_torus d)
        = 1 / 2 * c * -(∫ l, (2 * d * htc_Dhat l) ^ 2 * (htc_ft f l).re *
          lsb_lap (fun l => (htc_ft f l).re) k l ∂htc_torus d) := by ring
      _ ≤ 1 / 2 * c * ((2 * d) ^ 2 * (16 * K * W) * ∫ l, Jf l ∂htc_torus d) :=
          mul_le_mul_of_nonneg_left hab hc2
      _ ≤ _ := mul_le_mul_of_nonneg_left this hc2
  have hT2' : p ^ 2 * ∑' x, (1 - Real.cos (htc_dot k x)) * (f x * lwm_h f x) ≤
      256 * K * lwm_Q * β * W := by
    have e : 1 / 2 * c * ((2 * d) ^ 2 * (16 * K * W) * ((2 * π) ^ d * lwm_Q / d)) =
        32 * d * (K * W * lwm_Q) := by
      have hpi' : (2 * π) ^ d ≠ 0 := hpi.ne'
      have hd' : (d : ℝ) ≠ 0 := hdR.ne'
      rw [hc]; field_simp; ring
    rw [e] at hT2le
    have hKWQ : 0 ≤ K * W * lwm_Q := mul_nonneg (mul_nonneg hK0 hW0) lwm_Q_nonneg
    have hp2 : p ^ 2 * (32 * d) ≤ 256 * β := by
      have : p ^ 2 * (32 * d) = 16 * (2 * d * p) * p := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_right hpd hp0
      linarith
    calc p ^ 2 * ∑' x, (1 - Real.cos (htc_dot k x)) * (f x * lwm_h f x)
        ≤ p ^ 2 * (32 * d * (K * W * lwm_Q)) := mul_le_mul_of_nonneg_left hT2le (sq_nonneg _)
      _ = (p ^ 2 * (32 * d)) * (K * W * lwm_Q) := by ring
      _ ≤ (256 * β) * (K * W * lwm_Q) := mul_le_mul_of_nonneg_right hp2 hKWQ
      _ = 256 * K * lwm_Q * β * W := by ring
  -- assembly
  have hfin : (288 + 256 * K * lwm_Q) * β * W ≤ A * lbc_beta d * (1 - lsb_mu d p * htc_Dhat k) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hβ0) hW0
  calc _ ≤ ∑' x, φ x := hbox
    _ ≤ _ := hsplit
    _ ≤ 288 * β * W + 256 * K * lwm_Q * β * W := add_le_add hT1 hT2'
    _ = (288 + 256 * K * lwm_Q) * β * W := by ring
    _ ≤ _ := hfin

end StatMech.Percolation
