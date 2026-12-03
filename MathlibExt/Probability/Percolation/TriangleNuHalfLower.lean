/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleNuAndEta
public import Mathlib.Analysis.MeanInequalities

/-!
# The mean-field bound `ν ≥ 1/2` from a finite critical bubble (`d = 3`)

`TriangleNuAndEta` states the mean-field correlation-length bound as the proposition
`tne_MeanFieldCorrLength d`: near `p_c`, every one-arm decay rate `c ∈ (0, 1]` satisfies
`c ≤ K (p_c - p)^{1/2}`. It proves it for `d = 2` only (from `ν ≥ 1/d`). This file:

* **A. Hölder.** If `τ_p(0, x) ≤ e^{-c ‖x‖_∞}` for every `x` and `∑_x τ_p(0, x)² ≤ B`, then
  `χ(p)³ ≤ B (K_d (2/c)^d)²` (`tnh_chi_cube_le`). Write `τ = τ^{2/3} τ^{1/3} ≤ τ^{2/3} e^{-c‖x‖/3}`
  and apply Hölder with exponents `3` and `3/2`. Nothing is lost to logarithms: no cut-off radius
  is chosen.
* **B. The critical bubble.** `B(p) = ∑_x τ_p(0, x)²` (`tnh_bubble`) is at most the triangle
  diagram (the `y = x` terms of `∇`, `tnh_bubble_le_triangle`), and `τ_p ≤ τ_{p_c}` for
  `p ≤ p_c`. So the triangle condition gives `∑_x τ_p(0, x)² ≤ B(p_c) < ∞` for every `p ≤ p_c`.
* **C. `ν ≥ 3/(2d)` under a finite critical bubble**, every `d ≥ 2`:
  `c^{2d} ≤ B(p_c) (2^d K_d)² (2d)³ (p_c - p)³` (`tnh_rate_pow_le_of_bubble`), from A and the
  unconditional `χ(p) ≥ (2d (p_c - p))⁻¹`.
* **D. The reduction.** For every `d ≥ 2`, `tne_MeanFieldCorrLength d` follows from the bound
  `χ(p) ≤ K c⁻²` for every one-arm rate `c` (the named proposition `tnh_ChiRateSq d`,
  `tnh_meanFieldCorrLength_of_chiRateSq`). `tnh_ChiRateSq 2` holds with no hypothesis, and
  `tnh_ChiRateSq 3` follows from a finite critical bubble, so from the triangle condition.
* **E. Headline.** `tri_TriangleCondition 3 → tne_MeanFieldCorrLength 3`
  (`tnh_meanFieldCorrLength_three`), and the same from the weaker bubble condition.

## What is not proved

For `d ≥ 4`, `tne_MeanFieldCorrLength d` is reduced to `tnh_ChiRateSq d` and **not proved**. The
exponent in C is `3/(2d) < 1/2` there. The inputs used here cannot do better without losing a
logarithm: a pointwise bound `τ ≤ e^{-c‖x‖}` together with even the infrared box bound
`∑_{‖x‖ ≤ R} τ ≤ K R²` is consistent with `χ ≈ (c⁻¹ log c⁻¹)²`, because the sphere sums only
become small at radius `≈ c⁻¹ log c⁻¹`. The published route to `ν = 1/2` in high dimension
(Hara 1990) analyses the lace-expansion two-point function at imaginary momentum. Note also
that in `d ≤ 6` the triangle and bubble conditions are expected to fail, so the `d = 3`
statement is a theorem about a hypothesis believed false there: its content is the implication.

## Comparison of the one-arm `ν` lower bounds in this library

| bound | dimensions | hypothesis | source |
| --- | --- | --- | --- |
| `ν ≥ 1/d` | every `d ≥ 2` | none | `TriangleNuAndEta`, `tne_decayRate_le_rpow` |
| `ν ≥ 3/(2d)` | every `d ≥ 2` | critical bubble finite | this file, `tnh_rate_pow_le_of_bubble` |
| `ν ≥ 1/2` | `d = 2` | none | `tne_meanFieldCorrLength_two` |
| `ν ≥ 1/2` | `d = 3` | bubble (so triangle) | this file, `tnh_meanFieldCorrLength_three` |
| `ν ≥ 2/d` | every `d` | none | Chayes–Chayes–Fisher–Spencer 1986, not formalised |
| `ν = 1/2` | high `d` | lace expansion | Hara 1990, not formalised |

The bubble bound `3/(2d)` is weaker than the published `2/d` in every `d`; it equals `1/2`
only at `d = 3`, where `2/d = 2/3` is stronger still (CCFS needs no hypothesis).

## References

- J. T. Chayes, L. Chayes, D. S. Fisher, T. Spencer, *Finite-size scaling and correlation lengths
  for disordered systems*, Phys. Rev. Lett. 57 (1986) 2999–3002
- T. Hara, *Mean-field critical behaviour for correlation length for percolation in high
  dimensions*, Probab. Theory Related Fields 86 (1990) 337–385
- M. Aizenman, C. M. Newman, *Tree graph inequalities and critical behavior in percolation
  models*, J. Stat. Phys. 36 (1984) 107–143
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. Hölder: `χ³ ≤ B E²` -/

/-- **Cubed Hölder for a decaying family.** If `0 ≤ f x ≤ e^{-c N x}` on a finite set `u`, then
`(∑ f)³ ≤ (∑ f²) (∑ e^{-(c/2) N x})²`. -/
theorem tnh_sum_cube_le {ι : Type*} (u : Finset ι) (f N : ι → ℝ) (c : ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ x, f x ≤ Real.exp (-c * N x)) :
    (∑ x ∈ u, f x) ^ 3 ≤
      (∑ x ∈ u, f x ^ 2) * (∑ x ∈ u, Real.exp (-(c / 2) * N x)) ^ 2 := by
  set g : ι → ℝ := fun x => Real.exp (-c * N x * (1 / 3))
  have hsplit : ∀ x, f x ≤ f x ^ (2 / 3 : ℝ) * g x := by
    intro x
    have h1 : f x = f x ^ (2 / 3 : ℝ) * f x ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add' (hf0 x) (by norm_num)]; norm_num
    have h2 : f x ^ (1 / 3 : ℝ) ≤ g x := by
      calc f x ^ (1 / 3 : ℝ) ≤ Real.exp (-c * N x) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (hf0 x) (hf x) (by norm_num)
        _ = g x := by simp only [g]; rw [← Real.exp_mul]
    calc f x = f x ^ (2 / 3 : ℝ) * f x ^ (1 / 3 : ℝ) := h1
      _ ≤ f x ^ (2 / 3 : ℝ) * g x :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (hf0 x) _)
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) :=
    (Real.holderConjugate_iff_eq_conjExponent (by norm_num)).mpr (by norm_num)
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg u hpq
    (f := fun x => f x ^ (2 / 3 : ℝ)) (g := g)
    (fun x _ => Real.rpow_nonneg (hf0 x) _) (fun x _ => (Real.exp_pos _).le)
  have ha : ∀ x, (f x ^ (2 / 3 : ℝ)) ^ (3 : ℝ) = f x ^ 2 := by
    intro x
    rw [← Real.rpow_mul (hf0 x), show (2 / 3 : ℝ) * 3 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hb : ∀ x, g x ^ (3 / 2 : ℝ) = Real.exp (-(c / 2) * N x) := by
    intro x
    simp only [g]; rw [← Real.exp_mul]; congr 1; ring
  simp only [ha, hb] at hH
  set X := ∑ x ∈ u, f x ^ 2
  set Y := ∑ x ∈ u, Real.exp (-(c / 2) * N x)
  have hX : 0 ≤ X := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun x _ => (Real.exp_pos _).le
  have hS : ∑ x ∈ u, f x ≤ X ^ (1 / 3 : ℝ) * Y ^ (2 / 3 : ℝ) := by
    calc ∑ x ∈ u, f x ≤ ∑ x ∈ u, f x ^ (2 / 3 : ℝ) * g x := Finset.sum_le_sum fun x _ => hsplit x
      _ ≤ X ^ (1 / 3 : ℝ) * Y ^ (1 / (3 / 2) : ℝ) := hH
      _ = X ^ (1 / 3 : ℝ) * Y ^ (2 / 3 : ℝ) := by norm_num
  have hS0 : 0 ≤ ∑ x ∈ u, f x := Finset.sum_nonneg fun x _ => hf0 x
  calc (∑ x ∈ u, f x) ^ 3 ≤ (X ^ (1 / 3 : ℝ) * Y ^ (2 / 3 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hS0 hS 3
    _ = X * Y ^ 2 := by
        rw [mul_pow, ← Real.rpow_mul_natCast hX, ← Real.rpow_mul_natCast hY]
        norm_num

/-- **Box sums of `e^{-a ‖x‖_∞}` over any finite set.** -/
theorem tnh_sum_exp_le (hd : 0 < d) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (u : Finset (Site d)) :
    ∑ x ∈ u, Real.exp (-a * supNorm x) ≤ tne_K d / a ^ d := by
  classical
  set N := u.sup supNorm
  have hu : u ⊆ boxFinset d N := fun x hx =>
    mem_boxFinset.mpr (supNorm_le_iff.mp (Finset.le_sup (f := supNorm) hx))
  calc ∑ x ∈ u, Real.exp (-a * supNorm x)
      ≤ ∑ x ∈ boxFinset d N, Real.exp (-a * supNorm x) :=
        Finset.sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => (Real.exp_pos _).le
    _ ≤ tne_K d / a ^ d := tne_sum_box_exp_le hd ha0 ha1 N

/-- **`χ³ ≤ B (K_d (2/c)^d)²`.** For `0 ≤ p < p_c`, one-arm decay at rate `c ∈ (0, 1]` and a bound
`B` on every finite partial bubble sum `∑_{x ∈ u} τ_p(0, x)²`. -/
theorem tnh_chi_cube_le (hd : 0 < d) {p : ℝ} (hp : p < pc d)
    (hp' : p.toNNReal ≤ 1) {c C : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hdec : ∀ n, crossProb d p.toNNReal hp' n ≤ C * Real.exp (-c * n)) {B : ℝ}
    (hB : ∀ u : Finset (Site d), ∑ x ∈ u, tri_conn d p (origin d) x ^ 2 ≤ B) :
    tri_chi d p ^ 3 ≤ B * (tne_K d / (c / 2) ^ d) ^ 2 := by
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  have hB0 : 0 ≤ B := by simpa using hB ∅
  set E := tne_K d / (c / 2) ^ d
  have hE0 : 0 ≤ E := div_nonneg (tne_K_nonneg d) (pow_nonneg (by linarith) d)
  set M := B * E ^ 2
  have hM0 : 0 ≤ M := mul_nonneg hB0 (sq_nonneg _)
  set L := M ^ (1 / 3 : ℝ)
  have hL0 : 0 ≤ L := Real.rpow_nonneg hM0 _
  have hL3 : L ^ 3 = M := by
    rw [← Real.rpow_mul_natCast hM0]; norm_num
  have hfin : ∀ u : Finset (Site d), ∑ x ∈ u, tri_conn d p (origin d) x ≤ L := by
    intro u
    have h1 := tnh_sum_cube_le u (fun x => tri_conn d p (origin d) x) (fun x => (supNorm x : ℝ))
      c (fun x => tri_conn_nonneg _ _ _ _) (fun x => tne_conn_le_exp_of_decay hd hp1 hp' hdec x)
    have h2 : (∑ x ∈ u, Real.exp (-(c / 2) * (supNorm x : ℝ))) ≤ E :=
      tnh_sum_exp_le hd (by linarith) (by linarith) u
    have h3 : (∑ x ∈ u, tri_conn d p (origin d) x) ^ 3 ≤ L ^ 3 := by
      rw [hL3]
      refine h1.trans (mul_le_mul (hB u) (pow_le_pow_left₀ ?_ h2 2) (sq_nonneg _) hB0)
      exact Finset.sum_nonneg fun x _ => (Real.exp_pos _).le
    exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun x _ => tri_conn_nonneg _ _ _ _) hL0
      (by norm_num)).mp h3
  have hχ : tri_chi d p ≤ L :=
    Real.tsum_le_of_sum_le (fun x => tri_conn_nonneg _ _ _ _) hfin
  have hχ0 : 0 ≤ tri_chi d p := tsum_nonneg fun x => tri_conn_nonneg _ _ _ _
  calc tri_chi d p ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hχ0 hχ 3
    _ = M := hL3

/-! ## B. The bubble diagram -/

/-- **Bubble diagram** `B(p) = ∑_x ℙ_p(0 ↔ x)²`, as an extended nonnegative real. -/
noncomputable def tnh_bubble (d : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ∑' x : Site d, ENNReal.ofReal (tri_conn d p (origin d) x) ^ 2

/-- **The bubble condition** `B(p_c) < ∞`. -/
def tnh_BubbleCondition (d : ℕ) : Prop :=
  tnh_bubble d (pc d) < ⊤

/-- **The bubble is at most the triangle**: `B(p) ≤ ∇(p)` for `p ≤ 1` (the `y = x` terms of `∇`). -/
theorem tnh_bubble_le_triangle {p : ℝ} (hp1 : p ≤ 1) : tnh_bubble d p ≤ tri_triangle d p := by
  unfold tnh_bubble tri_triangle
  refine tsum_le_tsum fun x => ?_
  refine le_trans (le_of_eq ?_) (le_tsum _ x)
  rw [tri_conn_self hp1, anT_conn_comm p x (origin d), ENNReal.ofReal_one, mul_one, sq]

/-- **The triangle condition implies the bubble condition.** -/
theorem tnh_bubbleCondition_of_triangle (h : tri_TriangleCondition d) : tnh_BubbleCondition d :=
  lt_of_le_of_lt (tnh_bubble_le_triangle (tri_pc_le_one d)) h

/-- **Partial bubble sums below `p_c` are bounded by the critical bubble.** -/
theorem tnh_sum_sq_le_bubble (h : tnh_BubbleCondition d) {p : ℝ} (hp : p ≤ pc d)
    (u : Finset (Site d)) :
    ∑ x ∈ u, tri_conn d p (origin d) x ^ 2 ≤ (tnh_bubble d (pc d)).toReal := by
  have hpc1 := tri_pc_le_one d
  calc ∑ x ∈ u, tri_conn d p (origin d) x ^ 2
      ≤ ∑ x ∈ u, tri_conn d (pc d) (origin d) x ^ 2 :=
        Finset.sum_le_sum fun x _ =>
          pow_le_pow_left₀ (tri_conn_nonneg _ _ _ _) (tri_conn_mono hp hpc1 _ _) 2
    _ = (∑ x ∈ u, ENNReal.ofReal (tri_conn d (pc d) (origin d) x) ^ 2).toReal := by
        rw [ENNReal.toReal_sum fun x _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (tri_conn_nonneg _ _ _ _)]
    _ ≤ (tnh_bubble d (pc d)).toReal :=
        ENNReal.toReal_mono h.ne (sum_le_tsum u)

/-! ## C. `ν ≥ 3/(2d)` under a finite critical bubble -/

/-- **`ν ≥ 3/(2d)` from a finite critical bubble**, for `d ≥ 2` and `0 ≤ p < p_c`: every one-arm
rate `c ∈ (0, 1]` satisfies `c^{2d} ≤ B(p_c) (2^d K_d)² (2d)³ (p_c - p)³`. -/
theorem tnh_rate_pow_le_of_bubble (hd : 2 ≤ d) (h : tnh_BubbleCondition d) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < pc d) (hp' : p.toNNReal ≤ 1) {c C : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hdec : ∀ n, crossProb d p.toNNReal hp' n ≤ C * Real.exp (-c * n)) :
    c ^ (2 * d) ≤ (tnh_bubble d (pc d)).toReal * (2 ^ d * tne_K d) ^ 2 *
      (2 * d * ((pc d : ℝ) - p)) ^ 3 := by
  have hd0 : 0 < d := by omega
  set B := (tnh_bubble d (pc d)).toReal
  have hcube := tnh_chi_cube_le hd0 hp hp' hc0 hc1 hdec (tnh_sum_sq_le_bubble h hp.le)
  have hlow := tri_chi_ge hd0 (tri_russoBKBound hd0) (tri_chiBlowsUp hd) hp0 hp
  set A := 2 * (d : ℝ) * ((pc d : ℝ) - p)
  have hA : 0 < A := by
    have : (0 : ℝ) < d := by exact_mod_cast hd0
    have : (0 : ℝ) < (pc d : ℝ) - p := by linarith
    positivity
  have hlow3 : (A⁻¹) ^ 3 ≤ tri_chi d p ^ 3 := pow_le_pow_left₀ (by positivity) hlow 3
  have hcd : 0 < c ^ d := pow_pos hc0 d
  have key : (A⁻¹) ^ 3 ≤ B * (2 ^ d * tne_K d) ^ 2 / (c ^ d) ^ 2 := by
    refine hlow3.trans (hcube.trans (le_of_eq ?_))
    rw [div_pow c 2 d]
    field_simp
    change _ = tne_K d ^ 2 * (tnh_bubble d (pc d)).toReal
    ring
  rw [le_div_iff₀ (pow_pos hcd 2), inv_pow, inv_mul_le_iff₀ (pow_pos hA 3)] at key
  calc c ^ (2 * d) = (c ^ d) ^ 2 := by rw [mul_comm, pow_mul]
    _ ≤ A ^ 3 * (B * (2 ^ d * tne_K d) ^ 2) := key
    _ = B * (2 ^ d * tne_K d) ^ 2 * A ^ 3 := by ring

/-! ## D. The reduction to `χ ≤ K c⁻²` -/

/-- **Susceptibility at most the squared correlation length** (a one-arm form of `η ≥ 0`): there
is `K` with `χ(p) ≤ K c⁻²` for every `0 ≤ p < p_c` and every one-arm decay rate `c ∈ (0, 1]`.
Proved here for `d = 2` (no hypothesis) and `d = 3` (finite critical bubble); **not proved** for
`d ≥ 4`. -/
def tnh_ChiRateSq (d : ℕ) : Prop :=
  ∃ K : ℝ, ∀ p : ℝ, 0 ≤ p → p < pc d → ∀ (hp' : p.toNNReal ≤ 1) (c C : ℝ), 0 < c → c ≤ 1 →
    (∀ n, crossProb d p.toNNReal hp' n ≤ C * Real.exp (-c * n)) →
      tri_chi d p ≤ K / c ^ 2

/-- **`χ ≤ K c⁻²` gives `ν ≥ 1/2`**, for every `d ≥ 2`, with the unconditional
`χ(p) ≥ (2d (p_c - p))⁻¹`. -/
theorem tnh_meanFieldCorrLength_of_chiRateSq (hd : 2 ≤ d) (h : tnh_ChiRateSq d) :
    tne_MeanFieldCorrLength d := by
  obtain ⟨K, hK⟩ := h
  have hd0 : 0 < d := by omega
  refine ⟨Real.sqrt (2 * d * K), fun p hp0 hp hp' c C hc0 hc1 hdec => ?_⟩
  have hup := hK p hp0 hp hp' c C hc0 hc1 hdec
  have hlow := tri_chi_ge hd0 (tri_russoBKBound hd0) (tri_chiBlowsUp hd) hp0 hp
  set A := (pc d : ℝ) - p
  have hA : 0 < A := by simp only [A]; linarith
  have hdR : (0 : ℝ) < 2 * d := by have : (0 : ℝ) < d := by exact_mod_cast hd0
                                   positivity
  have h1 : (2 * d * A)⁻¹ ≤ K / c ^ 2 := hlow.trans hup
  have hc2 : c ^ 2 ≤ 2 * d * K * A := by
    rw [le_div_iff₀ (pow_pos hc0 2), inv_mul_le_iff₀ (by positivity)] at h1
    linarith
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul' _ hA.le]
  calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc0.le).symm
    _ ≤ Real.sqrt (2 * d * K * A) := Real.sqrt_le_sqrt hc2

/-- **`χ ≤ K c⁻²` in `d = 2`**, with no hypothesis (`χ ≤ K_2 c⁻²`, `tne_chi_le_of_decay`). -/
theorem tnh_chiRateSq_two : tnh_ChiRateSq 2 :=
  ⟨tne_K 2, fun _ _ hp hp' _ _ hc0 hc1 hdec =>
    tne_chi_le_of_decay (by norm_num) hp hp' hc0 hc1 hdec⟩

/-- **`χ ≤ K c⁻²` in `d = 3` from a finite critical bubble.** From `χ³ ≤ B (8 K_3)² c⁻⁶`. -/
theorem tnh_chiRateSq_three_of_bubble (h : tnh_BubbleCondition 3) : tnh_ChiRateSq 3 := by
  set B := (tnh_bubble 3 (pc 3)).toReal
  set K := max 1 (B * (8 * tne_K 3) ^ 2)
  refine ⟨K, fun p hp0 hp hp' c C hc0 hc1 hdec => ?_⟩
  have hcube := tnh_chi_cube_le (by norm_num) hp hp' hc0 hc1 hdec
    (tnh_sum_sq_le_bubble h hp.le)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 ≤ K := by linarith
  have hc6 : 0 < c ^ 6 := pow_pos hc0 6
  have hrw : B * (tne_K 3 / (c / 2) ^ 3) ^ 2 = B * (8 * tne_K 3) ^ 2 / c ^ 6 := by
    field_simp; ring
  have hKK : K ≤ K ^ 3 := by
    calc K = K * 1 := (mul_one K).symm
      _ ≤ K * K ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hK1) hK0
      _ = K ^ 3 := by ring
  have h3 : tri_chi 3 p ^ 3 ≤ (K / c ^ 2) ^ 3 := by
    calc tri_chi 3 p ^ 3 ≤ B * (8 * tne_K 3) ^ 2 / c ^ 6 := hcube.trans (le_of_eq hrw)
      _ ≤ K / c ^ 6 := div_le_div_of_nonneg_right (le_max_right _ _) hc6.le
      _ ≤ K ^ 3 / c ^ 6 := div_le_div_of_nonneg_right hKK hc6.le
      _ = (K / c ^ 2) ^ 3 := by rw [div_pow, ← pow_mul]
  have hχ0 : 0 ≤ tri_chi 3 p := tsum_nonneg fun x => tri_conn_nonneg _ _ _ _
  exact (pow_le_pow_iff_left₀ hχ0 (div_nonneg hK0 (pow_pos hc0 2).le) (by norm_num)).mp h3

/-! ## E. Headline: `ν ≥ 1/2` in `d = 3` -/

/-- **`ν ≥ 1/2` in `d = 3` from a finite critical bubble.** -/
theorem tnh_meanFieldCorrLength_three_of_bubble (h : tnh_BubbleCondition 3) :
    tne_MeanFieldCorrLength 3 :=
  tnh_meanFieldCorrLength_of_chiRateSq (by norm_num) (tnh_chiRateSq_three_of_bubble h)

/-- **`ν ≥ 1/2` in `d = 3` under the triangle condition** (`tri_TriangleCondition 3`). -/
theorem tnh_meanFieldCorrLength_three (h : tri_TriangleCondition 3) :
    tne_MeanFieldCorrLength 3 :=
  tnh_meanFieldCorrLength_three_of_bubble (tnh_bubbleCondition_of_triangle h)

end Percolation

end StatMech
