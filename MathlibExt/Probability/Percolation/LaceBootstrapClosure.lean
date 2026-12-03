/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceSRWBounds
public import MathlibExt.Probability.Percolation.LaceExpansionIdentity

/-!
# Lace expansion, part E: closing the bootstrap

Packet P37-E of the nearest-neighbour route to `∃ d₀, ∀ d ≥ d₀, tri_TriangleCondition d`
(Hara–Slade 1990; Slade, *The lace expansion and its applications*, Ch. 5). P37-A reduced the
target to the named `Prop` `lsb_LaceInput d K`. This file discharges `lsb_LaceInput` for all
large `d` from three narrower named `Prop`s about the **concrete** lace coefficients, and
proves the rest.

## The coefficients

`Π^{(N)}_p(x)` on `ℤ^d` is defined as the box limit (`lbc_Pi`) of the finite-volume coefficient
`lei_Pi` of P37-B on the box `Λ_n = [-n, n]^d` with the nearest-neighbour bonds open with
probability `p` (`lbc_PiBox`). Its cosine transform is `lbc_PiHatN`, and
`Π̂_p(k) = ∑_N (-1)^N Π̂^{(N)}_p(k)` is `lbc_PiHat`.

## Named `Prop`s (not proved here)

* `lbc_BoxLimit d`: the box limits exist, and the lace-expansion identity in Fourier form,
  `τ̂_p(k) (1 - 2dp D̂(k) (1 + Π̂_p(k))) = 1 + Π̂_p(k)`, holds whenever `∑_N ∑_x |Π^{(N)}_p(x)|`
  converges. This is the `Λ_n → ℤ^d` limit of P37-B's identity (`lei_laceExpansionIdentity_graph`)
  and of P37-D's convergence (`ldi_converge`), plus the Fourier transform of the convolution.
* `lbc_DiagramBounds d K A`: under the bootstrap hypothesis (`2dp ≤ 2`, `f₂ ≤ 8`, `f₃ ≤ K`),
  `∑_x |Π^{(N)}_p(x)| ≤ (A β_d)^{max(N,1)}` and
  `∑_x (1 - cos k·x) |Π^{(N)}_p(x)| ≤ (A β_d)^{max(N-1,1)} (1 - D̂(k))`, where `β_d` (`lbc_beta`)
  is a sum of two SRW Fourier integrals. These are the `ℤ^d` diagram bounds (Slade Thm 5.x) that
  P37-D's transfer-operator contraction `ldi_Contraction` gives once its constant is bounded by
  `2dp` and the triangle, and their `(1 - cos)` weighted form. Slade's `(N + 1)^2` factor is
  absorbed into `A` (`(N + 1)^2 ≤ 9^{max(N-1,1)}`).
* `lbc_F3Improvement d K`: under the bootstrap hypothesis, `f₃(p) ≤ K/2` (Slade's improvement of
  the discrete-Laplacian bootstrap function).

## Main results (proved)

* `lbc_beta_le`: `β_d ≤ (C_{1,2} + C_{1,3}) / d` for `d ≥ 24`, from P37-A's SRW integrals.
* `lbc_abs_PiHat_le`, `lbc_abs_PiHat_sub_le`: under the diagram bounds with `x = A β_d ≤ 1/2`,
  `|Π̂_p(k)| ≤ 4x` and `|Π̂_p(0) - Π̂_p(k)| ≤ 16x (1 - D̂(k))`.
* `lbc_abs_lap_PiHatN_le`: the second difference `|Δ_k Π̂^{(N)}_p(l)| ≤ 2 (A β)^{max(N-1,1)}
  (1 - D̂(k))`, the input for the `f₃` improvement.
* `lbc_laceInput`: the three `Prop`s with `A β_d ≤ 1/64` give `lsb_LaceInput d K`.
* `lbc_triangleCondition`: if the three `Prop`s hold for one `K > 0`, one `A ≥ 0` and all
  `d ≥ d₀`, then `∃ d₁, ∀ d ≥ d₁, tri_TriangleCondition d`.

## Scope

The constants `K` and `A` must not depend on `d`; that is the content of the `O(1/d)` lace
expansion bounds. No numerics are used anywhere.

## References

* T. Hara, G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990) 333–391.
* G. Slade, *The Lace Expansion and its Applications*, LNM 1879 (2006), Ch. 5 and 9.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Real

namespace StatMech.Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. The box coefficients and their limit -/

/-- The box `Λ_n = [-n, n]^d` as a site type. -/
abbrev lbc_Box (d n : ℕ) : Type := ↥(box d n)

instance lbc_fintypeBox (d n : ℕ) : Fintype (lbc_Box d n) := (box_finite d n).fintype

/-- The nearest-neighbour graph on `Λ_n`. -/
def lbc_boxGraph (d n : ℕ) : SimpleGraph (lbc_Box d n) := (hypercubicLattice d).induce (box d n)

/-- Bond probabilities on `Λ_n`: `p` on nearest-neighbour bonds, `0` elsewhere. -/
def lbc_boxQ (d n : ℕ) (p : ℝ) : Sym2 (lbc_Box d n) → ℝ := lei_graphQ (lbc_boxGraph d n) p

theorem lbc_zero_mem_box (d n : ℕ) : (0 : Site d) ∈ box d n := by
  intro i; simp

open Classical in
/-- `Π^{(N)}_{p,Λ_n}(0, x)`, set to `0` for `x ∉ Λ_n`. -/
def lbc_PiBox (d : ℕ) (p : ℝ) (n N : ℕ) (x : Site d) : ℝ :=
  if hx : x ∈ box d n then lei_Pi (lbc_boxQ d n p) ⟨0, lbc_zero_mem_box d n⟩ ⟨x, hx⟩ N else 0

/-- The `ℤ^d` lace coefficient `Π^{(N)}_p(x) = lim_{n → ∞} Π^{(N)}_{p,Λ_n}(0, x)`. -/
def lbc_Pi (d : ℕ) (p : ℝ) (N : ℕ) (x : Site d) : ℝ :=
  limUnder atTop fun n => lbc_PiBox d p n N x

/-- The cosine transform `Π̂^{(N)}_p(k) = ∑_x Π^{(N)}_p(x) cos(k · x)`. -/
def lbc_PiHatN (d : ℕ) (p : ℝ) (N : ℕ) (k : Fin d → ℝ) : ℝ :=
  ∑' x, lbc_Pi d p N x * Real.cos (htc_dot k x)

/-- `Π̂_p(k) = ∑_N (-1)^N Π̂^{(N)}_p(k)`. -/
def lbc_PiHat (d : ℕ) (p : ℝ) (k : Fin d → ℝ) : ℝ :=
  ∑' N : ℕ, (-1) ^ N * lbc_PiHatN d p N k

/-- **Named `Prop`: the `Λ_n → ℤ^d` limit.** For `0 ≤ p < p_c`, every box coefficient converges,
and once `∑_N ∑_x |Π^{(N)}_p(x)| < ∞`, the lace-expansion identity holds in Fourier form. -/
def lbc_BoxLimit (d : ℕ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p < pc d →
    (∀ N x, Tendsto (fun n => lbc_PiBox d p n N x) atTop (𝓝 (lbc_Pi d p N x))) ∧
    ((∀ N, Summable fun x => |lbc_Pi d p N x|) →
      Summable (fun N => ∑' x, |lbc_Pi d p N x|) →
      ∀ k, (htc_tauHat d p k).re * (1 - 2 * d * p * htc_Dhat k * (1 + lbc_PiHat d p k)) =
        1 + lbc_PiHat d p k)

/-! ## B. The SRW scale `β_d` and the diagram bounds -/

/-- `β_d = (2π)^{-d} ∫ D̂² [(1 - D̂)^{-2} + (1 - D̂)^{-3}]`: the bubble and triangle of the
bootstrap majorant `Ĉ = 1/(1 - D̂)` with two `D̂` factors, both `O(1/d)`. -/
def lbc_beta (d : ℕ) : ℝ :=
  ((∫ k, htc_Dhat k ^ (2 * 1) / (1 - htc_Dhat k) ^ 2 ∂htc_torus d) +
    ∫ k, htc_Dhat k ^ (2 * 1) / (1 - htc_Dhat k) ^ 3 ∂htc_torus d) / (2 * π) ^ d

theorem lbc_beta_nonneg (hd : 0 < d) : 0 ≤ lbc_beta d := by
  have h : ∀ m : ℕ, 0 ≤ ∫ k, htc_Dhat k ^ (2 * 1) / (1 - htc_Dhat k) ^ m ∂htc_torus d :=
    fun m => integral_nonneg fun k => div_nonneg
      (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
      (pow_nonneg (sub_nonneg.mpr (htc_Dhat_le_one hd k)) _)
  unfold lbc_beta
  exact div_nonneg (add_nonneg (h 2) (h 3)) (by positivity)

/-- **`β_d = O(1/d)`**, from P37-A: `β_d ≤ (C_{1,2} + C_{1,3}) / d` for `d ≥ 24`. -/
theorem lbc_beta_le (hd : 24 ≤ d) : lbc_beta d ≤ (lsb_C 1 2 + lsb_C 1 3) / d := by
  have hd0 : 0 < d := by omega
  have h2 := (lsb_integral_Dhat_pow_div_le hd0 1 2 (by omega)).2
  have h3 := (lsb_integral_Dhat_pow_div_le hd0 1 3 (by omega)).2
  have hpi : 0 < (2 * π) ^ d := by positivity
  unfold lbc_beta
  rw [div_le_iff₀ hpi]
  simp only [pow_one] at h2 h3 ⊢
  calc _ ≤ (2 * π) ^ d * lsb_C 1 2 / d + (2 * π) ^ d * lsb_C 1 3 / d := add_le_add h2 h3
    _ = _ := by ring

/-- **Named `Prop`: the `ℤ^d` diagram bounds.** Under the bootstrap hypothesis, for every `N`,
every finite set of sites `S` and every `k`:
`∑_{x ∈ S} |Π^{(N)}_p(x)| ≤ (A β_d)^{max(N,1)}` and
`∑_{x ∈ S} (1 - cos k·x) |Π^{(N)}_p(x)| ≤ (A β_d)^{max(N-1,1)} (1 - D̂(k))`. -/
def lbc_DiagramBounds (d : ℕ) (K A : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p < pc d → lsb_f1 d p ≤ 2 → htc_bootF d p ≤ 8 → lsb_f3 d p ≤ K →
    ∀ N : ℕ, (∀ S : Finset (Site d), ∑ x ∈ S, |lbc_Pi d p N x| ≤ (A * lbc_beta d) ^ max N 1) ∧
      ∀ (k : Fin d → ℝ) (S : Finset (Site d)),
        ∑ x ∈ S, (1 - Real.cos (htc_dot k x)) * |lbc_Pi d p N x| ≤
          (A * lbc_beta d) ^ max (N - 1) 1 * (1 - htc_Dhat k)

/-- **Named `Prop`: the `f₃` improvement.** Under the bootstrap hypothesis, `f₃(p) ≤ K/2`. -/
def lbc_F3Improvement (d : ℕ) (K : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p < pc d → lsb_f1 d p ≤ 2 → htc_bootF d p ≤ 8 → lsb_f3 d p ≤ K →
    lsb_f3 d p ≤ K / 2

/-! ## C. Sums over sites -/

section Sites

variable {f : Site d → ℝ} {w : Site d → ℝ}

/-- Uniformly bounded finite partial sums of `|f|` give summability and the same bound. -/
theorem lbc_summable_abs_of_le {M : ℝ} (h : ∀ S : Finset (Site d), ∑ x ∈ S, |f x| ≤ M) :
    Summable (fun x => |f x|) ∧ ∑' x, |f x| ≤ M :=
  ⟨summable_of_sum_le (fun _ => abs_nonneg _) h,
    (summable_of_sum_le (fun _ => abs_nonneg _) h).tsum_le_of_sum_le h⟩

theorem lbc_summable_mul_of_abs (hf : Summable fun x => |f x|) (hw : ∀ x, |w x| ≤ 2) :
    Summable fun x => f x * w x := by
  refine Summable.of_norm_bounded (g := fun x => 2 * |f x|) (hf.mul_left 2) fun x => ?_
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hw x) (abs_nonneg _)

theorem lbc_abs_cos_le_two (t : ℝ) : |Real.cos t| ≤ 2 :=
  (Real.abs_cos_le_one t).trans (by norm_num)

theorem lbc_abs_one_sub_cos_le_two (t : ℝ) : |1 - Real.cos t| ≤ 2 := by
  rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos t, Real.cos_le_one t]

/-- `|∑_x f(x) cos(k·x)| ≤ ∑_x |f(x)|`. -/
theorem lbc_abs_tsum_cos_le (hf : Summable fun x => |f x|) (k : Fin d → ℝ) :
    |∑' x, f x * Real.cos (htc_dot k x)| ≤ ∑' x, |f x| := by
  have hs := lbc_summable_mul_of_abs hf fun x => lbc_abs_cos_le_two (htc_dot k x)
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum (fun x => ?_) hf)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- `∑_x f(x) - ∑_x f(x) cos(k·x) = ∑_x (1 - cos(k·x)) f(x)`. -/
theorem lbc_tsum_sub_cos (hf : Summable fun x => |f x|) (k : Fin d → ℝ) :
    ∑' x, f x * Real.cos (htc_dot (0 : Fin d → ℝ) x) - ∑' x, f x * Real.cos (htc_dot k x) =
      ∑' x, (1 - Real.cos (htc_dot k x)) * f x := by
  have h0 := lbc_summable_mul_of_abs hf fun x => lbc_abs_cos_le_two (htc_dot 0 x)
  have hk := lbc_summable_mul_of_abs hf fun x => lbc_abs_cos_le_two (htc_dot k x)
  rw [← h0.tsum_sub hk]
  refine tsum_congr fun x => ?_
  have hdot : htc_dot (0 : Fin d → ℝ) x = 0 := by simp [htc_dot]
  rw [hdot, Real.cos_zero]
  ring

/-- `|∑_x f(x) - ∑_x f(x) cos(k·x)| ≤ M` once every finite `∑_{x ∈ S} (1 - cos k·x) |f(x)|`
is at most `M`. -/
theorem lbc_abs_tsum_sub_cos_le (hf : Summable fun x => |f x|) (k : Fin d → ℝ) {M : ℝ}
    (h : ∀ S : Finset (Site d), ∑ x ∈ S, (1 - Real.cos (htc_dot k x)) * |f x| ≤ M) :
    |∑' x, f x * Real.cos (htc_dot (0 : Fin d → ℝ) x) - ∑' x, f x * Real.cos (htc_dot k x)|
      ≤ M := by
  have hc : ∀ x, 0 ≤ 1 - Real.cos (htc_dot k x) := fun x => sub_nonneg.mpr (Real.cos_le_one _)
  have hw : ∀ x, 0 ≤ (1 - Real.cos (htc_dot k x)) * |f x| := fun x =>
    mul_nonneg (hc x) (abs_nonneg _)
  have hsw : Summable fun x => (1 - Real.cos (htc_dot k x)) * |f x| := summable_of_sum_le hw h
  have hn : ∀ x, ‖(1 - Real.cos (htc_dot k x)) * f x‖ = (1 - Real.cos (htc_dot k x)) * |f x| :=
    fun x => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc x)]
  have hs : Summable fun x => (1 - Real.cos (htc_dot k x)) * f x :=
    Summable.of_norm_bounded hsw fun x => (hn x).le
  rw [lbc_tsum_sub_cos hf k, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  rw [tsum_congr hn]
  exact hsw.tsum_le_of_sum_le h

end Sites

/-! ## D. Geometric majorants -/

theorem lbc_pow_max_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (N : ℕ) :
    x ^ max N 1 ≤ 2 * x * (1 / 2) ^ N := by
  rcases N with _ | n
  · simp; linarith
  · rw [show max (n + 1) 1 = n + 1 by omega, pow_succ, pow_succ]
    have := pow_le_pow_left₀ hx0 hx n
    nlinarith [pow_nonneg hx0 n]

theorem lbc_pow_max_pred_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (N : ℕ) :
    x ^ max (N - 1) 1 ≤ 8 * x * (1 / 2) ^ N := by
  rcases N with _ | _ | n
  · simp; linarith
  · simp; linarith
  · rw [show max (n + 2 - 1) 1 = n + 1 by omega, pow_succ, pow_succ, pow_succ]
    have := pow_le_pow_left₀ hx0 hx n
    nlinarith [pow_nonneg hx0 n]

theorem lbc_tsum_geom (c : ℝ) : ∑' N : ℕ, c * (1 / 2 : ℝ) ^ N = 2 * c := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num [mul_comm]

theorem lbc_summable_geom (c : ℝ) : Summable fun N : ℕ => c * (1 / 2 : ℝ) ^ N :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c

/-! ## E. Bounds on `Π̂` from the diagram bounds -/

section Bounds

variable {p K A : ℝ}

/-- The per-`N` consequences of the diagram bounds: summability and the two transform bounds. -/
theorem lbc_PiHatN_bounds (hD : lbc_DiagramBounds d K A) (hp0 : 0 ≤ p)
    (hp : p < pc d) (h1 : lsb_f1 d p ≤ 2) (h2 : htc_bootF d p ≤ 8) (h3 : lsb_f3 d p ≤ K)
    (N : ℕ) :
    Summable (fun x => |lbc_Pi d p N x|) ∧
      ∑' x, |lbc_Pi d p N x| ≤ (A * lbc_beta d) ^ max N 1 ∧
      (∀ k, |lbc_PiHatN d p N k| ≤ (A * lbc_beta d) ^ max N 1) ∧
      ∀ k, |lbc_PiHatN d p N 0 - lbc_PiHatN d p N k| ≤
        (A * lbc_beta d) ^ max (N - 1) 1 * (1 - htc_Dhat k) := by
  obtain ⟨hS, hW⟩ := hD p hp0 hp h1 h2 h3 N
  obtain ⟨hs, ht⟩ := lbc_summable_abs_of_le hS
  refine ⟨hs, ht, fun k => (lbc_abs_tsum_cos_le hs k).trans ht, fun k => ?_⟩
  exact lbc_abs_tsum_sub_cos_le hs k (hW k)

/-- `∑_N ∑_x |Π^{(N)}_p(x)|` converges under the diagram bounds with `A β ≤ 1/2`. -/
theorem lbc_summable_PiN (hD : lbc_DiagramBounds d K A) (hp0 : 0 ≤ p)
    (hp : p < pc d) (h1 : lsb_f1 d p ≤ 2) (h2 : htc_bootF d p ≤ 8) (h3 : lsb_f3 d p ≤ K)
    (hx0 : 0 ≤ A * lbc_beta d) (hx : A * lbc_beta d ≤ 1 / 2) :
    Summable fun N => ∑' x, |lbc_Pi d p N x| := by
  refine Summable.of_nonneg_of_le (fun N => tsum_nonneg fun x => abs_nonneg _) (fun N => ?_)
    (lbc_summable_geom (2 * (A * lbc_beta d)))
  exact (lbc_PiHatN_bounds hD hp0 hp h1 h2 h3 N).2.1.trans (lbc_pow_max_le hx0 hx N)

/-- **`|Π̂_p(k)| ≤ 4 A β`** under the diagram bounds with `A β ≤ 1/2`. -/
theorem lbc_abs_PiHat_le (hD : lbc_DiagramBounds d K A) (hp0 : 0 ≤ p)
    (hp : p < pc d) (h1 : lsb_f1 d p ≤ 2) (h2 : htc_bootF d p ≤ 8) (h3 : lsb_f3 d p ≤ K)
    (hx0 : 0 ≤ A * lbc_beta d) (hx : A * lbc_beta d ≤ 1 / 2) (k : Fin d → ℝ) :
    |lbc_PiHat d p k| ≤ 4 * (A * lbc_beta d) := by
  set x := A * lbc_beta d
  have hb : ∀ N, ‖(-1 : ℝ) ^ N * lbc_PiHatN d p N k‖ ≤ 2 * x * (1 / 2) ^ N := fun N => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact ((lbc_PiHatN_bounds hD hp0 hp h1 h2 h3 N).2.2.1 k).trans (lbc_pow_max_le hx0 hx N)
  have hs : Summable fun N => (-1 : ℝ) ^ N * lbc_PiHatN d p N k :=
    Summable.of_norm_bounded (lbc_summable_geom _) hb
  unfold lbc_PiHat
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  refine (hs.norm.tsum_le_tsum hb (lbc_summable_geom _)).trans_eq ?_
  rw [lbc_tsum_geom]; ring

/-- **`|Π̂_p(0) - Π̂_p(k)| ≤ 16 A β (1 - D̂(k))`** under the diagram bounds with `A β ≤ 1/2`. -/
theorem lbc_abs_PiHat_sub_le (hd : 0 < d) (hD : lbc_DiagramBounds d K A) (hp0 : 0 ≤ p)
    (hp : p < pc d) (h1 : lsb_f1 d p ≤ 2) (h2 : htc_bootF d p ≤ 8) (h3 : lsb_f3 d p ≤ K)
    (hx0 : 0 ≤ A * lbc_beta d) (hx : A * lbc_beta d ≤ 1 / 2) (k : Fin d → ℝ) :
    |lbc_PiHat d p 0 - lbc_PiHat d p k| ≤ 16 * (A * lbc_beta d) * (1 - htc_Dhat k) := by
  set x := A * lbc_beta d
  have hD0 : 0 ≤ 1 - htc_Dhat k := sub_nonneg.mpr (htc_Dhat_le_one hd k)
  have hb : ∀ (N : ℕ) k', ‖(-1 : ℝ) ^ N * lbc_PiHatN d p N k'‖ ≤ 2 * x * (1 / 2) ^ N :=
    fun N k' => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact ((lbc_PiHatN_bounds hD hp0 hp h1 h2 h3 _).2.2.1 k').trans
      (lbc_pow_max_le hx0 hx _)
  have hs : ∀ k', Summable fun N => (-1 : ℝ) ^ N * lbc_PiHatN d p N k' := fun k' =>
    Summable.of_norm_bounded (lbc_summable_geom _) fun N => hb N k'
  have hb' : ∀ N, ‖(-1 : ℝ) ^ N * lbc_PiHatN d p N 0 - (-1 : ℝ) ^ N * lbc_PiHatN d p N k‖ ≤
      8 * x * (1 - htc_Dhat k) * (1 / 2) ^ N := fun N => by
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine ((lbc_PiHatN_bounds hD hp0 hp h1 h2 h3 N).2.2.2 k).trans ?_
    have := lbc_pow_max_pred_le hx0 hx N
    nlinarith
  have hsd : Summable fun N =>
      (-1 : ℝ) ^ N * lbc_PiHatN d p N 0 - (-1 : ℝ) ^ N * lbc_PiHatN d p N k :=
    (hs 0).sub (hs k)
  unfold lbc_PiHat
  rw [← (hs 0).tsum_sub (hs k), ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsd.norm).trans ?_
  refine (hsd.norm.tsum_le_tsum hb' (lbc_summable_geom _)).trans_eq ?_
  rw [lbc_tsum_geom]; ring

/-- The second difference of a cosine transform:
`Δ_k Π̂^{(N)}(l) = -2 ∑_x Π^{(N)}(x) cos(l·x) (1 - cos(k·x))`, so
`|Δ_k Π̂^{(N)}_p(l)| ≤ 2 (A β)^{max(N-1,1)} (1 - D̂(k))`. This is the `Π`-side input of the
`f₃` improvement. -/
theorem lbc_abs_lap_PiHatN_le (hD : lbc_DiagramBounds d K A) (hp0 : 0 ≤ p)
    (hp : p < pc d) (h1 : lsb_f1 d p ≤ 2) (h2 : htc_bootF d p ≤ 8) (h3 : lsb_f3 d p ≤ K)
    (N : ℕ) (k l : Fin d → ℝ) :
    |lsb_lap (lbc_PiHatN d p N) k l| ≤
      2 * ((A * lbc_beta d) ^ max (N - 1) 1 * (1 - htc_Dhat k)) := by
  obtain ⟨hS, hW⟩ := hD p hp0 hp h1 h2 h3 N
  obtain ⟨hs, -⟩ := lbc_summable_abs_of_le hS
  set f := lbc_Pi d p N
  have hdot : ∀ (a b : Fin d → ℝ) x, htc_dot (a + b) x = htc_dot a x + htc_dot b x := by
    intro a b x; simp [htc_dot, add_mul, Finset.sum_add_distrib]
  have hdot' : ∀ (a b : Fin d → ℝ) x, htc_dot (a - b) x = htc_dot a x - htc_dot b x := by
    intro a b x; simp [htc_dot, sub_mul, Finset.sum_sub_distrib]
  have hsum : ∀ c : Fin d → ℝ, Summable fun x => f x * Real.cos (htc_dot c x) := fun c =>
    lbc_summable_mul_of_abs hs fun x => lbc_abs_cos_le_two _
  have hw : ∀ x, |Real.cos (htc_dot l x) * (1 - Real.cos (htc_dot k x))| ≤ 2 := fun x => by
    rw [abs_mul]
    calc _ ≤ 1 * 2 := mul_le_mul (Real.abs_cos_le_one _) (lbc_abs_one_sub_cos_le_two _)
          (abs_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  have hsw := lbc_summable_mul_of_abs hs hw
  have heq : lsb_lap (lbc_PiHatN d p N) k l =
      -2 * ∑' x, f x * (Real.cos (htc_dot l x) * (1 - Real.cos (htc_dot k x))) := by
    unfold lsb_lap lbc_PiHatN
    rw [← (hsum (l + k)).tsum_add (hsum (l - k)), ← (hsum l).tsum_mul_left,
      ← ((hsum (l + k)).add (hsum (l - k))).tsum_sub ((hsum l).mul_left 2),
      ← hsw.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [hdot, hdot', Real.cos_add, Real.cos_sub]
    ring
  have hwk : ∀ x, 0 ≤ (1 - Real.cos (htc_dot k x)) * |f x| := fun x =>
    mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (abs_nonneg _)
  have hsk : Summable fun x => (1 - Real.cos (htc_dot k x)) * |f x| :=
    summable_of_sum_le hwk (hW k)
  rw [heq, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsw.norm).trans ?_
  refine (hsw.norm.tsum_le_tsum (fun x => ?_) hsk).trans (hsk.tsum_le_of_sum_le (hW k))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
  have := Real.abs_cos_le_one (htc_dot l x)
  have h0 : 0 ≤ 1 - Real.cos (htc_dot k x) := sub_nonneg.mpr (Real.cos_le_one _)
  nlinarith [abs_nonneg (f x), abs_nonneg (Real.cos (htc_dot l x)),
    mul_nonneg h0 (abs_nonneg (f x))]

end Bounds

/-! ## F. Assembly -/

/-- **`lsb_LaceInput` from the three named `Prop`s**, once `A β_d ≤ 1/64`. -/
theorem lbc_laceInput (hd : 0 < d) {K A : ℝ} (hA : 0 ≤ A) (hsmall : A * lbc_beta d ≤ 1 / 64)
    (hL : lbc_BoxLimit d) (hD : lbc_DiagramBounds d K A) (hF : lbc_F3Improvement d K) :
    lsb_LaceInput d K := by
  have hx0 : 0 ≤ A * lbc_beta d := mul_nonneg hA (lbc_beta_nonneg hd)
  have hx : A * lbc_beta d ≤ 1 / 2 := hsmall.trans (by norm_num)
  refine ⟨lbc_PiHat d, fun p hp0 hp h1 h2 h3 => ⟨?_, fun k => ⟨?_, ?_⟩, hF p hp0 hp h1 h2 h3⟩⟩
  · exact (hL p hp0 hp).2 (fun N => (lbc_PiHatN_bounds hD hp0 hp h1 h2 h3 N).1)
      (lbc_summable_PiN hD hp0 hp h1 h2 h3 hx0 hx)
  · exact (lbc_abs_PiHat_le hD hp0 hp h1 h2 h3 hx0 hx k).trans (by linarith)
  · have hD0 : 0 ≤ 1 - htc_Dhat k := sub_nonneg.mpr (htc_Dhat_le_one hd k)
    refine (lbc_abs_PiHat_sub_le hd hD hp0 hp h1 h2 h3 hx0 hx k).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hD0

/-- **The P37 target from the three named `Prop`s.** If, for one `K > 0` and one `A ≥ 0`,
`lbc_BoxLimit d`, `lbc_DiagramBounds d K A` and `lbc_F3Improvement d K` hold for all
`d ≥ d₀`, then `∃ d₁, ∀ d ≥ d₁, tri_TriangleCondition d`. -/
theorem lbc_triangleCondition {K A : ℝ} (hK : 0 < K) (hA : 0 ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, lbc_BoxLimit d ∧ lbc_DiagramBounds d K A ∧ lbc_F3Improvement d K) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, tri_TriangleCondition d := by
  set C := lsb_C 1 2 + lsb_C 1 3
  have hC : 0 < C := add_pos (lsb_C_pos 1 2) (lsb_C_pos 1 3)
  refine lsb_eventually_triangleCondition
    ⟨max d₀ (max 24 ⌈64 * A * C⌉₊), fun d hd => ⟨K, hK, ?_⟩⟩
  have hd₀ : d₀ ≤ d := le_trans (le_max_left _ _) hd
  have h24 : 24 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hceil : ⌈64 * A * C⌉₊ ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hAC : 64 * A * C ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  obtain ⟨hL, hD, hF⟩ := h d hd₀
  refine lbc_laceInput (by omega) hA ?_ hL hD hF
  have hb := lbc_beta_le h24
  calc A * lbc_beta d ≤ A * (C / d) := mul_le_mul_of_nonneg_left hb hA
    _ = A * C / d := by ring
    _ ≤ 1 / 64 := by rw [div_le_iff₀ hdpos]; linarith

end StatMech.Percolation
