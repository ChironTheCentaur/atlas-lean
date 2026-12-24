/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TorusFourierDecay
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Absolute Convergence of the Four-Index Kernel Sum (piece 2d-6c of `sec:two`)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:two`, after eq. `(contraction)`: the contracted form is the four-index sum
`∑_{i,j,p,q ∈ ℤ²} ⟨D(B_{-,i+p})^T W^-_i, K_{pq} D(B_{+,j+q}) W^+_j⟩`, and the paper bounds it
by `‖W^±_i‖ ≲ (1+|i|)^{-r}`, the polynomial growth of `D(B_{±,m})` in `m`, and the decay
`‖K_{pq}‖ ≲ (1+|p|+|q|)^{-l}` of eq. `(kbound)`. This file proves that bound as pure
summability on `ℤ² × ℤ² × ℤ² × ℤ²`. The proof follows the paper (Peetre's inequality
`1+|i+p| ≤ (1+|i|)(1+|p|)` moves the growth of `D` onto the decaying weights).

* `wN m = 1 + ∑_k |m_k|` on `ℤ^d`; `wN_add_le` (Peetre); `summable_wN_rpow`: `∑ wN^{-t} < ∞`
  for `t > d`.
* `wJ p q = 1 + ∑|p_k| + ∑|q_k|`; `summable_wJ_rpow`: summable on `ℤ² × ℤ²` for `t > 4`.
* `fourSum_le` (headline): if `|X i p| ≤ A wN(i)^{-r} wN(i+p)^s`,
  `|Y j q| ≤ B wN(j)^{-r} wN(j+q)^s`,
  `|K p q| ≤ C wJ(p,q)^{-l}` with `0 ≤ s`, `r > s + 2`, `l > 2s + 4`, then
  `(i,j,p,q) ↦ X i p · K p q · Y j q` is absolutely summable with
  `∑ |X K Y| ≤ A B C (∑ wN^{-(r-s)})² ∑ wJ^{-(l-2s)}`.
* `fourSum_le_of_kbound`: the same with `K p q = ‖K₄ (Fin.append p q)‖` and the kernel bound in the
  exact shape of `KernelDerivative.kbound_qiu`, `‖K₄ n‖ ≤ C₄ / (1+∑_{i<4}|n_i|)^l`. The total
  is linear in `C₄`, so the factor `R⁻¹ exp(-(log R - |Im z|)²/(8σ²))` of `kbound_qiu` passes
  through to the sum unchanged.
* `fourSum_le_of_weights`, `fourSum_le_of_weights_kbound`: the `s = 0` case with any summable
  nonnegative weight `w` on the outer indices, `|X i p| ≤ A w(i)`, `|Y j q| ≤ B w(j)`, `l > 4`,
  total `A B C (∑ w)² ∑ wJ^{-l}`. This is the shape eq. `(cost)` gives with the offset Fourier
  weight `fourierWeight` of 2d-5D, which does not decay like `(1+|i|₁)^{-r}` for any `r > 2`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.KernelSum

open StatMech.Ising.Scaling.TorusFourierDecay

/-! ### The weight `1 + ∑|m_k|` -/

/-- `wN m = 1 + ∑_k |m_k|`. -/
def wN {d : ℕ} (m : Fin d → ℤ) : ℝ := 1 + ∑ k, |(m k : ℝ)|

theorem one_le_wN {d : ℕ} (m : Fin d → ℤ) : 1 ≤ wN m := by
  unfold wN
  linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => abs_nonneg (m k : ℝ))]

theorem wN_pos {d : ℕ} (m : Fin d → ℤ) : 0 < wN m := lt_of_lt_of_le one_pos (one_le_wN m)

/-- **Peetre's inequality** `1 + |m + m'| ≤ (1+|m|)(1+|m'|)`. -/
theorem wN_add_le {d : ℕ} (m m' : Fin d → ℤ) : wN (m + m') ≤ wN m * wN m' := by
  have h1 : ∑ k, |((m + m') k : ℝ)| ≤ ∑ k, |(m k : ℝ)| + ∑ k, |(m' k : ℝ)| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    simpa only [Pi.add_apply, Int.cast_add] using abs_add_le (m k : ℝ) (m' k)
  have h2 := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => abs_nonneg (m k : ℝ))
  have h3 := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => abs_nonneg (m' k : ℝ))
  unfold wN
  nlinarith [mul_nonneg h2 h3]

/-! ### Summability -/

theorem summable_one_add_abs_rpow {t : ℝ} (ht : 1 < t) :
    Summable (fun n : ℤ => (1 + |(n : ℝ)|) ^ (-t)) := by
  have h1 := Real.summable_abs_int_rpow ht
  have h2 : Summable (fun n : ℤ => if n = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h1.add h2)
  by_cases hn : n = 0
  · subst hn
    simpa using Real.rpow_nonneg (le_refl (0 : ℝ)) (-t)
  · simp only [hn, ite_false, add_zero]
    have hn' : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
    exact Real.rpow_le_rpow_of_nonpos hn' (by linarith) (by linarith)

/-- Products of a summable nonnegative one-dimensional weight are summable on `ℤ^d`. -/
theorem summable_pi_prod {g : ℤ → ℝ} (hg : Summable g) (hg0 : ∀ n, 0 ≤ g n) (d : ℕ) :
    Summable (fun m : Fin d → ℤ => ∏ k, g (m k)) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)
    rw [← e.summable_iff]
    have h := hg.mul_of_nonneg ih (fun n => hg0 n)
      (fun m => Finset.prod_nonneg fun k _ => hg0 (m k))
    convert h using 1
    funext p
    simp only [Function.comp_apply, e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]

theorem prod_rpow' {d : ℕ} (f : Fin d → ℝ) (hf : ∀ k, 0 ≤ f k) (t : ℝ) :
    ∏ k, f k ^ t = (∏ k, f k) ^ t := by
  classical
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
      Real.mul_rpow (hf a) (Finset.prod_nonneg fun k _ => hf k)]

/-- `∑_{m ∈ ℤ^d} (1 + ∑|m_k|)^{-t} < ∞` for `t > d`. -/
theorem summable_wN_rpow {d : ℕ} {t : ℝ} (ht : (d : ℝ) < t) :
    Summable (fun m : Fin d → ℤ => wN m ^ (-t)) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact Summable.of_finite
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : 1 < t / d := by rw [lt_div_iff₀ hd']; linarith
  refine Summable.of_nonneg_of_le (fun m => (Real.rpow_pos_of_pos (wN_pos m) _).le) (fun m => ?_)
    (summable_pi_prod (summable_one_add_abs_rpow h1) (fun n => by positivity) d)
  rw [prod_rpow' (fun k => 1 + |(m k : ℝ)|) (fun k => by positivity)]
  have hP : 0 < ∏ k, (1 + |(m k : ℝ)|) := Finset.prod_pos fun k _ => by positivity
  have hle : ∏ k, (1 + |(m k : ℝ)|) ≤ wN m ^ (d : ℝ) := by
    have := prod_le_pow_sum m 1
    simp only [pow_one, mul_one] at this
    rw [Real.rpow_natCast]
    exact this
  calc wN m ^ (-t) = (wN m ^ (d : ℝ)) ^ (-(t / d)) := by
        rw [← Real.rpow_mul (wN_pos m).le]
        congr 1
        field_simp
    _ ≤ (∏ k, (1 + |(m k : ℝ)|)) ^ (-(t / d)) :=
        Real.rpow_le_rpow_of_nonpos hP hle (by linarith)

/-- The joint weight `1 + ∑|p_k| + ∑|q_k|` of the kernel index `(p,q) ∈ ℤ² × ℤ²`. -/
def wJ (p q : Fin 2 → ℤ) : ℝ := 1 + ∑ k, |(p k : ℝ)| + ∑ k, |(q k : ℝ)|

theorem wN_le_wJ_left (p q : Fin 2 → ℤ) : wN p ≤ wJ p q := by
  unfold wN wJ
  linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => abs_nonneg (q k : ℝ))]

theorem wN_le_wJ_right (p q : Fin 2 → ℤ) : wN q ≤ wJ p q := by
  unfold wN wJ
  linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => abs_nonneg (p k : ℝ))]

theorem wJ_pos (p q : Fin 2 → ℤ) : 0 < wJ p q := (wN_pos p).trans_le (wN_le_wJ_left p q)

theorem wN_mul_wN_le (p q : Fin 2 → ℤ) : wN p * wN q ≤ wJ p q ^ 2 := by
  have h2 := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => abs_nonneg (p k : ℝ))
  have h3 := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => abs_nonneg (q k : ℝ))
  unfold wN wJ
  nlinarith [mul_nonneg h2 h3]

/-- `∑_{(p,q) ∈ ℤ² × ℤ²} (1 + ∑|p_k| + ∑|q_k|)^{-t} < ∞` for `t > 4`. -/
theorem summable_wJ_rpow {t : ℝ} (ht : 4 < t) :
    Summable (fun x : (Fin 2 → ℤ) × (Fin 2 → ℤ) => wJ x.1 x.2 ^ (-t)) := by
  have ht2 : ((2 : ℕ) : ℝ) < t / 2 := by push_cast; linarith
  have hs := (summable_wN_rpow ht2).mul_of_nonneg (summable_wN_rpow ht2)
    (fun m => (Real.rpow_pos_of_pos (wN_pos m) _).le)
    (fun m => (Real.rpow_pos_of_pos (wN_pos m) _).le)
  refine Summable.of_nonneg_of_le (fun x => (Real.rpow_pos_of_pos (wJ_pos _ _) _).le)
    (fun x => ?_) hs
  rcases x with ⟨p, q⟩
  rw [← Real.mul_rpow (wN_pos p).le (wN_pos q).le]
  calc wJ p q ^ (-t) = (wJ p q ^ 2) ^ (-(t / 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (wJ_pos p q).le]
        congr 1
        push_cast
        ring
    _ ≤ (wN p * wN q) ^ (-(t / 2)) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos (wN_pos p) (wN_pos q)) (wN_mul_wN_le p q)
          (by linarith)

/-! ### The four-index sum -/

/-- The index `((i, j), (p, q))` of the four-index sum. -/
abbrev Idx := ((Fin 2 → ℤ) × (Fin 2 → ℤ)) × ((Fin 2 → ℤ) × (Fin 2 → ℤ))

/-- The majorant `wN(i)^{s-r} wN(j)^{s-r} wJ(p,q)^{2s-l}`. -/
noncomputable def majorant (r s l : ℝ) (x : Idx) : ℝ :=
  (wN x.1.1 ^ (-(r - s)) * wN x.1.2 ^ (-(r - s))) * wJ x.2.1 x.2.2 ^ (-(l - 2 * s))

theorem majorant_nonneg (r s l : ℝ) (x : Idx) : 0 ≤ majorant r s l x := by
  unfold majorant
  have := wN_pos x.1.1; have := wN_pos x.1.2; have := wJ_pos x.2.1 x.2.2
  positivity

theorem summable_majorant {r s l : ℝ} (hr : s + 2 < r) (hl : 2 * s + 4 < l) :
    Summable (majorant r s l) := by
  have hr' : ((2 : ℕ) : ℝ) < r - s := by push_cast; linarith
  have hij := (summable_wN_rpow hr').mul_of_nonneg (summable_wN_rpow hr')
    (fun m => (Real.rpow_pos_of_pos (wN_pos m) _).le)
    (fun m => (Real.rpow_pos_of_pos (wN_pos m) _).le)
  exact hij.mul_of_nonneg (summable_wJ_rpow (by linarith))
    (fun x => mul_nonneg (Real.rpow_pos_of_pos (wN_pos _) _).le
      (Real.rpow_pos_of_pos (wN_pos _) _).le)
    (fun x => (Real.rpow_pos_of_pos (wJ_pos _ _) _).le)

theorem tsum_majorant {r s l : ℝ} (hr : s + 2 < r) (hl : 2 * s + 4 < l) :
    ∑' x, majorant r s l x =
      (∑' m : Fin 2 → ℤ, wN m ^ (-(r - s))) ^ 2 *
        ∑' x : (Fin 2 → ℤ) × (Fin 2 → ℤ), wJ x.1 x.2 ^ (-(l - 2 * s)) := by
  have hr' : ((2 : ℕ) : ℝ) < r - s := by push_cast; linarith
  have hN := summable_wN_rpow hr'
  have hJ := summable_wJ_rpow (t := l - 2 * s) (by linarith)
  have hnN : Summable fun m : Fin 2 → ℤ => ‖wN m ^ (-(r - s))‖ := hN.norm
  have hnJ : Summable fun x : (Fin 2 → ℤ) × (Fin 2 → ℤ) => ‖wJ x.1 x.2 ^ (-(l - 2 * s))‖ :=
    hJ.norm
  have hNN : Summable fun y : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
      ‖wN y.1 ^ (-(r - s)) * wN y.2 ^ (-(r - s))‖ := hnN.mul_norm hnN
  unfold majorant
  rw [← tsum_mul_tsum_of_summable_norm hNN hnJ, ← tsum_mul_tsum_of_summable_norm hnN hnN, sq]

/-- **2d-6c, absolute convergence of the four-index sum** (Qiu, `sec:two`, after
eq. `(contraction)`). With `X i p = ‖D(B_{-,i+p})^T W^-_i‖`, `Y j q = ‖D(B_{+,j+q}) W^+_j‖`
and `K p q = ‖K_{pq}‖`: growth `s` of `D`, decay `r > s + 2` of `W`, and kernel decay
`l > 2s + 4` make the sum absolutely convergent, with total at most
`A B C (∑ wN^{-(r-s)})² ∑ wJ^{-(l-2s)}`. -/
theorem fourSum_le {X Y K : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ} {A B C r s l : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hs : 0 ≤ s) (hr : s + 2 < r) (hl : 2 * s + 4 < l)
    (hX : ∀ i p, |X i p| ≤ A * wN i ^ (-r) * wN (i + p) ^ s)
    (hY : ∀ j q, |Y j q| ≤ B * wN j ^ (-r) * wN (j + q) ^ s)
    (hK : ∀ p q, |K p q| ≤ C * wJ p q ^ (-l)) :
    Summable (fun x : Idx => X x.1.1 x.2.1 * K x.2.1 x.2.2 * Y x.1.2 x.2.2) ∧
    Summable (fun x : Idx => |X x.1.1 x.2.1 * K x.2.1 x.2.2 * Y x.1.2 x.2.2|) ∧
    ∑' x : Idx, |X x.1.1 x.2.1 * K x.2.1 x.2.2 * Y x.1.2 x.2.2| ≤
      A * B * C * ((∑' m : Fin 2 → ℤ, wN m ^ (-(r - s))) ^ 2 *
        ∑' x : (Fin 2 → ℤ) × (Fin 2 → ℤ), wJ x.1 x.2 ^ (-(l - 2 * s))) := by
  -- one-sided bound: the growth of `D` moved onto `wN i` and `wJ p q`
  have side : ∀ (Z : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ) (A' : ℝ) (i p q : Fin 2 → ℤ),
      wN p ≤ wJ p q ∨ wN q ≤ wJ p q →
      (∀ i p, |Z i p| ≤ A' * wN i ^ (-r) * wN (i + p) ^ s) → 0 ≤ A' →
      ∀ m, m = p ∨ m = q → wN m ≤ wJ p q →
      |Z i m| ≤ A' * wN i ^ (-(r - s)) * wJ p q ^ s := by
    intro Z A' i p q _ hZ hA' m _ hm
    refine (hZ i m).trans ?_
    have hi := wN_pos i
    have h1 : wN (i + m) ^ s ≤ wN i ^ s * wJ p q ^ s := by
      rw [← Real.mul_rpow hi.le (wJ_pos p q).le]
      exact Real.rpow_le_rpow (wN_pos _).le
        ((wN_add_le i m).trans (mul_le_mul_of_nonneg_left hm hi.le)) hs
    have h2 : wN i ^ (-(r - s)) = wN i ^ (-r) * wN i ^ s := by
      rw [← Real.rpow_add hi]; ring_nf
    rw [h2, mul_assoc, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA'
    calc wN i ^ (-r) * wN (i + m) ^ s ≤ wN i ^ (-r) * (wN i ^ s * wJ p q ^ s) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hi _).le
      _ = _ := by ring
  have hpt : ∀ x : Idx, |X x.1.1 x.2.1 * K x.2.1 x.2.2 * Y x.1.2 x.2.2| ≤
      A * B * C * majorant r s l x := by
    rintro ⟨⟨i, j⟩, ⟨p, q⟩⟩
    have hXs := side X A i p q (Or.inl (wN_le_wJ_left p q)) hX hA p (Or.inl rfl)
      (wN_le_wJ_left p q)
    have hYs := side Y B j p q (Or.inl (wN_le_wJ_left p q)) hY hB q (Or.inr rfl)
      (wN_le_wJ_right p q)
    have hJ := wJ_pos p q
    have hk := hK p q
    have hJs : wJ p q ^ s * wJ p q ^ (-l) * wJ p q ^ s = wJ p q ^ (-(l - 2 * s)) := by
      rw [← Real.rpow_add hJ, ← Real.rpow_add hJ]; ring_nf
    simp only [abs_mul, majorant]
    calc |X i p| * |K p q| * |Y j q|
        ≤ (A * wN i ^ (-(r - s)) * wJ p q ^ s) * (C * wJ p q ^ (-l)) *
            (B * wN j ^ (-(r - s)) * wJ p q ^ s) := by
          have := wN_pos i; have := wN_pos j
          gcongr
      _ = A * B * C * (wN i ^ (-(r - s)) * wN j ^ (-(r - s))) *
            (wJ p q ^ s * wJ p q ^ (-l) * wJ p q ^ s) := by ring
      _ = _ := by rw [hJs]; ring
  have hM := (summable_majorant hr hl).mul_left (A * B * C)
  have habs : Summable (fun x : Idx => |X x.1.1 x.2.1 * K x.2.1 x.2.2 * Y x.1.2 x.2.2|) :=
    Summable.of_nonneg_of_le (fun x => abs_nonneg _) hpt hM
  refine ⟨habs.of_abs, habs, ?_⟩
  calc ∑' x : Idx, |X x.1.1 x.2.1 * K x.2.1 x.2.2 * Y x.1.2 x.2.2|
      ≤ ∑' x : Idx, A * B * C * majorant r s l x := habs.tsum_le_tsum hpt hM
    _ = _ := by rw [tsum_mul_left, tsum_majorant hr hl]

/-! ### In the shape of `kbound_qiu` -/

theorem wJ_eq_append (p q : Fin 2 → ℤ) :
    wJ p q = 1 + ∑ i : Fin (2 + 2), |((Fin.append p q i : ℤ) : ℝ)| := by
  unfold wJ
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  ring

/-- **2d-6c with eq. `(kbound)` as `kbound_qiu` states it**: the kernel coefficients
`K₄ n`, `n = (p,q) ∈ ℤ⁴`, obey `‖K₄ n‖ ≤ C₄ / (1+∑_{i<4}|n_i|)^l`. The total is linear in `C₄`,
so the Gaussian factor `R⁻¹ exp(-(log R - |Im z|)²/(8σ²))` carried by `kbound_qiu`'s constant
passes through unchanged. -/
theorem fourSum_le_of_kbound {F : Type*} [SeminormedAddCommGroup F]
    {X Y : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ} {K₄ : (Fin 4 → ℤ) → F} {A B C₄ r s : ℝ} {l : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C₄) (hs : 0 ≤ s) (hr : s + 2 < r)
    (hl : 2 * s + 4 < l)
    (hX : ∀ i p, |X i p| ≤ A * wN i ^ (-r) * wN (i + p) ^ s)
    (hY : ∀ j q, |Y j q| ≤ B * wN j ^ (-r) * wN (j + q) ^ s)
    (hK : ∀ n : Fin 4 → ℤ, ‖K₄ n‖ ≤ C₄ / (1 + ∑ i, |(n i : ℝ)|) ^ l) :
    Summable (fun x : Idx =>
      |X x.1.1 x.2.1 * ‖K₄ (Fin.append x.2.1 x.2.2)‖ * Y x.1.2 x.2.2|) ∧
    ∑' x : Idx, |X x.1.1 x.2.1 * ‖K₄ (Fin.append x.2.1 x.2.2)‖ * Y x.1.2 x.2.2| ≤
      A * B * C₄ * ((∑' m : Fin 2 → ℤ, wN m ^ (-(r - s))) ^ 2 *
        ∑' x : (Fin 2 → ℤ) × (Fin 2 → ℤ), wJ x.1 x.2 ^ (-(l - 2 * s))) := by
  have hK' : ∀ p q, |‖K₄ (Fin.append p q)‖| ≤ C₄ * wJ p q ^ (-(l : ℝ)) := by
    intro p q
    rw [abs_norm, Real.rpow_neg (wJ_pos p q).le, Real.rpow_natCast, ← div_eq_mul_inv,
      wJ_eq_append]
    exact hK _
  obtain ⟨-, h1, h2⟩ := fourSum_le (K := fun p q => ‖K₄ (Fin.append p q)‖) hA hB hC hs hr hl
    hX hY hK'
  exact ⟨h1, h2⟩

/-! ### Summable outer weights (Qiu's `s = 0` case) -/

/-- The majorant `w(i) w(j) wJ(p,q)^{-l}` for a weight `w` on the outer indices. -/
noncomputable def majorantW (w : (Fin 2 → ℤ) → ℝ) (l : ℝ) (x : Idx) : ℝ :=
  (w x.1.1 * w x.1.2) * wJ x.2.1 x.2.2 ^ (-l)

theorem summable_majorantW {w : (Fin 2 → ℤ) → ℝ} (hw0 : ∀ m, 0 ≤ w m) (hw : Summable w) {l : ℝ}
    (hl : 4 < l) : Summable (majorantW w l) :=
  (hw.mul_of_nonneg hw hw0 hw0).mul_of_nonneg (summable_wJ_rpow hl)
    (fun _ => mul_nonneg (hw0 _) (hw0 _)) (fun _ => (Real.rpow_pos_of_pos (wJ_pos _ _) _).le)

theorem tsum_majorantW {w : (Fin 2 → ℤ) → ℝ} (hw0 : ∀ m, 0 ≤ w m) (hw : Summable w) {l : ℝ}
    (hl : 4 < l) :
    ∑' x, majorantW w l x =
      (∑' m : Fin 2 → ℤ, w m) ^ 2 * ∑' x : (Fin 2 → ℤ) × (Fin 2 → ℤ), wJ x.1 x.2 ^ (-l) := by
  have hnN : Summable fun m : Fin 2 → ℤ => ‖w m‖ :=
    hw.congr fun m => (Real.norm_of_nonneg (hw0 m)).symm
  have hnJ : Summable fun x : (Fin 2 → ℤ) × (Fin 2 → ℤ) => ‖wJ x.1 x.2 ^ (-l)‖ :=
    (summable_wJ_rpow hl).norm
  have hNN : Summable fun y : (Fin 2 → ℤ) × (Fin 2 → ℤ) => ‖w y.1 * w y.2‖ := hnN.mul_norm hnN
  unfold majorantW
  rw [← tsum_mul_tsum_of_summable_norm hNN hnJ, ← tsum_mul_tsum_of_summable_norm hnN hnN, sq]

/-- **The four-index sum with summable outer weights** (Qiu `sec:two` with `s = 0`, the shape
`lem:cost` gives): if `|X i p| ≤ A w(i)`, `|Y j q| ≤ B w(j)` with `w ≥ 0` summable on `ℤ²` and
`|K p q| ≤ C wJ(p,q)^{-l}` with `l > 4`, then `(i,j,p,q) ↦ X i p · K p q · Y j q` is absolutely
summable with `∑ |X K Y| ≤ A B C (∑ w)² ∑ wJ^{-l}`. No polynomial decay of `w` in `|i|₁` is
needed: the inner indices `p, q` are summed against the kernel alone. -/
theorem fourSum_le_of_weights {X Y K : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ}
    {w : (Fin 2 → ℤ) → ℝ} (hw0 : ∀ m, 0 ≤ w m) (hw : Summable w) {A B C l : ℝ}
    (hA : 0 ≤ A) (_hB : 0 ≤ B) (hC : 0 ≤ C) (hl : 4 < l)
    (hX : ∀ i p, |X i p| ≤ A * w i) (hY : ∀ j q, |Y j q| ≤ B * w j)
    (hK : ∀ p q, |K p q| ≤ C * wJ p q ^ (-l)) :
    Summable (fun x : Idx => X x.1.1 x.2.1 * K x.2.1 x.2.2 * Y x.1.2 x.2.2) ∧
    Summable (fun x : Idx => |X x.1.1 x.2.1 * K x.2.1 x.2.2 * Y x.1.2 x.2.2|) ∧
    ∑' x : Idx, |X x.1.1 x.2.1 * K x.2.1 x.2.2 * Y x.1.2 x.2.2| ≤
      A * B * C * ((∑' m : Fin 2 → ℤ, w m) ^ 2 *
        ∑' x : (Fin 2 → ℤ) × (Fin 2 → ℤ), wJ x.1 x.2 ^ (-l)) := by
  have hpt : ∀ x : Idx, |X x.1.1 x.2.1 * K x.2.1 x.2.2 * Y x.1.2 x.2.2| ≤
      A * B * C * majorantW w l x := by
    rintro ⟨⟨i, j⟩, ⟨p, q⟩⟩
    have hJ := (Real.rpow_pos_of_pos (wJ_pos p q) (-l)).le
    have := hw0 i; have := hw0 j
    simp only [abs_mul, majorantW]
    calc |X i p| * |K p q| * |Y j q| ≤ (A * w i) * (C * wJ p q ^ (-l)) * (B * w j) := by
          gcongr
          · exact hX i p
          · exact hK p q
          · exact hY j q
      _ = _ := by ring
  have hM := (summable_majorantW hw0 hw hl).mul_left (A * B * C)
  have habs : Summable (fun x : Idx => |X x.1.1 x.2.1 * K x.2.1 x.2.2 * Y x.1.2 x.2.2|) :=
    Summable.of_nonneg_of_le (fun x => abs_nonneg _) hpt hM
  refine ⟨habs.of_abs, habs, ?_⟩
  calc ∑' x : Idx, |X x.1.1 x.2.1 * K x.2.1 x.2.2 * Y x.1.2 x.2.2|
      ≤ ∑' x : Idx, A * B * C * majorantW w l x := habs.tsum_le_tsum hpt hM
    _ = _ := by rw [tsum_mul_left, tsum_majorantW hw0 hw hl]

/-- `fourSum_le_of_weights` with the kernel bound in the shape of `kbound_qiu`. -/
theorem fourSum_le_of_weights_kbound {F : Type*} [SeminormedAddCommGroup F]
    {X Y : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ} {K₄ : (Fin 4 → ℤ) → F} {w : (Fin 2 → ℤ) → ℝ}
    (hw0 : ∀ m, 0 ≤ w m) (hw : Summable w) {A B C₄ : ℝ} {l : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C₄) (hl : 4 < l)
    (hX : ∀ i p, |X i p| ≤ A * w i) (hY : ∀ j q, |Y j q| ≤ B * w j)
    (hK : ∀ n : Fin 4 → ℤ, ‖K₄ n‖ ≤ C₄ / (1 + ∑ i, |(n i : ℝ)|) ^ l) :
    Summable (fun x : Idx =>
      |X x.1.1 x.2.1 * ‖K₄ (Fin.append x.2.1 x.2.2)‖ * Y x.1.2 x.2.2|) ∧
    ∑' x : Idx, |X x.1.1 x.2.1 * ‖K₄ (Fin.append x.2.1 x.2.2)‖ * Y x.1.2 x.2.2| ≤
      A * B * C₄ * ((∑' m : Fin 2 → ℤ, w m) ^ 2 *
        ∑' x : (Fin 2 → ℤ) × (Fin 2 → ℤ), wJ x.1 x.2 ^ (-(l : ℝ))) := by
  have hK' : ∀ p q, |‖K₄ (Fin.append p q)‖| ≤ C₄ * wJ p q ^ (-(l : ℝ)) := by
    intro p q
    rw [abs_norm, Real.rpow_neg (wJ_pos p q).le, Real.rpow_natCast, ← div_eq_mul_inv,
      wJ_eq_append]
    exact hK _
  obtain ⟨-, h1, h2⟩ := fourSum_le_of_weights (K := fun p q => ‖K₄ (Fin.append p q)‖) hw0 hw
    hA hB hC (by exact_mod_cast hl) hX hY hK'
  exact ⟨h1, h2⟩

end StatMech.Ising.Scaling.KernelSum
