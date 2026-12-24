/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CutoffBinomial

/-!
# Discrete Cutoffs and the Product-Cutoff Expansion

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:raw` (piece 3e-4a-i, the cutoff calculus): the lattice cutoffs `ψ_q` "as in
`sec:regularity`" and the expansion of `(R_w - 1)^j` of a product cutoff into product functions
"whose products of supremum norms sum to at most `(Cq/n)^j`".

## 1-D cutoffs

For `L = ⌊n/q⌋` let `A_L f(z) = (2L+1)⁻¹ Σ_{|k| ≤ L} f(z + k)` (the uniform average) and put
`ψ_{q,r,n} = A_L^q 1_{[-(r+qL), r+qL]}`. Then (`cutoff_*`)
* `0 ≤ ψ ≤ 1`, `ψ = 1` on `|z| ≤ r`, `ψ = 0` on `|z| > r + 2n` (so the support constant is `c = 2`);
* for `m ≤ q`, `|Δ^m ψ(z)| ≤ (2q/n)^m` and `|∇^m ψ(z)| ≤ (2q/n)^m`, with
  `Δ f(z) = f(z+1) - f(z)`, `∇ f(z) = f(z-1) - f(z)` (so the explicit constant is `C = 2`).
The proof: `Δ` commutes with `A_L`, `Δ A_L f(z) = (f(z+L+1) - f(z-L))/(2L+1)` (telescoping) has
sup norm `≤ 2‖f‖∞/(2L+1) ≤ 2q‖f‖∞/n`, and `A_L` does not increase the sup norm.

## Product cutoffs

`prodCut φ : (Fin D → ℤ) →₀ ℂ`, `prodCut φ Z = ∏_a φ_a(Z_a)`. For `W ⊆ Fin D` and its indicator
vector `w = wvec W ∈ {0,1}^D`, with `R_w = CutoffBinomial.shiftPsi w` and `∇ = bdiff`
(`(∇φ)(z) = φ(z-1) - φ(z)`, so `R_{e_a} = 1 + ∇_a`):
* `shiftPsi_sub_one_prodCut`: `(R_w - 1) ∏ φ_a = Σ_{∅ ≠ T ⊆ W} ∏_a (∇^{[a∈T]} φ_a)`;
* `shiftPsi_sub_one_pow_prodCut`: `(R_w - 1)^j ∏ φ_a = Σ_{m ∈ expIdx W j} ∏_a ∇^{m_a} φ_a`, where
  `expIdx W j` is a multiset of exponent vectors with `card = (2^{#W} - 1)^j ≤ (2^D)^j`
  (`card_expIdx_le`) and, for each `m`, `m_a ≤ j`, `j ≤ Σ_a m_a ≤ #W · j`, `m_a = 0` off `W`
  (`mem_expIdx`);
* `norm_expansion_term_le`: for the 1-D cutoffs `φ_a = ψ_{q, r_a, n}` and `j ≤ q`, every term has
  `‖∏_a ∇^{m_a} φ_a(Z_a)‖ ≤ ∏_a (2q/n)^{m_a} ≤ (2q/n)^j · max(1, 2q/n)^{(D-1) j}`;
* `cutoff_expansion`: the bundled statement.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.CutoffCalculus

open Finset

/-! ## Operators on `ℤ → ℝ` -/

/-- The translation `(τ_h f)(z) = f(z + h)`. -/
noncomputable def tr (h : ℤ) : Module.End ℝ (ℤ → ℝ) := LinearMap.funLeft ℝ ℝ (· + h)

@[simp] theorem tr_apply (h : ℤ) (f : ℤ → ℝ) (z : ℤ) : tr h f z = f (z + h) := rfl

theorem tr_mul_tr (a b : ℤ) : tr a * tr b = tr (a + b) := by
  ext f z
  simp only [mul_apply_eq_comp, tr_apply, add_assoc, add_comm a b]

theorem commute_tr (a b : ℤ) : Commute (tr a) (tr b) := by
  rw [Commute, SemiconjBy, tr_mul_tr, tr_mul_tr, add_comm]

/-- The forward difference `Δ f(z) = f(z + 1) - f(z)`. -/
noncomputable def fwd : Module.End ℝ (ℤ → ℝ) := tr 1 - 1

/-- The backward difference `∇ f(z) = f(z - 1) - f(z)`. -/
noncomputable def bwd : Module.End ℝ (ℤ → ℝ) := tr (-1) - 1

theorem fwd_apply (f : ℤ → ℝ) (z : ℤ) : fwd f z = f (z + 1) - f z := rfl

theorem bwd_apply (f : ℤ → ℝ) (z : ℤ) : bwd f z = f (z - 1) - f z := by
  simp [bwd, sub_eq_add_neg]

/-- The uniform average `A_L f(z) = (2L+1)⁻¹ Σ_{i < 2L+1} f(z + i - L)`. -/
noncomputable def avg (L : ℕ) : Module.End ℝ (ℤ → ℝ) :=
  ((2 * L + 1 : ℝ)⁻¹) • ∑ i ∈ range (2 * L + 1), tr ((i : ℤ) - L)

theorem avg_apply (L : ℕ) (f : ℤ → ℝ) (z : ℤ) :
    avg L f z = (2 * L + 1 : ℝ)⁻¹ * ∑ i ∈ range (2 * L + 1), f (z + ((i : ℤ) - L)) := by
  simp [avg, LinearMap.sum_apply]

theorem commute_tr_avg (h : ℤ) (L : ℕ) : Commute (tr h) (avg L) :=
  (Commute.sum_right _ _ _ fun _ _ => commute_tr h _).smul_right _

theorem commute_fwd_avg (L : ℕ) : Commute fwd (avg L) :=
  (commute_tr_avg 1 L).sub_left (Commute.one_left _)

theorem two_mul_add_one_pos (L : ℕ) : (0 : ℝ) < 2 * L + 1 := by positivity

/-- `A_L` does not increase the sup norm. -/
theorem abs_avg_le {L : ℕ} {f : ℤ → ℝ} {B : ℝ} (hf : ∀ z, |f z| ≤ B) (z : ℤ) :
    |avg L f z| ≤ B := by
  have hpos := two_mul_add_one_pos L
  rw [avg_apply, abs_mul, abs_inv, abs_of_pos hpos]
  have hs : |∑ i ∈ range (2 * L + 1), f (z + ((i : ℤ) - L))| ≤ (2 * L + 1 : ℝ) * B := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun i _ => hf _).trans ?_
    simp
  rw [inv_mul_le_iff₀ hpos]
  exact hs

/-- **Telescoping**: `Δ A_L f(z) = (f(z + L + 1) - f(z - L)) / (2L+1)`. -/
theorem fwd_avg_apply (L : ℕ) (f : ℤ → ℝ) (z : ℤ) :
    fwd (avg L f) z = (2 * L + 1 : ℝ)⁻¹ * (f (z + L + 1) - f (z - L)) := by
  rw [fwd_apply, avg_apply, avg_apply, ← mul_sub, ← sum_sub_distrib]
  have h : ∀ i : ℕ, f (z + 1 + ((i : ℤ) - L)) = f (z + (((i + 1 : ℕ) : ℤ) - L)) := by
    intro i; congr 1; push_cast; ring
  simp_rw [h]
  rw [sum_range_sub (fun i : ℕ => f (z + ((i : ℤ) - L)))]
  congr 2
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- `‖Δ A_L f‖∞ ≤ 2 ‖f‖∞ / (2L+1)`. -/
theorem abs_fwd_avg_le {L : ℕ} {f : ℤ → ℝ} {B : ℝ} (hf : ∀ z, |f z| ≤ B) (z : ℤ) :
    |fwd (avg L f) z| ≤ 2 / (2 * L + 1) * B := by
  have hpos := two_mul_add_one_pos L
  rw [fwd_avg_apply, abs_mul, abs_inv, abs_of_pos hpos]
  have : |f (z + L + 1) - f (z - L)| ≤ 2 * B := by
    have h1 := hf (z + L + 1); have h2 := hf (z - L)
    calc |f (z + L + 1) - f (z - L)| ≤ |f (z + L + 1)| + |f (z - L)| := abs_sub _ _
      _ ≤ 2 * B := by linarith
  calc (2 * L + 1 : ℝ)⁻¹ * |f (z + L + 1) - f (z - L)| ≤ (2 * L + 1 : ℝ)⁻¹ * (2 * B) :=
        mul_le_mul_of_nonneg_left this (inv_nonneg.2 hpos.le)
    _ = 2 / (2 * L + 1) * B := by ring

/-- Iterated: `‖(Δ A_L)^m f‖∞ ≤ (2/(2L+1))^m ‖f‖∞`. -/
theorem abs_fwd_avg_pow_le {L : ℕ} (m : ℕ) {f : ℤ → ℝ} {B : ℝ} (hf : ∀ z, |f z| ≤ B) (z : ℤ) :
    |((fwd * avg L) ^ m) f z| ≤ (2 / (2 * L + 1)) ^ m * B := by
  induction m generalizing z with
  | zero => simpa using hf z
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    refine (abs_fwd_avg_le (B := (2 / (2 * L + 1)) ^ m * B) ih z).trans_eq ?_
    ring

theorem abs_avg_pow_le {L : ℕ} (k : ℕ) {f : ℤ → ℝ} {B : ℝ} (hf : ∀ z, |f z| ≤ B) (z : ℤ) :
    |((avg L) ^ k) f z| ≤ B := by
  induction k generalizing z with
  | zero => simpa using hf z
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact abs_avg_le ih z

/-- `A_L` preserves `0 ≤ f ≤ 1`. -/
theorem avg_mem_unit {L : ℕ} {f : ℤ → ℝ} (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (z : ℤ) :
    0 ≤ avg L f z ∧ avg L f z ≤ 1 := by
  have hpos := two_mul_add_one_pos L
  rw [avg_apply]
  refine ⟨mul_nonneg (inv_nonneg.2 hpos.le) (sum_nonneg fun i _ => (hf _).1), ?_⟩
  rw [inv_mul_le_iff₀ hpos, mul_one]
  refine (sum_le_sum fun i _ => (hf _).2).trans ?_
  simp

theorem abs_sub_le_of_lt {L i : ℕ} (hi : i < 2 * L + 1) : |((i : ℤ) - L)| ≤ L := by
  rw [abs_le]; constructor <;> omega

/-- `A_L` maps "`= 1` on `|z| ≤ s`" to "`= 1` on `|z| + L ≤ s`". -/
theorem avg_eq_one {L : ℕ} {f : ℤ → ℝ} {s : ℤ} (hf : ∀ z, |z| ≤ s → f z = 1) (z : ℤ)
    (hz : |z| + L ≤ s) : avg L f z = 1 := by
  have hpos := two_mul_add_one_pos L
  rw [avg_apply]
  have : ∀ i ∈ range (2 * L + 1), f (z + ((i : ℤ) - L)) = 1 := by
    intro i hi
    refine hf _ ((abs_add_le _ _).trans ?_)
    have := abs_sub_le_of_lt (mem_range.1 hi)
    linarith
  rw [sum_congr rfl this]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  exact inv_mul_cancel₀ hpos.ne'

/-- `A_L` maps "`= 0` on `|z| > s`" to "`= 0` on `|z| > s + L`". -/
theorem avg_eq_zero {L : ℕ} {f : ℤ → ℝ} {s : ℤ} (hf : ∀ z, s < |z| → f z = 0) (z : ℤ)
    (hz : s + L < |z|) : avg L f z = 0 := by
  rw [avg_apply]
  have : ∀ i ∈ range (2 * L + 1), f (z + ((i : ℤ) - L)) = 0 := by
    intro i hi
    refine hf _ ?_
    have h1 := abs_sub_le_of_lt (mem_range.1 hi)
    have h2 : |z| ≤ |z + ((i : ℤ) - L)| + |((i : ℤ) - L)| := by
      have := abs_sub (z + ((i : ℤ) - L)) ((i : ℤ) - L)
      rwa [add_sub_cancel_right] at this
    linarith
  rw [sum_congr rfl this, sum_const_zero, mul_zero]

/-! ## The 1-D cutoff `ψ_{q,r,n}` -/

/-- The averaging length `L = ⌊n/q⌋`. -/
def cutLen (q n : ℕ) : ℕ := n / q

/-- The starting indicator `1_{[-(r + qL), r + qL]}`. -/
noncomputable def cutInd (q r n : ℕ) : ℤ → ℝ :=
  fun z => if |z| ≤ (r : ℤ) + q * cutLen q n then 1 else 0

/-- **The discrete cutoff** `ψ_{q,r,n} = A_L^q 1_{[-(r+qL), r+qL]}`, `L = ⌊n/q⌋`. -/
noncomputable def cutoff (q r n : ℕ) : ℤ → ℝ := ((avg (cutLen q n)) ^ q) (cutInd q r n)

theorem cutoff_mem_unit (q r n : ℕ) (z : ℤ) : 0 ≤ cutoff q r n z ∧ cutoff q r n z ≤ 1 := by
  have base : ∀ z, 0 ≤ cutInd q r n z ∧ cutInd q r n z ≤ 1 := by
    intro z; unfold cutInd; split_ifs <;> norm_num
  have key : ∀ k : ℕ, ∀ z, 0 ≤ ((avg (cutLen q n)) ^ k) (cutInd q r n) z ∧
      ((avg (cutLen q n)) ^ k) (cutInd q r n) z ≤ 1 := by
    intro k
    induction k with
    | zero => simpa using base
    | succ k ih =>
      intro z
      rw [pow_succ', mul_apply_eq_comp]
      exact avg_mem_unit ih z
  exact key q z

/-- `ψ_{q,r,n} = 1` on `|z| ≤ r`. -/
theorem cutoff_eq_one (q r n : ℕ) (z : ℤ) (hz : |z| ≤ r) : cutoff q r n z = 1 := by
  set L := cutLen q n
  have key : ∀ k : ℕ, ∀ z : ℤ, |z| + k * L ≤ (r : ℤ) + q * L →
      ((avg L) ^ k) (cutInd q r n) z = 1 := by
    intro k
    induction k with
    | zero =>
      intro z hz
      simp only [pow_zero, one_apply_eq_self, cutInd]
      split_ifs with h
      · rfl
      · exfalso; push_cast at hz; exact h (by linarith)
    | succ k ih =>
      intro z hz
      rw [pow_succ', mul_apply_eq_comp]
      refine avg_eq_one (s := (r : ℤ) + q * L - k * L) (fun y hy => ih y (by linarith)) z ?_
      push_cast at hz; linarith
  exact key q z (by linarith)

/-- `ψ_{q,r,n} = 0` on `|z| > r + 2n` (support constant `c = 2`). -/
theorem cutoff_eq_zero (q r n : ℕ) (z : ℤ) (hz : (r : ℤ) + 2 * n < |z|) : cutoff q r n z = 0 := by
  set L := cutLen q n
  have hqL : ((q * L : ℕ) : ℤ) ≤ n := by exact_mod_cast Nat.mul_div_le n q
  have key : ∀ k : ℕ, ∀ z : ℤ, (r : ℤ) + q * L + k * L < |z| →
      ((avg L) ^ k) (cutInd q r n) z = 0 := by
    intro k
    induction k with
    | zero =>
      intro z hz
      simp only [pow_zero, one_apply_eq_self, cutInd]
      split_ifs with h
      · exfalso; push_cast at hz; linarith
      · rfl
    | succ k ih =>
      intro z hz
      rw [pow_succ', mul_apply_eq_comp]
      refine avg_eq_zero (s := (r : ℤ) + q * L + k * L) (fun y hy => ih y hy) z ?_
      push_cast at hz; linarith
  refine key q z ?_
  push_cast at hqL; linarith

/-- The averaging step against `q/n`: `2/(2L+1) ≤ 2q/n` for `L = ⌊n/q⌋`, `q, n ≥ 1`. -/
theorem two_div_le (q n : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    2 / (2 * (cutLen q n : ℝ) + 1) ≤ 2 * q / n := by
  have hlt : n < q * (n / q + 1) := by
    have := Nat.lt_mul_div_succ n (show 0 < q by omega)
    simpa [Nat.mul_add, mul_comm] using this
  have hle : (n : ℝ) ≤ q * (2 * (cutLen q n : ℝ) + 1) := by
    have : q * (n / q + 1) ≤ q * (2 * (n / q) + 1) := Nat.mul_le_mul_left _ (by omega)
    have : n ≤ q * (2 * (n / q) + 1) := by omega
    exact_mod_cast this
  have hpos := two_mul_add_one_pos (cutLen q n)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ hpos hnpos]
  nlinarith

/-- **Difference bound** `|Δ^m ψ_{q,r,n}(z)| ≤ (2q/n)^m` for `m ≤ q`. -/
theorem abs_fwd_pow_cutoff_le (q r n : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) {m : ℕ} (hm : m ≤ q)
    (z : ℤ) : |((fwd ^ m) (cutoff q r n)) z| ≤ (2 * q / n) ^ m := by
  set L := cutLen q n
  have hop : fwd ^ m * avg L ^ q = (fwd * avg L) ^ m * avg L ^ (q - m) := by
    rw [(commute_fwd_avg L).mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hm]
  have hbase : ∀ y, |((avg L) ^ (q - m)) (cutInd q r n) y| ≤ 1 := by
    intro y
    refine abs_avg_pow_le _ (fun x => ?_) y
    unfold cutInd; split_ifs <;> norm_num
  have h1 : ((fwd ^ m) (cutoff q r n)) z =
      ((fwd * avg L) ^ m) (((avg L) ^ (q - m)) (cutInd q r n)) z := by
    rw [cutoff, ← mul_apply_eq_comp, hop, mul_apply_eq_comp]
  rw [h1]
  refine (abs_fwd_avg_pow_le m hbase z).trans ?_
  rw [mul_one]
  exact pow_le_pow_left₀ (by positivity) (two_div_le q n hq hn) m

/-- `∇^m f(z) = (-1)^m Δ^m f(z - m)`. -/
theorem bwd_pow_apply (m : ℕ) (f : ℤ → ℝ) (z : ℤ) :
    ((bwd ^ m) f) z = (-1) ^ m * ((fwd ^ m) f) (z - m) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' bwd, mul_apply_eq_comp, bwd_apply, ih, ih, pow_succ' fwd, mul_apply_eq_comp,
      fwd_apply]
    have e1 : z - 1 - (m : ℤ) = z - ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have e2 : z - (m : ℤ) = z - ((m + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [e1, e2]
    ring

/-- **Difference bound** `|∇^m ψ_{q,r,n}(z)| ≤ (2q/n)^m` for `m ≤ q`. -/
theorem abs_bwd_pow_cutoff_le (q r n : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) {m : ℕ} (hm : m ≤ q)
    (z : ℤ) : |((bwd ^ m) (cutoff q r n)) z| ≤ (2 * q / n) ^ m := by
  rw [bwd_pow_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_fwd_pow_cutoff_le q r n hq hn hm _

/-- **Qiu `sec:raw`, the 1-D cutoffs** (piece 3e-4a-i (1)): for `1 ≤ q, n` there is a cutoff
`ψ : ℤ → ℝ` with `0 ≤ ψ ≤ 1`, `ψ = 1` on `|z| ≤ r`, `ψ = 0` on `|z| > r + 2n`, and
`|Δ^m ψ| ≤ (2q/n)^m` for all `m ≤ q`. -/
theorem exists_cutoff (q r n : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    ∃ ψ : ℤ → ℝ, (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧ (∀ z : ℤ, |z| ≤ (r : ℤ) → ψ z = 1) ∧
      (∀ z : ℤ, (r : ℤ) + 2 * n < |z| → ψ z = 0) ∧
      ∀ m ≤ q, ∀ z, |((fwd ^ m) ψ) z| ≤ (2 * q / n) ^ m :=
  ⟨cutoff q r n, cutoff_mem_unit q r n, cutoff_eq_one q r n, cutoff_eq_zero q r n,
    fun _ hm => abs_fwd_pow_cutoff_le q r n hq hn hm⟩

/-! ## Finitely supported (complex) versions -/

theorem support_cutoff_subset (q r n : ℕ) :
    Function.support (fun z => (cutoff q r n z : ℂ)) ⊆
      ↑(Icc (-((r : ℤ) + 2 * n)) ((r : ℤ) + 2 * n)) := by
  intro z hz
  rw [Function.mem_support] at hz
  rw [coe_Icc, Set.mem_Icc, ← abs_le]
  by_contra h
  exact hz (by rw [cutoff_eq_zero q r n z (lt_of_not_ge h), Complex.ofReal_zero])

/-- `ψ_{q,r,n}` as a finitely supported complex function. -/
noncomputable def cutoffFs (q r n : ℕ) : ℤ →₀ ℂ :=
  Finsupp.ofSupportFinite (fun z => (cutoff q r n z : ℂ))
    ((Icc _ _).finite_toSet.subset (support_cutoff_subset q r n))

theorem cutoffFs_apply (q r n : ℕ) (z : ℤ) : cutoffFs q r n z = cutoff q r n z := rfl

/-- The backward difference on `ℤ →₀ ℂ`, `(∇φ)(z) = φ(z - 1) - φ(z)`. -/
noncomputable def bdiff : Module.End ℂ (ℤ →₀ ℂ) := Finsupp.lmapDomain ℂ ℂ (· + 1) - 1

theorem bdiff_apply (φ : ℤ →₀ ℂ) (z : ℤ) : bdiff φ z = φ (z - 1) - φ z := by
  have := Finsupp.mapDomain_apply_of_injective (add_left_injective (1 : ℤ)) φ (z - 1)
  simp only [sub_add_cancel] at this
  simp [bdiff, Finsupp.lmapDomain_apply, this]

theorem bdiff_pow_apply_of_eq (m : ℕ) :
    ∀ (φ : ℤ →₀ ℂ) (g : ℤ → ℝ), (∀ z, φ z = g z) →
      ∀ z, ((bdiff ^ m) φ) z = ((bwd ^ m) g z : ℂ) := by
  induction m with
  | zero => intro φ g h z; simpa using h z
  | succ m ih =>
    intro φ g h z
    rw [pow_succ, mul_apply_eq_comp, pow_succ, mul_apply_eq_comp]
    refine ih _ _ (fun y => ?_) z
    rw [bdiff_apply, bwd_apply, h, h, Complex.ofReal_sub]

theorem norm_bdiff_pow_cutoffFs_le (q r n : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) {m : ℕ} (hm : m ≤ q)
    (z : ℤ) : ‖((bdiff ^ m) (cutoffFs q r n)) z‖ ≤ (2 * q / n) ^ m := by
  rw [bdiff_pow_apply_of_eq m _ (cutoff q r n) (cutoffFs_apply q r n), Complex.norm_real,
    Real.norm_eq_abs]
  exact abs_bwd_pow_cutoff_le q r n hq hn hm z

/-! ## Product cutoffs and the expansion of `(R_w - 1)^j` -/

variable {D : ℕ}

/-- The product function `Z ↦ ∏_a φ_a(Z_a)` on `ℤ^D`. -/
noncomputable def prodCut (φ : Fin D → ℤ →₀ ℂ) : (Fin D → ℤ) →₀ ℂ :=
  Finsupp.ofSupportFinite (fun Z => ∏ a, φ a (Z a)) (by
    refine (Fintype.piFinset fun a => (φ a).support).finite_toSet.subset ?_
    intro Z hZ
    rw [Function.mem_support] at hZ
    rw [mem_coe, Fintype.mem_piFinset]
    intro a
    rw [Finsupp.mem_support_iff]
    intro h
    exact hZ (prod_eq_zero (mem_univ a) h))

theorem prodCut_apply (φ : Fin D → ℤ →₀ ℂ) (Z : Fin D → ℤ) : prodCut φ Z = ∏ a, φ a (Z a) := rfl

/-- The indicator vector `w = 1_W ∈ {0,1}^D` of `W ⊆ Fin D`. -/
def wvec (W : Finset (Fin D)) : Fin D → ℤ := fun a => if a ∈ W then 1 else 0

/-- Every `{0,1}`-vector is some `wvec W`. -/
theorem eq_wvec_of_zero_one {w : Fin D → ℤ} (hw : ∀ a, w a = 0 ∨ w a = 1) :
    w = wvec (univ.filter fun a => w a = 1) := by
  funext a
  simp only [wvec, mem_filter, mem_univ, true_and]
  rcases hw a with h | h <;> simp [h]

/-- The nonempty subsets of `W`. -/
def nonemptySubsets (W : Finset (Fin D)) : Finset (Finset (Fin D)) := W.powerset.erase ∅

theorem card_nonemptySubsets (W : Finset (Fin D)) :
    #(nonemptySubsets W) = 2 ^ #W - 1 := by
  rw [nonemptySubsets, card_erase_of_mem (empty_mem_powerset W), card_powerset]

/-- The algebraic core: `∏_a (if a ∈ W then d_a + p_a else p_a) =
Σ_{T ⊆ W} ∏_a (if a ∈ T then d_a else p_a)`. -/
theorem prod_ite_add_eq_sum (W : Finset (Fin D)) (d p : Fin D → ℂ) :
    ∏ a, (if a ∈ W then d a + p a else p a) =
      ∑ T ∈ W.powerset, ∏ a, (if a ∈ T then d a else p a) := by
  have h1 : ∏ a, (if a ∈ W then d a + p a else p a) =
      ∏ a, ((if a ∈ W then d a else 0) + p a) := by
    refine prod_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [h1, prod_add, ← sum_subset (powerset_mono.2 (subset_univ W)) (fun T _ hT => ?_)]
  · refine sum_congr rfl fun T hT => ?_
    have hTW := mem_powerset.1 hT
    have : ∏ a, (if a ∈ T then d a else p a) = ∏ a, (T.piecewise d p) a := rfl
    rw [this, prod_piecewise, univ_inter]
    congr 1
    refine prod_congr rfl fun a ha => ?_
    simp [hTW ha]
  · rw [mem_powerset, not_subset] at hT
    obtain ⟨a, haT, haW⟩ := hT
    rw [prod_eq_zero haT (by simp [haW]), zero_mul]

/-- **One step**: `(R_w - 1) ∏_a φ_a = Σ_{∅ ≠ T ⊆ W} ∏_a ∇^{[a ∈ T]} φ_a`, `w = 1_W`. -/
theorem shiftPsi_sub_one_prodCut (W : Finset (Fin D)) (φ : Fin D → ℤ →₀ ℂ) :
    (CutoffBinomial.shiftPsi (wvec W) - 1) (prodCut φ) =
      ∑ T ∈ nonemptySubsets W, prodCut fun a => if a ∈ T then bdiff (φ a) else φ a := by
  ext Z
  rw [LinearMap.sub_apply, one_apply_eq_self, Finsupp.sub_apply, CutoffBinomial.shiftPsi_apply,
    Finsupp.finsetSum_apply, prodCut_apply, prodCut_apply]
  have h1 : ∏ a, φ a ((Z - wvec W) a) =
      ∏ a, (if a ∈ W then (φ a (Z a - 1) - φ a (Z a)) + φ a (Z a) else φ a (Z a)) := by
    refine prod_congr rfl fun a _ => ?_
    simp only [Pi.sub_apply, wvec]
    split_ifs <;> simp
  rw [h1, prod_ite_add_eq_sum, nonemptySubsets, sum_erase_eq_sub (empty_mem_powerset W)]
  simp only [notMem_empty, ite_false]
  congr 1
  refine sum_congr rfl fun T _ => ?_
  rw [prodCut_apply]
  refine prod_congr rfl fun a _ => ?_
  split_ifs <;> simp [bdiff_apply]

/-- The indicator `1_T : Fin D → ℕ`. -/
def ind (T : Finset (Fin D)) : Fin D → ℕ := fun a => if a ∈ T then 1 else 0

/-- The exponent vectors of `(R_w - 1)^j ∏ φ_a`: `m = Σ_{i < j} 1_{T_i}` over sequences of
nonempty `T_i ⊆ W`, with multiplicity. -/
noncomputable def expIdx (W : Finset (Fin D)) : ℕ → Multiset (Fin D → ℕ)
  | 0 => {0}
  | j + 1 => (expIdx W j).bind fun m => (nonemptySubsets W).val.map fun T => m + ind T

/-- **The `j`-fold expansion**: `(R_w - 1)^j ∏_a φ_a = Σ_{m ∈ expIdx W j} ∏_a ∇^{m_a} φ_a`. -/
theorem shiftPsi_sub_one_pow_prodCut (W : Finset (Fin D)) (φ : Fin D → ℤ →₀ ℂ) (j : ℕ) :
    ((CutoffBinomial.shiftPsi (wvec W) - 1) ^ j) (prodCut φ) =
      ((expIdx W j).map fun m => prodCut fun a => (bdiff ^ m a) (φ a)).sum := by
  induction j with
  | zero => simp [expIdx]
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_multiset_sum, Multiset.map_map, expIdx,
      Multiset.map_bind, Multiset.sum_bind]
    congr 1
    refine Multiset.map_congr rfl fun m _ => ?_
    simp only [Function.comp_apply]
    rw [shiftPsi_sub_one_prodCut, sum_eq_multiset_sum, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun T _ => ?_
    simp only [Function.comp_apply]
    congr 1
    funext a
    simp only [Pi.add_apply, ind]
    split_ifs
    · rw [pow_succ', mul_apply_eq_comp]
    · rw [add_zero]

theorem card_expIdx (W : Finset (Fin D)) (j : ℕ) :
    Multiset.card (expIdx W j) = (2 ^ #W - 1) ^ j := by
  induction j with
  | zero => simp [expIdx]
  | succ j ih =>
    rw [expIdx, Multiset.card_bind]
    simp only [Function.comp_def, Multiset.card_map, card_val, card_nonemptySubsets,
      Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, ih, pow_succ]

/-- **At most `(2^D)^j` terms.** -/
theorem card_expIdx_le (W : Finset (Fin D)) (j : ℕ) :
    Multiset.card (expIdx W j) ≤ (2 ^ D) ^ j := by
  rw [card_expIdx]
  refine Nat.pow_le_pow_left ((Nat.sub_le _ _).trans ?_) j
  exact Nat.pow_le_pow_right (by norm_num) ((card_le_univ W).trans_eq (Fintype.card_fin D))

theorem sum_ind (T : Finset (Fin D)) : ∑ a, ind T a = #T := by
  simp [ind]

/-- **The exponent vectors**: `m_a ≤ j`, `j ≤ Σ_a m_a ≤ #W · j`, `m_a = 0` off `W`. -/
theorem mem_expIdx {W : Finset (Fin D)} {j : ℕ} {m : Fin D → ℕ} (hm : m ∈ expIdx W j) :
    (∀ a, m a ≤ j) ∧ j ≤ ∑ a, m a ∧ ∑ a, m a ≤ #W * j ∧ ∀ a, a ∉ W → m a = 0 := by
  induction j generalizing m with
  | zero =>
    simp only [expIdx, Multiset.mem_singleton] at hm
    subst hm
    simp
  | succ j ih =>
    simp only [expIdx, Multiset.mem_bind, Multiset.mem_map, mem_val] at hm
    obtain ⟨m₀, hm₀, T, hT, rfl⟩ := hm
    obtain ⟨h1, h2, h3, h4⟩ := ih hm₀
    rw [nonemptySubsets, mem_erase, mem_powerset] at hT
    obtain ⟨hne, hTW⟩ := hT
    have hcard : 1 ≤ #T := card_pos.2 (nonempty_iff_ne_empty.2 hne)
    have hcardW : #T ≤ #W := card_le_card hTW
    have hsum : ∑ a, (m₀ + ind T) a = ∑ a, m₀ a + #T := by
      rw [← sum_ind T, ← sum_add_distrib]; rfl
    refine ⟨fun a => ?_, ?_, ?_, fun a ha => ?_⟩
    · have := h1 a; simp only [Pi.add_apply, ind]; split_ifs <;> omega
    · rw [hsum]; omega
    · rw [hsum, Nat.mul_succ]; omega
    · simp only [Pi.add_apply, ind, h4 a ha, zero_add]
      simp [show a ∉ T from fun h => ha (hTW h)]

/-- `x^s ≤ x^j · max(1, x)^{(D-1) j}` for `0 ≤ x` and `j ≤ s ≤ D j`. -/
theorem pow_le_pow_mul_max {x : ℝ} (hx : 0 ≤ x) {j s : ℕ} (hjs : j ≤ s) (hs : s ≤ D * j) :
    x ^ s ≤ x ^ j * (max 1 x) ^ ((D - 1) * j) := by
  rcases le_total x 1 with h | h
  · calc x ^ s ≤ x ^ j := pow_le_pow_of_le_one hx h hjs
      _ = x ^ j * 1 := (mul_one _).symm
      _ ≤ x ^ j * (max 1 x) ^ ((D - 1) * j) :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ (le_max_left _ _)) (pow_nonneg hx _)
  · rw [max_eq_right h, ← pow_add]
    refine pow_le_pow_right₀ h (hs.trans ?_)
    rcases D with _ | D
    · simp
    · simp only [Nat.add_sub_cancel]; nlinarith

/-- **Term bound**: for the 1-D cutoffs `φ_a = ψ_{q, r_a, n}`, `j ≤ q` and `m ∈ expIdx W j`,
`‖∏_a ∇^{m_a} φ_a (Z_a)‖ ≤ ∏_a (2q/n)^{m_a} ≤ (2q/n)^j · max(1, 2q/n)^{(D-1) j}`. -/
theorem norm_expansion_term_le (q n : ℕ) (r : Fin D → ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n)
    {W : Finset (Fin D)} {j : ℕ} (hj : j ≤ q) {m : Fin D → ℕ} (hm : m ∈ expIdx W j)
    (Z : Fin D → ℤ) :
    ‖prodCut (fun a => (bdiff ^ m a) (cutoffFs q (r a) n)) Z‖ ≤
      (2 * q / n) ^ j * (max 1 (2 * q / n : ℝ)) ^ ((D - 1) * j) := by
  obtain ⟨h1, h2, h3, -⟩ := mem_expIdx hm
  have hx : (0 : ℝ) ≤ 2 * q / n := by positivity
  rw [prodCut_apply, norm_prod]
  calc ∏ a, ‖((bdiff ^ m a) (cutoffFs q (r a) n)) (Z a)‖ ≤ ∏ a, (2 * q / n : ℝ) ^ m a :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun a _ => norm_bdiff_pow_cutoffFs_le q (r a) n hq hn ((h1 a).trans hj) (Z a))
    _ = (2 * q / n : ℝ) ^ ∑ a, m a := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := pow_le_pow_mul_max hx h2 (h3.trans (Nat.mul_le_mul_right j
          ((card_le_univ W).trans_eq (Fintype.card_fin D))))

/-- **Qiu `sec:raw`, the product-cutoff expansion** (piece 3e-4a-i (2)): for `w = 1_W ∈ {0,1}^D`,
the product cutoff `∏_a ψ_{q,r_a,n}(Z_a)` and `j ≤ q`, `(R_w - 1)^j ∏_a ψ_a` is a sum of at most
`(2^D)^j` product functions `∏_a ∇^{m_a} ψ_a` with `m_a ≤ j`, each of sup norm (and product of the
factors' sup norms) at most `(2q/n)^j · max(1, 2q/n)^{(D-1)j}`. -/
theorem cutoff_expansion (q n : ℕ) (r : Fin D → ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n)
    (W : Finset (Fin D)) {j : ℕ} (hj : j ≤ q) :
    ∃ s : Multiset (Fin D → ℕ), Multiset.card s ≤ (2 ^ D) ^ j ∧
      ((CutoffBinomial.shiftPsi (wvec W) - 1) ^ j) (prodCut fun a => cutoffFs q (r a) n) =
        (s.map fun m => prodCut fun a => (bdiff ^ m a) (cutoffFs q (r a) n)).sum ∧
      ∀ m ∈ s, (∀ a, m a ≤ j) ∧ (∀ a, a ∉ W → m a = 0) ∧
        (∀ a z, ‖((bdiff ^ m a) (cutoffFs q (r a) n)) z‖ ≤ (2 * q / n) ^ m a) ∧
        ∏ a, (2 * q / n : ℝ) ^ m a ≤ (2 * q / n) ^ j * (max 1 (2 * q / n : ℝ)) ^ ((D - 1) * j) ∧
        ∀ Z, ‖prodCut (fun a => (bdiff ^ m a) (cutoffFs q (r a) n)) Z‖ ≤
          (2 * q / n) ^ j * (max 1 (2 * q / n : ℝ)) ^ ((D - 1) * j) := by
  refine ⟨expIdx W j, card_expIdx_le W j, shiftPsi_sub_one_pow_prodCut W _ j, fun m hm => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := mem_expIdx hm
  refine ⟨h1, h4, fun a z => norm_bdiff_pow_cutoffFs_le q (r a) n hq hn ((h1 a).trans hj) z, ?_,
    norm_expansion_term_le q n r hq hn hj hm⟩
  rw [prod_pow_eq_pow_sum]
  exact pow_le_pow_mul_max (by positivity) h2 (h3.trans (Nat.mul_le_mul_right j
    ((card_le_univ W).trans_eq (Fintype.card_fin D))))

end StatMech.Ising.Scaling.CutoffCalculus
