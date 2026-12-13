/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.TorusStationarity
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Transfer-Matrix Gradient Regularity on the Ising Torus

## i. Overview

Slice the dyadic torus `(ℤ/L)^d`, `L = 2^(K+2)`, along a coordinate `i0`. The nearest-neighbour
Ising weight factorises into the symmetric slice transfer matrix `T = D K D`, where
`K(ω, ω') = exp(-(β/2) Σ_x (ω_x - ω'_x)^2)` and `D = diag exp(-(β/4) V)` with `V` the intra-slice
Dirichlet energy. For `β ≥ 0`, `K` has the character expansion
`Σ_A q^|A| p^(|S|-|A|) χ_A ⊗ χ_A` with `p, q ≥ 0`, so `T` is positive semidefinite.

Every two-point function between the slices `0` and `r` is
`Tr(F T^r G T^(L-r)) / Tr(T^L)`. The spectral theorem gives
`Tr(F T^r G T^(L-r)) = ½ Σ_{α,β} w_r(λ_α, λ_β) F̃_{αβ} G̃_{αβ}` with
`w_r(a, b) = a^(L-r) b^r + a^r b^(L-r)`. On `2r + 1 ≤ L` the weight decreases in `r`, and an
elementary geometric-sum bound gives `w_r - w_{r+1} ≤ (2/r) w_{⌊r/2⌋}`. Off the axis the products
`F̃ G̃` have no sign, so no Fourier transform is used: `2 |uv| ≤ u² + v²` bounds the cross
decrement by the mean of the two diagonal decrements, both of which equal the axis decrement by
translation invariance.

## ii. Main results (`β ≥ 0`, every `d`, every `K`)

* `TorusSlice.torusTransfer_posSemidef`: the slice transfer matrix is PSD.
* `TorusSlice.twoPoint_eq_transferCorr`: the transfer-matrix representation of `G`.
* `isingTorusTwoPoint_axis_sub_le`: `G(r e) - G((r+1) e) ≤ (2/r) G(⌊r/2⌋ e)`
  (`2 ≤ r`, `r + 2 ≤ L`).
* `isingTorusTwoPoint_gradient_le_axis_sub`: `|G(r e + y) - G((r+1) e + y)| ≤ G(r e) - G((r+1) e)`
  for every transverse `y` (`1 ≤ r`, `2r + 1 ≤ L`).
* `isingTorusTwoPoint_gradient_le`: `|G(r e + y) - G((r+1) e + y)| ≤ (2/r) G(⌊r/2⌋ e)`
  (`2 ≤ r`, `2r + 1 ≤ L`).

Here `G(x) = isingTorusTwoPoint β 0 x` and `e = isingTorusCoordinateShift i0 1`.

## iii. Scope

Only the dyadic tori `IsingDyadicTorus d K` of the existing infrared development are covered.
Axis monotonicity alone was already known (`isingTorusTwoPoint_axis_antitone`); the decrement and
gradient bounds are new here.

## iv. References

- M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), 163–235, §5.
- J. Fröhlich, B. Simon, and T. Spencer, *Infrared bounds, phase transitions and
  continuous symmetry breaking*, Comm. Math. Phys. 50 (1976), 79–95.
-/

@[expose] public section

open Finset Matrix

namespace StatMech.Ising.Triviality

namespace TorusTransfer

section

/-! ### Scalar inequalities -/

/-- The symmetric pair weight `a^(N-k) b^k + a^k b^(N-k)`. -/
noncomputable def pairWeight (N k : ℕ) (a b : ℝ) : ℝ :=
  a ^ (N - k) * b ^ k + a ^ k * b ^ (N - k)

theorem pairWeight_comm (N k : ℕ) (a b : ℝ) : pairWeight N k a b = pairWeight N k b a := by
  unfold pairWeight; ring

theorem pairWeight_nonneg (N k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ pairWeight N k a b := by
  unfold pairWeight; positivity

/-- `(j+1)(a-b) b^j ≤ a^(j+1)` for `0 ≤ b ≤ a`. -/
theorem succ_mul_sub_mul_pow_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (j : ℕ) :
    ((j : ℝ) + 1) * ((a - b) * b ^ j) ≤ a ^ (j + 1) := by
  have hgeom := geom_sum₂_mul a b (j + 1)
  have hterm : ∀ i ∈ range (j + 1), b ^ j ≤ a ^ i * b ^ (j + 1 - 1 - i) := by
    intro i hi
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have h1 : b ^ j = b ^ i * b ^ (j + 1 - 1 - i) := by
      rw [← pow_add]; congr 1; omega
    rw [h1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hba i) (pow_nonneg hb _)
  have hsum : ((j : ℝ) + 1) * b ^ j ≤ ∑ i ∈ range (j + 1), a ^ i * b ^ (j + 1 - 1 - i) := by
    have := Finset.card_nsmul_le_sum (range (j + 1)) _ (b ^ j) hterm
    simpa [nsmul_eq_mul] using this
  have hab : 0 ≤ a - b := sub_nonneg.mpr hba
  calc ((j : ℝ) + 1) * ((a - b) * b ^ j) = ((j : ℝ) + 1) * b ^ j * (a - b) := by ring
    _ ≤ (∑ i ∈ range (j + 1), a ^ i * b ^ (j + 1 - 1 - i)) * (a - b) :=
        mul_le_mul_of_nonneg_right hsum hab
    _ = a ^ (j + 1) - b ^ (j + 1) := hgeom
    _ ≤ a ^ (j + 1) := by linarith [pow_nonneg hb (j + 1)]

theorem pairWeight_sub_eq (N k : ℕ) (hk : k + 1 ≤ N) (a b : ℝ) :
    pairWeight N k a b - pairWeight N (k + 1) a b =
      (a - b) * (a ^ (N - k - 1) * b ^ k - a ^ k * b ^ (N - k - 1)) := by
  unfold pairWeight
  obtain ⟨M, hM⟩ : ∃ M, N - k - 1 = M := ⟨_, rfl⟩
  have h1 : N - k = M + 1 := by omega
  have h2 : N - (k + 1) = M := by omega
  rw [h1, h2, Nat.add_sub_cancel]
  ring

/-- Monotonicity in `k` on the first half. -/
theorem pairWeight_succ_le_of_le (N k : ℕ) (hk : 2 * k + 1 ≤ N) {a b : ℝ}
    (hb : 0 ≤ b) (hba : b ≤ a) :
    pairWeight N (k + 1) a b ≤ pairWeight N k a b := by
  have h := pairWeight_sub_eq N k (by omega) a b
  have hsplit : a ^ (N - k - 1) * b ^ k - a ^ k * b ^ (N - k - 1) =
      a ^ k * b ^ k * (a ^ (N - 2 * k - 1) - b ^ (N - 2 * k - 1)) := by
    have e1 : N - k - 1 = k + (N - 2 * k - 1) := by omega
    rw [e1, pow_add, pow_add]; ring
  have hpow : b ^ (N - 2 * k - 1) ≤ a ^ (N - 2 * k - 1) := pow_le_pow_left₀ hb hba _
  have ha : 0 ≤ a := hb.trans hba
  have : 0 ≤ (a - b) * (a ^ (N - k - 1) * b ^ k - a ^ k * b ^ (N - k - 1)) := by
    rw [hsplit]
    apply mul_nonneg (sub_nonneg.mpr hba)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hpow)
  linarith

theorem pairWeight_sub_le_of_le (N k : ℕ) (hk1 : 1 ≤ k) (hk : k + 1 ≤ N) {a b : ℝ}
    (hb : 0 ≤ b) (hba : b ≤ a) :
    pairWeight N k a b - pairWeight N (k + 1) a b ≤
      (2 / (k : ℝ)) * pairWeight N (k / 2) a b := by
  have ha : 0 ≤ a := hb.trans hba
  rw [pairWeight_sub_eq N k hk a b]
  set m := k / 2
  set j := k - m
  have hjm : k = m + j := by omega
  have hNm : N - m = (N - k - 1) + (j + 1) := by omega
  have hkey := succ_mul_sub_mul_pow_le hb hba j
  have hk2 : (k : ℝ) ≤ 2 * ((j : ℝ) + 1) := by
    have : k ≤ 2 * (j + 1) := by omega
    exact_mod_cast this
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  -- drop the negative term
  have hdrop : (a - b) * (a ^ (N - k - 1) * b ^ k - a ^ k * b ^ (N - k - 1)) ≤
      (a - b) * (a ^ (N - k - 1) * b ^ k) := by
    have : 0 ≤ (a - b) * (a ^ k * b ^ (N - k - 1)) :=
      mul_nonneg (sub_nonneg.mpr hba) (by positivity)
    nlinarith
  refine hdrop.trans ?_
  -- k (a-b) b^j ≤ 2 a^(j+1)
  have hcore : (k : ℝ) * ((a - b) * b ^ j) ≤ 2 * a ^ (j + 1) := by
    have h0 : 0 ≤ (a - b) * b ^ j := mul_nonneg (sub_nonneg.mpr hba) (pow_nonneg hb _)
    nlinarith
  have hW : a ^ (N - m) * b ^ m ≤ pairWeight N m a b := by
    unfold pairWeight; nlinarith [pow_nonneg ha m, pow_nonneg hb (N - m)]
  have hmain : (a - b) * (a ^ (N - k - 1) * b ^ k) ≤ (2 / (k : ℝ)) * (a ^ (N - m) * b ^ m) := by
    have hbk : b ^ k = b ^ m * b ^ j := by rw [← pow_add, ← hjm]
    rw [hNm, hbk, pow_add]
    have hA : 0 ≤ a ^ (N - k - 1) * b ^ m := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hkpos]
    nlinarith [mul_le_mul_of_nonneg_left hcore hA]
  exact hmain.trans (mul_le_mul_of_nonneg_left hW (by positivity))


theorem pairWeight_succ_le (N k : ℕ) (hk : 2 * k + 1 ≤ N) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairWeight N (k + 1) a b ≤ pairWeight N k a b := by
  rcases le_total b a with h | h
  · exact pairWeight_succ_le_of_le N k hk hb h
  · rw [pairWeight_comm N (k + 1), pairWeight_comm N k]
    exact pairWeight_succ_le_of_le N k hk ha h

theorem pairWeight_sub_le (N k : ℕ) (hk1 : 1 ≤ k) (hk : k + 1 ≤ N) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairWeight N k a b - pairWeight N (k + 1) a b ≤
      (2 / (k : ℝ)) * pairWeight N (k / 2) a b := by
  rcases le_total b a with h | h
  · exact pairWeight_sub_le_of_le N k hk1 hk hb h
  · rw [pairWeight_comm N (k + 1), pairWeight_comm N k, pairWeight_comm N (k / 2)]
    exact pairWeight_sub_le_of_le N k hk1 hk ha h

/-! ### Spectral representation of transfer-matrix correlations -/

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- `Tr(diag f · T^k · diag g · T^(N-k))`. -/
noncomputable def transferCorr (T : Matrix Ω Ω ℝ) (N k : ℕ) (f g : Ω → ℝ) : ℝ :=
  trace (diagonal f * T ^ k * diagonal g * T ^ (N - k))

theorem transferCorr_eq_sum (T : Matrix Ω Ω ℝ) (N k : ℕ) (f g : Ω → ℝ) :
    transferCorr T N k f g = ∑ x, ∑ y, f x * (T ^ k) x y * g y * (T ^ (N - k)) y x := by
  unfold transferCorr
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_eq',
    ]

/-- Real eigenvector matrix of a symmetric matrix. -/
noncomputable def eigMat {T : Matrix Ω Ω ℝ} (hH : T.IsHermitian) : Matrix Ω Ω ℝ :=
  (hH.eigenvectorUnitary : Matrix Ω Ω ℝ)

theorem pow_eq_eig {T : Matrix Ω Ω ℝ} (hH : T.IsHermitian) (n : ℕ) :
    T ^ n = eigMat hH * diagonal (fun α => hH.eigenvalues α ^ n) * star (eigMat hH) := by
  have hspec : T = eigMat hH * diagonal hH.eigenvalues * star (eigMat hH) := by
    conv_lhs => rw [hH.spectral_theorem]
    simp [eigMat]
  have hU : star (eigMat hH) * eigMat hH = 1 := Unitary.coe_star_mul_self _
  induction n with
  | zero =>
    simp only [pow_zero, diagonal_one, Matrix.mul_one]
    exact (Unitary.coe_mul_star_self _).symm
  | succ n ih =>
    rw [pow_succ, ih]
    refine (congrArg (fun M => eigMat hH * diagonal (fun α => hH.eigenvalues α ^ n) *
      star (eigMat hH) * M) hspec).trans ?_
    have : diagonal (fun α => hH.eigenvalues α ^ (n + 1)) =
        diagonal (fun α => hH.eigenvalues α ^ n) * diagonal hH.eigenvalues := by
      rw [diagonal_mul_diagonal]; congr 1
    rw [this]
    calc eigMat hH * diagonal (fun α => hH.eigenvalues α ^ n) * star (eigMat hH) *
          (eigMat hH * diagonal hH.eigenvalues * star (eigMat hH))
        = eigMat hH * diagonal (fun α => hH.eigenvalues α ^ n) *
            (star (eigMat hH) * eigMat hH) * diagonal hH.eigenvalues * star (eigMat hH) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc (eigMat hH)]

theorem pow_apply_eig {T : Matrix Ω Ω ℝ} (hH : T.IsHermitian) (n : ℕ) (x y : Ω) :
    (T ^ n) x y = ∑ α, hH.eigenvalues α ^ n * eigMat hH x α * eigMat hH y α := by
  rw [pow_eq_eig hH n]
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

/-- Overlap `Σ_x f x v_α(x) v_β(x)` of an observable with two eigenvectors. -/
noncomputable def eigOverlap {T : Matrix Ω Ω ℝ} (hH : T.IsHermitian) (f : Ω → ℝ) (α β : Ω) : ℝ :=
  ∑ x, f x * eigMat hH x α * eigMat hH x β

theorem eigOverlap_comm {T : Matrix Ω Ω ℝ} (hH : T.IsHermitian) (f : Ω → ℝ) (α β : Ω) :
    eigOverlap hH f α β = eigOverlap hH f β α := by
  unfold eigOverlap
  exact Finset.sum_congr rfl fun x _ => by ring

theorem transferCorr_eq_eig {T : Matrix Ω Ω ℝ} (hH : T.IsHermitian) (N k : ℕ) (f g : Ω → ℝ) :
    transferCorr T N k f g = ∑ α, ∑ β, hH.eigenvalues α ^ (N - k) * hH.eigenvalues β ^ k *
      (eigOverlap hH f α β * eigOverlap hH g α β) := by
  rw [transferCorr_eq_sum]
  simp only [pow_apply_eig hH, eigOverlap, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, y]; rw [Finset.sum_comm]
  conv_lhs => enter [2, y, 2, α]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, α]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ring

theorem transferCorr_eq_pairWeight {T : Matrix Ω Ω ℝ} (hH : T.IsHermitian) (N k : ℕ)
    (f g : Ω → ℝ) :
    transferCorr T N k f g = (1 / 2) * ∑ α, ∑ β,
      pairWeight N k (hH.eigenvalues α) (hH.eigenvalues β) *
        (eigOverlap hH f α β * eigOverlap hH g α β) := by
  rw [transferCorr_eq_eig hH]
  set c : Ω → Ω → ℝ := fun α β => hH.eigenvalues α ^ (N - k) * hH.eigenvalues β ^ k *
      (eigOverlap hH f α β * eigOverlap hH g α β) with hc
  have hswap : (∑ α, ∑ β, c α β) = ∑ α, ∑ β, c β α := Finset.sum_comm
  have hsum : ∑ α, ∑ β, pairWeight N k (hH.eigenvalues α) (hH.eigenvalues β) *
        (eigOverlap hH f α β * eigOverlap hH g α β) = ∑ α, ∑ β, (c α β + c β α) := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    simp only [hc, pairWeight, eigOverlap_comm hH f β α, eigOverlap_comm hH g β α]
    ring
  rw [hsum]
  simp only [Finset.sum_add_distrib]
  rw [← hswap]
  ring


theorem transferCorr_sub_eq {T : Matrix Ω Ω ℝ} (hH : T.IsHermitian) (N k : ℕ) (f g : Ω → ℝ) :
    transferCorr T N k f g - transferCorr T N (k + 1) f g = (1 / 2) * ∑ α, ∑ β,
      (pairWeight N k (hH.eigenvalues α) (hH.eigenvalues β) -
        pairWeight N (k + 1) (hH.eigenvalues α) (hH.eigenvalues β)) *
        (eigOverlap hH f α β * eigOverlap hH g α β) := by
  rw [transferCorr_eq_pairWeight hH, transferCorr_eq_pairWeight hH, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun β _ => by ring

/-- Reflection-positive monotonicity: `k ↦ Tr(F T^k F T^(N-k))` decreases on `2k+1 ≤ N`. -/
theorem transferCorr_self_succ_le {T : Matrix Ω Ω ℝ} (hT : T.PosSemidef) {N k : ℕ}
    (hk : 2 * k + 1 ≤ N) (f : Ω → ℝ) :
    transferCorr T N (k + 1) f f ≤ transferCorr T N k f f := by
  have h := transferCorr_sub_eq hT.1 N k f f
  have : 0 ≤ (1 / 2 : ℝ) * ∑ α, ∑ β,
      (pairWeight N k (hT.1.eigenvalues α) (hT.1.eigenvalues β) -
        pairWeight N (k + 1) (hT.1.eigenvalues α) (hT.1.eigenvalues β)) *
        (eigOverlap hT.1 f α β * eigOverlap hT.1 f α β) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => ?_)
    exact mul_nonneg (sub_nonneg.mpr (pairWeight_succ_le N k hk (hT.eigenvalues_nonneg α)
      (hT.eigenvalues_nonneg β))) (mul_self_nonneg _)
  linarith

/-- The `O(1/k)` decrement bound. -/
theorem transferCorr_self_sub_le {T : Matrix Ω Ω ℝ} (hT : T.PosSemidef) {N k : ℕ}
    (hk1 : 1 ≤ k) (hk : k + 1 ≤ N) (f : Ω → ℝ) :
    transferCorr T N k f f - transferCorr T N (k + 1) f f ≤
      (2 / (k : ℝ)) * transferCorr T N (k / 2) f f := by
  rw [transferCorr_sub_eq hT.1, transferCorr_eq_pairWeight hT.1 N (k / 2), ← mul_assoc,
    mul_comm (2 / (k : ℝ)) (1 / 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun β _ => ?_
  rw [← mul_assoc (2 / (k : ℝ))]
  exact mul_le_mul_of_nonneg_right (pairWeight_sub_le N k hk1 hk (hT.eigenvalues_nonneg α)
    (hT.eigenvalues_nonneg β)) (mul_self_nonneg _)

/-- Cross correlations: the decrement of `Tr(F T^k G T^(N-k))` is dominated by the mean of the
two diagonal decrements. -/
theorem transferCorr_sub_abs_le {T : Matrix Ω Ω ℝ} (hT : T.PosSemidef) {N k : ℕ}
    (hk : 2 * k + 1 ≤ N) (f g : Ω → ℝ) :
    |transferCorr T N k f g - transferCorr T N (k + 1) f g| ≤
      ((transferCorr T N k f f - transferCorr T N (k + 1) f f) +
        (transferCorr T N k g g - transferCorr T N (k + 1) g g)) / 2 := by
  rw [transferCorr_sub_eq hT.1, transferCorr_sub_eq hT.1, transferCorr_sub_eq hT.1]
  set D : Ω → Ω → ℝ := fun α β => pairWeight N k (hT.1.eigenvalues α) (hT.1.eigenvalues β) -
    pairWeight N (k + 1) (hT.1.eigenvalues α) (hT.1.eigenvalues β) with hD
  have hDnn : ∀ α β, 0 ≤ D α β := fun α β => sub_nonneg.mpr
    (pairWeight_succ_le N k hk (hT.eigenvalues_nonneg α) (hT.eigenvalues_nonneg β))
  set u := eigOverlap hT.1 f
  set v := eigOverlap hT.1 g
  have hR : ((1 / 2) * ∑ α, ∑ β, D α β * (u α β * u α β) +
      (1 / 2) * ∑ α, ∑ β, D α β * (v α β * v α β)) / 2 =
      (1 / 2) * ∑ α, ∑ β, D α β * ((u α β * u α β + v α β * v α β) / 2) := by
    rw [← mul_add, ← Finset.sum_add_distrib, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun β _ => by ring
  rw [hR, abs_le]
  constructor
  · rw [neg_le, ← mul_neg, ← Finset.sum_neg_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_) (by norm_num)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun β _ => ?_
    have := hDnn α β
    nlinarith [sq_nonneg (u α β + v α β), mul_nonneg this (sq_nonneg (u α β + v α β))]
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ =>
      Finset.sum_le_sum fun β _ => ?_) (by norm_num)
    have := hDnn α β
    nlinarith [sq_nonneg (u α β - v α β), mul_nonneg this (sq_nonneg (u α β - v α β))]

end

section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Ordered product `A 0 * A 1 * ⋯ * A (n-1)`. -/
def chainProd (A : ℕ → Matrix Ω Ω ℝ) : ℕ → Matrix Ω Ω ℝ
  | 0 => 1
  | n + 1 => chainProd A n * A n

/-- Weight of an open path `η 0 → η 1 → ⋯ → η n`. -/
def pathWeight (A : ℕ → Matrix Ω Ω ℝ) (n : ℕ) (η : Fin (n + 1) → Ω) : ℝ :=
  ∏ j : Fin n, A j (η j.castSucc) (η j.succ)

theorem chainProd_apply (A : ℕ → Matrix Ω Ω ℝ) (n : ℕ) (a b : Ω) :
    chainProd A n a b = ∑ η : Fin (n + 1) → Ω,
      if η 0 = a ∧ η (Fin.last n) = b then pathWeight A n η else 0 := by
  induction n generalizing b with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) Ω).symm.sum_comp]
    by_cases h : a = b
    · subst h; simp [chainProd, pathWeight, Fin.last]
    · simp only [chainProd, ne_eq, h, not_false_eq_true, one_apply_ne, Fin.isValue,
        Equiv.funUnique_symm_apply, uniqueElim_const, Fin.last, Nat.reduceAdd, Fin.zero_eta,
        pathWeight, univ_eq_empty, prod_empty, sum_boole]
      symm
      norm_cast
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro x - ⟨rfl, rfl⟩
      exact h rfl
  | succ n ih =>
    rw [chainProd, Matrix.mul_apply, ← (Fin.snocEquiv fun _ => Ω).sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm]
    simp only [ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    simp only [Fin.snocEquiv_apply, pathWeight, Fin.prod_univ_castSucc, Fin.snoc_last,
      Fin.snoc_castSucc, Fin.succ_castSucc, Fin.succ_last, ← Fin.castSucc_zero, ite_mul, zero_mul,
      ite_and, Fin.val_castSucc, Fin.val_last]
    by_cases h0 : η 0 = a
    · simp [h0]
    · simp [h0]


/-- A cyclic path sum is the trace of the ordered product. -/
theorem cyclic_sum_eq_trace (A : ℕ → Matrix Ω Ω ℝ) (n : ℕ) :
    ∑ η : Fin (n + 1) → Ω, ∏ j : Fin (n + 1), A j (η j) (η (j + 1)) =
      trace (chainProd A (n + 1)) := by
  rw [chainProd, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, chainProd_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => enter [2, b]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [Fin.prod_univ_castSucc, Fin.coeSucc_eq_succ, Fin.last_add_one, pathWeight, ite_mul,
    zero_mul, ite_and, Fin.val_castSucc, Fin.val_last]
  simp


theorem chainProd_const (T : Matrix Ω Ω ℝ) (m : ℕ) : chainProd (fun _ => T) m = T ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [chainProd, ih, pow_succ]

/-- Transfer matrices with the two observables inserted at times `0` and `k`. -/
noncomputable def obsChain (T : Matrix Ω Ω ℝ) (f g : Ω → ℝ) (k : ℕ) (j : ℕ) : Matrix Ω Ω ℝ :=
  if j = 0 then diagonal f * T else if j = k then diagonal g * T else T

theorem chainProd_obsChain_le (T : Matrix Ω Ω ℝ) (f g : Ω → ℝ) {k : ℕ} (_hk : 1 ≤ k) :
    ∀ m, 1 ≤ m → m ≤ k → chainProd (obsChain T f g k) m = diagonal f * T ^ m := by
  intro m hm1 hmk
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [chainProd, obsChain]
    · rw [chainProd, ih hm (by omega), obsChain, ite_eq_right (by omega), ite_eq_right (by omega),
        pow_succ,
        Matrix.mul_assoc]

theorem chainProd_obsChain_gt (T : Matrix Ω Ω ℝ) (f g : Ω → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ m, k < m →
      chainProd (obsChain T f g k) m = diagonal f * T ^ k * diagonal g * T ^ (m - k) := by
  intro m hkm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge k m with hlt | hge
    · rw [chainProd, ih hlt, obsChain, ite_eq_right (by omega), ite_eq_right (by omega),
        show m + 1 - k = (m - k) + 1 by omega, pow_succ]
      simp only [Matrix.mul_assoc]
    · have hmk : m = k := by omega
      subst hmk
      rw [chainProd, chainProd_obsChain_le T f g hk m hk le_rfl, obsChain, ite_eq_right (by omega),
        ite_eq_left rfl, Nat.add_sub_cancel_left, pow_one]
      simp only [Matrix.mul_assoc]

theorem prod_obsChain (T : Matrix Ω Ω ℝ) (f g : Ω → ℝ) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (η : Fin (n + 1) → Ω) :
    ∏ j : Fin (n + 1), obsChain T f g k j (η j) (η (j + 1)) =
      f (η 0) * g (η ⟨k, by omega⟩) * ∏ j : Fin (n + 1), T (η j) (η (j + 1)) := by
  have hentry : ∀ j : Fin (n + 1), obsChain T f g k j (η j) (η (j + 1)) =
      ((if j = 0 then f (η j) else 1) * (if j = ⟨k, by omega⟩ then g (η j) else 1)) *
        T (η j) (η (j + 1)) := by
    intro j
    unfold obsChain
    by_cases h0 : (j : ℕ) = 0
    · have hj : j = 0 := Fin.ext h0
      have hjk : j ≠ ⟨k, by omega⟩ := by intro h; rw [h] at h0; simp at h0; omega
      simp [hj, diagonal_mul]; omega
    · have hj : j ≠ 0 := fun h => h0 (by rw [h]; rfl)
      by_cases hk' : (j : ℕ) = k
      · have hjk : j = ⟨k, by omega⟩ := Fin.ext hk'
        rw [ite_eq_right h0, ite_eq_left hk', ite_eq_right hj, ite_eq_left hjk, diagonal_mul]
        ring
      · have hjk : j ≠ ⟨k, by omega⟩ := fun h => hk' (by rw [h])
        simp [h0, hj, hk', hjk]
  rw [Finset.prod_congr rfl fun j _ => hentry j, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_ite_eq', Finset.prod_ite_eq']
  simp

theorem cyclic_obs_eq_transferCorr (T : Matrix Ω Ω ℝ) (f g : Ω → ℝ) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    ∑ η : Fin (n + 1) → Ω, f (η 0) * g (η ⟨k, by omega⟩) *
        ∏ j : Fin (n + 1), T (η j) (η (j + 1)) =
      trace (diagonal f * T ^ k * diagonal g * T ^ (n + 1 - k)) := by
  rw [← chainProd_obsChain_gt T f g hk (n + 1) (by omega), ← cyclic_sum_eq_trace]
  exact Finset.sum_congr rfl fun η _ => (prod_obsChain T f g hk hkn η).symm

theorem cyclic_eq_trace_pow (T : Matrix Ω Ω ℝ) (n : ℕ) :
    ∑ η : Fin (n + 1) → Ω, ∏ j : Fin (n + 1), T (η j) (η (j + 1)) = trace (T ^ (n + 1)) := by
  rw [← chainProd_const, ← cyclic_sum_eq_trace]

/-- `ZMod N` form of the cyclic trace identity. -/
theorem zmod_cyclic_eq_trace_pow (T : Matrix Ω Ω ℝ) (N : ℕ) [NeZero N] :
    ∑ η : ZMod N → Ω, ∏ t : ZMod N, T (η t) (η (t + 1)) = trace (T ^ N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  exact cyclic_eq_trace_pow T n

theorem zmod_cyclic_obs_eq (T : Matrix Ω Ω ℝ) (f g : Ω → ℝ) (N : ℕ) [NeZero N] {k : ℕ}
    (hk : 1 ≤ k) (hkN : k < N) :
    ∑ η : ZMod N → Ω, f (η 0) * g (η (k : ZMod N)) * ∏ t : ZMod N, T (η t) (η (t + 1)) =
      trace (diagonal f * T ^ k * diagonal g * T ^ (N - k)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have hcast : ((k : ZMod (n + 1)) : Fin (n + 1)) = ⟨k, hkN⟩ := by
    apply Fin.ext
    have := ZMod.val_natCast (n + 1) k
    rw [Nat.mod_eq_of_lt hkN] at this
    exact this
  have := cyclic_obs_eq_transferCorr T f g hk (Nat.lt_succ_iff.mp hkN)
  rw [← this]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [hcast]
  rfl

end

section

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `±1` value of a Boolean spin. -/
def bspin (b : Bool) : ℝ := if b then 1 else -1

/-- Nearest-neighbour bond kernel between two slices. -/
noncomputable def bondKernel (β : ℝ) (ω ω' : S → Bool) : ℝ :=
  Real.exp (-(β / 2) * ∑ x, (bspin (ω x) - bspin (ω' x)) ^ 2)

/-- Symmetrised slice transfer matrix `T = D K D`. -/
noncomputable def sliceTransfer (β : ℝ) (V : (S → Bool) → ℝ) : Matrix (S → Bool) (S → Bool) ℝ :=
  fun ω ω' => Real.exp (-(β / 4) * V ω) * bondKernel β ω ω' * Real.exp (-(β / 4) * V ω')

/-- Character `χ_A(ω) = ∏_{x ∈ A} ω_x`. -/
def spinChar (A : Finset S) (ω : S → Bool) : ℝ := ∏ x ∈ A, bspin (ω x)

theorem bond_factor (β : ℝ) (a b : Bool) :
    Real.exp (-(β / 2) * (bspin a - bspin b) ^ 2) =
      (1 - Real.exp (-2 * β)) / 2 * (bspin a * bspin b) + (1 + Real.exp (-2 * β)) / 2 := by
  cases a <;> cases b <;> simp [bspin] <;> ring_nf

theorem bondKernel_eq_sum (β : ℝ) (ω ω' : S → Bool) :
    bondKernel β ω ω' = ∑ A : Finset S,
      ((1 - Real.exp (-2 * β)) / 2) ^ A.card * ((1 + Real.exp (-2 * β)) / 2) ^ Aᶜ.card *
        (spinChar A ω * spinChar A ω') := by
  unfold bondKernel
  rw [Finset.mul_sum, Real.exp_sum]
  simp only [bond_factor]
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [spinChar, Finset.prod_mul_distrib, Finset.prod_const]
  ring

omit [DecidableEq S] in
theorem bondKernel_symm (β : ℝ) (ω ω' : S → Bool) : bondKernel β ω ω' = bondKernel β ω' ω := by
  unfold bondKernel
  congr 2
  exact Finset.sum_congr rfl fun x _ => by ring

omit [DecidableEq S] in
theorem sliceTransfer_posSemidef {β : ℝ} (hβ : 0 ≤ β) (V : (S → Bool) → ℝ) :
    (sliceTransfer β V).PosSemidef := by
  classical
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · refine IsHermitian.ext fun ω ω' => ?_
    simp only [sliceTransfer, star_trivial, bondKernel_symm β ω' ω]
    ring
  · intro v
    have hc : ∀ A : Finset S, 0 ≤ ((1 - Real.exp (-2 * β)) / 2) ^ A.card *
        ((1 + Real.exp (-2 * β)) / 2) ^ Aᶜ.card := by
      intro A
      have h1 : Real.exp (-2 * β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : 0 < Real.exp (-2 * β) := Real.exp_pos _
      apply mul_nonneg <;> apply pow_nonneg <;> linarith
    set e : (S → Bool) → ℝ := fun ω => Real.exp (-(β / 4) * V ω)
    have hq : star v ⬝ᵥ (sliceTransfer β V *ᵥ v) = ∑ A : Finset S,
        (((1 - Real.exp (-2 * β)) / 2) ^ A.card * ((1 + Real.exp (-2 * β)) / 2) ^ Aᶜ.card) *
          (∑ ω, v ω * e ω * spinChar A ω) ^ 2 := by
      simp only [dotProduct, mulVec, star_trivial, sliceTransfer, bondKernel_eq_sum, sq,
        Finset.mul_sum, Finset.sum_mul]
      conv_lhs => enter [2, ω]; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun ω _ =>
        Finset.sum_congr rfl fun ω' _ => ?_
      simp only [e]
      ring
    rw [hq]
    exact Finset.sum_nonneg fun A _ => mul_nonneg (hc A) (sq_nonneg _)

end

end TorusTransfer

namespace TorusSlice

open StatMech.Ising StatMech.Ising.Infrared TorusTransfer

variable {d K : ℕ}

/-- Coordinates transverse to the time direction `i0`. -/
abbrev Transverse (d K : ℕ) (i0 : Fin d) : Type := {j : Fin d // j ≠ i0} → ZMod (2 ^ (K + 2))

/-- The torus site with time coordinate `t` and transverse coordinates `x'`. -/
def sliceSite (i0 : Fin d) (t : ZMod (2 ^ (K + 2))) (x' : Transverse d K i0) :
    IsingDyadicTorus d K :=
  fun j => if h : j = i0 then t else x' ⟨j, h⟩

/-- Transverse part of a torus site. -/
def restrictT (i0 : Fin d) (x : IsingDyadicTorus d K) : Transverse d K i0 := fun j => x j.1

@[simp] theorem sliceSite_self (i0 : Fin d) (t : ZMod (2 ^ (K + 2))) (x' : Transverse d K i0) :
    sliceSite i0 t x' i0 = t := by simp [sliceSite]

@[simp] theorem sliceSite_ne (i0 : Fin d) (t : ZMod (2 ^ (K + 2))) (x' : Transverse d K i0)
    (j : {j : Fin d // j ≠ i0}) : sliceSite i0 t x' j.1 = x' j := by
  simp [sliceSite, j.2]

theorem sliceSite_restrict (i0 : Fin d) (x : IsingDyadicTorus d K) :
    sliceSite i0 (x i0) (restrictT i0 x) = x := by
  funext j
  by_cases h : j = i0
  · subst h; simp
  · simp [sliceSite, h, restrictT]

@[simp] theorem restrictT_sliceSite (i0 : Fin d) (t : ZMod (2 ^ (K + 2))) (x' : Transverse d K i0) :
    restrictT i0 (sliceSite i0 t x') = x' := by
  funext j; simp [restrictT]

/-- Sites split as (time, transverse). -/
def siteEquiv (i0 : Fin d) : IsingDyadicTorus d K ≃ ZMod (2 ^ (K + 2)) × Transverse d K i0 where
  toFun x := (x i0, restrictT i0 x)
  invFun p := sliceSite i0 p.1 p.2
  left_inv x := sliceSite_restrict i0 x
  right_inv p := by
    rcases p with ⟨t, x'⟩
    ext
    · simp
    · simp

/-- Configurations split into a cyclic sequence of slice configurations. -/
def configEquiv (i0 : Fin d) :
    ConfigSpace (IsingDyadicTorus d K) ≃ (ZMod (2 ^ (K + 2)) → Transverse d K i0 → Bool) where
  toFun σ t x' := σ (sliceSite i0 t x')
  invFun η x := η (x i0) (restrictT i0 x)
  left_inv σ := by funext x; simp only [sliceSite_restrict]
  right_inv η := by funext t x'; simp

theorem sliceSite_add_step_self (i0 : Fin d) (t : ZMod (2 ^ (K + 2))) (x' : Transverse d K i0) :
    sliceSite i0 t x' + isingTorusStep i0 = sliceSite i0 (t + 1) x' := by
  funext j
  by_cases h : j = i0
  · subst h; simp [isingTorusStep]
  · simp [sliceSite, h, isingTorusStep]

theorem sliceSite_add_step_ne (i0 : Fin d) (t : ZMod (2 ^ (K + 2))) (x' : Transverse d K i0)
    (j : {j : Fin d // j ≠ i0}) :
    sliceSite i0 t x' + isingTorusStep j.1 = sliceSite i0 t (x' + Pi.single j 1) := by
  funext l
  by_cases h : l = i0
  · subst h; simp [isingTorusStep, Ne.symm j.2]
  · have : (⟨l, h⟩ : {j : Fin d // j ≠ i0}) = j ↔ l = j.1 := by
      constructor
      · intro e; rw [← e]
      · intro e; exact Subtype.ext e
    simp [sliceSite, h, isingTorusStep, Pi.single_apply, this]

/-- Intra-slice Dirichlet energy. -/
noncomputable def sliceV (i0 : Fin d) (ω : Transverse d K i0 → Bool) : ℝ :=
  ∑ x' : Transverse d K i0, ∑ j : {j : Fin d // j ≠ i0},
    (bspin (ω x') - bspin (ω (x' + Pi.single j 1))) ^ 2

/-- The torus slice transfer matrix `T = D K D`. -/
noncomputable def torusTransfer (β : ℝ) (i0 : Fin d) :
    Matrix (Transverse d K i0 → Bool) (Transverse d K i0 → Bool) ℝ :=
  sliceTransfer β (sliceV (K := K) i0)

theorem spinField_eq_bspin (σ : ConfigSpace (IsingDyadicTorus d K)) (x : IsingDyadicTorus d K) :
    isingTorusSpinField σ x = bspin (σ x) := rfl

theorem dirichlet_slice (i0 : Fin d) (σ : ConfigSpace (IsingDyadicTorus d K)) :
    isingTorusDirichlet (isingTorusSpinField σ) = ∑ t : ZMod (2 ^ (K + 2)),
      (sliceV i0 (configEquiv i0 σ t) + ∑ x' : Transverse d K i0,
        (bspin (configEquiv i0 σ t x') - bspin (configEquiv i0 σ (t + 1) x')) ^ 2) := by
  unfold isingTorusDirichlet isingTorusDirichletBilinear
  rw [← (siteEquiv (K := K) i0).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sliceV, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i0]
  simp only [siteEquiv, Equiv.coe_fn_symm_mk, spinField_eq_bspin, sliceSite_add_step_self,
    sliceSite_add_step_ne, configEquiv, Equiv.coe_fn_mk, sq]
  ring

theorem weight_slice (β : ℝ) (i0 : Fin d) (σ : ConfigSpace (IsingDyadicTorus d K)) :
    Real.exp (-(β / 2) * isingTorusDirichlet (isingTorusSpinField σ)) =
      ∏ t : ZMod (2 ^ (K + 2)),
        torusTransfer β i0 (configEquiv i0 σ t) (configEquiv i0 σ (t + 1)) := by
  set η := configEquiv i0 σ
  set e : (Transverse d K i0 → Bool) → ℝ := fun ω => Real.exp (-(β / 4) * sliceV i0 ω)
  have hshift : ∏ t : ZMod (2 ^ (K + 2)), e (η (t + 1)) = ∏ t, e (η t) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun t => rfl
  rw [dirichlet_slice i0, Finset.mul_sum, Real.exp_sum]
  unfold torusTransfer sliceTransfer bondKernel
  calc ∏ t, Real.exp (-(β / 2) *
        (sliceV i0 (η t) + ∑ x', (bspin (η t x') - bspin (η (t + 1) x')) ^ 2))
      = ∏ t, (e (η t) * Real.exp (-(β / 2) * ∑ x', (bspin (η t x') - bspin (η (t + 1) x')) ^ 2) *
          e (η t)) := by
        refine Finset.prod_congr rfl fun t _ => ?_
        simp only [e, ← Real.exp_add]
        ring_nf
    _ = (∏ t, e (η t)) * (∏ t, Real.exp (-(β / 2) *
          ∑ x', (bspin (η t x') - bspin (η (t + 1) x')) ^ 2)) * ∏ t, e (η t) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hshift]

theorem numerator_slice (β : ℝ) (i0 : Fin d) (t₁ t₂ : ZMod (2 ^ (K + 2)))
    (x' y' : Transverse d K i0) :
    (∑ σ : ConfigSpace (IsingDyadicTorus d K),
        Real.exp (-(β / 2) * isingTorusDirichlet (isingTorusSpinField σ)) *
          isingTorusSpinField σ (sliceSite i0 t₁ x') * isingTorusSpinField σ (sliceSite i0 t₂ y')) =
      ∑ η : ZMod (2 ^ (K + 2)) → Transverse d K i0 → Bool,
        bspin (η t₁ x') * bspin (η t₂ y') *
          ∏ t : ZMod (2 ^ (K + 2)), torusTransfer β i0 (η t) (η (t + 1)) := by
  rw [← (configEquiv (K := K) i0).symm.sum_comp]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [weight_slice, Equiv.apply_symm_apply]
  simp only [spinField_eq_bspin, configEquiv, Equiv.coe_fn_symm_mk, sliceSite_self,
    restrictT_sliceSite]
  ring

theorem partition_slice (β : ℝ) (i0 : Fin d) :
    isingTorusShiftedPartition (d := d) (k := K) β 0 =
      trace (torusTransfer (K := K) β i0 ^ (2 ^ (K + 2))) := by
  rw [← zmod_cyclic_eq_trace_pow]
  unfold isingTorusShiftedPartition
  rw [← (configEquiv (K := K) i0).symm.sum_comp]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [add_zero, weight_slice, Equiv.apply_symm_apply]

/-- **Transfer-matrix representation** of the torus two-point function between the slices `0`
and `r` (`1 ≤ r < L`). -/
theorem twoPoint_eq_transferCorr (β : ℝ) (i0 : Fin d) (x' y' : Transverse d K i0) {r : ℕ}
    (hr1 : 1 ≤ r) (hrL : r < 2 ^ (K + 2)) :
    isingTorusTwoPoint β (sliceSite i0 0 x') (sliceSite i0 (r : ZMod (2 ^ (K + 2))) y') =
      transferCorr (torusTransfer (K := K) β i0) (2 ^ (K + 2)) r (fun ω => bspin (ω x'))
          (fun ω => bspin (ω y')) / trace (torusTransfer (K := K) β i0 ^ (2 ^ (K + 2))) := by
  unfold isingTorusTwoPoint
  rw [numerator_slice, partition_slice β i0, transferCorr,
    ← zmod_cyclic_obs_eq _ _ _ _ hr1 hrL]

theorem torusTransfer_posSemidef {β : ℝ} (hβ : 0 ≤ β) (i0 : Fin d) :
    (torusTransfer (K := K) β i0).PosSemidef :=
  sliceTransfer_posSemidef hβ _

theorem coordinateShift_add_eq_sliceSite (i0 : Fin d) (r : ℕ) (y : IsingDyadicTorus d K)
    (hy : y i0 = 0) :
    isingTorusCoordinateShift i0 r + y =
      sliceSite i0 (r : ZMod (2 ^ (K + 2))) (restrictT i0 y) := by
  funext j
  by_cases h : j = i0
  · subst h; simp [hy]
  · simp [sliceSite, h, restrictT, isingTorusCoordinateShift]

theorem zero_eq_sliceSite (i0 : Fin d) :
    (0 : IsingDyadicTorus d K) = sliceSite i0 0 (restrictT i0 0) := by
  funext j
  by_cases h : j = i0
  · subst h; simp
  · simp [sliceSite, h, restrictT]

/-- Off-axis two-point function as a transfer-matrix correlation. -/
theorem twoPoint_shift_eq (β : ℝ) (i0 : Fin d) (y : IsingDyadicTorus d K) (hy : y i0 = 0)
    {r : ℕ} (hr1 : 1 ≤ r) (hrL : r < 2 ^ (K + 2)) :
    isingTorusTwoPoint β 0 (isingTorusCoordinateShift i0 r + y) =
      transferCorr (torusTransfer (K := K) β i0) (2 ^ (K + 2)) r
          (fun ω => bspin (ω (restrictT i0 0))) (fun ω => bspin (ω (restrictT i0 y))) /
        trace (torusTransfer (K := K) β i0 ^ (2 ^ (K + 2))) := by
  have := twoPoint_eq_transferCorr β i0 (restrictT i0 0) (restrictT i0 y) hr1 hrL
  rwa [← zero_eq_sliceSite, ← coordinateShift_add_eq_sliceSite i0 r y hy] at this

/-- Axis two-point function as a diagonal transfer-matrix correlation. -/
theorem twoPoint_axis_eq (β : ℝ) (i0 : Fin d) {r : ℕ} (hr1 : 1 ≤ r) (hrL : r < 2 ^ (K + 2)) :
    isingTorusTwoPoint β 0 (isingTorusCoordinateShift (k := K) i0 r) =
      transferCorr (torusTransfer (K := K) β i0) (2 ^ (K + 2)) r
          (fun ω => bspin (ω (restrictT i0 0))) (fun ω => bspin (ω (restrictT i0 0))) /
        trace (torusTransfer (K := K) β i0 ^ (2 ^ (K + 2))) := by
  have := twoPoint_shift_eq β i0 (0 : IsingDyadicTorus d K) rfl hr1 hrL
  rwa [add_zero] at this

/-- The diagonal correlation at a transverse site `y'` is the axis function, by translation. -/
theorem twoPoint_axis_eq_transverse (β : ℝ) (i0 : Fin d) (y' : Transverse d K i0) {r : ℕ}
    (hr1 : 1 ≤ r) (hrL : r < 2 ^ (K + 2)) :
    isingTorusTwoPoint β 0 (isingTorusCoordinateShift (k := K) i0 r) =
      transferCorr (torusTransfer (K := K) β i0) (2 ^ (K + 2)) r
          (fun ω => bspin (ω y')) (fun ω => bspin (ω y')) /
        trace (torusTransfer (K := K) β i0 ^ (2 ^ (K + 2))) := by
  rw [← twoPoint_eq_transferCorr β i0 y' y' hr1 hrL,
    ← isingTorusTwoPoint_translate (sliceSite i0 0 y') 0, zero_add]
  congr 1
  have h0 : (sliceSite i0 0 y') i0 = 0 := sliceSite_self _ _ _
  rw [coordinateShift_add_eq_sliceSite i0 r _ h0, restrictT_sliceSite]

end TorusSlice

open Infrared TorusSlice TorusTransfer

variable {d K : ℕ}

/-- **Axis decrement bound** on the dyadic torus `(ℤ/L)^d`, `L = 2^(K+2)`:
`G(r e) - G((r+1) e) ≤ (2/r) G(⌊r/2⌋ e)` for `2 ≤ r`, `r + 2 ≤ L`, every `β ≥ 0`. -/
theorem isingTorusTwoPoint_axis_sub_le {β : ℝ} (hβ : 0 ≤ β) (i0 : Fin d) {r : ℕ}
    (hr2 : 2 ≤ r) (hrL : r + 2 ≤ 2 ^ (K + 2)) :
    isingTorusTwoPoint β 0 (isingTorusCoordinateShift (k := K) i0 r) -
        isingTorusTwoPoint β 0 (isingTorusCoordinateShift (k := K) i0 (r + 1)) ≤
      (2 / (r : ℝ)) * isingTorusTwoPoint β 0 (isingTorusCoordinateShift (k := K) i0 (r / 2)) := by
  have hZ : 0 < trace (torusTransfer (K := K) β i0 ^ (2 ^ (K + 2))) := by
    rw [← partition_slice β i0]; exact isingTorusShiftedPartition_zero_pos β
  rw [twoPoint_axis_eq β i0 (by omega) (by omega), twoPoint_axis_eq β i0 (by omega) (by omega),
    twoPoint_axis_eq β i0 (by omega) (by omega), ← sub_div, mul_div_assoc']
  exact div_le_div_of_nonneg_right
    (transferCorr_self_sub_le (torusTransfer_posSemidef hβ i0) (by omega) (by omega) _) hZ.le

/-- **Gradient domination**: off the axis, the one-step gradient in the direction `i0` is at most
the axis decrement. `y` is any transverse displacement (`y i0 = 0`). -/
theorem isingTorusTwoPoint_gradient_le_axis_sub {β : ℝ} (hβ : 0 ≤ β) (i0 : Fin d)
    (y : IsingDyadicTorus d K) (hy : y i0 = 0) {r : ℕ} (hr1 : 1 ≤ r)
    (hrL : 2 * r + 1 ≤ 2 ^ (K + 2)) :
    |isingTorusTwoPoint β 0 (isingTorusCoordinateShift i0 r + y) -
        isingTorusTwoPoint β 0 (isingTorusCoordinateShift i0 (r + 1) + y)| ≤
      isingTorusTwoPoint β 0 (isingTorusCoordinateShift (k := K) i0 r) -
        isingTorusTwoPoint β 0 (isingTorusCoordinateShift (k := K) i0 (r + 1)) := by
  have hZ : 0 < trace (torusTransfer (K := K) β i0 ^ (2 ^ (K + 2))) := by
    rw [← partition_slice β i0]; exact isingTorusShiftedPartition_zero_pos β
  set T := torusTransfer (K := K) β i0
  set Z := trace (T ^ (2 ^ (K + 2)))
  set f : (Transverse d K i0 → Bool) → ℝ := fun ω => bspin (ω (restrictT i0 0))
  set g : (Transverse d K i0 → Bool) → ℝ := fun ω => bspin (ω (restrictT i0 y))
  have h1 := twoPoint_shift_eq β i0 y hy hr1 (by omega)
  have h2 := twoPoint_shift_eq β i0 y hy (r := r + 1) (by omega) (by omega)
  have a1 := twoPoint_axis_eq (K := K) β i0 hr1 (by omega)
  have a2 := twoPoint_axis_eq (K := K) β i0 (r := r + 1) (by omega) (by omega)
  have b1 := twoPoint_axis_eq_transverse β i0 (restrictT i0 y) hr1 (by omega)
  have b2 := twoPoint_axis_eq_transverse β i0 (restrictT i0 y) (r := r + 1) (by omega) (by omega)
  have key := transferCorr_sub_abs_le (torusTransfer_posSemidef hβ i0) (N := 2 ^ (K + 2))
    (k := r) (by omega) f g
  have hA : isingTorusTwoPoint β 0 (isingTorusCoordinateShift (k := K) i0 r) -
      isingTorusTwoPoint β 0 (isingTorusCoordinateShift (k := K) i0 (r + 1)) =
      ((transferCorr T (2 ^ (K + 2)) r f f - transferCorr T (2 ^ (K + 2)) (r + 1) f f) +
        (transferCorr T (2 ^ (K + 2)) r g g -
          transferCorr T (2 ^ (K + 2)) (r + 1) g g)) / 2 / Z := by
    have e1 : isingTorusTwoPoint β 0 (isingTorusCoordinateShift (k := K) i0 r) -
        isingTorusTwoPoint β 0 (isingTorusCoordinateShift (k := K) i0 (r + 1)) =
        (transferCorr T (2 ^ (K + 2)) r f f - transferCorr T (2 ^ (K + 2)) (r + 1) f f) / Z := by
      rw [a1, a2, sub_div]
    have e2 : isingTorusTwoPoint β 0 (isingTorusCoordinateShift (k := K) i0 r) -
        isingTorusTwoPoint β 0 (isingTorusCoordinateShift (k := K) i0 (r + 1)) =
        (transferCorr T (2 ^ (K + 2)) r g g - transferCorr T (2 ^ (K + 2)) (r + 1) g g) / Z := by
      rw [b1, b2, sub_div]
    rw [show ∀ a b : ℝ, (a + b) / 2 / Z = (a / Z + b / Z) / 2 from fun a b => by ring,
      ← e1, ← e2]
    ring
  rw [h1, h2, hA, ← sub_div, abs_div, abs_of_pos hZ]
  exact div_le_div_of_nonneg_right key hZ.le

/-- **Torus gradient bound**: `|G(r e + y) - G((r+1) e + y)| ≤ (2/r) G(⌊r/2⌋ e)` for every
transverse `y`, `2 ≤ r`, `2r + 1 ≤ L`, `β ≥ 0`. -/
theorem isingTorusTwoPoint_gradient_le {β : ℝ} (hβ : 0 ≤ β) (i0 : Fin d)
    (y : IsingDyadicTorus d K) (hy : y i0 = 0) {r : ℕ} (hr2 : 2 ≤ r)
    (hrL : 2 * r + 1 ≤ 2 ^ (K + 2)) :
    |isingTorusTwoPoint β 0 (isingTorusCoordinateShift i0 r + y) -
        isingTorusTwoPoint β 0 (isingTorusCoordinateShift i0 (r + 1) + y)| ≤
      (2 / (r : ℝ)) * isingTorusTwoPoint β 0 (isingTorusCoordinateShift (k := K) i0 (r / 2)) :=
  (isingTorusTwoPoint_gradient_le_axis_sub hβ i0 y hy (by omega) hrL).trans
    (isingTorusTwoPoint_axis_sub_le hβ i0 hr2 (by omega))

end StatMech.Ising.Triviality
