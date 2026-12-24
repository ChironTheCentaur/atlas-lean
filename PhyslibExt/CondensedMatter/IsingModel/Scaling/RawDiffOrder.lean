/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RawDiffInversion

/-!
# Qiu's `eq:rawdiff` at every order from the frequency-side decay

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:raw`, `eq:rawdiff`: `n^m |Δ^m F_n(X)| ≤ C` on separated configurations. The file
`RawDiffInversion` proves the cases `m = 0, 1` from the frequency-side decay `HcutDecay`. Here the
same lattice Fourier inversion gives every order `m ≤ r` along any integer step `w`, from a
higher-order decay hypothesis `HcutDecayOrd r k`, the interface agreed with the 3e owner
(thread "Prove Fourier cutoff bounds for 3D Ising", 2026-12-24 05:13Z):

* `latDiff F w m X = Σ_{j ≤ m} (-1)^{m-j} C(m,j) F(X + j w)`, the lattice `m`-th difference;
* `integral_Hcut_mul_zw_sub_one_pow`: `∫_{[-πn,πn]^D} H_ψ(Y,ξ) (e^{iξ·w/n} - 1)^m dξ =
  (2π)^D Δ_w^m F(Y)` when `ψ = 1` on the stencil `{j w : j ≤ m}`;
* `pow_mul_norm_latDiff_le_of_Hcut_le`: an integrable majorant `g ≥ |ξ·w|^m ‖H_ψ(Y,ξ)‖` gives
  `n^m ‖Δ_w^m F(Y)‖ ≤ (2π)^{-D} ∫ g`;
* `integrable_one_add_norm_pow_mul_decayMajorant`: `(1 + ‖ξ‖)^r C max(1, ‖ξ‖/(C₀q))^{-ηq}` is
  integrable when `ηq > D + r`;
* `HcutDecayOrd r k`: `HcutDecay k` with `ηq > 3k + r + 1` and the cutoff equal to one on the
  box `|Z_a| ≤ ρ n`;
* `RawDiffBoundOrd r k`: `n^m |Δ_w^m F_n(X)| ≤ C ‖w‖₁^m` for `m ≤ r` and `m |w_{ij}| ≤ ρ n`;
* `rawDiffBoundOrd_of_hcutDecayOrd : HcutDecayOrd r k → RawDiffBoundOrd r k`;
* `hcutDecay_of_hcutDecayOrd : HcutDecayOrd r k → HcutDecay k` and
  `rawDiffBound_of_rawDiffBoundOrd : RawDiffBoundOrd r k → 1 ≤ r → RawDiffBound 3 k`, so the
  existing `m = 0, 1` chain (`eq_defect_of_hcutDecay`) is unaffected.

Nothing here uses rotation invariance.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.RawDiffOrder

open MeasureTheory Complex Metric Finset
open StatMech.Ising.Scaling.CutoffBinomial StatMech.Ising.Scaling.RawDiffInversion
open StatMech.Ising.Scaling.Transfer StatMech.Lattice

/-! ## Lattice differences -/

section General

variable {G : Type*} [AddCommGroup G] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The lattice `m`-th difference `Δ_w^m F(X) = Σ_{j ≤ m} (-1)^{m-j} C(m,j) F(X + j w)`. -/
noncomputable def latDiff (F : G → V) (w : G) (m : ℕ) (X : G) : V :=
  ∑ j ∈ range (m + 1), ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) • F (X + j • w)

@[simp] theorem latDiff_zero (F : G → V) (w X : G) : latDiff F w 0 X = F X := by
  simp [latDiff]

theorem latDiff_one (F : G → V) (w X : G) : latDiff F w 1 X = F (X + w) - F X := by
  simp [latDiff, sum_range_succ]
  abel

end General

variable {D : ℕ}

/-! ## Order-`m` lattice Fourier inversion -/

theorem zw_nsmul (n : ℕ) (ξ : Fin D → ℝ) (w : Fin D → ℤ) (j : ℕ) :
    zw n ξ (j • w) = zw n ξ w ^ j := by
  rw [zw, zw, ← Complex.exp_nat_mul]
  congr 1
  simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ofReal_div,
    ofReal_sum, ofReal_mul, ofReal_intCast, ofReal_natCast]
  simp only [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- `(z - 1)^m = Σ_{j ≤ m} (-1)^{m-j} C(m,j) z^j`. -/
theorem sub_one_pow_eq_sum (z : ℂ) (m : ℕ) :
    (z - 1) ^ m =
      ∑ j ∈ range (m + 1), (((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) : ℝ) : ℂ) * z ^ j := by
  rw [sub_eq_add_neg, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- **Lattice Fourier inversion at order `m`**: when `ψ = 1` on the stencil `{j w : j ≤ m}`,
`∫_{[-πn,πn]^D} H_ψ(Y, ξ) (e^{iξ·w/n} - 1)^m dξ = (2π)^D Δ_w^m F(Y)`. -/
theorem integral_Hcut_mul_zw_sub_one_pow (n : ℕ) (hn : 0 < n) (F : (Fin D → ℤ) → ℂ)
    (ψ : (Fin D → ℤ) →₀ ℂ) (Y w : Fin D → ℤ) (m : ℕ) (hψ : ∀ j ≤ m, ψ (j • w) = 1) :
    ∫ ξ in freqCube D n, Hcut n ξ F ψ Y * (zw n ξ w - 1) ^ m =
      ((2 * Real.pi : ℝ) : ℂ) ^ D * latDiff F w m Y := by
  simp_rw [sub_one_pow_eq_sum, Finset.mul_sum]
  rw [integral_finsetSum (f := fun j ξ => Hcut n ξ F ψ Y *
    ((((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) : ℝ) : ℂ) * zw n ξ w ^ j)) _
    fun j _ => integrableOn_freqCube ((continuous_Hcut n F ψ Y).mul
      (continuous_const.mul ((continuous_zw n w).pow j))) n]
  rw [latDiff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have : ∀ ξ, Hcut n ξ F ψ Y * ((((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) : ℝ) : ℂ) * zw n ξ w ^ j) =
      (((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) : ℝ) : ℂ) * (Hcut n ξ F ψ Y * zw n ξ (j • w)) := by
    intro ξ; rw [zw_nsmul]; ring
  simp_rw [this]
  rw [integral_const_mul, integral_Hcut_mul_zw n hn, hψ j hjm, mul_one, Complex.real_smul]
  ring

/-- `|e^{iθ} - 1|^m ≤ (|ξ·w|/n)^m`. -/
theorem norm_zw_sub_one_pow_le (n : ℕ) (ξ : Fin D → ℝ) (w : Fin D → ℤ) (m : ℕ) :
    ‖(zw n ξ w - 1) ^ m‖ ≤ (|∑ i, ξ i * (w i : ℝ)| / n) ^ m := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_zw_sub_one_le n ξ w) m

/-- **The `m`-th difference from a frequency majorant**: if `ψ = 1` on `{j w : j ≤ m}` and
`|ξ·w|^m ‖H_ψ(Y, ξ)‖ ≤ g(ξ)` on the cube, then `n^m ‖Δ_w^m F(Y)‖ ≤ (2π)^{-D} ∫ g`. -/
theorem pow_mul_norm_latDiff_le_of_Hcut_le (n : ℕ) (hn : 0 < n) (F : (Fin D → ℤ) → ℂ)
    (ψ : (Fin D → ℤ) →₀ ℂ) (Y w : Fin D → ℤ) (m : ℕ) (hψ : ∀ j ≤ m, ψ (j • w) = 1)
    {g : (Fin D → ℝ) → ℝ} (hg : Integrable g) (hg0 : ∀ ξ, 0 ≤ g ξ)
    (hH : ∀ ξ ∈ freqCube D n, |∑ i, ξ i * (w i : ℝ)| ^ m * ‖Hcut n ξ F ψ Y‖ ≤ g ξ) :
    (n : ℝ) ^ m * ‖latDiff F w m Y‖ ≤ ((2 * Real.pi) ^ D)⁻¹ * ∫ ξ, g ξ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnm : (0 : ℝ) < (n : ℝ) ^ m := pow_pos hnR m
  have hinv := integral_Hcut_mul_zw_sub_one_pow n hn F ψ Y w m hψ
  have hb : ‖∫ ξ in freqCube D n, Hcut n ξ F ψ Y * (zw n ξ w - 1) ^ m‖ ≤
      ∫ ξ, g ξ / (n : ℝ) ^ m := by
    refine (norm_integral_le_of_norm_le (hg.div_const _).integrableOn
      (ae_restrict_of_forall_mem (measurableSet_freqCube D n) fun ξ hξ => ?_)).trans
      (setIntegral_le_integral (hg.div_const _)
        (Filter.Eventually.of_forall fun ξ => div_nonneg (hg0 ξ) hnm.le))
    rw [norm_mul, le_div_iff₀ hnm]
    calc ‖Hcut n ξ F ψ Y‖ * ‖(zw n ξ w - 1) ^ m‖ * (n : ℝ) ^ m
        ≤ ‖Hcut n ξ F ψ Y‖ * ((|∑ i, ξ i * (w i : ℝ)| / n) ^ m) * (n : ℝ) ^ m := by
          gcongr; exact norm_zw_sub_one_pow_le n ξ w m
      _ = |∑ i, ξ i * (w i : ℝ)| ^ m * ‖Hcut n ξ F ψ Y‖ := by
          rw [div_pow]; field_simp
      _ ≤ g ξ := hH ξ hξ
  rw [hinv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.two_pi_pos, integral_div] at hb
  have hpos : 0 < (2 * Real.pi) ^ D := pow_pos Real.two_pi_pos D
  rw [le_div_iff₀ hnm] at hb
  rw [le_inv_mul_iff₀ hpos]
  linarith

/-! ## Integrability of the polynomially weighted majorant -/

/-- `(1 + ‖ξ‖)^r C max(1, ‖ξ‖/c)^{-p} ≤ C (1 + c)^p (1 + ‖ξ‖)^{-(p - r)}`. -/
theorem one_add_norm_pow_mul_decayMajorant_le {C C₀ η : ℝ} {q : ℕ} (hC : 0 ≤ C) (hC₀ : 0 < C₀)
    (hq : 1 ≤ q) (hη : 0 < η) (r : ℕ) (ξ : Fin D → ℝ) :
    (1 + ‖ξ‖) ^ r * decayMajorant C C₀ η q ξ ≤
      C * (1 + C₀ * q) ^ (η * q) * (1 + ‖ξ‖) ^ (-(η * q - r)) := by
  set c := C₀ * q with hc
  set p := η * q with hp
  set R := ‖ξ‖
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hc0 : 0 < c := mul_pos hC₀ (by linarith)
  have hp0 : 0 ≤ p := mul_nonneg hη.le (by linarith)
  have hR : 0 ≤ R := norm_nonneg _
  have h1R : 0 < 1 + R := by linarith
  have hratio : (1 + R) / (1 + c) ≤ max 1 (R / c) := by
    rcases le_total R c with h | h
    · exact le_trans ((div_le_one (by linarith)).mpr (by linarith)) (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      rw [div_le_div_iff₀ (by linarith) hc0]
      nlinarith
  have hpow : (max 1 (R / c)) ^ (-p) ≤ ((1 + R) / (1 + c)) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (div_pos h1R (by linarith)) hratio (by linarith)
  have hsplit : ((1 + R) / (1 + c)) ^ (-p) = (1 + c) ^ p * (1 + R) ^ (-p) := by
    rw [Real.div_rpow h1R.le (by linarith), Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + c),
      div_inv_eq_mul, mul_comm]
  have hcomb : (1 + R) ^ r * (1 + R) ^ (-p) = (1 + R) ^ (-(p - r)) := by
    rw [show -(p - r) = (r : ℝ) + -p by ring, Real.rpow_add h1R, Real.rpow_natCast]
  unfold decayMajorant
  have hr0 : 0 ≤ (1 + R) ^ r := pow_nonneg h1R.le r
  calc (1 + R) ^ r * (C * (max 1 (R / c)) ^ (-p))
      ≤ (1 + R) ^ r * (C * ((1 + c) ^ p * (1 + R) ^ (-p))) := by
        rw [← hsplit]; gcongr
    _ = C * (1 + c) ^ p * ((1 + R) ^ r * (1 + R) ^ (-p)) := by ring
    _ = C * (1 + c) ^ p * (1 + R) ^ (-(p - r)) := by rw [hcomb]

/-- `ξ ↦ (1 + ‖ξ‖)^r C max(1, ‖ξ‖/(C₀ q))^{-ηq}` is integrable on `ℝ^D` when `ηq > D + r`. -/
theorem integrable_one_add_norm_pow_mul_decayMajorant {C C₀ η : ℝ} {q : ℕ} (hC : 0 ≤ C)
    (hC₀ : 0 < C₀) (hq : 1 ≤ q) (hη : 0 < η) (r : ℕ) (hD : (D : ℝ) + r < η * q) :
    Integrable fun ξ : Fin D → ℝ => (1 + ‖ξ‖) ^ r * decayMajorant C C₀ η q ξ := by
  have hint : Integrable fun ξ : Fin D → ℝ => (1 + ‖ξ‖) ^ (-(η * q - r)) :=
    integrable_one_add_norm (by rw [Module.finrank_fin_fun]; linarith)
  refine (hint.const_mul (C * (1 + C₀ * q) ^ (η * q))).mono' ?_ (Filter.Eventually.of_forall
    fun ξ => ?_)
  · exact (((continuous_const.add continuous_norm).pow r).mul
      (continuous_decayMajorant C C₀ η q)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (decayMajorant_nonneg hC C₀ η q ξ))]
    exact one_add_norm_pow_mul_decayMajorant_le hC hC₀ hq hη r ξ

/-- `|ξ·w| ≤ ‖ξ‖ Σ_a |w_a|` (sup norm). -/
theorem abs_sum_mul_le_norm_mul (ξ : Fin D → ℝ) (w : Fin D → ℤ) :
    |∑ a, ξ a * (w a : ℝ)| ≤ ‖ξ‖ * ∑ a, |(w a : ℝ)| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul]
  gcongr
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm ξ a

/-! ## The order-`r` interface -/

/-- `‖w‖₁ = Σ_{i,j} |w_{ij}|` for a lattice step `w ∈ (ℤ^3)^k`. -/
def latNorm1 {k : ℕ} (w : Fin k → Site 3) : ℝ := ∑ i, ∑ j, |(w i j : ℝ)|

/-- **Higher-order frequency-side decay** (the 3e owner's target, agreed 2026-12-24 05:13Z):
`HcutDecay k` with `ηq > 3k + r + 1` and the cutoff `ψ` equal to one on the box `|Z_a| ≤ ρ n`
(`ρ > 0` chosen before `n`). -/
def HcutDecayOrd (r k : ℕ) : Prop :=
  ∀ x₀ : Fin k → Fin 3 → ℝ, Pairwise (fun i i' => x₀ i ≠ x₀ i') →
    ∃ r₀ > 0, ∃ C C₀ η ρ : ℝ, ∃ q N₀ : ℕ,
      1 ≤ C ∧ 1 ≤ C₀ ∧ 0 < η ∧ 0 < ρ ∧ (((k * 3 : ℕ) : ℝ) + r + 1 < η * q) ∧
      ∀ n ≥ N₀, ∀ X : Fin k → Site 3, (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r₀) →
        ∃ ψ : (Fin (k * 3) → ℤ) →₀ ℂ,
          (∀ Z : Fin (k * 3) → ℤ, (∀ a, |(Z a : ℝ)| ≤ ρ * n) → ψ Z = 1) ∧
          ∀ ξ ∈ freqCube (k * 3) n,
            ‖Hcut n ξ (flatCorr n k) ψ (flatSite k X)‖ ≤ decayMajorant C C₀ η q ξ

/-- **Qiu's `eq:rawdiff` at every order `m ≤ r`**: about every pairwise distinct `x₀` there is a
sup ball of radius `2 r₀` such that, for `n ≥ N₀`, `X/n` in the ball, `m ≤ r` and every integer
step `w` with `m |w_{ij}| ≤ ρ n`, `n^m |Δ_w^m F_n(X)| ≤ C ‖w‖₁^m`. -/
def RawDiffBoundOrd (r k : ℕ) : Prop :=
  ∀ x₀ : Fin k → Fin 3 → ℝ, Pairwise (fun i i' => x₀ i ≠ x₀ i') →
    ∃ r₀ > 0, ∃ C ≥ 0, ∃ ρ > 0, ∃ N₀ : ℕ,
      ∀ n ≥ N₀, ∀ X : Fin k → Site 3, (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r₀) →
        ∀ m ≤ r, ∀ w : Fin k → Site 3, (∀ i j, (m : ℝ) * |(w i j : ℝ)| ≤ ρ * n) →
          (n : ℝ) ^ m * |latDiff (normCorr 3 n k) w m X| ≤ C * latNorm1 w ^ m

theorem flatSite_add (k : ℕ) (X W : Fin k → Site 3) :
    flatSite k (X + W) = flatSite k X + flatSite k W := rfl

theorem flatSite_nsmul (k : ℕ) (j : ℕ) (W : Fin k → Site 3) :
    flatSite k (j • W) = j • flatSite k W := rfl

theorem sum_abs_flatSite (k : ℕ) (w : Fin k → Site 3) :
    ∑ a, |((flatSite k w a : ℤ) : ℝ)| = latNorm1 w := by
  rw [latNorm1, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun a => rfl

theorem latDiff_flatCorr (n k : ℕ) (X w : Fin k → Site 3) (m : ℕ) :
    latDiff (flatCorr n k) (flatSite k w) m (flatSite k X) =
      ((latDiff (normCorr 3 n k) w m X : ℝ) : ℂ) := by
  simp only [latDiff, ← flatSite_nsmul, ← flatSite_add, flatCorr, unflat_flatSite,
    Complex.ofReal_sum, Complex.real_smul, Complex.ofReal_mul, smul_eq_mul]

/-- **`eq:rawdiff` at every order from the higher-order decay.** -/
theorem rawDiffBoundOrd_of_hcutDecayOrd {r k : ℕ} (h : HcutDecayOrd r k) :
    RawDiffBoundOrd r k := by
  intro x₀ hx₀
  obtain ⟨r₀, hr₀, C, C₀, η, ρ, q, N₀, hC, hC₀, hη, hρ, hq, hdec⟩ := h x₀ hx₀
  have hq1 : 1 ≤ q := by
    by_contra hq0
    have : q = 0 := by omega
    subst this
    simp only [Nat.cast_zero, mul_zero] at hq
    have : (0 : ℝ) ≤ (k * 3 : ℕ) := Nat.cast_nonneg _
    linarith
  set G : (Fin (k * 3) → ℝ) → ℝ := fun ξ => (1 + ‖ξ‖) ^ r * decayMajorant C C₀ η q ξ
  have hG : Integrable G :=
    integrable_one_add_norm_pow_mul_decayMajorant (by linarith) (by linarith) hq1 hη r
      (by linarith)
  have hG0 : ∀ ξ, 0 ≤ G ξ := fun ξ =>
    mul_nonneg (by positivity) (decayMajorant_nonneg (by linarith) C₀ η q ξ)
  set K := ((2 * Real.pi) ^ (k * 3))⁻¹ * ∫ ξ, G ξ
  have hK : 0 ≤ K := mul_nonneg (inv_nonneg.mpr (pow_nonneg Real.two_pi_pos.le _))
    (integral_nonneg hG0)
  refine ⟨r₀, hr₀, K, hK, ρ, hρ, max N₀ 1, ?_⟩
  intro n hn X hX m hm w hw
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one (le_of_max_le_right hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨ψ, hψ, hH⟩ := hdec n (le_of_max_le_left hn) X hX
  set L := latNorm1 w
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  -- the stencil lies in the flat box
  have hst : ∀ j ≤ m, ψ (j • flatSite k w) = 1 := by
    intro j hj
    refine hψ _ fun a => ?_
    have hwa := hw (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
    simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, abs_mul,
      Nat.abs_cast]
    calc (j : ℝ) * |((flatSite k w a : ℤ) : ℝ)| ≤ (m : ℝ) * |((flatSite k w a : ℤ) : ℝ)| := by
          gcongr
      _ ≤ ρ * n := hwa
  -- the rescaled majorant `L^m G`
  have hmain := pow_mul_norm_latDiff_le_of_Hcut_le n hn0 (flatCorr n k) ψ (flatSite k X)
    (flatSite k w) m hst (hG.const_mul (L ^ m))
    (fun ξ => mul_nonneg (pow_nonneg hL0 m) (hG0 ξ)) fun ξ hξ => by
      have hdm := decayMajorant_nonneg (by linarith : (0 : ℝ) ≤ C) C₀ η q ξ
      have hdot := abs_sum_mul_le_norm_mul ξ (flatSite k w)
      rw [sum_abs_flatSite] at hdot
      have hξ1 : ‖ξ‖ ^ m ≤ (1 + ‖ξ‖) ^ r := by
        calc ‖ξ‖ ^ m ≤ (1 + ‖ξ‖) ^ m := pow_le_pow_left₀ (norm_nonneg _) (by linarith) m
          _ ≤ (1 + ‖ξ‖) ^ r := pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) hm
      calc |∑ a, ξ a * ((flatSite k w a : ℤ) : ℝ)| ^ m *
            ‖Hcut n ξ (flatCorr n k) ψ (flatSite k X)‖
          ≤ (‖ξ‖ * L) ^ m * decayMajorant C C₀ η q ξ :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hdot m) (hH ξ hξ) (norm_nonneg _)
              (pow_nonneg (mul_nonneg (norm_nonneg _) hL0) m)
        _ = L ^ m * (‖ξ‖ ^ m * decayMajorant C C₀ η q ξ) := by rw [mul_pow]; ring
        _ ≤ L ^ m * G ξ :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hξ1 hdm) (pow_nonneg hL0 m)
  rw [latDiff_flatCorr, Complex.norm_real, Real.norm_eq_abs, integral_const_mul] at hmain
  calc (n : ℝ) ^ m * |latDiff (normCorr 3 n k) w m X|
      ≤ ((2 * Real.pi) ^ (k * 3))⁻¹ * (L ^ m * ∫ ξ, G ξ) := hmain
    _ = K * L ^ m := by ring

/-! ## Compatibility with the `m = 0, 1` chain -/

/-- The higher-order decay contains `HcutDecay k` (the cutoff box `|Z_a| ≤ ρ n` contains the
stencil box `|Z_a| ≤ 1` once `ρ n ≥ 1`). -/
theorem hcutDecay_of_hcutDecayOrd {r k : ℕ} (h : HcutDecayOrd r k) : HcutDecay k := by
  intro x₀ hx₀
  obtain ⟨r₀, hr₀, C, C₀, η, ρ, q, N₀, hC, hC₀, hη, hρ, hq, hdec⟩ := h x₀ hx₀
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ρ⁻¹
  refine ⟨r₀, hr₀, C, C₀, η, q, max N₀ N₁, hC, hC₀, hη, by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith, fun n hn X hX => ?_⟩
  obtain ⟨ψ, hψ, hH⟩ := hdec n (le_of_max_le_left hn) X hX
  refine ⟨ψ, fun Z hZ => hψ Z fun a => ?_, hH⟩
  have hnN : (N₁ : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have h1 : 1 ≤ ρ * n := by
    have := (inv_lt_iff_one_lt_mul₀ hρ).mp (hN₁.trans_le hnN)
    linarith
  have := hZ a
  have hZa : |(Z a : ℝ)| ≤ 1 := by exact_mod_cast this
  linarith

/-- The order-`r` bound (`r ≥ 1`) contains `RawDiffBound 3 k` (`m = 0, 1`, unit steps). -/
theorem rawDiffBound_of_rawDiffBoundOrd {r k : ℕ} (h : RawDiffBoundOrd r k) (hr : 1 ≤ r) :
    RawDiffBound 3 k := by
  intro x₀ hx₀
  obtain ⟨r₀, hr₀, C, hC, ρ, hρ, N₀, hb⟩ := h x₀ hx₀
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ρ⁻¹
  refine ⟨r₀, hr₀, C, hC, max N₀ N₁, fun n hn X hX => ?_, fun n hn X i j hX _ => ?_⟩
  · have := hb n (le_of_max_le_left hn) X hX 0 (Nat.zero_le r) 0 fun i j => by
      simp only [Nat.cast_zero, zero_mul]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      positivity
    simpa using this
  · have hnN : (N₁ : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    have h1 : 1 ≤ ρ * n := by
      have := (inv_lt_iff_one_lt_mul₀ hρ).mp (hN₁.trans_le hnN)
      linarith
    have hstep : ∀ i' j', (1 : ℝ) * |((unitStep i j : Fin k → Site 3) i' j' : ℝ)| ≤ ρ * n := by
      intro i' j'
      rw [one_mul]
      refine le_trans ?_ h1
      by_cases hi : i' = i
      · subst hi
        by_cases hj : j' = j
        · subst hj; simp [unitStep]
        · simp [unitStep, hj]
      · simp [unitStep, hi]
    have := hb n (le_of_max_le_left hn) X hX 1 hr (unitStep i j) (by exact_mod_cast hstep)
    have hL : latNorm1 (unitStep i j : Fin k → Site 3) = 1 := by
      rw [latNorm1, Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp [unitStep]
      · intro j' _ hj'; simp [unitStep, hj']
      · simp
      · intro i' _ hi'; simp [unitStep, hi']
      · simp
    rw [latDiff_one, hL, one_pow, mul_one, pow_one] at this
    exact this

end StatMech.Ising.Scaling.RawDiffOrder
