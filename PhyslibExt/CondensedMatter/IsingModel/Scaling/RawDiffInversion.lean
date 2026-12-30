/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CutoffBinomial
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LatticeDefect
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Lattice Fourier Inversion for Qiu's `eq:rawdiff` (piece 3e, inversion side)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:raw`, last step of the proof of `eq:rawdiff`: the frequency-side decay of
`H_ψ(Y, ξ) = n^{-D} Σ_Z F(Y + Z) ψ(Z) e^{-i ξ·Z/n}` is turned into pointwise lattice bounds on `F`
by Fourier inversion over the frequency cube `[-π n, π n]^D`.

* `integral_freqCube_phase`: `∫_{[-πn,πn]^D} e^{-i ξ·V/n} dξ = (2πn)^D [V = 0]` (`V ∈ ℤ^D`);
* `integral_Hcut_mul_zw` (**lattice Fourier inversion**):
  `∫_{[-πn,πn]^D} H_ψ(Y, ξ) e^{i ξ·w/n} dξ = (2π)^D F(Y + w) ψ(w)`;
* `norm_le_of_Hcut_le`, `norm_sub_le_of_Hcut_le`: an `n`-independent integrable majorant `g` of
  `‖H_ψ‖` gives `‖F(Y)‖ ≤ (2π)^{-D} ∫ g` and `n ‖F(Y + w) - F(Y)‖ ≤ (2π)^{-D} ∫ |ξ·w| g`
  (when `ψ(0) = ψ(w) = 1`);
* `decayMajorant C C₀ η q ξ = C max(1, ‖ξ‖/(C₀ q))^{-ηq}` (`= C e^{-ηL}`,
  `L = q log max(1, R/(C₀ q))`), integrable against `1 + ‖ξ‖` when `ηq > D + 1`;
* `HcutDecay k`: the frequency-side decay for `F = normCorr 3 n k` (coordinates flattened through
  `finProdFinEquiv : Fin k × Fin 3 ≃ Fin (k * 3)`), the interface agreed with the 3e owner;
* `rawDiffBound_of_hcutDecay : HcutDecay k → RawDiffBound 3 k` (the `m = 0, 1` cases of
  `eq:rawdiff` in the form of `LatticeDefect.RawDiffBound`).
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.RawDiffInversion

open MeasureTheory Complex Metric Finset
open StatMech.Ising.Scaling.CutoffBinomial
open StatMech.Ising.Scaling.Transfer StatMech.Lattice

/-! ## The one-dimensional orthogonality relation -/

/-- `∫_{-πn}^{πn} e^{-i x m/n} dx = 2πn [m = 0]`. -/
theorem integral_Icc_exp_int (n : ℕ) (hn : 0 < n) (m : ℤ) :
    ∫ x in Set.Icc (-(Real.pi * n)) (Real.pi * n),
        Complex.exp (-(I * (((x * (m : ℝ)) / n : ℝ) : ℂ))) =
      if m = 0 then ((2 * Real.pi * n : ℝ) : ℂ) else 0 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : -(Real.pi * n) ≤ Real.pi * n := by
    have := Real.pi_pos; nlinarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, neg_zero,
      Complex.exp_zero, intervalIntegral.integral_const]
    rw [Complex.real_smul]; push_cast; ring
  · set c : ℂ := -(I * ((m : ℝ) / n : ℝ)) with hc
    have hc0 : c ≠ 0 := by
      rw [hc, neg_ne_zero]
      refine mul_ne_zero I_ne_zero ?_
      rw [Complex.ofReal_ne_zero]
      exact div_ne_zero (by exact_mod_cast hm) hnR.ne'
    have hfun : (fun x : ℝ => Complex.exp (-(I * (((x * (m : ℝ)) / n : ℝ) : ℂ)))) =
        fun x : ℝ => Complex.exp (c * x) := by
      funext x; rw [hc]; congr 1; push_cast; ring
    rw [hfun, integral_exp_mul_complex hc0]
    have h1 : c * ((Real.pi * n : ℝ) : ℂ) = (-(m : ℂ)) * (2 * Real.pi * I) +
        c * ((-(Real.pi * n) : ℝ) : ℂ) := by
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnR.ne'
      rw [hc]; push_cast; field_simp; ring
    rw [h1, Complex.exp_add]
    have h2 : Complex.exp ((-(m : ℂ)) * (2 * Real.pi * I)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I (-m)
      simpa using this
    rw [h2, one_mul, sub_self, zero_div]

/-! ## The frequency cube and orthogonality on `ℤ^D` -/

variable {D : ℕ}

/-- The frequency cube `[-π n, π n]^D`. -/
noncomputable def freqCube (D n : ℕ) : Set (Fin D → ℝ) :=
  Set.univ.pi fun _ => Set.Icc (-(Real.pi * n)) (Real.pi * n)

theorem measurableSet_freqCube (D n : ℕ) : MeasurableSet (freqCube D n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem isCompact_freqCube (D n : ℕ) : IsCompact (freqCube D n) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem phase_eq_prod (n : ℕ) (ξ : Fin D → ℝ) (V : Fin D → ℤ) :
    phase n ξ V = ∏ a, Complex.exp (-(I * (((ξ a * (V a : ℝ)) / n : ℝ) : ℂ))) := by
  rw [phase, ← Complex.exp_sum]
  congr 1
  rw [Finset.sum_div, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]

theorem continuous_phase (n : ℕ) (V : Fin D → ℤ) : Continuous fun ξ : Fin D → ℝ => phase n ξ V := by
  unfold phase; fun_prop

theorem continuous_zw (n : ℕ) (w : Fin D → ℤ) : Continuous fun ξ : Fin D → ℝ => zw n ξ w := by
  unfold zw; fun_prop

/-- `∫_{[-πn,πn]^D} e^{-i ξ·V/n} dξ = (2πn)^D [V = 0]`. -/
theorem integral_freqCube_phase (n : ℕ) (hn : 0 < n) (V : Fin D → ℤ) :
    ∫ ξ in freqCube D n, phase n ξ V =
      if V = 0 then ((2 * Real.pi * n : ℝ) : ℂ) ^ D else 0 := by
  simp_rw [phase_eq_prod]
  rw [freqCube, MeasureTheory.volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun a (x : ℝ) =>
      Complex.exp (-(I * (((x * (V a : ℝ)) / n : ℝ) : ℂ))))]
  simp_rw [integral_Icc_exp_int n hn]
  rw [Finset.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  simp only [Finset.mem_univ, true_implies, funext_iff, Pi.zero_apply]

theorem phase_mul_zw (n : ℕ) (ξ : Fin D → ℝ) (Z w : Fin D → ℤ) :
    phase n ξ Z * zw n ξ w = phase n ξ (Z - w) := by
  rw [← phase_add n ξ (Z - w) w, sub_add_cancel, mul_comm]

theorem Hcut_apply_mul_zw (n : ℕ) (ξ : Fin D → ℝ) (F : (Fin D → ℤ) → ℂ) (ψ : (Fin D → ℤ) →₀ ℂ)
    (Y w : Fin D → ℤ) :
    Hcut n ξ F ψ Y * zw n ξ w =
      ((n : ℂ) ^ D)⁻¹ * ∑ Z ∈ ψ.support, F (Y + Z) * ψ Z * phase n ξ (Z - w) := by
  rw [Hcut_apply, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [mul_assoc, phase_mul_zw]

theorem continuous_Hcut (n : ℕ) (F : (Fin D → ℤ) → ℂ) (ψ : (Fin D → ℤ) →₀ ℂ) (Y : Fin D → ℤ) :
    Continuous fun ξ : Fin D → ℝ => Hcut n ξ F ψ Y := by
  simp_rw [Hcut_apply]
  exact continuous_const.mul (continuous_finsetSum _ fun Z _ =>
    continuous_const.mul (continuous_phase n Z))

theorem integrableOn_freqCube {f : (Fin D → ℝ) → ℂ} (hf : Continuous f) (n : ℕ) :
    IntegrableOn f (freqCube D n) :=
  hf.continuousOn.integrableOn_compact (isCompact_freqCube D n)

/-- **Lattice Fourier inversion**:
`∫_{[-πn,πn]^D} H_ψ(Y, ξ) e^{i ξ·w/n} dξ = (2π)^D F(Y + w) ψ(w)`. -/
theorem integral_Hcut_mul_zw (n : ℕ) (hn : 0 < n) (F : (Fin D → ℤ) → ℂ)
    (ψ : (Fin D → ℤ) →₀ ℂ) (Y w : Fin D → ℤ) :
    ∫ ξ in freqCube D n, Hcut n ξ F ψ Y * zw n ξ w =
      ((2 * Real.pi : ℝ) : ℂ) ^ D * (F (Y + w) * ψ w) := by
  simp_rw [Hcut_apply_mul_zw]
  rw [integral_const_mul, integral_finsetSum (f := fun Z ξ => F (Y + Z) * ψ Z * phase n ξ (Z - w))
    _ fun Z _ => integrableOn_freqCube (continuous_const.mul (continuous_phase n (Z - w))) n]
  simp_rw [integral_const_mul, integral_freqCube_phase n hn, sub_eq_zero]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  split_ifs with hw
  · push_cast
    rw [mul_pow (2 * (Real.pi : ℂ)) (n : ℂ) D]
    field_simp
  · rw [Finsupp.notMem_support_iff.mp hw]
    simp

/-! ## Pointwise bounds from a frequency majorant -/

theorem zw_zero (n : ℕ) (ξ : Fin D → ℝ) : zw n ξ 0 = 1 := by
  simp [zw]

theorem norm_zw_sub_one_le (n : ℕ) (ξ : Fin D → ℝ) (w : Fin D → ℤ) :
    ‖zw n ξ w - 1‖ ≤ |∑ i, ξ i * (w i : ℝ)| / n := by
  rw [zw]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq ?_
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]

/-- An integrable majorant of `‖H_ψ(Y, ·)‖` on the frequency cube bounds `F(Y)`:
`‖F(Y)‖ ≤ (2π)^{-D} ∫ g` when `ψ(0) = 1`. -/
theorem norm_le_of_Hcut_le (n : ℕ) (hn : 0 < n) (F : (Fin D → ℤ) → ℂ)
    (ψ : (Fin D → ℤ) →₀ ℂ) (Y : Fin D → ℤ) (hψ : ψ 0 = 1) {g : (Fin D → ℝ) → ℝ}
    (hg : Integrable g) (hg0 : ∀ ξ, 0 ≤ g ξ)
    (hH : ∀ ξ ∈ freqCube D n, ‖Hcut n ξ F ψ Y‖ ≤ g ξ) :
    ‖F Y‖ ≤ ((2 * Real.pi) ^ D)⁻¹ * ∫ ξ, g ξ := by
  have hinv := integral_Hcut_mul_zw n hn F ψ Y 0
  simp only [zw_zero, mul_one, add_zero, hψ] at hinv
  have hb : ‖∫ ξ in freqCube D n, Hcut n ξ F ψ Y‖ ≤ ∫ ξ, g ξ :=
    (norm_integral_le_of_norm_le hg.integrableOn
      (ae_restrict_of_forall_mem (measurableSet_freqCube D n) hH)).trans
      (setIntegral_le_integral hg (Filter.Eventually.of_forall hg0))
  rw [hinv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.two_pi_pos] at hb
  have hpos : 0 < (2 * Real.pi) ^ D := pow_pos Real.two_pi_pos D
  rw [le_inv_mul_iff₀ hpos]
  linarith

/-- The first difference: `n ‖F(Y + w) - F(Y)‖ ≤ (2π)^{-D} ∫ g'` when `ψ(0) = ψ(w) = 1` and
`|ξ·w| ‖H_ψ(Y, ξ)‖ ≤ g'(ξ)` on the cube. -/
theorem norm_sub_le_of_Hcut_le (n : ℕ) (hn : 0 < n) (F : (Fin D → ℤ) → ℂ)
    (ψ : (Fin D → ℤ) →₀ ℂ) (Y w : Fin D → ℤ) (hψ0 : ψ 0 = 1) (hψw : ψ w = 1)
    {g : (Fin D → ℝ) → ℝ} (hg : Integrable g) (hg0 : ∀ ξ, 0 ≤ g ξ)
    (hH : ∀ ξ ∈ freqCube D n, |∑ i, ξ i * (w i : ℝ)| * ‖Hcut n ξ F ψ Y‖ ≤ g ξ) :
    (n : ℝ) * ‖F (Y + w) - F Y‖ ≤ ((2 * Real.pi) ^ D)⁻¹ * ∫ ξ, g ξ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hw := integral_Hcut_mul_zw n hn F ψ Y w
  have h0 := integral_Hcut_mul_zw n hn F ψ Y 0
  simp only [zw_zero, mul_one, add_zero, hψ0] at h0
  rw [hψw, mul_one] at hw
  have hsub : ∫ ξ in freqCube D n, Hcut n ξ F ψ Y * (zw n ξ w - 1) =
      ((2 * Real.pi : ℝ) : ℂ) ^ D * (F (Y + w) - F Y) := by
    simp_rw [mul_sub, mul_one]
    rw [integral_sub (integrableOn_freqCube (f := fun ξ => Hcut n ξ F ψ Y * zw n ξ w)
      ((continuous_Hcut n F ψ Y).mul (continuous_zw n w)) n)
      (integrableOn_freqCube (f := fun ξ => Hcut n ξ F ψ Y) (continuous_Hcut n F ψ Y) n), hw, h0]
  have hb : ‖∫ ξ in freqCube D n, Hcut n ξ F ψ Y * (zw n ξ w - 1)‖ ≤ ∫ ξ, g ξ / n := by
    refine (norm_integral_le_of_norm_le (hg.div_const _).integrableOn
      (ae_restrict_of_forall_mem (measurableSet_freqCube D n) fun ξ hξ => ?_)).trans
      (setIntegral_le_integral (hg.div_const _)
        (Filter.Eventually.of_forall fun ξ => div_nonneg (hg0 ξ) hnR.le))
    rw [norm_mul, le_div_iff₀ hnR]
    calc ‖Hcut n ξ F ψ Y‖ * ‖zw n ξ w - 1‖ * n
        ≤ ‖Hcut n ξ F ψ Y‖ * (|∑ i, ξ i * (w i : ℝ)| / n) * n := by
          gcongr; exact norm_zw_sub_one_le n ξ w
      _ = |∑ i, ξ i * (w i : ℝ)| * ‖Hcut n ξ F ψ Y‖ := by field_simp
      _ ≤ g ξ := hH ξ hξ
  rw [hsub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.two_pi_pos, integral_div] at hb
  have hpos : 0 < (2 * Real.pi) ^ D := pow_pos Real.two_pi_pos D
  rw [le_div_iff₀ hnR] at hb
  rw [le_inv_mul_iff₀ hpos]
  linarith

/-! ## The decay majorant -/

/-- `C max(1, ‖ξ‖/(C₀ q))^{-ηq}`, i.e. `C e^{-ηL}` with `L = q log max(1, ‖ξ‖/(C₀ q))`
(`‖ξ‖` the sup norm). -/
noncomputable def decayMajorant (C C₀ η : ℝ) (q : ℕ) (ξ : Fin D → ℝ) : ℝ :=
  C * (max 1 (‖ξ‖ / (C₀ * q))) ^ (-(η * q))

theorem decayMajorant_nonneg {C : ℝ} (hC : 0 ≤ C) (C₀ η : ℝ) (q : ℕ) (ξ : Fin D → ℝ) :
    0 ≤ decayMajorant C C₀ η q ξ :=
  mul_nonneg hC (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)

theorem continuous_decayMajorant (C C₀ η : ℝ) (q : ℕ) :
    Continuous (decayMajorant (D := D) C C₀ η q) := by
  unfold decayMajorant
  refine continuous_const.mul ((continuous_const.max (continuous_norm.div_const _)).rpow_const
    fun ξ => Or.inl ?_)
  exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'

/-- `(1 + ‖ξ‖) C max(1, ‖ξ‖/c)^{-p} ≤ C (1 + c)^p (1 + ‖ξ‖)^{-(p - 1)}` for `c > 0`, `p ≥ 0`. -/
theorem one_add_norm_mul_decayMajorant_le {C C₀ η : ℝ} {q : ℕ} (hC : 0 ≤ C) (hC₀ : 0 < C₀)
    (hq : 1 ≤ q) (hη : 0 < η) (ξ : Fin D → ℝ) :
    (1 + ‖ξ‖) * decayMajorant C C₀ η q ξ ≤
      C * (1 + C₀ * q) ^ (η * q) * (1 + ‖ξ‖) ^ (-(η * q - 1)) := by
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
  have hcomb : (1 + R) * (1 + R) ^ (-p) = (1 + R) ^ (-(p - 1)) := by
    rw [show -(p - 1) = 1 + -p by ring, Real.rpow_add h1R, Real.rpow_one]
  unfold decayMajorant
  calc (1 + R) * (C * (max 1 (R / c)) ^ (-p))
      ≤ (1 + R) * (C * ((1 + c) ^ p * (1 + R) ^ (-p))) := by
        rw [← hsplit]; gcongr
    _ = C * (1 + c) ^ p * ((1 + R) * (1 + R) ^ (-p)) := by ring
    _ = C * (1 + c) ^ p * (1 + R) ^ (-(p - 1)) := by rw [hcomb]

/-- `ξ ↦ (1 + ‖ξ‖) C max(1, ‖ξ‖/(C₀ q))^{-ηq}` is integrable on `ℝ^D` when `ηq > D + 1`. -/
theorem integrable_one_add_norm_mul_decayMajorant {C C₀ η : ℝ} {q : ℕ} (hC : 0 ≤ C)
    (hC₀ : 0 < C₀) (hq : 1 ≤ q) (hη : 0 < η) (hD : (D : ℝ) + 1 < η * q) :
    Integrable fun ξ : Fin D → ℝ => (1 + ‖ξ‖) * decayMajorant C C₀ η q ξ := by
  have hint : Integrable fun ξ : Fin D → ℝ => (1 + ‖ξ‖) ^ (-(η * q - 1)) :=
    integrable_one_add_norm (by rw [Module.finrank_fin_fun]; linarith)
  refine (hint.const_mul (C * (1 + C₀ * q) ^ (η * q))).mono' ?_ (Filter.Eventually.of_forall
    fun ξ => ?_)
  · exact ((continuous_const.add continuous_norm).mul
      (continuous_decayMajorant C C₀ η q)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (decayMajorant_nonneg hC C₀ η q ξ))]
    exact one_add_norm_mul_decayMajorant_le hC hC₀ hq hη ξ

/-! ## Flattened coordinates and the interface with the 3e owner -/

/-- `X : (ℤ³)^k` as a point of `ℤ^{k·3}` (through `finProdFinEquiv : Fin k × Fin 3 ≃ Fin (k*3)`). -/
def flatSite (k : ℕ) (X : Fin k → Site 3) : Fin (k * 3) → ℤ :=
  fun a => X (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2

/-- The inverse of `flatSite`. -/
def unflat (k : ℕ) (Y : Fin (k * 3) → ℤ) : Fin k → Site 3 :=
  fun i j => Y (finProdFinEquiv (i, j))

/-- Qiu's `F_n = normCorr 3 n k` in flattened coordinates, as a complex function. -/
noncomputable def flatCorr (n k : ℕ) (Y : Fin (k * 3) → ℤ) : ℂ :=
  (normCorr 3 n k (unflat k Y) : ℂ)

theorem unflat_flatSite (k : ℕ) (X : Fin k → Site 3) : unflat k (flatSite k X) = X := by
  funext i j
  simp [unflat, flatSite]

theorem unflat_flatSite_add_single (k : ℕ) (X : Fin k → Site 3) (i : Fin k) (j : Fin 3) :
    unflat k (flatSite k X + Pi.single (finProdFinEquiv (i, j)) 1) = X + unitStep i j := by
  funext i' j'
  simp only [unflat, flatSite, Pi.add_apply, Equiv.symm_apply_apply, unitStep]
  congr 1
  by_cases hi : i' = i
  · subst hi
    by_cases hj : j' = j
    · subst hj; simp
    · have : finProdFinEquiv (i', j') ≠ finProdFinEquiv (i', j) := by
        intro h; exact hj (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2
      simp [this, hj]
  · have : finProdFinEquiv (i', j') ≠ finProdFinEquiv (i, j) := by
      intro h; exact hi (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1
    simp [this, hi]

/-- **The frequency-side decay of `eq:rawdiff`** (what the 3e owner proves): about every pairwise
distinct `x₀`, for `n ≥ N₀` and `X/n` in the sup ball of radius `2 r`, some cutoff `ψ` equal to
one on the stencil box `|Z_a| ≤ 1` has `‖H_ψ(X, ξ)‖ ≤ C max(1, ‖ξ‖/(C₀ q))^{-ηq}` on
`[-πn, πn]^{3k}`, with `ηq > 3k + 1`. -/
def HcutDecay (k : ℕ) : Prop :=
  ∀ x₀ : Fin k → Fin 3 → ℝ, Pairwise (fun i i' => x₀ i ≠ x₀ i') →
    ∃ r > 0, ∃ C C₀ η : ℝ, ∃ q N₀ : ℕ,
      1 ≤ C ∧ 1 ≤ C₀ ∧ 0 < η ∧ (((k * 3 : ℕ) : ℝ) + 1 < η * q) ∧
      ∀ n ≥ N₀, ∀ X : Fin k → Site 3, (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r) →
        ∃ ψ : (Fin (k * 3) → ℤ) →₀ ℂ, (∀ Z : Fin (k * 3) → ℤ, (∀ a, |Z a| ≤ 1) → ψ Z = 1) ∧
          ∀ ξ ∈ freqCube (k * 3) n,
            ‖Hcut n ξ (flatCorr n k) ψ (flatSite k X)‖ ≤ decayMajorant C C₀ η q ξ

theorem abs_sum_mul_single_le {D : ℕ} (ξ : Fin D → ℝ) (a : Fin D) :
    |∑ i, ξ i * ((Pi.single a (1 : ℤ) : Fin D → ℤ) i : ℝ)| ≤ ‖ξ‖ := by
  have : ∑ i, ξ i * ((Pi.single a (1 : ℤ) : Fin D → ℤ) i : ℝ) = ξ a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [this, ← Real.norm_eq_abs]
  exact norm_le_pi_norm ξ a

/-- **Qiu's `eq:rawdiff` at `m = 0, 1` from the frequency-side decay**: `HcutDecay k` gives
`RawDiffBound 3 k`, the named hypothesis of `eq_defect`. -/
theorem rawDiffBound_of_hcutDecay {k : ℕ} (h : HcutDecay k) : RawDiffBound 3 k := by
  intro x₀ hx₀
  obtain ⟨r, hr, C, C₀, η, q, N₀, hC, hC₀, hη, hq, hdec⟩ := h x₀ hx₀
  have hq1 : 1 ≤ q := by
    by_contra hq0
    have : q = 0 := by omega
    subst this
    simp at hq
    linarith
  set G : (Fin (k * 3) → ℝ) → ℝ := fun ξ => (1 + ‖ξ‖) * decayMajorant C C₀ η q ξ
  have hG : Integrable G :=
    integrable_one_add_norm_mul_decayMajorant (by linarith) (by linarith) hq1 hη hq
  have hG0 : ∀ ξ, 0 ≤ G ξ := fun ξ =>
    mul_nonneg (by positivity) (decayMajorant_nonneg (by linarith) C₀ η q ξ)
  set K := ((2 * Real.pi) ^ (k * 3))⁻¹ * ∫ ξ, G ξ
  have hK : 0 ≤ K := mul_nonneg (inv_nonneg.mpr (pow_nonneg Real.two_pi_pos.le _))
    (integral_nonneg hG0)
  refine ⟨r, hr, K, hK, max N₀ 1, ?_, ?_⟩
  · intro n hn X hX
    have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one (le_of_max_le_right hn)
    obtain ⟨ψ, hψ, hH⟩ := hdec n (le_of_max_le_left hn) X hX
    have h0 := norm_le_of_Hcut_le n hn0 (flatCorr n k) ψ (flatSite k X)
      (hψ 0 fun a => by simp) hG hG0 fun ξ hξ => (hH ξ hξ).trans (by
        have := decayMajorant_nonneg (by linarith : (0 : ℝ) ≤ C) C₀ η q ξ
        simp only [G]; nlinarith [norm_nonneg ξ])
    rwa [flatCorr, unflat_flatSite, Complex.norm_real, Real.norm_eq_abs] at h0
  · intro n hn X i j hX _
    have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one (le_of_max_le_right hn)
    obtain ⟨ψ, hψ, hH⟩ := hdec n (le_of_max_le_left hn) X hX
    set w : Fin (k * 3) → ℤ := Pi.single (finProdFinEquiv (i, j)) 1
    have hw1 : ψ w = 1 := hψ w fun a => by
      simp only [w, Pi.single_apply]; split_ifs <;> simp
    have h1 := norm_sub_le_of_Hcut_le n hn0 (flatCorr n k) ψ (flatSite k X) w
      (hψ 0 fun a => by simp) hw1 hG hG0 fun ξ hξ => by
        have hdm := decayMajorant_nonneg (by linarith : (0 : ℝ) ≤ C) C₀ η q ξ
        calc |∑ a, ξ a * (w a : ℝ)| * ‖Hcut n ξ (flatCorr n k) ψ (flatSite k X)‖
            ≤ ‖ξ‖ * decayMajorant C C₀ η q ξ :=
              mul_le_mul (abs_sum_mul_single_le ξ _) (hH ξ hξ) (norm_nonneg _) (norm_nonneg _)
          _ ≤ G ξ := by simp only [G]; nlinarith
    rwa [flatCorr, flatCorr, unflat_flatSite_add_single, unflat_flatSite, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at h1

/-- **`eq:defect` from the frequency-side decay** (`d = 3`): `eq_defect` with its `RawDiffBound`
hypothesis discharged by `rawDiffBound_of_hcutDecay`. -/
theorem eq_defect_of_hcutDecay [MomentScales 3] {k : ℕ} (hdec : HcutDecay k)
    (hrot : MomentRotInv (by norm_num : 2 < 3) k)
    {K : Set (Fin k → Fin 3 → ℝ)} (hK : IsCompact K)
    (hKd : ∀ x ∈ K, Pairwise fun i i' => x i ≠ x i') (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in Filter.atTop, ∀ X Y : Fin k → Site 3, ∀ O : Matrix (Fin 3) (Fin 3) ℝ, IsOrth O →
      (fun i => scalePt (isingSubseq (by norm_num : 2 < 3) m) (X i)) ∈ K →
      (∀ i j, |(Y i j : ℝ) - O.mulVec (fun l => (X i l : ℝ)) j| ≤ R) →
      |normCorr 3 (isingSubseq (by norm_num : 2 < 3) m) k X -
        normCorr 3 (isingSubseq (by norm_num : 2 < 3) m) k Y| < ε :=
  eq_defect (by norm_num) (rawDiffBound_of_hcutDecay hdec) hrot hK hKd R hε

end StatMech.Ising.Scaling.RawDiffInversion
