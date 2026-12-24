/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.LayerSums
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fejér kernels on the momentum torus

`fejer M q = M⁻¹ |∑_{j < M} e^{i j q}|²`. Its Fourier coefficients are the tent
`tent M n = (M - |n|)₊ / M`, so for a summable `G : ℤ^d → ℝ` with cosine transform
`fourierCos G q = ∑ G x cos (q · x)`

`∫_{[-π, π]^d} ∏ fejer M (q i) * fourierCos G q = (2 π)^d ∑ G x ∏ tent M (x i)`

(`integral_fejer_mul_fourierCos`). We also use the bounds
`fejer M q ≥ M / 4` for `|q| ≤ 1 / M` and `∫_{-π}^{π} fejer M q |q|^{-s} ≤ C M^s` for `0 ≤ s < 1`
(`exists_integral_fejer_rpow_le`).
-/

@[expose] public section

namespace StatMech.Ising.Infrared.SlidingScale

open Finset MeasureTheory Filter Topology

/-- The Dirichlet sum `∑_{j < M} e^{i j q}`. -/
noncomputable def dirichlet (M : ℕ) (q : ℝ) : ℂ := ∑ j ∈ range M, Complex.exp (j * q * Complex.I)

/-- The Fejér kernel `M⁻¹ |∑_{j < M} e^{i j q}|²`. -/
noncomputable def fejer (M : ℕ) (q : ℝ) : ℝ := ‖dirichlet M q‖ ^ 2 / M

/-- The tent `(M - |n|)₊ / M`. -/
noncomputable def tent (M : ℕ) (n : ℤ) : ℝ := ((M - n.natAbs : ℕ) : ℝ) / M

lemma continuous_dirichlet (M : ℕ) : Continuous (dirichlet M) := by
  unfold dirichlet; fun_prop

lemma continuous_fejer (M : ℕ) : Continuous (fejer M) :=
  ((continuous_dirichlet M).norm.pow 2).div_const _

lemma fejer_nonneg (M : ℕ) (q : ℝ) : 0 ≤ fejer M q := by unfold fejer; positivity

lemma norm_dirichlet_le (M : ℕ) (q : ℝ) : ‖dirichlet M q‖ ≤ M := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ range M, ‖Complex.exp (j * q * Complex.I)‖ = 1 := fun j _ => by
    have := Complex.norm_exp_ofReal_mul_I (j * q)
    push_cast at this
    exact this
  rw [sum_congr rfl this]
  simp

lemma fejer_le (M : ℕ) (q : ℝ) : fejer M q ≤ M := by
  rcases M.eq_zero_or_pos with rfl | hM
  · simp [fejer]
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    rw [fejer, div_le_iff₀ hM', ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_dirichlet_le M q) 2

lemma norm_dirichlet_mul_le (M : ℕ) {q : ℝ} (hq : |q| ≤ Real.pi) :
    ‖dirichlet M q‖ * |q| ≤ Real.pi := by
  have hgeom : dirichlet M q * (Complex.exp (Complex.I * q) - 1) =
      Complex.exp (Complex.I * ((M * q : ℝ) : ℂ)) - 1 := by
    have h := geom_sum_mul (Complex.exp (Complex.I * q)) M
    rw [← Complex.exp_nat_mul] at h
    convert h using 2
    · unfold dirichlet
      refine sum_congr rfl fun j _ => ?_
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    · congr 1; push_cast; ring
  have h1 : ‖Complex.exp (Complex.I * ((M * q : ℝ) : ℂ)) - 1‖ ≤ 2 := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
    linarith [Real.abs_sin_le_one (M * q / 2)]
  have h2 : 2 / Real.pi * |q| ≤ ‖Complex.exp (Complex.I * q) - 1‖ := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
    have h3 : |q / 2| ≤ Real.pi / 2 := by rw [abs_div, abs_two]; linarith
    have h4 := Real.mul_abs_le_abs_sin h3
    rw [abs_div, abs_two] at h4
    linarith
  rw [← hgeom, norm_mul] at h1
  have h5 := (mul_le_mul_of_nonneg_left h2 (norm_nonneg (dirichlet M q))).trans h1
  have hpi := Real.pi_pos
  have h6 : ‖dirichlet M q‖ * (2 / Real.pi * |q|) = 2 * (‖dirichlet M q‖ * |q|) / Real.pi := by ring
  rw [h6, div_le_iff₀ hpi] at h5
  linarith

lemma fejer_ge {M : ℕ} (hM : 0 < M) {q : ℝ} (hq : |q| ≤ 1 / M) : (M : ℝ) / 4 ≤ fejer M q := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hre : (M : ℝ) / 2 ≤ (dirichlet M q).re := by
    unfold dirichlet
    rw [Complex.re_sum]
    have h : ∀ j ∈ range M, (1 : ℝ) / 2 ≤ (Complex.exp (j * q * Complex.I)).re := fun j hj => by
      have e := Complex.exp_ofReal_mul_I_re (j * q)
      push_cast at e
      rw [e]
      have hj' : (j : ℝ) ≤ M := by exact_mod_cast (mem_range.mp hj).le
      have h1 : |(j : ℝ) * q| ≤ 1 := by
        rw [abs_mul, Nat.abs_cast]
        calc (j : ℝ) * |q| ≤ M * (1 / M) := mul_le_mul hj' hq (abs_nonneg _) hM'.le
          _ = 1 := by field_simp
      have h2 := Real.one_sub_sq_div_two_le_cos (x := j * q)
      have h3 : ((j : ℝ) * q) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr h1
      linarith
    have := card_nsmul_le_sum _ _ _ h
    rw [card_range, nsmul_eq_mul] at this
    linarith
  have h1 : (M : ℝ) / 2 ≤ ‖dirichlet M q‖ := hre.trans (Complex.re_le_norm _)
  rw [fejer, le_div_iff₀ hM']
  nlinarith

/-- `fejer M q ≤ 2 π² M / (1 + (M q)²)` on `[-π, π]`. -/
lemma fejer_le_lorentz {M : ℕ} (hM : 0 < M) {q : ℝ} (hq : |q| ≤ Real.pi) :
    fejer M q ≤ 2 * Real.pi ^ 2 * M * (1 + (M * q) ^ 2)⁻¹ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hpi : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h1 : fejer M q ≤ M := fejer_le M q
  have h2 : fejer M q * (M * q) ^ 2 ≤ Real.pi ^ 2 * M := by
    have h3 := pow_le_pow_left₀ (by positivity) (norm_dirichlet_mul_le M hq) 2
    have : fejer M q * (M * q) ^ 2 = (‖dirichlet M q‖ * |q|) ^ 2 * M := by
      rw [fejer, mul_pow _ |q|, sq_abs]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right h3 hM'.le
  nlinarith

/-! ### Singular integrals -/

/-- `|u| ^ (-s) / (1 + u²)` is integrable for `0 ≤ s < 1`. -/
lemma integrable_rpow_lorentz {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    Integrable fun u : ℝ => |u| ^ (-s) * (1 + u ^ 2)⁻¹ := by
  let h : ℝ → ℝ := (Set.Ioc (0 : ℝ) 1).indicator fun u => u ^ (-s)
  have hh : Integrable h := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    have := intervalIntegral.intervalIntegrable_rpow' (r := -s) (by linarith) (a := 0) (b := 1)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp this
  refine Integrable.mono' ((hh.add hh.comp_neg).add integrable_inv_one_add_sq) ?_ ?_
  · exact ((measurable_norm.pow_const _).mul (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun u => ?_
    have hnn : ∀ v, 0 ≤ h v := fun v => Set.indicator_nonneg (fun x hx => by
      have := hx.1; positivity) v
    have hinv : (1 + u ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg u])
    have hinv0 : 0 ≤ (1 + u ^ 2)⁻¹ := by positivity
    have hr0 : 0 ≤ |u| ^ (-s) := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg hr0 hinv0)]
    simp only [Pi.add_apply]
    rcases le_or_gt |u| 1 with hu | hu
    · rcases lt_trichotomy u 0 with hu0 | rfl | hu0
      · have : h (-u) = |u| ^ (-s) := by
          rw [abs_of_neg hu0] at hu ⊢
          exact Set.indicator_of_mem (s := Set.Ioc (0 : ℝ) 1) ⟨by linarith, hu⟩ _
        nlinarith [hnn u, mul_le_of_le_one_right hr0 hinv]
      · have : |(0 : ℝ)| ^ (-s) ≤ 1 := by
          rw [abs_zero]
          rcases eq_or_ne s 0 with rfl | hs
          · simp
          · rw [Real.zero_rpow (by simpa using hs)]; exact zero_le_one
        have h4 := mul_le_mul_of_nonneg_right this hinv0
        linarith [hnn 0, hnn (-0)]
      · have : h u = |u| ^ (-s) := by
          rw [abs_of_pos hu0] at hu ⊢
          exact Set.indicator_of_mem (s := Set.Ioc (0 : ℝ) 1) ⟨hu0, hu⟩ _
        nlinarith [hnn (-u), mul_le_of_le_one_right hr0 hinv]
    · have : |u| ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu.le (by linarith)
      have h4 := mul_le_mul_of_nonneg_right this hinv0
      linarith [hnn u, hnn (-u)]

/-- One momentum coordinate: Lebesgue measure on `(-π, π]`. -/
noncomputable def momMeasure : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)

instance : IsFiniteMeasure momMeasure := by
  unfold momMeasure
  exact ⟨by simp⟩

lemma ae_momMeasure : ∀ᵐ q ∂momMeasure, |q| ≤ Real.pi := by
  unfold momMeasure
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
  exact abs_le.mpr ⟨hq.1.le, hq.2⟩

lemma fejer_rpow_le {M : ℕ} (hM : 0 < M) {s : ℝ} {q : ℝ} (hq : |q| ≤ Real.pi) :
    fejer M q * |q| ^ (-s) ≤ 2 * Real.pi ^ 2 * M * (M : ℝ) ^ s *
      (|(M : ℝ) * q| ^ (-s) * (1 + (M * q) ^ 2)⁻¹) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := mul_le_mul_of_nonneg_right (fejer_le_lorentz hM hq)
    (Real.rpow_nonneg (abs_nonneg q) (-s))
  refine h1.trans_eq ?_
  rw [abs_mul, Nat.abs_cast, Real.mul_rpow hM'.le (abs_nonneg q)]
  have : (M : ℝ) ^ s * (M : ℝ) ^ (-s) = 1 := by
    rw [← Real.rpow_add hM', add_neg_cancel, Real.rpow_zero]
  linear_combination (-(2 * Real.pi ^ 2 * M * (1 + (M * q) ^ 2)⁻¹ * |q| ^ (-s))) * this

lemma integrable_fejer_rpow {M : ℕ} (hM : 0 < M) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    Integrable (fun q => fejer M q * |q| ^ (-s)) momMeasure := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hg := ((integrable_rpow_lorentz h0 h1).comp_mul_left' hM').const_mul
    (2 * Real.pi ^ 2 * M * (M : ℝ) ^ s)
  refine Integrable.mono' (hg.mono_measure Measure.restrict_le_self) ?_ ?_
  · exact ((continuous_fejer M).measurable.mul (measurable_norm.pow_const _)).aestronglyMeasurable
  · filter_upwards [ae_momMeasure] with q hq
    rw [Real.norm_of_nonneg (mul_nonneg (fejer_nonneg _ _) (by positivity))]
    exact fejer_rpow_le hM hq

/-- **Singular moments of the Fejér kernel**: `∫_{-π}^{π} fejer M q |q| ^ (-s) dq ≤ C M ^ s`. -/
theorem exists_integral_fejer_rpow_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 0 < M →
      ∫ q, fejer M q * |q| ^ (-s) ∂momMeasure ≤ C * (M : ℝ) ^ s := by
  set K := ∫ u : ℝ, |u| ^ (-s) * (1 + u ^ 2)⁻¹ with hK
  have hK0 : 0 ≤ K := integral_nonneg fun u => by positivity
  refine ⟨2 * Real.pi ^ 2 * (K + 1), by positivity, fun M hM => ?_⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hg := ((integrable_rpow_lorentz h0 h1).comp_mul_left' hM'.ne').const_mul
    (2 * Real.pi ^ 2 * M * (M : ℝ) ^ s)
  have hg0 : ∀ q : ℝ, 0 ≤ 2 * Real.pi ^ 2 * M * (M : ℝ) ^ s *
      (|(M : ℝ) * q| ^ (-s) * (1 + (M * q) ^ 2)⁻¹) := fun q => by positivity
  calc ∫ q, fejer M q * |q| ^ (-s) ∂momMeasure
      ≤ ∫ q, 2 * Real.pi ^ 2 * M * (M : ℝ) ^ s *
          (|(M : ℝ) * q| ^ (-s) * (1 + (M * q) ^ 2)⁻¹) ∂momMeasure := by
        refine integral_mono_ae (integrable_fejer_rpow hM h0 h1)
          (hg.mono_measure Measure.restrict_le_self) ?_
        filter_upwards [ae_momMeasure] with q hq
        exact fejer_rpow_le hM hq
    _ ≤ ∫ q : ℝ, 2 * Real.pi ^ 2 * M * (M : ℝ) ^ s *
          (|(M : ℝ) * q| ^ (-s) * (1 + (M * q) ^ 2)⁻¹) :=
        integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hg0) hg
    _ = 2 * Real.pi ^ 2 * K * (M : ℝ) ^ s := by
        rw [integral_const_mul,
          Measure.integral_comp_mul_left (fun u : ℝ => |u| ^ (-s) * (1 + u ^ 2)⁻¹) (M : ℝ),
          abs_of_pos (inv_pos.mpr hM'), smul_eq_mul, ← hK]
        field_simp
    _ ≤ 2 * Real.pi ^ 2 * (K + 1) * (M : ℝ) ^ s := by gcongr; linarith

/-! ### Fourier coefficients -/

lemma integral_exp_int (m : ℤ) :
    ∫ q, Complex.exp (m * q * Complex.I) ∂momMeasure = if m = 0 then 2 * (Real.pi : ℂ) else 0 := by
  unfold momMeasure
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with hm
  · subst hm
    simp
    ring
  · have hc : (m : ℂ) * Complex.I ≠ 0 := by simp [hm]
    have : ∀ q : ℝ, Complex.exp (m * q * Complex.I) = Complex.exp (m * Complex.I * q) := fun q => by
      congr 1; ring
    simp_rw [this]
    rw [integral_exp_mul_complex hc, div_eq_zero_iff]
    left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨m, by push_cast; ring⟩

lemma card_pairs (M : ℕ) (n : ℤ) :
    ∑ j ∈ range M, ∑ l ∈ range M, (if (j : ℤ) - l + n = 0 then (1 : ℂ) else 0) =
      ((M - n.natAbs : ℕ) : ℂ) := by
  have h1 : ∀ j ∈ range M, ∑ l ∈ range M, (if (j : ℤ) - l + n = 0 then (1 : ℂ) else 0) =
      if 0 ≤ (j : ℤ) + n ∧ (j : ℤ) + n < M then 1 else 0 := fun j _ => by
    split_ifs with h
    · rw [sum_eq_single ((j : ℤ) + n).toNat]
      · rw [ite_eq_left]; omega
      · intro l _ hl; rw [ite_eq_right]; omega
      · intro hl; rw [mem_range] at hl; omega
    · refine sum_eq_zero fun l hl => ?_
      rw [mem_range] at hl
      rw [ite_eq_right]; omega
  rw [sum_congr rfl h1, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have : ({j ∈ range M | 0 ≤ (j : ℤ) + n ∧ (j : ℤ) + n < M} : Finset ℕ) =
      Ico (-n).toNat (min M ((M : ℤ) - n).toNat) := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico, lt_min_iff]
    omega
  rw [this, Nat.card_Ico]
  omega

/-- The Fourier coefficients of the Fejér kernel. -/
lemma integral_fejer_mul_exp (M : ℕ) (n : ℤ) :
    ∫ q, (fejer M q : ℂ) * Complex.exp (n * q * Complex.I) ∂momMeasure =
      2 * (Real.pi : ℂ) * tent M n := by
  have h1 : ∀ q : ℝ, (fejer M q : ℂ) * Complex.exp (n * q * Complex.I) =
      (M : ℂ)⁻¹ * ∑ j ∈ range M, ∑ l ∈ range M,
        Complex.exp (((j : ℤ) - l + n : ℤ) * q * Complex.I) := fun q => by
    have h2 : ((‖dirichlet M q‖ ^ 2 : ℝ) : ℂ) =
        dirichlet M q * (starRingEnd ℂ) (dirichlet M q) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h3 : (starRingEnd ℂ) (dirichlet M q) =
        ∑ l ∈ range M, Complex.exp (-(l * q * Complex.I)) := by
      unfold dirichlet
      rw [map_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [← Complex.exp_conj]
      simp
    rw [fejer, Complex.ofReal_div, h2, h3, dirichlet, sum_mul_sum, div_eq_inv_mul, mul_assoc,
      sum_mul, Complex.ofReal_natCast]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun l _ => ?_
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hi : ∀ m : ℤ, Integrable (fun q : ℝ => Complex.exp (m * q * Complex.I)) momMeasure :=
    fun m => by
      refine Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun q => ?_)
      have := Complex.norm_exp_ofReal_mul_I (m * q)
      push_cast at this
      exact this.le
  simp_rw [h1]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hi _]
  simp_rw [integral_finsetSum _ fun l _ => hi _, integral_exp_int]
  have h4 : ∀ j l : ℕ, (if (j : ℤ) - l + n = 0 then 2 * (Real.pi : ℂ) else 0) =
      2 * (Real.pi : ℂ) * if (j : ℤ) - l + n = 0 then (1 : ℂ) else 0 := fun j l => by
    split_ifs <;> simp
  simp_rw [h4, ← mul_sum]
  rw [card_pairs, tent]
  push_cast
  ring

/-! ### Several dimensions -/

variable {d : ℕ}

/-- The cosine transform `∑_x G x cos (q · x)`. -/
noncomputable def fourierCos (G : (Fin d → ℤ) → ℝ) (q : Fin d → ℝ) : ℝ :=
  ∑' x, G x * Real.cos (dotZ q x)

/-- Lebesgue measure on the momentum cube `(-π, π]^d`. -/
noncomputable def momCube (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ => momMeasure

instance : IsFiniteMeasure (momCube d) := by unfold momCube; infer_instance

lemma continuous_dotZ (x : Fin d → ℤ) : Continuous fun q : Fin d → ℝ => dotZ q x := by
  unfold dotZ; fun_prop

lemma continuous_prod_fejer (M : ℕ) : Continuous fun q : Fin d → ℝ => ∏ i, fejer M (q i) :=
  continuous_finsetProd _ fun i _ => (continuous_fejer M).comp (continuous_apply i)

lemma prod_fejer_nonneg (M : ℕ) (q : Fin d → ℝ) : 0 ≤ ∏ i, fejer M (q i) :=
  prod_nonneg fun _ _ => fejer_nonneg _ _

lemma prod_fejer_le (M : ℕ) (q : Fin d → ℝ) : ∏ i, fejer M (q i) ≤ (M : ℝ) ^ d := by
  refine (prod_le_prod₀ (fun i _ => fejer_nonneg _ _) fun i _ => fejer_le M (q i)).trans ?_
  simp

lemma integral_fejer_mul_cos (M : ℕ) (x : Fin d → ℤ) :
    ∫ q, (∏ i, fejer M (q i)) * Real.cos (dotZ q x) ∂(momCube d) =
      (2 * Real.pi) ^ d * ∏ i, tent M (x i) := by
  let f : Fin d → ℝ → ℂ := fun i q => (fejer M q : ℂ) * Complex.exp (x i * q * Complex.I)
  have hf : ∀ i, Integrable (f i) momMeasure := fun i => by
    refine Integrable.of_bound (C := M) ?_ (Eventually.of_forall fun q => ?_)
    · have := continuous_fejer M
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · have := Complex.norm_exp_ofReal_mul_I (x i * q)
      push_cast at this
      rw [norm_mul, this, mul_one, Complex.norm_real, Real.norm_of_nonneg (fejer_nonneg _ _)]
      exact fejer_le M q
  have h1 : ∀ q : Fin d → ℝ, (∏ i, fejer M (q i)) * Real.cos (dotZ q x) =
      Complex.reCLM (∏ i, f i (q i)) := fun q => by
    simp only [f, prod_mul_distrib, ← Complex.exp_sum, Complex.reCLM_apply]
    rw [← Complex.ofReal_prod, Complex.re_ofReal_mul]
    congr 1
    rw [← Complex.exp_ofReal_mul_I_re, dotZ]
    congr 2
    push_cast
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [h1]
  rw [momCube, Complex.reCLM.integral_comp_comm (Integrable.fintype_prod hf),
    integral_fintype_prod_eq_prod f]
  simp only [f, integral_fejer_mul_exp, prod_mul_distrib (f := fun _ => 2 * (Real.pi : ℂ)),
    prod_const, card_univ, Fintype.card_fin, Complex.reCLM_apply]
  rw [← Complex.ofReal_prod, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Fejér means**: `∫ ∏ fejer M (q i) Ĝ(q) dq = (2 π)^d ∑ G x ∏ tent M (x i)`. -/
theorem integral_fejer_mul_fourierCos {G : (Fin d → ℤ) → ℝ} (hG : Summable G) (M : ℕ) :
    ∫ q, (∏ i, fejer M (q i)) * fourierCos G q ∂(momCube d) =
      (2 * Real.pi) ^ d * ∑' x, G x * ∏ i, tent M (x i) := by
  let F : (Fin d → ℤ) → (Fin d → ℝ) → ℝ := fun x q =>
    G x * ((∏ i, fejer M (q i)) * Real.cos (dotZ q x))
  have hbd : ∀ x q, ‖F x q‖ ≤ |G x| * (M : ℝ) ^ d := fun x q => by
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (prod_fejer_nonneg M q)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (mul_le_of_le_one_right (prod_fejer_nonneg M q) (Real.abs_cos_le_one _)).trans
      (prod_fejer_le M q)
  have hFi : ∀ x, Integrable (F x) (momCube d) := fun x => by
    refine Integrable.of_bound (C := |G x| * (M : ℝ) ^ d) ?_ (Eventually.of_forall (hbd x))
    have h1 := continuous_prod_fejer (d := d) M
    have h2 := continuous_dotZ x
    exact Continuous.aestronglyMeasurable (by fun_prop)
  have hsum : Summable fun x => ∫ q, ‖F x q‖ ∂(momCube d) := by
    refine Summable.of_nonneg_of_le (fun x => integral_nonneg fun q => norm_nonneg _) (fun x => ?_)
      ((hG.abs.mul_right ((M : ℝ) ^ d)).mul_right ((momCube d).real Set.univ))
    refine (integral_mono (hFi x).norm (integrable_const _) (hbd x)).trans_eq ?_
    rw [integral_const, smul_eq_mul, mul_comm]
  have hH := (hasSum_integral_of_summable_integral_norm hFi hsum).tsum_eq
  have h1 : ∀ x, ∫ q, F x q ∂(momCube d) = (2 * Real.pi) ^ d * (G x * ∏ i, tent M (x i)) :=
    fun x => by rw [integral_const_mul, integral_fejer_mul_cos]; ring
  simp_rw [h1] at hH
  rw [tsum_mul_left] at hH
  rw [hH]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [F, fourierCos]
  rw [← tsum_mul_left]
  exact tsum_congr fun x => by ring

lemma tent_nonneg (M : ℕ) (n : ℤ) : 0 ≤ tent M n := by unfold tent; positivity

lemma tent_le_one (M : ℕ) (n : ℤ) : tent M n ≤ 1 := by
  unfold tent
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast Nat.sub_le _ _

lemma tent_eq_zero {M : ℕ} {n : ℤ} (h : (M : ℤ) ≤ |n|) : tent M n = 0 := by
  unfold tent
  rw [Int.abs_eq_natAbs] at h
  rw [show M - n.natAbs = 0 by omega]
  simp

lemma half_le_tent {L : ℕ} (hL : 0 < L) {n : ℤ} (h : |n| ≤ L) : 1 / 2 ≤ tent (2 * L) n := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  unfold tent
  rw [Int.abs_eq_natAbs] at h
  have h1 : L ≤ 2 * L - n.natAbs := by omega
  have h2 : (L : ℝ) ≤ ((2 * L - n.natAbs : ℕ) : ℝ) := by exact_mod_cast h1
  rw [div_le_div_iff₀ (by norm_num) (by push_cast; linarith)]
  push_cast
  linarith

end StatMech.Ising.Infrared.SlidingScale
