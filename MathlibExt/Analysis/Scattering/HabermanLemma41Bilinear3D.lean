/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemma33Strichartz3D

/-!
# Haberman's Lemma 4.1 on `ℝ³` (AH81, rung 4a)

Fourth layer of B. Haberman, *Uniqueness in Calderón's problem for conductivities with unbounded
gradient*, Forum Math. Sigma **3** (2015) e2 (arXiv:1410.2201), on top of
`HabermanLemma33Strichartz3D` (rung 3, same namespace).

`Q_l u = 𝓕⁻ (1_{E_l} û)` with `E_l = {l/2 < m(2πξ) ≤ l}` (`habShell`, `habQ`), on the dyadic ladder
`l_j = τ/(8·2^j)` (`habLev`). At `n = 3`, `θ = 0`, `q = 6`, `s = 1`, Lemma 4.1's two sums (17)
(`ν < λ`, weight `(ν/λ)^{1/3}`) and (18) (`ν ≥ λ`, weight `1`) are proved together as
`habLemma41`, with weight `min(1, (ν/λ)^{1/3})`:

`Σ_{μ ≤ ν} w(ν) ‖Q_μ u‖₆ ‖Q_ν v‖₂ ≤ C λ⁻¹ (λ/τ)^{17/24} ‖u‖_{X^{1/2}_ζ} ‖v‖_{X^{1/2}_ζ}`.

The paper's `α` is `2/3` (from the Stein–Tomas gain `1/3`); here `α = 17/24` comes from the gain
`5/24` of rung 3's (12). Any `α > 0` is what Lemma 4.2 needs. No `λ ≤ 100τ` restriction is used.

Route: (12) gives `‖Q_μ u‖₆ ≲ (μ/τ)^{5/24} ‖Q_μ u‖_X`, Plancherel and `|p_ζ| ≥ τν/2` give
`‖Q_ν v‖₂ ≤ (2/(τν))^{1/2} ‖Q_ν v‖_X`; the pair weight is `≲ 2^{-5k/24} λ⁻¹ (λ/τ)^{17/24}` for
`μ = 2^{-k} ν` (`habPair_le`); a Schur test (`tsum_tsum_geom_mul_le`) and the orthogonality
`Σ_j ‖Q_{l_j} u‖²_X ≤ ‖u‖²_X` (`tsum_habQX_le`) finish.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set Real FourierTransform
open scoped ENNReal SchwartzMap

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The dyadic modulation shell `E_l = {l/2 < m(2πξ) ≤ l}` (frequency side). -/
def habShell (τ : ℝ) (F : HabFrame) (l : ℝ) : Set R3 :=
  {ξ | l / 2 < habMod τ F (freq ξ) ∧ habMod τ F (freq ξ) ≤ l}

/-- `Q_l u = 𝓕⁻ (1_{E_l} û)`. -/
def habQ (τ : ℝ) (F : HabFrame) (l : ℝ) (u : 𝓢(R3, ℂ)) : R3 → ℂ :=
  𝓕⁻ ((habShell τ F l).indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))

/-- `‖Q_l u‖²_{X^{1/2}_ζ}`. -/
def habQX (τ : ℝ) (F : HabFrame) (l : ℝ) (u : 𝓢(R3, ℂ)) : ℝ≥0∞ :=
  habXHat τ F (1 / 2) ((habShell τ F l).indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))

/-- The dyadic ladder `τ/8, τ/16, …`. -/
def habLev (τ : ℝ) (j : ℕ) : ℝ := τ / (8 * 2 ^ j)

theorem measurableSet_habShell (τ : ℝ) (F : HabFrame) (l : ℝ) :
    MeasurableSet (habShell τ F l) :=
  (measurableSet_lt measurable_const (continuous_habMod τ F).measurable).inter
    (measurableSet_le (continuous_habMod τ F).measurable measurable_const)

theorem eLpNorm_habQ_six_le {τ l : ℝ} (hτ : 0 < τ) (hl : 0 < l) (h8 : 8 * l ≤ τ) (F : HabFrame)
    (u : 𝓢(R3, ℂ)) :
    eLpNorm (habQ τ F l u) 6 volume ≤
      ENNReal.ofReal ((16 * (l / τ) ^ (5 / 4 : ℝ)) ^ (1 / 6 : ℝ)) *
        habQX τ F l u ^ (1 / 2 : ℝ) := by
  have hS := measurableSet_habShell τ F l
  set H : 𝓢(R3, ℂ) := 𝓕 u
  have h := habLemma33_12 hτ hl h8 F (H.continuous.measurable.indicator hS)
    (H.integrable.indicator hS) ((H.memLp 2).indicator hS.nullMeasurableSet) (fun ξ h0 => by
      by_contra hc; exact h0 (indicator_of_notMem hc _))
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  exact le_of_pow_six_le h

theorem eLpNorm_fourierInv_two_eq {f : R3 → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    eLpNorm (𝓕⁻ f) 2 volume = eLpNorm f 2 volume := by
  have hmp : MeasurePreserving (fun x : R3 => -x) volume volume := Measure.measurePreserving_neg _
  rw [Real.fourierInv_eq_fourier_comp_neg,
    eLpNorm_fourier_two_eq h₁.comp_neg (h₂.comp_measurePreserving hmp),
    ← eLpNorm_comp_measurePreserving (g := f) h₁.1 hmp]
  rfl

theorem eLpNorm_habQ_two_le {τ l : ℝ} (hτ : 0 < τ) (hl : 0 < l) (h8 : 8 * l ≤ τ) (F : HabFrame)
    (u : 𝓢(R3, ℂ)) :
    eLpNorm (habQ τ F l u) 2 volume ≤
      ENNReal.ofReal (2 / (τ * l)) ^ (1 / 2 : ℝ) * habQX τ F l u ^ (1 / 2 : ℝ) := by
  have hS := measurableSet_habShell τ F l
  set H : 𝓢(R3, ℂ) := 𝓕 u
  set G := (habShell τ F l).indicator ⇑H
  have hG1 : Integrable G := H.integrable.indicator hS
  have hG2 : MemLp G 2 := (H.memLp 2).indicator hS.nullMeasurableSet
  rw [habQ, eLpNorm_fourierInv_two_eq hG1 hG2]
  have hL2 : eLpNorm G 2 volume ^ 2 ≤ ENNReal.ofReal (2 / (τ * l)) * habQX τ F l u := by
    rw [eLpNorm_two_pow hG1.1, habQX, habXHat, two_mul_half,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    by_cases h0 : G ξ = 0
    · simp [h0]
    have hξ : ξ ∈ habShell τ F l := by by_contra hc; exact h0 (indicator_of_notMem hc _)
    have hp := habSym_norm_ge hτ hl h8 F hξ.1 hξ.2
    have h1le : 1 ≤ ENNReal.ofReal (2 / (τ * l)) *
        (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) ^ (1 : ℝ) := by
      rw [ENNReal.rpow_one]
      calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (2 / (τ * l) * ‖habSym τ F (freq ξ)‖) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
        _ = ENNReal.ofReal (2 / (τ * l)) * ‖habSym τ F (freq ξ)‖ₑ := by
            rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
        _ ≤ _ := mul_le_mul' le_rfl le_self_add
    calc ‖G ξ‖ₑ ^ 2 = 1 * ‖G ξ‖ₑ ^ 2 := (one_mul _).symm
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul' h1le le_rfl
  have := ENNReal.rpow_le_rpow hL2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    at this
  norm_num at this
  exact this


theorem habLev_succ (τ : ℝ) (j : ℕ) : habLev τ (j + 1) = habLev τ j / 2 := by
  simp only [habLev]; field_simp; ring

theorem habLev_pos {τ : ℝ} (hτ : 0 < τ) (j : ℕ) : 0 < habLev τ j := by
  unfold habLev; positivity

theorem eight_habLev_le {τ : ℝ} (hτ : 0 < τ) (j : ℕ) : 8 * habLev τ j ≤ τ := by
  unfold habLev
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  nlinarith

/-- The dyadic shells are pairwise disjoint. -/
theorem habShell_disjoint {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (habShell τ F (habLev τ i)) (habShell τ F (habLev τ j)) := by
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 h) hij.symm)).symm
  rw [Set.disjoint_left]
  rintro ξ ⟨h1, -⟩ ⟨-, h2⟩
  have hmono : habLev τ j ≤ habLev τ (i + 1) := by
    unfold habLev
    apply div_le_div_of_nonneg_left hτ.le (by positivity)
    have : (2 : ℝ) ^ (i + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) h
    linarith
  rw [habLev_succ] at hmono
  linarith

/-- **Orthogonality**: `Σ_j ‖Q_{l_j} u‖²_X ≤ ‖u‖²_X`. -/
theorem tsum_habQX_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (u : 𝓢(R3, ℂ)) :
    ∑' j, habQX τ F (habLev τ j) u ≤ habX τ F (1 / 2) u := by
  set w : R3 → ℝ≥0∞ := fun ξ => (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) ^ (2 * (1 / 2 : ℝ))
  have hpt : ∀ j ξ, (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) ^ (2 * (1 / 2 : ℝ)) *
      ‖(habShell τ F (habLev τ j)).indicator ⇑(𝓕 u : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 =
      (habShell τ F (habLev τ j)).indicator (fun ξ => w ξ * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2) ξ := by
    intro j ξ
    by_cases h : ξ ∈ habShell τ F (habLev τ j) <;> simp [h, w]
  simp only [habQX, habX, habXHat]
  simp_rw [hpt]
  rw [← lintegral_tsum fun j => ((by
      have : Measurable fun ξ => w ξ * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 := by
        have hp : Measurable fun ξ => ‖habSym τ F (freq ξ)‖ₑ := by
          unfold habSym freq; fun_prop
        exact ((hp.add measurable_const).pow_const _).mul
          ((𝓕 u : 𝓢(R3, ℂ)).continuous.eNorm.measurable.pow_const 2)
      exact this : Measurable fun ξ => w ξ * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2).indicator
        (measurableSet_habShell τ F _)).aemeasurable]
  refine lintegral_mono fun ξ => ?_
  by_cases hξ : ∃ j, ξ ∈ habShell τ F (habLev τ j)
  · obtain ⟨j, hj⟩ := hξ
    rw [tsum_eq_single j fun i hi => indicator_of_notMem
      (Set.disjoint_left.1 (habShell_disjoint hτ F hi).symm hj) _, indicator_of_mem hj]
  · push Not at hξ
    simp [indicator_of_notMem (hξ _)]


theorem habLev_add (τ : ℝ) (j k : ℕ) : habLev τ (j + k) = habLev τ j * (1 / 2) ^ k := by
  simp only [habLev, pow_add, one_div_pow]; field_simp

/-- The pair weight of Lemma 4.1 at `n = 3`: for `μ = ν 2^{-k} ≤ ν`,
`min(1,(ν/λ)^{1/3}) · c₆(μ) · c₂(ν) ≤ 3 · 2^{-5k/24} · λ⁻¹ (λ/τ)^{17/24}`, where
`c₆(μ) = (16 (μ/τ)^{5/4})^{1/6}` comes from (12) and `c₂(ν) = (2/(τν))^{1/2}` from Plancherel. -/
theorem habPair_le {τ lam ν : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hν : 0 < ν) (k : ℕ) :
    min 1 ((ν / lam) ^ (1 / 3 : ℝ)) * (16 * (ν * (1 / 2) ^ k / τ) ^ (5 / 4 : ℝ)) ^ (1 / 6 : ℝ) *
      (2 / (τ * ν)) ^ (1 / 2 : ℝ) ≤
      3 * ((1 / 2 : ℝ) ^ (5 / 24 : ℝ)) ^ k * (lam⁻¹ * (lam / τ) ^ (17 / 24 : ℝ)) := by
  have h2k : (0 : ℝ) < (1 / 2) ^ k := by positivity
  -- split off the numerical constants
  have hA : (16 * (ν * (1 / 2) ^ k / τ) ^ (5 / 4 : ℝ)) ^ (1 / 6 : ℝ) =
      16 ^ (1 / 6 : ℝ) * ((1 / 2 : ℝ) ^ (5 / 24 : ℝ)) ^ k * (ν / τ) ^ (5 / 24 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
      show ν * (1 / 2) ^ k / τ = (1 / 2) ^ k * (ν / τ) by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num; ring_nf
  have hB : (2 / (τ * ν)) ^ (1 / 2 : ℝ) = 2 ^ (1 / 2 : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  have h16 : (16 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
    rw [show (2 : ℝ) = (2 ^ (6 : ℝ)) ^ (1 / 6 : ℝ) by rw [← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have hs2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
  -- the scale part, via logarithms
  have hW : min 1 ((ν / lam) ^ (1 / 3 : ℝ)) * ((ν / τ) ^ (5 / 24 : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ)) ≤
      lam⁻¹ * (lam / τ) ^ (17 / 24 : ℝ) := by
    have e1 : (ν / τ) ^ (5 / 24 : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ) =
        Real.exp (-(7 / 24) * Real.log ν - 17 / 24 * Real.log τ) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
        ← Real.exp_add,
        Real.log_div hν.ne' hτ.ne', Real.log_mul hτ.ne' hν.ne']
      congr 1; ring
    have e2 : lam⁻¹ * (lam / τ) ^ (17 / 24 : ℝ) =
        Real.exp (-(7 / 24) * Real.log lam - 17 / 24 * Real.log τ) := by
      rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_log (inv_pos.2 hlam), ← Real.exp_add,
        Real.log_inv, Real.log_div hlam.ne' hτ.ne']
      congr 1; ring
    have e3 : min 1 ((ν / lam) ^ (1 / 3 : ℝ)) ≤
        Real.exp (7 / 24 * (Real.log ν - Real.log lam)) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_div hν.ne' hlam.ne']
      rcases le_or_gt (Real.log lam) (Real.log ν) with h | h
      · exact (min_le_left _ _).trans (Real.one_le_exp (by nlinarith))
      · exact (min_le_right _ _).trans (Real.exp_le_exp.2 (by nlinarith))
    rw [e1, e2]
    calc _ ≤ Real.exp (7 / 24 * (Real.log ν - Real.log lam)) *
          Real.exp (-(7 / 24) * Real.log ν - 17 / 24 * Real.log τ) :=
          mul_le_mul_of_nonneg_right e3 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  rw [hA, hB]
  have hr : 0 ≤ ((1 / 2 : ℝ) ^ (5 / 24 : ℝ)) ^ k := by positivity
  have hm : 0 ≤ min 1 ((ν / lam) ^ (1 / 3 : ℝ)) := le_min zero_le_one (by positivity)
  have hprod : 0 ≤ (ν / τ) ^ (5 / 24 : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ) := by positivity
  have hc : (16 : ℝ) ^ (1 / 6 : ℝ) * 2 ^ (1 / 2 : ℝ) ≤ 3 := by
    have := mul_le_mul h16 hs2 (by positivity) (by norm_num); linarith
  calc min 1 ((ν / lam) ^ (1 / 3 : ℝ)) *
        (16 ^ (1 / 6 : ℝ) * ((1 / 2 : ℝ) ^ (5 / 24 : ℝ)) ^ k * (ν / τ) ^ (5 / 24 : ℝ)) *
        (2 ^ (1 / 2 : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ))
      = (16 ^ (1 / 6 : ℝ) * 2 ^ (1 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ (5 / 24 : ℝ)) ^ k *
          (min 1 ((ν / lam) ^ (1 / 3 : ℝ)) *
            ((ν / τ) ^ (5 / 24 : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ))) := by ring
    _ ≤ 3 * ((1 / 2 : ℝ) ^ (5 / 24 : ℝ)) ^ k * (lam⁻¹ * (lam / τ) ^ (17 / 24 : ℝ)) := by
        gcongr


theorem tsum_mul_le_sqrt (f g : ℕ → ℝ≥0∞) :
    ∑' i, f i * g i ≤ (∑' i, f i ^ 2) ^ (1 / 2 : ℝ) * (∑' i, g i ^ 2) ^ (1 / 2 : ℝ) := by
  have h := lintegral_mul_sq_le (Measure.count : Measure ℕ) (f := f) (g := g)
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
  simp only [lintegral_count] at h
  have := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    at this
  norm_num at this
  exact this

/-- Schur test for the upper-triangular kernel `r^{i-j}`. -/
theorem tsum_tsum_geom_mul_le {r : ℝ≥0∞} (x y : ℕ → ℝ≥0∞) :
    ∑' j, ∑' k, r ^ k * x (j + k) * y j ≤
      (1 - r)⁻¹ * (∑' i, x i ^ 2) ^ (1 / 2 : ℝ) * (∑' j, y j ^ 2) ^ (1 / 2 : ℝ) := by
  rw [tsum_comm]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  calc ∑' k, r ^ k * ∑' j, x (j + k) * y j
      ≤ ∑' k, r ^ k * ((∑' i, x i ^ 2) ^ (1 / 2 : ℝ) * (∑' j, y j ^ 2) ^ (1 / 2 : ℝ)) := by
        refine tsum_le_tsum fun k => mul_le_mul' le_rfl ?_
        refine (tsum_mul_le_sqrt _ _).trans (mul_le_mul' ?_ le_rfl)
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        exact tsum_comp_le_tsum_of_injective (add_left_injective k) (fun i => x i ^ 2)
    _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]

/-- **Haberman's Lemma 4.1 at `n = 3`** (AH81 rung 4a; `θ = 0`, `q = 6`, `s = 1`), (17) and (18) in
one: with `ν = l_j = τ/(8·2^j)`, `μ = l_{j+k} ≤ ν`, and weight `min(1, (ν/λ)^{1/3})`
(`(ν/λ)^{1/3}` for `ν < λ` as in (17), `1` for `ν ≥ λ` as in (18)),
`Σ_{μ≤ν} w(ν) ‖Q_μ u‖₆ ‖Q_ν v‖₂ ≤ C λ⁻¹ (λ/τ)^{17/24} ‖u‖_{X^{1/2}_ζ} ‖v‖_{X^{1/2}_ζ}`,
`C = 3/(1 - 2^{-5/24})`. The exponent `α = 17/24 > 0` comes from the gain `5/24` of (12). -/
theorem habLemma41 {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (F : HabFrame)
    (u v : 𝓢(R3, ℂ)) :
    ∑' j, ∑' k, ENNReal.ofReal (min 1 ((habLev τ j / lam) ^ (1 / 3 : ℝ))) *
        eLpNorm (habQ τ F (habLev τ (j + k)) u) 6 volume *
        eLpNorm (habQ τ F (habLev τ j) v) 2 volume ≤
      ENNReal.ofReal (3 * (1 - (1 / 2 : ℝ) ^ (5 / 24 : ℝ))⁻¹ *
          (lam⁻¹ * (lam / τ) ^ (17 / 24 : ℝ))) *
        habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  set r : ℝ := (1 / 2 : ℝ) ^ (5 / 24 : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  set K : ℝ := lam⁻¹ * (lam / τ) ^ (17 / 24 : ℝ)
  have hK : 0 ≤ K := by positivity
  set x : ℕ → ℝ≥0∞ := fun i => habQX τ F (habLev τ i) u ^ (1 / 2 : ℝ)
  set y : ℕ → ℝ≥0∞ := fun i => habQX τ F (habLev τ i) v ^ (1 / 2 : ℝ)
  have hterm : ∀ j k, ENNReal.ofReal (min 1 ((habLev τ j / lam) ^ (1 / 3 : ℝ))) *
      eLpNorm (habQ τ F (habLev τ (j + k)) u) 6 volume *
      eLpNorm (habQ τ F (habLev τ j) v) 2 volume ≤
      ENNReal.ofReal (3 * K) * (ENNReal.ofReal r ^ k * x (j + k) * y j) := by
    intro j k
    have h6 := eLpNorm_habQ_six_le hτ (habLev_pos hτ (j + k)) (eight_habLev_le hτ (j + k)) F u
    have h2 := eLpNorm_habQ_two_le hτ (habLev_pos hτ j) (eight_habLev_le hτ j) F v
    have hp := habPair_le hτ hlam (habLev_pos hτ j) k
    rw [← habLev_add] at hp
    have hw : 0 ≤ min 1 ((habLev τ j / lam) ^ (1 / 3 : ℝ)) :=
      le_min zero_le_one (by have := habLev_pos hτ j; positivity)
    calc _ ≤ ENNReal.ofReal (min 1 ((habLev τ j / lam) ^ (1 / 3 : ℝ))) *
          (ENNReal.ofReal ((16 * (habLev τ (j + k) / τ) ^ (5 / 4 : ℝ)) ^ (1 / 6 : ℝ)) *
            x (j + k)) * (ENNReal.ofReal (2 / (τ * habLev τ j)) ^ (1 / 2 : ℝ) * y j) :=
          mul_le_mul' (mul_le_mul' le_rfl h6) h2
      _ = ENNReal.ofReal (min 1 ((habLev τ j / lam) ^ (1 / 3 : ℝ)) *
            (16 * (habLev τ (j + k) / τ) ^ (5 / 4 : ℝ)) ^ (1 / 6 : ℝ) *
            (2 / (τ * habLev τ j)) ^ (1 / 2 : ℝ)) * (x (j + k) * y j) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by have := habLev_pos hτ j; positivity)
              (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ENNReal.ofReal_mul (mul_nonneg hw (by have := habLev_pos hτ (j + k); positivity)),
            ENNReal.ofReal_mul hw]
          ring
      _ ≤ ENNReal.ofReal (3 * r ^ k * K) * (x (j + k) * y j) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hp) le_rfl
      _ = _ := by
          rw [show 3 * r ^ k * K = (3 * K) * r ^ k by ring,
            ENNReal.ofReal_mul (mul_nonneg (by norm_num) hK), ← ENNReal.ofReal_pow hr0]
          ring
  have hx : ∑' i, x i ^ 2 ≤ habX τ F (1 / 2) u := by
    refine le_trans (le_of_eq ?_) (tsum_habQX_le hτ F u)
    congr 1; funext i
    simp only [x]; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hy : ∑' i, y i ^ 2 ≤ habX τ F (1 / 2) v := by
    refine le_trans (le_of_eq ?_) (tsum_habQX_le hτ F v)
    congr 1; funext i
    simp only [y]; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hgeom : (1 - ENNReal.ofReal r)⁻¹ = ENNReal.ofReal (1 - r)⁻¹ := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0, ENNReal.ofReal_inv_of_pos (by linarith)]
  calc _ ≤ ∑' j, ∑' k, ENNReal.ofReal (3 * K) * (ENNReal.ofReal r ^ k * x (j + k) * y j) :=
        tsum_le_tsum fun j => tsum_le_tsum fun k => hterm j k
    _ = ENNReal.ofReal (3 * K) * ∑' j, ∑' k, ENNReal.ofReal r ^ k * x (j + k) * y j := by
        simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (3 * K) * ((1 - ENNReal.ofReal r)⁻¹ * (∑' i, x i ^ 2) ^ (1 / 2 : ℝ) *
          (∑' j, y j ^ 2) ^ (1 / 2 : ℝ)) := mul_le_mul' le_rfl (tsum_tsum_geom_mul_le x y)
    _ ≤ ENNReal.ofReal (3 * K) * (ENNReal.ofReal (1 - r)⁻¹ * habX τ F (1 / 2) u ^ (1 / 2 : ℝ) *
          habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
        rw [hgeom]
        gcongr
    _ = _ := by
        rw [show 3 * (1 - r)⁻¹ * K = 3 * K * (1 - r)⁻¹ by ring,
          ENNReal.ofReal_mul (mul_nonneg (by norm_num) hK)]
        ring

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
