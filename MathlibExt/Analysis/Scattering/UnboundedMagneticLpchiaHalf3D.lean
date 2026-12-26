/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaDecomp3D

/-!
# d4 on the boxes `i ≤ j` (rung A2-3d-4f of Lemma lpchia)

Plan: `haberman-mag-stab-3d/a2/LPCHIA_D4.md`. Theorem A is **possibly new**; this file is one step
of Lemma lpchia (arXiv 1512.01580), not the theorem.

Per box `(2^i, 2^j)`, `i ≤ j`: the decomposition of `Decomp3D` with cases (I), (II) and (III)
plugged in. Case (III) (frozen in `a2/D4_HIGH_FREEZE.md`) and the dyadic weight sums
(`a2/D4_DYADIC_FREEZE.md`) are taken as hypotheses over an abstract shell family `shell` and weight
`w`, so this file does not depend on the modules that will prove them.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Real FourierTransform
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open scoped ENNReal ContDiff SchwartzMap

/-- the statement of case (III) (`a2/D4_HIGH_FREEZE.md`) for a shell family. -/
def HighCase (shell : ℝ → Set R3) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ l κ : ℝ}, 0 < μ → 0 < l →
    8 * μ ≤ κ → 8 * l ≤ κ → ∀ {f h : R3 → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f →
    ContDiff ℝ ∞ h → HasCompactSupport h → ∀ {M : ℝ≥0∞}, (∀ b, sliceP 2 (dbar3 f) (hgt b) ≤ M) →
    ∫⁻ ξ in boxS μ l, ‖𝓕 (fun x => planeConv (lpK κ) f x * h x) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (C * μ * l / κ ^ 2) * M * ∫⁻ ξ in shell κ, ‖𝓕 h ξ‖ₑ ^ 2

/-- **Per box**, cases (I)-(III) plugged into the decomposition. -/
theorem lintegral_box_fh_le {σ : ℝ} (hσ : 0 < σ) {shell : ℝ → Set R3} (hIII : HighCase shell) :
    ∃ C2 C3 : ℝ, 0 ≤ C2 ∧ 0 ≤ C3 ∧ ∀ {i j : ℕ}, i ≤ j → ∀ {f h : R3 → ℂ}, ContDiff ℝ ∞ f →
      HasCompactSupport f → ContDiff ℝ ∞ h → HasCompactSupport h → ∀ {M0 : ℝ},
      (∀ x, ‖f x‖ ≤ M0) → ∀ {M : ℝ≥0∞}, (∀ b, sliceP 2 (dbar3 f) (hgt b) ≤ M) →
      ∫⁻ ξ in boxS (2 ^ i) (2 ^ j), ‖𝓕 (fun x => f x * h x) ξ‖ₑ ^ 2 ≤
        3 * (ENNReal.ofReal (((∫ y, ‖scaleK (2 ^ i / 8) (2 ^ i / 8) kB kB y‖) * M0) ^ 2) *
          ∫⁻ ξ in boxS (4 * 2 ^ i) (4 * 2 ^ j), ‖𝓕 h ξ‖ₑ ^ 2) +
        3 * ((j + 6 - i : ℕ) : ℝ≥0∞) * ∑ k ∈ Finset.range (j + 6 - i),
          (ENNReal.ofReal (C2 * 2 ^ i / (2 ^ (i + k) / 4)) * M *
            ∫⁻ ξ in boxS (20 * (2 ^ (i + k) / 4)) (34 * 2 ^ j), ‖𝓕 h ξ‖ₑ ^ 2) +
        3 * ENNReal.ofReal (1 - (2 : ℝ) ^ (-σ))⁻¹ * ∑' r : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (σ * r)) *
          (ENNReal.ofReal (C3 * 2 ^ i * 2 ^ j / (2 ^ (j + 4 + r)) ^ 2) * M *
            ∫⁻ ξ in shell (2 ^ (j + 4 + r)), ‖𝓕 h ξ‖ₑ ^ 2) := by
  obtain ⟨C2, hC2, hII⟩ := lintegral_box_midmul_le
  obtain ⟨C3, hC3, hIII⟩ := hIII
  refine ⟨C2, C3, hC2, hC3, fun {i j} hij {f h} hf hfc hh hhc {M0} hM0 {M} hM => ?_⟩
  have hi : (0 : ℝ) < 2 ^ i := by positivity
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  have hij' : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ one_le_two hij
  refine (lintegral_box_decomp_le hσ hij hf hfc hh hhc _).trans ?_
  gcongr with k hk r
  · exact lintegral_box_lowmul_le' hi hj (by positivity) (by positivity) le_rfl
      (by linarith) hf hfc hh hhc hM0
  · have hk' : k < j + 6 - i := Finset.mem_range.1 hk
    refine hII hi hj (by positivity) ?_ ?_ hf hfc hh hhc hM
    · rw [pow_add]
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
      nlinarith
    · have e : (2 : ℝ) ^ (i + k) / 4 * 4 = 2 ^ (i + k) := by ring
      have hle : i + k ≤ j + 5 := by omega
      have := pow_le_pow_right₀ (one_le_two (α := ℝ)) hle
      rw [pow_add 2 j 5] at this
      norm_num at this ⊢
      linarith
  · refine hIII hi hj ?_ ?_ hf hfc hh hhc hM
    · have := pow_le_pow_right₀ (one_le_two (α := ℝ)) (show i + 3 ≤ j + 4 + r by omega)
      rw [pow_add] at this; norm_num at this; linarith
    · have := pow_le_pow_right₀ (one_le_two (α := ℝ)) (show j + 3 ≤ j + 4 + r by omega)
      rw [pow_add] at this; norm_num at this; linarith

/-- `Σ c_i ∫_{S_i} g = ∫ (Σ c_i 1_{S_i}) g`. -/
theorem tsum_setLIntegral_eq {ι : Type*} [Countable ι] (c : ι → ℝ≥0∞) (S : ι → Set R3)
    (hS : ∀ i, MeasurableSet (S i)) {g : R3 → ℝ≥0∞} (hg : Measurable g) :
    ∑' i, c i * ∫⁻ η in S i, g η =
      ∫⁻ η, (∑' i, c i * (S i).indicator (fun _ => (1 : ℝ≥0∞)) η) * g η := by
  have e : ∀ i, c i * ∫⁻ η in S i, g η =
      ∫⁻ η, c i * (S i).indicator (fun _ => (1 : ℝ≥0∞)) η * g η := by
    intro i
    rw [← lintegral_indicator (hS i), ← lintegral_const_mul _ (hg.indicator (hS i))]
    refine lintegral_congr fun η => ?_
    by_cases hη : η ∈ S i
    · simp [Set.indicator_of_mem hη]
    · simp [Set.indicator_of_notMem hη]
  simp_rw [e]
  have hm : ∀ i, AEMeasurable (fun η => c i * (S i).indicator (fun _ => (1 : ℝ≥0∞)) η * g η)
      volume := fun i =>
    (((measurable_const.indicator (hS i)).const_mul _).mul hg).aemeasurable
  rw [← lintegral_tsum hm]
  refine lintegral_congr fun η => ?_
  rw [ENNReal.tsum_mul_right]

/-- reindexing the middle pieces: `m = i + k`. -/
theorem tsum_mid_le (F : ℕ × ℕ × ℕ → ℝ≥0∞) :
    ∑' q : ℕ × ℕ, (if q.1 ≤ q.2 then (1 : ℝ≥0∞) else 0) *
        ∑ k ∈ Finset.range (q.2 + 6 - q.1), F (q.1, q.2, q.1 + k) ≤
      ∑' q : ℕ × ℕ × ℕ, (if q.1 ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 + 5 then (1 : ℝ≥0∞) else 0) * F q := by
  rw [tsum_prod', tsum_prod']
  refine tsum_le_tsum fun i => ?_
  rw [tsum_prod']
  refine tsum_le_tsum fun j => ?_
  dsimp only
  split_ifs with hij
  · rw [one_mul]
    rw [tsum_eq_sum (s := Finset.Ico i (j + 6)) fun m hm => by
      rw [Finset.mem_Ico, not_and_or] at hm
      rw [if_neg (by omega), zero_mul]]
    rw [Finset.sum_Ico_eq_sum_range]
    refine le_of_eq (Finset.sum_congr rfl fun k hk => ?_)
    rw [Finset.mem_range] at hk
    rw [if_pos (by omega), one_mul]
  · rw [zero_mul]; exact zero_le'

theorem integral_norm_scaleK_kB {a : ℝ} (ha : 0 < a) :
    ∫ y, ‖scaleK a a kB kB y‖ = (∫ t, ‖kB t‖) ^ 2 := by
  have h1 := lintegral_scaleK_rpow ha ha zero_le_one measurable_kB measurable_kB
  simp only [ENNReal.rpow_one, sub_self, ENNReal.rpow_zero, one_mul] at h1
  rw [integral_norm_eq_lintegral_enorm
      (measurable_scaleK measurable_kB measurable_kB).aestronglyMeasurable, h1,
    integral_norm_eq_lintegral_enorm measurable_kB.aestronglyMeasurable, ENNReal.toReal_mul, sq]

theorem two_pow_inv_eq (n : ℕ) : ((2 : ℝ≥0∞) ^ n)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat]

theorem coeff_mid_eq (C2 : ℝ) (hC2 : 0 ≤ C2) (i j k : ℕ) :
    ((2 : ℝ≥0∞) ^ (i + j))⁻¹ * ENNReal.ofReal (C2 * 2 ^ i / (2 ^ (i + k) / 4)) =
      4 * ENNReal.ofReal C2 * ((2 : ℝ≥0∞) ^ (j + (i + k)))⁻¹ := by
  rw [two_pow_inv_eq, two_pow_inv_eq, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [pow_add, pow_add, pow_add]; field_simp; ring

theorem coeff_high_le (C3 : ℝ) (hC3 : 0 ≤ C3) (i j r : ℕ) :
    ((2 : ℝ≥0∞) ^ (i + j))⁻¹ * ENNReal.ofReal (C3 * 2 ^ i * 2 ^ j / (2 ^ (j + 4 + r)) ^ 2) ≤
      ENNReal.ofReal C3 * ((2 : ℝ≥0∞) ^ (2 * (j + r)))⁻¹ := by
  rw [two_pow_inv_eq, two_pow_inv_eq, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ((2 : ℝ) ^ (i + j))⁻¹ * (C3 * 2 ^ i * 2 ^ j / (2 ^ (j + 4 + r)) ^ 2) =
      C3 * ((2 : ℝ) ^ (2 * (j + r)))⁻¹ / 256 := by
    rw [pow_add, pow_add, pow_add, pow_mul, pow_add]; field_simp
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
  rw [e]
  have : 0 ≤ C3 * ((2 : ℝ) ^ (2 * (j + r)))⁻¹ := by positivity
  linarith

/-- `Σ' (i, j, r)` as an iterated sum. -/
theorem tsum_three (F : ℕ × ℕ × ℕ → ℝ≥0∞) :
    ∑' q : ℕ × ℕ × ℕ, F q = ∑' q : ℕ × ℕ, ∑' r : ℕ, F (q.1, q.2, r) := by
  rw [tsum_prod', tsum_prod']; exact tsum_congr fun i => by rw [tsum_prod']

/-- **d4 on the boxes `i ≤ j`** (standard frame), from case (III) and the weight sums. -/
theorem halfsum_le {σ : ℝ} (hσ : 0 < σ) {shell : ℝ → Set R3}
    (hsh : ∀ κ, MeasurableSet (shell κ)) (hIII : HighCase shell) {w : R3 → ℝ}
    (hWI : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : R3,
      ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
        (boxS (4 * 2 ^ q.1) (4 * 2 ^ q.2)).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal (C * w η))
    (hWII : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : R3,
      ∑' q : ℕ × ℕ × ℕ, (if q.1 ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 + 5 then (1 : ℝ≥0∞) else 0) *
        ((q.2.1 : ℝ≥0∞) + 6) * ((2 : ℝ≥0∞) ^ (q.2.1 + q.2.2))⁻¹ *
        (boxS (5 * 2 ^ q.2.2) (34 * 2 ^ q.2.1)).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal (C * w η))
    (hWIII : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : R3,
      ∑' q : ℕ × ℕ × ℕ, (if q.1 ≤ q.2.1 then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal ((2 : ℝ) ^ (σ * q.2.2)) * ((2 : ℝ≥0∞) ^ (2 * (q.2.1 + q.2.2)))⁻¹ *
        (shell (2 ^ (q.2.1 + 4 + q.2.2))).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal (C * w η)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f h : R3 → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ h → HasCompactSupport h → ∀ {M0 : ℝ}, (∀ x, ‖f x‖ ≤ M0) →
      ∀ {M : ℝ≥0∞}, (∀ b, sliceP 2 (dbar3 f) (hgt b) ≤ M) →
      ∑' q : ℕ × ℕ, (if q.1 ≤ q.2 then (1 : ℝ≥0∞) else 0) * ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
          ∫⁻ ξ in boxS (2 ^ q.1) (2 ^ q.2), ‖𝓕 (fun x => f x * h x) ξ‖ₑ ^ 2 ≤
        (ENNReal.ofReal (C * M0 ^ 2) + ENNReal.ofReal C * M) *
          ∫⁻ η, ENNReal.ofReal (w η) * ‖𝓕 h η‖ₑ ^ 2 := by
  obtain ⟨C2, C3, hC2, hC3, hbox⟩ := lintegral_box_fh_le hσ hIII
  obtain ⟨D1, hD1, hW1⟩ := hWI
  obtain ⟨D2, hD2, hW2⟩ := hWII
  obtain ⟨D3, hD3, hW3⟩ := hWIII
  set K := (∫ t, ‖kB t‖) ^ 2
  set Gr := (1 - (2 : ℝ) ^ (-σ))⁻¹
  have hGr : 0 ≤ Gr := by
    have : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    exact inv_nonneg.2 (by linarith)
  have hK : 0 ≤ K := by positivity
  refine ⟨3 * K ^ 2 * D1 + 12 * C2 * D2 + 3 * Gr * C3 * D3, by positivity, ?_⟩
  intro f h hf hfc hh hhc M0 hM0 M hM
  have hh1 : Integrable h := hh.continuous.integrable_of_hasCompactSupport hhc
  set g : R3 → ℝ≥0∞ := fun η => ‖𝓕 h η‖ₑ ^ 2
  have hg : Measurable g := (continuous_fourier3 hh1).measurable.eNorm.pow_const 2
  set G := ENNReal.ofReal Gr
  set c1 := 3 * ENNReal.ofReal ((K * M0) ^ 2)
  set c2 := 12 * ENNReal.ofReal C2 * M
  set c3 := 3 * G * ENNReal.ofReal C3 * M
  -- the three families
  set A1 : ℕ × ℕ → ℝ≥0∞ := fun q => ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
    ∫⁻ η in boxS (4 * 2 ^ q.1) (4 * 2 ^ q.2), g η
  set F2 : ℕ × ℕ × ℕ → ℝ≥0∞ := fun q => ((q.2.1 : ℝ≥0∞) + 6) *
    ((2 : ℝ≥0∞) ^ (q.2.1 + q.2.2))⁻¹ * ∫⁻ η in boxS (5 * 2 ^ q.2.2) (34 * 2 ^ q.2.1), g η
  set F3 : ℕ × ℕ × ℕ → ℝ≥0∞ := fun q => (if q.1 ≤ q.2.1 then (1 : ℝ≥0∞) else 0) *
    ENNReal.ofReal ((2 : ℝ) ^ (σ * q.2.2)) * ((2 : ℝ≥0∞) ^ (2 * (q.2.1 + q.2.2)))⁻¹ *
      ∫⁻ η in shell (2 ^ (q.2.1 + 4 + q.2.2)), g η
  have hper : ∀ q : ℕ × ℕ, (if q.1 ≤ q.2 then (1 : ℝ≥0∞) else 0) *
      ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
        ∫⁻ ξ in boxS (2 ^ q.1) (2 ^ q.2), ‖𝓕 (fun x => f x * h x) ξ‖ₑ ^ 2 ≤
      c1 * A1 q + c2 * ((if q.1 ≤ q.2 then (1 : ℝ≥0∞) else 0) *
        ∑ k ∈ Finset.range (q.2 + 6 - q.1), F2 (q.1, q.2, q.1 + k)) +
      c3 * ∑' r : ℕ, F3 (q.1, q.2, r) := by
    rintro ⟨i, j⟩
    dsimp only
    split_ifs with hij
    swap
    · rw [zero_mul, zero_mul]; exact zero_le'
    rw [one_mul, one_mul]
    refine (mul_le_mul_of_nonneg_left (hbox hij hf hfc hh hhc hM0 hM) (zero_le')).trans ?_
    rw [integral_norm_scaleK_kB (by positivity), mul_add, mul_add]
    gcongr ?_ + ?_ + ?_
    · simp only [A1, c1, g]; apply le_of_eq; ring
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hb : (20 : ℝ) * (2 ^ (i + k) / 4) = 5 * 2 ^ (i + k) := by ring
      have hD : ((j + 6 - i : ℕ) : ℝ≥0∞) ≤ (j : ℝ≥0∞) + 6 := by
        exact_mod_cast (show j + 6 - i ≤ j + 6 by omega)
      simp only [F2, c2, g]
      rw [hb]
      calc ((2 : ℝ≥0∞) ^ (i + j))⁻¹ * (3 * ((j + 6 - i : ℕ) : ℝ≥0∞) *
            (ENNReal.ofReal (C2 * 2 ^ i / (2 ^ (i + k) / 4)) * M *
              ∫⁻ ξ in boxS (5 * 2 ^ (i + k)) (34 * 2 ^ j), ‖𝓕 h ξ‖ₑ ^ 2))
          = 3 * ((j + 6 - i : ℕ) : ℝ≥0∞) * M *
              (∫⁻ ξ in boxS (5 * 2 ^ (i + k)) (34 * 2 ^ j), ‖𝓕 h ξ‖ₑ ^ 2) *
              (((2 : ℝ≥0∞) ^ (i + j))⁻¹ * ENNReal.ofReal (C2 * 2 ^ i / (2 ^ (i + k) / 4))) := by
            ring
        _ = 12 * ENNReal.ofReal C2 * M * (((j + 6 - i : ℕ) : ℝ≥0∞) *
              ((2 : ℝ≥0∞) ^ (j + (i + k)))⁻¹ *
              ∫⁻ ξ in boxS (5 * 2 ^ (i + k)) (34 * 2 ^ j), ‖𝓕 h ξ‖ₑ ^ 2) := by
            rw [coeff_mid_eq C2 hC2]; ring
        _ ≤ _ := by gcongr
    · rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun r => ?_
      simp only [F3, c3, g, if_pos hij, one_mul]
      calc ((2 : ℝ≥0∞) ^ (i + j))⁻¹ * (3 * ENNReal.ofReal Gr *
            (ENNReal.ofReal ((2 : ℝ) ^ (σ * r)) *
              (ENNReal.ofReal (C3 * 2 ^ i * 2 ^ j / (2 ^ (j + 4 + r)) ^ 2) * M *
                ∫⁻ ξ in shell (2 ^ (j + 4 + r)), ‖𝓕 h ξ‖ₑ ^ 2)))
          = 3 * ENNReal.ofReal Gr * M * ENNReal.ofReal ((2 : ℝ) ^ (σ * r)) *
              (∫⁻ ξ in shell (2 ^ (j + 4 + r)), ‖𝓕 h ξ‖ₑ ^ 2) *
              (((2 : ℝ≥0∞) ^ (i + j))⁻¹ *
                ENNReal.ofReal (C3 * 2 ^ i * 2 ^ j / (2 ^ (j + 4 + r)) ^ 2)) := by ring
        _ ≤ 3 * ENNReal.ofReal Gr * M * ENNReal.ofReal ((2 : ℝ) ^ (σ * r)) *
              (∫⁻ ξ in shell (2 ^ (j + 4 + r)), ‖𝓕 h ξ‖ₑ ^ 2) *
              (ENNReal.ofReal C3 * ((2 : ℝ≥0∞) ^ (2 * (j + r)))⁻¹) := by
            exact mul_le_mul_of_nonneg_left (coeff_high_le C3 hC3 i j r) (zero_le')
        _ = _ := by ring
  set I := ∫⁻ η, ENNReal.ofReal (w η) * ‖𝓕 h η‖ₑ ^ 2
  have hIk : ∀ D : ℝ, 0 ≤ D → ∫⁻ η, ENNReal.ofReal (D * w η) * g η = ENNReal.ofReal D * I := by
    intro D hD
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun η => ?_
    rw [ENNReal.ofReal_mul hD, mul_assoc]
  have hmono : ∀ (D : ℝ) (k : R3 → ℝ≥0∞), (∀ η, k η ≤ ENNReal.ofReal (D * w η)) →
      ∫⁻ η, k η * g η ≤ ∫⁻ η, ENNReal.ofReal (D * w η) * g η := fun D k hk =>
    lintegral_mono fun η => mul_le_mul_of_nonneg_right (hk η) (zero_le')
  have s1 : ∑' q, A1 q ≤ ENNReal.ofReal D1 * I := by
    simp only [A1]
    rw [tsum_setLIntegral_eq _ _ (fun q => measurableSet_boxS _ _) hg, ← hIk D1 hD1]
    exact hmono D1 _ hW1
  have s2 : ∑' q : ℕ × ℕ, (if q.1 ≤ q.2 then (1 : ℝ≥0∞) else 0) *
      ∑ k ∈ Finset.range (q.2 + 6 - q.1), F2 (q.1, q.2, q.1 + k) ≤ ENNReal.ofReal D2 * I := by
    refine (tsum_mid_le F2).trans ?_
    have e : ∀ q : ℕ × ℕ × ℕ,
        (if q.1 ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 + 5 then (1 : ℝ≥0∞) else 0) * F2 q =
        ((if q.1 ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 + 5 then (1 : ℝ≥0∞) else 0) *
          ((q.2.1 : ℝ≥0∞) + 6) * ((2 : ℝ≥0∞) ^ (q.2.1 + q.2.2))⁻¹) *
          ∫⁻ η in boxS (5 * 2 ^ q.2.2) (34 * 2 ^ q.2.1), g η := fun q => by simp only [F2]; ring
    simp_rw [e]
    rw [tsum_setLIntegral_eq _ _ (fun q => measurableSet_boxS _ _) hg, ← hIk D2 hD2]
    exact hmono D2 _ hW2
  have s3 : ∑' q : ℕ × ℕ, ∑' r : ℕ, F3 (q.1, q.2, r) ≤ ENNReal.ofReal D3 * I := by
    rw [← tsum_three F3]
    have e : ∀ q : ℕ × ℕ × ℕ, F3 q = ((if q.1 ≤ q.2.1 then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal ((2 : ℝ) ^ (σ * q.2.2)) * ((2 : ℝ≥0∞) ^ (2 * (q.2.1 + q.2.2)))⁻¹) *
          ∫⁻ η in shell (2 ^ (q.2.1 + 4 + q.2.2)), g η := fun q => rfl
    simp_rw [e]
    rw [tsum_setLIntegral_eq _ _ (fun q => hsh _) hg, ← hIk D3 hD3]
    exact hmono D3 _ hW3
  calc _ ≤ ∑' q : ℕ × ℕ, (c1 * A1 q + c2 * ((if q.1 ≤ q.2 then (1 : ℝ≥0∞) else 0) *
        ∑ k ∈ Finset.range (q.2 + 6 - q.1), F2 (q.1, q.2, q.1 + k)) +
        c3 * ∑' r : ℕ, F3 (q.1, q.2, r)) := tsum_le_tsum hper
    _ = c1 * ∑' q, A1 q + c2 * ∑' q : ℕ × ℕ, ((if q.1 ≤ q.2 then (1 : ℝ≥0∞) else 0) *
        ∑ k ∈ Finset.range (q.2 + 6 - q.1), F2 (q.1, q.2, q.1 + k)) +
        c3 * ∑' q : ℕ × ℕ, ∑' r : ℕ, F3 (q.1, q.2, r) := by
      rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
        ENNReal.tsum_mul_left]
    _ ≤ c1 * (ENNReal.ofReal D1 * I) + c2 * (ENNReal.ofReal D2 * I) +
        c3 * (ENNReal.ofReal D3 * I) := by gcongr
    _ = (c1 * ENNReal.ofReal D1 + (12 * ENNReal.ofReal C2 * ENNReal.ofReal D2 +
        3 * G * ENNReal.ofReal C3 * ENNReal.ofReal D3) * M) * I := by
      simp only [c1, c2, c3]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (zero_le')))
        (zero_le')
      · simp only [c1]
        rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ M0 ^ 2 := sq_nonneg _
        nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 12) hC2) hD2,
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hGr) hC3) hD3]
      · simp only [G]
        rw [← ENNReal.ofReal_ofNat 12, ← ENNReal.ofReal_ofNat 3,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (sq_nonneg K)) hD1]

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
