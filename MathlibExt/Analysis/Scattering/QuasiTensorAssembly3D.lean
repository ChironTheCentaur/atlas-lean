/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuasiTensorFreq3D
public import MathlibExt.Analysis.Scattering.QuadGradAssembly3D

/-!
# Assembly of the tensor stability theorem (rung R5b)

* `parseval_split6`: with `C³` entries and `‖Δ∂ⱼg‖ ≤ M`, the high frequencies cost
  `T⁻⁶ Σⱼ ‖Δ∂ⱼg‖²` (since `Σⱼ |(Δ∂ⱼg)^_k|² = |k|⁶ |ĝ_k|²`), one power of `T²` better than `Δg`.
* `numericT`: with `s = e^{−κT}`, `κ = 102π + 1/2`, the low frequencies cost `≤ T⁻⁶`.
* `quasiTensorStabThmT`: the frozen statement of R0, with `r₁ = uniqRadT M` (explicit) and
  `C = 3(6κ)³√(1+12M²)`.
-/

@[expose] public section

noncomputable section

open Set Real

namespace MathlibExt.Analysis.Scattering.QuasiTensorForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorStability3D

/-! ### Parseval with one more derivative -/

lemma kn_sq (k : Z3) : kn k ^ 2 = ∑ j, ((k j : ℝ)) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Parseval split, exponent 6.** If `|ĝ_k| ≤ B` for `|k| < T`, then
`(2π)⁻³∫g² ≤ (2⌈T⌉+1)³B² + T⁻⁶ Σⱼ (2π)⁻³∫(Δ∂ⱼg)²`. -/
theorem parseval_split6 {a : ℝ} (ha : 0 < a) {g : R3 → ℝ} (hg : ContDiff ℝ 3 g)
    (hs : tsupport g ⊆ cubeK a) {T B : ℝ} (hT : 0 < T)
    (hB : ∀ k, kn k < T → ‖cf g k‖ ≤ B) :
    ((2 * π) ^ 3)⁻¹ * ∫ x, g x ^ 2 ≤ (2 * ⌈T⌉₊ + 1) ^ 3 * B ^ 2 +
      (T ^ 6)⁻¹ * ∑ j, ((2 * π) ^ 3)⁻¹ * ∫ x, (lap (pd j g) x) ^ 2 := by
  have hgc : HasCompactSupport g := hasCompactSupport_of_cubeK hs
  have h1 := hasSum_norm_cf_sq ha hg.continuous (nearFace_of_tsupport ha.le hs)
  have hd : ∀ j, ContDiff ℝ 2 (pd j g) := fun j =>
    MathlibExt.Analysis.Scattering.QuadGradForward3D.contDiff_pd (n := 2) hg j
  have hds : ∀ j, tsupport (pd j g) ⊆ cubeK a := fun j => (tsupport_pd_subset g j).trans hs
  have h2 : ∀ j, HasSum (fun k => ‖cf (lap (pd j g)) k‖ ^ 2)
      (((2 * π) ^ 3)⁻¹ * ∫ x, (lap (pd j g) x) ^ 2) := fun j =>
    hasSum_norm_cf_sq ha (continuous_lap_of_contDiff (hd j))
      (nearFace_of_tsupport ha.le ((tsupport_lap_subset _).trans (hds j)))
  have hlap : ∀ j k, ‖cf (lap (pd j g)) k‖ ^ 2 = kn k ^ 4 * ((k j : ℝ)) ^ 2 * ‖cf g k‖ ^ 2 :=
    fun j k => by
      rw [cf_lap (hd j) (hasCompactSupport_of_cubeK (hds j)),
        cf_pd (hg.of_le (by norm_num)) hgc j]
      simp only [norm_mul, norm_neg, norm_pow, Complex.norm_real, Complex.norm_I,
        Complex.norm_intCast, Real.norm_eq_abs, one_mul, abs_of_nonneg (kn_nonneg' k)]
      calc (kn k ^ 2 * (|(k j : ℝ)| * ‖cf g k‖)) ^ 2
          = kn k ^ 4 * |(k j : ℝ)| ^ 2 * ‖cf g k‖ ^ 2 := by ring
        _ = kn k ^ 4 * ((k j : ℝ)) ^ 2 * ‖cf g k‖ ^ 2 := by rw [sq_abs]
  have hsum6 : ∀ k, ∑ j, ‖cf (lap (pd j g)) k‖ ^ 2 = kn k ^ 6 * ‖cf g k‖ ^ 2 := fun k => by
    simp only [hlap]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← kn_sq]
    ring
  set N := ⌈T⌉₊
  have hB0 : ∀ k, kn k < T → ‖cf g k‖ ^ 2 ≤ B ^ 2 := fun k hk =>
    pow_le_pow_left₀ (norm_nonneg _) (hB k hk) 2
  have hpt : ∀ k, ‖cf g k‖ ^ 2 ≤ (if k ∈ boxF N then B ^ 2 else 0) +
      (T ^ 6)⁻¹ * ∑ j, ‖cf (lap (pd j g)) k‖ ^ 2 := fun k => by
    rw [hsum6]
    by_cases hk : kn k < T
    · have : 0 ≤ (T ^ 6)⁻¹ * (kn k ^ 6 * ‖cf g k‖ ^ 2) := by positivity
      split_ifs with hm
      · linarith [hB0 k hk]
      · exact absurd (mem_boxF_of_kn_lt hk) hm
    · push Not at hk
      have h6 : T ^ 6 ≤ kn k ^ 6 := pow_le_pow_left₀ hT.le hk 6
      have : ‖cf g k‖ ^ 2 ≤ (T ^ 6)⁻¹ * (kn k ^ 6 * ‖cf g k‖ ^ 2) := by
        have hT6 : 0 < T ^ 6 := by positivity
        rw [← mul_assoc]
        refine le_mul_of_one_le_left (sq_nonneg _) ?_
        rw [inv_mul_eq_div, one_le_div hT6]; exact h6
      split_ifs <;> [have : (0 : ℝ) ≤ B ^ 2 := sq_nonneg _; skip] <;> linarith
  have hF : HasSum (fun k => if k ∈ boxF N then B ^ 2 else 0) (∑ k ∈ boxF N, B ^ 2) := by
    have : HasSum (fun k => if k ∈ boxF N then B ^ 2 else 0)
        (∑ k ∈ boxF N, if k ∈ boxF N then B ^ 2 else 0) :=
      hasSum_sum_of_ne_finset_zero fun k hk => by simp [hk]
    convert this using 1
    exact (Finset.sum_congr rfl fun k hk => by simp [hk]).symm
  have hS : HasSum (fun k => ∑ j, ‖cf (lap (pd j g)) k‖ ^ 2)
      (∑ j, ((2 * π) ^ 3)⁻¹ * ∫ x, (lap (pd j g) x) ^ 2) :=
    hasSum_sum fun j _ => h2 j
  have := hasSum_le hpt h1 (hF.add (hS.mul_left (T ^ 6)⁻¹))
  rw [Finset.sum_const, nsmul_eq_mul, card_boxF] at this
  exact this

/-- One coefficient difference: `∫g² ≤ (2π)³(2T+3)³B² + L/T⁶`, `B = (2π)⁻³(W/s + π⁴sB_g)`. -/
theorem diff_L2_le6 {a : ℝ} (ha : 0 < a) {g : R3 → ℝ} (hg : ContDiff ℝ 3 g)
    (hs : tsupport g ⊆ cubeK a) {L Bg T s W : ℝ}
    (hL : ∑ j, ∫ x, (lap (pd j g) x) ^ 2 ≤ L)
    (hBg : ∀ x, |g x| ≤ Bg) (hT : 1 ≤ T) (hs0 : 0 < s) (hs1 : s ≤ 1) (hW : 0 ≤ W)
    (hk : ∀ k : Z3, k ≠ 0 → kn k < T → ‖FQz g (phase (zR k))‖ ≤ W)
    (h0 : ‖FQz g (phase (xi0 s))‖ ≤ W / s) :
    ∫ x, g x ^ 2 ≤ (2 * π) ^ 3 * (2 * T + 3) ^ 3 *
      (((2 * π) ^ 3)⁻¹ * (W / s + π ^ 4 * s * Bg)) ^ 2 + L / T ^ 6 := by
  have hπ : 0 < (2 * π) ^ 3 := by positivity
  have hBg0 : 0 ≤ Bg := (abs_nonneg _).trans (hBg 0)
  set B := ((2 * π) ^ 3)⁻¹ * (W / s + π ^ 4 * s * Bg)
  have hWs : W ≤ W / s := by rw [le_div_iff₀ hs0]; nlinarith
  have hcf : ∀ k, ‖cf g k‖ = ((2 * π) ^ 3)⁻¹ * ‖FQz g (phase (zR k))‖ := fun k => by
    rw [cf_eq_FQz ha hs, norm_mul, norm_div, norm_one, norm_pow, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_div]
  have hB : ∀ k, kn k < T → ‖cf g k‖ ≤ B := fun k hkT => by
    rw [hcf]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hk0 : k = 0
    · subst hk0
      have hz : zR 0 = 0 := by funext i; simp [zR]
      rw [hz]
      have h1 := norm_FQz_sub_le hg.continuous (fun x _ => hBg x) (xi0 s)
      have hsum : ∑ i, |xi0 s i| = s := by simp [xi0, Fin.sum_univ_three, abs_of_pos hs0]
      rw [hsum, volume_real_cubeQ] at h1
      calc ‖FQz g (phase 0)‖ ≤ ‖FQz g (phase (xi0 s))‖ +
            ‖FQz g (phase 0) - FQz g (phase (xi0 s))‖ := norm_le_insert' _ _
        _ ≤ W / s + π * s * Bg * π ^ 3 := add_le_add h0 h1
        _ = W / s + π ^ 4 * s * Bg := by ring
    · exact (hk k hk0 hkT).trans (hWs.trans (le_add_of_nonneg_right (by positivity)))
  have hP := parseval_split6 ha hg hs (by linarith) hB
  rw [← Finset.mul_sum] at hP
  have hceil : (2 * (⌈T⌉₊ : ℝ) + 1) ^ 3 ≤ (2 * T + 3) ^ 3 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ T)
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hT6 : 0 < T ^ 6 := by positivity
  have hP2 : ((2 * π) ^ 3)⁻¹ * ∫ x, g x ^ 2 ≤ (2 * T + 3) ^ 3 * B ^ 2 +
      (T ^ 6)⁻¹ * (((2 * π) ^ 3)⁻¹ * L) := by
    refine hP.trans (add_le_add (by gcongr) ?_)
    gcongr
  have := mul_le_mul_of_nonneg_left hP2 hπ.le
  rw [← mul_assoc, mul_inv_cancel₀ hπ.ne', one_mul] at this
  calc ∫ x, g x ^ 2 ≤ (2 * π) ^ 3 * ((2 * T + 3) ^ 3 * B ^ 2 +
        (T ^ 6)⁻¹ * (((2 * π) ^ 3)⁻¹ * L)) := this
    _ = (2 * π) ^ 3 * (2 * T + 3) ^ 3 * B ^ 2 + L / T ^ 6 := by
        field_simp

/-! ### Numerics -/

lemma one_add_zMaxT_le {T : ℝ} (hT : 0 ≤ T) : 1 + zMaxT T ≤ Real.exp (π * zMaxT T) := by
  have hz := zMaxT_nonneg hT
  calc 1 + zMaxT T ≤ Real.exp (zMaxT T) := by linarith [Real.add_one_le_exp (zMaxT T)]
    _ ≤ Real.exp (π * zMaxT T) := Real.exp_le_exp.mpr (le_mul_of_one_le_left hz
        (by linarith [Real.pi_gt_three]))

/-- `κ = 102π + 1/2`. -/
def kapT : ℝ := 102 * π + 1 / 2

lemma kapT_pos : 0 < kapT := by unfold kapT; positivity

/-- The low-frequency budget `W/s + π⁴sB_g` factors as `s·H`. -/
def hHT (E Bg T : ℝ) : ℝ := 126 * (4 * (2 * fT T + 32 * E * rT T ^ 3 * sT T)) + π ^ 4 * Bg

lemma W_div_sT {E Bg T s : ℝ} (hs : 0 < s) :
    126 * muT E (s ^ 6) (s ^ 2) T / s + π ^ 4 * s * Bg = s * hHT E Bg T := by
  unfold muT hHT
  field_simp
  ring

lemma rT_le {T : ℝ} (hT : 0 ≤ T) : rT T ≤ Real.exp (π * zMaxT T) ^ 5 := by
  have hY := one_add_zMaxT_le hT
  have hz := zMaxT_nonneg hT
  unfold rT
  calc Real.exp (π * zMaxT T) * (1 + zMaxT T) ^ 4
      ≤ Real.exp (π * zMaxT T) * Real.exp (π * zMaxT T) ^ 4 := by gcongr
    _ = Real.exp (π * zMaxT T) ^ 5 := by ring

lemma hHT_le {E Bg T : ℝ} (hE : 0 ≤ E) (hBg : 0 ≤ Bg) (hT : 0 ≤ T) :
    hHT E Bg T ≤ (3024 * π + 16128 * E + π ^ 4 * Bg) * Real.exp (π * zMaxT T) ^ 17 := by
  set X := Real.exp (π * zMaxT T)
  have hz := zMaxT_nonneg hT
  have hX : 1 ≤ X := Real.one_le_exp (by positivity)
  have hY := one_add_zMaxT_le hT
  have hr := rT_le hT
  have hr0 := rT_nonneg hT
  have hsT : sT T ≤ X ^ 2 := by
    unfold sT
    calc zMaxT T * X ≤ X * X := by gcongr; linarith
      _ = X ^ 2 := by ring
  have hs0 : 0 ≤ sT T := by unfold sT; positivity
  have h1 : X ≤ X ^ 17 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 17 := pow_le_pow_right₀ hX (by norm_num)
  have h2 : rT T ^ 3 * sT T ≤ X ^ 17 := by
    calc rT T ^ 3 * sT T ≤ (X ^ 5) ^ 3 * X ^ 2 := by gcongr
      _ = X ^ 17 := by ring
  have h3 : 1 ≤ X ^ 17 := one_le_pow₀ hX
  unfold hHT fT
  nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h2 hE, mul_le_mul_of_nonneg_left h3 hBg,
    pow_pos Real.pi_pos 4]

/-- **Numerics.** For `T` large and `s = e^{−κT}`: the low-frequency part is `≤ T⁻⁶` and the
smallness condition `2s²R(T) ≤ m` holds. -/
lemma numericT {E Bg m : ℝ} (hE : 0 ≤ E) (hBg : 0 ≤ Bg) (hm : 0 < m) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T →
      (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ * (Real.exp (-(kapT * T)) *
        hHT E Bg T)) ^ 2 ≤ 1 / T ^ 6 ∧ 2 * Real.exp (-(kapT * T)) ^ 2 * rT T ≤ m := by
  set K := 3024 * π + 16128 * E + π ^ 4 * Bg
  have hK : 0 ≤ K := by positivity
  obtain ⟨T₁, hT₁, h₁⟩ := exists_T0 (((2 * π) ^ 3)⁻¹ * K ^ 2 * Real.exp (612 * π) * 243) 9
  obtain ⟨T₂, hT₂, h₂⟩ := exists_T0 (2 * Real.exp (90 * π) / m) 0
  refine ⟨max T₁ T₂, hT₁.trans (le_max_left _ _), fun T hT => ?_⟩
  have hT0 : 1 ≤ T := hT₁.trans ((le_max_left _ _).trans hT)
  have hTpos : 0 < T := by linarith
  set X := Real.exp (π * zMaxT T)
  set sv := Real.exp (-(kapT * T))
  have hX0 : 0 ≤ X := (Real.exp_pos _).le
  have hH0 : 0 ≤ hHT E Bg T := by
    have := zMaxT_nonneg hTpos.le
    unfold hHT fT rT sT; positivity
  have hHle := hHT_le hE hBg hTpos.le
  have hsX : sv ^ 2 * X ^ 34 = Real.exp (612 * π) * Real.exp (-T) := by
    simp only [sv, X, ← Real.exp_nat_mul, ← Real.exp_add, kapT, zMaxT]
    congr 1; push_cast; ring
  have hsX5 : sv ^ 2 * X ^ 5 = Real.exp (90 * π) * Real.exp (-T) *
      Real.exp (-(174 * π) * T) := by
    simp only [sv, X, ← Real.exp_nat_mul, ← Real.exp_add, kapT, zMaxT]
    congr 1; push_cast; ring
  constructor
  · have hsq : (((2 * π) ^ 3)⁻¹ * (sv * hHT E Bg T)) ^ 2 ≤
        ((2 * π) ^ 3)⁻¹ ^ 2 * (sv ^ 2 * (K ^ 2 * X ^ 34)) := by
      have h2 : hHT E Bg T ^ 2 ≤ K ^ 2 * X ^ 34 := by
        calc hHT E Bg T ^ 2 ≤ (K * X ^ 17) ^ 2 := pow_le_pow_left₀ hH0 hHle 2
          _ = K ^ 2 * X ^ 34 := by ring
      have e1 : (((2 * π) ^ 3)⁻¹ * (sv * hHT E Bg T)) ^ 2 =
          ((2 * π) ^ 3)⁻¹ ^ 2 * (sv ^ 2 * hHT E Bg T ^ 2) := by ring
      rw [e1]
      gcongr
    have hpoly : (2 * T + 3) ^ 3 * T ^ 6 ≤ 243 * (1 + T) ^ 9 := by
      have h1 : 2 * T + 3 ≤ 3 * (1 + T) := by linarith
      have h2 : T ≤ 1 + T := by linarith
      calc (2 * T + 3) ^ 3 * T ^ 6 ≤ (3 * (1 + T)) ^ 3 * (1 + T) ^ 6 := by gcongr
        _ = 27 * (1 + T) ^ 9 := by ring
        _ ≤ 243 * (1 + T) ^ 9 := by
            have : 0 ≤ (1 + T) ^ 9 := by positivity
            linarith
    have hmain := h₁ T ((le_max_left _ _).trans hT)
    rw [le_div_iff₀ (by positivity)]
    calc (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ * (sv * hHT E Bg T)) ^ 2 * T ^ 6
        ≤ (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ ^ 2 * (sv ^ 2 * (K ^ 2 * X ^ 34))) *
            T ^ 6 := by gcongr
      _ = ((2 * π) ^ 3)⁻¹ * K ^ 2 * ((2 * T + 3) ^ 3 * T ^ 6) * (sv ^ 2 * X ^ 34) := by
          field_simp
      _ = ((2 * π) ^ 3)⁻¹ * K ^ 2 * ((2 * T + 3) ^ 3 * T ^ 6) *
            (Real.exp (612 * π) * Real.exp (-T)) := by rw [hsX]
      _ ≤ ((2 * π) ^ 3)⁻¹ * K ^ 2 * (243 * (1 + T) ^ 9) *
            (Real.exp (612 * π) * Real.exp (-T)) := by gcongr
      _ = ((2 * π) ^ 3)⁻¹ * K ^ 2 * Real.exp (612 * π) * 243 * (1 + T) ^ 9 *
            Real.exp (-T) := by ring
      _ ≤ 1 := hmain
  · have hr := rT_le hTpos.le
    have hmain := h₂ T ((le_max_right _ _).trans hT)
    rw [pow_zero, mul_one, div_mul_eq_mul_div, div_le_one hm] at hmain
    have he : Real.exp (-(174 * π) * T) ≤ 1 := Real.exp_le_one_iff.mpr (by
      nlinarith [Real.pi_pos])
    calc 2 * sv ^ 2 * rT T ≤ 2 * sv ^ 2 * X ^ 5 := by gcongr
      _ = 2 * (Real.exp (90 * π) * Real.exp (-T) * Real.exp (-(174 * π) * T)) := by
          rw [mul_assoc, hsX5]
      _ ≤ 2 * (Real.exp (90 * π) * Real.exp (-T) * 1) := by gcongr
      _ = 2 * Real.exp (90 * π) * Real.exp (-T) := by ring
      _ ≤ m := hmain

/-! ### One coefficient difference -/

lemma entryOK_pd {a M : ℝ} {f : R3 → ℝ} (hf : TEntryOK a M f) (j : Fin 3) :
    EntryOK a M (pd j f) :=
  ⟨MathlibExt.Analysis.Scattering.QuadGradForward3D.contDiff_pd (n := 2) hf.1 j,
    (tsupport_pd_subset f j).trans hf.2.1, hf.2.2.2 j⟩

lemma pd_sub_fun {f₁ f₂ : R3 → ℝ} (h₁ : Differentiable ℝ f₁) (h₂ : Differentiable ℝ f₂)
    (j : Fin 3) : pd j (fun x => f₁ x - f₂ x) = fun x => pd j f₁ x - pd j f₂ x := by
  have e : (fun x => f₁ x - f₂ x) = fun x => 1 * f₁ x + (-1) * f₂ x := by funext x; ring
  rw [e, pd_lin h₁ h₂]
  funext x; ring

/-- The difference of two admissible tensor entries. -/
lemma diff_entryT {a M : ℝ} (ha : 0 < a) {f₁ f₂ : R3 → ℝ} (h₁ : TEntryOK a M f₁)
    (h₂ : TEntryOK a M f₂) :
    ContDiff ℝ 3 (fun x => f₁ x - f₂ x) ∧ tsupport (fun x => f₁ x - f₂ x) ⊆ cubeK a ∧
      ∑ j, ∫ x, lap (pd j (fun x => f₁ x - f₂ x)) x ^ 2 ≤ 12 * M ^ 2 ∧
      ∀ x, |f₁ x - f₂ x| ≤ 2 * (CW * |M|) := by
  have hd : ∀ j, pd j (fun x => f₁ x - f₂ x) = fun x => pd j f₁ x - pd j f₂ x := fun j =>
    pd_sub_fun (h₁.1.differentiable (by norm_num)) (h₂.1.differentiable (by norm_num)) j
  refine ⟨h₁.1.sub h₂.1, (tsupport_sub f₁ f₂).trans (union_subset h₁.2.1 h₂.2.1), ?_,
    fun x => ?_⟩
  · have hj : ∀ j, ∫ x, lap (pd j (fun x => f₁ x - f₂ x)) x ^ 2 ≤ 4 * M ^ 2 := fun j => by
      rw [hd j]
      exact (diff_entry ha (entryOK_pd h₁ j) (entryOK_pd h₂ j)).2.2.1
    calc ∑ j, ∫ x, lap (pd j (fun x => f₁ x - f₂ x)) x ^ 2 ≤ ∑ _j : Fin 3, 4 * M ^ 2 :=
          Finset.sum_le_sum fun j _ => hj j
      _ = 12 * M ^ 2 := by simp; ring
  · calc |f₁ x - f₂ x| ≤ |f₁ x| + |f₂ x| := abs_sub _ _
      _ ≤ 2 * (CW * |M|) := by linarith [abs_entryT_le ha h₁ x, abs_entryT_le ha h₂ x]

lemma rT_mono {ρ ρ' : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ ρ') : rT ρ ≤ rT ρ' := by
  have := zMaxT_nonneg h0
  unfold rT zMaxT at *
  gcongr

lemma muT_nonneg {E δ ε ρ : ℝ} (hE : 0 ≤ E) (hδ : 0 ≤ δ) (hε : 0 < ε) (hρ : 0 ≤ ρ) :
    0 ≤ muT E δ ε ρ := by
  have := zMaxT_nonneg hρ
  unfold muT fT rT sT; positivity

lemma muT_mono {E δ ε ρ ρ' : ℝ} (hE : 0 ≤ E) (hδ : 0 ≤ δ) (hε : 0 < ε) (h0 : 0 ≤ ρ)
    (h : ρ ≤ ρ') : muT E δ ε ρ ≤ muT E δ ε ρ' := by
  have hz : zMaxT ρ ≤ zMaxT ρ' := by unfold zMaxT; linarith
  have hz0 := zMaxT_nonneg h0
  have hz0' := zMaxT_nonneg (h0.trans h)
  have hX : Real.exp (π * zMaxT ρ) ≤ Real.exp (π * zMaxT ρ') := by gcongr
  have hr := rT_mono h0 h
  have hr0 := rT_nonneg h0
  have hr0' : 0 ≤ rT ρ' := hr0.trans hr
  have hs : sT ρ ≤ sT ρ' := by unfold sT; gcongr
  have hs0 : 0 ≤ sT ρ := by unfold sT; positivity
  unfold muT fT
  gcongr

lemma design_le_max {μ ρ : ℝ} (hμ : 0 ≤ μ) (hρ : 0 < ρ) :
    9 * (11 * μ / ρ + 3 * μ) ≤ max (126 * μ) (126 * μ / ρ) := by
  rcases le_total ρ 1 with h | h
  · refine le_max_of_le_right ?_
    have : 3 * μ ≤ 3 * μ / ρ := by rw [le_div_iff₀ hρ]; nlinarith
    have e : 126 * μ / ρ = 9 * (11 * μ / ρ + 3 * μ / ρ) := by field_simp; ring
    rw [e]; linarith
  · refine le_max_of_le_left ?_
    have : 11 * μ / ρ ≤ 11 * μ := by rw [div_le_iff₀ hρ]; nlinarith
    linarith

open MeasureTheory in
/-- One coefficient difference, assembled. -/
lemma final_diffT {a M : ℝ} (ha : 0 < a) {g : R3 → ℝ} (hg : ContDiff ℝ 3 g)
    (hs : tsupport g ⊆ cubeK a) (hL : ∑ j, ∫ x, (lap (pd j g) x) ^ 2 ≤ 12 * M ^ 2)
    {E Bg T : ℝ} (hBg : ∀ x, |g x| ≤ Bg) (hE : 0 ≤ E) (hT : 1 ≤ T)
    (hnum : (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ * (Real.exp (-(kapT * T)) *
        hHT E Bg T)) ^ 2 ≤ 1 / T ^ 6)
    (hgF : ∀ ξ : R3, ξ ≠ 0 → QuadGradForward3D.eNorm ξ ≤ T → ‖FQz g (phase ξ)‖ ≤
      max (126 * muT E (Real.exp (-(kapT * T)) ^ 6) (Real.exp (-(kapT * T)) ^ 2) (QuadGradForward3D.eNorm ξ))
        (126 * muT E (Real.exp (-(kapT * T)) ^ 6) (Real.exp (-(kapT * T)) ^ 2) (QuadGradForward3D.eNorm ξ) /
          QuadGradForward3D.eNorm ξ)) :
    ∫ x in cubeQ, g x ^ 2 ≤ (1 + 12 * M ^ 2) / T ^ 6 := by
  set s := Real.exp (-(kapT * T))
  have hs0 : 0 < s := Real.exp_pos _
  have hs1 : s ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [kapT_pos])
  have hδ : 0 ≤ s ^ 6 := by positivity
  have hε : 0 < s ^ 2 := by positivity
  set W := 126 * muT E (s ^ 6) (s ^ 2) T
  have hmT : 0 ≤ muT E (s ^ 6) (s ^ 2) T := muT_nonneg hE hδ hε (by linarith)
  have hW : 0 ≤ W := by positivity
  have hk : ∀ k : Z3, k ≠ 0 → kn k < T → ‖FQz g (phase (zR k))‖ ≤ W := by
    intro k hk hkT
    have h1 := one_le_kn hk
    have hξ : zR k ≠ 0 := ne_zero_of_eNorm_pos (by rw [eNorm_zR]; linarith)
    refine (hgF _ hξ (by rw [eNorm_zR]; exact hkT.le)).trans (max_le ?_ ?_) <;> rw [eNorm_zR]
    · have := muT_mono hE hδ hε (by linarith) hkT.le
      linarith
    · rw [div_le_iff₀ (by linarith)]
      have := muT_mono hE hδ hε (by linarith) hkT.le
      have h0 := muT_nonneg hE hδ hε (by linarith : (0 : ℝ) ≤ kn k)
      nlinarith
  have h0 : ‖FQz g (phase (xi0 s))‖ ≤ W / s := by
    have hξ : xi0 s ≠ 0 := ne_zero_of_eNorm_pos (by rw [eNorm_xi0 hs0.le]; exact hs0)
    have hm := muT_mono hE hδ hε hs0.le (hs1.trans hT)
    refine (hgF _ hξ (by rw [eNorm_xi0 hs0.le]; linarith)).trans (max_le ?_ ?_) <;>
      rw [eNorm_xi0 hs0.le]
    · rw [le_div_iff₀ hs0]
      have h0 := muT_nonneg hE hδ hε hs0.le
      nlinarith
    · gcongr; simp only [W]; linarith
  have hD := diff_L2_le6 ha hg hs hL hBg hT hs0 hs1 hW hk h0
  rw [W_div_sT hs0] at hD
  have hQ : ∫ x in cubeQ, g x ^ 2 = ∫ x, g x ^ 2 := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (cubeK_subset_cubeQ ha (hs h))]
    ring
  rw [hQ]
  have hT6 : 0 < T ^ 6 := by positivity
  calc ∫ x, g x ^ 2 ≤ 1 / T ^ 6 + 12 * M ^ 2 / T ^ 6 := hD.trans (by gcongr)
    _ = (1 + 12 * M ^ 2) / T ^ 6 := by ring

/-! ### The frozen theorem -/

/-- **Theorem T** (R5): log stability of `A₁` for `−∇·((I + Σₖ uᵏAₖ(x))∇u) = 0` on `(0,π)³`,
`‖A₁ − A₁′‖_{L²(Q)} ≤ C (log 1/δ)⁻³`. `r₁ = uniqRadT M` is explicit, `C = 3(6κ)³√(1+12M²)`,
`κ = 102π + 1/2`, is explicit and independent of `a`, `ρ₀`, `r₀`, `N`; `δ₀` exists but is not
explicit. Wording: first stability estimate for an `x`-dependent symmetric `A₁(x)` with known
linear part `I`; uniqueness already known; medium confidence. Non-vacuity of the hypothesis is shown
only for `P = P′ = 0` (`tNeumannClose_zero`). -/
theorem quasiTensorStabThmT : QuasiTensorStabThmT := by
  intro a ha ha2 M hM
  refine ⟨uniqRadT M, uniqRadT_pos M, ?_⟩
  intro ρ₀ r₀ hρ₀ hr₀ hρ₀1 hr₀1
  obtain ⟨hsmall, hhalf⟩ := small_of_le_uniqRadT hρ₀1 hr₀1
  obtain ⟨ρ₁, hρ₁, E, hE, hF⟩ := freqT_bound ha ha2 M hr₀
  set Bg := 2 * (CW * |M|)
  have hBg : 0 ≤ Bg := by have := CW_nonneg; positivity
  obtain ⟨T₀, hT₀1, hT₀⟩ := numericT hE hBg (lt_min hρ₁ hρ₀)
  have hkap := kapT_pos
  set L := √(1 + 12 * M ^ 2)
  have hL0 : 0 < L := Real.sqrt_pos.mpr (by positivity)
  refine ⟨3 * (6 * kapT) ^ 3 * L, Real.exp (-(6 * kapT * T₀)), by positivity, Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by nlinarith), ?_⟩
  intro N P P' hP hP' δ hδ hδ₀ hN
  have hD := tDataClose_of_neumannClose ha hP hP' hsmall hhalf hN
  set T := Real.log (1 / δ) / (6 * kapT)
  have hlog : 6 * kapT * T₀ ≤ Real.log (1 / δ) := by
    rw [one_div, Real.log_inv, le_neg]
    calc Real.log δ ≤ Real.log (Real.exp (-(6 * kapT * T₀))) := Real.log_le_log hδ hδ₀
      _ = -(6 * kapT * T₀) := Real.log_exp _
  have hTT₀ : T₀ ≤ T := by rw [le_div_iff₀ (by positivity)]; linarith
  have hT1 : 1 ≤ T := hT₀1.trans hTT₀
  obtain ⟨hnum, hsm⟩ := hT₀ T hTT₀
  set s := Real.exp (-(kapT * T))
  have hs6 : s ^ 6 = δ := by
    rw [← Real.exp_nat_mul]
    have : (6 : ℕ) * -(kapT * T) = -Real.log (1 / δ) := by
      simp only [T]; field_simp; push_cast; ring
    rw [this, Real.exp_neg, Real.exp_log (by positivity)]; simp
  have hs0 : 0 < s := Real.exp_pos _
  have hε : 0 < s ^ 2 := by positivity
  have hFF : ∀ i j, ∀ ξ : R3, ξ ≠ 0 → QuadGradForward3D.eNorm ξ ≤ T →
      ‖FQz (fun x => P 0 i j x - P' 0 i j x) (phase ξ)‖ ≤
        max (126 * muT E (s ^ 6) (s ^ 2) (QuadGradForward3D.eNorm ξ))
          (126 * muT E (s ^ 6) (s ^ 2) (QuadGradForward3D.eNorm ξ) / QuadGradForward3D.eNorm ξ) := by
    intro i j ξ hξ hξT
    have hr : 2 * s ^ 2 * rT (QuadGradForward3D.eNorm ξ) ≤ min ρ₁ ρ₀ :=
      (mul_le_mul_of_nonneg_left (rT_mono (eNorm_pos hξ).le hξT) (by positivity)).trans hsm
    have hμ0 : 0 ≤ muT E (s ^ 6) (s ^ 2) (QuadGradForward3D.eNorm ξ) :=
      muT_nonneg hE (by positivity) hε (eNorm_pos hξ).le
    refine le_trans ?_ (design_le_max hμ0 (eNorm_pos hξ))
    rw [hs6]
    exact hF N P P' hP hP' ρ₀ δ hδ.le hD ξ hξ (s ^ 2) hε (hr.trans (min_le_left _ _))
      (hr.trans (min_le_right _ _)) i j
  have hA : ∀ i j, ∫ x in cubeQ, (P 0 i j x - P' 0 i j x) ^ 2 ≤ (1 + 12 * M ^ 2) / T ^ 6 :=
    fun i j => by
      have h := diff_entryT ha (hP.2 0 i j) (hP'.2 0 i j)
      exact final_diffT ha h.1 h.2.1 h.2.2.1 h.2.2.2 hE hT1 hnum (hFF i j)
  have hT3 : 0 < T ^ 3 := by positivity
  have hsq : √((1 + 12 * M ^ 2) / T ^ 6) = L / T ^ 3 := by
    rw [Real.sqrt_div' _ (by positivity), show T ^ 6 = (T ^ 3) ^ 2 by ring,
      Real.sqrt_sq hT3.le]
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, ∫ x in cubeQ, (P 0 i j x - P' 0 i j x) ^ 2 ≤
      9 * ((1 + 12 * M ^ 2) / T ^ 6) := by
    calc _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (1 + 12 * M ^ 2) / T ^ 6 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hA i j
      _ = 9 * ((1 + 12 * M ^ 2) / T ^ 6) := by simp; ring
  have h1 : a1L2Diff P P' ≤ 3 * (L / T ^ 3) := by
    unfold a1L2Diff
    calc _ ≤ √(9 * ((1 + 12 * M ^ 2) / T ^ 6)) := Real.sqrt_le_sqrt hsum
      _ = 3 * (L / T ^ 3) := by
          rw [Real.sqrt_mul (by norm_num), hsq, show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hlogpos : 0 < Real.log (1 / δ) := by nlinarith
  have hTdef : T ^ 3 = Real.log (1 / δ) ^ 3 / (6 * kapT) ^ 3 := by
    simp only [T]; field_simp
  have hrp : Real.log (1 / δ) ^ (-3 : ℝ) = 1 / Real.log (1 / δ) ^ 3 := by
    rw [Real.rpow_neg hlogpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_div, one_div]
  calc a1L2Diff P P' ≤ 3 * (L / T ^ 3) := h1
    _ = 3 * (6 * kapT) ^ 3 * L * Real.log (1 / δ) ^ (-3 : ℝ) := by
        rw [hrp, hTdef]; field_simp

end MathlibExt.Analysis.Scattering.QuasiTensorForward3D
