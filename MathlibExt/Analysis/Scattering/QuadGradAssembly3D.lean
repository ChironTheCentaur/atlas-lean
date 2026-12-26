/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradParseval3D

/-!
# Assembly: proof of `QuadGradStabThmQ`

Rung R7c of `quadgrad-stab-3d`. Per coefficient difference `g`: Parseval split with the
per-frequency bound below `T` and the `T⁻⁴` tail above it; then `ε = δ^{1/3}`,
`T = log(1/δ)/(6κ)`, `κ = 78π + 1/2`.
-/

@[expose] public section

noncomputable section

open Set Real

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D

/-- The nearby frequency `(s, 0, 0)` used for `ξ = 0`. -/
def xi0 (s : ℝ) : R3 := ![s, 0, 0]

/-- One coefficient difference: `∫g² ≤ (2π)³(2T+3)³B² + L/T⁴`, `B = (2π)⁻³(W/s + π⁴sB_g)`. -/
theorem diff_L2_le {a : ℝ} (ha : 0 < a) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hs : tsupport g ⊆ cubeK a) {L Bg T s W : ℝ} (hL : ∫ x, (lap g x) ^ 2 ≤ L)
    (hBg : ∀ x, |g x| ≤ Bg) (hT : 1 ≤ T) (hs0 : 0 < s) (hs1 : s ≤ 1) (hW : 0 ≤ W)
    (hk : ∀ k : Z3, k ≠ 0 → kn k < T → ‖FQz g (phase (zR k))‖ ≤ W)
    (h0 : ‖FQz g (phase (xi0 s))‖ ≤ W / s) :
    ∫ x, g x ^ 2 ≤ (2 * π) ^ 3 * (2 * T + 3) ^ 3 *
      (((2 * π) ^ 3)⁻¹ * (W / s + π ^ 4 * s * Bg)) ^ 2 + L / T ^ 4 := by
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
  have hP := parseval_split ha hg hs (by linarith) hB
  have hceil : (2 * (⌈T⌉₊ : ℝ) + 1) ^ 3 ≤ (2 * T + 3) ^ 3 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ T)
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hT4 : 0 < T ^ 4 := by positivity
  have hP2 : ((2 * π) ^ 3)⁻¹ * ∫ x, g x ^ 2 ≤ (2 * T + 3) ^ 3 * B ^ 2 +
      (T ^ 4)⁻¹ * (((2 * π) ^ 3)⁻¹ * L) := by
    refine hP.trans (add_le_add (by gcongr) ?_)
    gcongr
  have := mul_le_mul_of_nonneg_left hP2 hπ.le
  rw [← mul_assoc, mul_inv_cancel₀ hπ.ne', one_mul] at this
  calc ∫ x, g x ^ 2 ≤ (2 * π) ^ 3 * ((2 * T + 3) ^ 3 * B ^ 2 +
        (T ^ 4)⁻¹ * (((2 * π) ^ 3)⁻¹ * L)) := this
    _ = (2 * π) ^ 3 * (2 * T + 3) ^ 3 * B ^ 2 + L / T ^ 4 := by
        field_simp

/-! ### Asymptotics -/

lemma exists_T0 (C : ℝ) (n : ℕ) : ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T →
    C * (1 + T) ^ n * Real.exp (-T) ≤ 1 := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (Filter.tendsto_atTop_add_const_left Filter.atTop 1 Filter.tendsto_id)
  have hε : (0 : ℝ) < 1 / ((|C| + 1) * Real.exp 1) := by positivity
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 h).2 _ hε)
  refine ⟨max T₁ 1, le_max_right _ _, fun T hT => ?_⟩
  have h1 := (hT₁ T ((le_max_left _ _).trans hT)).le
  simp only [Function.comp_apply, id] at h1
  have he : Real.exp (-T) = Real.exp 1 * Real.exp (-(1 + T)) := by
    rw [← Real.exp_add]; ring_nf
  have hpos : 0 ≤ (1 + T) ^ n * Real.exp (-(1 + T)) := by
    have : 0 ≤ 1 + T := by linarith [le_max_right T₁ 1]
    positivity
  rw [le_div_iff₀ (by positivity)] at h1
  calc C * (1 + T) ^ n * Real.exp (-T) = C * Real.exp 1 * ((1 + T) ^ n * Real.exp (-(1 + T))) := by
        rw [he]; ring
    _ ≤ |C| * Real.exp 1 * ((1 + T) ^ n * Real.exp (-(1 + T))) := by
        gcongr; exact le_abs_self C
    _ ≤ (|C| + 1) * Real.exp 1 * ((1 + T) ^ n * Real.exp (-(1 + T))) := by gcongr; linarith
    _ = (1 + T) ^ n * Real.exp (-(1 + T)) * ((|C| + 1) * Real.exp 1) := by ring
    _ ≤ 1 := h1

lemma one_add_zMax_le {T : ℝ} (hT : 0 ≤ T) : 1 + zMax T ≤ Real.exp (π * zMax T) := by
  have hz : 0 ≤ zMax T := by unfold zMax; positivity
  calc 1 + zMax T ≤ Real.exp (zMax T) := by linarith [Real.add_one_le_exp (zMax T)]
    _ ≤ Real.exp (π * zMax T) := Real.exp_le_exp.mpr (le_mul_of_one_le_left hz
        (by linarith [Real.pi_gt_three]))

/-- `κ = 78π + 1/2`. -/
def kap : ℝ := 78 * π + 1 / 2

/-- The low-frequency budget `W/s + π⁴sB_g` factors as `s·H`. -/
def hH (E Bg T : ℝ) : ℝ := 72 * (4 * fSz T + 64 * E * rSz T ^ 3 * sSz T) + π ^ 4 * Bg

lemma W_div_s {E Bg T s : ℝ} (hs : 0 < s) :
    72 * muF E (s ^ 6) (s ^ 2) T / s + π ^ 4 * s * Bg = s * hH E Bg T := by
  unfold muF hH
  field_simp
  ring

lemma hH_le {E Bg T : ℝ} (hE : 0 ≤ E) (hBg : 0 ≤ Bg) (hT : 0 ≤ T) :
    hH E Bg T ≤ (864 * π + 4608 * E + π ^ 4 * Bg) * Real.exp (π * zMax T) ^ 13 := by
  set X := Real.exp (π * zMax T)
  have hX : 1 ≤ X := Real.one_le_exp (by unfold zMax; positivity)
  have hY := one_add_zMax_le hT
  have hr : rSz T ≤ X ^ 4 := by
    unfold rSz
    calc X * (1 + zMax T) ^ 3 ≤ X * X ^ 3 := by gcongr; unfold zMax; positivity
      _ = X ^ 4 := by ring
  have hr0 : 0 ≤ rSz T := by unfold rSz zMax; positivity
  have h1 : X ≤ X ^ 13 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 13 := pow_le_pow_right₀ hX (by norm_num)
  have h2 : rSz T ^ 3 * X ≤ X ^ 13 := by
    calc rSz T ^ 3 * X ≤ (X ^ 4) ^ 3 * X := by gcongr
      _ = X ^ 13 := by ring
  have h3 : 1 ≤ X ^ 13 := one_le_pow₀ hX
  unfold hH fSz sSz
  nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h2 hE, mul_le_mul_of_nonneg_left h3 hBg,
    pow_pos Real.pi_pos 4]

/-- **Numerics.** For `T` large and `s = e^{−κT}`: the low-frequency part is `≤ T⁻⁴` and the
smallness condition `2s²R(T) ≤ m` holds. -/
lemma numeric {E Bg m : ℝ} (hE : 0 ≤ E) (hBg : 0 ≤ Bg) (hm : 0 < m) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T →
      (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ * (Real.exp (-(kap * T)) *
        hH E Bg T)) ^ 2 ≤ 1 / T ^ 4 ∧ 2 * Real.exp (-(kap * T)) ^ 2 * rSz T ≤ m := by
  set K := 864 * π + 4608 * E + π ^ 4 * Bg
  have hK : 0 ≤ K := by positivity
  obtain ⟨T₁, hT₁, h₁⟩ := exists_T0 (((2 * π) ^ 3)⁻¹ * K ^ 2 * Real.exp (312 * π) * 27) 7
  obtain ⟨T₂, hT₂, h₂⟩ := exists_T0 (2 * Real.exp (48 * π) / m) 0
  refine ⟨max T₁ T₂, hT₁.trans (le_max_left _ _), fun T hT => ?_⟩
  have hT0 : 1 ≤ T := hT₁.trans ((le_max_left _ _).trans hT)
  have hTpos : 0 < T := by linarith
  set X := Real.exp (π * zMax T)
  set sv := Real.exp (-(kap * T))
  have hX0 : 0 ≤ X := (Real.exp_pos _).le
  have hH0 : 0 ≤ hH E Bg T := by unfold hH fSz rSz sSz zMax; positivity
  have hHle := hH_le hE hBg hTpos.le
  have hsX : sv ^ 2 * X ^ 26 = Real.exp (312 * π) * Real.exp (-T) := by
    simp only [sv, X, ← Real.exp_nat_mul, ← Real.exp_add, kap, zMax]
    congr 1; push_cast; ring
  have hsX4 : sv ^ 2 * X ^ 4 = Real.exp (48 * π) * Real.exp (-T) *
      Real.exp (-(132 * π) * T) := by
    simp only [sv, X, ← Real.exp_nat_mul, ← Real.exp_add, kap, zMax]
    congr 1; push_cast; ring
  constructor
  · have hsq : (((2 * π) ^ 3)⁻¹ * (sv * hH E Bg T)) ^ 2 ≤
        ((2 * π) ^ 3)⁻¹ ^ 2 * (sv ^ 2 * (K ^ 2 * X ^ 26)) := by
      have h2 : hH E Bg T ^ 2 ≤ K ^ 2 * X ^ 26 := by
        calc hH E Bg T ^ 2 ≤ (K * X ^ 13) ^ 2 := pow_le_pow_left₀ hH0 hHle 2
          _ = K ^ 2 * X ^ 26 := by ring
      have e1 : (((2 * π) ^ 3)⁻¹ * (sv * hH E Bg T)) ^ 2 =
          ((2 * π) ^ 3)⁻¹ ^ 2 * (sv ^ 2 * hH E Bg T ^ 2) := by ring
      rw [e1]
      gcongr
    have hpoly : (2 * T + 3) ^ 3 * T ^ 4 ≤ 27 * (1 + T) ^ 7 := by
      have h1 : 2 * T + 3 ≤ 3 * (1 + T) := by linarith
      have h2 : T ≤ 1 + T := by linarith
      calc (2 * T + 3) ^ 3 * T ^ 4 ≤ (3 * (1 + T)) ^ 3 * (1 + T) ^ 4 := by gcongr
        _ = 27 * (1 + T) ^ 7 := by ring
    have hmain := h₁ T ((le_max_left _ _).trans hT)
    rw [le_div_iff₀ (by positivity)]
    calc (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ * (sv * hH E Bg T)) ^ 2 * T ^ 4
        ≤ (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ ^ 2 * (sv ^ 2 * (K ^ 2 * X ^ 26))) *
            T ^ 4 := by gcongr
      _ = ((2 * π) ^ 3)⁻¹ * K ^ 2 * ((2 * T + 3) ^ 3 * T ^ 4) * (sv ^ 2 * X ^ 26) := by
          field_simp
      _ = ((2 * π) ^ 3)⁻¹ * K ^ 2 * ((2 * T + 3) ^ 3 * T ^ 4) *
            (Real.exp (312 * π) * Real.exp (-T)) := by rw [hsX]
      _ ≤ ((2 * π) ^ 3)⁻¹ * K ^ 2 * (27 * (1 + T) ^ 7) *
            (Real.exp (312 * π) * Real.exp (-T)) := by gcongr
      _ = ((2 * π) ^ 3)⁻¹ * K ^ 2 * Real.exp (312 * π) * 27 * (1 + T) ^ 7 * Real.exp (-T) := by
          ring
      _ ≤ 1 := hmain
  · have hr : rSz T ≤ X ^ 4 := by
      unfold rSz
      have hY := one_add_zMax_le hTpos.le
      calc X * (1 + zMax T) ^ 3 ≤ X * X ^ 3 := by gcongr; unfold zMax; positivity
        _ = X ^ 4 := by ring
    have hmain := h₂ T ((le_max_right _ _).trans hT)
    rw [pow_zero, mul_one, div_mul_eq_mul_div, div_le_one hm] at hmain
    have he : Real.exp (-(132 * π) * T) ≤ 1 := Real.exp_le_one_iff.mpr (by
      nlinarith [Real.pi_pos])
    calc 2 * sv ^ 2 * rSz T ≤ 2 * sv ^ 2 * X ^ 4 := by gcongr
      _ = 2 * (Real.exp (48 * π) * Real.exp (-T) * Real.exp (-(132 * π) * T)) := by
          rw [mul_assoc, hsX4]
      _ ≤ 2 * (Real.exp (48 * π) * Real.exp (-T) * 1) := by gcongr
      _ = 2 * Real.exp (48 * π) * Real.exp (-T) := by ring
      _ ≤ m := hmain

/-! ### One coefficient difference -/

open MeasureTheory in
lemma integrable_lap_sq {a M : ℝ} {f : R3 → ℝ} (hf : EntryOK a M f) :
    Integrable (fun x => lap f x ^ 2) := by
  have hc : HasCompactSupport (lap f) :=
    hasCompactSupport_of_cubeK ((tsupport_lap_subset f).trans hf.2.1)
  have hcont : Continuous (fun x => lap f x ^ 2) := (continuous_lap_of_contDiff hf.1).pow 2
  exact hcont.integrable_of_hasCompactSupport
    (hc.comp_left (g := fun y : ℝ => y ^ 2) (by simp))

open MeasureTheory in
/-- The difference of two admissible entries. -/
lemma diff_entry {a M : ℝ} (ha : 0 < a) {f₁ f₂ : R3 → ℝ} (h₁ : EntryOK a M f₁)
    (h₂ : EntryOK a M f₂) :
    ContDiff ℝ 2 (fun x => f₁ x - f₂ x) ∧ tsupport (fun x => f₁ x - f₂ x) ⊆ cubeK a ∧
      ∫ x, lap (fun x => f₁ x - f₂ x) x ^ 2 ≤ 4 * M ^ 2 ∧
      ∀ x, |f₁ x - f₂ x| ≤ 2 * (CW * |M|) := by
  have hn : ContDiff ℝ 2 (fun x => -1 * f₂ x) := contDiff_const.mul h₂.1
  have hlap : lap (fun x => f₁ x - f₂ x) = fun x => lap f₁ x - lap f₂ x := by
    funext x
    have e : (fun x => f₁ x - f₂ x) = fun y => f₁ y + -1 * f₂ y := by funext y; ring
    rw [e, lap_add h₁.1 hn, lap_const_mul (-1) h₂.1]; ring
  refine ⟨h₁.1.sub h₂.1, ?_, ?_, fun x => ?_⟩
  · refine (tsupport_sub f₁ f₂).trans (union_subset h₁.2.1 h₂.2.1)
  · rw [hlap]
    calc ∫ x, (lap f₁ x - lap f₂ x) ^ 2 ≤ ∫ x, (2 * lap f₁ x ^ 2 + 2 * lap f₂ x ^ 2) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
            (((integrable_lap_sq h₁).const_mul 2).add ((integrable_lap_sq h₂).const_mul 2))
            (Filter.Eventually.of_forall fun x => by
              nlinarith [sq_nonneg (lap f₁ x + lap f₂ x)])
      _ = 2 * (∫ x, lap f₁ x ^ 2) + 2 * ∫ x, lap f₂ x ^ 2 := by
          rw [integral_add ((integrable_lap_sq h₁).const_mul 2)
            ((integrable_lap_sq h₂).const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ 4 * M ^ 2 := by linarith [h₁.2.2, h₂.2.2]
  · calc |f₁ x - f₂ x| ≤ |f₁ x| + |f₂ x| := abs_sub _ _
      _ ≤ 2 * (CW * |M|) := by linarith [abs_entry_le ha h₁ x, abs_entry_le ha h₂ x]

/-! ### Monotonicity and the two kinds of frequency -/

lemma rSz_mono {ρ ρ' : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ ρ') : rSz ρ ≤ rSz ρ' := by
  unfold rSz zMax
  gcongr

lemma muF_nonneg {E δ ε ρ : ℝ} (hE : 0 ≤ E) (hδ : 0 ≤ δ) (hε : 0 < ε) (hρ : 0 ≤ ρ) :
    0 ≤ muF E δ ε ρ := by
  unfold muF fSz rSz sSz zMax; positivity

lemma muF_mono {E δ ε ρ ρ' : ℝ} (hE : 0 ≤ E) (hδ : 0 ≤ δ) (hε : 0 < ε) (h0 : 0 ≤ ρ)
    (h : ρ ≤ ρ') : muF E δ ε ρ ≤ muF E δ ε ρ' := by
  have hX : Real.exp (π * zMax ρ) ≤ Real.exp (π * zMax ρ') := by
    unfold zMax; gcongr
  have hr := rSz_mono h0 h
  have hr0 : 0 ≤ rSz ρ := by unfold rSz zMax; positivity
  have hr0' : 0 ≤ rSz ρ' := hr0.trans hr
  unfold muF fSz sSz
  gcongr

lemma eNorm_zR (k : Z3) : eNorm (zR k) = kn k := rfl

lemma eNorm_xi0 {s : ℝ} (hs : 0 ≤ s) : eNorm (xi0 s) = s := by
  simp [eNorm, xi0, Fin.sum_univ_three, Real.sqrt_sq hs]

lemma ne_zero_of_eNorm_pos {ξ : R3} (h : 0 < eNorm ξ) : ξ ≠ 0 := by
  rintro rfl; simp [eNorm] at h

open MeasureTheory in
/-- One coefficient difference, assembled. -/
lemma final_diff {a M : ℝ} (ha : 0 < a) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hs : tsupport g ⊆ cubeK a) (hL : ∫ x, (lap g x) ^ 2 ≤ 4 * M ^ 2) {E Bg T : ℝ}
    (hBg : ∀ x, |g x| ≤ Bg) (hE : 0 ≤ E) (hT : 1 ≤ T)
    (hnum : (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ * (Real.exp (-(kap * T)) *
        hH E Bg T)) ^ 2 ≤ 1 / T ^ 4)
    (hgF : ∀ ξ : R3, ξ ≠ 0 → eNorm ξ ≤ T → ‖FQz g (phase ξ)‖ ≤
      max (muF E (Real.exp (-(kap * T)) ^ 6) (Real.exp (-(kap * T)) ^ 2) (eNorm ξ))
        (72 * muF E (Real.exp (-(kap * T)) ^ 6) (Real.exp (-(kap * T)) ^ 2) (eNorm ξ) /
          eNorm ξ)) :
    ∫ x in cubeQ, g x ^ 2 ≤ (1 + 4 * M ^ 2) / T ^ 4 := by
  set s := Real.exp (-(kap * T))
  have hs0 : 0 < s := Real.exp_pos _
  have hkap : 0 < kap := by unfold kap; positivity
  have hs1 : s ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hδ : 0 ≤ s ^ 6 := by positivity
  have hε : 0 < s ^ 2 := by positivity
  set W := 72 * muF E (s ^ 6) (s ^ 2) T
  have hmT : 0 ≤ muF E (s ^ 6) (s ^ 2) T := muF_nonneg hE hδ hε (by linarith)
  have hW : 0 ≤ W := by positivity
  have hk : ∀ k : Z3, k ≠ 0 → kn k < T → ‖FQz g (phase (zR k))‖ ≤ W := by
    intro k hk hkT
    have h1 := one_le_kn hk
    have hξ : zR k ≠ 0 := ne_zero_of_eNorm_pos (by rw [eNorm_zR]; linarith)
    refine (hgF _ hξ (by rw [eNorm_zR]; exact hkT.le)).trans (max_le ?_ ?_) <;> rw [eNorm_zR]
    · have := muF_mono hE hδ hε (by linarith) hkT.le
      linarith
    · rw [div_le_iff₀ (by linarith)]
      have := muF_mono hE hδ hε (by linarith) hkT.le
      have h0 := muF_nonneg hE hδ hε (by linarith : (0 : ℝ) ≤ kn k)
      nlinarith
  have h0 : ‖FQz g (phase (xi0 s))‖ ≤ W / s := by
    have hξ : xi0 s ≠ 0 := ne_zero_of_eNorm_pos (by rw [eNorm_xi0 hs0.le]; exact hs0)
    have hm := muF_mono hE hδ hε hs0.le (hs1.trans hT)
    refine (hgF _ hξ (by rw [eNorm_xi0 hs0.le]; linarith)).trans (max_le ?_ ?_) <;>
      rw [eNorm_xi0 hs0.le]
    · rw [le_div_iff₀ hs0]
      have h0 := muF_nonneg hE hδ hε hs0.le
      nlinarith
    · gcongr; simp only [W]; linarith
  have hBg0 : 0 ≤ Bg := (abs_nonneg _).trans (hBg 0)
  have hD := diff_L2_le ha hg hs hL hBg hT hs0 hs1 hW hk h0
  rw [W_div_s hs0] at hD
  have hQ : ∫ x in cubeQ, g x ^ 2 = ∫ x, g x ^ 2 := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (cubeK_subset_cubeQ ha (hs h))]
    ring
  rw [hQ]
  have hT4 : 0 < T ^ 4 := by positivity
  calc ∫ x, g x ^ 2 ≤ 1 / T ^ 4 + 4 * M ^ 2 / T ^ 4 := hD.trans (by gcongr)
    _ = (1 + 4 * M ^ 2) / T ^ 4 := by ring

/-! ### The frozen theorem -/

/-- **Theorem Q** (R7c): log stability for `−Δu + ⟨A∇u,∇u⟩ + qu² = 0` on `(0,π)³`.
`C = 144κ²√(1+4M²)`, `κ = 78π + 1/2`, is explicit and independent of `a`, `ρ₀`, `r₀`; `δ₀` exists
but is not explicit. Possibly new, medium confidence.

Caveats: (1) the hypothesis `QGDataClose` says *every pair of small solutions has δ-close Neumann
data*. Uniqueness of small solutions is proved separately for `ρ₀, r₀ ≤ uniqRad M` (explicit
in `M`; `isSmallSol_unique` in `QuadGradUnique3D`), and there `quadGradStab_neumannClose` gives
the bound from δ-close Neumann maps; for larger `ρ₀, r₀` the frozen file's line on uniqueness is
a paper claim (Prop. F), not a Lean fact. Non-vacuity of the hypothesis is shown only for
`P₁ = P₂ = 0` (`qgDataClose_zero`). (2) The coefficients are `C²` (the paper allows `H²`).
(3) Frequency zero is handled by one nearby frequency `(s,0,0)`, not by the paper's half-integer
lattice. -/
theorem quadGradStabThmQ : QuadGradStabThmQ := by
  intro a ha ha2 M hM ρ₀ r₀ hρ₀ hr₀
  obtain ⟨ρ₁, hρ₁, E, hE, hF⟩ := freq_bound ha ha2 M hr₀
  set Bg := 2 * (CW * |M|)
  have hBg : 0 ≤ Bg := by have := CW_nonneg; positivity
  obtain ⟨T₀, hT₀1, hT₀⟩ := numeric hE hBg (lt_min hρ₁ hρ₀)
  have hkap : 0 < kap := by unfold kap; positivity
  set L := √(1 + 4 * M ^ 2)
  have hL0 : 0 < L := Real.sqrt_pos.mpr (by positivity)
  refine ⟨144 * kap ^ 2 * L, Real.exp (-(6 * kap * T₀)), by positivity, Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by nlinarith), ?_⟩
  intro P₁ P₂ hP₁ hP₂ δ hδ hδ₀ hD
  set T := Real.log (1 / δ) / (6 * kap)
  have hlog : 6 * kap * T₀ ≤ Real.log (1 / δ) := by
    rw [one_div, Real.log_inv, le_neg]
    calc Real.log δ ≤ Real.log (Real.exp (-(6 * kap * T₀))) := Real.log_le_log hδ hδ₀
      _ = -(6 * kap * T₀) := Real.log_exp _
  have hTT₀ : T₀ ≤ T := by rw [le_div_iff₀ (by positivity)]; linarith
  have hT1 : 1 ≤ T := hT₀1.trans hTT₀
  obtain ⟨hnum, hsm⟩ := hT₀ T hTT₀
  set s := Real.exp (-(kap * T))
  have hs6 : s ^ 6 = δ := by
    rw [← Real.exp_nat_mul]
    have : (6 : ℕ) * -(kap * T) = -Real.log (1 / δ) := by
      simp only [T]; field_simp; push_cast; ring
    rw [this, Real.exp_neg, Real.exp_log (by positivity)]; simp
  have hs0 : 0 < s := Real.exp_pos _
  have hε : 0 < s ^ 2 := by positivity
  -- the frequency bounds at `δ = s⁶`, `ε = s²`
  have hFF : ∀ ξ : R3, ξ ≠ 0 → eNorm ξ ≤ T →
      ‖FQz (fun x => P₁.q x - P₂.q x) (phase ξ)‖ ≤ muF E (s ^ 6) (s ^ 2) (eNorm ξ) ∧
      ∀ i j, ‖FQz (fun x => P₁.A i j x - P₂.A i j x) (phase ξ)‖ ≤
        72 * muF E (s ^ 6) (s ^ 2) (eNorm ξ) / eNorm ξ := by
    intro ξ hξ hξT
    have hr : 2 * s ^ 2 * rSz (eNorm ξ) ≤ min ρ₁ ρ₀ :=
      (mul_le_mul_of_nonneg_left (rSz_mono (eNorm_pos hξ).le hξT) (by positivity)).trans hsm
    rw [hs6]
    exact hF P₁ P₂ hP₁ hP₂ ρ₀ δ hδ.le hD ξ hξ (s ^ 2) hε (hr.trans (min_le_left _ _))
      (hr.trans (min_le_right _ _))
  have hq := diff_entry ha hP₁.2.2 hP₂.2.2
  have hqI := final_diff ha hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 hE hT1 hnum
    (fun ξ hξ hξT => (hFF ξ hξ hξT).1.trans (le_max_left _ _))
  have hA : ∀ i j, ∫ x in cubeQ, (P₁.A i j x - P₂.A i j x) ^ 2 ≤ (1 + 4 * M ^ 2) / T ^ 4 :=
    fun i j => by
      have h := diff_entry ha (hP₁.2.1 i j) (hP₂.2.1 i j)
      exact final_diff ha h.1 h.2.1 h.2.2.1 h.2.2.2 hE hT1 hnum
        (fun ξ hξ hξT => ((hFF ξ hξ hξT).2 i j).trans (le_max_right _ _))
  -- sum up
  have hT2 : 0 < T ^ 2 := by positivity
  have hsq : √((1 + 4 * M ^ 2) / T ^ 4) = L / T ^ 2 := by
    rw [Real.sqrt_div' _ (by positivity), show T ^ 4 = (T ^ 2) ^ 2 by ring,
      Real.sqrt_sq hT2.le]
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, ∫ x in cubeQ, (P₁.A i j x - P₂.A i j x) ^ 2 ≤
      9 * ((1 + 4 * M ^ 2) / T ^ 4) := by
    calc _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (1 + 4 * M ^ 2) / T ^ 4 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hA i j
      _ = 9 * ((1 + 4 * M ^ 2) / T ^ 4) := by simp; ring
  have h1 : √(∑ i : Fin 3, ∑ j : Fin 3, ∫ x in cubeQ, (P₁.A i j x - P₂.A i j x) ^ 2) ≤
      3 * (L / T ^ 2) := by
    calc _ ≤ √(9 * ((1 + 4 * M ^ 2) / T ^ 4)) := Real.sqrt_le_sqrt hsum
      _ = 3 * (L / T ^ 2) := by
          rw [Real.sqrt_mul (by norm_num), hsq, show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have h2 : √(∫ x in cubeQ, (P₁.q x - P₂.q x) ^ 2) ≤ L / T ^ 2 :=
    (Real.sqrt_le_sqrt hqI).trans hsq.le
  have hlogpos : 0 < Real.log (1 / δ) := by nlinarith
  have hTdef : T ^ 2 = Real.log (1 / δ) ^ 2 / (36 * kap ^ 2) := by
    simp only [T]; field_simp; ring
  have hrp : Real.log (1 / δ) ^ (-2 : ℝ) = 1 / Real.log (1 / δ) ^ 2 := by
    rw [Real.rpow_neg hlogpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_div, one_div]
  unfold coeffL2Diff
  calc _ ≤ 3 * (L / T ^ 2) + L / T ^ 2 := add_le_add h1 h2
    _ = 144 * kap ^ 2 * L * Real.log (1 / δ) ^ (-2 : ℝ) := by
        rw [hrp, hTdef]; field_simp; ring

end MathlibExt.Analysis.Scattering.QuadGradForward3D
