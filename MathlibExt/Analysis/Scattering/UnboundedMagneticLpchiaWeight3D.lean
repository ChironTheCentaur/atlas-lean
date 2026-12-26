/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemma42Split3D

/-!
# The weight of `‖Δ(χa)‖²_{X^{-1/2}_ζ}` (rung A2-3d-1 of Lemma lpchia)

Plan: `haberman-mag-stab-3d/a2/LPCHIA_PLAN.md`. Wording: Theorem A is **possibly new**; this file is
one Fourier-side step of Haberman's Lemma lpchia (arXiv 1512.01580), it does not prove the theorem.

With `k = 2πξ`, `p = p_ζ(k)` (`habSym`), `m = habMod` and `ℓ = |⟨e₁,k⟩ + i⟨e₂,k⟩|`:
* `half_tau_habMod_le_norm_habSym`: at low modulation `m ≤ τ/8`, `τ m / 2 ≤ |p|`;
* `norm_sq_le_habSym`: `|k|² ≤ 2τ|⟨e₂,k⟩| + |p|`;
* `weight_le`: `|k|⁴/(|p|+τ) ≤ 80|k|² + 4|k|²ℓ/(1+m)` for every `k`;
* `div_le_dyadic`: `ℓ/(1+m) ≤ 1 + 4ℓ² Σ_{i,j} 2^{-i-j} 1{|⟨e₁,k⟩| ≤ 2^i} 1{|⟨e₂,k⟩| ≤ 2^j}`.
This replaces Haberman's high-modulation estimate, the `L²` estimate, the symbol bound and the case
`λ ≤ μ` by one pointwise bound.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open scoped ENNReal

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `ℓ(k) = |⟨e₁,k⟩ + i⟨e₂,k⟩|`, the modulus of the `∂̄_e` symbol. -/
def ellE (F : HabFrame) (k : R3) : ℝ := √(inner ℝ F.e1 k ^ 2 + inner ℝ F.e2 k ^ 2)

theorem abs_inner_e1_le_ellE (F : HabFrame) (k : R3) : |inner ℝ F.e1 k| ≤ ellE F k := by
  rw [ellE, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (inner ℝ F.e2 k)])

theorem abs_inner_e2_le_ellE (F : HabFrame) (k : R3) : |inner ℝ F.e2 k| ≤ ellE F k := by
  rw [ellE, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (inner ℝ F.e1 k)])

/-- **Low modulation.** `m ≤ τ/8 ⟹ τ m / 2 ≤ |p_ζ(k)|`. -/
theorem half_tau_habMod_le_norm_habSym {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {k : R3}
    (hm : habMod τ F k ≤ τ / 8) : τ * habMod τ F k / 2 ≤ ‖habSym τ F k‖ := by
  set u := |inner ℝ F.e1 k|
  set P := perpSq F.e1 (k - τ • F.e2)
  have hP : 0 ≤ P := perpSq_nonneg F.norm_e1 _
  set r := √P
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = P := Real.sq_sqrt hP
  set v := |r - τ|
  have hmd : habMod τ F k = max u v := rfl
  have him : |(habSym τ F k).im| ≤ ‖habSym τ F k‖ := Complex.abs_im_le_norm _
  have hre : |(habSym τ F k).re| ≤ ‖habSym τ F k‖ := Complex.abs_re_le_norm _
  rw [habSym_im] at him
  rw [habSym_re] at hre
  have hu0 : 0 ≤ u := abs_nonneg _
  have hv0 : 0 ≤ v := abs_nonneg _
  have hu2 : inner ℝ F.e1 k ^ 2 = u ^ 2 := (sq_abs _).symm
  rw [hmd] at hm ⊢
  have hum : u ≤ τ / 8 := (le_max_left _ _).trans hm
  have hvm : v ≤ τ / 8 := (le_max_right _ _).trans hm
  rcases le_total v u with h | h
  · rw [max_eq_left h]
    have : |2 * τ * inner ℝ F.e1 k| = 2 * τ * u := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * τ)]
    rw [this] at him
    nlinarith
  · rw [max_eq_right h]
    -- |τ² − r² − u²| ≥ τ v − u² and u² ≤ u v ≤ (τ/8) v
    have h1 : τ * v ≤ |τ ^ 2 - r ^ 2| := by
      rw [show τ ^ 2 - r ^ 2 = (τ - r) * (τ + r) by ring, abs_mul, abs_sub_comm,
        abs_of_nonneg (by positivity : 0 ≤ τ + r)]
      nlinarith
    have h2 : u ^ 2 ≤ τ / 8 * v := by nlinarith
    have h3 : |τ ^ 2 - r ^ 2| - u ^ 2 ≤ |τ ^ 2 - P - inner ℝ F.e1 k ^ 2| := by
      rw [hu2, ← hr2]
      have := abs_sub_abs_le_abs_sub (τ ^ 2 - r ^ 2) (u ^ 2)
      rwa [abs_of_nonneg (sq_nonneg u)] at this
    nlinarith

/-- `|k|² ≤ 2τ|⟨e₂,k⟩| + |p_ζ(k)|` (real part of `p_ζ`). -/
theorem norm_sq_le_habSym {τ : ℝ} (hτ : 0 ≤ τ) (F : HabFrame) (k : R3) :
    ‖k‖ ^ 2 ≤ 2 * τ * |inner ℝ F.e2 k| + ‖habSym τ F k‖ := by
  have hre : |(habSym τ F k).re| ≤ ‖habSym τ F k‖ := Complex.abs_re_le_norm _
  have : (habSym τ F k).re = -‖k‖ ^ 2 + 2 * τ * inner ℝ F.e2 k := by
    rw [habSym, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  rw [this] at hre
  have h1 := (abs_le.1 hre).1
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self (inner ℝ F.e2 k)) (by positivity : 0 ≤ 2 * τ)
  linarith

theorem habMod_nonneg (τ : ℝ) (F : HabFrame) (k : R3) : 0 ≤ habMod τ F k :=
  (abs_nonneg _).trans (le_max_left _ _)

/-- **The weight.** `|k|⁴/(|p|+τ) ≤ 80|k|² + 4|k|²ℓ/(1+m)` for every `k`. -/
theorem weight_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (k : R3) :
    ‖k‖ ^ 4 / (‖habSym τ F k‖ + τ) ≤
      80 * ‖k‖ ^ 2 + 4 * ‖k‖ ^ 2 * ellE F k / (1 + habMod τ F k) := by
  set p := ‖habSym τ F k‖
  set m := habMod τ F k
  set ℓ := ellE F k
  have hp0 : 0 ≤ p := norm_nonneg _
  have hm0 : 0 ≤ m := habMod_nonneg τ F k
  have hℓ0 : 0 ≤ ℓ := Real.sqrt_nonneg _
  have hk0 : 0 ≤ ‖k‖ ^ 2 := sq_nonneg _
  have hpos : 0 < p + τ := by linarith
  have hT : 0 ≤ 4 * ‖k‖ ^ 2 * ℓ / (1 + m) := by positivity
  rw [div_le_iff₀ hpos]
  rcases le_or_gt m (τ / 8) with hlow | hhigh
  · have h1 := half_tau_habMod_le_norm_habSym hτ F hlow
    have h2 := norm_sq_le_habSym hτ.le F k
    have h3 := abs_inner_e2_le_ellE F k
    have h4 : ‖k‖ ^ 4 ≤ ‖k‖ ^ 2 * (2 * τ * ℓ + p) := by
      rw [show ‖k‖ ^ 4 = ‖k‖ ^ 2 * ‖k‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (h2.trans (by nlinarith)) hk0
    have h5 : 2 * τ * ℓ * ‖k‖ ^ 2 ≤ 4 * ‖k‖ ^ 2 * ℓ / (1 + m) * (p + τ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      have h6 : τ * (m + 2) ≤ 2 * (p + τ) := by linarith
      have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2 * ‖k‖ ^ 2 * ℓ)
      have h8 : 0 ≤ 2 * ‖k‖ ^ 2 * ℓ * τ := by positivity
      nlinarith
    nlinarith
  · have hp : ‖k‖ ^ 2 ≤ 80 * p := by
      by_cases hk : 4 * τ ≤ ‖k‖
      · have := half_norm_sq_le_norm_habSym hτ.le F hk; nlinarith
      · have := habSym_norm_ge_far hτ F hhigh
        have : ‖k‖ < 4 * τ := not_le.1 hk
        nlinarith [norm_nonneg k]
    have : ‖k‖ ^ 4 ≤ 80 * ‖k‖ ^ 2 * (p + τ) := by
      rw [show ‖k‖ ^ 4 = ‖k‖ ^ 2 * ‖k‖ ^ 2 by ring]; nlinarith
    nlinarith

theorem exists_dyadic {x : ℝ} (hx : 1 ≤ x) : ∃ n : ℕ, x ≤ (2 : ℝ) ^ n ∧ (2 : ℝ) ^ n < 2 * x := by
  classical
  have hex : ∃ n : ℕ, x ≤ (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases h : Nat.find hex with _ | n
  · simp only [pow_zero]; linarith
  · have hlt : n < Nat.find hex := by omega
    have := Nat.find_min hex hlt
    rw [pow_succ]
    push_neg at this
    linarith

/-- The dyadic box sum `Σ_{i,j} 2^{-i-j} 1{a₁ ≤ 2^i} 1{a₂ ≤ 2^j}`. -/
def boxSum (a1 a2 : ℝ) : ℝ≥0∞ :=
  ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
    ({q : ℕ × ℕ | a1 ≤ (2 : ℝ) ^ q.1 ∧ a2 ≤ (2 : ℝ) ^ q.2}.indicator 1 q)

/-- **Dyadic splitting of `ℓ/(1+m)`.** -/
theorem div_le_dyadic {ℓ m a1 a2 : ℝ} (hm : 0 ≤ m) (hℓ : 0 ≤ ℓ) (h1 : a1 ≤ m) (h2 : a2 ≤ ℓ) :
    ENNReal.ofReal (ℓ / (1 + m)) ≤ 1 + 4 * ENNReal.ofReal (ℓ ^ 2) * boxSum a1 a2 := by
  rcases le_or_gt ℓ 1 with hl | hl
  · refine le_add_right ?_
    rw [ENNReal.ofReal_le_one, div_le_one (by linarith)]; linarith
  refine le_add_left ?_
  obtain ⟨i, hi1, hi2⟩ := exists_dyadic (by linarith : (1 : ℝ) ≤ 1 + m)
  obtain ⟨j, hj1, hj2⟩ := exists_dyadic hl.le
  have hmem : (i, j) ∈ {q : ℕ × ℕ | a1 ≤ (2 : ℝ) ^ q.1 ∧ a2 ≤ (2 : ℝ) ^ q.2} :=
    ⟨by linarith, by linarith⟩
  have hterm : ((2 : ℝ≥0∞) ^ (i + j))⁻¹ ≤ boxSum a1 a2 := by
    refine le_trans ?_ (ENNReal.le_tsum (i, j))
    rw [Set.indicator_of_mem hmem]; simp
  calc ENNReal.ofReal (ℓ / (1 + m))
      ≤ ENNReal.ofReal (4 * ℓ ^ 2 * ((2 : ℝ) ^ (i + j))⁻¹) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [pow_add, mul_inv, div_le_iff₀ (by linarith)]
        have hi0 : (0 : ℝ) < 2 ^ i := by positivity
        have hj0 : (0 : ℝ) < 2 ^ j := by positivity
        rw [show 4 * ℓ ^ 2 * ((2 ^ i)⁻¹ * (2 ^ j)⁻¹) * (1 + m) =
          ℓ * ((2 * (1 + m) / 2 ^ i) * (2 * ℓ / 2 ^ j)) by field_simp; ring]
        have e1 : 1 ≤ 2 * (1 + m) / 2 ^ i := by rw [le_div_iff₀ hi0]; linarith
        have e2 : 1 ≤ 2 * ℓ / 2 ^ j := by rw [le_div_iff₀ hj0]; linarith
        nlinarith [mul_le_mul e1 e2 zero_le_one (by linarith)]
    _ = 4 * ENNReal.ofReal (ℓ ^ 2) * ((2 : ℝ≥0∞) ^ (i + j))⁻¹ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
    _ ≤ _ := by gcongr

theorem abs_inner_e1_le_habMod (τ : ℝ) (F : HabFrame) (k : R3) :
    |inner ℝ F.e1 k| ≤ habMod τ F k := le_max_left _ _

/-- **Combined weight bound** (A2-3d-1). For every `k`,
`|k|⁴/(|p|+τ) ≤ 84|k|² + 16 (|k| ℓ)² Σ_{i,j} 2^{-i-j} 1{|⟨e₁,k⟩| ≤ 2^i} 1{|⟨e₂,k⟩| ≤ 2^j}`. -/
theorem weight_le_dyadic {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (k : R3) :
    ENNReal.ofReal (‖k‖ ^ 4 / (‖habSym τ F k‖ + τ)) ≤
      84 * ENNReal.ofReal (‖k‖ ^ 2) + 16 * ENNReal.ofReal ((‖k‖ * ellE F k) ^ 2) *
        boxSum |inner ℝ F.e1 k| |inner ℝ F.e2 k| := by
  have hm0 := habMod_nonneg τ F k
  have hℓ0 : 0 ≤ ellE F k := Real.sqrt_nonneg _
  have hk0 : 0 ≤ ‖k‖ ^ 2 := sq_nonneg _
  have hd := div_le_dyadic hm0 hℓ0 (abs_inner_e1_le_habMod τ F k) (abs_inner_e2_le_ellE F k)
  calc ENNReal.ofReal (‖k‖ ^ 4 / (‖habSym τ F k‖ + τ))
      ≤ ENNReal.ofReal (80 * ‖k‖ ^ 2 + 4 * ‖k‖ ^ 2 * (ellE F k / (1 + habMod τ F k))) := by
        refine ENNReal.ofReal_le_ofReal ((weight_le hτ F k).trans_eq ?_); ring
    _ = 80 * ENNReal.ofReal (‖k‖ ^ 2) + 4 * ENNReal.ofReal (‖k‖ ^ 2) *
          ENNReal.ofReal (ellE F k / (1 + habMod τ F k)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ ≤ 80 * ENNReal.ofReal (‖k‖ ^ 2) + 4 * ENNReal.ofReal (‖k‖ ^ 2) *
          (1 + 4 * ENNReal.ofReal (ellE F k ^ 2) * boxSum |inner ℝ F.e1 k| |inner ℝ F.e2 k|) := by
        gcongr
    _ = _ := by
        rw [mul_pow, ENNReal.ofReal_mul hk0]
        ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
