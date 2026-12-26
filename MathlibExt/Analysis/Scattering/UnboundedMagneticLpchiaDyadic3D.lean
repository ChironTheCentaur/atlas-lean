/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaMid3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaNsAvg3D

/-!
# Dyadic weight sums for the d4 assembly of Lemma lpchia

The box sums and plane-frequency sums of cases (I), (II), (III) of the `a ∇A` term are bounded by
Haberman's weight `habNsWt` in the standard frame (frozen in `a2/D4_DYADIC_FREEZE.md`):

* `dyadicI_le`: `Σ_{i,j} 2^{-(i+j)} 1[boxS (4·2^i) (4·2^j)] ≤ C · habNsWt`, `C` free of `σ`;
* `dyadicII_le`: the middle sum, with the weight `(j + 6)` and `i ≤ m ≤ j + 5`;
* `dyadicIII_le`: the high sum over plane shells `shellS (2^(j+4+r))` with the weight `2^(σ r)`.

These are pure real analysis: each sum is bounded term by term by a product of geometric series.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D (ev)
open scoped ENNReal

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- plane-frequency shell `κ/16 ≤ max(|ξ₁|,|ξ₂|)`, `|ξ₁|, |ξ₂| ≤ 6κ`
(as frozen in `a2/D4_HIGH_FREEZE.md`). -/
def shellS (κ : ℝ) : Set R3 :=
  {ξ | (κ / 16 ≤ |inner ℝ (ev 0) ξ| ∨ κ / 16 ≤ |inner ℝ (ev 1) ξ|) ∧
    |inner ℝ (ev 0) ξ| ≤ 6 * κ ∧ |inner ℝ (ev 1) ξ| ≤ 6 * κ}

/-! ### Elementary real bounds -/

theorem inv_two_pow_eq (n : ℕ) : ((2 : ℝ≥0∞) ^ n)⁻¹ = ENNReal.ofReal ((2⁻¹ : ℝ) ^ n) := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat,
    ENNReal.inv_pow]

open Classical in
theorem ite_eq_ofReal (P : Prop) [Decidable P] :
    (if P then (1 : ℝ≥0∞) else 0) = ENNReal.ofReal (if P then 1 else 0) := by
  split_ifs <;> simp

open Classical in
theorem indicator_one_eq (S : Set R3) (η : R3) :
    S.indicator (fun _ => (1 : ℝ≥0∞)) η = ENNReal.ofReal (if η ∈ S then 1 else 0) := by
  rw [Set.indicator_apply]; exact ite_eq_ofReal _

theorem two_rpow_lt_one {x : ℝ} (hx : x < 0) : (2 : ℝ) ^ x < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hx

/-- `((2^t)^2)^τ = (2^(2τ))^t`. -/
theorem two_pow_sq_rpow (t : ℕ) (τ : ℝ) : (((2 : ℝ) ^ t) ^ 2) ^ τ = ((2 : ℝ) ^ (2 * τ)) ^ t := by
  rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  congr 1; push_cast; ring

/-- If `u ≤ K` (with `1 ≤ u`) then `1 ≤ K^τ u^{-τ}`, for `τ ≥ 0`. -/
theorem one_le_rpow_mul {u K τ : ℝ} (hu : 1 ≤ u) (huK : u ≤ K) (hτ : 0 ≤ τ) :
    1 ≤ K ^ τ * u ^ (-τ) := by
  have hu0 : 0 < u := by linarith
  have h1 : u ^ τ * u ^ (-τ) = 1 := by
    rw [← Real.rpow_add hu0, add_neg_cancel, Real.rpow_zero]
  rw [← h1]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu0.le huK hτ) (Real.rpow_nonneg hu0.le _)

/-- `[i ≤ m] ≤ ρ^m (ρ⁻¹)^i` for `ρ ≥ 1`. -/
theorem ite_le_le_pow {ρ : ℝ} (hρ : 1 ≤ ρ) {i m : ℕ} (him : i ≤ m) : 1 ≤ ρ ^ m * (ρ⁻¹) ^ i := by
  have hρ0 : 0 < ρ := by linarith
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hρ0 _), one_mul]
  exact pow_le_pow_right₀ hρ him

/-- the weight factor in one coordinate: `(1 + x²)^{-1/2} ≤ (1 + x²)^{(-1 + 2σ)/2}` and the like. -/
theorem rpow_le_rpow_weight {x a b : ℝ} (hab : a ≤ b) : (1 + x ^ 2) ^ a ≤ (1 + x ^ 2) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg x]) hab

theorem inv_one_add_abs_le (x : ℝ) : 1 / (1 + |x|) ≤ (1 + x ^ 2) ^ (-1 / 2 : ℝ) := by
  have h0 : 0 < 1 + x ^ 2 := by positivity
  have hs : (1 + x ^ 2) ^ (-1 / 2 : ℝ) = 1 / Real.sqrt (1 + x ^ 2) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg h0.le]; norm_num
  rw [hs]
  apply one_div_le_one_div_of_le (Real.sqrt_pos.2 h0)
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg x, sq_abs x]

/-! ### The sharp one-dimensional sum of case (I) -/

/-- the terms of the sharp one-dimensional sum. -/
def dyT (c a : ℝ) (i : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ i)⁻¹ * (if |a| ≤ c * 2 ^ i then (1 : ℝ≥0∞) else 0)

theorem tsum_shift_le (f : ℕ → ℝ≥0∞) (i₀ : ℕ) (h0 : ∀ i < i₀, f i = 0) :
    ∑' i, f i = ∑' k, f (k + i₀) := by
  have hsplit := (CompleteLattice.summable (f := fun n => f (n + i₀))).sum_add_tsum_nat_add'
  rw [Finset.sum_eq_zero fun i hi => h0 i (Finset.mem_range.1 hi), zero_add] at hsplit
  exact hsplit.symm

theorem dyT_le_shift (c a : ℝ) (i₀ k : ℕ) : dyT c a (k + i₀) ≤ ((2 : ℝ≥0∞) ^ i₀)⁻¹ * 2⁻¹ ^ k := by
  unfold dyT
  calc ((2 : ℝ≥0∞) ^ (k + i₀))⁻¹ * (if |a| ≤ c * 2 ^ (k + i₀) then (1 : ℝ≥0∞) else 0)
      ≤ ((2 : ℝ≥0∞) ^ (k + i₀))⁻¹ * 1 := by split_ifs <;> simp
    _ = ((2 : ℝ≥0∞) ^ i₀)⁻¹ * 2⁻¹ ^ k := by
      rw [mul_one, pow_add, ENNReal.mul_inv (by simp) (by simp), ENNReal.inv_pow, mul_comm]

theorem two_mul_inv_pow_le {c a : ℝ} (_hc : 0 < c) {i₀ : ℕ} (hspec : |a| ≤ c * 2 ^ i₀) :
    2 * (2⁻¹ : ℝ) ^ i₀ ≤ 2 * (1 + c) / (1 + |a|) := by
  have h1 : (1 : ℝ) ≤ 2 ^ i₀ := one_le_pow₀ (by norm_num)
  have hp : (0 : ℝ) < 2 ^ i₀ := by positivity
  rw [le_div_iff₀ (by positivity), inv_pow]
  have : (2 ^ i₀ : ℝ)⁻¹ * 2 ^ i₀ = 1 := inv_mul_cancel₀ hp.ne'
  have hle : 1 + |a| ≤ (1 + c) * 2 ^ i₀ := by nlinarith
  calc 2 * (2 ^ i₀ : ℝ)⁻¹ * (1 + |a|) ≤ 2 * (2 ^ i₀ : ℝ)⁻¹ * ((1 + c) * 2 ^ i₀) := by
        gcongr
    _ = 2 * (1 + c) := by rw [mul_comm (1 + c), ← mul_assoc, mul_assoc 2, this, mul_one]

/-- `Σ_i 2^{-i} [|a| ≤ c 2^i] ≤ 2 (1 + c) / (1 + |a|)`. -/
theorem tsum_dyadic_le {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∑' i : ℕ, ((2 : ℝ≥0∞) ^ i)⁻¹ * (if |a| ≤ c * 2 ^ i then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (2 * (1 + c) / (1 + |a|)) := by
  classical
  have hex : ∃ i : ℕ, |a| ≤ c * 2 ^ i := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|a| / c) one_lt_two
    exact ⟨n, by rw [div_lt_iff₀ hc] at hn; linarith⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ = Nat.find hex := ⟨_, rfl⟩
  have hspec : |a| ≤ c * 2 ^ i₀ := hi₀ ▸ Nat.find_spec hex
  have h0 : ∀ i < i₀, dyT c a i = 0 := by
    intro i hi
    have : ¬ |a| ≤ c * 2 ^ i := Nat.find_min hex (hi₀ ▸ hi)
    unfold dyT; rw [ite_eq_right this, mul_zero]
  change ∑' i, dyT c a i ≤ _
  rw [tsum_shift_le _ i₀ h0]
  calc ∑' k, dyT c a (k + i₀) ≤ ∑' k : ℕ, ((2 : ℝ≥0∞) ^ i₀)⁻¹ * 2⁻¹ ^ k :=
        tsum_le_tsum fun k => dyT_le_shift c a i₀ k
    _ = ((2 : ℝ≥0∞) ^ i₀)⁻¹ * 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    _ = ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ i₀) := by
        rw [inv_two_pow_eq, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_comm]
    _ ≤ ENNReal.ofReal (2 * (1 + c) / (1 + |a|)) :=
        ENNReal.ofReal_le_ofReal (two_mul_inv_pow_le hc hspec)

/-! ### Products of series -/

theorem tsum_prod_mul_le {F : ℕ × ℕ → ℝ≥0∞} {g₁ g₂ : ℕ → ℝ≥0∞} {W : ℝ≥0∞}
    (hF : ∀ q, F q ≤ g₁ q.1 * g₂ q.2 * W) : ∑' q, F q ≤ (∑' n, g₁ n) * (∑' n, g₂ n) * W := by
  calc ∑' q, F q ≤ ∑' q : ℕ × ℕ, g₁ q.1 * g₂ q.2 * W := tsum_le_tsum hF
    _ = _ := by
      rw [tsum_prod (f := fun a b => g₁ a * g₂ b * W)]
      simp only [mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

theorem tsum_prod3_mul_le {F : ℕ × ℕ × ℕ → ℝ≥0∞} {g₁ g₂ g₃ : ℕ → ℝ≥0∞} {W : ℝ≥0∞}
    (hF : ∀ q, F q ≤ g₁ q.1 * g₂ q.2.1 * g₃ q.2.2 * W) :
    ∑' q, F q ≤ (∑' n, g₁ n) * (∑' n, g₂ n) * (∑' n, g₃ n) * W := by
  calc ∑' q, F q ≤ ∑' q : ℕ × ℕ × ℕ, g₁ q.1 * g₂ q.2.1 * g₃ q.2.2 * W := tsum_le_tsum hF
    _ = _ := by
      rw [tsum_prod (f := fun a (b : ℕ × ℕ) => g₁ a * g₂ b.1 * g₃ b.2 * W)]
      simp only [mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      congr 1
      rw [tsum_prod (f := fun (b c : ℕ) => g₂ b * (g₃ c * W))]
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

theorem tsum_ofReal_geom {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∑' n : ℕ, ENNReal.ofReal (r ^ n) = ENNReal.ofReal (1 - r)⁻¹ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg h0 n)
      (summable_geometric_of_lt_one h0 h1),
    tsum_geometric_of_lt_one h0 h1]

theorem tsum_ofReal_lin_geom {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (b : ℝ) (hb : 0 ≤ b) :
    ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + b) * r ^ n) =
      ENNReal.ofReal (∑' n : ℕ, ((n : ℝ) + b) * r ^ n) := by
  have hs : Summable fun n : ℕ => ((n : ℝ) + b) * r ^ n := by
    have h1' : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h0]
    have := (summable_pow_mul_geometric_of_norm_lt_one 1 h1').add
      ((summable_geometric_of_lt_one h0 h1).mul_left b)
    refine this.congr fun n => ?_
    simp only [pow_one]; ring
  exact (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs).symm

/-! ### (W-I) -/

theorem habNsWt_refl (σ : ℝ) (η : R3) :
    habNsWt (LinearIsometryEquiv.refl ℝ R3) σ η =
      (1 + inner ℝ (ev 0) η ^ 2) ^ ((-1 + 2 * σ) / 2) *
          (1 + inner ℝ (ev 1) η ^ 2) ^ ((-1 + 2 * σ) / 2) +
        (1 + inner ℝ (ev 0) η ^ 2 + inner ℝ (ev 1) η ^ 2) ^ (-1 + σ) := by
  simp [habNsWt]

open Classical in
theorem mem_boxS_ite (μ l : ℝ) (η : R3) :
    (if η ∈ boxS μ l then (1 : ℝ) else 0) =
      (if |inner ℝ (ev 0) η| ≤ μ then 1 else 0) * (if |inner ℝ (ev 1) η| ≤ l then 1 else 0) := by
  by_cases h0 : |inner ℝ (ev 0) η| ≤ μ <;> by_cases h1 : |inner ℝ (ev 1) η| ≤ l <;>
    simp [boxS, h0, h1]

/-- (W-I) low pieces. -/
theorem dyadicI_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : ℝ}, 0 < σ → σ < 1 → ∀ η : R3,
    ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
        (boxS (4 * 2 ^ q.1) (4 * 2 ^ q.2)).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal (C * habNsWt (LinearIsometryEquiv.refl ℝ R3) σ η) := by
  refine ⟨100, by norm_num, fun {σ} hσ _ η => ?_⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x, x = inner ℝ (ev 0) η := ⟨_, rfl⟩
  obtain ⟨x₁, hx₁⟩ : ∃ x, x = inner ℝ (ev 1) η := ⟨_, rfl⟩
  have hF : ∀ q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
      (boxS (4 * 2 ^ q.1) (4 * 2 ^ q.2)).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      (((2 : ℝ≥0∞) ^ q.1)⁻¹ * (if |x₀| ≤ 4 * 2 ^ q.1 then (1 : ℝ≥0∞) else 0)) *
        (((2 : ℝ≥0∞) ^ q.2)⁻¹ * (if |x₁| ≤ 4 * 2 ^ q.2 then (1 : ℝ≥0∞) else 0)) * 1 := by
    intro q
    rw [indicator_one_eq, mem_boxS_ite, ← hx₀, ← hx₁, pow_add,
      ENNReal.mul_inv (by simp) (by simp), mul_one]
    simp only [inv_two_pow_eq, ite_eq_ofReal]
    rw [ENNReal.ofReal_mul (by split_ifs <;> norm_num)]
    exact le_of_eq (by ring)
  refine (tsum_prod_mul_le
    (g₁ := fun n => ((2 : ℝ≥0∞) ^ n)⁻¹ * (if |x₀| ≤ 4 * 2 ^ n then (1 : ℝ≥0∞) else 0))
    (g₂ := fun n => ((2 : ℝ≥0∞) ^ n)⁻¹ * (if |x₁| ≤ 4 * 2 ^ n then (1 : ℝ≥0∞) else 0))
    hF).trans ?_
  rw [mul_one]
  refine (mul_le_mul' (tsum_dyadic_le (by norm_num) x₀) (tsum_dyadic_le (by norm_num) x₁)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [habNsWt_refl, ← hx₀, ← hx₁]
  have h2 : (0 : ℝ) ≤ (1 + x₀ ^ 2 + x₁ ^ 2) ^ (-1 + σ) := Real.rpow_nonneg (by positivity) _
  have e0 := (inv_one_add_abs_le x₀).trans (rpow_le_rpow_weight (x := x₀) (a := -1 / 2)
    (b := (-1 + 2 * σ) / 2) (by linarith))
  have e1 := (inv_one_add_abs_le x₁).trans (rpow_le_rpow_weight (x := x₁) (a := -1 / 2)
    (b := (-1 + 2 * σ) / 2) (by linarith))
  have p0 : 0 ≤ 1 / (1 + |x₀|) := by positivity
  have p1 : 0 ≤ 1 / (1 + |x₁|) := by positivity
  calc 2 * (1 + 4) / (1 + |x₀|) * (2 * (1 + 4) / (1 + |x₁|))
      = 100 * (1 / (1 + |x₀|) * (1 / (1 + |x₁|))) := by ring
    _ ≤ 100 * ((1 + x₀ ^ 2) ^ ((-1 + 2 * σ) / 2) * (1 + x₁ ^ 2) ^ ((-1 + 2 * σ) / 2)) := by
        gcongr
    _ ≤ _ := by nlinarith

/-! ### (W-II) -/

theorem inv_two_mul_rpow (x : ℝ) : (2⁻¹ : ℝ) * (2 : ℝ) ^ x = (2 : ℝ) ^ (-1 + x) := by
  rw [Real.rpow_add two_pos, Real.rpow_neg_one]

theorem one_le_two_rpow {x : ℝ} (hx : 0 ≤ x) : (1 : ℝ) ≤ (2 : ℝ) ^ x :=
  Real.one_le_rpow (by norm_num) hx

theorem inv_two_rpow_lt_one {x : ℝ} (hx : 0 < x) : ((2 : ℝ) ^ x)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hx)

theorem natCast_add_ofNat_eq (j : ℕ) : ((j : ℝ≥0∞) + 6) = ENNReal.ofReal ((j : ℝ) + 6) := by
  rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat]

/-- (W-II) middle pieces: box `(2^i, 2^j)`, `κ = 2^m / 4` with `i ≤ m ≤ j + 5`. -/
theorem dyadicII_le : ∀ {σ : ℝ}, 0 < σ → σ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ η : R3,
    ∑' q : ℕ × ℕ × ℕ, (if q.1 ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 + 5 then (1 : ℝ≥0∞) else 0) *
        ((q.2.1 : ℝ≥0∞) + 6) * ((2 : ℝ≥0∞) ^ (q.2.1 + q.2.2))⁻¹ *
        (boxS (5 * 2 ^ q.2.2) (34 * 2 ^ q.2.1)).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal (C * habNsWt (LinearIsometryEquiv.refl ℝ R3) σ η) := by
  intro σ hσ hσ1
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (1 - σ) / 2 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (2 : ℝ) ^ (σ / 2) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (2 : ℝ) ^ (2 * τ) := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; linarith
  have hρ1 : 1 ≤ ρ := by rw [hρ]; exact one_le_two_rpow (by linarith)
  have hρ0 : 0 < ρ := by linarith
  have hρi : ρ⁻¹ < 1 := by rw [hρ]; exact inv_two_rpow_lt_one (by linarith)
  have hP0 : 0 < P := by rw [hP]; positivity
  have hr₂ : 2⁻¹ * P < 1 := by
    rw [hP, inv_two_mul_rpow]; exact two_rpow_lt_one (by rw [hτ]; linarith)
  have hr₃ : 2⁻¹ * P * ρ < 1 := by
    rw [hP, hρ, inv_two_mul_rpow, ← Real.rpow_add two_pos]
    exact two_rpow_lt_one (by rw [hτ]; linarith)
  obtain ⟨S₂, hS₂⟩ : ∃ S, S = ∑' n : ℕ, ((n : ℝ) + 6) * (2⁻¹ * P) ^ n := ⟨_, rfl⟩
  have hS₂0 : 0 ≤ S₂ := by rw [hS₂]; exact tsum_nonneg fun n => by positivity
  refine ⟨(1 - ρ⁻¹)⁻¹ * S₂ * (1 - 2⁻¹ * P * ρ)⁻¹ * ((1225 : ℝ) ^ τ * (36 : ℝ) ^ τ), ?_, fun η => ?_⟩
  · have : 0 < 1 - ρ⁻¹ := by linarith
    have : 0 < 1 - 2⁻¹ * P * ρ := by linarith
    positivity
  obtain ⟨x₀, hx₀⟩ : ∃ x, x = inner ℝ (ev 0) η := ⟨_, rfl⟩
  obtain ⟨x₁, hx₁⟩ : ∃ x, x = inner ℝ (ev 1) η := ⟨_, rfl⟩
  have hu₀ : (1 : ℝ) ≤ 1 + x₀ ^ 2 := by nlinarith [sq_nonneg x₀]
  have hu₁ : (1 : ℝ) ≤ 1 + x₁ ^ 2 := by nlinarith [sq_nonneg x₁]
  have hF : ∀ q : ℕ × ℕ × ℕ,
      (if q.1 ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 + 5 then (1 : ℝ≥0∞) else 0) *
        ((q.2.1 : ℝ≥0∞) + 6) * ((2 : ℝ≥0∞) ^ (q.2.1 + q.2.2))⁻¹ *
        (boxS (5 * 2 ^ q.2.2) (34 * 2 ^ q.2.1)).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal ((ρ⁻¹) ^ q.1) * ENNReal.ofReal (((q.2.1 : ℝ) + 6) * (2⁻¹ * P) ^ q.2.1) *
        ENNReal.ofReal ((2⁻¹ * P * ρ) ^ q.2.2) *
        ENNReal.ofReal ((1225 : ℝ) ^ τ * (36 : ℝ) ^ τ *
          ((1 + x₀ ^ 2) ^ (-τ) * (1 + x₁ ^ 2) ^ (-τ))) := by
    rintro ⟨i, j, m⟩
    dsimp only
    rw [indicator_one_eq, mem_boxS_ite, ← hx₀, ← hx₁, ite_eq_ofReal, natCast_add_ofNat_eq,
      inv_two_pow_eq,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hR : 0 ≤ (ρ⁻¹) ^ i * (((j : ℝ) + 6) * (2⁻¹ * P) ^ j) * (2⁻¹ * P * ρ) ^ m *
        ((1225 : ℝ) ^ τ * (36 : ℝ) ^ τ * ((1 + x₀ ^ 2) ^ (-τ) * (1 + x₁ ^ 2) ^ (-τ))) := by
      positivity
    by_cases h1 : i ≤ m ∧ m ≤ j + 5
    swap; · simp only [ite_eq_right h1, zero_mul]; exact hR
    by_cases h2 : |x₀| ≤ 5 * 2 ^ m
    swap; · simp only [ite_eq_right h2, zero_mul, mul_zero]; exact hR
    by_cases h3 : |x₁| ≤ 34 * 2 ^ j
    swap; · simp only [ite_eq_right h3, mul_zero]; exact hR
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]; simp only [mul_one, one_mul]
    have A := ite_le_le_pow hρ1 h1.1
    have hm1 : (1 : ℝ) ≤ (2 ^ m) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hj1 : (1 : ℝ) ≤ (2 ^ j) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have B := one_le_rpow_mul hu₀ (K := 36 * ((2 : ℝ) ^ m) ^ 2)
      (by nlinarith [sq_abs x₀, abs_nonneg x₀, mul_self_le_mul_self (abs_nonneg x₀) h2]) hτ0
    have D := one_le_rpow_mul hu₁ (K := 1225 * ((2 : ℝ) ^ j) ^ 2)
      (by nlinarith [sq_abs x₁, abs_nonneg x₁, mul_self_le_mul_self (abs_nonneg x₁) h3]) hτ0
    rw [Real.mul_rpow (by norm_num) (by positivity), two_pow_sq_rpow, ← hP] at B D
    have hL : 0 ≤ ((j : ℝ) + 6) * (2⁻¹ : ℝ) ^ (j + m) := by positivity
    calc ((j : ℝ) + 6) * (2⁻¹ : ℝ) ^ (j + m)
        ≤ ((j : ℝ) + 6) * (2⁻¹ : ℝ) ^ (j + m) * (ρ ^ m * ρ⁻¹ ^ i) *
            ((36 : ℝ) ^ τ * P ^ m * (1 + x₀ ^ 2) ^ (-τ)) *
            ((1225 : ℝ) ^ τ * P ^ j * (1 + x₁ ^ 2) ^ (-τ)) := by
          have := mul_le_mul (mul_le_mul A B zero_le_one (by positivity)) D zero_le_one
            (by positivity)
          nlinarith
      _ = _ := by ring
  refine (tsum_prod3_mul_le (g₁ := fun n => ENNReal.ofReal ((ρ⁻¹) ^ n))
    (g₂ := fun n => ENNReal.ofReal (((n : ℝ) + 6) * (2⁻¹ * P) ^ n))
    (g₃ := fun n => ENNReal.ofReal ((2⁻¹ * P * ρ) ^ n)) hF).trans ?_
  rw [tsum_ofReal_geom (by positivity) hρi,
    tsum_ofReal_lin_geom (by positivity) hr₂ 6 (by norm_num),
    ← hS₂, tsum_ofReal_geom (by positivity) hr₃]
  have hA : 0 ≤ (1 - ρ⁻¹)⁻¹ := inv_nonneg.2 (by linarith)
  have hB : 0 ≤ (1 - 2⁻¹ * P * ρ)⁻¹ := inv_nonneg.2 (by linarith)
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (mul_nonneg hA hS₂0),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hA hS₂0) hB)]
  apply ENNReal.ofReal_le_ofReal
  rw [habNsWt_refl, ← hx₀, ← hx₁]
  have h2 : (0 : ℝ) ≤ (1 + x₀ ^ 2 + x₁ ^ 2) ^ (-1 + σ) := Real.rpow_nonneg (by positivity) _
  have e0 := rpow_le_rpow_weight (x := x₀) (a := -τ) (b := (-1 + 2 * σ) / 2) (by rw [hτ]; linarith)
  have e1 := rpow_le_rpow_weight (x := x₁) (a := -τ) (b := (-1 + 2 * σ) / 2) (by rw [hτ]; linarith)
  have hC : 0 ≤ (1 - ρ⁻¹)⁻¹ * S₂ * (1 - 2⁻¹ * P * ρ)⁻¹ * ((1225 : ℝ) ^ τ * (36 : ℝ) ^ τ) := by
    have : 0 < 1 - ρ⁻¹ := by linarith
    have : 0 < 1 - 2⁻¹ * P * ρ := by linarith
    positivity
  calc (1 - ρ⁻¹)⁻¹ * S₂ * (1 - 2⁻¹ * P * ρ)⁻¹ *
        ((1225 : ℝ) ^ τ * (36 : ℝ) ^ τ * ((1 + x₀ ^ 2) ^ (-τ) * (1 + x₁ ^ 2) ^ (-τ)))
      = (1 - ρ⁻¹)⁻¹ * S₂ * (1 - 2⁻¹ * P * ρ)⁻¹ * ((1225 : ℝ) ^ τ * (36 : ℝ) ^ τ) *
          ((1 + x₀ ^ 2) ^ (-τ) * (1 + x₁ ^ 2) ^ (-τ)) := by ring
    _ ≤ (1 - ρ⁻¹)⁻¹ * S₂ * (1 - 2⁻¹ * P * ρ)⁻¹ * ((1225 : ℝ) ^ τ * (36 : ℝ) ^ τ) *
          ((1 + x₀ ^ 2) ^ ((-1 + 2 * σ) / 2) * (1 + x₁ ^ 2) ^ ((-1 + 2 * σ) / 2)) := by
        gcongr
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hC
        linarith

/-! ### (W-III) -/

/-- (W-III) high pieces: box `(2^i, 2^j)`, `κ = 2^(j+4+r)`, Cauchy–Schwarz weight `2^(σ r)`. -/
theorem dyadicIII_le : ∀ {σ : ℝ}, 0 < σ → σ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ η : R3,
    ∑' q : ℕ × ℕ × ℕ, (if q.1 ≤ q.2.1 then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal ((2 : ℝ) ^ (σ * q.2.2)) * ((2 : ℝ≥0∞) ^ (2 * (q.2.1 + q.2.2)))⁻¹ *
        (shellS (2 ^ (q.2.1 + 4 + q.2.2))).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal (C * habNsWt (LinearIsometryEquiv.refl ℝ R3) σ η) := by
  intro σ hσ hσ1
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 1 - σ := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (2 : ℝ) ^ (σ / 2) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (2 : ℝ) ^ (2 * τ) := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; linarith
  have hρ1 : 1 ≤ ρ := by rw [hρ]; exact one_le_two_rpow (by linarith)
  have hρi : ρ⁻¹ < 1 := by rw [hρ]; exact inv_two_rpow_lt_one (by linarith)
  have hP0 : 0 < P := by rw [hP]; positivity
  have q4 : ((2 : ℝ)⁻¹) ^ 2 = (2 : ℝ) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (by norm_num), inv_pow, Real.rpow_two]
  have hr₂ : ρ * (2⁻¹) ^ 2 * P < 1 := by
    rw [hρ, q4, hP, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    exact two_rpow_lt_one (by rw [hτ]; linarith)
  have hr₃ : (2 : ℝ) ^ σ * (2⁻¹) ^ 2 * P < 1 := by
    rw [q4, hP, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    exact two_rpow_lt_one (by rw [hτ]; linarith)
  refine ⟨(1 - ρ⁻¹)⁻¹ * (1 - ρ * (2⁻¹) ^ 2 * P)⁻¹ * (1 - (2 : ℝ) ^ σ * (2⁻¹) ^ 2 * P)⁻¹ *
    (18433 : ℝ) ^ τ, ?_, fun η => ?_⟩
  · have : 0 < 1 - ρ⁻¹ := by linarith
    have : 0 < 1 - ρ * (2⁻¹) ^ 2 * P := by linarith
    have : 0 < 1 - (2 : ℝ) ^ σ * (2⁻¹) ^ 2 * P := by linarith
    positivity
  obtain ⟨x₀, hx₀⟩ : ∃ x, x = inner ℝ (ev 0) η := ⟨_, rfl⟩
  obtain ⟨x₁, hx₁⟩ : ∃ x, x = inner ℝ (ev 1) η := ⟨_, rfl⟩
  have hu : (1 : ℝ) ≤ 1 + x₀ ^ 2 + x₁ ^ 2 := by nlinarith [sq_nonneg x₀, sq_nonneg x₁]
  have hF : ∀ q : ℕ × ℕ × ℕ,
      (if q.1 ≤ q.2.1 then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal ((2 : ℝ) ^ (σ * q.2.2)) * ((2 : ℝ≥0∞) ^ (2 * (q.2.1 + q.2.2)))⁻¹ *
        (shellS (2 ^ (q.2.1 + 4 + q.2.2))).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal ((ρ⁻¹) ^ q.1) * ENNReal.ofReal ((ρ * (2⁻¹) ^ 2 * P) ^ q.2.1) *
        ENNReal.ofReal (((2 : ℝ) ^ σ * (2⁻¹) ^ 2 * P) ^ q.2.2) *
        ENNReal.ofReal ((18433 : ℝ) ^ τ * (1 + x₀ ^ 2 + x₁ ^ 2) ^ (-τ)) := by
    rintro ⟨i, j, r⟩
    dsimp only
    rw [indicator_one_eq, ite_eq_ofReal, inv_two_pow_eq,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hR : 0 ≤ (ρ⁻¹) ^ i * (ρ * (2⁻¹) ^ 2 * P) ^ j * ((2 : ℝ) ^ σ * (2⁻¹) ^ 2 * P) ^ r *
        ((18433 : ℝ) ^ τ * (1 + x₀ ^ 2 + x₁ ^ 2) ^ (-τ)) := by positivity
    by_cases h1 : i ≤ j
    swap; · simp only [ite_eq_right h1, zero_mul]; exact hR
    by_cases h2 : η ∈ shellS (2 ^ (j + 4 + r))
    swap; · simp only [ite_eq_right h2, mul_zero]; exact hR
    rw [ite_eq_left h1, ite_eq_left h2]; simp only [mul_one, one_mul]
    obtain ⟨-, h2a, h2b⟩ := h2
    rw [← hx₀] at h2a; rw [← hx₁] at h2b
    have A := ite_le_le_pow hρ1 h1
    have ht1 : (1 : ℝ) ≤ (2 ^ (j + r)) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hκ : (2 : ℝ) ^ (j + 4 + r) = 16 * 2 ^ (j + r) := by rw [add_right_comm, pow_add]; ring
    rw [hκ] at h2a h2b
    have B := one_le_rpow_mul hu (K := 18433 * ((2 : ℝ) ^ (j + r)) ^ 2)
      (by nlinarith [sq_abs x₀, abs_nonneg x₀, mul_self_le_mul_self (abs_nonneg x₀) h2a,
        sq_abs x₁, abs_nonneg x₁, mul_self_le_mul_self (abs_nonneg x₁) h2b]) hτ0
    rw [Real.mul_rpow (by norm_num) (by positivity), two_pow_sq_rpow, ← hP] at B
    have hσr : (2 : ℝ) ^ (σ * (r : ℝ)) = ((2 : ℝ) ^ σ) ^ r := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [hσr]
    have hL : 0 ≤ ((2 : ℝ) ^ σ) ^ r * (2⁻¹ : ℝ) ^ (2 * (j + r)) := by positivity
    calc ((2 : ℝ) ^ σ) ^ r * (2⁻¹ : ℝ) ^ (2 * (j + r))
        ≤ ((2 : ℝ) ^ σ) ^ r * (2⁻¹ : ℝ) ^ (2 * (j + r)) * (ρ ^ j * ρ⁻¹ ^ i) *
            ((18433 : ℝ) ^ τ * P ^ (j + r) * (1 + x₀ ^ 2 + x₁ ^ 2) ^ (-τ)) := by
          have := mul_le_mul A B zero_le_one (by positivity)
          nlinarith
      _ = _ := by
          have e2 : (2⁻¹ : ℝ) ^ (2 * (j + r)) = ((2⁻¹ : ℝ) ^ 2) ^ j * ((2⁻¹ : ℝ) ^ 2) ^ r := by
            rw [pow_mul, pow_add]
          rw [e2]; ring
  refine (tsum_prod3_mul_le (g₁ := fun n => ENNReal.ofReal ((ρ⁻¹) ^ n))
    (g₂ := fun n => ENNReal.ofReal ((ρ * (2⁻¹) ^ 2 * P) ^ n))
    (g₃ := fun n => ENNReal.ofReal (((2 : ℝ) ^ σ * (2⁻¹) ^ 2 * P) ^ n)) hF).trans ?_
  rw [tsum_ofReal_geom (by positivity) hρi, tsum_ofReal_geom (by positivity) hr₂,
    tsum_ofReal_geom (by positivity) hr₃]
  have hA : 0 ≤ (1 - ρ⁻¹)⁻¹ := inv_nonneg.2 (by linarith)
  have hB : 0 ≤ (1 - ρ * (2⁻¹) ^ 2 * P)⁻¹ := inv_nonneg.2 (by linarith)
  have hB' : 0 ≤ (1 - (2 : ℝ) ^ σ * (2⁻¹) ^ 2 * P)⁻¹ := inv_nonneg.2 (by linarith)
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (mul_nonneg hA hB),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hA hB) hB')]
  apply ENNReal.ofReal_le_ofReal
  rw [habNsWt_refl, ← hx₀, ← hx₁]
  have h1 : (0 : ℝ) ≤ (1 + x₀ ^ 2) ^ ((-1 + 2 * σ) / 2) * (1 + x₁ ^ 2) ^ ((-1 + 2 * σ) / 2) := by
    positivity
  have hC : 0 ≤ (1 - ρ⁻¹)⁻¹ * (1 - ρ * (2⁻¹) ^ 2 * P)⁻¹ * (1 - (2 : ℝ) ^ σ * (2⁻¹) ^ 2 * P)⁻¹ *
      (18433 : ℝ) ^ τ := by
    have : 0 < 1 - ρ⁻¹ := by linarith
    have : 0 < 1 - ρ * (2⁻¹) ^ 2 * P := by linarith
    have : 0 < 1 - (2 : ℝ) ^ σ * (2⁻¹) ^ 2 * P := by linarith
    positivity
  have hτ' : -τ = -1 + σ := by rw [hτ]; ring
  rw [hτ']
  calc (1 - ρ⁻¹)⁻¹ * (1 - ρ * (2⁻¹) ^ 2 * P)⁻¹ * (1 - (2 : ℝ) ^ σ * (2⁻¹) ^ 2 * P)⁻¹ *
        ((18433 : ℝ) ^ τ * (1 + x₀ ^ 2 + x₁ ^ 2) ^ (-1 + σ))
      = (1 - ρ⁻¹)⁻¹ * (1 - ρ * (2⁻¹) ^ 2 * P)⁻¹ * (1 - (2 : ℝ) ^ σ * (2⁻¹) ^ 2 * P)⁻¹ *
          (18433 : ℝ) ^ τ * (1 + x₀ ^ 2 + x₁ ^ 2) ^ (-1 + σ) := by ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hC
        linarith

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
