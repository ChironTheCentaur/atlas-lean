/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D

/-!
# Lipschitz bound for the own-bend weight `W′` in `(κ, λ)` (rung K2B-4c, step 3, item 3)

The true and frozen amplitudes read `W′ = ownBendWeight F S χ κ λ =
launchMoment(κ)/(2κ) · e^{−Fλ²/(2κ)}` at different `(κ, λ)`: the slopes `λ` differ by
`LaunchCoordCompare3D.launch_lam_le`, and the bends `κ = kθ(own)(θ)` differ only through the
direction `θ` (`abs_kθ_sub_le`).

* `exp_sub_exp_le`: `u ≤ v` gives `e^v − e^u ≤ e^v (v − u)`; `abs_exp_neg_sub_le`:
  `|e^{−x} − e^{−y}| ≤ |x − y| e^{−min x y}` for `x, y ≥ 0`; `exp_neg_min_le`:
  `e^{−min x y} ≤ e^{|x−y|} e^{−y}` (so the envelope is `e^{−y}` once `|x − y|` is bounded, and
  `e^{−y/2}` once `x ≥ y/2`).
* `abs_launchMoment_le`, `abs_launchMoment_sub_le`: with `|χ| ≤ χ₀` on `[−S, S]` and
  `κ, κ′ ≥ κ₀ > 0`, `|m(κ)| ≤ Mχ := 2 S χ₀² e^{FS²/(2κ₀)}` and
  `|m(κ) − m(κ′)| ≤ Mχ · (FS²/2) |κ − κ′| / κ₀²`.
* `abs_ownBendWeight_sub_le` (headline): `|W′(κ, μ) − W′(κ′, μ′)| ≤
  Mχ/(2κ₀) · ((FS²/(2κ₀²) + 1/κ₀) |κ − κ′| + |x − y| e^{−min x y})`,
  `x = Fμ²/(2κ)`, `y = Fμ′²/(2κ′)`.
* `abs_kθ_sub_le`: `|kθ(θ) − kθ(θ′)| ≤ 2K (|cos θ − cos θ′| + |sin θ − sin θ′|)`,
  `K = |a₁| + |b| + |a₂|`; with `abs_dir_sub_le` this is `O(|δv|/s)`.

What this does NOT do: the derivative version (`‖DW′_true − DW′_frozen‖`), and the reduction of
`|x − y|` to `t|Δ|` times a polynomial in `λ` (that is `launch_lam_le` plus `|μ² − μ′²| =
|μ − μ′| |μ + μ′|`, consumer side).
-/

@[expose] public section

noncomputable section

open Real

open MathlibExt.Analysis.Scattering.KernelToBox3D (launchMoment ownBendWeight)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (kθ)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)

namespace MathlibExt.Analysis.Scattering.LaunchWeightLip3D

theorem exp_sub_exp_le (u v : ℝ) : rexp v - rexp u ≤ rexp v * (v - u) := by
  have h1 : 1 - (v - u) ≤ rexp (u - v) := by linarith [add_one_le_exp (u - v)]
  have h2 : rexp u = rexp v * rexp (u - v) := by rw [← Real.exp_add]; ring_nf
  rw [h2]
  have := exp_pos v
  nlinarith

theorem abs_exp_sub_exp_le (u v : ℝ) : |rexp u - rexp v| ≤ rexp (max u v) * |u - v| := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, abs_sub_comm (rexp u), abs_sub_comm u,
      abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact exp_sub_exp_le u v
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 h)),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact exp_sub_exp_le v u

/-- `|e^{−x} − e^{−y}| ≤ |x − y| e^{−min x y}`. -/
theorem abs_exp_neg_sub_le (x y : ℝ) :
    |rexp (-x) - rexp (-y)| ≤ |x - y| * rexp (-min x y) := by
  have h := abs_exp_sub_exp_le (-x) (-y)
  rw [max_neg_neg x y, show -x - -y = -(x - y) by ring,
    abs_neg] at h
  linarith

/-- `e^{−min x y} ≤ e^{|x − y|} e^{−y}`. -/
theorem exp_neg_min_le (x y : ℝ) : rexp (-min x y) ≤ rexp |x - y| * rexp (-y) := by
  rw [← Real.exp_add]
  apply exp_le_exp.2
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right h]; linarith [abs_nonneg (x - y)]

/-- `e^{−min x y} ≤ e^{−y/2}` once `x ≥ y/2 ≥ 0`. -/
theorem exp_neg_min_le_half {x y : ℝ} (hy : 0 ≤ y) (hx : y / 2 ≤ x) :
    rexp (-min x y) ≤ rexp (-(y / 2)) := by
  apply exp_le_exp.2
  rcases le_total x y with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-! ## The moment `m(κ) = ∫_{−S}^{S} χ² e^{Fλ²/(2κ)}` -/

theorem integrand_le {F S χ₀ κ κ₀ : ℝ} (hF : 0 ≤ F) (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ)
    {χ : ℝ → ℝ} {l : ℝ} (hl : l ∈ Set.uIcc (-S) S) (hχ : |χ l| ≤ χ₀) :
    χ l ^ 2 * rexp (F * l ^ 2 / (2 * κ)) ≤ χ₀ ^ 2 * rexp (F * S ^ 2 / (2 * κ₀)) := by
  have hl2 : l ^ 2 ≤ S ^ 2 := by
    rw [Set.mem_uIcc] at hl
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have hχ2 : χ l ^ 2 ≤ χ₀ ^ 2 := by
    rw [← sq_abs (χ l)]; exact pow_le_pow_left₀ (abs_nonneg _) hχ 2
  have he : rexp (F * l ^ 2 / (2 * κ)) ≤ rexp (F * S ^ 2 / (2 * κ₀)) := by
    apply exp_le_exp.2
    have hκp : 0 < κ := lt_of_lt_of_le hκ₀ hκ
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : F * l ^ 2 ≤ F * S ^ 2 := by gcongr
    nlinarith [mul_nonneg hF (sq_nonneg S)]
  gcongr

/-- `|m(κ)| ≤ 2 S χ₀² e^{FS²/(2κ₀)}`. -/
theorem abs_launchMoment_le {F S χ₀ κ κ₀ : ℝ} (hF : 0 ≤ F) (hS : 0 ≤ S) (hκ₀ : 0 < κ₀)
    (hκ : κ₀ ≤ κ) {χ : ℝ → ℝ} (hχ : ∀ l ∈ Set.uIcc (-S) S, |χ l| ≤ χ₀) :
    |launchMoment F S χ κ| ≤ 2 * S * (χ₀ ^ 2 * rexp (F * S ^ 2 / (2 * κ₀))) := by
  unfold launchMoment
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -S) (b := S)
    (C := χ₀ ^ 2 * rexp (F * S ^ 2 / (2 * κ₀)))
    (f := fun l => χ l ^ 2 * rexp (F * l ^ 2 / (2 * κ))) (fun l hl => by
      have hl' : l ∈ Set.uIcc (-S) S := Set.uIoc_subset_uIcc hl
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact integrand_le hF hκ₀ hκ hl' (hχ l hl'))
  rw [Real.norm_eq_abs, show |S - -S| = 2 * S by rw [abs_of_nonneg (by linarith)]; ring] at h
  linarith

/-- `|m(κ) − m(κ′)| ≤ 2 S χ₀² e^{FS²/(2κ₀)} · (FS²/2) |κ − κ′| / κ₀²`. -/
theorem abs_launchMoment_sub_le {F S χ₀ κ κ' κ₀ : ℝ} (hF : 0 ≤ F) (hS : 0 ≤ S)
    (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hκ' : κ₀ ≤ κ') {χ : ℝ → ℝ} (hχc : Continuous χ)
    (hχ : ∀ l ∈ Set.uIcc (-S) S, |χ l| ≤ χ₀) :
    |launchMoment F S χ κ - launchMoment F S χ κ'| ≤
      2 * S * (χ₀ ^ 2 * rexp (F * S ^ 2 / (2 * κ₀))) * (F * S ^ 2 / 2) * |κ - κ'| / κ₀ ^ 2 := by
  have hκp : 0 < κ := lt_of_lt_of_le hκ₀ hκ
  have hκp' : 0 < κ' := lt_of_lt_of_le hκ₀ hκ'
  have hint : ∀ k : ℝ, IntervalIntegrable (fun l => χ l ^ 2 * rexp (F * l ^ 2 / (2 * k)))
      MeasureTheory.volume (-S) S := fun k =>
    ((hχc.pow 2).mul (by fun_prop)).intervalIntegrable _ _
  unfold launchMoment
  rw [← intervalIntegral.integral_sub (hint κ) (hint κ')]
  set C := χ₀ ^ 2 * rexp (F * S ^ 2 / (2 * κ₀)) * (F * S ^ 2 / 2) * |κ - κ'| / κ₀ ^ 2
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -S) (b := S) (C := C)
    (f := fun l => χ l ^ 2 * rexp (F * l ^ 2 / (2 * κ)) - χ l ^ 2 * rexp (F * l ^ 2 / (2 * κ')))
    (fun l hl => by
      have hl' : l ∈ Set.uIcc (-S) S := Set.uIoc_subset_uIcc hl
      have hl2 : l ^ 2 ≤ S ^ 2 := by
        rw [Set.mem_uIcc] at hl'
        rcases hl' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
      have hχ2 : χ l ^ 2 ≤ χ₀ ^ 2 := by
        rw [← sq_abs (χ l)]; exact pow_le_pow_left₀ (abs_nonneg _) (hχ l hl') 2
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have he := abs_exp_sub_exp_le (F * l ^ 2 / (2 * κ)) (F * l ^ 2 / (2 * κ'))
      have hmax : rexp (max (F * l ^ 2 / (2 * κ)) (F * l ^ 2 / (2 * κ'))) ≤
          rexp (F * S ^ 2 / (2 * κ₀)) := by
        apply exp_le_exp.2
        have hb : ∀ k, κ₀ ≤ k → F * l ^ 2 / (2 * k) ≤ F * S ^ 2 / (2 * κ₀) := fun k hk => by
          have hkp : 0 < k := lt_of_lt_of_le hκ₀ hk
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : F * l ^ 2 ≤ F * S ^ 2 := by gcongr
          nlinarith [mul_nonneg hF (sq_nonneg S)]
        exact max_le (hb κ hκ) (hb κ' hκ')
      have hdiff : |F * l ^ 2 / (2 * κ) - F * l ^ 2 / (2 * κ')| ≤
          (F * S ^ 2 / 2) * |κ - κ'| / κ₀ ^ 2 := by
        have : F * l ^ 2 / (2 * κ) - F * l ^ 2 / (2 * κ') =
            (F * l ^ 2 / 2) * (κ' - κ) / (κ * κ') := by field_simp
        rw [this, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ F * l ^ 2 / 2),
          abs_of_pos (by positivity : 0 < κ * κ'), abs_sub_comm κ' κ]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : F * l ^ 2 / 2 ≤ F * S ^ 2 / 2 := by gcongr
        have h2 : κ₀ ^ 2 ≤ κ * κ' := by nlinarith
        have h3 : 0 ≤ |κ - κ'| := abs_nonneg _
        calc F * l ^ 2 / 2 * |κ - κ'| * κ₀ ^ 2 ≤ F * S ^ 2 / 2 * |κ - κ'| * κ₀ ^ 2 := by gcongr
          _ ≤ F * S ^ 2 / 2 * |κ - κ'| * (κ * κ') := by gcongr
      calc χ l ^ 2 * |rexp (F * l ^ 2 / (2 * κ)) - rexp (F * l ^ 2 / (2 * κ'))|
          ≤ χ₀ ^ 2 * (rexp (F * S ^ 2 / (2 * κ₀)) * ((F * S ^ 2 / 2) * |κ - κ'| / κ₀ ^ 2)) := by
            gcongr
            exact he.trans (by gcongr)
        _ = C := by simp only [C]; ring)
  rw [Real.norm_eq_abs, show |S - -S| = 2 * S by rw [abs_of_nonneg (by linarith)]; ring] at h
  calc _ ≤ C * (2 * S) := h
    _ = _ := by simp only [C]; ring

/-- **Headline (item 3): `W′` is Lipschitz in `(κ, λ)`.** For `κ, κ′ ≥ κ₀ > 0`, `|χ| ≤ χ₀` on
`[−S, S]`, `χ` continuous, `F, S ≥ 0`, with `Mχ = 2 S χ₀² e^{FS²/(2κ₀)}`, `x = Fμ²/(2κ)`,
`y = Fμ′²/(2κ′)`:
`|W′(κ, μ) − W′(κ′, μ′)| ≤ Mχ/(2κ₀) · ((FS²/(2κ₀²) + 1/κ₀) |κ − κ′| + |x − y| e^{−min x y})`. -/
theorem abs_ownBendWeight_sub_le {F S χ₀ κ κ' κ₀ : ℝ} (hF : 0 ≤ F) (hS : 0 ≤ S)
    (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hκ' : κ₀ ≤ κ') {χ : ℝ → ℝ} (hχc : Continuous χ)
    (hχ : ∀ l ∈ Set.uIcc (-S) S, |χ l| ≤ χ₀) (μ μ' : ℝ) :
    |ownBendWeight F S χ κ μ - ownBendWeight F S χ κ' μ'| ≤
      2 * S * (χ₀ ^ 2 * rexp (F * S ^ 2 / (2 * κ₀))) / (2 * κ₀) *
        ((F * S ^ 2 / (2 * κ₀ ^ 2) + 1 / κ₀) * |κ - κ'| +
          |F * μ ^ 2 / (2 * κ) - F * μ' ^ 2 / (2 * κ')| *
            rexp (-min (F * μ ^ 2 / (2 * κ)) (F * μ' ^ 2 / (2 * κ')))) := by
  have hκp : 0 < κ := lt_of_lt_of_le hκ₀ hκ
  have hκp' : 0 < κ' := lt_of_lt_of_le hκ₀ hκ'
  set Mχ := 2 * S * (χ₀ ^ 2 * rexp (F * S ^ 2 / (2 * κ₀)))
  set m := launchMoment F S χ κ
  set m' := launchMoment F S χ κ'
  set x := F * μ ^ 2 / (2 * κ)
  set y := F * μ' ^ 2 / (2 * κ')
  have hMχ : 0 ≤ Mχ := by positivity
  have hm' : |m'| ≤ Mχ := abs_launchMoment_le hF hS hκ₀ hκ' hχ
  have hmm : |m - m'| ≤ Mχ * (F * S ^ 2 / 2) * |κ - κ'| / κ₀ ^ 2 :=
    abs_launchMoment_sub_le hF hS hκ₀ hκ hκ' hχc hχ
  have hgx : rexp (-F * μ ^ 2 / (2 * κ)) = rexp (-x) := by congr 1; simp only [x]; ring
  have hgy : rexp (-F * μ' ^ 2 / (2 * κ')) = rexp (-y) := by congr 1; simp only [y]; ring
  have hx0 : 0 ≤ x := by positivity
  have hgx1 : rexp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hgg := abs_exp_neg_sub_le x y
  unfold ownBendWeight
  rw [hgx, hgy]
  have hsplit : m / (2 * κ) * rexp (-x) - m' / (2 * κ') * rexp (-y) =
      (m / (2 * κ) - m' / (2 * κ')) * rexp (-x) + m' / (2 * κ') * (rexp (-x) - rexp (-y)) := by
    ring
  have hq : |m / (2 * κ) - m' / (2 * κ')| ≤
      Mχ / (2 * κ₀) * ((F * S ^ 2 / (2 * κ₀ ^ 2) + 1 / κ₀) * |κ - κ'|) := by
    have : m / (2 * κ) - m' / (2 * κ') = (m - m') / (2 * κ) + m' * (κ' - κ) / (2 * κ * κ') := by
      field_simp; ring
    rw [this]
    have h1 : |(m - m') / (2 * κ)| ≤ Mχ * (F * S ^ 2 / 2) * |κ - κ'| / κ₀ ^ 2 / (2 * κ₀) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * κ)]
      calc |m - m'| / (2 * κ) ≤ Mχ * (F * S ^ 2 / 2) * |κ - κ'| / κ₀ ^ 2 / (2 * κ) := by gcongr
        _ ≤ _ := by gcongr
    have h2 : |m' * (κ' - κ) / (2 * κ * κ')| ≤ Mχ * |κ - κ'| / (2 * κ₀ ^ 2) := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * κ * κ'), abs_sub_comm κ' κ]
      have : 2 * κ₀ ^ 2 ≤ 2 * κ * κ' := by nlinarith
      calc |m'| * |κ - κ'| / (2 * κ * κ') ≤ Mχ * |κ - κ'| / (2 * κ * κ') := by gcongr
        _ ≤ _ := by gcongr
    calc _ ≤ |(m - m') / (2 * κ)| + |m' * (κ' - κ) / (2 * κ * κ')| := abs_add_le _ _
      _ ≤ Mχ * (F * S ^ 2 / 2) * |κ - κ'| / κ₀ ^ 2 / (2 * κ₀) + Mχ * |κ - κ'| / (2 * κ₀ ^ 2) :=
          add_le_add h1 h2
      _ = _ := by field_simp
  have hr : |m' / (2 * κ')| ≤ Mχ / (2 * κ₀) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * κ')]
    calc |m'| / (2 * κ') ≤ Mχ / (2 * κ') := by gcongr
      _ ≤ _ := by gcongr
  rw [hsplit]
  calc _ ≤ |(m / (2 * κ) - m' / (2 * κ')) * rexp (-x)| +
        |m' / (2 * κ') * (rexp (-x) - rexp (-y))| := abs_add_le _ _
    _ = |m / (2 * κ) - m' / (2 * κ')| * rexp (-x) +
        |m' / (2 * κ')| * |rexp (-x) - rexp (-y)| := by
        rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    _ ≤ Mχ / (2 * κ₀) * ((F * S ^ 2 / (2 * κ₀ ^ 2) + 1 / κ₀) * |κ - κ'|) * 1 +
        Mχ / (2 * κ₀) * (|x - y| * rexp (-min x y)) := by
        gcongr
    _ = _ := by ring

/-- **The bend moves only through the direction:**
`|kθ(θ) − kθ(θ′)| ≤ 2 (|a₁| + |b| + |a₂|) (|cos θ − cos θ′| + |sin θ − sin θ′|)`. -/
theorem abs_kθ_sub_le (a₁ a₂ b θ θ' : ℝ) :
    |kθ a₁ a₂ b θ - kθ a₁ a₂ b θ'| ≤
      2 * (|a₁| + |b| + |a₂|) * (|cos θ - cos θ'| + |sin θ - sin θ'|) := by
  unfold kθ bendForm
  set c := cos θ
  set s := sin θ
  set c' := cos θ'
  set s' := sin θ'
  have hc : |c + c'| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [abs_cos_le_one θ, abs_cos_le_one θ'])
  have hs : |s + s'| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [abs_sin_le_one θ, abs_sin_le_one θ'])
  have hs1 : |s| ≤ 1 := abs_sin_le_one θ
  have hc1 : |c'| ≤ 1 := abs_cos_le_one θ'
  have key : a₁ * c ^ 2 + 2 * b * c * s + a₂ * s ^ 2 -
      (a₁ * c' ^ 2 + 2 * b * c' * s' + a₂ * s' ^ 2) =
      a₁ * (c - c') * (c + c') + 2 * b * ((c - c') * s + c' * (s - s')) +
        a₂ * (s - s') * (s + s') := by ring
  rw [key]
  have hA1 := abs_nonneg a₁
  have hA2 := abs_nonneg a₂
  have hB := abs_nonneg b
  have hdc := abs_nonneg (c - c')
  have hds := abs_nonneg (s - s')
  calc _ ≤ |a₁ * (c - c') * (c + c')| + |2 * b * ((c - c') * s + c' * (s - s'))| +
        |a₂ * (s - s') * (s + s')| := abs_add_three _ _ _
    _ ≤ |a₁| * |c - c'| * 2 + 2 * |b| * (|c - c'| * 1 + 1 * |s - s'|) +
        |a₂| * |s - s'| * 2 := by
        gcongr
        · rw [abs_mul, abs_mul]; gcongr
        · rw [abs_mul, abs_mul, abs_two]
          gcongr
          calc _ ≤ |(c - c') * s| + |c' * (s - s')| := abs_add_le _ _
            _ = |c - c'| * |s| + |c'| * |s - s'| := by rw [abs_mul, abs_mul]
            _ ≤ _ := by gcongr
        · rw [abs_mul, abs_mul]; gcongr
    _ ≤ _ := by nlinarith

end MathlibExt.Analysis.Scattering.LaunchWeightLip3D
