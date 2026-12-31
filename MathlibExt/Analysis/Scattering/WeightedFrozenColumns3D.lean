/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D

/-!
# Column weights of the launch-weighted frozen symbol (nonlinear rigidity W3c-3b)

W3c-3a (`WeightedFrozenLambda3D.norm_lamSym_le`) bounds every entry of the launch-weighted frozen
symbol by `C ε / ⟨ζ⟩`. The `𝒳` norm of W6a weighs the tangential frame components
`u₀ = e_⊥ ⊗ e_⊥`, `u₁ = (e_⊥ ⊗ e_η + e_η ⊗ e_⊥)/√2`, `u₂ = e_η ⊗ e_η` (`e_η = η / |η|`) by
`ρ^k`, `ρ = (F² + ξ²) / (F² + ξ² + |η|²)`, so W5 needs the column bound `C ε ρ^{k/2} / ⟨ζ⟩`
on column `k` (planner RULING 32, `br-nl/w3/C1_W3C3.md`).

The weight sits on the row (`s`-) factor; the column (`t`-) factor is the exact Gaussian factor
times `rayVec`, whose pairing with a tangential tensor is `ωᵀ u ω` (`sum_rayVec_tanVec`, free of
`z`). For the frame tensor `E_k` that is `O((|q| / |η|)^k)`, `q = η · ω` (`frame*_bound`), and the
Gaussian `e^{-F t² / (4 κ_max)}`, `t = q / |z|`, turns `(|q|/|η|)^k` into `min(1, |z|/|η|)^k`,
which is `≤ 2 ρ^{k/2}` (`norm_colSym_le`). No stationary phase and no `∂²_λ` of the weight.

`norm_colSym_le` takes the row factor ABSTRACTLY (any `Ψ` with `‖Ψ(θ)‖ ≤ ε / √|z|`). It does NOT
cover the `s`-Taylor remainder `s · m₁` as it stands: in the frozen kernel `s = r = t - s'` couples
the row and column factors (`br-nl/w3/HANDOFF_W3C3C.md`).

Credit: method of Stefanov–Uhlmann–Vasy, Ann. of Math. 194 (2021). No novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.WeightedFrozenColumns3D

open Real MeasureTheory Set Filter
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D
open MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D

/-! ## Step 1: tangential tensors and their ray pairing -/

/-- A tangential symmetric 2-tensor `(u₁₁, u₂₂, u₁₂)` in the orthonormal `Sym²(ℝ³)` slots
`(u₀₀, u₁₁, u₂₂, √2 u₀₁, √2 u₀₂, √2 u₁₂)`. -/
def tanVec (u₁₁ u₂₂ u₁₂ : ℂ) : Fin 6 → ℂ := fun i => match i with
  | 0 => 0
  | 1 => u₁₁
  | 2 => u₂₂
  | 3 => 0
  | 4 => 0
  | 5 => ((Real.sqrt 2 : ℝ) : ℂ) * u₁₂

/-- `ωᵀ u ω` for a tangential tensor, `ω = (cos θ, sin θ)`. -/
def tanEval (θ : ℝ) (u₁₁ u₂₂ u₁₂ : ℂ) : ℂ :=
  ((Real.cos θ ^ 2 : ℝ) : ℂ) * u₁₁ + ((Real.sin θ ^ 2 : ℝ) : ℂ) * u₂₂ +
    2 * ((Real.cos θ * Real.sin θ : ℝ) : ℂ) * u₁₂

/-- The ray vector paired with a tangential tensor is `ωᵀ u ω`: free of `z`, `κ` and `η`. -/
theorem sum_rayVec_tanVec (F a₁ a₂ b ξ e₁ e₂ θ : ℝ) (u₁₁ u₂₂ u₁₂ : ℂ) :
    ∑ j, rayVec F a₁ a₂ b ξ e₁ e₂ θ j * tanVec u₁₁ u₂₂ u₁₂ j = tanEval θ u₁₁ u₂₂ u₁₂ := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [Fin.sum_univ_six, rayVec, tanVec, tanEval]
  linear_combination (((Real.cos θ * Real.sin θ : ℝ) : ℂ) * u₁₂) * h2

/-- The tangential pairing of the exact column factor `Φ_j`. -/
theorem sum_rayFactor_tanVec (F a₁ a₂ b ξ e₁ e₂ θ : ℝ) (u₁₁ u₂₂ u₁₂ : ℂ) :
    ∑ j, rayFactor F a₁ a₂ b ξ e₁ e₂ θ j * tanVec u₁₁ u₂₂ u₁₂ j =
      parabolicGaussFactor F (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) ξ
        (e₁ * Real.cos θ + e₂ * Real.sin θ) 0 * tanEval θ u₁₁ u₂₂ u₁₂ := by
  rw [← sum_rayVec_tanVec F a₁ a₂ b ξ e₁ e₂ θ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold rayFactor; ring

/-! ## Step 2: the Gaussian factor -/

/-- `‖I₀(F, κ, ξ, q, 0)‖ ≤ √(π / (κ_min |z|)) e^{-F t² / (4 κ_max)}`, `t = q / |z|`. -/
theorem norm_gaussFactor_le {F κ_min κ_max κ ξ q : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hlo : κ_min ≤ κ) (hhi : κ ≤ κ_max) :
    ‖parabolicGaussFactor F κ ξ q 0‖ ≤
      Real.sqrt (Real.pi / (κ_min * ‖zParam F ξ‖)) *
        Real.exp (-(F / (4 * κ_max)) * (q / ‖zParam F ξ‖) ^ 2) := by
  set zN := ‖zParam F ξ‖
  set tt := q / zN
  have hκp : 0 < κ := lt_of_lt_of_le hκmin hlo
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκp hhi
  have hz : 0 < zN := norm_zParam_pos hF ξ
  have hg2 := norm_sq_parabolicGaussFactor hF hκp ξ q 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Real.exp_zero, mul_one] at hg2
  have hX0 : 0 ≤ Real.sqrt (Real.pi / (κ_min * zN)) * Real.exp (-(F / (4 * κ_max)) * tt ^ 2) :=
    by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hX0 two_ne_zero).1 ?_
  rw [hg2, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  have h1 : Real.pi / (κ * zN) ≤ Real.pi / (κ_min * zN) :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by nlinarith)
  have h2 : -(F * q ^ 2) / (2 * κ * zN ^ 2) ≤ ((2 : ℕ) : ℝ) * (-(F / (4 * κ_max)) * tt ^ 2) := by
    have htt : tt ^ 2 = q ^ 2 / zN ^ 2 := by simp only [tt]; rw [div_pow]
    rw [htt]
    have hq : 0 ≤ q ^ 2 / zN ^ 2 := by positivity
    have : F * q ^ 2 / (2 * κ * zN ^ 2) = F / (2 * κ) * (q ^ 2 / zN ^ 2) := by
      field_simp
    rw [neg_div, this]
    have hk : F / (2 * κ_max) ≤ F / (2 * κ) :=
      div_le_div_of_nonneg_left hF.le (by positivity) (by linarith)
    push_cast
    have h24 : 2 * (F / (4 * κ_max)) = F / (2 * κ_max) := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_right hk hq]
  exact mul_le_mul h1 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (by positivity)

/-! ## Step 3: the column-weighted bound -/

/-- `|η · ω| ≤ |η|`. -/
theorem abs_dot_le_norm (e₁ e₂ θ : ℝ) :
    |e₁ * Real.cos θ + e₂ * Real.sin θ| ≤ Real.sqrt (e₁ ^ 2 + e₂ ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [sq_nonneg (e₁ * Real.sin θ - e₂ * Real.cos θ), Real.sin_sq_add_cos_sq θ]

/-- `|η^⊥ · ω| ≤ |η|`. -/
theorem abs_perp_dot_le_norm (e₁ e₂ θ : ℝ) :
    |e₁ * Real.sin θ - e₂ * Real.cos θ| ≤ Real.sqrt (e₁ ^ 2 + e₂ ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [sq_nonneg (e₁ * Real.cos θ + e₂ * Real.sin θ), Real.sin_sq_add_cos_sq θ]

/-- `|q| / N ≤ (1 + |t|) min(1, |z| / N)`, `t = q / |z|`, when `|q| ≤ N`. -/
theorem div_le_mul_min {q N zN : ℝ} (hN : 0 < N) (hz : 0 < zN) (hq : |q| ≤ N) :
    |q| / N ≤ (1 + |q / zN|) * min 1 (zN / N) := by
  have ht : 0 ≤ |q / zN| := abs_nonneg _
  rw [mul_min_of_nonneg _ _ (by linarith)]
  refine le_min ?_ ?_
  · rw [mul_one, div_le_iff₀ hN]; nlinarith
  · rw [abs_div, abs_of_pos hz]
    have : |q| / zN * (zN / N) = |q| / N := by field_simp
    nlinarith [div_nonneg (abs_nonneg q) hN.le, div_nonneg hz.le hN.le]

/-- `min(1, |z| / N)² ≤ 2 ρ`, `ρ = |z|² / (|z|² + N²)`. -/
theorem min_sq_le_two_rho {N zN : ℝ} (hN : 0 < N) (hz : 0 < zN) :
    min 1 (zN / N) ^ 2 ≤ 2 * (zN ^ 2 / (zN ^ 2 + N ^ 2)) := by
  have hD : 0 < zN ^ 2 + N ^ 2 := by positivity
  rcases le_total N zN with h | h
  · rw [min_eq_left ((one_le_div hN).2 h), one_pow, mul_div_assoc', le_div_iff₀ hD]
    nlinarith
  · rw [min_eq_right ((div_le_one hN).2 h), div_pow, mul_div_assoc',
      div_le_div_iff₀ (by positivity) hD]
    nlinarith [sq_nonneg zN, mul_self_le_mul_self hz.le h]

/-- `(1 + t²) e^{-2 a t²} ≤ (1 + 1/a) e^{-a t²}`. -/
theorem one_add_sq_mul_exp_le' {a t : ℝ} (ha : 0 < a) :
    (1 + t ^ 2) * Real.exp (-(2 * a) * t ^ 2) ≤ (1 + 1 / a) * Real.exp (-a * t ^ 2) := by
  have hp := pow_le_exp_mul 1 ha (sq_nonneg t)
  simp only [pow_one, Nat.cast_one] at hp
  have he1 : 1 ≤ Real.exp (a * t ^ 2) := Real.one_le_exp (by positivity)
  have h1 : 1 + t ^ 2 ≤ (1 + 1 / a) * Real.exp (a * t ^ 2) := by nlinarith
  calc (1 + t ^ 2) * Real.exp (-(2 * a) * t ^ 2)
      ≤ (1 + 1 / a) * Real.exp (a * t ^ 2) * Real.exp (-(2 * a) * t ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (1 + 1 / a) * Real.exp (-a * t ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **W3c-3b: the column-weighted bound.** For ANY row factor `Ψ` with `‖Ψ(θ)‖ ≤ ε / √|z|`
(W3c-3a's `norm_lamRayFactor_le`, with its constant absorbed into `ε`) and any column pairing
`G` of size `B (|q| / |η|)^k`, `k ≤ 2` (the frame tensor `E_k`, `frame*_bound`), the angular
integral against the exact Gaussian factor is `≤ C ε B ρ^{k/2} / ⟨ζ⟩`,
`ρ = (F² + ξ²) / (F² + ξ² + |η|²)`, `⟨ζ⟩ = √(F² + ξ² + |η|²)` (W6a's `rho`). -/
theorem norm_colSym_le {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hS : 0 < S) {χ : ℝ → ℝ} (hχ : Continuous χ) :
    ∃ C > 0, ∀ (a₁ a₂ b ξ e₁ e₂ : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      0 < e₁ ^ 2 + e₂ ^ 2 →
      ∀ (Ψ G : ℝ → ℂ) {ε B : ℝ} (k : ℕ), k ≤ 2 → 0 ≤ B →
        (∀ θ : ℝ, ‖Ψ θ‖ ≤ ε / Real.sqrt ‖zParam F ξ‖) →
        (∀ θ : ℝ, ‖G θ‖ ≤
          B * (|e₁ * Real.cos θ + e₂ * Real.sin θ| / Real.sqrt (e₁ ^ 2 + e₂ ^ 2)) ^ k) →
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) : ℝ) : ℂ) *
              (starRingEnd ℂ (Ψ θ) *
                (parabolicGaussFactor F (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) ξ
                  (e₁ * Real.cos θ + e₂ * Real.sin θ) 0 * G θ))‖ ≤
          C * ε * B * Real.sqrt ((F ^ 2 + ξ ^ 2) / (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)) ^ k /
            Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) := by
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  set Mχ : ℝ := Real.exp (F * S ^ 2 / (2 * κ_min)) * (∫ lam in (-S)..S, χ lam ^ 2) + 1
  have hMχ : 0 < Mχ := by
    have : 0 ≤ ∫ lam in (-S)..S, χ lam ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    positivity
  set a : ℝ := F / (4 * (2 * κ_max))
  have ha : 0 < a := by positivity
  set Cθ : ℝ := 2 * Real.sqrt 2 * (Real.pi + Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a)
  set K : ℝ := Mχ * Real.sqrt (Real.pi / κ_min) * 2 * (1 + 1 / a)
  have hK : 0 < K := by positivity
  refine ⟨2 * K * Cθ, by positivity, fun a₁ a₂ b ξ e₁ e₂ hbend hN2 Ψ G ε B k hk hB hΨ hG => ?_⟩
  have hε : 0 ≤ ε := by
    have h0 := (norm_nonneg _).trans (hΨ 0)
    have hz0 : 0 < Real.sqrt ‖zParam F ξ‖ := Real.sqrt_pos.2 (norm_zParam_pos hF ξ)
    exact (div_nonneg_iff.1 h0).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hz0)
  set zN := ‖zParam F ξ‖
  have hz : 0 < zN := norm_zParam_pos hF ξ
  set N := Real.sqrt (e₁ ^ 2 + e₂ ^ 2)
  have hN : 0 < N := Real.sqrt_pos.2 hN2
  set m : ℝ := min 1 (zN / N)
  have hm0 : 0 ≤ m := le_min zero_le_one (by positivity)
  set g : ℝ → ℝ := fun θ => K * ε * B * m ^ k * ((1 / zN) *
    Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2))
  have hgc : Continuous g := by simp only [g]; fun_prop
  have hpt : ∀ θ : ℝ, ‖((chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) : ℝ) : ℂ) *
      (starRingEnd ℂ (Ψ θ) *
        (parabolicGaussFactor F (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) ξ
          (e₁ * Real.cos θ + e₂ * Real.sin θ) 0 * G θ))‖ ≤ g θ := by
    intro θ
    set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
    set q := e₁ * Real.cos θ + e₂ * Real.sin θ
    set tt := q / zN
    obtain ⟨hlo, hhi⟩ := hbend θ
    have hchi := chiMoment_bounds hF hκmin hS hlo hhi hχ
    have hchi' : ‖((chiMoment F S χ κ : ℝ) : ℂ)‖ ≤ Mχ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hchi.1]; linarith [hchi.2]
    have hX := norm_gaussFactor_le (ξ := ξ) (q := q) hF hκmin hlo hhi
    have h2a : -(F / (4 * κ_max)) = -(2 * a) := by simp only [a]; field_simp
    rw [h2a] at hX
    have hsq : Real.sqrt (Real.pi / (κ_min * zN)) = Real.sqrt (Real.pi / κ_min) / Real.sqrt zN := by
      rw [← Real.sqrt_div' _ hz.le, div_div]
    rw [hsq] at hX
    -- the column pairing: `(|q|/N)^k ≤ 2 (1 + t²) m^k`
    have hqm := div_le_mul_min hN hz (abs_dot_le_norm e₁ e₂ θ)
    have hG' : ‖G θ‖ ≤ B * (2 * (1 + tt ^ 2) * m ^ k) := by
      refine (hG θ).trans (mul_le_mul_of_nonneg_left ?_ hB)
      have h1t : 1 ≤ 1 + |tt| := by linarith [abs_nonneg tt]
      calc (|q| / N) ^ k ≤ ((1 + |tt|) * m) ^ k :=
            pow_le_pow_left₀ (by positivity) hqm k
        _ = (1 + |tt|) ^ k * m ^ k := mul_pow _ _ _
        _ ≤ (1 + |tt|) ^ 2 * m ^ k :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1t hk) (by positivity)
        _ ≤ 2 * (1 + tt ^ 2) * m ^ k := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith [sq_abs tt, sq_nonneg (|tt| - 1)]
    have hE := one_add_sq_mul_exp_le' (t := tt) ha
    have hZ : 0 < Real.sqrt zN := Real.sqrt_pos.2 hz
    have hzz : Real.sqrt zN * Real.sqrt zN = zN := Real.mul_self_sqrt hz.le
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj]
    calc ‖((chiMoment F S χ κ : ℝ) : ℂ)‖ * (‖Ψ θ‖ * (‖parabolicGaussFactor F κ ξ q 0‖ * ‖G θ‖))
        ≤ Mχ * (ε / Real.sqrt zN * (Real.sqrt (Real.pi / κ_min) / Real.sqrt zN *
            Real.exp (-(2 * a) * tt ^ 2) * (B * (2 * (1 + tt ^ 2) * m ^ k)))) := by
          gcongr
          exact hΨ θ
      _ = Mχ * (ε / Real.sqrt zN * (Real.sqrt (Real.pi / κ_min) / Real.sqrt zN *
            (B * 2 * m ^ k) * ((1 + tt ^ 2) * Real.exp (-(2 * a) * tt ^ 2)))) := by ring
      _ ≤ Mχ * (ε / Real.sqrt zN * (Real.sqrt (Real.pi / κ_min) / Real.sqrt zN *
            (B * 2 * m ^ k) * ((1 + 1 / a) * Real.exp (-a * tt ^ 2)))) := by
          gcongr
      _ = g θ := by
          simp only [g, K, tt]
          field_simp
          rw [show Real.sqrt zN ^ 2 = zN by rw [sq, hzz]]
          ring
  have hθ := intervalIntegral.norm_integral_le_of_norm_le
    (μ := volume) (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (.of_forall fun θ _ => hpt θ)
    (hgc.intervalIntegrable (μ := volume) _ _)
  refine hθ.trans ?_
  have hint := integral_exp_neg_linear_sq_le (ξ := ξ) (e₁ := e₁) (e₂ := e₂) hF
    (by positivity : 0 < 2 * κ_max)
  -- `m^k ≤ 2 ρ^{k/2}`
  have hρ : m ^ k ≤ 2 * Real.sqrt ((F ^ 2 + ξ ^ 2) / (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)) ^ k := by
    have hzs : zN ^ 2 = F ^ 2 + ξ ^ 2 := norm_sq_zParam F ξ
    have hNs : N ^ 2 = e₁ ^ 2 + e₂ ^ 2 := Real.sq_sqrt hN2.le
    have hm2 := min_sq_le_two_rho hN hz
    rw [hzs, hNs, ← add_assoc] at hm2
    set ρ := (F ^ 2 + ξ ^ 2) / (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)
    have hρ0 : 0 ≤ ρ := by positivity
    have hmle : m ≤ Real.sqrt 2 * Real.sqrt ρ := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.le_sqrt_of_sq_le hm2
    calc m ^ k ≤ (Real.sqrt 2 * Real.sqrt ρ) ^ k := pow_le_pow_left₀ hm0 hmle k
      _ = Real.sqrt 2 ^ k * Real.sqrt ρ ^ k := mul_pow _ _ _
      _ ≤ 2 * Real.sqrt ρ ^ k := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : 1 ≤ Real.sqrt 2 := by
            rw [show (1 : ℝ) = Real.sqrt 1 by simp]
            exact Real.sqrt_le_sqrt (by norm_num)
          calc Real.sqrt 2 ^ k ≤ Real.sqrt 2 ^ 2 := pow_le_pow_right₀ h1 hk
            _ = 2 := Real.sq_sqrt (by norm_num)
  simp only [g]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  set ρs := Real.sqrt ((F ^ 2 + ξ ^ 2) / (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)) ^ k
  set R := Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)
  calc K * ε * B * m ^ k * (1 / zN * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2))
      ≤ K * ε * B * (2 * ρs) * (Cθ / R) := by
        have hI : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2) :=
          intervalIntegral.integral_nonneg (by positivity) fun _ _ => (Real.exp_pos _).le
        gcongr
    _ = 2 * K * Cθ * ε * B * ρs / R := by ring

/-! ## Step 4: the tangential frame (review checks K1, K2) -/

/-- The symmetric product `v ⊙ w = (v ⊗ w + w ⊗ v) / 2` of tangential vectors, in `tanVec` slots. -/
def symTan (v₁ v₂ w₁ w₂ : ℝ) : Fin 6 → ℂ :=
  tanVec ((v₁ * w₁ : ℝ) : ℂ) ((v₂ * w₂ : ℝ) : ℂ) (((v₁ * w₂ + v₂ * w₁) / 2 : ℝ) : ℂ)

/-- `ωᵀ (v ⊙ w) ω = (ω · v)(ω · w)`, for every tangential `v, w`. -/
theorem sum_rayVec_symTan (F a₁ a₂ b ξ e₁ e₂ θ v₁ v₂ w₁ w₂ : ℝ) :
    ∑ j, rayVec F a₁ a₂ b ξ e₁ e₂ θ j * symTan v₁ v₂ w₁ w₂ j =
      (((v₁ * Real.cos θ + v₂ * Real.sin θ) * (w₁ * Real.cos θ + w₂ * Real.sin θ) : ℝ) : ℂ) := by
  unfold symTan
  rw [sum_rayVec_tanVec]
  unfold tanEval
  push_cast; ring

/-- `e_η = η / |η|`. -/
def etaDir (e₁ e₂ : ℝ) : ℝ × ℝ :=
  (e₁ / Real.sqrt (e₁ ^ 2 + e₂ ^ 2), e₂ / Real.sqrt (e₁ ^ 2 + e₂ ^ 2))

/-- `e_⊥ = η^⊥ / |η|`, `η^⊥ = (-η₂, η₁)` (the sign of `e_⊥` only flips `u₁`). -/
def perpDir (e₁ e₂ : ℝ) : ℝ × ℝ :=
  (-e₂ / Real.sqrt (e₁ ^ 2 + e₂ ^ 2), e₁ / Real.sqrt (e₁ ^ 2 + e₂ ^ 2))

/-- The two factors of the frame tensor `E_k`: the first is `e_η` iff `k = 2`, the second iff
`k ≥ 1`, so `E_k` carries exactly `k` factors `e_η` (`frameFactors_eta_count`). -/
def frameFirst (e₁ e₂ : ℝ) (k : ℕ) : ℝ × ℝ := if k = 2 then etaDir e₁ e₂ else perpDir e₁ e₂

/-- See `frameFirst`. -/
def frameSecond (e₁ e₂ : ℝ) (k : ℕ) : ℝ × ℝ := if 1 ≤ k then etaDir e₁ e₂ else perpDir e₁ e₂

/-- The normalisation `c_k`: `1, √2, 1` (`u₁ = (e_⊥ ⊗ e_η + e_η ⊗ e_⊥)/√2 = √2 (e_⊥ ⊙ e_η)`). -/
def frameCoef (k : ℕ) : ℝ := if k = 1 then Real.sqrt 2 else 1

/-- **The W6a frame tensor** `E_k = c_k (first_k ⊙ second_k)`:
`E₀ = e_⊥ ⊗ e_⊥`, `E₁ = (e_⊥ ⊗ e_η + e_η ⊗ e_⊥)/√2`, `E₂ = e_η ⊗ e_η`. -/
def frameVec (e₁ e₂ : ℝ) (k : ℕ) : Fin 6 → ℂ := fun j =>
  ((frameCoef k : ℝ) : ℂ) * symTan (frameFirst e₁ e₂ k).1 (frameFirst e₁ e₂ k).2
    (frameSecond e₁ e₂ k).1 (frameSecond e₁ e₂ k).2 j

/-- K2: for `k ≤ 2` the frame tensor `E_k` has exactly `k` factors `e_η` and `2 - k` factors
`e_⊥` (a count, not a match by position). -/
theorem frameFactors_eta_count (e₁ e₂ : ℝ) {k : ℕ} (hk : k ≤ 2) :
    (if frameFirst e₁ e₂ k = etaDir e₁ e₂ ∧ k = 2 then 1 else 0) +
      (if frameSecond e₁ e₂ k = etaDir e₁ e₂ ∧ 1 ≤ k then 1 else 0) = k := by
  interval_cases k <;> simp [frameFirst, frameSecond]

/-- K1: **the frame contraction is exact**:
`Σ_j rayVec_j (E_k)_j = c_k (ω · e_η)^k (ω · e_⊥)^{2-k}`. -/
theorem sum_rayVec_frameVec (F a₁ a₂ b ξ e₁ e₂ θ : ℝ) {k : ℕ} (hk : k ≤ 2) :
    ∑ j, rayVec F a₁ a₂ b ξ e₁ e₂ θ j * frameVec e₁ e₂ k j =
      ((frameCoef k *
        ((etaDir e₁ e₂).1 * Real.cos θ + (etaDir e₁ e₂).2 * Real.sin θ) ^ k *
        ((perpDir e₁ e₂).1 * Real.cos θ + (perpDir e₁ e₂).2 * Real.sin θ) ^ (2 - k) : ℝ) : ℂ) := by
  have hsum : ∑ j, rayVec F a₁ a₂ b ξ e₁ e₂ θ j * frameVec e₁ e₂ k j =
      ((frameCoef k : ℝ) : ℂ) * ∑ j, rayVec F a₁ a₂ b ξ e₁ e₂ θ j *
        symTan (frameFirst e₁ e₂ k).1 (frameFirst e₁ e₂ k).2
          (frameSecond e₁ e₂ k).1 (frameSecond e₁ e₂ k).2 j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; unfold frameVec; ring
  rw [hsum, sum_rayVec_symTan]
  interval_cases k <;> simp [frameFirst, frameSecond, frameCoef] <;> ring

/-- `ω · e_η = q / |η|`. -/
theorem eta_dot (e₁ e₂ θ : ℝ) :
    (etaDir e₁ e₂).1 * Real.cos θ + (etaDir e₁ e₂).2 * Real.sin θ =
      (e₁ * Real.cos θ + e₂ * Real.sin θ) / Real.sqrt (e₁ ^ 2 + e₂ ^ 2) := by
  unfold etaDir; ring

/-- The frame column bound used by `norm_colSym_le`: `|ωᵀ E_k ω| ≤ √2 (|q| / |η|)^k`. -/
theorem norm_sum_rayVec_frameVec_le (F a₁ a₂ b ξ e₁ e₂ θ : ℝ) (hN2 : 0 < e₁ ^ 2 + e₂ ^ 2)
    {k : ℕ} (hk : k ≤ 2) :
    ‖∑ j, rayVec F a₁ a₂ b ξ e₁ e₂ θ j * frameVec e₁ e₂ k j‖ ≤
      Real.sqrt 2 * (|e₁ * Real.cos θ + e₂ * Real.sin θ| / Real.sqrt (e₁ ^ 2 + e₂ ^ 2)) ^ k := by
  set N := Real.sqrt (e₁ ^ 2 + e₂ ^ 2)
  have hN : 0 < N := Real.sqrt_pos.2 hN2
  rw [sum_rayVec_frameVec F a₁ a₂ b ξ e₁ e₂ θ hk, Complex.norm_real, Real.norm_eq_abs,
    eta_dot, abs_mul, abs_mul, abs_pow, abs_pow, abs_div, abs_of_pos hN]
  have hp : |(perpDir e₁ e₂).1 * Real.cos θ + (perpDir e₁ e₂).2 * Real.sin θ| ≤ 1 := by
    have : (perpDir e₁ e₂).1 * Real.cos θ + (perpDir e₁ e₂).2 * Real.sin θ =
        (e₁ * Real.sin θ - e₂ * Real.cos θ) / N := by unfold perpDir; ring
    rw [this, abs_div, abs_of_pos hN, div_le_one hN]
    exact abs_perp_dot_le_norm e₁ e₂ θ
  have hc : |frameCoef k| ≤ Real.sqrt 2 := by
    unfold frameCoef
    split_ifs
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    · rw [abs_one, show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
  calc |frameCoef k| * (|e₁ * Real.cos θ + e₂ * Real.sin θ| / N) ^ k *
        |(perpDir e₁ e₂).1 * Real.cos θ + (perpDir e₁ e₂).2 * Real.sin θ| ^ (2 - k)
      ≤ Real.sqrt 2 * (|e₁ * Real.cos θ + e₂ * Real.sin θ| / N) ^ k * 1 := by
        gcongr
        exact pow_le_one₀ (abs_nonneg _) hp
    _ = _ := by ring

/-! ## Step 5: the bridge to the symbol entries -/

/-- A uniform bound on the weighted row factor from `|h| ≤ ε` alone (for integrability). -/
theorem norm_lamRayFactor_le_const {F κ_min κ_max a₁ a₂ b ξ e₁ e₂ θ : ℝ} (hF : 0 < F)
    (hκmin : 0 < κ_min) (hlo : κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    (hhi : bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) {hθ : ℝ → ℝ} {ε : ℝ}
    (hb : ∀ x, |hθ x| ≤ ε) (i : Fin 6) :
    ‖lamRayFactor F a₁ a₂ b ξ e₁ e₂ θ hθ i‖ ≤
      ε * (2 * (1 + 4 * κ_max ^ 2) * (1 + 4 / (F * κ_min)) ^ 2) *
        Real.sqrt (Real.pi / (F * κ_min / 2)) := by
  set P := 2 * (1 + 4 * κ_max ^ 2) * (1 + 4 / (F * κ_min)) ^ 2
  have hc : 0 < F * κ_min / 2 := by positivity
  rw [lamRayFactor_eq]
  refine (norm_integral_le_of_norm_le (g := fun s => ε * P * Real.exp (-(F * κ_min / 2) * s ^ 2))
    ((integrable_exp_neg_mul_sq hc).const_mul _) (.of_forall fun s => ?_)).trans ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact abs_lamAmp_le hF hκmin hlo hhi (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) (hb _) i
  · rw [integral_const_mul, integral_gaussian]

/-- The Gaussian factor is bounded uniformly in `θ`. -/
theorem norm_rayFactor_le_const {F κ_min κ_max a₁ a₂ b ξ e₁ e₂ θ : ℝ} (hF : 0 < F)
    (hκmin : 0 < κ_min) (hlo : κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    (hhi : bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) (j : Fin 6) :
    ‖rayFactor F a₁ a₂ b ξ e₁ e₂ θ j‖ ≤
      Real.sqrt (Real.pi / (κ_min * ‖zParam F ξ‖)) * Real.sqrt (4 + 8 * (κ_max / F) ^ 2 + 6) *
        (1 + 1 / (F / (8 * κ_max))) := by
  have hκmax : 0 < κ_max := lt_of_lt_of_le (lt_of_lt_of_le hκmin hlo) hhi
  refine (norm_rayFactor_le (j := j) hF hκmin hlo hhi).trans ?_
  set tt := (e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖
  have ha : 0 < F / (8 * κ_max) := by positivity
  have hE := one_add_sq_mul_exp_le' (t := tt) ha
  have h2 : -(F / (4 * κ_max)) = -(2 * (F / (8 * κ_max))) := by field_simp; ring
  rw [h2]
  gcongr
  calc (1 + tt ^ 2) * Real.exp (-(2 * (F / (8 * κ_max))) * tt ^ 2)
      ≤ (1 + 1 / (F / (8 * κ_max))) * Real.exp (-(F / (8 * κ_max)) * tt ^ 2) := hE
    _ ≤ (1 + 1 / (F / (8 * κ_max))) * 1 := by
        gcongr
        exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg tt])
    _ = _ := mul_one _

/-- **The bridge.** For a jointly continuous bounded weight, the tangential contraction
`Σ_j lamSym_ij u_j` of the launch-weighted symbol is the angular integral that
`norm_colSym_le` bounds, with row factor `Ψ_i^h` and column pairing `ωᵀ u ω`. -/
theorem sum_lamSym_tanVec {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ : Continuous χ) {a₁ a₂ b ξ e₁ e₂ : ℝ}
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {h : ℝ → ℝ → ℝ → ℝ} (hhc : Continuous fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2) {Mh : ℝ}
    (hhb : ∀ w₁ w₂ l : ℝ, |h w₁ w₂ l| ≤ Mh) (i : Fin 6) (u₁₁ u₂₂ u₁₂ : ℂ) :
    ∑ j, lamSym F a₁ a₂ b S χ ξ e₁ e₂ h i j * tanVec u₁₁ u₂₂ u₁₂ j =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) : ℝ) : ℂ) *
          (starRingEnd ℂ (lamRayFactor F a₁ a₂ b ξ e₁ e₂ θ (h (Real.cos θ) (Real.sin θ)) i) *
            (parabolicGaussFactor F (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) ξ
              (e₁ * Real.cos θ + e₂ * Real.sin θ) 0 * tanEval θ u₁₁ u₂₂ u₁₂)) := by
  have hbc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
    unfold bendForm; fun_prop
  have hchi_c : Continuous (fun θ : ℝ => chiMoment F S χ
      (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) := by
    have h2ne : ∀ p : ℝ × ℝ, 2 * bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1) ≠ 0 :=
      fun p => mul_ne_zero two_ne_zero (lt_of_lt_of_le hκmin (hbend p.1).1).ne'
    have hjoint : Continuous (fun p : ℝ × ℝ =>
        χ p.2 ^ 2 *
          Real.exp (F * p.2 ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1)))) :=
      ((hχ.comp continuous_snd).pow 2).mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_snd.pow 2)).div
          (continuous_const.mul (hbc.comp continuous_fst)) h2ne))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-S) S
  -- measurability of the row factor in `θ`
  have hΨm : StronglyMeasurable
      (fun θ => lamRayFactor F a₁ a₂ b ξ e₁ e₂ θ (h (Real.cos θ) (Real.sin θ)) i) := by
    have hh : Continuous fun p : ℝ × ℝ => h (Real.cos p.1) (Real.sin p.1)
        (2 * bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1) * p.2) :=
      hhc.comp (by simp only [bendForm]; fun_prop : Continuous fun p : ℝ × ℝ => (Real.cos p.1,
        Real.sin p.1, 2 * bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1) * p.2))
    have hG : Continuous (fun p : ℝ × ℝ => ((h (Real.cos p.1) (Real.sin p.1)
        (2 * bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1) * p.2) : ℝ) : ℂ) *
        (parabolicTensorVec a₁ a₂ b 0 p.1 p.2 i *
          parabolicGaussKernel F (bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1)) ξ
            (e₁ * Real.cos p.1 + e₂ * Real.sin p.1) 0 p.2)) := by
      refine (Complex.continuous_ofReal.comp hh).mul (Continuous.mul ?_ ?_)
      · fin_cases i <;> simp only [parabolicTensorVec, bendForm] <;> fun_prop
      · unfold parabolicGaussKernel bendForm; fun_prop
    exact hG.stronglyMeasurable.integral_prod_right'
  have hΦm : ∀ j, Measurable (fun θ => rayFactor F a₁ a₂ b ξ e₁ e₂ θ j) := by
    intro j
    unfold rayFactor parabolicGaussFactor
    fin_cases j <;> simp only [rayVec, bendForm] <;> fun_prop
  -- uniform bounds
  set Mχ : ℝ := Real.exp (F * S ^ 2 / (2 * κ_min)) * (∫ lam in (-S)..S, χ lam ^ 2)
  set MΨ : ℝ := Mh * (2 * (1 + 4 * κ_max ^ 2) * (1 + 4 / (F * κ_min)) ^ 2) *
    Real.sqrt (Real.pi / (F * κ_min / 2))
  set MΦ : ℝ := Real.sqrt (Real.pi / (κ_min * ‖zParam F ξ‖)) *
    Real.sqrt (4 + 8 * (κ_max / F) ^ 2 + 6) * (1 + 1 / (F / (8 * κ_max)))
  have hint : ∀ j, IntervalIntegrable (fun θ =>
      ((chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) : ℝ) : ℂ) *
        (starRingEnd ℂ (lamRayFactor F a₁ a₂ b ξ e₁ e₂ θ (h (Real.cos θ) (Real.sin θ)) i) *
          rayFactor F a₁ a₂ b ξ e₁ e₂ θ j)) volume 0 (2 * Real.pi) := by
    intro j
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    refine Integrable.mono' (integrable_const (Mχ * (MΨ * MΦ))) ?_ (.of_forall fun θ => ?_)
    · exact ((Complex.continuous_ofReal.comp hchi_c).aestronglyMeasurable).mul
        ((Complex.continuous_conj.comp_aestronglyMeasurable hΨm.aestronglyMeasurable).mul
          (hΦm j).aestronglyMeasurable)
    · obtain ⟨hlo, hhi⟩ := hbend θ
      have hchi := chiMoment_bounds hF hκmin hS hlo hhi hχ
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hchi.1]
      have hΨ := norm_lamRayFactor_le_const (ξ := ξ) (e₁ := e₁) (e₂ := e₂) hF hκmin hlo hhi
        (hθ := h (Real.cos θ) (Real.sin θ)) (fun x => hhb _ _ x) i
      have hΦ := norm_rayFactor_le_const (ξ := ξ) (e₁ := e₁) (e₂ := e₂) hF hκmin hlo hhi j
      have hMh : 0 ≤ Mh := (abs_nonneg _).trans (hhb 0 0 0)
      have hMΨ : 0 ≤ MΨ := by positivity
      exact mul_le_mul hchi.2 (mul_le_mul hΨ hΦ (norm_nonneg _) hMΨ) (by positivity)
        (hchi.1.trans hchi.2)
  unfold lamSym
  simp_rw [← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum fun j _ => (hint j).mul_const _]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [← sum_rayFactor_tanVec, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## Step 6: the capstone -/

/-- The frame tensor in `tanVec` form. -/
theorem frameVec_eq_tanVec (e₁ e₂ : ℝ) (k : ℕ) :
    frameVec e₁ e₂ k =
      tanVec (((frameCoef k * ((frameFirst e₁ e₂ k).1 * (frameSecond e₁ e₂ k).1)) : ℝ) : ℂ)
        (((frameCoef k * ((frameFirst e₁ e₂ k).2 * (frameSecond e₁ e₂ k).2)) : ℝ) : ℂ)
        (((frameCoef k * (((frameFirst e₁ e₂ k).1 * (frameSecond e₁ e₂ k).2 +
          (frameFirst e₁ e₂ k).2 * (frameSecond e₁ e₂ k).1) / 2)) : ℝ) : ℂ) := by
  funext j
  fin_cases j <;> simp [frameVec, symTan, tanVec]
  ring

/-- **W3c-3b capstone: the column-weighted launch symbol, polynomially growing weight.** For a
launch-speed weight `h` that is jointly continuous and bounded (`|h| ≤ Mh`, for integrability
only) with `|h|, |∂_λ h| ≤ ε (1 + λ²)^p` (W5b-4's form), the frame column `E_k`
(`k ≤ 2`, W6a's `u_k`) of the
symbol satisfies `‖Σ_j lamSym_ij (E_k)_j‖ ≤ C ε ρ^{k/2} / ⟨ζ⟩`,
`ρ = (F² + ξ²) / (F² + ξ² + |η|²)`. -/
theorem norm_lamSym_frame_le_pow {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hS : 0 < S) {χ : ℝ → ℝ} (hχ : Continuous χ) (p : ℕ) :
    ∃ C > 0, ∀ (a₁ a₂ b ξ e₁ e₂ : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      0 < e₁ ^ 2 + e₂ ^ 2 →
      ∀ {h h' : ℝ → ℝ → ℝ → ℝ} {ε Mh : ℝ},
        (Continuous fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2) →
        (∀ w₁ w₂ l : ℝ, HasDerivAt (h w₁ w₂) (h' w₁ w₂ l) l) →
        (∀ w₁ w₂ l : ℝ, |h w₁ w₂ l| ≤ Mh) →
        (∀ w₁ w₂ l : ℝ, |h w₁ w₂ l| ≤ ε * (1 + l ^ 2) ^ p) →
        (∀ w₁ w₂ l : ℝ, |h' w₁ w₂ l| ≤ ε * (1 + l ^ 2) ^ p) →
        ∀ (i : Fin 6) {k : ℕ}, k ≤ 2 →
          ‖∑ j, lamSym F a₁ a₂ b S χ ξ e₁ e₂ h i j * frameVec e₁ e₂ k j‖ ≤
            C * ε * Real.sqrt ((F ^ 2 + ξ ^ 2) / (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)) ^ k /
              Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) := by
  obtain ⟨C₁, hC₁, hΨ⟩ := norm_lamRayFactor_le_pow hF hκmin hκle p
  obtain ⟨C₂, hC₂, hcol⟩ := norm_colSym_le hF hκmin hκle hS hχ
  refine ⟨C₂ * C₁ * Real.sqrt 2, by positivity,
    fun a₁ a₂ b ξ e₁ e₂ hbend hN2 h h' ε Mh hhc hd hMh hb hb' i k hk => ?_⟩
  rw [frameVec_eq_tanVec, sum_lamSym_tanVec hF hκmin hS hχ hbend hhc hMh i]
  have hrow : ∀ θ : ℝ, ‖lamRayFactor F a₁ a₂ b ξ e₁ e₂ θ (h (Real.cos θ) (Real.sin θ)) i‖ ≤
      C₁ * ε / Real.sqrt ‖zParam F ξ‖ := fun θ =>
    hΨ a₁ a₂ b ξ e₁ e₂ θ (hbend θ).1 (hbend θ).2 (hθ := h (Real.cos θ) (Real.sin θ))
      (hθ' := h' (Real.cos θ) (Real.sin θ)) (fun x => hd _ _ x) (fun x => hb _ _ x)
      (fun x => hb' _ _ x) i
  have hcolθ : ∀ θ : ℝ, ‖tanEval θ
      (((frameCoef k * ((frameFirst e₁ e₂ k).1 * (frameSecond e₁ e₂ k).1)) : ℝ) : ℂ)
      (((frameCoef k * ((frameFirst e₁ e₂ k).2 * (frameSecond e₁ e₂ k).2)) : ℝ) : ℂ)
      (((frameCoef k * (((frameFirst e₁ e₂ k).1 * (frameSecond e₁ e₂ k).2 +
        (frameFirst e₁ e₂ k).2 * (frameSecond e₁ e₂ k).1) / 2)) : ℝ) : ℂ)‖ ≤
      Real.sqrt 2 * (|e₁ * Real.cos θ + e₂ * Real.sin θ| / Real.sqrt (e₁ ^ 2 + e₂ ^ 2)) ^ k := by
    intro θ
    rw [← sum_rayVec_tanVec F a₁ a₂ b ξ e₁ e₂ θ, ← frameVec_eq_tanVec]
    exact norm_sum_rayVec_frameVec_le F a₁ a₂ b ξ e₁ e₂ θ hN2 hk
  refine (hcol a₁ a₂ b ξ e₁ e₂ hbend hN2 _ _ k hk (Real.sqrt_nonneg 2) hrow hcolθ).trans ?_
  apply le_of_eq; ring

/-- **W3c-3b capstone** for a bounded weight (`p = 0` of `norm_lamSym_frame_le_pow`, `Mh = ε`):
`‖Σ_j lamSym_ij (E_k)_j‖ ≤ C ε ρ^{k/2} / ⟨ζ⟩` for `|h|, |∂_λ h| ≤ ε`. -/
theorem norm_lamSym_frame_le {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hS : 0 < S) {χ : ℝ → ℝ} (hχ : Continuous χ) :
    ∃ C > 0, ∀ (a₁ a₂ b ξ e₁ e₂ : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      0 < e₁ ^ 2 + e₂ ^ 2 →
      ∀ {h h' : ℝ → ℝ → ℝ → ℝ} {ε : ℝ},
        (Continuous fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2) →
        (∀ w₁ w₂ l : ℝ, HasDerivAt (h w₁ w₂) (h' w₁ w₂ l) l) →
        (∀ w₁ w₂ l : ℝ, |h w₁ w₂ l| ≤ ε) → (∀ w₁ w₂ l : ℝ, |h' w₁ w₂ l| ≤ ε) →
        ∀ (i : Fin 6) {k : ℕ}, k ≤ 2 →
          ‖∑ j, lamSym F a₁ a₂ b S χ ξ e₁ e₂ h i j * frameVec e₁ e₂ k j‖ ≤
            C * ε * Real.sqrt ((F ^ 2 + ξ ^ 2) / (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)) ^ k /
              Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) := by
  obtain ⟨C, hC, H⟩ := norm_lamSym_frame_le_pow hF hκmin hκle hS hχ 0
  exact ⟨C, hC, fun a₁ a₂ b ξ e₁ e₂ hbend hN2 h h' ε hhc hd hb hb' i k hk =>
    H a₁ a₂ b ξ e₁ e₂ hbend hN2 hhc hd hb (fun w₁ w₂ l => by simpa using hb w₁ w₂ l)
      (fun w₁ w₂ l => by simpa using hb' w₁ w₂ l) i hk⟩

end MathlibExt.Analysis.Scattering.WeightedFrozenColumns3D
