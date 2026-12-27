/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
public import MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND

/-!
# Optimal Regularization Parameter Choice: Lepskii Balancing and Morozov Discrepancy (3D)

The closed-form reconstructions on `main` reach their rates only with a parameter tuned to
quantities the user does not know: the CGO bandlimited reconstruction
(`noisy_cgo_alessandrini_L2_log_stability`) uses the cutoff `ρ = (log (1/δ))^{2/(2α+3)}`, which
needs the Sobolev smoothness `α`, and the sub-Born schedules use the contraction ratio `q`.
This module proves a posteriori rules that reach the same orders without that knowledge.

## Main results

1. **Lepskii balancing principle (Section 1).** `lepskiiIndex x ψ N` uses only the computed
   reconstructions `x j` and the known noise-propagation bound `ψ` (no smoothness, no bias).
   - `lepskii_oracle_inequality`: if `‖x j - x†‖ ≤ φ j + ψ j` with `φ` antitone (unknown bias)
     and `ψ` monotone with `ψ (j+1) ≤ q ψ j`, then the Lepskii choice satisfies
     `‖x_{j₊} - x†‖ ≤ 6 q (φ j + ψ j)` for every `j ≤ N`: the oracle up to the factor `6 q`.
   - `lepskii_dyadic_rate`: on the dyadic grid `ρ_j = 2^j` with bias `S ρ^{-α}` and noise
     `A ε ρ^β`, the Lepskii choice attains `6·2^β (A + 2^α S) ε^{α/(α+β)}` for every `α > 0`.
2. **Adaptive CGO logarithmic stability (Section 2).**
   - `cgoLepskiiRecon κ N F`: the bandlimited CGO reconstruction at the Lepskii cutoff on the
     grid `2^0, …, 2^N`; its inputs are the noise constant `κ`, the grid size `N` and the data.
   - `noisy_cgo_lepskii_adaptive_log_stability`: with `κ, N` fixed from `δ` and the a priori
     constants `(k, M, L, c, R)` only, then **for every** `α > 0` and `S_H ≥ 0` bounding
     `‖η‖_{Ḣ^α}`:
     `‖cgoLepskiiRecon - η‖₂ ≤ 6·2^{3/2} (√(4π/3) C_F + 2^α S_H) (log (1/δ))^{-2α/(2α+3)}`,
     the rate of the `α`-tuned main result.
3. **Morozov discrepancy principle (Section 3).**
   - `discrepancy_error_le`: any candidate whose data residual is `≤ τ δ` is within
     `Λ (τ + 1) δ` of the truth when the forward map is `Λ`-Lipschitz stable.
   - `morozov_bornSeries_linear_rate`: for `x - K x = y`, `‖K‖ ≤ q < 1`, stopping the Born
     (Neumann) series at the first `N` with residual `≤ τ δ` (a data-only rule, `q` not used)
     gives error `≤ (τ + 1) δ / (1 - q)` and stops no later than any `N` with `qᴺ ‖y‖ ≤ τ δ`.
   - `bornSeries_linear_rate_lower_bound`: every reconstruction map (via
     `leCam_two_point_minimax_lower_bound`) has worst-case error at least `δ / (2 (1 + q))`
     on two states whose data differ by `≤ δ`, so `O(δ)` is the optimal order.
4. **3D instances (Section 4).**
   - `helmholtz3D_morozov_bornSeries`: the Morozov-stopped Born series for the 3D Helmholtz
     Lippmann–Schwinger equation `u - V_k(η) u = u_inc` on `L^∞(X)` in the sub-Born regime
     `k² √(R / 2π) ‖η‖ ≤ q < 1`, from noisy illumination data.
   - `helmholtz3D_morozov_order_optimal`: the two-sided `Θ(δ)` statement for that problem.
   - `firstBorn_morozov_linear_rate`: for the first-Born map with a bounded left inverse,
     every discrepancy-admissible contrast is `O(δ)`-accurate, and `K ϕ_δ` is admissible
     at `τ = ‖K₁‖ κ + 1`.

## Scope

* Lepskii is order-optimal **relative to the oracle of the spectral-cutoff family** (factor
  `6·2^{3/2}·2^α` over the `α`-tuned bound on `main`); the minimax exponent of logarithmic
  stability (`Ω((log 1/δ)^{-α})` in `MandacheLogStabilityOptimalityND`) is not matched here.
* No range of `α` must be known: the grid `2^0, …, 2^N` with `2^N ≥ (log (1/δ))^{2/3}` contains
  the oracle cutoff for every `α > 0`. The price is that the noisy CGO data must be available on
  the ball of radius `2^N` instead of `(log (1/δ))^{2/(2α+3)}`.
* Morozov is proved for the Born/Neumann iteration and for Lipschitz-stable maps (the
  well-posed sub-Born regime, where `O(δ)` is the right order). Morozov for Tikhonov
  regularization of ill-posed problems under source conditions is **not** formalized.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D

open MeasureTheory FourierTransform Metric Set Filter Topology
open scoped ENNReal

open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND

/-! ### Section 1: Lepskii balancing principle -/

section Lepskii

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Lepskii balancing index. -/
def lepskiiIndex (x : ℕ → E) (ψ : ℕ → ℝ) (N : ℕ) : ℕ :=
  sInf {j : ℕ | j ≤ N ∧ ∀ i, j ≤ i → i ≤ N → ‖x i - x j‖ ≤ 4 * ψ i}

/-- The Lepskii index exists (`N` is always admissible when `ψ N ≥ 0`) and is admissible. -/
theorem lepskiiIndex_spec (x : ℕ → E) {ψ : ℕ → ℝ} (N : ℕ) (hψ : 0 ≤ ψ N) :
    lepskiiIndex x ψ N ≤ N ∧
      ∀ i, lepskiiIndex x ψ N ≤ i → i ≤ N → ‖x i - x (lepskiiIndex x ψ N)‖ ≤ 4 * ψ i := by
  have hN : N ∈ {j : ℕ | j ≤ N ∧ ∀ i, j ≤ i → i ≤ N → ‖x i - x j‖ ≤ 4 * ψ i} := by
    refine ⟨le_rfl, fun i h1 h2 => ?_⟩
    obtain rfl : i = N := le_antisymm h2 h1
    rw [sub_self, norm_zero]
    linarith
  exact Nat.sInf_mem ⟨N, hN⟩

/-- Every admissible index bounds the Lepskii index from above. -/
theorem lepskiiIndex_le_of_admissible (x : ℕ → E) {ψ : ℕ → ℝ} {N j : ℕ} (hj : j ≤ N)
    (hadm : ∀ i, j ≤ i → i ≤ N → ‖x i - x j‖ ≤ 4 * ψ i) : lepskiiIndex x ψ N ≤ j :=
  Nat.sInf_le ⟨hj, hadm⟩

/-- **Lepskii oracle inequality.** If `‖x j - x†‖ ≤ φ j + ψ j` for `j ≤ N`, with unknown bias
`φ ≥ 0` antitone and known noise bound `ψ ≥ 0` monotone with `ψ (j + 1) ≤ q ψ j` (`q ≥ 1`), then
the Lepskii reconstruction is within `6 q (φ j + ψ j)` of `x†` for **every** `j ≤ N`. -/
theorem lepskii_oracle_inequality (x : ℕ → E) (xt : E) {φ ψ : ℕ → ℝ} {q : ℝ} (N : ℕ)
    (hφ : Antitone φ) (hφ0 : ∀ j, 0 ≤ φ j) (hψ : Monotone ψ) (hψ0 : 0 ≤ ψ 0) (hq : 1 ≤ q)
    (hgrow : ∀ j, ψ (j + 1) ≤ q * ψ j)
    (herr : ∀ j ≤ N, ‖x j - xt‖ ≤ φ j + ψ j) :
    ∀ j ≤ N, ‖x (lepskiiIndex x ψ N) - xt‖ ≤ 6 * q * (φ j + ψ j) := by
  intro j hj
  have hψnn : ∀ i, 0 ≤ ψ i := fun i => hψ0.trans (hψ (Nat.zero_le i))
  obtain ⟨hpN, hpadm⟩ := lepskiiIndex_spec x N (hψnn N)
  set p := lepskiiIndex x ψ N
  have htri : ∀ a b, ‖x a - xt‖ ≤ ‖x b - x a‖ + ‖x b - xt‖ := fun a b => by
    have : x a - xt = (x b - xt) - (x b - x a) := by abel
    rw [this]; exact (norm_sub_le _ _).trans (le_of_eq (add_comm _ _))
  have hsum0 : 0 ≤ φ j + ψ j := add_nonneg (hφ0 j) (hψnn j)
  by_cases hS : ∃ m, m ≤ N ∧ φ m ≤ ψ m
  · set S := {m : ℕ | m ≤ N ∧ φ m ≤ ψ m}
    have hSne : S.Nonempty := hS
    set b := sInf S
    obtain ⟨hbN, hb⟩ : b ≤ N ∧ φ b ≤ ψ b := Nat.sInf_mem hSne
    have hadm : ∀ i, b ≤ i → i ≤ N → ‖x i - x b‖ ≤ 4 * ψ i := by
      intro i hbi hiN
      have h1 : ‖x i - x b‖ ≤ ‖x i - xt‖ + ‖x b - xt‖ := by
        have : x i - x b = (x i - xt) - (x b - xt) := by abel
        rw [this]; exact norm_sub_le _ _
      have hφi : φ i ≤ φ b := hφ hbi
      have hψb : ψ b ≤ ψ i := hψ hbi
      linarith [herr i hiN, herr b hbN]
    have hpb : p ≤ b := lepskiiIndex_le_of_admissible x hbN hadm
    have hmain : ‖x p - xt‖ ≤ 6 * ψ b := by
      have := hpadm b hpb hbN
      linarith [htri p b, herr b hbN]
    have hψb : ψ b ≤ q * (φ j + ψ j) := by
      rcases le_or_gt b j with hbj | hjb
      · have : ψ b ≤ ψ j := hψ hbj
        nlinarith [hφ0 j]
      · obtain ⟨c, hcb⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        have hcS : c ∉ S := Nat.notMem_of_lt_sInf (by omega)
        have hcN : c ≤ N := by omega
        have hc : ψ c < φ c := by
          by_contra h; exact hcS ⟨hcN, not_lt.mp h⟩
        have hφjc : φ c ≤ φ j := hφ (by omega)
        have hg : ψ b ≤ q * ψ c := by rw [hcb]; exact hgrow c
        nlinarith [hψnn j]
    nlinarith
  · push Not at hS
    have h1 := hpadm N hpN le_rfl
    have hNN := hS N le_rfl
    have hφNj : φ N ≤ φ j := hφ hj
    have := htri p N
    nlinarith [herr N le_rfl, hψnn j]

/-- **Lepskii on a dyadic grid.** If `‖x j - x†‖ ≤ S (2^j)^{-α} + A ε (2^j)^β` for `j ≤ N`,
`0 < ε ≤ 1` and `2^N ≥ ε^{-1/β}`, the Lepskii choice built from `A ε (2^j)^β` alone attains
`6 · 2^β (A + 2^α S) ε^{α/(α+β)}` for every `α > 0`, the balanced rate, without using `α`, `S`. -/
theorem lepskii_dyadic_rate (x : ℕ → E) (xt : E) {A S α β ε : ℝ} (N : ℕ)
    (hA : 0 ≤ A) (hS : 0 ≤ S) (hα : 0 < α) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hN : ε ^ (-(1 / β)) ≤ 2 ^ N)
    (herr : ∀ j ≤ N, ‖x j - xt‖ ≤ S / ((2 : ℝ) ^ j) ^ α + A * ε * ((2 : ℝ) ^ j) ^ β) :
    ‖x (lepskiiIndex x (fun j => A * ε * ((2 : ℝ) ^ j) ^ β) N) - xt‖ ≤
      6 * 2 ^ β * (A + 2 ^ α * S) * ε ^ (α / (α + β)) := by
  set φ : ℕ → ℝ := fun j => S / ((2 : ℝ) ^ j) ^ α
  set ψ : ℕ → ℝ := fun j => A * ε * ((2 : ℝ) ^ j) ^ β
  have h2pos : ∀ j : ℕ, (0 : ℝ) < 2 ^ j := fun j => by positivity
  have hmono2 : Monotone (fun j : ℕ => (2 : ℝ) ^ j) := fun a b h => pow_le_pow_right₀ one_le_two h
  have hφ : Antitone φ := by
    intro a b hab
    simp only [φ]
    gcongr; norm_num
  have hφ0 : ∀ j, 0 ≤ φ j := fun j => by simp only [φ]; positivity
  have hψ : Monotone ψ := by
    intro a b hab
    simp only [ψ]
    gcongr; norm_num
  have hψ0 : 0 ≤ ψ 0 := by simp only [ψ]; positivity
  have hq : (1 : ℝ) ≤ 2 ^ β := Real.one_le_rpow one_le_two hβ.le
  have hgrow : ∀ j, ψ (j + 1) ≤ 2 ^ β * ψ j := by
    intro j
    simp only [ψ]
    rw [pow_succ, Real.mul_rpow (h2pos j).le zero_le_two]
    nlinarith [show 0 ≤ A * ε * ((2:ℝ) ^ j) ^ β * (2:ℝ) ^ β from by positivity]
  have horacle := lepskii_oracle_inequality x xt N hφ hφ0 hψ hψ0 hq hgrow herr
  -- choose the oracle grid point
  set ρ : ℝ := ε ^ (-(1 / (α + β)))
  have hαβ : 0 < α + β := by linarith
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1
    (by have : 0 < 1 / (α + β) := by positivity
        linarith)
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hρ1 one_lt_two
  have hρN : ρ ≤ 2 ^ N := by
    refine le_trans ?_ hN
    apply Real.rpow_le_rpow_of_exponent_ge hε0 hε1
    have : 1 / (α + β) ≤ 1 / β := one_div_le_one_div_of_le hβ (by linarith)
    linarith
  have hjN : j ≤ N := by
    have : (2 : ℝ) ^ j ≤ 2 ^ N := hj1.trans hρN
    exact (pow_le_pow_iff_right₀ one_lt_two).mp this
  have hρpos : 0 < ρ := by linarith
  set t : ℝ := ε ^ (α / (α + β))
  have hψj : ψ j ≤ A * t := by
    simp only [ψ]
    have h1 : ((2 : ℝ) ^ j) ^ β ≤ ρ ^ β := Real.rpow_le_rpow (h2pos j).le hj1 hβ.le
    have h2 : ε * ρ ^ β = t := by
      simp only [ρ, t]
      rw [← Real.rpow_mul hε0.le]
      conv_lhs => arg 1; rw [← Real.rpow_one ε]
      rw [← Real.rpow_add hε0]
      congr 1
      field_simp
      ring
    calc A * ε * ((2 : ℝ) ^ j) ^ β ≤ A * ε * ρ ^ β := by gcongr
      _ = A * t := by rw [← h2]; ring
  have hφj : φ j ≤ 2 ^ α * S * t := by
    simp only [φ]
    have hlow : ρ / 2 ≤ (2 : ℝ) ^ j := by rw [pow_succ] at hj2; linarith
    have h1 : (ρ / 2) ^ α ≤ ((2 : ℝ) ^ j) ^ α := Real.rpow_le_rpow (by positivity) hlow hα.le
    have h3 : (ρ / 2) ^ α = ρ ^ α / 2 ^ α := Real.div_rpow hρpos.le zero_le_two α
    have h4 : ρ ^ α = t⁻¹ := by
      simp only [ρ, t]
      rw [← Real.rpow_mul hε0.le, ← Real.rpow_neg hε0.le]
      congr 1
      field_simp
    have htpos : 0 < t := Real.rpow_pos_of_pos hε0 _
    calc S / ((2 : ℝ) ^ j) ^ α ≤ S / (ρ / 2) ^ α := by
          apply div_le_div_of_nonneg_left hS (Real.rpow_pos_of_pos (by positivity) α) h1
      _ = 2 ^ α * S * t := by
          rw [h3, h4]; field_simp
  have := horacle j hjN
  have hpos : (0 : ℝ) ≤ 6 * 2 ^ β := by positivity
  calc _ ≤ 6 * 2 ^ β * (φ j + ψ j) := this
    _ ≤ 6 * 2 ^ β * (2 ^ α * S * t + A * t) := by gcongr
    _ = 6 * 2 ^ β * (A + 2 ^ α * S) * ε ^ (α / (α + β)) := by ring

end Lepskii

/-! ### Section 2: Adaptive (smoothness-free) CGO logarithmic stability via Lepskii -/

section AdaptiveCGO

open Classical in
/-- Data-only bandlimited CGO reconstruction at cutoff `ρ`: `cgoBandlimitedRecon` when the
truncated data is square integrable, `0` otherwise. -/
def bandRecon (ρ : ℝ) (F_noisy : R3 → ℂ) : L2R 3 :=
  if h : MemLp ((Metric.closedBall (0 : R3) ρ).indicator F_noisy) 2 (volume : Measure R3) then
    cgoBandlimitedRecon ρ F_noisy h
  else 0

theorem bandRecon_eq {ρ : ℝ} {F_noisy : R3 → ℂ}
    (h : MemLp ((Metric.closedBall (0 : R3) ρ).indicator F_noisy) 2 (volume : Measure R3)) :
    bandRecon ρ F_noisy = cgoBandlimitedRecon ρ F_noisy h := by
  simp [bandRecon, h]

/-- Known noise-propagation bound `κ ρ^{3/2}` of the bandlimited reconstruction at `ρ = 2^j`. -/
def cgoLepskiiNoise (κ : ℝ) (j : ℕ) : ℝ := κ * ((2 : ℝ) ^ j) ^ ((3 : ℝ) / 2)

/-- **Lepskii-adaptive CGO reconstruction.** Its inputs are a noise constant `κ`, a grid size
`N` and the data `F_noisy`; it does not take the smoothness `α`. -/
def cgoLepskiiRecon (κ : ℝ) (N : ℕ) (F_noisy : R3 → ℂ) : L2R 3 :=
  bandRecon ((2 : ℝ) ^ lepskiiIndex (fun j => bandRecon ((2 : ℝ) ^ j) F_noisy)
    (cgoLepskiiNoise κ) N) F_noisy

/-- **Smoothness-adaptive Alessandrini logarithmic `L²(ℝ³)` stability.**
Fix `δ`, the a priori constants `(k, M, L, c, R)`, and a dyadic grid size `N` with
`2^N ≥ (log (1/δ))^{2/3}`; set `κ = √(4π/3) C_F / log (1/δ)`. Then the single reconstruction
`cgoLepskiiRecon κ N F_noisy` satisfies, **for every** Sobolev smoothness `α > 0` and every
`S_H ≥ 0` bounding `∫ ‖ζ‖^{2α} |𝓕 η|²`,
`‖cgoLepskiiRecon κ N F_noisy - η‖₂ ≤ 6·2^{3/2} (√(4π/3) C_F + 2^α S_H) (log (1/δ))^{-2α/(2α+3)}`:
the order of the `α`-tuned `noisy_cgo_alessandrini_L2_log_stability`, without knowing `α`. -/
theorem noisy_cgo_lepskii_adaptive_log_stability {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0)
    {M : ℝ} (hM : 0 ≤ M) {η : LInfR3 X} (hη : ‖η‖ ≤ M)
    {L c : ℝ} (hRL : 2 * R < L) (hc : 0 < c) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_le : δ ≤ alessandriniThreshold L k M c R) (N : ℕ)
    (hN : (Real.log (1 / δ)) ^ ((2 : ℝ) / 3) ≤ 2 ^ N)
    {T_tilde : R3 → ℂ} (hT_meas : AEStronglyMeasurable T_tilde volume)
    (hnoise : ∀ ζ ∈ Metric.closedBall (0 : R3) (2 ^ N),
      ‖T_tilde ((2 * Real.pi) • ζ) -
        cgoScatteringTransformTrunc (alessandriniTruncOrder δ) hX hR hXsub k η
          ((2 * Real.pi) • ζ) (alessandriniSchedule c R δ) hRL‖ ≤
        δ * Real.exp (c * R * alessandriniSchedule c R δ)) :
    let C_F := 2 * (k ^ 2)⁻¹ + 2 * c * R * L ^ 4 * k ^ 2 * M ^ 2 / Real.pi
    let F_noisy : R3 → ℂ := fun ζ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
    let η_L2 : L2R 3 := (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)
    ∀ α S_H : ℝ, 0 < α → 0 ≤ S_H →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ‖cgoLepskiiRecon (Real.sqrt (4 * Real.pi / 3) * C_F * (Real.log (1 / δ))⁻¹) N F_noisy -
          η_L2‖ ≤
        6 * 2 ^ ((3 : ℝ) / 2) * (Real.sqrt (4 * Real.pi / 3) * C_F + 2 ^ α * S_H) *
          (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3))) := by
  intro C_F F_noisy η_L2 α S_H hα hSH hsob_int hsob_le
  have hL : 0 < L := by linarith
  have hlog_ge2 : 2 ≤ Real.log (1 / δ) := by
    have h1 := alessandriniThreshold_le_exp_neg_two (L := L) (k := k) (M := M) (c := c) (R := R)
      hL hM hc hR
    have h2 := Real.log_le_log hδ0 (hδ_le.trans h1)
    rw [Real.log_exp] at h2
    rw [one_div, Real.log_inv]
    linarith
  have hlog_pos : 0 < Real.log (1 / δ) := by linarith
  set ε₀ : ℝ := (Real.log (1 / δ))⁻¹ with hε₀_def
  have hε₀ : 0 < ε₀ := inv_pos.mpr hlog_pos
  have hε₀1 : ε₀ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set A : ℝ := Real.sqrt (4 * Real.pi / 3) * C_F with hA_def
  have hC_F_nn : 0 ≤ C_F := by positivity
  have hA : 0 ≤ A := by positivity
  have hF_meas : AEStronglyMeasurable F_noisy volume :=
    aestronglyMeasurable_const.mul
      (hT_meas.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul (volume : Measure R3) (by positivity)))
  have hF_big : ∀ ζ ∈ Metric.closedBall (0 : R3) (2 ^ N),
      ‖F_noisy ζ - 𝓕 (contrastExt X η) ζ‖ ≤ C_F * ε₀ := by
    intro ζ hζ
    have h1 := (noisy_cgo_alessandrini_fourier_stability hX hR hXsub hk hM hη
      ((2 * Real.pi) • ζ) hRL hc hδ0 hδ_le (hnoise ζ hζ)).1
    have hcancel : (2 * Real.pi)⁻¹ • (2 * Real.pi) • ζ = ζ := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    simpa only [hcancel] using h1
  have herr : ∀ j ≤ N, ‖bandRecon ((2 : ℝ) ^ j) F_noisy - η_L2‖ ≤
      S_H / ((2 : ℝ) ^ j) ^ α + A * ε₀ * ((2 : ℝ) ^ j) ^ ((3 : ℝ) / 2) := by
    intro j hj
    have hρ : (0 : ℝ) < 2 ^ j := by positivity
    have hρN : (2 : ℝ) ^ j ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hj
    have hε : 0 ≤ C_F * ε₀ := by positivity
    have hF_err : ∀ ζ ∈ Metric.closedBall (0 : R3) ((2 : ℝ) ^ j),
        ‖F_noisy ζ - 𝓕 (contrastExt X η) ζ‖ ≤ C_F * ε₀ :=
      fun ζ hζ => hF_big ζ (Metric.closedBall_subset_closedBall hρN hζ)
    let hmem := memLp_indicator_closedBall_of_sub_bound hX hR hXsub η hρ hε hF_meas hF_err
    rw [bandRecon_eq hmem]
    let hball := isClosed_closedBall (x := (0 : R3)) (ε := (2 : ℝ) ^ j) |>.measurableSet
    let Pη : L2R 3 := spectralProj (Metric.closedBall (0 : R3) ((2 : ℝ) ^ j)) hball η_L2
    have hsplit : cgoBandlimitedRecon ((2 : ℝ) ^ j) F_noisy hmem - η_L2 =
        (cgoBandlimitedRecon ((2 : ℝ) ^ j) F_noisy hmem - Pη) - (η_L2 - Pη) := by abel
    rw [hsplit]
    have hband := norm_cgoBandlimitedRecon_sub_spectralProj_le hX hR hXsub η hρ hε hF_meas
      hF_err
    have htail := norm_sub_spectralProj_closedBall_le_of_sobolev hX hR hXsub η hα hSH hρ
      hsob_int hsob_le
    calc ‖(cgoBandlimitedRecon ((2 : ℝ) ^ j) F_noisy hmem - Pη) - (η_L2 - Pη)‖
        ≤ ‖cgoBandlimitedRecon ((2 : ℝ) ^ j) F_noisy hmem - Pη‖ + ‖η_L2 - Pη‖ :=
          norm_sub_le _ _
      _ ≤ Real.sqrt (4 * Real.pi / 3) * (C_F * ε₀) * ((2 : ℝ) ^ j) ^ ((3 : ℝ) / 2) +
            S_H / ((2 : ℝ) ^ j) ^ α := add_le_add hband htail
      _ = S_H / ((2 : ℝ) ^ j) ^ α + A * ε₀ * ((2 : ℝ) ^ j) ^ ((3 : ℝ) / 2) := by ring
  have hN' : ε₀ ^ (-(1 / ((3 : ℝ) / 2))) ≤ 2 ^ N := by
    have : ε₀ ^ (-(1 / ((3 : ℝ) / 2))) = (Real.log (1 / δ)) ^ ((2 : ℝ) / 3) := by
      rw [hε₀_def, Real.inv_rpow hlog_pos.le, ← Real.rpow_neg hlog_pos.le, neg_neg]
      norm_num
    rw [this]; exact hN
  have hrate := lepskii_dyadic_rate (fun j => bandRecon ((2 : ℝ) ^ j) F_noisy) η_L2 N hA hSH hα
    (by norm_num : (0 : ℝ) < 3 / 2) hε₀ hε₀1 hN' herr
  have hexp : ε₀ ^ (α / (α + 3 / 2)) = (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3))) := by
    rw [hε₀_def, Real.inv_rpow hlog_pos.le, ← Real.rpow_neg hlog_pos.le]
    congr 1
    field_simp
  rw [hexp] at hrate
  exact hrate

end AdaptiveCGO

/-! ### Section 3: Morozov discrepancy principle -/

section Morozov

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- **Discrepancy principle error bound.** If the forward map is `Λ`-Lipschitz stable on `K`,
`‖y - Φ x†‖ ≤ δ` and the candidate satisfies the discrepancy test `‖Φ x̂ - y‖ ≤ τ δ`, then
`‖x̂ - x†‖ ≤ Λ (τ + 1) δ`. -/
theorem discrepancy_error_le {Φ : E → F} {K : Set E} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hstab : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ Λ * ‖Φ a - Φ b‖) {xt xh : E} (ht : xt ∈ K)
    (hh : xh ∈ K) {y : F} {δ τ : ℝ} (hy : ‖y - Φ xt‖ ≤ δ) (hres : ‖Φ xh - y‖ ≤ τ * δ) :
    ‖xh - xt‖ ≤ Λ * (τ + 1) * δ := by
  have h1 : ‖Φ xh - Φ xt‖ ≤ τ * δ + δ := by
    have : Φ xh - Φ xt = (Φ xh - y) + (y - Φ xt) := by abel
    rw [this]; exact (norm_add_le _ _).trans (add_le_add hres hy)
  calc ‖xh - xt‖ ≤ Λ * ‖Φ xh - Φ xt‖ := hstab xh hh xt ht
    _ ≤ Λ * (τ * δ + δ) := by gcongr
    _ = Λ * (τ + 1) * δ := by ring

/-- Morozov discrepancy index: the first `N` whose residual is at most `τ δ`. -/
def morozovIndex (r : ℕ → ℝ) (τ δ : ℝ) : ℕ := sInf {N : ℕ | r N ≤ τ * δ}

/-- The Morozov index passes the test, precedes every passing index, and is the first one. -/
theorem morozovIndex_spec {r : ℕ → ℝ} {τ δ : ℝ} {N : ℕ} (hN : r N ≤ τ * δ) :
    r (morozovIndex r τ δ) ≤ τ * δ ∧ morozovIndex r τ δ ≤ N ∧
      ∀ M < morozovIndex r τ δ, τ * δ < r M :=
  ⟨Nat.sInf_mem (s := {N : ℕ | r N ≤ τ * δ}) ⟨N, hN⟩, Nat.sInf_le hN,
    fun _ hM => not_le.mp (Nat.notMem_of_lt_sInf hM)⟩

end Morozov

section Neumann

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Born / Neumann-series iterate `x_N = ∑_{n<N} Kⁿ y` for `x - K x = y`. -/
def bornIterate (K : E →L[𝕜] E) (y : E) (N : ℕ) : E :=
  ∑ n ∈ Finset.range N, (K ^ n) y

/-- Data residual of the `N`-th Born iterate. -/
def bornResidual (K : E →L[𝕜] E) (y : E) (N : ℕ) : ℝ :=
  ‖bornIterate K y N - K (bornIterate K y N) - y‖

/-- The residual of the `N`-th Born iterate is exactly `-Kᴺ y`. -/
theorem bornIterate_residual_eq (K : E →L[𝕜] E) (y : E) (N : ℕ) :
    bornIterate K y N - K (bornIterate K y N) - y = -((K ^ N) y) := by
  induction N with
  | zero => simp [bornIterate]
  | succ N ih =>
    have hs : bornIterate K y (N + 1) = bornIterate K y N + (K ^ N) y := by
      simp [bornIterate, Finset.sum_range_succ]
    rw [hs, map_add, pow_succ', mul_apply_eq_comp]
    have : bornIterate K y N + (K ^ N) y - (K (bornIterate K y N) + K ((K ^ N) y)) - y =
        (bornIterate K y N - K (bornIterate K y N) - y) + (K ^ N) y - K ((K ^ N) y) := by abel
    rw [this, ih]; abel

/-- `‖Kᴺ y‖ ≤ qᴺ ‖y‖` when `‖K‖ ≤ q`. -/
theorem norm_pow_apply_le (K : E →L[𝕜] E) {q : ℝ} (hK : ‖K‖ ≤ q) (y : E) (N : ℕ) :
    ‖(K ^ N) y‖ ≤ q ^ N * ‖y‖ := by
  have hq : 0 ≤ q := (norm_nonneg _).trans hK
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', mul_apply_eq_comp]
    calc ‖K ((K ^ N) y)‖ ≤ ‖K‖ * ‖(K ^ N) y‖ := K.le_opNorm _
      _ ≤ q * (q ^ N * ‖y‖) := by gcongr
      _ = q ^ (N + 1) * ‖y‖ := by ring

/-- The Born residual decays geometrically: `bornResidual K y N ≤ qᴺ ‖y‖`. -/
theorem bornResidual_le (K : E →L[𝕜] E) {q : ℝ} (hK : ‖K‖ ≤ q) (y : E) (N : ℕ) :
    bornResidual K y N ≤ q ^ N * ‖y‖ := by
  rw [bornResidual, bornIterate_residual_eq, norm_neg]; exact norm_pow_apply_le K hK y N

/-- Stability of `I - K` for `‖K‖ ≤ q < 1`: `‖x‖ ≤ ‖x - K x‖ / (1 - q)`. -/
theorem norm_le_of_sub_contraction (K : E →L[𝕜] E) {q : ℝ} (hK : ‖K‖ ≤ q) (hq1 : q < 1)
    (x : E) : ‖x‖ ≤ ‖x - K x‖ / (1 - q) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : ‖x‖ ≤ ‖x - K x‖ + ‖K x‖ := by
    have : x = (x - K x) + K x := by abel
    conv_lhs => rw [this]
    exact norm_add_le _ _
  have h2 : ‖K x‖ ≤ q * ‖x‖ := (K.le_opNorm x).trans (by gcongr)
  nlinarith

/-- For `τ δ > 0` the discrepancy test is eventually passed by the Born iterates. -/
theorem exists_bornResidual_le {K : E →L[𝕜] E} {q : ℝ} (hK : ‖K‖ ≤ q) (hq1 : q < 1)
    (y : E) {τ δ : ℝ} (hτδ : 0 < τ * δ) : ∃ N, bornResidual K y N ≤ τ * δ := by
  have hq0 : 0 ≤ q := (norm_nonneg _).trans hK
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < τ * δ / (‖y‖ + 1) by positivity) hq1
  refine ⟨N, (bornResidual_le K hK y N).trans ?_⟩
  have hy1 : 0 < ‖y‖ + 1 := by positivity
  rw [lt_div_iff₀ hy1] at hN
  nlinarith [pow_nonneg hq0 N, norm_nonneg y]

/-- **Morozov discrepancy stopping of the Born series (sub-Born `O(δ)` without knowing `q`).** -/
theorem morozov_bornSeries_linear_rate (K : E →L[𝕜] E) {q : ℝ}
    (hK : ‖K‖ ≤ q) (hq1 : q < 1) {xt y : E} {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    (hy : ‖y - (xt - K xt)‖ ≤ δ) :
    let N_D := morozovIndex (bornResidual K y) τ δ
    bornResidual K y N_D ≤ τ * δ ∧
      (∀ N, q ^ N * ‖y‖ ≤ τ * δ → N_D ≤ N) ∧
      ‖bornIterate K y N_D - xt‖ ≤ (τ + 1) * δ / (1 - q) := by
  intro N_D
  obtain ⟨N₀, hN₀⟩ := exists_bornResidual_le hK hq1 y (mul_pos hτ hδ)
  have hspec := morozovIndex_spec hN₀
  refine ⟨hspec.1, fun N hN => (morozovIndex_spec ((bornResidual_le K hK y N).trans hN)).2.1, ?_⟩
  set x := bornIterate K y N_D
  have hlin : (x - xt) - K (x - xt) = (x - K x - y) + (y - (xt - K xt)) := by
    rw [map_sub]; abel
  have h1 : ‖(x - xt) - K (x - xt)‖ ≤ τ * δ + δ := by
    rw [hlin]; exact (norm_add_le _ _).trans (add_le_add hspec.1 hy)
  calc ‖x - xt‖ ≤ ‖(x - xt) - K (x - xt)‖ / (1 - q) := norm_le_of_sub_contraction K hK hq1 _
    _ ≤ (τ * δ + δ) / (1 - q) := by gcongr
    _ = (τ + 1) * δ / (1 - q) := by ring

/-- **Order optimality of `O(δ)`:** any reconstruction map has worst-case error at least
`δ / (2 (1 + q))` on two states whose data agree to within `δ`. -/
theorem bornSeries_linear_rate_lower_bound (K : E →L[𝕜] E) {q : ℝ} (hK : ‖K‖ ≤ q)
    {δ : ℝ} (hδ : 0 < δ) {v : E} (hv : v ≠ 0) (x₀ : E) (ℛ : E → E) :
    let x₁ := x₀ + ((δ / ((1 + q) * ‖v‖) : ℝ) : 𝕜) • v
    ‖(x₁ - K x₁) - (x₀ - K x₀)‖ ≤ δ ∧
      δ / (2 * (1 + q)) ≤ max ‖ℛ (x₀ - K x₀) - x₀‖ ‖ℛ (x₀ - K x₀) - x₁‖ := by
  intro x₁
  have hq : 0 ≤ q := (norm_nonneg _).trans hK
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set c : ℝ := δ / ((1 + q) * ‖v‖)
  have hc : 0 ≤ c := by positivity
  have hd : x₁ - x₀ = ((c : ℝ) : 𝕜) • v := by simp [x₁, c]
  have hnd : ‖x₁ - x₀‖ = δ / (1 + q) := by
    rw [hd, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc]
    simp only [c]; field_simp
  refine ⟨?_, ?_⟩
  · have hlin : (x₁ - K x₁) - (x₀ - K x₀) = (x₁ - x₀) - K (x₁ - x₀) := by rw [map_sub]; abel
    rw [hlin]
    calc ‖(x₁ - x₀) - K (x₁ - x₀)‖ ≤ ‖x₁ - x₀‖ + ‖K (x₁ - x₀)‖ := norm_sub_le _ _
      _ ≤ ‖x₁ - x₀‖ + q * ‖x₁ - x₀‖ := by
          gcongr; exact (K.le_opNorm _).trans (by gcongr)
      _ = δ := by rw [hnd]; field_simp
  · have hlc := leCam_two_point_minimax_lower_bound (fun x : E => x - K x) x₀ x₁ ℛ
    have : δ / (2 * (1 + q)) = (1 / 2) * ‖x₁ - x₀‖ := by rw [hnd]; field_simp
    rw [this]; exact hlc

end Neumann

/-! ### Section 4: 3D Helmholtz and first-Born instances; order optimality -/

section Instances

/-- **Morozov-stopped Born series for the 3D Helmholtz Lippmann–Schwinger equation.**
In the sub-Born regime `k² √(R / 2π) ‖η‖ ≤ q < 1`, the total field `u` with
`u - V_k(η) u = u_inc` is recovered from noisy illumination `‖y - u_inc‖ ≤ δ` by the Born
series stopped at the first index whose residual is `≤ τ δ`; the rule does not use `q`. -/
theorem helmholtz3D_morozov_bornSeries (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) {q : ℝ}
    (hsub : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ ≤ q) (hq1 : q < 1)
    {u u_inc y : LInfR3 X} (hLS : u - helmholtzVolumeOp k hX hR hXsub η u = u_inc)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hy : ‖y - u_inc‖ ≤ δ) :
    let V := helmholtzVolumeOp k hX hR hXsub η
    let N_D := morozovIndex (bornResidual V y) τ δ
    bornResidual V y N_D ≤ τ * δ ∧ (∀ N, q ^ N * ‖y‖ ≤ τ * δ → N_D ≤ N) ∧
      ‖bornIterate V y N_D - u‖ ≤ (τ + 1) * δ / (1 - q) := by
  intro V N_D
  exact morozov_bornSeries_linear_rate V ((norm_helmholtzVolumeOp_le k hX hR hXsub η).trans hsub)
    hq1 hδ hτ (by rw [hLS]; exact hy)

/-- **Two-sided `Θ(δ)` for the 3D Helmholtz Lippmann–Schwinger problem.** The Morozov-stopped
Born series has error `≤ (τ + 1) δ / (1 - q)`, and every reconstruction map `ℛ` (linear or
not) has worst-case error `≥ δ / (2 (1 + q))` on two total fields whose data differ by `≤ δ`. -/
theorem helmholtz3D_morozov_order_optimal (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) {q : ℝ}
    (hsub : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ ≤ q) (hq1 : q < 1)
    {u u_inc y : LInfR3 X} (hLS : u - helmholtzVolumeOp k hX hR hXsub η u = u_inc)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hy : ‖y - u_inc‖ ≤ δ)
    {w : LInfR3 X} (hw : w ≠ 0) (ℛ : LInfR3 X → LInfR3 X) :
    let V := helmholtzVolumeOp k hX hR hXsub η
    let u₁ := u + ((δ / ((1 + q) * ‖w‖) : ℝ) : ℂ) • w
    ‖bornIterate V y (morozovIndex (bornResidual V y) τ δ) - u‖ ≤ (τ + 1) * δ / (1 - q) ∧
      ‖(u₁ - V u₁) - (u - V u)‖ ≤ δ ∧
      δ / (2 * (1 + q)) ≤ max ‖ℛ (u - V u) - u‖ ‖ℛ (u - V u) - u₁‖ := by
  intro V u₁
  have hV : ‖V‖ ≤ q := (norm_helmholtzVolumeOp_le k hX hR hXsub η).trans hsub
  exact ⟨(helmholtz3D_morozov_bornSeries k hX hR hXsub η hsub hq1 hLS hδ hτ hy).2.2,
    bornSeries_linear_rate_lower_bound V hV hδ hw u ℛ⟩

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Morozov discrepancy for first-Born (linearized) inversion.** If the first-Born operator
`K₁` has a bounded left inverse `K` (`‖K‖ ≤ κ`) and `‖ϕ - K₁ η‖ ≤ δ`, then every contrast `η'`
passing the discrepancy test `‖K₁ η' - ϕ‖ ≤ τ δ` satisfies `‖η' - η‖ ≤ κ (τ + 1) δ`, and the
preconditioned reconstruction `K ϕ` passes the test at `τ = ‖K₁‖ κ + 1`. -/
theorem firstBorn_morozov_linear_rate (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x) {κ : ℝ} (hK : ‖K‖ ≤ κ) {η : E} {ϕ : F}
    {δ τ : ℝ} (hnoise : ‖ϕ - S.firstBorn η‖ ≤ δ) :
    (∀ η' : E, ‖S.firstBorn η' - ϕ‖ ≤ τ * δ → ‖η' - η‖ ≤ κ * (τ + 1) * δ) ∧
      ‖S.firstBorn (K ϕ) - ϕ‖ ≤ (‖S.firstBorn‖ * κ + 1) * δ := by
  have hκ : 0 ≤ κ := (norm_nonneg _).trans hK
  have hstab : ∀ a ∈ (Set.univ : Set E), ∀ b ∈ (Set.univ : Set E),
      ‖a - b‖ ≤ κ * ‖S.firstBorn a - S.firstBorn b‖ := by
    intro a _ b _
    calc ‖a - b‖ = ‖K (S.firstBorn (a - b))‖ := by rw [hleft]
      _ ≤ ‖K‖ * ‖S.firstBorn (a - b)‖ := K.le_opNorm _
      _ ≤ κ * ‖S.firstBorn a - S.firstBorn b‖ := by rw [map_sub]; gcongr
  refine ⟨fun η' hres => ?_, ?_⟩
  · have hy : ‖ϕ - S.firstBorn η‖ ≤ δ := hnoise
    exact discrepancy_error_le hκ hstab (Set.mem_univ η) (Set.mem_univ η') hy hres
  · have heq : S.firstBorn (K ϕ) - ϕ =
        S.firstBorn (K (ϕ - S.firstBorn η)) - (ϕ - S.firstBorn η) := by
      rw [map_sub K, hleft, map_sub, sub_sub_sub_cancel_right]
    rw [heq]
    calc ‖S.firstBorn (K (ϕ - S.firstBorn η)) - (ϕ - S.firstBorn η)‖
        ≤ ‖S.firstBorn (K (ϕ - S.firstBorn η))‖ + ‖ϕ - S.firstBorn η‖ := norm_sub_le _ _
      _ ≤ ‖S.firstBorn‖ * (‖K‖ * ‖ϕ - S.firstBorn η‖) + ‖ϕ - S.firstBorn η‖ := by
          gcongr
          exact (S.firstBorn.le_opNorm _).trans (by gcongr; exact K.le_opNorm _)
      _ ≤ ‖S.firstBorn‖ * (κ * δ) + δ := by gcongr
      _ = (‖S.firstBorn‖ * κ + 1) * δ := by ring

end Instances

end MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D
