/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticC4Norms3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D

/-!
# Unbounded magnetic stability, row c4: the curl half of Theorem A's inputs from A1's rate

`curlPairInput_of_rate`: for Haberman's class, every pair with data error `δ` satisfies
`CurlPairInput` (all four fields) at `T' = ((1/8) log(1/δ))^γ₁`, from A1's `habStep2Bound_rate`
applied to the measurable representatives (`repPot`, steps 2-3) at `t' = min(t, s)`, given two
NAMED inputs:

* `HabA2RateIn` (A2): the block input `HabA2Block` at every radius `ρ` and Chebyshev level `L`, with
  `SA + M + K ≤ C (1+ρ)ⁿ (1+L)ⁿ` and bad mass `≤ C (T^{-cA} + L^{-2})`;
* `HabA2SqIn` (A1, to be removed by the `a2Rep` re-route): `HabA2Sq` on the class.

Exponents: rate `T = (1/8) log(1/δ)` (so `δ = e^{-8T}`), `L = T^{c₀/(4(n+1))}`, `γ₁ = min(1, 2c₀)`,
`N₀ = 2n`, `N₁ = 1` (so `(T'^{a})^{2N₁} T'^{-1/2} = T'^{-1/4}`), `c1 = min(cA, 2λ, c₁)/γ₁`,
radius `ρ = T'^{habB}`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticC4Bridge3D

open MeasureTheory Metric Set
open scoped ENNReal FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAMoment3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAClassFacts3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticC4Rep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticC4Norms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Rate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Block3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The pointwise facts of a representative (measurable `A`, `A = 0` off `1/2`, `q`-data `= 0`
off `3/4`). -/
def RepFacts (P : MagPot) : Prop :=
  (∀ j, Measurable (P.A j)) ∧ (∀ j x, 1 / 2 < ‖x‖ → P.A j x = 0) ∧
    (∀ x, 3 / 4 < ‖x‖ → P.g0 x = 0) ∧ ∀ j x, 3 / 4 < ‖x‖ → P.g j x = 0

/-- **Named input (A2)**: the block input at every radius `ρ ∈ [1, T]` and level `L ≥ 1`. -/
def HabA2RateIn (s t ε₀ M : ℝ) (θ : 𝓢(R3, ℂ)) (ψ : R3 → ℂ) : Prop :=
  ∃ C cA T₀ : ℝ, ∃ n : ℕ, 0 ≤ C ∧ 0 < cA ∧ 1 ≤ T₀ ∧
    ∀ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ → RepFacts P₁ →
      RepFacts P₂ → ∀ T : ℝ, T₀ ≤ T → ∀ ρ L : ℝ, 1 ≤ ρ → ρ ≤ T → 1 ≤ L →
        ∃ (SA M' K : ℝ) (mA : ℝ≥0∞), 0 ≤ SA ∧ 0 ≤ M' ∧ 0 ≤ K ∧
          SA + M' + K ≤ C * (1 + ρ) ^ n * (1 + L) ^ n ∧ mA ≠ ⊤ ∧
          mA.toReal ≤ C * (T ^ (-cA) + L ^ (-(2 : ℝ))) ∧
          HabA2Block P₁ P₂ θ ψ (100 * T) T ρ SA M' K (9 / 10) mA

/-- Statement pin: A2's block is taken at radius `9/10` (at `1` it is empty). -/
theorem HabA2RateIn_radius (s t ε₀ M : ℝ) (θ : 𝓢(R3, ℂ)) (ψ : R3 → ℂ) :
    HabA2RateIn s t ε₀ M θ ψ ↔
  ∃ C cA T₀ : ℝ, ∃ n : ℕ, 0 ≤ C ∧ 0 < cA ∧ 1 ≤ T₀ ∧
    ∀ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ → RepFacts P₁ →
      RepFacts P₂ → ∀ T : ℝ, T₀ ≤ T → ∀ ρ L : ℝ, 1 ≤ ρ → ρ ≤ T → 1 ≤ L →
        ∃ (SA M' K : ℝ) (mA : ℝ≥0∞), 0 ≤ SA ∧ 0 ≤ M' ∧ 0 ≤ K ∧
          SA + M' + K ≤ C * (1 + ρ) ^ n * (1 + L) ^ n ∧ mA ≠ ⊤ ∧
          mA.toReal ≤ C * (T ^ (-cA) + L ^ (-(2 : ℝ))) ∧
          HabA2Block P₁ P₂ θ ψ (100 * T) T ρ SA M' K (9 / 10) mA := Iff.rfl

/-- **Named input (A1, to be removed via `a2Rep`)**: `HabA2Sq` on the class, at `t' = min(t, s)`. -/
def HabA2SqIn (s t ε₀ M : ℝ) : Prop :=
  ∃ Mq : ℝ, ∀ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ →
    RepFacts P₁ → RepFacts P₂ → HabA2Sq (min t s) Mq P₁ P₂

theorem repFacts_rep {ε₀ s t M : ℝ} {P : MagPot} (hP : HabMagClass ε₀ s t M P) :
    RepFacts (repPot P) :=
  ⟨repPot_A_measurable P, fun j x hx => repPot_A_zero P j hx, fun x hx => repPot_g0_zero P hx,
    fun j x hx => repPot_g_zero P j hx⟩

theorem habStep2Bound_mono {Hh : Fin 3 → R3 → ℂ} {ρ η β η' β' : ℝ}
    (h : HabStep2Bound Hh ρ η β) (hη : η ≤ η') (hβ : β ≤ β') : HabStep2Bound Hh ρ η' β' := by
  obtain ⟨Bad, hm, hB, hJ⟩ := h
  exact ⟨Bad, hm, hB.trans (ENNReal.ofReal_le_ofReal hβ), fun r hr U hU => (hJ r hr U hU).trans hη⟩

theorem habRateNorms_mono {s t Mc Mc' : ℝ} {P₁ P₂ : MagPot} (h : HabRateNorms s t Mc P₁ P₂)
    (hM : Mc ≤ Mc') : HabRateNorms s t Mc' P₁ P₂ := by
  have e := ENNReal.ofReal_le_ofReal hM
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  exact ⟨fun j => (a1 j).trans e, fun j => (a2 j).trans e, fun j => (a3 j).trans e,
    fun j => (a4 j).trans e, fun j => (a5 j).trans e, fun j => (a6 j).trans e,
    fun j => (a7 j).trans e, fun j => (a8 j).trans e, a9.trans e, a10.trans e, a11.trans e,
    fun j => (a12 j).trans e⟩

theorem habA2Sq_mono {t Mc Mc' : ℝ} {P₁ P₂ : MagPot} (h : HabA2Sq t Mc P₁ P₂) (hM : Mc ≤ Mc') :
    HabA2Sq t Mc' P₁ P₂ := by
  have e := ENNReal.ofReal_le_ofReal hM
  exact ⟨h.1.trans e, h.2.1.trans e, h.2.2.trans e⟩

theorem sum_negA_slob {ε₀ s t M : ℝ} {P : MagPot} (hP : HabMagClass ε₀ s t M P) :
    ∑ j, slobNorm s (fun x => (P.negA.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ := by
  refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) hP.2.2.1
  have : (fun x => (P.negA.A j x : ℂ)) = fun x => -(P.A j x : ℂ) := by
    funext x; simp [MagPot.negA]
  rw [this, slobNorm_neg]

theorem potDiff_eq_hDiff (P₁ P₂ : MagPot) (j : Fin 3) :
    potDiff P₁ P₂ j = fun x => (hDiff P₁ P₂ j x : ℂ) := by
  rw [hDiff_ofReal]; rfl

/-! ### The exponent bookkeeping -/

/-- `C₁ (1 + X)² T^{-c₀} ≤ C₁ (1+C)² 16ⁿ ρ^{2n} T^{-c₀/2}` for `X ≤ C (1+ρ)ⁿ (1+L)ⁿ`,
`L = T^{c₀/(4(n+1))}`. -/
theorem eta_num {C₁ C c₀ T ρ X : ℝ} {n : ℕ} (hC₁ : 0 ≤ C₁) (hC : 0 ≤ C) (hc₀ : 0 < c₀)
    (hT : 1 ≤ T) (hρ : 1 ≤ ρ) (hX0 : 0 ≤ X)
    (hX : X ≤ C * (1 + ρ) ^ n * (1 + T ^ (c₀ / (4 * (n + 1)))) ^ n) :
    C₁ * (1 + X) ^ 2 * T ^ (-c₀) ≤
      C₁ * (1 + C) ^ 2 * 16 ^ n * ρ ^ (2 * n) * T ^ (-(c₀ / 2)) := by
  set L := T ^ (c₀ / (4 * (n + 1))) with hL
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ L := Real.one_le_rpow hT (by positivity)
  have hY1 : 1 ≤ (4 * ρ * L) ^ n := one_le_pow₀ (by nlinarith)
  have h1 : 1 + X ≤ (1 + C) * (4 * ρ * L) ^ n := by
    have : (1 + ρ) ^ n * (1 + L) ^ n ≤ (4 * ρ * L) ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) n
    calc 1 + X ≤ 1 + C * ((1 + ρ) ^ n * (1 + L) ^ n) := by rw [← mul_assoc]; linarith
      _ ≤ 1 + C * (4 * ρ * L) ^ n := by gcongr
      _ ≤ (1 + C) * (4 * ρ * L) ^ n := by nlinarith
  have hL2 : L ^ (2 * n) * T ^ (-c₀) ≤ T ^ (-(c₀ / 2)) := by
    rw [hL, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0]
    apply Real.rpow_le_rpow_of_exponent_le hT
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : c₀ / (4 * (n + 1)) * ((2 * n : ℕ) : ℝ) ≤ c₀ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast; nlinarith
    linarith
  calc C₁ * (1 + X) ^ 2 * T ^ (-c₀) ≤ C₁ * ((1 + C) * (4 * ρ * L) ^ n) ^ 2 * T ^ (-c₀) := by
        gcongr
    _ = C₁ * (1 + C) ^ 2 * 16 ^ n * ρ ^ (2 * n) * (L ^ (2 * n) * T ^ (-c₀)) := by
        have h16 : (16 : ℝ) ^ n = 4 ^ (2 * n) := by rw [pow_mul]; norm_num
        rw [h16]; ring
    _ ≤ _ := by gcongr

/-- `x ≤ y → T^{-y} ≤ T^{-x}` for `T ≥ 1`. -/
theorem rpow_neg_le {T x y : ℝ} (hT : 1 ≤ T) (h : x ≤ y) : T ^ (-y) ≤ T ^ (-x) :=
  Real.rpow_le_rpow_of_exponent_le hT (by linarith)

/-- The bad mass: `β ≤ (4C + C₂) T^{-min(cA, 2λ, c₁)}`. -/
theorem beta_num {C C₂ cA c₁ lam T m β : ℝ} (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂) (hT : 1 ≤ T)
    (hm : m ≤ C * (T ^ (-cA) + (T ^ lam) ^ (-(2 : ℝ)))) (hβ : β ≤ 2 * m + C₂ * T ^ (-c₁)) :
    β ≤ (4 * C + C₂) * T ^ (-(min cA (min (2 * lam) c₁))) := by
  have hT0 : 0 < T := by linarith
  set c := min cA (min (2 * lam) c₁)
  have h1 : T ^ (-cA) ≤ T ^ (-c) := rpow_neg_le hT (min_le_left _ _)
  have h2 : (T ^ lam) ^ (-(2 : ℝ)) ≤ T ^ (-c) := by
    rw [← Real.rpow_mul hT0.le, show lam * -(2 : ℝ) = -(2 * lam) by ring]
    exact rpow_neg_le hT ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : T ^ (-c₁) ≤ T ^ (-c) := rpow_neg_le hT ((min_le_right _ _).trans (min_le_right _ _))
  have hm' : m ≤ C * (2 * T ^ (-c)) := hm.trans (by gcongr; linarith)
  calc β ≤ 2 * (C * (2 * T ^ (-c))) + C₂ * T ^ (-c) := by
        have : C₂ * T ^ (-c₁) ≤ C₂ * T ^ (-c) := by gcongr
        linarith
    _ = (4 * C + C₂) * T ^ (-c) := by ring

/-- The `η` target: `ρ^{2n} T^{-c₀/2} ≤ ρ^{N₀} (T'^{a})^{2} T'^{-1/2}` at `T' = T^{γ₁}`,
`ρ = T'^b`, `N₀ = 2n`, `a = habA 1 = 1/8`, `γ₁ ≤ 2c₀`. -/
theorem eta_target {T γ₁ c₀ b K : ℝ} {n : ℕ} (hT : 1 ≤ T) (hγ : 0 < γ₁) (hγc : γ₁ ≤ 2 * c₀)
    (hK : 0 ≤ K) :
    K * ((T ^ γ₁) ^ b) ^ (2 * n) * T ^ (-(c₀ / 2)) ≤
      K * ((T ^ γ₁) ^ b) ^ (2 * (n : ℝ)) * ((T ^ γ₁) ^ habA 1) ^ (2 * (1 : ℝ)) *
        (T ^ γ₁) ^ (-(1 / 2 : ℝ)) := by
  have hT0 : 0 < T := by linarith
  have e1 : ((T ^ γ₁) ^ b) ^ (2 * (n : ℝ)) = ((T ^ γ₁) ^ b) ^ (2 * n) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  have e2 : ((T ^ γ₁) ^ habA 1) ^ (2 * (1 : ℝ)) * (T ^ γ₁) ^ (-(1 / 2 : ℝ)) =
      T ^ (-(γ₁ / 4)) := by
    unfold habA
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity), ← Real.rpow_mul hT0.le]
    congr 1; ring
  rw [e1, mul_assoc (K * _), e2]
  exact mul_le_mul_of_nonneg_left (rpow_neg_le hT (by linarith)) (by positivity)

theorem exp_neg_eight_mul {δ : ℝ} (hδ : 0 < δ) :
    Real.exp (-(8 * ((1 / 8) * Real.log (1 / δ)))) = δ := by
  rw [show 8 * ((1 / 8) * Real.log (1 / δ)) = Real.log (1 / δ) by ring, one_div, Real.log_inv,
    neg_neg, Real.exp_log hδ]

/-- **Row c4: the curl half of Theorem A's inputs**, from A1's rate corollary and the named
inputs `HabA2RateIn` (A2) and `HabA2SqIn` (A1). -/
theorem curlPairInput_of_rate {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0)
    {ψ : R3 → ℂ} (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1) (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
    (hψb : ∀ x, ‖ψ x‖ ≤ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ t M : ℝ, 0 < t → t < 1 →
      HabA2RateIn s t ε₀ M θ ψ → HabA2SqIn s t ε₀ M →
      ∃ γ₁ N0 N1 c1 s₁ C1 C2 K B T₀ : ℝ, 0 < γ₁ ∧ γ₁ ≤ 1 ∧ 0 ≤ N0 ∧ 0 < N1 ∧ 0 < c1 ∧
        0 < s₁ ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ K ∧ 0 ≤ B ∧ 1 ≤ T₀ ∧
        ∀ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ →
        ∀ δ : ℝ, 0 < δ → δ ≤ Real.exp (-(T₀ / (1 / 8))) → MagDataErrLe P₁ P₂ δ →
          CurlPairInput N0 N1 c1 s₁ C1 C2 K B P₁ P₂ (((1 / 8) * Real.log (1 / δ)) ^ γ₁) := by
  obtain ⟨ε₀, hε₀, hR⟩ := habStep2Bound_rate hs hs1.le (show (3 / 4 : ℝ) < 1 by norm_num) hθ hθs
  refine ⟨ε₀, hε₀, fun t M ht ht1 hA2 hSq => ?_⟩
  obtain ⟨C, cA, Ta, n, hC, hcA, hTa, hA⟩ := hA2
  obtain ⟨Mq, hMq⟩ := hSq
  have hs0 : 0 < s := by linarith
  have ht' : 0 < min t s := lt_min ht hs0
  have ht'1 : min t s < 1 := lt_of_le_of_lt (min_le_left _ _) ht1
  obtain ⟨Mn, hMn0, hMn⟩ := habRateNorms_rep (ε₀ := ε₀) (M := M) hs0 ht
  have hMc : 0 ≤ Mn + max Mq 0 := by positivity
  obtain ⟨C₁, C₂, c₀, c₁, Tr, hC₁, hC₂, hc₀, hc₁, hTr, hRt⟩ := hR ht' ht'1 hMc
  set lam := c₀ / (4 * ((n : ℝ) + 1)) with hlam
  have hlam0 : 0 < lam := by positivity
  set γ₁ := min 1 (2 * c₀) with hγ₁
  have hγ0 : 0 < γ₁ := lt_min one_pos (by linarith)
  set cs := min cA (min (2 * lam) c₁) with hcs
  have hcs0 : 0 < cs := lt_min hcA (lt_min (by linarith) hc₁)
  obtain ⟨B, hB0, hBm⟩ := curlMoment_le (ε₀ := ε₀) (t := t) (M := M) (s := s) (s' := s / 2)
    (by linarith) (by linarith) (by linarith)
  refine ⟨γ₁, 2 * n, 1, cs / γ₁, s / 2, C₁ * (1 + C) ^ 2 * 16 ^ n, 4 * C + C₂, classK ε₀, B,
    max (max Tr Ta) 1, hγ0, min_le_left _ _, by positivity, one_pos, by positivity,
    by linarith, by positivity, by positivity, classK_nonneg ε₀, hB0, le_max_right _ _,
    fun P₁ P₂ h₁ h₂ δ hδ hδT hD => ?_⟩
  set T := (1 / 8) * Real.log (1 / δ) with hTdef
  have hT₀ : max (max Tr Ta) 1 ≤ T := by
    have := le_log_one_div hδ hδT
    rw [hTdef]; linarith
  have hT1 : 1 ≤ T := (le_max_right _ _).trans hT₀
  have hT0 : 0 < T := by linarith
  have hTr' : Tr ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT₀
  have hTa' : Ta ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT₀
  set b := habB (2 * n) 1 (cs / γ₁)
  have hb0 : 0 < b := lt_min (by positivity) (lt_min (by unfold habA; norm_num)
    (by positivity))
  have hb1 : b ≤ 1 := (min_le_left _ _).trans (by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith)
  set ρ := (T ^ γ₁) ^ b with hρdef
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow (Real.one_le_rpow hT1 hγ0.le) hb0.le
  have hρT : ρ ≤ T := by
    rw [hρdef, ← Real.rpow_mul hT0.le]
    calc T ^ (γ₁ * b) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1
          (by nlinarith [min_le_left (1 : ℝ) (2 * c₀)])
      _ = T := Real.rpow_one T
  have hL1 : 1 ≤ T ^ lam := Real.one_le_rpow hT1 hlam0.le
  have r₁ := habMagClass_repPot h₁
  have r₂ := habMagClass_repPot h₂
  obtain ⟨f₁c, f₁s, f₁g0, f₁g, f₁m, f₁d, f₁v0, f₁v⟩ := rateFacts_rep h₁
  obtain ⟨f₂c, f₂s, f₂g0, f₂g, f₂m, f₂d, f₂v0, f₂v⟩ := rateFacts_rep h₂
  obtain ⟨SA, M', K', mA, hSA, hM', hK', hX, hmA, hmAle, hblock⟩ :=
    hA (repPot P₁) (repPot P₂) r₁ r₂ (repFacts_rep h₁) (repFacts_rep h₂) T hTa' ρ (T ^ lam) hρ1
      hρT hL1
  obtain ⟨η, β, hHB, hη, hβ⟩ := hRt f₁c f₂c f₁s f₂s f₁g0 f₁g f₂g0 f₂g hψ1 hψ0 hψb f₁m f₂m
    (rq := 3 / 4) (Rq := 9 / 10) f₁d f₂d (by norm_num) (by norm_num) f₁v0 f₁v f₂v0 f₂v
    (habRateNorms_mono (hMn h₁ h₂) (le_add_of_nonneg_right (le_max_right _ _)))
    (habA2Sq_mono (hMq _ _ r₁ r₂ (repFacts_rep h₁) (repFacts_rep h₂))
      ((le_max_left _ _).trans (le_add_of_nonneg_left hMn0)))
    r₁.2.2.1 (sum_negA_slob r₂) hTr' hδ.le (exp_neg_eight_mul hδ).ge
    (magDataErrLe_congr (aeEqPot_repPot h₁) (aeEqPot_repPot h₂) hD) hSA hM' hK' hmA hblock
  have hF : (fun j => 𝓕 (fun x => (hDiff P₁ P₂ j x : ℂ))) =
      fun j => 𝓕 (potDiff (repPot P₁) (repPot P₂) j) := funext fun j => by
    rw [potDiff_eq_hDiff, fourier_hDiff_congr (aeEqPot_repPot h₁) (aeEqPot_repPot h₂) j]
  refine ⟨measurable_fourier_hDiff h₁ h₂, sum_norm_fourier_hDiff_sq_le hε₀.le h₁ h₂,
    hBm P₁ P₂ h₁ h₂, max η 0, max β 0, le_max_right _ _, le_max_right _ _, ?_, ?_, ?_⟩
  · rw [hF]; exact habStep2Bound_mono hHB (le_max_left _ _) (le_max_left _ _)
  · refine max_le ?_ (by positivity)
    have hXe : 1 + SA + M' + K' = 1 + (SA + M' + K') := by ring
    rw [hXe] at hη
    have := eta_num (n := n) hC₁ hC hc₀ hT1 hρ1 (by positivity) hX
    refine hη.trans (this.trans ?_)
    exact eta_target (n := n) (b := b) hT1 hγ0 (min_le_right _ _) (by positivity)
  · refine max_le ?_ (by positivity)
    have hβ' := beta_num hC hC₂ hT1 hmAle hβ
    have e : (T ^ γ₁) ^ (-(cs / γ₁)) = T ^ (-cs) := by
      rw [← Real.rpow_mul hT0.le]; congr 1; field_simp
    rw [e]
    calc β ≤ (4 * C + C₂) * T ^ (-cs) := hβ'
      _ ≤ (4 * C + C₂) * (T ^ (-cs) + ((T ^ γ₁) ^ habA 1) ^ (-1 : ℝ)) := by
          gcongr; exact le_add_of_nonneg_right (by positivity)

end MathlibExt.Analysis.Scattering.UnboundedMagneticC4Bridge3D
