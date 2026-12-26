/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticC4Bridge3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateNoSq3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticEmbedLp3D

/-!
# Unbounded magnetic stability, row c4 without `HabA2Sq`

`curlPairInput_of_rate_a2`: as `curlPairInput_of_rate`, but from A1's `habStep2Bound_rate_a2`
(the q-data re-routed through `a2Rep`), so the named input `HabA2SqIn` is gone. The extra
hypothesis `‖Aⱼ‖_{L^{2r}} ≤ Mc` comes from the embedding `W^{s,3} ⊂ L^{2r}`
(`eLpNorm_le_slobNorm_of_lt`) with `3/(2 − t') < r < (3 + 3s)/2`, `t' = min(t, s)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticC4BridgeNoSq3D

open MeasureTheory Metric Set
open scoped ENNReal FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAMoment3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAClassFacts3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticC4Rep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticC4Norms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticC4Bridge3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateNoSq3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Block3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- An exponent `r` with `3/2 < r < 3`, `t' < 2 − 3/r` and `3 ≤ 2r < 3 + 3s`. -/
theorem exists_r {s t' : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) (ht' : 0 < t') (hts : t' ≤ s) :
    ∃ r : ℝ, 3 / 2 < r ∧ r < 3 ∧ t' < 2 - 3 / r ∧ 3 ≤ 2 * r ∧ 2 * r < 3 + 3 * s := by
  have h2t : 0 < 2 - t' := by linarith
  obtain ⟨a, rfl⟩ : ∃ a, a = 3 / (2 - t') := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (3 + 3 * s) / 2 := ⟨_, rfl⟩
  have ha : 3 / 2 < 3 / (2 - t') := by
    rw [lt_div_iff₀ h2t]; nlinarith
  have hab : 3 / (2 - t') < b := by
    rw [hb, div_lt_div_iff₀ h2t (by norm_num)]; nlinarith
  have hb3 : b < 3 := by rw [hb]; linarith
  set a := 3 / (2 - t')
  refine ⟨(a + b) / 2, by linarith, by linarith, ?_, by linarith, by rw [hb] at hab ⊢; linarith⟩
  have hr0 : 0 < (a + b) / 2 := by linarith
  have : a < (a + b) / 2 := by linarith
  -- 3/r < 2 − t' ⟺ 3/(2 − t') < r
  rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hr0]
  have := (div_lt_iff₀ h2t).1 this
  nlinarith

/-- **Row c4 without `HabA2Sq`**: the curl half of Theorem A's inputs from A1's
`habStep2Bound_rate_a2`; the one named input left is A2's `HabA2RateIn`. -/
theorem curlPairInput_of_rate_a2 {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0)
    {ψ : R3 → ℂ} (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1) (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
    (hψb : ∀ x, ‖ψ x‖ ≤ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ t M : ℝ, 0 < t → t < 1 →
      HabA2RateIn s t ε₀ M θ ψ →
      ∃ γ₁ N0 N1 c1 s₁ C1 C2 K B T₀ : ℝ, 0 < γ₁ ∧ γ₁ ≤ 1 ∧ 0 ≤ N0 ∧ 0 < N1 ∧ 0 < c1 ∧
        0 < s₁ ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ K ∧ 0 ≤ B ∧ 1 ≤ T₀ ∧
        ∀ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ →
        ∀ δ : ℝ, 0 < δ → δ ≤ Real.exp (-(T₀ / (1 / 8))) → MagDataErrLe P₁ P₂ δ →
          CurlPairInput N0 N1 c1 s₁ C1 C2 K B P₁ P₂ (((1 / 8) * Real.log (1 / δ)) ^ γ₁) := by
  obtain ⟨ε₀, hε₀, hR⟩ := habStep2Bound_rate_a2 hs hs1.le (show (3 / 4 : ℝ) < 1 by norm_num) hθ hθs
  refine ⟨ε₀, hε₀, fun t M ht ht1 hA2 => ?_⟩
  obtain ⟨C, cA, Ta, n, hC, hcA, hTa, hA⟩ := hA2
  have hs0 : 0 < s := by linarith
  have ht' : 0 < min t s := lt_min ht hs0
  have ht'1 : min t s < 1 := lt_of_le_of_lt (min_le_left _ _) ht1
  obtain ⟨Mn, hMn0, hMn⟩ := habRateNorms_rep (ε₀ := ε₀) (M := M) hs0 ht
  obtain ⟨r, hr, hr3, htr, h2r3, h2rs⟩ := exists_r hs hs1 ht' (min_le_right t s)
  obtain ⟨CE, hCE, hEmb⟩ := UnboundedMagneticEmbedLp3D.eLpNorm_le_slobNorm_of_lt hs0 hs1 h2r3 h2rs
  set ME := (CE * ENNReal.ofReal ε₀).toReal
  have hME : CE * ENNReal.ofReal ε₀ ≤ ENNReal.ofReal ME := by
    rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top hCE ENNReal.ofReal_ne_top)]
  have hMc : 0 ≤ Mn + ME := by positivity
  obtain ⟨C₁, C₂, c₀, c₁, Tr, hC₁, hC₂, hc₀, hc₁, hTr, hRt⟩ := hR ht' ht'1 hr hr3 htr hMc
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
  have hAr : ∀ {P : MagPot}, HabMagClass ε₀ s t M P → (∀ j, Measurable (P.A j)) → ∀ j,
      eLpNorm (fun x => (P.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤
        ENNReal.ofReal (Mn + ME) := fun hP hm j =>
    ((hEmb _ (Complex.measurable_ofReal.comp (hm j))).trans (by gcongr; exact slobA_le hP j)).trans
      (hME.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hMn0)))
  have r₁ := habMagClass_repPot h₁
  have r₂ := habMagClass_repPot h₂
  obtain ⟨f₁c, f₁s, f₁g0, f₁g, f₁m, f₁d, f₁v0, f₁v⟩ := rateFacts_rep h₁
  obtain ⟨f₂c, f₂s, f₂g0, f₂g, f₂m, f₂d, f₂v0, f₂v⟩ := rateFacts_rep h₂
  obtain ⟨SA, M', K', mA, hSA, hM', hK', hX, hmA, hmAle, hblock⟩ :=
    hA (repPot P₁) (repPot P₂) r₁ r₂ (repFacts_rep h₁) (repFacts_rep h₂) T hTa' ρ (T ^ lam) hρ1
      hρT hL1
  obtain ⟨η, β, hHB, hη, hβ⟩ := hRt f₁c f₂c f₁s f₂s f₁g0 f₁g f₂g0 f₂g hψ1 hψ0 hψb f₁m f₂m
    (rq := 3 / 4) (Rq := 9 / 10) f₁d f₂d (by norm_num) (by norm_num) f₁v0 f₁v f₂v0 f₂v
    (habRateNorms_mono (hMn h₁ h₂) (le_add_of_nonneg_right ENNReal.toReal_nonneg))
    (repPot_g0_measurable P₁) (repPot_g_measurable P₁) (repPot_g0_measurable P₂)
    (repPot_g_measurable P₂) (hAr r₁ f₁m) (hAr r₂ f₂m)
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

end MathlibExt.Analysis.Scattering.UnboundedMagneticC4BridgeNoSq3D
