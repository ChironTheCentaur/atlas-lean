/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQCurlSmall3D

/-!
# The curl chain at every class level `ε ≤ ε₀`

`curlPairInput_of_rate_a2`, `curlHm1_rate_a2` and `gauged_L2_small` fix the class level at A1's
`ε₀` and take A2's input `HabA2RateIn` at that level. A2's own export holds only for small levels,
so Theorem A needs them for every `ε ≤ ε₀`, with the input at `ε`: the pair is in the class at
`ε₀` by monotonicity, and A2's input is used on class-`ε` pairs only. Proofs cut from the sources
by `ms9/gen/mk_curlsmall_le.py`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticCurlSmallLe3D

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
open MathlibExt.Analysis.Scattering.UnboundedMagneticC4BridgeNoSq3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQCurlSmall3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The class is monotone in `ε₀` and `M`. -/
theorem habMagClass_mono {ε₀ ε₀' s t M M' : ℝ} {P : MagPot} (h : HabMagClass ε₀ s t M P)
    (hε : ε₀ ≤ ε₀') (hM : M ≤ M') : HabMagClass ε₀' s t M' P := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, h2, h3.trans (ENNReal.ofReal_le_ofReal hε), h4, h5, h6, h7,
    h8.trans (ENNReal.ofReal_le_ofReal hM), h9, h10⟩

/-- A2's input is monotone in the class level (fewer pairs at a smaller level). -/
theorem habA2RateIn_mono {s t ε ε' M : ℝ} {θ : 𝓢(R3, ℂ)} {ψ : R3 → ℂ}
    (h : HabA2RateIn s t ε M θ ψ) (hε : ε' ≤ ε) : HabA2RateIn s t ε' M θ ψ := by
  obtain ⟨C, cA, T₀, n, hC, hcA, hT₀, hA⟩ := h
  exact ⟨C, cA, T₀, n, hC, hcA, hT₀, fun P₁ P₂ h₁ h₂ =>
    hA P₁ P₂ (habMagClass_mono h₁ hε le_rfl) (habMagClass_mono h₂ hε le_rfl)⟩

/-- **The curl half of Theorem A's inputs at every class level `ε ≤ ε₀`.** -/
theorem curlPairInput_of_rate_a2_le {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0)
    {ψ : R3 → ℂ} (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1) (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
    (hψb : ∀ x, ‖ψ x‖ ≤ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, ε ≤ ε₀ → ∀ t M : ℝ, 0 < t → t < 1 →
      HabA2RateIn s t ε M θ ψ →
      ∃ γ₁ N0 N1 c1 s₁ C1 C2 K B T₀ : ℝ, 0 < γ₁ ∧ γ₁ ≤ 1 ∧ 0 ≤ N0 ∧ 0 < N1 ∧ 0 < c1 ∧
        0 < s₁ ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ K ∧ 0 ≤ B ∧ 1 ≤ T₀ ∧
        ∀ P₁ P₂ : MagPot, HabMagClass ε s t M P₁ → HabMagClass ε s t M P₂ →
        ∀ δ : ℝ, 0 < δ → δ ≤ Real.exp (-(T₀ / (1 / 8))) → MagDataErrLe P₁ P₂ δ →
          CurlPairInput N0 N1 c1 s₁ C1 C2 K B P₁ P₂ (((1 / 8) * Real.log (1 / δ)) ^ γ₁) := by
  obtain ⟨ε₀, hε₀, hR⟩ := habStep2Bound_rate_a2 hs hs1.le (show (3 / 4 : ℝ) < 1 by norm_num) hθ hθs
  refine ⟨ε₀, hε₀, fun ε hεε t M ht ht1 hA2 => ?_⟩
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
    fun P₁ P₂ h₁e h₂e δ hδ hδT hD => ?_⟩
  have h₁ := habMagClass_mono h₁e hεε le_rfl
  have h₂ := habMagClass_mono h₂e hεε le_rfl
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
    hA (repPot P₁) (repPot P₂) (habMagClass_repPot h₁e) (habMagClass_repPot h₂e) (repFacts_rep h₁) (repFacts_rep h₂) T hTa' ρ (T ^ lam) hρ1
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


/-- **The curl half for one pair, at every class level `ε ≤ ε₀`.** -/
theorem curlHm1_rate_a2_le {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0)
    {ψ : R3 → ℂ} (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1) (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
    (hψb : ∀ x, ‖ψ x‖ ≤ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, ε ≤ ε₀ → ∀ t M : ℝ, 0 < t → t < 1 → HabA2RateIn s t ε M θ ψ →
      ∃ Cc ϑ T₀ : ℝ, 0 ≤ Cc ∧ 0 < ϑ ∧ 0 ≤ T₀ ∧
        ∀ P₁ P₂ : MagPot, HabMagClass ε s t M P₁ → HabMagClass ε s t M P₂ →
        ∀ δ : ℝ, 0 < δ → δ ≤ Real.exp (-T₀) → MagDataErrLe P₁ P₂ δ →
          curlHm1Sq (fun j x => P₁.A j x - P₂.A j x) ^ (1 / 2 : ℝ) ≤
            ENNReal.ofReal (Cc * Real.log (1 / δ) ^ (-ϑ)) := by
  obtain ⟨ε₀, hε₀, hC⟩ := curlPairInput_of_rate_a2_le hs hs1 hθ hθs hψ1 hψ0 hψb
  refine ⟨ε₀, hε₀, fun ε hεε t M ht ht1 hA2 => ?_⟩
  obtain ⟨γ₁, N0, N1, c1, s₁, C1, C2, K, B, T₀, hγ₁, hγ₁1, hN0, hN1, hc1, hs₁, hC1, hC2, hK0, hB0,
    hT₀, hP⟩ := hC ε hεε t M ht ht1 hA2
  set κ : ℝ := 1 / 8 with hκdef
  have hκ : 0 < κ := by norm_num
  have hκ1 : κ ≤ 1 := by norm_num
  set Cc := Real.sqrt (4 * Real.pi / 3 * K * (Real.sqrt 2 * C1 + 4 * K * C2) + B)
  set θ₁ := habTheta1 N0 N1 c1 s₁
  have hθ₁ : 0 < θ₁ := habTheta1_pos hN0 hN1 hc1 hs₁
  refine ⟨Cc * κ ^ (-(γ₁ * θ₁)), γ₁ * θ₁, T₀ / κ, by positivity, by positivity, by positivity, ?_⟩
  intro P₁ P₂ h₁ h₂ δ hδ hδ₀ hdata
  obtain ⟨hm, hK, hBm, η, β, hη0, hβ0, hstep, hη, hβ⟩ := hP P₁ P₂ h₁ h₂ δ hδ hδ₀ hdata
  set L := Real.log (1 / δ)
  have hL : T₀ / κ ≤ L := le_log_one_div hδ hδ₀
  have hT : 1 ≤ κ * L := by
    have h := mul_le_mul_of_nonneg_left hL hκ.le
    rw [mul_div_cancel₀ _ hκ.ne'] at h
    linarith
  have hL0 : 0 < L := by
    have : 0 < κ * L := by linarith
    exact pos_of_mul_pos_right this hκ.le
  refine (habCurlRate (hDiff P₁ P₂) hm hN0 hN1 hc1 hs₁ hC1 hC2 hK0 hB0
    (one_le_rpow_gamma hT hγ₁) hη0 hβ0 hK hstep hη hβ hBm).trans (ENNReal.ofReal_le_ofReal ?_)
  calc Cc * ((κ * L) ^ γ₁) ^ (-θ₁) ≤ Cc * (κ ^ (-(γ₁ * θ₁)) * L ^ (-(γ₁ * θ₁))) := by
        gcongr; exact rpow_kappa_gamma_le hκ hκ1 hL0 le_rfl
    _ = _ := by ring

/-- **The gauged difference is small in `L²`, at every class level `ε ≤ ε₀`.** -/
theorem gauged_L2_small_le {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0)
    {ψ : R3 → ℂ} (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1) (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
    (hψb : ∀ x, ‖ψ x‖ ≤ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, ε ≤ ε₀ → ∀ t M : ℝ, 0 < t → t < 1 → HabA2RateIn s t ε M θ ψ →
      ∃ D ϑ T₀ : ℝ, 0 ≤ D ∧ 0 < ϑ ∧ 0 ≤ T₀ ∧
        ∀ P₁ P₂ : MagPot, HabMagClass ε s t M P₁ → HabMagClass ε s t M P₂ →
        ∀ δ : ℝ, 0 < δ → δ ≤ Real.exp (-T₀) → MagDataErrLe P₁ P₂ δ →
        ∃ S : Finset ℤ, MagDataErrLe P₁.clean (habGaugeP P₁ P₂ S) δ ∧
          (∀ j, Measurable ((habGaugeP P₁ P₂ S).A j)) ∧
          (∀ j x, 4 / 5 < ‖x‖ → (habGaugeP P₁ P₂ S).A j x = 0) ∧
          ∀ j, eLpNorm (fun x => ((P₁.clean.A j x - (habGaugeP P₁ P₂ S).A j x : ℝ) : ℂ)) 2 volume ≤
            ENNReal.ofReal (D * Real.log (1 / δ) ^ (-ϑ)) := by
  obtain ⟨ε₀, hε₀, hR⟩ := curlHm1_rate_a2_le hs hs1 hθ hθs hψ1 hψ0 hψb
  obtain ⟨Cg, hCg, hG⟩ := habGauge_spec
  refine ⟨ε₀, hε₀, fun ε hεε t M ht ht1 hA2 => ?_⟩
  obtain ⟨Cc, ϑ, T₀, hCc, hϑ, hT₀, hP⟩ := hR ε hεε t M ht ht1 hA2
  refine ⟨Real.sqrt (3 * Cg.toReal) * (Cc + 1), ϑ, T₀ + 1, by positivity, hϑ, by linarith, ?_⟩
  intro P₁ P₂ h₁ h₂ δ hδ hδ₀ hdata
  have hδ₀' : δ ≤ Real.exp (-T₀) := hδ₀.trans (Real.exp_le_exp.2 (by linarith))
  set L := Real.log (1 / δ)
  have hc := hP P₁ P₂ h₁ h₂ δ hδ hδ₀' hdata
  have hL1 : T₀ + 1 ≤ L := le_log_one_div hδ hδ₀
  have hL0 : 0 < L := by linarith
  set e := (Cc + 1) * L ^ (-ϑ) with he
  have hLϑ : 0 < L ^ (-ϑ) := Real.rpow_pos_of_pos hL0 _
  have he0 : 0 < e := by positivity
  obtain ⟨S, hd, -, hL2, hm, hsupp⟩ := hG h₁ h₂ hdata (ENNReal.ofReal (e ^ 2))
    (ENNReal.ofReal_pos.2 (by positivity))
  refine ⟨S, hd, hm, hsupp, fun j => ?_⟩
  set c := curlHm1Sq (fun j x => P₁.A j x - P₂.A j x)
  have hce : c ≤ ENNReal.ofReal (e ^ 2) := by
    have h1 : c ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal e :=
      hc.trans (ENNReal.ofReal_le_ofReal (by
        have : Cc * L ^ (-ϑ) ≤ (Cc + 1) * L ^ (-ϑ) := by nlinarith
        exact this))
    have h2 := ENNReal.rpow_le_rpow h1 (show (0 : ℝ) ≤ 2 by norm_num)
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg he0.le (by norm_num), Real.rpow_two] at h2
  have hsum : ∫⁻ x, ∑ j, ‖((P₁.clean.A j x - (habGaugeP P₁ P₂ S).A j x : ℝ) : ℂ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (3 * Cg.toReal * e ^ 2) := by
    refine hL2.trans ?_
    calc Cg * (2 * c + ENNReal.ofReal (e ^ 2)) ≤ Cg * (2 * ENNReal.ofReal (e ^ 2) +
          ENNReal.ofReal (e ^ 2)) := by gcongr
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_toReal hCg, ENNReal.ofReal_ofNat]; ring
  have hmeas : AEStronglyMeasurable
      (fun x => ((P₁.clean.A j x - (habGaugeP P₁ P₂ S).A j x : ℝ) : ℂ)) volume :=
    (Complex.measurable_ofReal.comp ((h₁.measurable_clean j).sub (hm j))).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
  have hj : ∫⁻ x, ‖((P₁.clean.A j x - (habGaugeP P₁ P₂ S).A j x : ℝ) : ℂ)‖ₑ ^ (ENNReal.toReal 2) ≤
      ENNReal.ofReal (3 * Cg.toReal * e ^ 2) := by
    refine le_trans (lintegral_mono fun x => ?_) hsum
    rw [show ENNReal.toReal 2 = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    exact Finset.single_le_sum (f := fun j => ‖((P₁.clean.A j x - (habGaugeP P₁ P₂ S).A j x : ℝ) : ℂ)‖ₑ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ j)
  calc (∫⁻ x, ‖((P₁.clean.A j x - (habGaugeP P₁ P₂ S).A j x : ℝ) : ℂ)‖ₑ ^ (ENNReal.toReal 2)) ^
        (1 / ENNReal.toReal 2) ≤ ENNReal.ofReal (3 * Cg.toReal * e ^ 2) ^ (1 / ENNReal.toReal 2) :=
        ENNReal.rpow_le_rpow hj (by norm_num)
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      congr 1
      rw [show (1 / ENNReal.toReal 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (by positivity), Real.sqrt_sq he0.le, he]
      ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticCurlSmallLe3D
