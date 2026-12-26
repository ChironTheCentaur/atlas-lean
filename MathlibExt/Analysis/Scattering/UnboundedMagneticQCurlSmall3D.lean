/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticC4BridgeNoSq3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeExport3D

/-!
# The curl rate and the `L²` size of the gauged difference (Theorem A, q rate chain, step R3b)

`curlHm1_rate_a2`: the curl half of Theorem A for one class pair, from the curl inputs
(`curlPairInput_of_rate_a2`) and `habCurlRate`, with A2's `HabA2RateIn` the one named input.
`gauged_L2_small`: with `habGauge_spec` at `η = (C L^{-ϑ})²`, the gauged difference
`A₁ − A₂′` (`A₂′ = 0` off the `4/5`-ball, same data, same `q`) has `‖·‖₂ ≤ D L^{-ϑ}`,
`L = log 1/δ`. This is the smallness the q step's pair bounds start from.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticC4Bridge3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticC4BridgeNoSq3D

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQCurlSmall3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **The curl half for one pair** (named input: A2's `HabA2RateIn`). -/
theorem curlHm1_rate_a2 {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0)
    {ψ : R3 → ℂ} (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1) (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
    (hψb : ∀ x, ‖ψ x‖ ≤ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ t M : ℝ, 0 < t → t < 1 → HabA2RateIn s t ε₀ M θ ψ →
      ∃ Cc ϑ T₀ : ℝ, 0 ≤ Cc ∧ 0 < ϑ ∧ 0 ≤ T₀ ∧
        ∀ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ →
        ∀ δ : ℝ, 0 < δ → δ ≤ Real.exp (-T₀) → MagDataErrLe P₁ P₂ δ →
          curlHm1Sq (fun j x => P₁.A j x - P₂.A j x) ^ (1 / 2 : ℝ) ≤
            ENNReal.ofReal (Cc * Real.log (1 / δ) ^ (-ϑ)) := by
  obtain ⟨ε₀, hε₀, hC⟩ := curlPairInput_of_rate_a2 hs hs1 hθ hθs hψ1 hψ0 hψb
  refine ⟨ε₀, hε₀, fun t M ht ht1 hA2 => ?_⟩
  obtain ⟨γ₁, N0, N1, c1, s₁, C1, C2, K, B, T₀, hγ₁, hγ₁1, hN0, hN1, hc1, hs₁, hC1, hC2, hK0, hB0,
    hT₀, hP⟩ := hC t M ht ht1 hA2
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

/-- **The gauged difference is small in `L²`.** -/
theorem gauged_L2_small {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0)
    {ψ : R3 → ℂ} (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1) (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
    (hψb : ∀ x, ‖ψ x‖ ≤ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ t M : ℝ, 0 < t → t < 1 → HabA2RateIn s t ε₀ M θ ψ →
      ∃ D ϑ T₀ : ℝ, 0 ≤ D ∧ 0 < ϑ ∧ 0 ≤ T₀ ∧
        ∀ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ →
        ∀ δ : ℝ, 0 < δ → δ ≤ Real.exp (-T₀) → MagDataErrLe P₁ P₂ δ →
        ∃ S : Finset ℤ, MagDataErrLe P₁.clean (habGaugeP P₁ P₂ S) δ ∧
          (∀ j, Measurable ((habGaugeP P₁ P₂ S).A j)) ∧
          (∀ j x, 4 / 5 < ‖x‖ → (habGaugeP P₁ P₂ S).A j x = 0) ∧
          ∀ j, eLpNorm (fun x => ((P₁.clean.A j x - (habGaugeP P₁ P₂ S).A j x : ℝ) : ℂ)) 2 volume ≤
            ENNReal.ofReal (D * Real.log (1 / δ) ^ (-ϑ)) := by
  obtain ⟨ε₀, hε₀, hR⟩ := curlHm1_rate_a2 hs hs1 hθ hθs hψ1 hψ0 hψb
  obtain ⟨Cg, hCg, hG⟩ := habGauge_spec
  refine ⟨ε₀, hε₀, fun t M ht ht1 hA2 => ?_⟩
  obtain ⟨Cc, ϑ, T₀, hCc, hϑ, hT₀, hP⟩ := hR t M ht ht1 hA2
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

end MathlibExt.Analysis.Scattering.UnboundedMagneticQCurlSmall3D
