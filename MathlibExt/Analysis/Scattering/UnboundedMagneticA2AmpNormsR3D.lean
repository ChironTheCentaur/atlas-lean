/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D

/-!
# The A2-4 amplitude norms with `ψ` supported in the unit ball (Finding 3)

Copies of `habAmp_norms` and `habAmp_ampNorm` (`UnboundedMagneticA2AmpNorms3D`) with the hypothesis
`tsupport ψ ⊆ closedBall 0 1` in place of `⊆ closedBall 0 (4/5)`: the proofs only use `ψ = 0` off
the unit ball. A2 needs `ψ = 1` on `closedBall 0 (4/5)` (Finding 2 of
`haberman-mag-stab-3d/a2/d5c/D5C_A24_PLAN.md`), which the original hypothesis excludes.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNormsR3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D

open MeasureTheory Metric
open scoped ENNReal FourierTransform ContDiff SchwartzMap
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseGs3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **A2-4 (i)-(iv)** (`a2/A2_4_NORMS_FREEZE.md`): one `C` for every potential with
`∑ⱼ ‖Aⱼ‖_{s,3} ≤ D₀`, every frame `U`, every `N ≥ 1` and every `|r| ≤ ρ`. -/
theorem habAmp_normsR {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) (D₀ : ℝ) {χ ψ ψ' : 𝓢(R3, ℂ)}
    (hχc : HasCompactSupport (χ : R3 → ℂ)) (hψc : HasCompactSupport (ψ : R3 → ℂ))
    (hψ'c : HasCompactSupport (ψ' : R3 → ℂ)) {Rχ Rb : ℝ}
    (hχ1 : ∀ x ∈ closedBall (0 : R3) 2, χ x = 1) (hχs : tsupport (χ : R3 → ℂ) ⊆ closedBall 0 Rχ)
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1)
    (hψ'1 : ∀ x ∈ ball (0 : R3) Rb, ψ' x = 1)
    (hψ's : tsupport (ψ' : R3 → ℂ) ⊆ closedBall 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → (∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤) →
      ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal ≤ D₀ →
      ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (ρ r : ℝ), |r| ≤ ρ →
        (eLpNorm (habAmp χ ψ N U P r : R3 → ℂ) 2 μB).toReal ≤ C ∧
        (eLpNorm (habAmp χ ψ N U P r : R3 → ℂ) 6 μB).toReal ≤ C ∧
        (∀ j, (eLpNorm (fun x => pd j (habAmp χ ψ N U P r) x) 2 μB).toReal ≤
          C * (1 + ρ) * (1 + habZ ψ N U P Rχ)) ∧
        (ampM (habAmp χ ψ N U P r)).toReal ≤ (C * (1 + ρ) ^ 2 * (1 + habZ ψ N U P Rχ)) ^ 2 ∧
        HabAqAmp 1 (fun x => ψ' x * habAmp χ ψ N U P r x) ∧
        ∀ x ∈ ball (0 : R3) Rb, habAmp χ ψ N U P r x = ψ' x * habAmp χ ψ N U P r x := by
  obtain ⟨Cg, hCg, hex⟩ := norm_exp_habPhase_le hs hs1
  set e := Real.exp (Cg * D₀) with he_def
  set Sχ := ∑ i ∈ Finset.range 3, SchwartzMap.seminorm ℝ 0 i χ with hSχ_def
  have hSχ : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Sχ := fun i hi x =>
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ χ i x).trans
      (Finset.single_le_sum (f := fun k => SchwartzMap.seminorm ℝ 0 k χ)
        (fun k _ => apply_nonneg _ _) (Finset.mem_range.2 (by omega)))
  have hS0 : 0 ≤ Sχ := Finset.sum_nonneg fun k _ => apply_nonneg _ _
  have hRχ : 2 ≤ Rχ := two_le_of_cut hχ1 hχs
  set ν : Measure R3 := volume.restrict (closedBall (0 : R3) Rχ) with hν_def
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  set cμ2 := (μB Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹).toReal
  set cμ6 := (μB Set.univ ^ (6 : ℝ≥0∞).toReal⁻¹).toReal
  set cν := (ν Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹).toReal
  have hcν : 0 ≤ cν := ENNReal.toReal_nonneg
  set K0 := 64 * Sχ * e with hK0_def
  have hK0 : 0 ≤ K0 := by positivity
  set A := 7 * K0 * (cν + 1) with hA_def
  have hA0 : 0 ≤ A := by positivity
  refine ⟨3 * A + K0 * (cμ2 + cμ6), by positivity, fun P hA hm ht hD U N hN ρ r hr => ?_⟩
  have hN0 : 0 < N := by linarith
  have hρ : 0 ≤ ρ := (abs_nonneg r).trans hr
  have ha := coe_habAmp hχc hψc hN0 U hA r
  have hΦc := contDiff_habPhase (ψ.smooth ⊤) hψc hN0 U hA
  have hFc := contDiff_habAmpF (χ.smooth ⊤) (ψ.smooth ⊤) hψc hN0 U hA r
  have hψ0 : ∀ x, 1 < ‖x‖ → ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => by
    have := hψs h; rw [mem_closedBall, dist_zero_right] at this; linarith
  have he : ∀ x, ‖Complex.exp (-Complex.I * habPhase ψ N U P x)‖ ≤ e := fun x =>
    (hex ψ ψ.continuous.measurable hψ1 hψ0 U N hN P hA hm ht x).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hD hCg))
  -- pointwise bounds
  have hpt0 : ∀ x, ‖habAmpF χ ψ N U P r x‖ ≤ K0 := fun x => by
    have := norm_iteratedFDeriv_habAmpF_le (χ.smooth ⊤) (ψ.smooth ⊤) hψc hN0 U hA hr x
      (n := 0) (by norm_num) le_rfl (he x) (fun i h1 h2 => by omega)
      (fun i hi => hSχ i (by omega) x)
    rwa [norm_iteratedFDeriv_zero, pow_zero, mul_one] at this
  set K1 := K0 * (1 + 2 * Real.pi * ρ) with hK1_def
  have hK1 : 0 ≤ K1 := by positivity
  have hpt1 : ∀ x, ‖fderiv ℝ (habAmpF χ ψ N U P r) x‖ ≤
      K1 * (1 + ‖fderiv ℝ (habPhase ψ N U P) x‖) := fun x => by
    have := norm_iteratedFDeriv_habAmpF_le (χ.smooth ⊤) (ψ.smooth ⊤) hψc hN0 U hA hr x
      (n := 1) (by norm_num) (norm_nonneg (fderiv ℝ (habPhase ψ N U P) x)) (he x)
      (fun i h1 h2 => by
        obtain rfl : i = 1 := by omega
        rw [norm_iteratedFDeriv_one, pow_one])
      (fun i hi => hSχ i (by omega) x)
    rw [norm_iteratedFDeriv_one, pow_one] at this
    calc _ ≤ _ := this
      _ = _ := by rw [hK1_def, hK0_def]; ring
  have hpd : ∀ j x, ‖pd j (habAmpF χ ψ N U P r) x‖ ≤
      K1 * (1 + ‖fderiv ℝ (habPhase ψ N U P) x‖) := fun j x => by
    refine ((fderiv ℝ (habAmpF χ ψ N U P r) x).le_opNorm _).trans ?_
    rw [show ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 by simp, mul_one]
    exact hpt1 x
  -- measurability and finiteness
  have hpdc : ∀ j, Continuous (pd j (habAmpF χ ψ N U P r)) := fun j =>
    (hFc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgc : Continuous (fun x => ‖fderiv ℝ (habPhase ψ N U P) x‖) :=
    (hΦc.continuous_fderiv (by simp)).norm
  have hZt : eLpNorm (fun x => ‖fderiv ℝ (habPhase ψ N U P) x‖) 2 ν ≠ ⊤ := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : R3) Rχ).exists_bound_of_continuousOn
      hgc.continuousOn
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (by positivity) (measure_ne_top ν _)) ENNReal.ofReal_ne_top)
      (eLpNorm_le_of_ae_bound (C := M) hgc.aestronglyMeasurable ?_)
    exact ae_restrict_of_forall_mem measurableSet_closedBall hM
  set Z := habZ ψ N U P Rχ with hZ_def
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hZeq : (eLpNorm (fun x => ‖fderiv ℝ (habPhase ψ N U P) x‖) 2 ν).toReal = Z := rfl
  have hμν : μB ≤ ν := Measure.restrict_mono (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith))) le_rfl
  -- L² bounds on ν
  have hpdν : ∀ j, eLpNorm (pd j (habAmpF χ ψ N U P r)) 2 ν ≤ ENNReal.ofReal (K1 * (cν + Z)) :=
    fun j => by
      have := eLpNorm_two_le_affine (hpdc j).aestronglyMeasurable (fun x => norm_nonneg _)
        hgc.aestronglyMeasurable hZt hK1 (hpd j)
      rwa [hZeq] at this
  have hFν : eLpNorm (habAmpF χ ψ N U P r) 2 ν ≤ ENNReal.ofReal (K0 * cν) := by
    have := eLpNorm_two_le_affine (ν := ν) (g := fun _ => (0 : ℝ)) hFc.continuous.aestronglyMeasurable
      (fun _ => le_rfl) aestronglyMeasurable_const (by simp) hK0
      (fun x => by rw [add_zero, mul_one]; exact hpt0 x)
    have h0 : eLpNorm (fun _ : R3 => (0 : ℝ)) 2 ν = 0 := by simp
    rw [h0, ENNReal.toReal_zero, add_zero] at this
    exact this
  -- support on ν
  have hsF : Function.support (habAmpF χ ψ N U P r) ⊆ closedBall 0 Rχ :=
    (support_habAmpF_subset χ ψ N U P r).trans ((subset_tsupport _).trans hχs)
  have htF : tsupport (habAmpF χ ψ N U P r) ⊆ closedBall 0 Rχ :=
    closure_minimal hsF isClosed_closedBall
  have hspd : ∀ j, Function.support (pd j (habAmpF χ ψ N U P r)) ⊆ closedBall 0 Rχ := fun j x hx =>
    htF (support_fderiv_subset (𝕜 := ℝ) fun h => hx (by simp [pd, h]))
  have hK1A : K1 * (cν + Z) ≤ A * (1 + ρ) * (1 + Z) := by
    have h2π : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
    have h1 : 1 + 2 * Real.pi * ρ ≤ 7 * (1 + ρ) := by nlinarith
    have h2 : cν + Z ≤ (cν + 1) * (1 + Z) := by nlinarith
    calc K1 * (cν + Z) = K0 * (1 + 2 * Real.pi * ρ) * (cν + Z) := rfl
      _ ≤ K0 * (7 * (1 + ρ)) * ((cν + 1) * (1 + Z)) := by gcongr
      _ = A * (1 + ρ) * (1 + Z) := by rw [hA_def]; ring
  rw [ha]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (toReal_eLpNorm_le_of_bound hFc.continuous.aestronglyMeasurable 2 hK0 hpt0).trans
      (by rw [mul_comm]; nlinarith [ENNReal.toReal_nonneg (a := μB Set.univ ^
        (6 : ℝ≥0∞).toReal⁻¹)])
  · exact (toReal_eLpNorm_le_of_bound hFc.continuous.aestronglyMeasurable 6 hK0 hpt0).trans
      (by rw [mul_comm]; nlinarith [ENNReal.toReal_nonneg (a := μB Set.univ ^
        (2 : ℝ≥0∞).toReal⁻¹)])
  · intro j
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (((eLpNorm_mono_measure _ hμν).trans
      (hpdν j)).trans (ENNReal.ofReal_le_ofReal (hK1A.trans ?_)))
    have : A ≤ 3 * A + K0 * (cμ2 + cμ6) := by
      have : 0 ≤ K0 * (cμ2 + cμ6) := by positivity
      linarith
    gcongr
  · have hac : HasCompactSupport (habAmp χ ψ N U P r : R3 → ℂ) := by
      rw [ha]; exact hasCompactSupport_habAmpF hχc ψ N U P r
    have hM := ampM_le hac
    rw [ha] at hM
    rw [← eLpNorm_restrict_eq_of_support_subset hFc.continuous.aestronglyMeasurable hsF] at hM
    have hpdeq : ∀ j, eLpNorm (pd j (habAmpF χ ψ N U P r)) 2 volume =
        eLpNorm (pd j (habAmpF χ ψ N U P r)) 2 ν := fun j =>
      (eLpNorm_restrict_eq_of_support_subset (hpdc j).aestronglyMeasurable (hspd j)).symm
    simp only [hpdeq] at hM
    set X := K0 * cν
    set Y := K1 * (cν + Z)
    have hX0 : 0 ≤ X := by positivity
    have hY0 : 0 ≤ Y := by positivity
    have hM' : ampM (habAmp χ ψ N U P r) ≤ ENNReal.ofReal (2 * X ^ 2 + 3 * (2 * Y ^ 2)) := by
      refine hM.trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      gcongr
      · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow hX0, ENNReal.ofReal_ofNat]
        gcongr
      · rw [show (3 : ℝ) * (2 * Y ^ 2) = ∑ _j : Fin 3, 2 * Y ^ 2 by simp,
          ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow hY0, ENNReal.ofReal_ofNat]
        gcongr
        exact hpdν j
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hM').trans ?_
    have hXA : X ≤ A := by
      rw [hA_def]
      have : cν ≤ 7 * (cν + 1) := by linarith
      calc X = K0 * cν := rfl
        _ ≤ K0 * (7 * (cν + 1)) := by gcongr
        _ = 7 * K0 * (cν + 1) := by ring
    set W := A ^ 2 * ((1 + ρ) ^ 4 * (1 + Z) ^ 2)
    have h1W : 1 ≤ (1 + ρ) ^ 4 * (1 + Z) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
    have hW1 : X ^ 2 ≤ W := (pow_le_pow_left₀ hX0 hXA 2).trans
      (le_mul_of_one_le_right (by positivity) h1W)
    have hW2 : Y ^ 2 ≤ W := by
      calc Y ^ 2 ≤ (A * (1 + ρ) * (1 + Z)) ^ 2 := pow_le_pow_left₀ hY0 hK1A 2
        _ = A ^ 2 * ((1 + ρ) ^ 2 * (1 + Z) ^ 2) := by ring
        _ ≤ W := by
            have h4 : (1 + ρ) ^ 2 ≤ (1 + ρ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by positivity))
              (by positivity)
    have hC3 : 3 * A ≤ 3 * A + K0 * (cμ2 + cμ6) := by
      have : 0 ≤ K0 * (cμ2 + cμ6) := by positivity
      linarith
    have hW0 : 0 ≤ W := by positivity
    calc 2 * X ^ 2 + 3 * (2 * Y ^ 2) ≤ 9 * W := by linarith
      _ = (3 * A * (1 + ρ) ^ 2 * (1 + Z)) ^ 2 := by ring
      _ ≤ ((3 * A + K0 * (cμ2 + cμ6)) * (1 + ρ) ^ 2 * (1 + Z)) ^ 2 := by gcongr
  · have hb : ContDiff ℝ ∞ (fun x => ψ' x * habAmpF χ ψ N U P r x) := (ψ'.smooth ⊤).mul hFc
    have hbc : HasCompactSupport (fun x => ψ' x * habAmpF χ ψ N U P r x) := hψ'c.mul_right
    have hbd : Continuous (fderiv ℝ (fun x => ψ' x * habAmpF χ ψ N U P r x)) :=
      hb.continuous_fderiv (by simp)
    refine ⟨hb.continuous.integrable_of_hasCompactSupport hbc, hb.differentiable (by simp),
      hbd.integrable_of_hasCompactSupport (hbc.fderiv (𝕜 := ℝ)),
      hbd.memLp_of_hasCompactSupport (hbc.fderiv (𝕜 := ℝ)), ?_,
      hb.continuous.bounded_above_of_compact_support hbc,
      hbd.bounded_above_of_compact_support (hbc.fderiv (𝕜 := ℝ))⟩
    exact (Function.support_mul_subset_left _ _).trans ((subset_tsupport _).trans hψ's)
  · intro x hx
    rw [hψ'1 x hx, one_mul]

/-! ### (v): `ampNorm`, from the named sup bound on `∇Φ`, `∇²Φ` -/

/-- **A2-4 (v)**: `ampNorm τ (ψ' a) ≤ C (1+ρ)² (1 + Z(U))` for `τ ≥ N/200`, given the named
input `HabPhiSup` at any exponent `s' ≥ 0` (only `‖DᵏΦ‖ ≲ Nᵏ` is used; `s' = 0` suffices). -/
theorem habAmp_ampNormR {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) {s' : ℝ} (hs' : 0 ≤ s')
    (D₀ K : ℝ) (hK : 0 ≤ K)
    {χ ψ ψ' : 𝓢(R3, ℂ)}
    (hχc : HasCompactSupport (χ : R3 → ℂ)) (hψc : HasCompactSupport (ψ : R3 → ℂ))
    (hψ'c : HasCompactSupport (ψ' : R3 → ℂ)) {Rχ : ℝ}
    (hχ1 : ∀ x ∈ closedBall (0 : R3) 2, χ x = 1) (hχs : tsupport (χ : R3 → ℂ) ⊆ closedBall 0 Rχ)
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1)
    (hψ's : tsupport (ψ' : R3 → ℂ) ⊆ closedBall 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → (∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤) →
      ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal ≤ D₀ → HabPhiSup ψ P s' K →
      ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ τ : ℝ, N / 200 ≤ τ → ∀ (ρ r : ℝ), |r| ≤ ρ →
        ampNorm τ (fun x => ψ' x * habAmp χ ψ N U P r x) ≤
          ENNReal.ofReal (C * (1 + ρ) ^ 2 * (1 + habZ ψ N U P Rχ)) := by
  obtain ⟨Cg, hCg, hex⟩ := norm_exp_habPhase_le hs hs1
  set e := Real.exp (Cg * D₀) with he_def
  have hsem : ∀ (f : 𝓢(R3, ℂ)), ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤
      ∑ k ∈ Finset.range 3, SchwartzMap.seminorm ℝ 0 k f := fun f i hi x =>
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f i x).trans
      (Finset.single_le_sum (f := fun k => SchwartzMap.seminorm ℝ 0 k f)
        (fun k _ => apply_nonneg _ _) (Finset.mem_range.2 (by omega)))
  set Sχ := ∑ k ∈ Finset.range 3, SchwartzMap.seminorm ℝ 0 k χ
  set Sψ := ∑ k ∈ Finset.range 3, SchwartzMap.seminorm ℝ 0 k ψ'
  have hS0 : 0 ≤ Sχ := Finset.sum_nonneg fun k _ => apply_nonneg _ _
  have hSψ0 : 0 ≤ Sψ := Finset.sum_nonneg fun k _ => apply_nonneg _ _
  have hRχ : 2 ≤ Rχ := two_le_of_cut hχ1 hχs
  set ν : Measure R3 := volume.restrict (closedBall (0 : R3) Rχ) with hν_def
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  set cν := (ν Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹).toReal
  have hcν : 0 ≤ cν := ENNReal.toReal_nonneg
  set K0 := 64 * Sχ * e with hK0_def
  have hK0 : 0 ≤ K0 := by positivity
  set A := 7 * K0 * (cν + 1) with hA_def
  have hA0 : 0 ≤ A := by positivity
  set M := 4 * (Sψ * K0) with hM_def
  have hM0 : 0 ≤ M := by positivity
  set Q := 200 * (K + 2) with hQ_def
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨M * (1 + 7 * Q + 49 * Q ^ 2) + 2 * Sψ * A, by positivity,
    fun P hA hm ht hD hsup U N hN τ hτ ρ r hr => ?_⟩
  have hN0 : 0 < N := by linarith only [hN]
  have hτ0 : 0 < τ := by linarith only [hτ, hN]
  have hρ : 0 ≤ ρ := (abs_nonneg r).trans hr
  have ha := coe_habAmp hχc hψc hN0 U hA r
  have hΦc := contDiff_habPhase (ψ.smooth ⊤) hψc hN0 U hA
  have hFc := contDiff_habAmpF (χ.smooth ⊤) (ψ.smooth ⊤) hψc hN0 U hA r
  have hψ0 : ∀ x, 1 < ‖x‖ → ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => by
    have := hψs h; rw [mem_closedBall, dist_zero_right] at this; linarith only [this, hx]
  have he : ∀ x, ‖Complex.exp (-Complex.I * habPhase ψ N U P x)‖ ≤ e := fun x =>
    (hex ψ ψ.continuous.measurable hψ1 hψ0 U N hN P hA hm ht x).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hD hCg))
  set b : R3 → ℂ := fun x => ψ' x * habAmpF χ ψ N U P r x with hb_def
  have hb : ContDiff ℝ ∞ b := (ψ'.smooth ⊤).mul hFc
  have htb : tsupport b ⊆ closedBall 0 1 := tsupport_mul_subset_left.trans hψ's
  -- sup bounds, from the named input
  set L := (1 + 2 * Real.pi * ρ) * (1 + (K + 1) * N) with hL_def
  have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hbsup : ∀ n ≤ 2, ∀ x, ‖iteratedFDeriv ℝ n b x‖ ≤ M * L ^ n := by
    intro n hn x
    by_cases hx : x ∈ closedBall (0 : R3) 1
    · obtain ⟨h1, h2⟩ := hsup U N hN x hx
      have hDφ : 0 ≤ (K + 1) * N := by positivity
      have hΦ : ∀ i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i (habPhase ψ N U P) x‖ ≤
          ((K + 1) * N) ^ i := fun i hi1 hi2 => by
        interval_cases i
        · refine h1.trans ?_
          have : N ^ (1 - s') ≤ N := by
            calc N ^ (1 - s') ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hs'])
              _ = N := Real.rpow_one N
          calc K * N ^ (1 - s') ≤ K * N := by gcongr
            _ ≤ ((K + 1) * N) ^ 1 := by rw [pow_one, add_mul, one_mul]; linarith only [hN0]
        · refine h2.trans ?_
          have : N ^ (2 - s') ≤ N ^ 2 := by
            calc N ^ (2 - s') ≤ N ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hs'])
              _ = N ^ 2 := Real.rpow_natCast N 2
          calc K * N ^ (2 - s') ≤ K * N ^ 2 := by gcongr
            _ ≤ ((K + 1) * N) ^ 2 := by
                rw [mul_pow]; gcongr; nlinarith only [sq_nonneg K, hK]
      have hF : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (habAmpF χ ψ N U P r) x‖ ≤ K0 * L ^ i :=
        fun i hi => norm_iteratedFDeriv_habAmpF_le (χ.smooth ⊤) (ψ.smooth ⊤) hψc hN0 U hA hr x
          (n := i) (hi.trans hn) hDφ (he x) (fun k hk1 hk2 => hΦ k hk1 (hk2.trans (hi.trans hn)))
          (fun k hk => hsem χ k (by omega) x)
      have hP : ∀ i ≤ n, ‖iteratedFDeriv ℝ i ψ' x‖ ≤ Sψ * L ^ i := fun i hi =>
        (hsem ψ' i (by omega) x).trans (le_mul_of_one_le_right hSψ0 (one_le_pow₀ hL1))
      have := norm_iteratedFDeriv_mul_le_geom (ψ'.smooth ⊤) hFc x hL0 hP hF n le_rfl
      have h2n : (2 : ℝ) ^ n ≤ 4 := by interval_cases n <;> norm_num
      calc ‖iteratedFDeriv ℝ n b x‖ ≤ 2 ^ n * (Sψ * K0) * L ^ n := this
        _ ≤ 4 * (Sψ * K0) * L ^ n := by gcongr
    · have hxb : x ∉ tsupport b := fun h => hx (htb h)
      have : iteratedFDeriv ℝ n b x = 0 := by
        by_contra h
        exact hxb (support_iteratedFDeriv_subset n h)
      rw [this, norm_zero]; positivity
  -- the `L²` part, without the named input
  set K1 := K0 * (1 + 2 * Real.pi * ρ) with hK1_def
  have hK1 : 0 ≤ K1 := by positivity
  have hpt1 : ∀ x, ‖fderiv ℝ b x‖ ≤ (2 * Sψ * K1) * (1 + ‖fderiv ℝ (habPhase ψ N U P) x‖) := by
    intro x
    set L1 := (1 + 2 * Real.pi * ρ) * (1 + ‖fderiv ℝ (habPhase ψ N U P) x‖)
    have hL11 : 1 ≤ L1 := one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (norm_nonneg _))
    have hF : ∀ i ≤ 1, ‖iteratedFDeriv ℝ i (habAmpF χ ψ N U P r) x‖ ≤ K0 * L1 ^ i :=
      fun i hi => norm_iteratedFDeriv_habAmpF_le (χ.smooth ⊤) (ψ.smooth ⊤) hψc hN0 U hA hr x
        (n := i) (by omega) (norm_nonneg (fderiv ℝ (habPhase ψ N U P) x)) (he x)
        (fun k hk1 hk2 => by
          obtain rfl : k = 1 := by omega
          rw [norm_iteratedFDeriv_one, pow_one])
        (fun k hk => hsem χ k (by omega) x)
    have hP : ∀ i ≤ 1, ‖iteratedFDeriv ℝ i ψ' x‖ ≤ Sψ * L1 ^ i := fun i hi =>
      (hsem ψ' i (by omega) x).trans (le_mul_of_one_le_right hSψ0 (one_le_pow₀ hL11))
    have := norm_iteratedFDeriv_mul_le_geom (ψ'.smooth ⊤) hFc x (zero_le_one.trans hL11) hP hF
      1 le_rfl
    rw [norm_iteratedFDeriv_one, pow_one, pow_one] at this
    calc _ ≤ _ := this
      _ = _ := by rw [hK1_def]; ring
  have hgc : Continuous (fun x => ‖fderiv ℝ (habPhase ψ N U P) x‖) :=
    (hΦc.continuous_fderiv (by simp)).norm
  have hZt : eLpNorm (fun x => ‖fderiv ℝ (habPhase ψ N U P) x‖) 2 ν ≠ ⊤ := by
    obtain ⟨M', hM'⟩ := (isCompact_closedBall (0 : R3) Rχ).exists_bound_of_continuousOn
      hgc.continuousOn
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (by positivity) (measure_ne_top ν _)) ENNReal.ofReal_ne_top)
      (eLpNorm_le_of_ae_bound (C := M') hgc.aestronglyMeasurable ?_)
    exact ae_restrict_of_forall_mem measurableSet_closedBall hM'
  set Z := habZ ψ N U P Rχ with hZ_def
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hZeq : (eLpNorm (fun x => ‖fderiv ℝ (habPhase ψ N U P) x‖) 2 ν).toReal = Z := rfl
  have hbd : Continuous (fderiv ℝ b) := hb.continuous_fderiv (by simp)
  have hsbd : Function.support (fderiv ℝ b) ⊆ closedBall 0 Rχ :=
    (support_fderiv_subset (𝕜 := ℝ)).trans (htb.trans (closedBall_subset_closedBall
      (by linarith only [hRχ])))
  have hT3 : eLpNorm (fderiv ℝ b) 2 volume ≤ ENNReal.ofReal (2 * Sψ * K1 * (cν + Z)) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hbd.aestronglyMeasurable hsbd]
    have := eLpNorm_two_le_affine (ν := ν) (K := 2 * Sψ * K1) hbd.aestronglyMeasurable
      (fun x => norm_nonneg _) hgc.aestronglyMeasurable hZt (by positivity) hpt1
    rwa [hZeq] at this
  have hK1A : K1 * (cν + Z) ≤ A * (1 + ρ) * (1 + Z) := by
    have h2π : 2 * Real.pi ≤ 7 := by have := Real.pi_lt_d2; linarith only [this]
    have h1 : 1 + 2 * Real.pi * ρ ≤ 7 * (1 + ρ) := by
      nlinarith only [mul_nonneg (sub_nonneg.2 h2π) hρ]
    have h2 : cν + Z ≤ (cν + 1) * (1 + Z) := by nlinarith only [mul_nonneg hcν hZ0]
    calc K1 * (cν + Z) = K0 * (1 + 2 * Real.pi * ρ) * (cν + Z) := rfl
      _ ≤ K0 * (7 * (1 + ρ)) * ((cν + 1) * (1 + Z)) := by gcongr
      _ = A * (1 + ρ) * (1 + Z) := by rw [hA_def]; ring
  -- the sup parts
  have hT0 : eLpNorm b ⊤ volume ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top hb.continuous.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun x => ?_)
    have := hbsup 0 (by norm_num) x
    rwa [norm_iteratedFDeriv_zero, pow_zero, mul_one] at this
  have hT1 : eLpNorm (fderiv ℝ b) ⊤ volume ≤ ENNReal.ofReal (M * L) := by
    rw [eLpNorm_exponent_top hbd.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun x => ?_)
    have := hbsup 1 (by norm_num) x
    rwa [norm_iteratedFDeriv_one, pow_one] at this
  have hT2 : eLpNorm (iteratedFDeriv ℝ 2 b) ⊤ volume ≤ ENNReal.ofReal (M * L ^ 2) :=
    eLpNorm_top_iteratedFDeriv_two_le hb fun x => hbsup 2 le_rfl x
  -- `τ⁻¹ L ≤ 7 (1+ρ) Q`
  have hτinv : τ⁻¹ ≤ 200 := by
    rw [inv_le_comm₀ hτ0 (by norm_num)]; linarith only [hτ, hN]
  have hNτ : N * τ⁻¹ ≤ 200 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hτ0]; linarith only [hτ]
  have hτL : τ⁻¹ * L ≤ 7 * (1 + ρ) * Q := by
    have h2π : 2 * Real.pi ≤ 7 := by have := Real.pi_lt_d2; linarith only [this]
    have h1 : 1 + 2 * Real.pi * ρ ≤ 7 * (1 + ρ) := by
      nlinarith only [mul_nonneg (sub_nonneg.2 h2π) hρ]
    have h2 : τ⁻¹ * (1 + (K + 1) * N) ≤ Q := by
      calc τ⁻¹ * (1 + (K + 1) * N) = τ⁻¹ + (K + 1) * (N * τ⁻¹) := by ring
        _ ≤ 200 + (K + 1) * 200 := by gcongr
        _ = Q := by rw [hQ_def]; ring
    calc τ⁻¹ * L = (1 + 2 * Real.pi * ρ) * (τ⁻¹ * (1 + (K + 1) * N)) := by rw [hL_def]; ring
      _ ≤ 7 * (1 + ρ) * Q := by gcongr
  have hτL0 : 0 ≤ τ⁻¹ * L := by positivity
  -- assemble
  have hfin := ampNorm_le_of_bounds hτ0 hM0 (by positivity) (by positivity) (by positivity)
    hT0 hT1 hT2 hT3
  have hreal := ampNorm_real_le hM0 hQ0 hSψ0 hA0 hρ hZ0 hτL0 hτL hK1A
  rw [ha]
  refine hfin.trans (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hreal))
  rw [inv_pow]

end MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNormsR3D
