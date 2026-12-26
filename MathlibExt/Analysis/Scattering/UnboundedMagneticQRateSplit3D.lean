/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQBlockSplit3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateRep3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQRateReps3D

/-!
# The split q block at explicit thresholds (Theorem A, q rate chain, step R4)

`habStep6Bound_rate_split` runs `habStep6Bound_block_split` with the thresholds of
`ms9/Q_EXPONENTS.md`: `λ₀ = T⁻¹` (A-only Step 0), `λ_q = T^{-r/2}` (q-only Step 0),
`η_d = η_q = T^{-c_q/2}`, `λ_φ = m_φ^{1/2}`, and the bilinear threshold of A1's rate. The pair
enters only through real bounds on its norms: `X_A` (A-difference), `X_r` (its represented
Step 0 data), `X_j` (`W^{t,3}` of the curl differences), `X_G`, `X_I` and `M_c` (everything else);
the output `η`, `β` are explicit in them.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Metric LineDeriv
open scoped ENNReal NNReal SchwartzMap ComplexConjugate FourierTransform
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcQGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJUnif3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilinGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MeasureTheory Filter Topology FourierTransform
open scoped SchwartzMap ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D
open MeasureTheory
open scoped ENNReal SchwartzMap ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Block3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockUnif3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2StepZero3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockRep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErrR3D
open MeasureTheory Metric
open scoped FourierTransform InnerProductSpace
open MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAClassFacts3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPlane3D
open scoped ENNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseHolder3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseExp3D
open MeasureTheory Filter
open scoped SchwartzMap ENNReal LineDeriv FourierTransform
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJFrame3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRem3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQFrame3D
open scoped SchwartzMap ENNReal LineDeriv FourierTransform ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticQFrameW3D
open MeasureTheory Filter Metric
open MathlibExt.Analysis.Scattering.UnboundedMagneticCutPhi3D
open scoped ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticQGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockRepR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQChainR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQGood2_3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseHolderR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseBall3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseSize3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQBlockR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroIdent3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBoth3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRemSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAmpConj3D
open MathlibExt.Analysis.Scattering.HabermanLocalization3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQChainSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Rate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQBlockSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateRep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRateReps3D

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQRateSplit3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem habD0r_le_rate2 {s t T XA Xr lam0 : ℝ} {CA CQ : ℝ≥0∞} (hCA : CA ≠ ⊤) (hCQ : CQ ≠ ⊤)
    (hT : 0 < T) (hXA : 0 ≤ XA) (hXr : 0 ≤ Xr) (hl : 0 ≤ lam0) {P₁ P₂ : MagPot} {d0 : R3 → ℂ}
    {dg : Fin 3 → R3 → ℂ}
    (nAd : ∀ j, slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x) ≤ ENNReal.ofReal XA)
    (nZ : slobNorm t d0 ≤ ENNReal.ofReal Xr)
    (ngd : ∀ j, slobNorm t (dg j) ≤ ENNReal.ofReal Xr) :
    habD0r s t CA CQ T P₁ P₂ d0 dg + ENNReal.ofReal lam0 ≤
      ENNReal.ofReal (CA.toReal * ((6 : ℕ) * XA) + CQ.toReal * (T ^ (-avgRate t) * ((4 : ℕ) * Xr)) +
        lam0) := by
  have hu : 0 ≤ T ^ (-avgRate t) := Real.rpow_nonneg hT.le _
  rw [ENNReal.ofReal_add (by positivity) hl,
    ENNReal.ofReal_add (by positivity) (by positivity), ofReal_toReal_mul hCA,
    ofReal_toReal_mul hCQ, ofReal_nat_mul, ENNReal.ofReal_mul hu, ofReal_nat_mul]
  unfold habD0r
  gcongr ?_ + ?_ + _
  · rw [← Finset.mul_sum]
    calc 2 * (CA * ∑ j, slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x))
        ≤ 2 * (CA * (3 * ENNReal.ofReal XA)) := by gcongr; exact sum3_le nAd
      _ = CA * (((6 : ℕ) : ℝ≥0∞) * ENNReal.ofReal XA) := by push_cast; ring
  · calc CQ * ENNReal.ofReal (T ^ (-avgRate t)) * (slobNorm t d0 + ∑ j, slobNorm t (dg j))
        ≤ CQ * ENNReal.ofReal (T ^ (-avgRate t)) * (ENNReal.ofReal Xr + 3 * ENNReal.ofReal Xr) := by
          gcongr
          exact sum3_le ngd
      _ = CQ * (ENNReal.ofReal (T ^ (-avgRate t)) * (((4 : ℕ) : ℝ≥0∞) * ENNReal.ofReal Xr)) := by
          push_cast; ring

theorem habSqd_le_rate {T cq Mc ηd : ℝ} {Cq D : ℝ≥0∞} (hCq : Cq ≠ ⊤) (hT : 0 < T) (hMc : 0 ≤ Mc)
    (hηd : 0 ≤ ηd) (nD : D ≤ ENNReal.ofReal Mc) :
    Cq * ENNReal.ofReal (T ^ (-cq)) * D + ENNReal.ofReal ηd ≤
      ENNReal.ofReal (Cq.toReal * (T ^ (-cq) * Mc) + ηd) := by
  have hu : 0 ≤ T ^ (-cq) := Real.rpow_nonneg hT.le _
  rw [ENNReal.ofReal_add (by positivity) hηd, ofReal_toReal_mul hCq, ENNReal.ofReal_mul hu,
    ← mul_assoc]
  gcongr

theorem habBetaQd_le_rate {T cq Mc : ℝ} {Cq D : ℝ≥0∞} (hCq : Cq ≠ ⊤) (hT : 0 < T) (hMc : 0 ≤ Mc)
    (nD : D ≤ ENNReal.ofReal Mc) :
    4 * (Cq * ENNReal.ofReal (T ^ (-cq)) * D) / ENNReal.ofReal (T ^ (-(cq / 2))) ≤
      ENNReal.ofReal (Cq.toReal * ((4 : ℕ) * Mc) * T ^ (-(cq / 2))) := by
  apply ENNReal.div_le_of_le_mul
  calc 4 * (Cq * ENNReal.ofReal (T ^ (-cq)) * D) ≤ 4 * (Cq * ENNReal.ofReal (T ^ (-cq)) *
        ENNReal.ofReal Mc) := by gcongr
    _ = _ := by
        have e : T ^ (-cq) = T ^ (-(cq / 2)) * T ^ (-(cq / 2)) := by
          rw [← Real.rpow_add hT]; ring_nf
        rw [e]
        simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_toReal hCq,
          ENNReal.ofReal_natCast]
        push_cast; ring

theorem habBeta2_le_rate_split {T Mc Xr r lg l0 l lq : ℝ} {C' : ℝ≥0∞} (hC' : C' ≠ ⊤) (hT : 0 < T)
    (hMc : 0 ≤ Mc) (hXr : 0 ≤ Xr) (hlg : 0 ≤ lg) (hl0 : 0 < l0) (hl : 0 < l) (hlq : 0 < lq)
    {W₀ W₁ W₂ Wq : ℝ≥0∞} {g g₁ g₂ gq : Fin 3 → ℝ≥0∞}
    (h0 : W₀ ≤ ENNReal.ofReal Xr) (h1 : W₁ ≤ ENNReal.ofReal Mc) (h2 : W₂ ≤ ENNReal.ofReal Mc)
    (hq : Wq ≤ ENNReal.ofReal Mc)
    (hg : ∀ j, g j ≤ ENNReal.ofReal Xr) (hg₁ : ∀ j, g₁ j ≤ ENNReal.ofReal Mc)
    (hg₂ : ∀ j, g₂ j ≤ ENNReal.ofReal Mc) (hgq : ∀ j, gq j ≤ ENNReal.ofReal Mc) :
    (sph Set.univ)⁻¹ * (C' * ENNReal.ofReal lg * ENNReal.ofReal (T ^ (-r))) *
        ((W₀ + ∑ j, g j) / ENNReal.ofReal l0 +
          ((W₁ + ∑ j, g₁ j) + (W₂ + ∑ j, g₂ j)) / ENNReal.ofReal l +
          (Wq + ∑ j, gq j) / ENNReal.ofReal lq) ≤
      ENNReal.ofReal ((sph Set.univ)⁻¹.toReal * (C'.toReal * (lg * T ^ (-r)) *
        ((4 : ℕ) * Xr * l0⁻¹ + (8 : ℕ) * Mc * l⁻¹ + (4 : ℕ) * Mc * lq⁻¹))) := by
  have hσ : (sph Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 sph_univ_ne_zero
  have hu : 0 ≤ T ^ (-r) := Real.rpow_nonneg hT.le _
  simp only [div_eq_mul_inv]
  rw [← ENNReal.ofReal_inv_of_pos hl0, ← ENNReal.ofReal_inv_of_pos hl,
    ← ENNReal.ofReal_inv_of_pos hlq]
  calc _ ≤ (sph Set.univ)⁻¹ * (C' * ENNReal.ofReal lg * ENNReal.ofReal (T ^ (-r))) *
        ((ENNReal.ofReal Xr + 3 * ENNReal.ofReal Xr) * ENNReal.ofReal l0⁻¹ +
          ((ENNReal.ofReal Mc + 3 * ENNReal.ofReal Mc) +
          (ENNReal.ofReal Mc + 3 * ENNReal.ofReal Mc)) * ENNReal.ofReal l⁻¹ +
          (ENNReal.ofReal Mc + 3 * ENNReal.ofReal Mc) * ENNReal.ofReal lq⁻¹) := by
        gcongr
        · exact sum3_le hg
        · exact sum3_le hg₁
        · exact sum3_le hg₂
        · exact sum3_le hgq
    _ = _ := by
        simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_toReal hσ,
          ENNReal.ofReal_toReal hC', ENNReal.ofReal_add, ENNReal.ofReal_natCast]
        push_cast; ring

theorem mphi_div_le {mφ : ℝ≥0∞} {Xm : ℝ} (hXm : 0 < Xm) (h : mφ ≤ ENNReal.ofReal Xm) :
    mφ / ENNReal.ofReal (Real.sqrt Xm) ≤ ENNReal.ofReal (Real.sqrt Xm) := by
  apply ENNReal.div_le_of_le_mul
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt hXm.le]
  exact h

theorem qEtaH_ne_top {P₁ P₂ : MagPot} (K S L lam ρ : ℝ) (h0₁ : MemLp P₁.g0 3 μB)
    (h0₂ : MemLp P₂.g0 3 μB) (h₁ : ∀ j, MemLp (P₁.g j) 3 μB) (h₂ : ∀ j, MemLp (P₂.g j) 3 μB) :
    qEtaH P₁ P₂ K S L lam ρ ≠ ⊤ := by
  have hA : qA L S ≠ ⊤ := by
    unfold qA
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have hB : μB univ ^ (1 / 6 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have e0 : eLpNorm (g0Diff P₁ P₂) 3 μB ≠ ⊤ := (h0₁.sub h0₂).eLpNorm_ne_top
  have ej : ∀ j, eLpNorm (gDiff P₁ P₂ j) 3 μB ≠ ⊤ := fun j => ((h₁ j).sub (h₂ j)).eLpNorm_ne_top
  unfold qEtaH
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top e0 hA,
    ENNReal.sum_ne_top.2 fun j _ => ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ej j)
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) hB),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ej j) hA)⟩⟩)

set_option maxHeartbeats 2000000 in
-- one declaration threads about fifty bounds through the split block theorem
set_option linter.unusedVariables false in
/-- **The split q block at explicit thresholds.** For `T ≥ T₀` the split block gives
`HabStep6Bound` for `q̂` with `η`, `β` explicit in the pair's norm bounds `XA, Xr, Xj, XG, Mc, Xm`
(and `K, Sφ, Lφ, J1, SA, M` of the A2 block). Thresholds: `λ₀ = T⁻¹`, `λ_q = T^{-r/2}`,
`η_d = η_q = T^{-c_q/2}`, `λ_φ = √Xm`, `r = avgRate t`. -/
theorem habStep6Bound_rate_split {s : ℝ} (h2 : 1 / 3 < s) (hs1 : s ≤ 1) {R₀ : ℝ} (hR₀ : R₀ < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {t : ℝ}, 0 < t → t < 1 → ∀ {Mc : ℝ}, 0 ≤ Mc →
    ∃ kA kQ kJ kq kσ kl cq T₀ : ℝ, 0 ≤ kA ∧ 0 ≤ kQ ∧ 0 ≤ kJ ∧ 0 ≤ kq ∧ 0 ≤ kσ ∧ 0 ≤ kl ∧
      0 < cq ∧ 1 ≤ T₀ ∧
      ∀ {P₁ P₂ : MagPot} (hc₁ : HabQFacts P₁) (hc₂ : HabQFacts P₂)
        (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
        (hA3₁ : ∀ j, MemLp (fun x => (P₁.A j x : ℂ)) 3 μB)
        (hA3₂ : ∀ j, MemLp (fun x => (P₂.A j x : ℂ)) 3 μB)
        (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
        (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
        {ψ : R3 → ℂ} (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
        (hAm₁ : ∀ j, Measurable (P₁.A j)) (hAm₂ : ∀ j, Measurable (P₂.A j))
        {rq Rq : ℝ} (hd₁ : HabAqData 1 P₁.g0 P₁.g) (hd₂ : HabAqData 1 P₂.g0 P₂.g)
        (hrR : rq < Rq) (hRq : Rq ≤ 2)
        (hv0₁ : ∀ x, rq < ‖x‖ → P₁.g0 x = 0) (hv₁ : ∀ j x, rq < ‖x‖ → P₁.g j x = 0)
        (hv0₂ : ∀ x, rq < ‖x‖ → P₂.g0 x = 0) (hv₂ : ∀ j x, rq < ‖x‖ → P₂.g j x = 0)
        {XA Xr Xj XG XI : ℝ} (hXA : 0 ≤ XA) (hXr : 0 ≤ Xr) (hXj : 0 ≤ Xj) (hXG : 0 ≤ XG)
        (hXI : 0 ≤ XI)
        (nAd : ∀ j, slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x) ≤ ENNReal.ofReal XA)
        {d0d : R3 → ℂ} {dgd : Fin 3 → R3 → ℂ} (hRd : StepZeroRep (aOnly P₁) (aOnly P₂) d0d dgd)
        (nZ : slobNorm t d0d ≤ ENNReal.ofReal Xr) (ngd : ∀ j, slobNorm t (dgd j) ≤ ENNReal.ofReal Xr)
        {d0q : R3 → ℂ} {dgq : Fin 3 → R3 → ℂ} (hRdq : StepZeroRep (qOnly P₁) (qOnly P₂) d0q dgq)
        (nq : slobNorm t d0q ≤ ENNReal.ofReal Mc) (ngq : ∀ j, slobNorm t (dgq j) ≤ ENNReal.ofReal Mc)
        (hdd : HabAqData 1 (qDiffC P₁ P₂).g0 (qDiffC P₁ P₂).g)
        (ndd : dataNorm t (qDiffC P₁ P₂).g0 (qDiffC P₁ P₂).g ≤ ENNReal.ofReal Mc)
        (nA₁ : ∀ j, slobNorm s (fun x => (P₁.A j x : ℂ)) ≤ ENNReal.ofReal Mc)
        (nA₂n : ∀ j, slobNorm s (fun x => (P₂.negA.A j x : ℂ)) ≤ ENNReal.ofReal Mc)
        {d0c₁ : R3 → ℂ} {dgc₁ : Fin 3 → R3 → ℂ} (hRc₁ : StepZeroRep (conjPot P₁) zeroPot d0c₁ dgc₁)
        (nZ₁ : slobNorm t d0c₁ ≤ ENNReal.ofReal Mc) (nzg₁ : ∀ j, slobNorm t (dgc₁ j) ≤ ENNReal.ofReal Mc)
        {d0c₂ : R3 → ℂ} {dgc₂ : Fin 3 → R3 → ℂ}
        (hRc₂ : StepZeroRep (conjPot P₂.negA) zeroPot d0c₂ dgc₂)
        (nZ₂ : slobNorm t d0c₂ ≤ ENNReal.ofReal Mc) (nzg₂ : ∀ j, slobNorm t (dgc₂ j) ≤ ENNReal.ofReal Mc)
        (hsm₁ : ∑ j, slobNorm s (fun x => (P₁.A j x : ℂ)) ≤ ENNReal.ofReal ε₀)
        (hsm₂ : ∑ j, slobNorm s (fun x => (P₂.negA.A j x : ℂ)) ≤ ENNReal.ofReal ε₀)
        (npd : ∀ j, slobNorm t (potDiff P₁ P₂ j) ≤ ENNReal.ofReal Xj)
        (nH : magHDat P₁ P₂ ≤ ENNReal.ofReal XI)
        (ndn₁ : dataNorm t P₁.g0 P₁.g ≤ ENNReal.ofReal Mc)
        (ndn₂ : dataNorm t P₂.g0 P₂.g ≤ ENNReal.ofReal Mc)
        (nL3 : 2 * ∑ j, eLpNorm (potDiff P₁ P₂ j) 3 volume ≤ ENNReal.ofReal XG),
      ∀ {T : ℝ}, T₀ ≤ T → ∀ {δ : ℝ}, 0 ≤ δ → MagDataErrLe P₁ P₂ δ →
      ∀ {ρ SA M K Sφ Lφ J1 Xm : ℝ} {mA mφ : ℝ≥0∞}, 0 ≤ SA → 0 ≤ M → 0 ≤ K → 0 < Xm → mA ≠ ⊤ →
      HabA2Block P₁ P₂ θ ψ (100 * T) T ρ SA M K Rq mA →
      (∀ U x, ‖cauchyPhase (rotFrameZ U) (qGsA2 P₁ P₂ ψ (100 * T) U) x‖ ≤ Sφ) →
      (∀ U, ∫ z, ‖qGsA2 P₁ P₂ ψ (100 * T) U z‖ ≤ Lφ) →
      Measurable (qWphi P₁ P₂ ψ (100 * T)) →
      ∫⁻ U, qWphi P₁ P₂ ψ (100 * T) U ∂rotRho ≤ mφ → mφ ≤ ENNReal.ofReal Xm →
      (∀ U, ∫ x, ‖jDot U (potDiff P₁ P₂) x‖ ∂μB ≤ J1) →
      ∃ η β : ℝ, HabStep6Bound (qHat (g0Diff P₁ P₂) (gDiff P₁ P₂)) ρ η β ∧
        η ≤ (qEtaH P₁ P₂ K Sφ Lφ (Real.sqrt Xm) ρ).toReal +
          qEtaRs C T δ (kA * XA + kQ * (T ^ (-avgRate t) * Xr) + T ^ (-1 : ℝ))
            (kQ * (T ^ (-avgRate t) * Mc) + T ^ (-(avgRate t / 2)))
            ((kq * (T ^ (-cq) * Mc) + T ^ (-(cq / 2))) * M) (kJ * (T ^ (-avgRate t) * Xj))
            (Real.sqrt (2 * SA + 2 * ((kq * (T ^ (-cq) * (2 * Mc)) + T ^ (-(cq / 2))) * M) ^ 2))
            M K J1 XG (magHDat P₁ P₂ * (ENNReal.ofReal M * ENNReal.ofReal M)).toReal ∧
        β ≤ 2 * mA.toReal + 2 * (kq * (4 * Mc) * T ^ (-(cq / 2))) +
          kσ * ((2 + Real.logb 2 T) ^ (1 / 3 : ℝ) * T ^ (-avgRate t)) *
            (4 * Xr * T + 8 * Mc * kl + 4 * Mc * T ^ (avgRate t / 2)) + Real.sqrt Xm := by
  set a := max ((1 - s) / 4 + 1 / 6) (7 / 24) with ha_def
  have ha14 : 1 / 4 < a := lt_max_of_lt_right (by norm_num)
  have ha3 : a < 1 / 3 := max_lt (by linarith) (by norm_num)
  have h1 : 1 - 2 * a < s := by
    have := le_max_left ((1 - s) / 4 + 1 / 6) (7 / 24); linarith
  obtain ⟨C, hC, CA', CZ, hCA', hCZ, hB⟩ := habStep6Bound_block_split ha14 ha3 h1 h2 hs1 hR₀ hθ hθs
  set a' := CA'.toReal with ha'
  set z := CZ.toReal with hz
  have ha'0 : 0 ≤ a' := ENNReal.toReal_nonneg
  have hz0 : 0 ≤ z := ENNReal.toReal_nonneg
  set e₀ := 1 / (16 * (C + 1) * (2 * a' + z + 1)) with he₀
  have he₀0 : 0 < e₀ := by positivity
  refine ⟨C, hC, e₀, he₀0, fun {t} ht0 ht1 {Mc} hMc => ?_⟩
  obtain ⟨CA, CQ, CQ', CQj, C', Cq, hCA, hCQ, hCQ', hCQj, hC', hCq, cq, T₀b, hcq, hT₀b, hBt⟩ :=
    hB ht0 ht1
  set r := avgRate t with hr_def
  have hr : 0 < r := avgRate_pos ht0
  set lam := 1 / (8 * (C + 1)) with hlam
  have hlam0 : 0 < lam := by positivity
  set q' := CQ'.toReal with hq'
  have hq'0 : 0 ≤ q' := ENNReal.toReal_nonneg
  set κ := 64 * (C + 1) * (q' * Mc + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  set T₀ := max (max T₀b (κ ^ r⁻¹)) 1 with hT₀
  set σ := (sph Set.univ)⁻¹.toReal with hσ
  set c' := C'.toReal with hc'
  have hσ0 : 0 ≤ σ := ENNReal.toReal_nonneg
  have hc'0 : 0 ≤ c' := ENNReal.toReal_nonneg
  refine ⟨CA.toReal * 6, CQ.toReal * 4, CQj.toReal * 60, Cq.toReal, σ * c', lam⁻¹, cq, T₀,
    by positivity, by positivity, by positivity, ENNReal.toReal_nonneg, by positivity, by positivity,
    hcq, le_max_right _ _, ?_⟩
  intro P₁ P₂ hc₁ hc₂ hP₁ hP₂ hA3₁ hA3₂ hg0₁ hg₁ hg0₂ hg₂ ψ hψ0 hAm₁ hAm₂ rq Rq hd₁ hd₂ hrR hRq
    hv0₁ hv₁ hv0₂ hv₂ XA Xr Xj XG XI hXA hXr hXj hXG hXI nAd d0d dgd hRd nZ ngd d0q dgq hRdq nq ngq
    hdd ndd nA₁ nA₂n d0c₁ dgc₁ hRc₁ nZ₁ nzg₁ d0c₂ dgc₂ hRc₂ nZ₂ nzg₂ hsm₁ hsm₂ npd nH ndn₁ ndn₂ nL3
    T hT δ hδ0 hdat ρ SA M K Sφ Lφ J1 Xm mA mφ hSA hM hK hXm hmA hA2B hSφ hLφ hWφm hmφ hmX hJq
  have hT1 : 1 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hTb : T₀b ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTκ : κ ^ r⁻¹ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hur : T ^ (-r) ≤ κ⁻¹ := rpow_neg_le_inv hκ0 hr hTκ
  have hur0 : 0 ≤ T ^ (-r) := Real.rpow_nonneg hT0.le _
  have fin : ∀ {x : ℝ≥0∞} {y : ℝ}, x ≤ ENNReal.ofReal y → x ≠ ⊤ :=
    fun h => (h.trans_lt ENNReal.ofReal_lt_top).ne
  have hfj : ∑ j, slobNorm t (potDiff P₁ P₂ j) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun j _ => fin (npd j)
  -- thresholds
  set lam0 := T ^ (-1 : ℝ) with hlam0_def
  have hlam00 : 0 < lam0 := Real.rpow_pos_of_pos hT0 _
  set lamq := T ^ (-(r / 2)) with hlamq_def
  have hlamq0 : 0 < lamq := Real.rpow_pos_of_pos hT0 _
  set ηq := T ^ (-(cq / 2)) with hηq_def
  have hηq : 0 < ηq := Real.rpow_pos_of_pos hT0 _
  set lamφ := Real.sqrt Xm with hlamφ
  have hlamφ0 : 0 < lamφ := Real.sqrt_pos.2 hXm
  set ε0 := CA.toReal * ((6 : ℕ) * XA) + CQ.toReal * (T ^ (-r) * ((4 : ℕ) * Xr)) + lam0 with hε0_def
  have hε00 : 0 ≤ ε0 := by positivity
  set εq := CA.toReal * ((6 : ℕ) * (0 : ℝ)) + CQ.toReal * (T ^ (-r) * ((4 : ℕ) * Mc)) + lamq
    with hεq_def
  have hεq0 : 0 ≤ εq := by positivity
  set Sqd := Cq.toReal * (T ^ (-cq) * Mc) + ηq with hSqd_def
  have hSqd0 : 0 ≤ Sqd := by positivity
  set Sq := Cq.toReal * (T ^ (-cq) * ((2 : ℕ) * Mc)) + ηq with hSq_def
  have hSq0 : 0 ≤ Sq := by positivity
  set Xd := CA'.toReal * ((2 : ℕ) * e₀) + CQ'.toReal * (T ^ (-r) * ((4 : ℕ) * Mc)) +
    CZ.toReal * e₀ with hXd
  set ε := Xd + Xd + lam with hε_def
  have hε0 : 0 ≤ ε := by positivity
  have hCε : C * ε ≤ 1 / 2 := by
    have e : ε = 2 * ((2 * a' + z) * e₀) + 2 * (q' * T ^ (-r) * (4 * Mc)) + lam := by
      simp only [hε_def, hXd]; push_cast; ring
    rw [e]
    exact rate_small hC ha'0 hz0 hq'0 hMc hur
  set εj := CQj.toReal * (T ^ (-r) * ((10 : ℕ) * ((6 : ℕ) * Xj))) with hεj_def
  have hεj0 : 0 ≤ εj := by positivity
  set lg := (2 + Real.logb 2 T) ^ (1 / 3 : ℝ) with hlg
  have hlg0 : 0 ≤ lg := Real.rpow_nonneg (by
    have : 0 ≤ Real.logb 2 T := Real.logb_nonneg (by norm_num) hT1
    linarith) _
  set β := 2 * mA.toReal + Cq.toReal * ((4 : ℕ) * Mc) * T ^ (-(cq / 2)) +
    Cq.toReal * ((4 : ℕ) * Mc) * T ^ (-(cq / 2)) +
    σ * (c' * (lg * T ^ (-r)) * ((4 : ℕ) * Xr * lam0⁻¹ + (8 : ℕ) * Mc * lam⁻¹ +
      (4 : ℕ) * Mc * lamq⁻¹)) + lamφ with hβ_def
  set S := Real.sqrt (2 * SA + 2 * (Sq * M) ^ 2) with hS_def
  set η := (qEtaH P₁ P₂ K Sφ Lφ lamφ ρ).toReal + qEtaRs C T δ ε0 εq (Sqd * M) εj S M K J1 XG
    (magHDat P₁ P₂ * (ENNReal.ofReal M * ENNReal.ofReal M)).toReal with hη_def
  -- the inputs
  have hqA0 : ∀ j, slobNorm s (fun x => ((qOnly P₁).A j x : ℂ) - (qOnly P₂).A j x) ≤
      ENNReal.ofReal 0 := fun j => by rw [slobNorm_qOnly_A, ENNReal.ofReal_zero]
  have hD0 := habD0r_le_rate2 (lam0 := lam0) hCA hCQ hT0 hXA hXr hlam00.le nAd nZ ngd
  have hD0q := habD0r_le_rate2 (lam0 := lamq) hCA hCQ hT0 le_rfl hMc hlamq0.le hqA0 nq ngq
  have hSqdh := habSqd_le_rate (cq := cq) hCq hT0 hMc hηq.le ndd
  have hJ := habJ_le_rate (P₁ := P₁) (P₂ := P₂) hCQj hT0 npd
  have hDB : habDBr s t CA' CQ' CZ T P₁ d0c₁ dgc₁ + habDBr s t CA' CQ' CZ T P₂.negA d0c₂ dgc₂ +
      ENNReal.ofReal lam ≤ ENNReal.ofReal ε := by
    rw [hε_def, ENNReal.ofReal_add (by positivity) hlam0.le,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    · exact habDBr_le_rate hCA' hCQ' hCZ he₀0.le hT0 hMc hsm₁ nZ₁ nzg₁
    · exact habDBr_le_rate hCA' hCQ' hCZ he₀0.le hT0 hMc hsm₂ nZ₂ nzg₂
  have hSqh := habSq_le_rate (t := t) (cq := cq) hCq hT0 hMc hηq.le ndn₁ ndn₂
  have hβh : 2 * mA + 2 * (Cq * ENNReal.ofReal (T ^ (-cq)) *
          (dataNorm t P₁.g0 P₁.g + dataNorm t P₂.g0 P₂.g)) / ENNReal.ofReal ηq +
        4 * (Cq * ENNReal.ofReal (T ^ (-cq)) * dataNorm t (qDiffC P₁ P₂).g0 (qDiffC P₁ P₂).g) /
          ENNReal.ofReal ηq +
        (sph univ)⁻¹ * (C' * ENNReal.ofReal ((2 + Real.logb 2 T) ^ (1 / 3 : ℝ)) *
          ENNReal.ofReal (T ^ (-avgRate t))) *
          ((slobNorm t d0d + ∑ j, slobNorm t (dgd j)) / ENNReal.ofReal lam0 +
            ((slobNorm t d0c₁ + ∑ j, slobNorm t (dgc₁ j)) +
              (slobNorm t d0c₂ + ∑ j, slobNorm t (dgc₂ j))) / ENNReal.ofReal lam +
            (slobNorm t d0q + ∑ j, slobNorm t (dgq j)) / ENNReal.ofReal lamq) +
        mφ / ENNReal.ofReal lamφ ≤ ENNReal.ofReal β := by
    rw [hβ_def, ENNReal.ofReal_add (by positivity) hlamφ0.le,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hmA, ENNReal.ofReal_ofNat]
    gcongr
    · exact habBeta1_le_rate hCq hT0 hMc ndn₁ ndn₂
    · exact habBetaQd_le_rate hCq hT0 hMc ndd
    · exact habBeta2_le_rate_split hC' hT0 hMc hXr hlg0 hlam00 hlam0 hlamq0 nZ nZ₁ nZ₂ nq ngd nzg₁
        nzg₂ ngq
    · exact mphi_div_le hXm hmX
  have hqH := qEtaH_ne_top (P₁ := P₁) (P₂ := P₂) K Sφ Lφ lamφ ρ hg0₁ hg0₂ hg₁ hg₂
  have hR0 : 0 ≤ qEtaRs C T δ ε0 εq (Sqd * M) εj S M K J1 XG
      (magHDat P₁ P₂ * (ENNReal.ofReal M * ENNReal.ofReal M)).toReal := by
    have hJ10 : 0 ≤ J1 := (integral_nonneg fun _ => norm_nonneg _).trans (hJq 1)
    unfold qEtaRs qEtaR; positivity
  have hη0' : 0 ≤ η := add_nonneg ENNReal.toReal_nonneg hR0
  have hηh : qEtaH P₁ P₂ K Sφ Lφ lamφ ρ + ENNReal.ofReal (qEtaRs C T δ ε0 εq (Sqd * M) εj S M K J1 XG
      (magHDat P₁ P₂ * (ENNReal.ofReal M * ENNReal.ofReal M)).toReal) ≤ ENNReal.ofReal η := by
    rw [hη_def, ENNReal.ofReal_add ENNReal.toReal_nonneg hR0, ENNReal.ofReal_toReal hqH]
  have key := hBt hc₁ hc₂ hP₁ hP₂ hA3₁ hA3₂ hg0₁ hg₁ hg0₂ hg₂ hψ0 hAm₁ hAm₂ hd₁ hd₂ hrR hRq hv0₁ hv₁
    hv0₂ hv₂ (fun j => fin (nAd j)) hRd (fin nZ) (fun j => fin (ngd j)) hRdq (fin nq)
    (fun j => fin (ngq j)) (fun j => (hqA0 j).trans_lt ENNReal.ofReal_lt_top |>.ne) hdd
    (fun j => fin (nA₁ j)) (fun j => fin (nA₂n j)) hRc₁ (fin nZ₁) (fun j => fin (nzg₁ j)) hRc₂
    (fin nZ₂) (fun j => fin (nzg₂ j)) hfj (fin nH) hTb hηq hlam0 hlamφ0 hδ0 hSA hM hK hε00 hεj0
    hε0 hSq0 hXG hη0' hlam00 hlamq0 hεq0 hηq hSqd0 hdat hCε hA2B hSφ hLφ hWφm hmφ hJq hD0 hD0q
    hSqdh hJ hDB hSqh nL3 hβh hηh
  refine ⟨η, β, key, le_of_eq ?_, le_of_eq ?_⟩
  · have e1 : ε0 = CA.toReal * 6 * XA + CQ.toReal * 4 * (T ^ (-r) * Xr) + T ^ (-1 : ℝ) := by
      simp only [hε0_def, hlam0_def]; push_cast; ring
    have e2 : εq = CQ.toReal * 4 * (T ^ (-r) * Mc) + T ^ (-(r / 2)) := by
      simp only [hεq_def, hlamq_def]; push_cast; ring
    have e4 : εj = CQj.toReal * 60 * (T ^ (-r) * Xj) := by
      simp only [hεj_def]; push_cast; ring
    have e5 : Sq = Cq.toReal * (T ^ (-cq) * (2 * Mc)) + T ^ (-(cq / 2)) := by
      simp only [hSq_def, hηq_def]; push_cast; ring
    rw [hη_def, e1, e2, e4, hS_def, e5]
  · have i1 : lam0⁻¹ = T := by rw [hlam0_def, Real.rpow_neg_one, inv_inv]
    have i2 : lamq⁻¹ = T ^ (r / 2) := by rw [hlamq_def, Real.rpow_neg hT0.le, inv_inv]
    rw [hβ_def, i1, i2]; push_cast; ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticQRateSplit3D
