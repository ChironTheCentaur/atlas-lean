/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateRep3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepData3D

/-!
# Row c4 without `HabA2Sq`: the A1 rate corollary on the `A²` representation

`habStep2Bound_rate_a2` is `habStep2Bound_rate` with the named input `HabA2Sq` REMOVED (it is not
provable for `s < 1/2`). The three Step 0 / bilinear `q`-data are replaced inside the proof by the
data of the `A²` representation (`stepZeroRep_a2`, from `a2Rep`), and their `W^{t,3}` bounds come
from `‖Aⱼ‖_{L^{2r}} ≤ Mc` with `3/2 < r < 3`, `t < 2 − 3/r`, plus the norms already in
`HabRateNorms`. New plain hypotheses: `g₀, gⱼ` measurable and `‖Aⱼ‖_{L^{2r}} ≤ Mc`.
`HabA2Block` (A2's block export) stays a NAMED OPEN input.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateNoSq3D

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
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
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
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Rate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockRep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2StepZero3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateRep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepData3D

theorem slobNorm_neg (t : ℝ) (f : R3 → ℂ) : slobNorm t (fun x => -f x) = slobNorm t f := by
  have h := slobNorm_const_mul t (-1) f
  simp only [neg_one_mul, eNorm_neg, eNorm_one, one_mul] at h
  exact h

theorem slobNorm_conj (t : ℝ) (f : R3 → ℂ) : slobNorm t (fun x => conj (f x)) = slobNorm t f := by
  have h1 : eLpNorm (fun x => conj (f x)) 3 volume = eLpNorm f 3 volume := eLpNorm_conj f 3 volume
  have h2 : ∀ x y, ‖conj (f x) - conj (f y)‖ₑ = ‖f x - f y‖ₑ := fun x y => by
    rw [← map_sub, RCLike.eNorm_conj]
  simp only [slobNorm, h1, h2]

theorem slobNorm_sub_le {f g : R3 → ℂ} (hf : Measurable f) (hg : Measurable g) (t : ℝ) :
    slobNorm t (fun x => f x - g x) ≤ slobNorm t f + slobNorm t g := by
  have h := slobNorm_add_le' hf hg.neg t
  have e : (fun a => f a + (-g) a) = fun x => f x - g x := funext fun x => by
    simp [sub_eq_add_neg]
  rw [e, show (-g) = fun x => -g x from rfl, slobNorm_neg] at h
  exact h

theorem holderTriple_two_mul {r : ℝ} (hr : 0 < r) :
    ENNReal.HolderTriple (ENNReal.ofReal (2 * r)) (ENNReal.ofReal (2 * r)) (ENNReal.ofReal r) :=
  ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos hr,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring⟩

theorem eLpNorm_sq_le {a : R3 → ℂ} {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x => a x ^ 2) (ENNReal.ofReal r) volume ≤
      eLpNorm a (ENNReal.ofReal (2 * r)) volume * eLpNorm a (ENNReal.ofReal (2 * r)) volume := by
  have := holderTriple_two_mul hr
  have e : (fun x => a x ^ 2) = a • a := funext fun x => by simp [sq]
  rw [e]
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos (ENNReal.ofReal_pos.2 hr)

theorem eLpNorm_a2Sq_le {P₁ P₂ : MagPot} {r M : ℝ} (hr : 1 ≤ r) (hM : 0 ≤ M)
    (h₁ : ∀ j, eLpNorm (fun x => (P₁.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤ ENNReal.ofReal M)
    (h₂ : ∀ j, eLpNorm (fun x => (P₂.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤ ENNReal.ofReal M) :
    eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (6 * M ^ 2) := by
  have hr0 : 0 < r := by linarith
  have hr1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  have e : a2Sq P₁ P₂ = ∑ j, fun x => ((P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2) := funext fun x => by
    simp [a2Sq, Finset.sum_apply]
  have hb : ∀ j, eLpNorm (fun x => ((P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2)) (ENNReal.ofReal r)
      volume ≤ ENNReal.ofReal M * ENNReal.ofReal M + ENNReal.ofReal M * ENNReal.ofReal M := by
    intro j
    calc _ ≤ eLpNorm (fun x => (P₁.A j x : ℂ) ^ 2) (ENNReal.ofReal r) volume +
          eLpNorm (fun x => (P₂.A j x : ℂ) ^ 2) (ENNReal.ofReal r) volume := eLpNorm_sub_le hr1
      _ ≤ _ := add_le_add ((eLpNorm_sq_le hr0).trans (mul_le_mul' (h₁ j) (h₁ j)))
          ((eLpNorm_sq_le hr0).trans (mul_le_mul' (h₂ j) (h₂ j)))
  rw [e]
  calc _ ≤ ∑ j, eLpNorm (fun x => ((P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2)) (ENNReal.ofReal r)
        volume := eLpNorm_sum_le hr1
    _ ≤ ∑ _j : Fin 3, (ENNReal.ofReal M * ENNReal.ofReal M + ENNReal.ofReal M * ENNReal.ofReal M) :=
        Finset.sum_le_sum fun j _ => hb j
    _ = ENNReal.ofReal (6 * M ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_mul hM,
          ← ENNReal.ofReal_add (by positivity) (by positivity), nsmul_eq_mul,
          show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

theorem integrable_a2Sq' {P₁ P₂ : MagPot}
    (h₁ : ∀ j, Integrable (fun x => (P₁.A j x : ℂ) ^ 2))
    (h₂ : ∀ j, Integrable (fun x => (P₂.A j x : ℂ) ^ 2)) : Integrable (a2Sq P₁ P₂) :=
  integrable_finsetSum Finset.univ fun j _ => (h₁ j).sub (h₂ j)

theorem habRateNorms_mono {s t Mc Mc' : ℝ} (h : Mc ≤ Mc') {P₁ P₂ : MagPot}
    (hN : HabRateNorms s t Mc P₁ P₂) : HabRateNorms s t Mc' P₁ P₂ := by
  have e := ENNReal.ofReal_le_ofReal h
  obtain ⟨a, b, c, d, f, g, k, l, m, n, o, q⟩ := hN
  exact ⟨fun j => (a j).trans e, fun j => (b j).trans e, fun j => (c j).trans e,
    fun j => (d j).trans e, fun j => (f j).trans e, fun j => (g j).trans e, fun j => (k j).trans e,
    fun j => (l j).trans e, m.trans e, n.trans e, o.trans e, fun j => (q j).trans e⟩

/-- The pair hypotheses of `stepZeroRep_a2` from measurable, `1/2`-supported `A` in `L^{2r}`. -/
theorem a2Sq_inputs {P₁ P₂ : MagPot} {r M : ℝ} (hr : 1 ≤ r) (hM : 0 ≤ M)
    (hm₁ : ∀ j, Measurable (P₁.A j)) (hm₂ : ∀ j, Measurable (P₂.A j))
    (hs₁ : ∀ j x, 1 / 2 < ‖x‖ → P₁.A j x = 0) (hs₂ : ∀ j x, 1 / 2 < ‖x‖ → P₂.A j x = 0)
    (hi₁ : ∀ j, Integrable (fun x => (P₁.A j x : ℂ) ^ 2))
    (hi₂ : ∀ j, Integrable (fun x => (P₂.A j x : ℂ) ^ 2))
    (h₁ : ∀ j, eLpNorm (fun x => (P₁.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤ ENNReal.ofReal M)
    (h₂ : ∀ j, eLpNorm (fun x => (P₂.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤ ENNReal.ofReal M) :
    Measurable (a2Sq P₁ P₂) ∧ MemLp (a2Sq P₁ P₂) (ENNReal.ofReal r) volume ∧
      (∀ x, x ∉ Metric.closedBall (0 : R3) (1 / 2) → a2Sq P₁ P₂ x = 0) ∧
      Integrable (a2Sq P₁ P₂) ∧
      eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (6 * M ^ 2) :=
  have hb := eLpNorm_a2Sq_le hr hM h₁ h₂
  ⟨measurable_a2Sq hm₁ hm₂, hb.trans_lt ENNReal.ofReal_lt_top, a2Sq_far hs₁ hs₂,
    integrable_a2Sq' hi₁ hi₂, hb⟩

set_option maxHeartbeats 1000000 in
-- one declaration discharges the represented data of three pairs
set_option linter.unusedVariables false in
/-- **Row c4 without `HabA2Sq` (input `HabA2Block` OPEN).** As `habStep2Bound_rate`, with the named
input `HabA2Sq` removed: for every `r ∈ (3/2, 3)` with `t < 2 − 3/r`, the hypotheses
`‖A₁ⱼ‖_{L^{2r}}, ‖A₂ⱼ‖_{L^{2r}} ≤ Mc` and measurable `g₀, gⱼ` suffice; the `q`-data are traded for
the `A²` representation inside the proof. -/
theorem habStep2Bound_rate_a2 {s : ℝ} (h2 : 1 / 3 < s) (hs1 : s ≤ 1) {R₀ : ℝ} (hR₀ : R₀ < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {t : ℝ}, 0 < t → t < 1 →
    ∀ {r : ℝ}, 3 / 2 < r → r < 3 → t < 2 - 3 / r → ∀ {Mc : ℝ}, 0 ≤ Mc →
    ∃ C₁ C₂ c₀ c₁ T₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < c₀ ∧ 0 < c₁ ∧ 1 ≤ T₀ ∧
      ∀ {P₁ P₂ : MagPot} (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
        (hAs₁ : ∀ j x, 1 / 2 < ‖x‖ → P₁.A j x = 0) (hAs₂ : ∀ j x, 1 / 2 < ‖x‖ → P₂.A j x = 0)
        (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
        (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
        {ψ : R3 → ℂ} (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1)
        (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
        (hψb : ∀ x, ‖ψ x‖ ≤ 1)
        (hAm₁ : ∀ j, Measurable (P₁.A j)) (hAm₂ : ∀ j, Measurable (P₂.A j))
        {rq Rq : ℝ} (hd₁ : HabAqData 1 P₁.g0 P₁.g) (hd₂ : HabAqData 1 P₂.g0 P₂.g)
        (hrR : rq < Rq) (hRq : Rq ≤ 2)
        (hv0₁ : ∀ x, rq < ‖x‖ → P₁.g0 x = 0) (hv₁ : ∀ j x, rq < ‖x‖ → P₁.g j x = 0)
        (hv0₂ : ∀ x, rq < ‖x‖ → P₂.g0 x = 0) (hv₂ : ∀ j x, rq < ‖x‖ → P₂.g j x = 0)
        (hN : HabRateNorms s t Mc P₁ P₂)
        (hGm₁ : Measurable P₁.g0) (hgm₁ : ∀ j, Measurable (P₁.g j))
        (hGm₂ : Measurable P₂.g0) (hgm₂ : ∀ j, Measurable (P₂.g j))
        (hAr₁ : ∀ j, eLpNorm (fun x => (P₁.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤
          ENNReal.ofReal Mc)
        (hAr₂ : ∀ j, eLpNorm (fun x => (P₂.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤
          ENNReal.ofReal Mc)
        (hsm₁ : ∑ j, slobNorm s (fun x => (P₁.A j x : ℂ)) ≤ ENNReal.ofReal ε₀)
        (hsm₂ : ∑ j, slobNorm s (fun x => (P₂.negA.A j x : ℂ)) ≤ ENNReal.ofReal ε₀),
      ∀ {T : ℝ}, T₀ ≤ T → ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ Real.exp (-(8 * T)) → MagDataErrLe P₁ P₂ δ →
      ∀ {ρ SA M K : ℝ} {mA : ℝ≥0∞}, 0 ≤ SA → 0 ≤ M → 0 ≤ K → mA ≠ ⊤ →
      HabA2Block P₁ P₂ θ ψ (100 * T) T ρ SA M K Rq mA →
      ∃ η β : ℝ, HabStep2Bound (fun j => 𝓕 (potDiff P₁ P₂ j)) ρ η β ∧
        η ≤ C₁ * (1 + SA + M + K) ^ 2 * T ^ (-c₀) ∧ β ≤ 2 * mA.toReal + C₂ * T ^ (-c₁) := by
  obtain ⟨ε₀, hε₀, H⟩ := habStep2Bound_rate_rep h2 hs1 hR₀ hθ hθs
  refine ⟨ε₀, hε₀, fun {t} ht0 ht1 {r} hr hr3 htr {Mc} hMc => ?_⟩
  obtain ⟨C, hC, hrep⟩ := stepZeroRep_a2 hr hr3 ht0 htr
  set Mc' := C.toReal * (6 * Mc ^ 2) + 2 * Mc with hMc'
  have hX0 : 0 ≤ C.toReal * (6 * Mc ^ 2) := by positivity
  have hMc'0 : 0 ≤ Mc' := by positivity
  have hMM : Mc ≤ Mc' := by linarith
  obtain ⟨C₁, C₂, c₀, c₁, T₀, hC₁, hC₂, hc₀, hc₁, hT₀, HP⟩ := H ht0 ht1 hMc'0
  refine ⟨C₁, C₂, c₀, c₁, T₀, hC₁, hC₂, hc₀, hc₁, hT₀, ?_⟩
  intro P₁ P₂ hP₁ hP₂ hAs₁ hAs₂ hg0₁ hg₁ hg0₂ hg₂ ψ hψ1 hψ0 hψb hAm₁ hAm₂ rq Rq hd₁ hd₂ hrR hRq
    hv0₁ hv₁ hv0₂ hv₂ hN hGm₁ hgm₁ hGm₂ hgm₂ hAr₁ hAr₂ hsm₁ hsm₂
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have hN' := habRateNorms_mono hMM hN
  obtain ⟨_, ngd, _, _, _, ncg₁, ncg₂, _, _, ndn₁, ndn₂, _⟩ := hN
  have eM : ∀ {X Y : ℝ≥0∞}, X ≤ ENNReal.ofReal (6 * Mc ^ 2) → Y ≤ 2 * ENNReal.ofReal Mc →
      C * X + Y ≤ ENNReal.ofReal Mc' := fun {X Y} hX hY => by
    rw [hMc', ENNReal.ofReal_add hX0 (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hC, ENNReal.ofReal_mul (p := 2) (q := Mc) (by norm_num),
      ENNReal.ofReal_ofNat]
    exact add_le_add (mul_le_mul' le_rfl hX) hY
  have eM' : ∀ {X Y : ℝ≥0∞}, X ≤ ENNReal.ofReal (6 * Mc ^ 2) → Y ≤ 2 * ENNReal.ofReal Mc →
      Y + C * X ≤ ENNReal.ofReal Mc' := fun hX hY => by rw [add_comm]; exact eM hX hY
  have h2M : ∀ {Y : ℝ≥0∞}, Y ≤ ENNReal.ofReal Mc → Y ≤ 2 * ENNReal.ofReal Mc := fun h =>
    h.trans (by rw [two_mul]; exact le_self_add)
  have sg0₁ : slobNorm t P₁.g0 ≤ ENNReal.ofReal Mc := le_self_add.trans ndn₁
  have sg0₂ : slobNorm t P₂.g0 ≤ ENNReal.ofReal Mc := le_self_add.trans ndn₂
  -- the three pairs: `A` data
  have hAz : ∀ j, eLpNorm (fun x => (zeroPot.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤
      ENNReal.ofReal Mc := fun j => by simp [zeroPot]
  have hAn : ∀ j, eLpNorm (fun x => (P₂.negA.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤
      ENNReal.ofReal Mc := fun j => by
    have e : (fun x => (P₂.negA.A j x : ℂ)) = -(fun x => (P₂.A j x : ℂ)) :=
      funext fun x => by simp [MagPot.negA]
    rw [e, eLpNorm_neg]; exact hAr₂ j
  have hAsz : ∀ j x, 1 / 2 < ‖x‖ → zeroPot.A j x = 0 := fun _ _ _ => rfl
  have hAsn : ∀ j x, 1 / 2 < ‖x‖ → P₂.negA.A j x = 0 := fun j x hx => by
    simp [MagPot.negA, hAs₂ j x hx]
  have hAmz : ∀ j, Measurable (zeroPot.A j) := fun _ => measurable_const
  have hAmn : ∀ j, Measurable (P₂.negA.A j) := fun j => (hAm₂ j).neg
  have hIz : ∀ j, Integrable (fun x => (zeroPot.A j x : ℂ) ^ 2) := fun j => by simp [zeroPot]
  have hI₁ : ∀ j, Integrable (fun x => (P₁.A j x : ℂ) ^ 2) := fun j =>
    memLp_one_iff_integrable.1 (hP₁.memLp_A2 one_le_three_halves j)
  have hI₂ : ∀ j, Integrable (fun x => (P₂.A j x : ℂ) ^ 2) := fun j =>
    memLp_one_iff_integrable.1 (hP₂.memLp_A2 one_le_three_halves j)
  have hIn : ∀ j, Integrable (fun x => (P₂.negA.A j x : ℂ) ^ 2) := fun j => by
    simpa [MagPot.negA, neg_sq] using hI₂ j
  obtain ⟨fm, fr, f0, fi, fb⟩ := a2Sq_inputs hr1 hMc hAm₁ hAm₂ hAs₁ hAs₂ hI₁ hI₂ hAr₁ hAr₂
  obtain ⟨fm₁, fr₁, f0₁, fi₁, fb₁⟩ :=
    a2Sq_inputs (P₁ := conjPot P₁) (P₂ := zeroPot) hr1 hMc hAm₁ hAmz hAs₁ hAsz hI₁ hIz hAr₁ hAz
  obtain ⟨fm₂, fr₂, f0₂, fi₂, fb₂⟩ :=
    a2Sq_inputs (P₁ := conjPot P₂.negA) (P₂ := zeroPot) hr1 hMc hAmn hAmz hAsn hAsz hIn hIz hAn hAz
  -- the three pairs: `g` data
  have ig0₁ : Integrable P₁.g0 := memLp_one_iff_integrable.1 (hP₁.memLp_g0 one_le_three_halves)
  have ig0₂ : Integrable P₂.g0 := memLp_one_iff_integrable.1 (hP₂.memLp_g0 one_le_three_halves)
  have ig₁ : ∀ j, Integrable (P₁.g j) := fun j =>
    memLp_one_iff_integrable.1 (hP₁.memLp_g (by norm_num) j)
  have ig₂ : ∀ j, Integrable (P₂.g j) := fun j =>
    memLp_one_iff_integrable.1 (hP₂.memLp_g (by norm_num) j)
  have mc : ∀ {h : R3 → ℂ}, Measurable h → Measurable fun x => conj (h x) - (0 : ℂ) := fun hh =>
    (Complex.continuous_conj.measurable.comp hh).sub measurable_const
  have ic : ∀ {h : R3 → ℂ}, Integrable h → Integrable fun x => conj (h x) - (0 : ℂ) := fun hh =>
    (integrable_conj hh).sub (integrable_zero _ _ _)
  have sc : ∀ (h : R3 → ℂ), slobNorm t (fun x => conj (h x) - (0 : ℂ)) = slobNorm t h := fun h => by
    simp only [sub_zero]; exact slobNorm_conj t h
  obtain ⟨Rd, bd0, bdj⟩ := hrep fm fr f0 fi (ig0₁.sub ig0₂) (fun j => (ig₁ j).sub (ig₂ j))
    (hGm₁.sub hGm₂) (fun j => (hgm₁ j).sub (hgm₂ j))
  obtain ⟨Rc₁, bc0₁, bcj₁⟩ := hrep (P₁ := conjPot P₁) (P₂ := zeroPot) fm₁ fr₁ f0₁ fi₁ (ic ig0₁)
    (fun j => ic (ig₁ j)) (mc hGm₁) (fun j => mc (hgm₁ j))
  obtain ⟨Rc₂, bc0₂, bcj₂⟩ := hrep (P₁ := conjPot P₂.negA) (P₂ := zeroPot) fm₂ fr₂ f0₂ fi₂ (ic ig0₂)
    (fun j => ic (ig₂ j)) (mc hGm₂) (fun j => mc (hgm₂ j))
  intro T
  refine HP hP₁ hP₂ hAs₁ hAs₂ hg0₁ hg₁ hg0₂ hg₂ hψ1 hψ0 hψb hAm₁ hAm₂ hd₁ hd₂ hrR hRq hv0₁ hv₁ hv0₂
    hv₂ hN'
    Rd Rc₁ Rc₂ ⟨?_, fun j => ?_, ?_, fun j => ?_, ?_, fun j => ?_⟩ hsm₁ hsm₂
  · exact bd0.trans (eM fb ((slobNorm_sub_le hGm₁ hGm₂ t).trans (by
      rw [two_mul]; exact add_le_add sg0₁ sg0₂)))
  · exact (bdj j).trans (eM' fb (h2M (ngd j)))
  · exact bc0₁.trans (eM fb₁ (h2M (by
      change slobNorm t (fun x => conj (P₁.g0 x) - (0 : ℂ)) ≤ _
      rw [sc]; exact sg0₁)))
  · exact (bcj₁ j).trans (eM' fb₁ (h2M (by
      change slobNorm t (fun x => conj (P₁.g j x) - (0 : ℂ)) ≤ _
      simp only [sub_zero]; exact ncg₁ j)))
  · exact bc0₂.trans (eM fb₂ (h2M (by
      change slobNorm t (fun x => conj (P₂.g0 x) - (0 : ℂ)) ≤ _
      rw [sc]; exact sg0₂)))
  · exact (bcj₂ j).trans (eM' fb₂ (h2M (by
      change slobNorm t (fun x => conj (P₂.g j x) - (0 : ℂ)) ≤ _
      simp only [sub_zero]; exact ncg₂ j)))

end MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateNoSq3D
