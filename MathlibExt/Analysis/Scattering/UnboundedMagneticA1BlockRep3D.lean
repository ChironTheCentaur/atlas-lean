/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockUnif3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2StepZero3D

/-!
# A1 block theorem with the `q`-parts on represented data

`habStep2Bound_block_unif` pairs the Step 0 and bilinear `q`-parts with the data
`stepZeroD0 = Σ Aⱼ² + g₀` and needs their `W^{t,3}` norms; for `A ∈ W^{s,3}`, `s < 1/2`, the
`A²` part need not be in `L³`. Here the three `q`-parts take any data `(d₀, d)` that pair with
`(u, conj v)` exactly as the original data do (`StepZeroRep`; the `A²` representation `a2Rep`
supplies them, `UnboundedMagneticA2StepZero3D.u2Pair_a2Rep`), and the block theorem is re-issued
with the norms of those data in place of the `stepZeroD0` norms. The proofs are those of
`UnboundedMagneticA1BlockUnif3D` with the data replaced.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockRep3D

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
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2StepZero3D

/-- `(d₀, d)` represent the Step 0 `q`-data of the pair: both integrable, and the U2 pairing
against every `(u, v)` is unchanged. -/
def StepZeroRep (P₁ P₂ : MagPot) (d0 : R3 → ℂ) (dg : Fin 3 → R3 → ℂ) : Prop :=
  Integrable d0 ∧ (∀ j, Integrable (dg j)) ∧ ∀ u v : 𝓢(R3, ℂ),
    u2Pair (stepZeroD0 P₁ P₂) (fun j x => P₁.g j x - P₂.g j x) u v = u2Pair d0 dg u v

theorem habStepZeroSmall_of_lemmas_rep {a s : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (hs1 : s ≤ 1) :
    ∃ CA : ℝ≥0∞, CA ≠ ⊤ ∧ ∀ {t : ℝ}, 0 < t → t < 1 → ∃ CQ : ℝ≥0∞, CQ ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ →
      ∀ {J0 : ℕ},
      1 ≤ habLev τ J0 → habLev τ J0 ≤ 2 → ∀ {K : ℕ}, τ ≤ (2 : ℝ) ^ K →
      (2 : ℝ) ^ K ≤ 2 * τ → ∀ {P₁ P₂ : MagPot}, MagIntCoeff P₁ → MagIntCoeff P₂ →
      (∀ j, slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x) ≠ ⊤) →
      ∀ {d0 : R3 → ℂ} {dg : Fin 3 → R3 → ℂ}, StepZeroRep P₁ P₂ d0 dg →
      slobNorm t d0 ≠ ⊤ → (∀ j, slobNorm t (dg j) ≠ ⊤) → ∀ F : HabFrame,
      HabStepZeroSmall τ F P₁ P₂
        ((2 * ∑ j, CA * slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x) +
          (CQ * ENNReal.ofReal (τ ^ (-avgRate t)) * (slobNorm t d0 + ∑ j, slobNorm t (dg j)) +
          ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ J0 K (habE j) (dg j) F)) ^ 2) := by
  obtain ⟨CA, hCA, hU1⟩ := habU1_grad_slobNorm ha14 ha3 h1 h2 hs1
  refine ⟨CA, hCA, fun {t} ht0 ht1 => ?_⟩
  obtain ⟨CQ, hCQ, _C', _hC', hU2⟩ := habU2a_avg ht0 ht1
  refine ⟨CQ, hCQ, fun hτ8 J0 hJ1 hJ2 K hK1 hK2 P₁ P₂ hP₁ hP₂ hH d0 dg hrep hd0 hd F => ?_⟩
  refine habStepZeroSmall_of_U1_U2 hP₁ hP₂ (fun j => CA * slobNorm s
    (fun x => (P₁.A j x : ℂ) - P₂.A j x)) _ (fun G _ j u w => ?_) (fun u v => ?_)
  · exact hU1 hτ8 G ((hP₁.A j).sub (hP₂.A j)) (hH j) j u w
  · rw [hrep.2.2 u v]
    exact (hU2 hτ8 hJ1 hJ2 hK1 hK2 hrep.1 hrep.2.1 hd0 hd).1 F u v

theorem habMagBilinSmall_of_lemmas_rep {a s : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (hs1 : s ≤ 1) :
    ∃ CA : ℝ≥0∞, CA ≠ ⊤ ∧ ∃ CZ : ℝ≥0∞, CZ ≠ ⊤ ∧ ∀ {t : ℝ}, 0 < t → t < 1 →
    ∃ CQ : ℝ≥0∞, CQ ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ →
      ∀ {J0 : ℕ}, 1 ≤ habLev τ J0 → habLev τ J0 ≤ 2 → ∀ {K : ℕ}, τ ≤ (2 : ℝ) ^ K →
      (2 : ℝ) ^ K ≤ 2 * τ → ∀ {P : MagPot}, MagIntCoeff P →
      (∀ j, slobNorm s (fun x => (P.A j x : ℂ)) ≠ ⊤) →
      ∀ {d0 : R3 → ℂ} {dg : Fin 3 → R3 → ℂ}, StepZeroRep (conjPot P) zeroPot d0 dg →
      slobNorm t d0 ≠ ⊤ → (∀ j, slobNorm t (dg j) ≠ ⊤) → ∀ F : HabFrame,
      HabMagBilinSmall τ F P
        ((2 * ∑ j, CA * slobNorm s (fun x => (P.A j x : ℂ)) +
          (CQ * ENNReal.ofReal (τ ^ (-avgRate t)) * (slobNorm t d0 + ∑ j, slobNorm t (dg j)) +
          ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ J0 K (habE j) (dg j) F) +
          CZ * ∑ j, slobNorm s (fun x => (P.A j x : ℂ))) ^ 2) := by
  obtain ⟨CA, hCA, hlem'⟩ := habStepZeroSmall_of_lemmas_rep ha14 ha3 h1 h2 hs1
  obtain ⟨C, hC, hU⟩ := habU1_full_tau ha14 ha3 h1 h2 hs1
  refine ⟨CA, hCA, 4 * C, ENNReal.mul_ne_top (by simp) hC, fun {t} ht0 ht1 => ?_⟩
  obtain ⟨CQ, hCQ, hlem⟩ := hlem' ht0 ht1
  refine ⟨CQ, hCQ, fun {τ} hτ8 J0 hJ1 hJ2 K hK1 hK2 P hP hA d0 dg hrep hd0 hg F => ?_⟩
  have hAe : ∀ j, (fun x => ((conjPot P).A j x : ℂ) - (zeroPot.A j x : ℂ)) =
      fun x => (P.A j x : ℂ) := fun j => by funext x; simp [conjPot, zeroPot]
  have hsz := hlem hτ8 hJ1 hJ2 hK1 hK2 (magIntCoeff_conjPot hP) magIntCoeff_zeroPot
    (fun j => by rw [hAe]; exact hA j) hrep hd0 hg F
  simp only [hAe] at hsz
  set ε₀ := 2 * ∑ j, CA * slobNorm s (fun x => (P.A j x : ℂ)) +
    (CQ * ENNReal.ofReal (τ ^ (-avgRate t)) * (slobNorm t d0 + ∑ j, slobNorm t (dg j)) +
    ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ J0 K (habE j) (dg j) F)
  intro u v
  set Xu := habX τ F (1 / 2) u
  set Xv := habX τ F.neg (1 / 2) v
  set M := Xu ^ (1 / 2 : ℝ) * Xv ^ (1 / 2 : ℝ)
  have hM : M ^ 2 = Xu * Xv := by
    simp only [M, mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hS : ‖∫ x, stepZeroIntegrand (conjPot P) zeroPot u (sGrad u) v (sGrad v) x‖ₑ ≤ ε₀ * M := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    refine (hsz u v).trans (le_of_eq ?_)
    rw [mul_pow, hM, mul_assoc]
  have hv : habX τ F (1 / 2) (schwartzConj v) = Xv := by
    have := habX_neg_schwartzConj τ F.neg (1 / 2) v
    rwa [habFrame_neg_neg] at this
  have hτ0 : 0 ≤ τ := by linarith
  have hZ : ∀ j, ‖2 * Complex.I * conj (habZeta τ F j) * ∫ x, (P.A j x : ℂ) * (u x * v x)‖ₑ ≤
      4 * C * slobNorm s (fun x => (P.A j x : ℂ)) * M := by
    intro j
    have h := hU hτ8 F (hP.A j) (hA j) u (schwartzConj v)
    rw [hv] at h
    have e : (∫ x, (P.A j x : ℂ) * (u x * v x)) =
        ∫ x, (P.A j x : ℂ) * u x * conj (schwartzConj v x) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [schwartzConj_apply, Complex.conj_conj]; ring
    have hz : ‖2 * Complex.I * conj (habZeta τ F j)‖ₑ ≤ 4 * ENNReal.ofReal τ := by
      rw [← ofReal_norm, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_I, mul_one]
      have := norm_habZeta_le τ F j
      rw [abs_of_nonneg hτ0] at this
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : ‖(2 : ℂ)‖ = 2 := by simp
      rw [this]; linarith
    rw [eNorm_mul, e]
    calc ‖2 * Complex.I * conj (habZeta τ F j)‖ₑ *
          ‖∫ x, (P.A j x : ℂ) * u x * conj (schwartzConj v x)‖ₑ
        ≤ 4 * ENNReal.ofReal τ * ‖∫ x, (P.A j x : ℂ) * u x * conj (schwartzConj v x)‖ₑ := by
          gcongr
      _ = 4 * (ENNReal.ofReal τ * ‖∫ x, (P.A j x : ℂ) * u x * conj (schwartzConj v x)‖ₑ) := by
          ring
      _ ≤ 4 * (C * slobNorm s (fun x => (P.A j x : ℂ)) * M) := by gcongr
      _ = _ := by ring
  have hsum : ‖∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x‖ₑ ≤
      (ε₀ + 4 * C * ∑ j, slobNorm s (fun x => (P.A j x : ℂ))) * M := by
    rw [integral_magBilin_split τ F hP]
    refine (eNorm_add_le _ _).trans ?_
    refine (add_le_add hS ((eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hZ j))).trans
      (le_of_eq ?_)
    rw [Finset.mul_sum, ← Finset.sum_mul, ← add_mul]
  calc ‖∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x‖ₑ ^ 2
      ≤ ((ε₀ + 4 * C * ∑ j, slobNorm s (fun x => (P.A j x : ℂ))) * M) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, hM, ← mul_assoc, mul_assoc (4 : ℝ≥0∞)]

/-- `habD0` with the represented data `(d₀, d)`. -/
def habD0r (s t : ℝ) (CA CQ : ℝ≥0∞) (T : ℝ) (P₁ P₂ : MagPot) (d0 : R3 → ℂ)
    (dg : Fin 3 → R3 → ℂ) : ℝ≥0∞ :=
  2 * ∑ j, CA * slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x) +
    CQ * ENNReal.ofReal (T ^ (-avgRate t)) * (slobNorm t d0 + ∑ j, slobNorm t (dg j))

/-- `habDB` with the represented data `(d₀, d)`. -/
def habDBr (s t : ℝ) (CA CQ CZ : ℝ≥0∞) (T : ℝ) (P : MagPot) (d0 : R3 → ℂ)
    (dg : Fin 3 → R3 → ℂ) : ℝ≥0∞ :=
  2 * ∑ j, CA * slobNorm s (fun x => (P.A j x : ℂ)) +
    CQ * ENNReal.ofReal (T ^ (-avgRate t)) * (slobNorm t d0 + ∑ j, slobNorm t (dg j)) +
    CZ * ∑ j, slobNorm s (fun x => (P.A j x : ℂ))

set_option linter.unusedVariables false in
/-- **A1 block theorem, `t`-uniform bilinear constants (A2's input OPEN).** As
`habStep2Bound_block`, but `C`, `CA'`, `CZ` are chosen before `t`, so the smallness of `A` can be
fixed from `s` alone (Theorem A picks `ε₀` before `t`).

 For potentials in the class, on every block
`[T, 2T]` with `T ≥ T₀`: if A2's block input `HabA2Block` holds (OPEN) and the smallness
`C ε ≤ 1/2` holds, then `HabStep2Bound (𝓕 (A₁ − A₂)) ρ η β` with the explicit
`η = habEta C T δ ε₀ εj S M K I E G`, `S = √(2 S_A + 2 (S_q M)²)`, `I = D_H M²`, and `β`
bounding the measures of the bad sets: A2's, the two `q`-part sets of `habSrcQ_good`, and the
three frame-term sets (thresholds `1, λ, λ`). The constants are chosen before the pair: they
depend only on `s, t, a, R₀, θ`. (The binder names in the statement are documentation only.) -/
theorem habStep2Bound_block_rep {s a : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (hs1 : s ≤ 1)
    {R₀ : ℝ} (hR₀ : R₀ < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ CA' CZ : ℝ≥0∞, CA' ≠ ⊤ ∧ CZ ≠ ⊤ ∧ ∀ {t : ℝ}, 0 < t → t < 1 →
    ∃ CA CQ CQ' CQj C' Cq : ℝ≥0∞, CA ≠ ⊤ ∧ CQ ≠ ⊤ ∧ CQ' ≠ ⊤ ∧ CQj ≠ ⊤ ∧ C' ≠ ⊤ ∧ Cq ≠ ⊤ ∧
    ∃ cq T₀ : ℝ, 0 < cq ∧ 8 ≤ T₀ ∧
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
        (hfA : ∀ j, slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x) ≠ ⊤)
        {d0d : R3 → ℂ} {dgd : Fin 3 → R3 → ℂ} (hRd : StepZeroRep P₁ P₂ d0d dgd)
        (hfd0 : slobNorm t d0d ≠ ⊤) (hfg : ∀ j, slobNorm t (dgd j) ≠ ⊤)
        (hfA₁ : ∀ j, slobNorm s (fun x => (P₁.A j x : ℂ)) ≠ ⊤)
        (hfA₂ : ∀ j, slobNorm s (fun x => (P₂.negA.A j x : ℂ)) ≠ ⊤)
        {d0c₁ : R3 → ℂ} {dgc₁ : Fin 3 → R3 → ℂ} (hRc₁ : StepZeroRep (conjPot P₁) zeroPot d0c₁ dgc₁)
        (hfc₁ : slobNorm t d0c₁ ≠ ⊤) (hfcg₁ : ∀ j, slobNorm t (dgc₁ j) ≠ ⊤)
        {d0c₂ : R3 → ℂ} {dgc₂ : Fin 3 → R3 → ℂ}
        (hRc₂ : StepZeroRep (conjPot P₂.negA) zeroPot d0c₂ dgc₂)
        (hfc₂ : slobNorm t d0c₂ ≠ ⊤) (hfcg₂ : ∀ j, slobNorm t (dgc₂ j) ≠ ⊤)
        (hfj : ∑ j, slobNorm t (potDiff P₁ P₂ j) ≠ ⊤) (hD : stepZeroHDat P₁ P₂ ≠ ⊤),
      ∀ {T : ℝ}, T₀ ≤ T → ∀ {ρ δ ηq lam SA M K ε₀ εj ε Sq E G β : ℝ} {mA : ℝ≥0∞},
      0 < ηq → 0 < lam → 0 ≤ δ → 0 ≤ SA → 0 ≤ M → 0 ≤ K → 0 ≤ ε₀ → 0 ≤ εj → 0 ≤ ε →
      0 ≤ Sq → 0 ≤ E → 0 ≤ G →
      MagDataErrLe P₁ P₂ δ → C * ε ≤ 1 / 2 →
      HabA2Block P₁ P₂ θ ψ (100 * T) T ρ SA M K Rq mA →
      habD0r s t CA CQ T P₁ P₂ d0d dgd + 1 ≤ ENNReal.ofReal ε₀ →
      CQj * ENNReal.ofReal (T ^ (-avgRate t)) *
          ((1 + 9 ^ (1 / 3 : ℝ)) * (2 * ∑ j, slobNorm t (potDiff P₁ P₂ j))) ≤
        ENNReal.ofReal εj →
      habDBr s t CA' CQ' CZ T P₁ d0c₁ dgc₁ + habDBr s t CA' CQ' CZ T P₂.negA d0c₂ dgc₂ + ENNReal.ofReal lam ≤
        ENNReal.ofReal ε →
      Cq * ENNReal.ofReal (T ^ (-cq)) * (dataNorm t P₁.g0 P₁.g + dataNorm t P₂.g0 P₂.g) +
          ENNReal.ofReal ηq ≤ ENNReal.ofReal Sq →
      2 * volume (closedBall (0 : R3) 1) ^ (2 / 3 : ℝ) *
          ∑ j, (kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) *
            ENNReal.ofReal ((100 * T) ^ (-s)) *
            (MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D.slobD s
                (fun x => (P₁.A j x : ℂ)) ^ (1 / 3 : ℝ) +
              MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D.slobD s
                (fun x => (P₂.A j x : ℂ)) ^ (1 / 3 : ℝ))) ≤
        ENNReal.ofReal E →
      2 * ∑ j, eLpNorm (potDiff P₁ P₂ j) 3 volume ≤ ENNReal.ofReal G →
      2 * mA + 2 * (Cq * ENNReal.ofReal (T ^ (-cq)) *
          (dataNorm t P₁.g0 P₁.g + dataNorm t P₂.g0 P₂.g)) / ENNReal.ofReal ηq +
        (sph univ)⁻¹ * (C' * ENNReal.ofReal ((2 + Real.logb 2 T) ^ (1 / 3 : ℝ)) *
          ENNReal.ofReal (T ^ (-avgRate t))) *
          ((slobNorm t d0d + ∑ j, slobNorm t (dgd j)) +
            ((slobNorm t d0c₁ + ∑ j, slobNorm t (dgc₁ j)) +
              (slobNorm t d0c₂ + ∑ j, slobNorm t (dgc₂ j))) / ENNReal.ofReal lam) ≤
        ENNReal.ofReal β →
      HabStep2Bound (fun j => 𝓕 (potDiff P₁ P₂ j)) ρ
        (habEta C T δ ε₀ εj (Real.sqrt (2 * SA + 2 * (Sq * M) ^ 2)) M K
          (stepZeroHDat P₁ P₂ * (ENNReal.ofReal M * ENNReal.ofReal M)).toReal E G) β := by
  have hR' : R₀ < 1 := hR₀
  obtain ⟨C, hC, hJ⟩ := exists_habJ_le_small_unif hR' hθ hθs
  obtain ⟨CA', hCA', CZ, hCZ, hlemB'⟩ := habMagBilinSmall_of_lemmas_rep ha14 ha3 h1 h2 hs1
  refine ⟨C, hC, CA', CZ, hCA', hCZ, fun {t} ht0 ht1 => ?_⟩
  obtain ⟨CA, hCA, hlem0'⟩ := habStepZeroSmall_of_lemmas_rep ha14 ha3 h1 h2 hs1
  obtain ⟨CQ, hCQ, hlem0⟩ := hlem0' ht0 ht1
  obtain ⟨CQ', hCQ', hlemB⟩ := hlemB' ht0 ht1
  obtain ⟨CQj, hCQj, hlemJ⟩ := habStepZeroSmall_jPot ha14 ha3 h1 h2 hs1 ht0 ht1
  obtain ⟨C', hC'', hZav⟩ := lintegral_rot_zDer_le ht0 ht1
  obtain ⟨Cq, hCq, cq, hcq, Tq, _hTq, hQ⟩ := habSrcQ_good ht0 ht1.le
  have hR : R₀ < 1 := hR'
  obtain ⟨J0f, hJ0f⟩ := exists_cut_fun
  obtain ⟨Kf, hKf⟩ := exists_dyadic_fun
  refine ⟨CA, CQ, CQ', CQj, C', Cq, hCA, hCQ, hCQ', hCQj, hC'', hCq, cq, max Tq 8, hcq,
    le_max_right _ _, ?_⟩
  intro P₁ P₂ hP₁ hP₂ hAs₁ hAs₂ hg0₁ hg₁ hg0₂ hg₂ ψ hψ1 hψ0 hψb hAm₁ hAm₂ rq Rq hd₁ hd₂ hrR hRq hv0₁ hv₁
    hv0₂ hv₂ hfA d0d dgd hRd hfd0 hfg hfA₁ hfA₂ d0c₁ dgc₁ hRc₁ hfc₁ hfcg₁ d0c₂ dgc₂ hRc₂ hfc₂ hfcg₂
    hfj hD T hT ρ δ ηq lam SA M K ε₀ εj ε Sq
    E G β mA hηq hlam hδ hSA hM hK hε₀0 hεj0 hε0 hSq0
    hE0 hG0 hdat hCε hA2 hε₀ hεj hε hSq hE hG hβ
  have hT8 : 8 ≤ T := (le_max_right _ _).trans hT
  have hTq : Tq ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hc0 : 0 ≤ avgRate t := (avgRate_pos ht0).le
  obtain ⟨BadA, hBAm, hBAμ, hBA⟩ := hA2
  have hθR : ∀ x ∈ ball (0 : R3) Rq, θ x = 1 := fun x hx => hθ x (ball_subset_ball hRq hx)
  have hη0 : ENNReal.ofReal ηq ≠ 0 := (ENNReal.ofReal_pos.2 hηq).ne'
  obtain ⟨BadQ1, hB1m, hB1μ, hB1⟩ :=
    hQ stdHabFrame hP₁.magIntCoeff le_rfl hd₁ hrR hv0₁ hv₁ hθR hTq hη0
  obtain ⟨BadQ2, hB2m, hB2μ, hB2⟩ :=
    hQ stdHabFrame.neg (magCoeff_negA hP₂).magIntCoeff le_rfl hd₂ hrR hv0₂ hv₂ hθR hTq hη0
  -- the `(τ, U)` families
  set D₁ := dataNorm t P₁.g0 P₁.g
  set D₂ := dataNorm t P₂.g0 P₂.g
  set cT := Cq * ENNReal.ofReal (T ^ (-cq))
  let Z : Fin 3 → ℝ → Rot → ℝ≥0∞ := ![badZ BadA, badZ BadQ1, badZ BadQ2]
  let m : Fin 3 → ℝ≥0∞ := ![mA, cT * D₁ / ENNReal.ofReal ηq, cT * D₂ / ENNReal.ofReal ηq]
  have hZm : ∀ i, Measurable (Function.uncurry (Z i)) := by
    intro i; fin_cases i
    exacts [measurable_badZ hBAm, measurable_badZ hB1m, measurable_badZ hB2m]
  have hmZ : ∀ i, ∫⁻ τ in Icc T (2 * T), ∫⁻ U, Z i τ U ∂rotRho ≤ ENNReal.ofReal T * m i := by
    intro i; fin_cases i
    · exact lintegral_badZ_le hBAm hBAμ
    · exact lintegral_badZ_le hB1m (hB1μ.trans (le_of_eq (mul_div_assoc _ _ _)))
    · exact lintegral_badZ_le hB2m (hB2μ.trans (le_of_eq (mul_div_assoc _ _ _)))
  -- the per-`τ` frame-term families
  let gd : Fin 3 → R3 → ℂ := dgd
  let gc₁ : Fin 3 → R3 → ℂ := dgc₁
  let gc₂ : Fin 3 → R3 → ℂ := dgc₂
  let w : Fin 3 → ℝ → Rot → ℝ≥0∞ := ![
    fun τ U => ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ (J0f τ) (Kf τ) (habE j) (gd j)
      (rotHabFrame U),
    fun τ U => ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ (J0f τ) (Kf τ) (habE j) (gc₁ j)
      (rotHabFrame U),
    fun τ U => ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ (J0f τ) (Kf τ) (habE j) (gc₂ j)
      (rotHabFrame U).neg]
  let W : Fin 3 → ℝ → Rot → ℝ≥0∞ := fun k τ U => if 8 ≤ τ then w k τ U else 0
  set Wc := (sph univ)⁻¹ * (C' * ENNReal.ofReal ((2 + Real.logb 2 T) ^ (1 / 3 : ℝ)) *
    ENNReal.ofReal (T ^ (-avgRate t)))
  set Dd := slobNorm t d0d + ∑ j, slobNorm t (gd j)
  set Dc₁ := slobNorm t d0c₁ + ∑ j, slobNorm t (gc₁ j)
  set Dc₂ := slobNorm t d0c₂ + ∑ j, slobNorm t (gc₂ j)
  let m' : Fin 3 → ℝ≥0∞ := ![Wc * Dd, Wc * Dc₁, Wc * Dc₂]
  let L' : Fin 3 → ℝ≥0∞ := ![1, ENNReal.ofReal lam, ENNReal.ofReal lam]
  have hIP₁ := hP₁.magIntCoeff
  have hIP₂ := hP₂.magIntCoeff
  have hint0 : Integrable d0d := hRd.1
  have hgd : ∀ j, Integrable (gd j) := hRd.2.1
  have hgc₁ : ∀ j, Integrable (gc₁ j) := hRc₁.2.1
  have hgc₂ : ∀ j, Integrable (gc₂ j) := hRc₂.2.1
  have hav : ∀ τ ∈ Icc T (2 * T), 8 ≤ τ ∧ 1 ≤ habLev τ (J0f τ) ∧ habLev τ (J0f τ) ≤ 2 ∧
      τ ≤ (2 : ℝ) ^ Kf τ ∧ (2 : ℝ) ^ Kf τ ≤ 2 * τ ∧
      ENNReal.ofReal (((J0f τ : ℝ) + 1) ^ (1 / 3 : ℝ)) * ENNReal.ofReal (τ ^ (-avgRate t)) ≤
        ENNReal.ofReal ((2 + Real.logb 2 T) ^ (1 / 3 : ℝ)) *
          ENNReal.ofReal (T ^ (-avgRate t)) := by
    intro τ hτ
    have hτ8 : 8 ≤ τ := hT8.trans hτ.1
    obtain ⟨hJ1, hJ2⟩ := hJ0f τ hτ8
    obtain ⟨hK1, hK2⟩ := hKf τ (by linarith)
    refine ⟨hτ8, hJ1, hJ2, hK1, hK2, ?_⟩
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
    · exact Real.rpow_le_rpow (by positivity) (cut_le_log (by linarith) hτ.2 hJ1)
        (by norm_num)
    · exact Real.rpow_le_rpow_of_nonpos hT0 hτ.1 (by linarith)
  have hWm : ∀ k τ, Measurable (W k τ) := by
    intro k τ
    by_cases hτ : 8 ≤ τ
    · simp only [W, hτ, ite_true]
      have hτ0 : 0 < τ := by linarith
      fin_cases k
      · exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
          (measurable_zDerS hτ0 _ _ (habE j) (hgd j)).comp measurable_frameDir_rot)
      · exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
          (measurable_zDerS hτ0 _ _ (habE j) (hgc₁ j)).comp measurable_frameDir_rot)
      · exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
          (measurable_zDerS hτ0 _ _ (habE j) (hgc₂ j)).comp measurable_frameDir_rot_neg)
    · simp only [W, hτ, ite_false]
      exact measurable_const
  have hmW : ∀ k, ∀ τ ∈ Icc T (2 * T), ∫⁻ U, W k τ U ∂rotRho ≤ m' k := by
    intro k τ hτ
    obtain ⟨hτ8, hJ1, hJ2, hK1, hK2, hmon⟩ := hav τ hτ
    simp only [W, hτ8, ite_true]
    have key : ∀ X : ℝ≥0∞, (sph univ)⁻¹ * (C' * ENNReal.ofReal (((J0f τ : ℝ) + 1) ^ (1 / 3 : ℝ)) *
        ENNReal.ofReal (τ ^ (-avgRate t)) * X) ≤ Wc * X := fun X => by
      simp only [Wc]
      calc (sph univ)⁻¹ * (C' * ENNReal.ofReal (((J0f τ : ℝ) + 1) ^ (1 / 3 : ℝ)) *
            ENNReal.ofReal (τ ^ (-avgRate t)) * X) =
            (sph univ)⁻¹ * (C' * (ENNReal.ofReal (((J0f τ : ℝ) + 1) ^ (1 / 3 : ℝ)) *
              ENNReal.ofReal (τ ^ (-avgRate t)))) * X := by ring
        _ ≤ (sph univ)⁻¹ * (C' * (ENNReal.ofReal ((2 + Real.logb 2 T) ^ (1 / 3 : ℝ)) *
              ENNReal.ofReal (T ^ (-avgRate t)))) * X := by gcongr
        _ = _ := by ring
    fin_cases k
    · exact (hZav hτ8 hJ1 hJ2 hK1 hK2 hint0 hgd hfd0 hfg).2.2.1.trans (key _)
    · exact (hZav hτ8 hJ1 hJ2 hK1 hK2 hRc₁.1 hgc₁ hfc₁ hfcg₁).2.2.1.trans (key _)
    · exact (hZav hτ8 hJ1 hJ2 hK1 hK2 hRc₂.1 hgc₂ hfc₂
        hfcg₂).2.2.2.trans (key _)
  have hβ' : ∑ i, m i / 2⁻¹ + ∑ k, m' k / L' k ≤ ENNReal.ofReal β := by
    refine le_trans (le_of_eq ?_) hβ
    simp only [m, m', L', Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv, inv_inv, inv_one,
      mul_one]
    ring
  have hpm : ∀ j, Measurable (potDiff P₁ P₂ j) := fun j =>
    (Complex.measurable_ofReal.comp (hAm₁ j)).sub (Complex.measurable_ofReal.comp (hAm₂ j))
  refine habStep2Bound_of_good2 hT0 Z hZm m (fun _ => 2⁻¹) (fun _ => by norm_num)
    (fun _ => by norm_num) hmZ W hWm m' L' ?_ ?_ hmW _ hβ' ?_
  · intro k; fin_cases k <;> simp [L', hlam]
  · intro k; fin_cases k <;> simp [L']
  intro τ hτ r hr U hZ hW
  obtain ⟨hτ8, hJ1, hJ2, hK1, hK2, -⟩ := hav τ hτ
  have hnA : (τ, U) ∉ BadA := notMem_of_badZ_le (Bad := BadA) (hZ 0)
  have hn1 : (τ, U) ∉ BadQ1 := notMem_of_badZ_le (Bad := BadQ1) (hZ 1)
  have hn2 : (τ, U) ∉ BadQ2 := notMem_of_badZ_le (Bad := BadQ2) (hZ 2)
  have hW1 : ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ (J0f τ) (Kf τ) (habE j) (gd j)
      (rotHabFrame U) ≤ 1 := by
    have h := hW 0; simp only [W, hτ8, ite_true] at h; exact h
  have hW2 : ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ (J0f τ) (Kf τ) (habE j) (gc₁ j)
      (rotHabFrame U) ≤ ENNReal.ofReal lam := by
    have h := hW 1; simp only [W, hτ8, ite_true] at h; exact h
  have hW3 : ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ (J0f τ) (Kf τ) (habE j) (gc₂ j)
      (rotHabFrame U).neg ≤ ENNReal.ofReal lam := by
    have h := hW 2; simp only [W, hτ8, ite_true] at h; exact h
  have hτc : ENNReal.ofReal (τ ^ (-avgRate t)) ≤ ENNReal.ofReal (T ^ (-avgRate t)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hT0 hτ.1 (by linarith))
  have hτq : ENNReal.ofReal (τ ^ (-cq)) ≤ ENNReal.ofReal (T ^ (-cq)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hT0 hτ.1 (by linarith))
  -- Step 0
  have h0 := habStepZeroSmall_mono
    (hlem0 hτ8 hJ1 hJ2 hK1 hK2 hIP₁ hIP₂ hfA hRd hfd0 hfg (rotHabFrame U))
    (sq_le_ofReal_sq (le_trans (by
      rw [← add_assoc]
      exact add_le_add (add_le_add le_rfl (mul_le_mul' (mul_le_mul' le_rfl hτc) le_rfl)) hW1)
      hε₀))
  -- the `j` term
  have hSj : slobNorm t (jDot U (potDiff P₁ P₂)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (slobNorm_jDot_le U hpm t)
  have hj := habStepZeroSmall_mono (hlemJ hτ8 hJ1 hJ2 hK1 hK2 hP₁ hP₂ U hSj (rotHabFrame U))
    (sq_le_ofReal_sq (le_trans (mul_le_mul' (mul_le_mul' le_rfl hτc)
      (slobNorm_jDot_le U hpm t)) hεj))
  -- the bilinear terms
  have hb₁ := habMagBilinSmall_mono
    (hlemB hτ8 hJ1 hJ2 hK1 hK2 hIP₁ hfA₁ hRc₁ hfc₁ hfcg₁ (rotHabFrame U))
    (sq_le_ofReal_sq (le_trans (by
      calc _ = 2 * ∑ j, CA' * slobNorm s (fun x => (P₁.A j x : ℂ)) +
              CQ' * ENNReal.ofReal (τ ^ (-avgRate t)) *
                (slobNorm t d0c₁ + ∑ j, slobNorm t (dgc₁ j)) +
              CZ * ∑ j, slobNorm s (fun x => (P₁.A j x : ℂ)) +
            ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ (J0f τ) (Kf τ) (habE j) (gc₁ j)
              (rotHabFrame U) := by ring
        _ ≤ habDBr s t CA' CQ' CZ T P₁ d0c₁ dgc₁ + ENNReal.ofReal lam :=
          add_le_add (add_le_add (add_le_add le_rfl
            (mul_le_mul' (mul_le_mul' le_rfl hτc) le_rfl)) le_rfl) hW2
        _ ≤ _ := add_le_add (le_self_add) le_rfl) hε))
  have hb₂ := habMagBilinSmall_mono
    (hlemB hτ8 hJ1 hJ2 hK1 hK2 (magCoeff_negA hP₂).magIntCoeff hfA₂ hRc₂ hfc₂ hfcg₂
      (rotHabFrame U).neg)
    (sq_le_ofReal_sq (le_trans (by
      calc _ = 2 * ∑ j, CA' * slobNorm s (fun x => (P₂.negA.A j x : ℂ)) +
              CQ' * ENNReal.ofReal (τ ^ (-avgRate t)) *
                (slobNorm t d0c₂ + ∑ j, slobNorm t (dgc₂ j)) +
              CZ * ∑ j, slobNorm s (fun x => (P₂.negA.A j x : ℂ)) +
            ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ (J0f τ) (Kf τ) (habE j)
              (gc₂ j) (rotHabFrame U).neg := by ring
        _ ≤ habDBr s t CA' CQ' CZ T P₂.negA d0c₂ dgc₂ + ENNReal.ofReal lam :=
          add_le_add (add_le_add (add_le_add le_rfl
            (mul_le_mul' (mul_le_mul' le_rfl hτc) le_rfl)) le_rfl) hW3
        _ ≤ _ := add_le_add (le_add_self) le_rfl) hε))
  -- the `q` parts
  have hQ₁ : ∀ (a : 𝓢(R3, ℂ)) (b : R3 → ℂ), HabAqAmp 1 b → (∀ x ∈ ball (0 : R3) Rq, a x = b x) →
      ∀ w : 𝓢(R3, ℂ), ‖srcQ P₁ a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal Sq * ampNorm τ b * habX τ (rotHabFrame U) (1 / 2) w ^ (1 / 2 : ℝ) := by
    intro a b hb hab w
    have h := hB1 τ hτ U hn1 a b hb hab w
    rw [← rotHabFrame_eq_map] at h
    refine h.trans (mul_le_mul' (mul_le_mul' (le_trans ?_ hSq) le_rfl) le_rfl)
    exact add_le_add (mul_le_mul' (mul_le_mul' le_rfl hτq) le_self_add) le_rfl
  have hQ₂ : ∀ (a : 𝓢(R3, ℂ)) (b : R3 → ℂ), HabAqAmp 1 b → (∀ x ∈ ball (0 : R3) Rq, a x = b x) →
      ∀ w : 𝓢(R3, ℂ), ‖srcQ P₂.negA a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal Sq * ampNorm τ b * habX τ (rotHabFrame U).neg (1 / 2) w ^ (1 / 2 : ℝ) := by
    intro a b hb hab w
    have h := hB2 τ hτ U hn2 a b hb hab w
    rw [← rotHabFrame_neg_eq_map] at h
    refine h.trans (mul_le_mul' (mul_le_mul' (le_trans ?_ hSq) le_rfl) le_rfl)
    exact add_le_add (mul_le_mul' (mul_le_mul' le_rfl hτq) le_add_self) le_rfl
  -- A2's frame and the smoothing error
  have hfr := hBA τ hτ U hnA r hr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hgs, -⟩ := id hfr
  have hjm : Measurable (jDot U (potDiff P₁ P₂)) :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul (hpm j)
  have hEi := integral_norm_le_of_lintegral
    (hjm.aestronglyMeasurable.sub hgs.continuous.aestronglyMeasurable) hE0
    (le_trans (lintegral_jDot_sub_gs_re_le U (by linarith) hs1 (by positivity : (0 : ℝ) < 100 * T)
      (fun j x => rfl) hIP₁.A hIP₂.A hAs₁
      hAs₂ hψ1 hψ0 hψb) hE)
  have hGF := habGoodFrame_of_A2 hP₁ hP₂ hSA hSq0 hM hfr hQ₁ hQ₂ h0 hj hb₁ hb₂ hR hD hEi
  obtain ⟨h0', hj', hb1, hb2, a₁, a₂, gs, hs1', hs2', hm1, hm2, hd1, hd2, hM1, hM2, h61, h62, hgs',
    hgc, hK', hamp, hIle, hEle⟩ := hGF
  have hτ1 : 1 ≤ τ := by linarith [hτ.1]
  have hGG : (eLpNorm (jDot U (potDiff P₁ P₂)) 3 μB).toReal ≤ G :=
    ENNReal.toReal_le_of_le_ofReal hG0 ((eLpNorm_jDot_le U _).trans hG)
  refine (hJ hP₁ hP₂ hg0₁ hg₁ hg0₂ hg₂ τ hτ1 U r δ ε₀ εj ε ε _ M hδ hε₀0 hεj0 hε0 hε0
    (Real.sqrt_nonneg _) hM hdat hCε hCε
    h0' hj' hb1 hb2 a₁ a₂ hs1' hs2' hm1 hm2 hd1 hd2 hM1 hM2 h61 h62 hgs' hgc hK' hamp).trans ?_
  exact habJ_bound_le_habEta hC (by linarith) hτ hδ hε₀0 (Real.sqrt_nonneg _) hM (by linarith)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hGG hIle hEle

end MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockRep3D
