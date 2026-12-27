/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Metric Set Real
open scoped ENNReal ContDiff ComplexConjugate FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D
open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D (ampNorm)
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D (HabAqAmp)
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D (MagIntCoeff)
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D (schwartzMul schwartzMul_apply)
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D (pd)
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D (ampM)
open MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D (HabMagClassR)
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Block3D (HabA2Block)
open MathlibExt.Analysis.Scattering.UnboundedMagneticDJKer3D (ampE)
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D (MagIntCoeff)
open MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D
local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! Test twin of `UnboundedMagneticA24Export3D`: the statements, re-applied, and their axioms. -/

example {N : ℝ} (hN : 0 < N) (ψ : E3 → ℂ) (U : Rot) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (Rχ : ℝ) :
    habZ ψ N (negRot * U) P.negA Rχ = habZ ψ N U P Rχ :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habZ_negRot_negA hN ψ U hA Rχ

example (σ : ℝ) (P : MagPot) (j : Fin 3) :
    slobNorm σ (fun x => (P.negA.A j x : ℂ)) = slobNorm σ (fun x => (P.A j x : ℂ)) :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.slobNorm_negA' σ P j

example (U : Rot) (x : E3) : habV (negRot * U) x = -habV U x :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habV_negRot_mul U x

example (U : Rot) (σ : ℝ) :
    habNsWt (habV (negRot * U)) σ = habNsWt (habV U) σ :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habNsWt_habV_negRot U σ

example (U : Rot) (σ : ℝ) :
    habNs (habV (negRot * U)) σ = habNs (habV U) σ :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habNs_habV_negRot U σ

example (U : Rot) (σ : ℝ) : wtF (habV (negRot * U)) σ = wtF (habV U) σ :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.wtF_habV_negRot U σ

example (U : Rot) (σ : ℝ) :
    wMassF (habV (negRot * U)) σ = wMassF (habV U) σ :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.wMassF_habV_negRot U σ

example (V : E3 ≃ₗᵢ[ℝ] E3) {σ σ' : ℝ} (h : σ ≤ σ') (ξ : E3) :
    habNsWt V σ ξ ≤ habNsWt V σ' ξ :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habNsWt_mono V h ξ

example (V : E3 ≃ₗᵢ[ℝ] E3) {σ σ' : ℝ} (h : σ ≤ σ') (g : E3 → ℂ) :
    habNs V σ g ≤ habNs V σ' g :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habNs_mono V h g

example {F : Type*} [NormedAddCommGroup F] {f : E3 → F} (hf : MemLp f 3 volume)
    {R : ℝ}
    (hs : ∀ᵐ x ∂volume, x ∉ closedBall (0 : E3) R → f x = 0) {p : ℝ≥0∞} (hp : p ≤ 3) :
    MemLp f p volume :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.memLp_of_supp hf hs hp

example {R ε₀ s t M : ℝ} {P : MagPot}
    (hP : UnboundedMagneticClassR3D.HabMagClassR R ε₀ s t M P) : MagIntCoeff P :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.magIntCoeff_of_classR hP

example {P : MagPot} (hP : MagIntCoeff P) : MagIntCoeff P.negA :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.magIntCoeff_negA hP

example (ψ : 𝓢(E3, ℂ)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖ :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.schwartz_lipschitz ψ

example {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (θ : 𝓢(E3, ℂ))
    {χ ψ ψ' : 𝓢(E3, ℂ)} (hχc : HasCompactSupport (χ : E3 → ℂ))
    (hχ1 : ∀ x ∈ closedBall (0 : E3) 2, χ x = 1) {Rχ : ℝ}
    (hχs : tsupport (χ : E3 → ℂ) ⊆ closedBall 0 Rχ) {Rθ : ℝ} (hθ0 : ∀ x : E3, Rθ ≤ ‖x‖ → θ x = 0)
    (hχθ : ∀ x ∈ ball (0 : E3) Rθ, χ x = 1)
    (hψc : HasCompactSupport (ψ : E3 → ℂ)) (hψr : ∀ x, conj (ψ x) = ψ x) (hψ1 : ∀ x, ‖ψ x‖ ≤ 1)
    (hψs : tsupport (ψ : E3 → ℂ) ⊆ closedBall 0 1) (hψ0 : ∀ x : E3, 9 / 10 ≤ ‖x‖ → ψ x = 0)
    (hψ'c : HasCompactSupport (ψ' : E3 → ℂ)) (hψ'1 : ∀ x ∈ ball (0 : E3) (9 / 10), ψ' x = 1)
    (hψ's : tsupport (ψ' : E3 → ℂ) ⊆ closedBall 0 1) {σ : ℝ} (hσ : 0 < σ)
    (CQ : ℝ≥0∞) (hCQ : CQ ≠ ⊤) :
    ∃ Cs Cm : ℝ, 0 ≤ Cs ∧ 0 ≤ Cm ∧ ∀ P : MagPot, MagIntCoeff P → (∀ j, Measurable (P.A j)) →
      (∀ j (x : E3), 4 / 5 < ‖x‖ → P.A j x = 0) →
      ∑ j, slobNorm s (fun x => (P.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ →
      ∀ T : ℝ, 1 ≤ T → ∀ τ ∈ Icc T (2 * T), ∀ (V : Rot) {ρ r L : ℝ}, 1 ≤ ρ → 0 ≤ r → r ≤ ρ →
      1 ≤ L → habZ ψ (100 * T) V P Rχ ≤ L →
      ∑ l, habNs (habV V) σ (pd l (gsOne ψ (100 * T) V P)) ≤ ENNReal.ofReal (L ^ 2) →
      (∀ l, wMassF (habV V) (1 / 4) (pd l fun x => χ x * Complex.exp (-Complex.I *
          cauchyPhase (rotFrameZ V) (gsOne ψ (100 * T) V P) x)) +
        wMassF (habV V) (1 / 4) (fun x => χ x * Complex.exp (-Complex.I *
          cauchyPhase (rotFrameZ V) (gsOne ψ (100 * T) V P) x)) ≤ ENNReal.ofReal L) →
      (∀ a b : 𝓢(E3, ℂ), HabAqAmp 1 (⇑b) → (∀ x ∈ ball (0 : E3) (9 / 10), a x = b x) →
        ∀ w : 𝓢(E3, ℂ),
          ‖srcQ (gradDatum P) a (schwartzMul θ w)‖ₑ +
            ‖∫ x, srcHighI τ (rotHabFrame V) P (habAlow ψ T P) b (schwartzMul θ w) x‖ₑ ≤
            CQ * ampNorm τ b * habX τ (rotHabFrame V) (1 / 2) w ^ (1 / 2 : ℝ)) →
      (∀ w : 𝓢(E3, ℂ), ‖srcA τ (rotHabFrame V) P (habAmp χ ψ (100 * T) V P r)
          (schwartzMul θ w)‖ₑ ^ 2 ≤
        ENNReal.ofReal ((Cs * (1 + ρ) ^ 2 * (1 + L)) ^ 2) * habX τ (rotHabFrame V) (1 / 2) w) ∧
      HabAqAmp 1 (fun x => ψ' x * habAmp χ ψ (100 * T) V P r x) ∧
      (∀ x ∈ ball (0 : E3) (9 / 10),
        habAmp χ ψ (100 * T) V P r x = ψ' x * habAmp χ ψ (100 * T) V P r x) ∧
      ampNorm τ (fun x => ψ' x * habAmp χ ψ (100 * T) V P r x) ≤
        ENNReal.ofReal (Cm * (1 + ρ) ^ 2 * (1 + L)) ∧
      (eLpNorm (habAmp χ ψ (100 * T) V P r : E3 → ℂ) 2 μB).toReal ≤ Cm * (1 + ρ) ^ 2 * (1 + L) ∧
      (∀ j, (eLpNorm (fun x => pd j (habAmp χ ψ (100 * T) V P r) x) 2 μB).toReal ≤
        Cm * (1 + ρ) ^ 2 * (1 + L)) ∧
      (ampM (habAmp χ ψ (100 * T) V P r)).toReal ≤ (Cm * (1 + ρ) ^ 2 * (1 + L)) ^ 2 ∧
      (eLpNorm (habAmp χ ψ (100 * T) V P r : E3 → ℂ) 6 μB).toReal ≤
        Cm * (1 + ρ) ^ 2 * (1 + L) :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.amp_good hs hs1 hε₀ θ hχc hχ1 hχs hθ0 hχθ hψc hψr hψ1 hψs hψ0 hψ'c hψ'1 hψ's hσ CQ hCQ

example {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (θ : 𝓢(E3, ℂ))
    {χ ψ ψ' : 𝓢(E3, ℂ)} (hχc : HasCompactSupport (χ : E3 → ℂ))
    (hχ1 : ∀ x ∈ closedBall (0 : E3) 2, χ x = 1) {Rχ : ℝ}
    (hχs : tsupport (χ : E3 → ℂ) ⊆ closedBall 0 Rχ) {Rθ : ℝ} (hθ0 : ∀ x : E3, Rθ ≤ ‖x‖ → θ x = 0)
    (hχθ : ∀ x ∈ ball (0 : E3) Rθ, χ x = 1)
    (hψc : HasCompactSupport (ψ : E3 → ℂ)) (hψr : ∀ x, conj (ψ x) = ψ x) (hψ1 : ∀ x, ‖ψ x‖ ≤ 1)
    (hψs : tsupport (ψ : E3 → ℂ) ⊆ closedBall 0 1) (hψ0 : ∀ x : E3, 9 / 10 ≤ ‖x‖ → ψ x = 0)
    (hψ'c : HasCompactSupport (ψ' : E3 → ℂ)) (hψ'1 : ∀ x ∈ ball (0 : E3) (9 / 10), ψ' x = 1)
    (hψ's : tsupport (ψ' : E3 → ℂ) ⊆ closedBall 0 1) {σ : ℝ} (hσ : 0 < σ)
    (CQ : ℝ≥0∞) (hCQ : CQ ≠ ⊤) :
    ∃ Cs Cm Kc : ℝ, 0 ≤ Cs ∧ 0 ≤ Cm ∧ 0 ≤ Kc ∧ ∀ P₁ P₂ : MagPot, MagIntCoeff P₁ →
      (∀ j, Measurable (P₁.A j)) → (∀ j (x : E3), 4 / 5 < ‖x‖ → P₁.A j x = 0) →
      ∑ j, slobNorm s (fun x => (P₁.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ → MagIntCoeff P₂ →
      (∀ j, Measurable (P₂.A j)) → (∀ j (x : E3), 4 / 5 < ‖x‖ → P₂.A j x = 0) →
      ∑ j, slobNorm s (fun x => (P₂.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ →
      ∀ T : ℝ, 1 ≤ T → ∀ τ ∈ Icc T (2 * T), ∀ (U : Rot) {ρ r L : ℝ}, 1 ≤ ρ → r ∈ Ioc 0 ρ →
      1 ≤ L → habZ ψ (100 * T) U P₁ Rχ ≤ L → habZ ψ (100 * T) U P₂ Rχ ≤ L →
      (∀ i : Fin 2, ∑ l, habNs (habV U) σ (pd l (gsOne ψ (100 * T) U (![P₁, P₂] i))) ≤
        ENNReal.ofReal (L ^ 2)) →
      (∀ l, wMassF (habV U) (1 / 4) (pd l fun x => χ x * Complex.exp (-Complex.I *
          cauchyPhase (rotFrameZ U) (gsOne ψ (100 * T) U P₁) x)) +
        wMassF (habV U) (1 / 4) (fun x => χ x * Complex.exp (-Complex.I *
          cauchyPhase (rotFrameZ U) (gsOne ψ (100 * T) U P₁) x)) ≤ ENNReal.ofReal L) →
      (∀ l, wMassF (habV (negRot * U)) (1 / 4) (pd l fun x => χ x * Complex.exp (-Complex.I *
          cauchyPhase (rotFrameZ (negRot * U)) (gsOne ψ (100 * T) (negRot * U) P₂.negA) x)) +
        wMassF (habV (negRot * U)) (1 / 4) (fun x => χ x * Complex.exp (-Complex.I *
          cauchyPhase (rotFrameZ (negRot * U)) (gsOne ψ (100 * T) (negRot * U) P₂.negA) x)) ≤
          ENNReal.ofReal L) →
      (∀ a b : 𝓢(E3, ℂ), HabAqAmp 1 (⇑b) → (∀ x ∈ ball (0 : E3) (9 / 10), a x = b x) →
        ∀ w : 𝓢(E3, ℂ),
          ‖srcQ (gradDatum P₁) a (schwartzMul θ w)‖ₑ +
            ‖∫ x, srcHighI τ (rotHabFrame U) P₁ (habAlow ψ T P₁) b (schwartzMul θ w) x‖ₑ ≤
            CQ * ampNorm τ b * habX τ (rotHabFrame U) (1 / 2) w ^ (1 / 2 : ℝ)) →
      (∀ a b : 𝓢(E3, ℂ), HabAqAmp 1 (⇑b) → (∀ x ∈ ball (0 : E3) (9 / 10), a x = b x) →
        ∀ w : 𝓢(E3, ℂ),
          ‖srcQ (gradDatum P₂.negA) a (schwartzMul θ w)‖ₑ +
            ‖∫ x, srcHighI τ (rotHabFrame (negRot * U)) P₂.negA (habAlow ψ T P₂.negA) b
              (schwartzMul θ w) x‖ₑ ≤
            CQ * ampNorm τ b * habX τ (rotHabFrame (negRot * U)) (1 / 2) w ^ (1 / 2 : ℝ)) →
      UnboundedMagneticA1Final3D.HabA2Frame P₁ P₂ θ ψ (100 * T) τ U r
        ((Cs * (1 + ρ) ^ 2 * (1 + L)) ^ 2) (Cm * (1 + ρ) ^ 2 * (1 + L)) Kc (9 / 10) :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habA2Frame_good hs hs1 hε₀ θ hχc hχ1 hχs hθ0 hχθ hψc hψr hψ1 hψs hψ0 hψ'c hψ'1 hψ's hσ CQ hCQ

example {f : Rot → ℝ≥0∞} (hf : Measurable f) {C L : ℝ} (hC : 0 ≤ C) (hL : 0 < L)
    (h : ∫⁻ U, f U ^ 2 ∂rotRho ≤ ENNReal.ofReal C) :
    rotRho {U | ENNReal.ofReal L < f U} ≤ ENNReal.ofReal (C * L ^ (-(2 : ℝ))) :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.rotRho_lt_le hf hC hL h

example {s t ε₀ M : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) (hε₀ : 0 ≤ ε₀)
    (θ : 𝓢(E3, ℂ))
    {χ ψ ψ' : 𝓢(E3, ℂ)} (hχc : HasCompactSupport (χ : E3 → ℂ))
    (hχ1 : ∀ x ∈ closedBall (0 : E3) 2, χ x = 1) {Rχ : ℝ}
    (hχs : tsupport (χ : E3 → ℂ) ⊆ closedBall 0 Rχ) {Rθ : ℝ} (hθ0 : ∀ x : E3, Rθ ≤ ‖x‖ → θ x = 0)
    (hχθ : ∀ x ∈ ball (0 : E3) Rθ, χ x = 1)
    (hψc : HasCompactSupport (ψ : E3 → ℂ)) (hψr : ∀ x, conj (ψ x) = ψ x) (hψ1 : ∀ x, ‖ψ x‖ ≤ 1)
    (hψs : tsupport (ψ : E3 → ℂ) ⊆ closedBall 0 1) (hψ0 : ∀ x : E3, 9 / 10 ≤ ‖x‖ → ψ x = 0)
    (hψ'c : HasCompactSupport (ψ' : E3 → ℂ)) (hψ'1 : ∀ x ∈ ball (0 : E3) (9 / 10), ψ' x = 1)
    (hψ's : tsupport (ψ' : E3 → ℂ) ⊆ closedBall 0 1) (hHQ : HQStmtR s ε₀ θ ψ) :
    ∃ C cA T₀ : ℝ, ∃ n : ℕ, 0 ≤ C ∧ 0 < cA ∧ 1 ≤ T₀ ∧
      ∀ P₁ P₂ : MagPot, HabMagClassR (4 / 5) ε₀ s t M P₁ → HabMagClassR (4 / 5) ε₀ s t M P₂ →
        RepFactsR (4 / 5) P₁ → RepFactsR (4 / 5) P₂ → ∀ T : ℝ, T₀ ≤ T → ∀ ρ L : ℝ, 1 ≤ ρ →
        ρ ≤ T → 1 ≤ L →
          ∃ (SA M' K : ℝ) (mA : ℝ≥0∞), 0 ≤ SA ∧ 0 ≤ M' ∧ 0 ≤ K ∧
            SA + M' + K ≤ C * (1 + ρ) ^ n * (1 + L) ^ n ∧ mA ≠ ⊤ ∧
            mA.toReal ≤ C * (T ^ (-cA) + L ^ (-(2 : ℝ))) ∧
            HabA2Block P₁ P₂ θ ψ (100 * T) T ρ SA M' K (9 / 10) mA :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habA2RateInR_of_HQ hs hs1 hε₀ θ hχc hχ1 hχs hθ0 hχθ hψc hψr hψ1 hψs hψ0 hψ'c hψ'1 hψ's hHQ

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habZ_negRot_negA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habZ_negRot_negA

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.slobNorm_negA'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.slobNorm_negA'

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habV_negRot_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habV_negRot_mul

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habNsWt_habV_negRot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habNsWt_habV_negRot

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habNs_habV_negRot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habNs_habV_negRot

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.wtF_habV_negRot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.wtF_habV_negRot

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.wMassF_habV_negRot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.wMassF_habV_negRot

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habNsWt_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habNsWt_mono

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habNs_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habNs_mono

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.memLp_of_supp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.memLp_of_supp

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.magIntCoeff_of_classR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.magIntCoeff_of_classR

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.magIntCoeff_negA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.magIntCoeff_negA

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.schwartz_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.schwartz_lipschitz

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.amp_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.amp_good

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habA2Frame_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habA2Frame_good

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.rotRho_lt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.rotRho_lt_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habA2RateInR_of_HQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D.habA2RateInR_of_HQ
