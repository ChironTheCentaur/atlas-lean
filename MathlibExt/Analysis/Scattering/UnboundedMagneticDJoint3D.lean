/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaNsAvg3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaFrameBoundC3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseAvg3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseFrame3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeInv3D

/-! # Piece (d) of the magnetic Theorem A: joint continuity and measurability in the frame

`dJoint_holds : DJointStmt` and `dMeas_holds : DMeasStmt`, the frozen statements of
`a2/d5c/DJOINT_FREEZE.lean` (sha b9d359dc).

* The Cauchy phase `Φ_U = cauchyPhase (rotFrameZ U) (gsOne ψ N U P)` and each `pd l Φ_U` are
  jointly continuous in `(U, x)`: `gsOne` is a frame sum `Σⱼ (U(e₁ + i e₂))ⱼ nsH ψ N P j` of
  smooth, frame-free pieces supported in the unit ball, and the Cauchy phase of each piece is
  jointly continuous (`continuous_cauchyPhase_rot`).
* The two plane masses of `DAvgStmt` are measurable in `U`: their integrands are jointly continuous
  and vanish off `tsupport χ`, so their Fourier transforms are jointly continuous in `(U, ξ)`, and
  Tonelli finishes. -/

@[expose] public noncomputable section

open MeasureTheory Metric
open scoped ENNReal ContDiff SchwartzMap FourierTransform Real

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticDJoint3D

open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## The frozen statements (verbatim from `DJOINT_FREEZE.lean`) -/

/-- **d5c-3a.** Joint continuity of `Φ_U x` and `pd l Φ_U x` in `(U, x)`. -/
def DJointStmt : Prop :=
  ∀ (ψ : 𝓢(R3, ℂ)), tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1 → ∀ (N : ℝ), 1 ≤ N →
    ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) → ∀ l : Fin 3,
      Continuous (fun p : Rot × R3 => cauchyPhase (rotFrameZ p.1) (gsOne ψ N p.1 P) p.2) ∧
      Continuous (fun p : Rot × R3 => pd l (cauchyPhase (rotFrameZ p.1) (gsOne ψ N p.1 P)) p.2)

/-- **d5c-3b.** Measurability in the frame of the two plane masses of `DAvgStmt`
(`FreezeD.ampE ψ N U P x` written out). -/
def DMeasStmt : Prop :=
  ∀ (ψ : 𝓢(R3, ℂ)), tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1 → ∀ (χ : 𝓢(R3, ℂ)),
    HasCompactSupport (χ : R3 → ℂ) → ∀ (σ' : ℝ), 0 < σ' → ∀ (N : ℝ), 1 ≤ N →
    ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) → ∀ l : Fin 3,
      Measurable (fun U : Rot =>
        wMassF (habV U) σ' (pd l fun x => χ x * Complex.exp (-Complex.I *
          cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)) +
        wMassF (habV U) σ' (fun x => χ x * Complex.exp (-Complex.I *
          cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)))

/-! ## The frame-free pieces -/

theorem contDiff_nsH (ψ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (j : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (nsH ψ N P j) := by
  unfold nsH
  exact (ψ.smooth ⊤).mul (contDiff_convK_dil hN (hA j) nsKer)

theorem nsH_radius {ψ : 𝓢(R3, ℂ)} (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) (N : ℝ)
    (P : MagPot) (j : Fin 3) (z : R3) (hz : 1 < ‖z‖) : nsH ψ N P j z = 0 := by
  have hz' : z ∉ tsupport (ψ : R3 → ℂ) := fun h => by
    have := hψs h
    rw [mem_closedBall_zero_iff] at this
    linarith
  simp [nsH, image_eq_zero_of_notMem_tsupport hz']

theorem phase_eq {ψ : 𝓢(R3, ℂ)} (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) {N : ℝ}
    (hN : 0 < N) {P : MagPot} (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (U : Rot) :
    cauchyPhase (rotFrameZ U) (gsOne ψ N U P) =
      fun x => ∑ j, rotFrameZ U j * cauchyPhase (rotFrameZ U) (nsH ψ N P j) x := by
  rw [gsOne_eq_sum hN _ U hA]
  funext x
  exact cauchyPhase_frameSum (isUnitCR_rotFrameZ U) _
    (fun j => (contDiff_nsH ψ hN hA j).continuous) (nsH_radius hψs N P) x

theorem pd_phase_eq {ψ : 𝓢(R3, ℂ)} (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) {N : ℝ}
    (hN : 0 < N) {P : MagPot} (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (U : Rot)
    (l : Fin 3) :
    pd l (cauchyPhase (rotFrameZ U) (gsOne ψ N U P)) =
      fun x => ∑ j, rotFrameZ U j * cauchyPhase (rotFrameZ U) (pd l (nsH ψ N P j)) x := by
  rw [gsOne_eq_sum hN _ U hA]
  funext x
  rw [pd_cauchyPhase_frameSum (contDiff_nsH ψ hN hA) (nsH_radius hψs N P) U l x]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pd_cauchyPhase (isUnitCR_rotFrameZ U) (contDiff_nsH ψ hN hA j)
    (hasCompactSupport_of_radius (nsH_radius hψs N P j)) l]

theorem continuous_frameSum {G : Fin 3 → R3 → ℂ} (hG : ∀ j, Continuous (G j)) {ρ : ℝ}
    (hρ : ∀ j z, ρ < ‖z‖ → G j z = 0) :
    Continuous fun p : Rot × R3 => ∑ j, rotFrameZ p.1 j * cauchyPhase (rotFrameZ p.1) (G j) p.2 :=
  continuous_finsetSum _ fun j _ =>
    ((continuous_rotFrameZ j).comp continuous_fst).mul (continuous_cauchyPhase_rot (hG j) (hρ j))

/-- **d5c-3a, proved.** -/
theorem dJoint_holds : DJointStmt := by
  intro ψ hψs N hN P hA l
  have hN0 : 0 < N := by linarith
  constructor
  · have e : (fun p : Rot × R3 => cauchyPhase (rotFrameZ p.1) (gsOne ψ N p.1 P) p.2) =
        fun p => ∑ j, rotFrameZ p.1 j * cauchyPhase (rotFrameZ p.1) (nsH ψ N P j) p.2 := by
      funext p; rw [phase_eq hψs hN0 hA p.1]
    rw [e]
    exact continuous_frameSum (fun j => (contDiff_nsH ψ hN0 hA j).continuous) (nsH_radius hψs N P)
  · have e : (fun p : Rot × R3 => pd l (cauchyPhase (rotFrameZ p.1) (gsOne ψ N p.1 P)) p.2) =
        fun p => ∑ j, rotFrameZ p.1 j * cauchyPhase (rotFrameZ p.1) (pd l (nsH ψ N P j)) p.2 := by
      funext p; rw [pd_phase_eq hψs hN0 hA p.1 l]
    rw [e]
    exact continuous_frameSum
      (fun j => UnboundedMagneticQPhaseAvg3D.continuous_pd (contDiff_nsH ψ hN0 hA j) l)
      (fun j => pd_eq_zero_of_radius (nsH_radius hψs N P j) l)

/-! ## Measurability of the plane masses -/

theorem continuous_fourier_param {F : Rot × R3 → ℂ} (hF : Continuous F) {K : Set R3}
    (hK : IsCompact K) (hFK : ∀ U x, x ∉ K → F (U, x) = 0) :
    Continuous fun q : Rot × R3 => 𝓕 (fun x => F (q.1, x)) q.2 := by
  have e : ∀ q : Rot × R3, 𝓕 (fun x => F (q.1, x)) q.2 =
      ∫ x in K, 𝐞 (-inner ℝ x q.2) • F (q.1, x) := by
    intro q
    rw [Real.fourier_eq, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    simp [hFK _ _ hx]
  have hc : Continuous (Function.uncurry fun (q : Rot × R3) (x : R3) =>
      𝐞 (-inner ℝ x q.2) • F (q.1, x)) :=
    (Real.continuous_fourierChar.comp
      ((continuous_snd.inner (continuous_snd.comp continuous_fst)).neg)).smul
        (hF.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure R3)) hc hK
  refine h.congr fun q => ?_
  exact (e q).symm

theorem continuous_wtF_habV {σ' : ℝ} (h0 : 0 < σ') :
    Continuous fun q : Rot × R3 => wtF (habV q.1) σ' q.2 := by
  have hv : ∀ v : R3, Continuous fun U : Rot => habV U v := fun v => by
    simp only [habV, LinearIsometryEquiv.trans_apply]
    exact continuous_rotU_apply _
  unfold wtF
  refine Continuous.rpow_const ?_ (fun _ => Or.inr h0.le)
  exact (continuous_const.add ((((hv _).comp continuous_fst).inner continuous_snd).pow 2)).add
    ((((hv _).comp continuous_fst).inner continuous_snd).pow 2)

theorem measurable_wMassF_param {F : Rot × R3 → ℂ} (hF : Continuous F) {K : Set R3}
    (hK : IsCompact K) (hFK : ∀ U x, x ∉ K → F (U, x) = 0) {σ' : ℝ} (h0 : 0 < σ') :
    Measurable fun U : Rot => wMassF (habV U) σ' (fun x => F (U, x)) := by
  unfold wMassF
  refine Measurable.pow_const ?_ _
  have hc := continuous_fourier_param hF hK hFK
  exact ((ENNReal.continuous_ofReal.comp (continuous_wtF_habV h0)).measurable.mul
    (hc.measurable.eNorm.pow_const _)).lintegral_prod_right'

/-- **d5c-3b, proved.** -/
theorem dMeas_holds : DMeasStmt := by
  intro ψ hψs χ hχ σ' h0 N hN P hA l
  have hN0 : 0 < N := by linarith
  set Φ : Rot × R3 → ℂ := fun p => cauchyPhase (rotFrameZ p.1) (gsOne ψ N p.1 P) p.2 with hΦ
  obtain ⟨hΦc, hdΦc⟩ := dJoint_holds ψ hψs N hN P hA l
  have hχs : ContDiff ℝ (⊤ : ℕ∞) (χ : R3 → ℂ) := χ.smooth ⊤
  have hχd : Differentiable ℝ (χ : R3 → ℂ) := hχs.differentiable (by simp)
  have hΦd : ∀ U : Rot, Differentiable ℝ (cauchyPhase (rotFrameZ U) (gsOne ψ N U P)) := by
    intro U
    rw [phase_eq hψs hN0 hA U]
    refine (ContDiff.sum fun j _ => contDiff_const.mul
      (contDiff_cauchyPhase (isUnitCR_rotFrameZ U) (contDiff_nsH ψ hN0 hA j)
        (hasCompactSupport_of_radius (nsH_radius hψs N P j)))).differentiable (by simp)
  have hzero : ∀ x, x ∉ tsupport (χ : R3 → ℂ) → χ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport hx
  have hpzero : ∀ x, x ∉ tsupport (χ : R3 → ℂ) → pd l χ x = 0 := fun x hx => by
    have : fderiv ℝ (χ : R3 → ℂ) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_fderiv_subset ℝ h))
    simp [pd, this]
  have hpd : ∀ U : Rot, (pd l fun x => χ x * Complex.exp (-Complex.I *
      cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)) = fun x =>
        χ x * (Complex.exp (-Complex.I * Φ (U, x)) * (-Complex.I * pd l
          (cauchyPhase (rotFrameZ U) (gsOne ψ N U P)) x)) +
        pd l χ x * Complex.exp (-Complex.I * Φ (U, x)) := by
    intro U
    funext x
    have hd := hΦd U
    have he : Differentiable ℝ fun y => Complex.exp (-Complex.I *
        cauchyPhase (rotFrameZ U) (gsOne ψ N U P) y) :=
      fun y => ((hd y).const_mul _).cexp
    rw [UnboundedMagneticStability3D.pd_mul hχd he,
      UnboundedMagneticLpchiaWeight3D.pd_cexp (fun y => (hd y).const_mul _),
      pd_const_mul' hd]
  have hm1 : Measurable fun U : Rot => wMassF (habV U) σ' (pd l fun x => χ x * Complex.exp
      (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)) := by
    simp only [hpd]
    refine measurable_wMassF_param (F := fun p : Rot × R3 =>
        χ p.2 * (Complex.exp (-Complex.I * Φ p) * (-Complex.I * pd l
          (cauchyPhase (rotFrameZ p.1) (gsOne ψ N p.1 P)) p.2)) +
        pd l χ p.2 * Complex.exp (-Complex.I * Φ p)) ?_ hχ.isCompact ?_ h0
    · have hc := χ.continuous
      have hpc := UnboundedMagneticQPhaseAvg3D.continuous_pd hχs l
      exact ((hc.comp continuous_snd).mul ((Complex.continuous_exp.comp
        (continuous_const.mul hΦc)).mul (continuous_const.mul hdΦc))).add
        ((hpc.comp continuous_snd).mul (Complex.continuous_exp.comp (continuous_const.mul hΦc)))
    · intro U x hx
      simp [hzero x hx, hpzero x hx]
  have hm2 : Measurable fun U : Rot => wMassF (habV U) σ' (fun x => χ x * Complex.exp
      (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)) := by
    refine measurable_wMassF_param (F := fun p : Rot × R3 =>
        χ p.2 * Complex.exp (-Complex.I * Φ p)) ?_ hχ.isCompact ?_ h0
    · exact (χ.continuous.comp continuous_snd).mul
        (Complex.continuous_exp.comp (continuous_const.mul hΦc))
    · intro U x hx
      simp [hzero x hx]
  exact hm1.add hm2

end MathlibExt.Analysis.Scattering.UnboundedMagneticDJoint3D
