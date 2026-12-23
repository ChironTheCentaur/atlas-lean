/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D
public import MathlibExt.Analysis.Scattering.CaroRogersMollifierDensity3D
public import MathlibExt.Analysis.Scattering.CaroRogersProp24R3

/-!
# Caro–Rogers lattice transfer, rung R8: assembly

Proves `CaroRogersLatticeTransfer` (the `ℝ³` Caro–Rogers estimate implies AH76's lattice adjoint
a priori contract `HasCaroRogersAdjointAPrioriEst`), and with the unconditional `ℝ³` estimate
`caroRogersR3Target` it gives AH76's unrestricted large-Lipschitz 3D Calderón uniqueness with no
hypothesis beyond the class and equal Dirichlet-to-Neumann maps.

Route, for `Φ = ω c_Q(F)` (`F` `C¹`, zero on the faces of the cube `Q`) and `ε > 0`:
1. R7: `u ∈ 𝓢`, supported in `closedBall 0 (0.87 L)`, with `‖1_Q F - u‖_{H¹} ≤ ε`;
2. R5c: `‖Φ - Ω u‖ ≤ K_β ε`;
3. R3: `‖Ω u‖ ≤ (2L)^{-3} √C₁ ‖u‖_{X^{1/2}}`;
4. the `ℝ³` estimate: `‖u‖_{X^{1/2}} ≤ C N` where, by locality (R5a), R6, R3 and R4,
   `N = √C₃ √C₂ ‖S† Ω u‖` bounds the pairing against every `v ∈ 𝓢`;
5. `‖S† Ω u‖ ≤ ‖S† Φ‖ + ‖S†‖ K_β ε`; let `ε → 0`.
Every constant depends on `L`, `c_min`, `K` only (cutoffs at fixed multiples of `L`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CaroRogersLatticeAssembly3D

open MeasureTheory Real ComplexConjugate Filter FourierTransform LineDeriv Laplacian
open scoped RealInnerProductSpace SchwartzMap ENNReal

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.CaroRogersUnrestrictedLipschitz3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.CaroRogersLatticeTransfer3D
open MathlibExt.Analysis.Scattering.CaroRogersLatticeSampling3D
open MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D
open MathlibExt.Analysis.Scattering.CaroRogersMollifierDensity3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. The face condition in coordinates (bridge to R7) -/

/-- AH76's face condition `F (boxPoint b3 j (±L/2) y) = 0` gives R7's `hbdry`. -/
theorem hbdry_of_boxPoint {L : ℝ} (hL : 0 < L) {F : R3 → ℂ} (hFc : Continuous F)
    (hF_bdry : ∀ (k : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      F (boxPoint b3 k (L / 2) y) = 0 ∧ F (boxPoint b3 k (-L / 2) y) = 0) :
    ∀ x : R3, (∀ j, |x j| ≤ L / 2) → (∃ j, |x j| = L / 2) → F x = 0 := by
  refine hbdry_of_face hL hFc fun x ⟨j, hj, hk⟩ => ?_
  have hx : x = boxPoint b3 j (x j) (fun i => x (j.succAbove i)) := by
    apply b3.repr.injective
    ext k
    rw [boxPoint, boxCoordEquiv_apply, LinearIsometryEquiv.apply_symm_apply]
    simp only [b3, EuclideanSpace.basisFun_repr]
    exact (congrFun (Fin.insertNth_self_removeNth j (fun k => x k)) k).symm
  have hy : (fun i => x (j.succAbove i)) ∈ boxCube 2 L := fun i _ =>
    hk _ (Fin.succAbove_ne j i)
  rcases hj with h | h
  · rw [hx, h]; exact (hF_bdry j _ hy).1
  · rw [hx, h]; exact (hF_bdry j _ hy).2

/-! ## 2. The span of AH76's test vectors -/

/-- `Φ` is a weighted cube vector `ω c_Q(F)` of a `C¹` function vanishing on the faces. -/
def IsCubeVec (ξ : R3) (s θ σ : ℝ) {L : ℝ} (hL : 0 < L) (τ : Fin 3 → ℝ) (Φ : l2Zd 3) : Prop :=
  ∃ (F : R3 → ℂ) (hF : ContDiff ℝ 1 F),
    (∀ (k : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      F (boxPoint b3 k (L / 2) y) = 0 ∧ F (boxPoint b3 k (-L / 2) y) = 0) ∧
    ∀ n, Φ n = (htWeight3D ξ s θ σ L τ n : ℂ) *
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
        ((memLp_torus_indicator_tau_cr (rotFrame3D ξ θ) hL τ hF.continuous).toLp _) n

theorem indicatorLp_add_smul (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (τ : Fin 3 → ℝ) (a : ℂ) {F G : R3 → ℂ} (hF : Continuous F) (hG : Continuous G)
    (hH : Continuous (fun x => a * F x + G x)) :
    (memLp_torus_indicator_tau_cr b hL τ hH).toLp _ =
      a • (memLp_torus_indicator_tau_cr b hL τ hF).toLp _ +
        (memLp_torus_indicator_tau_cr b hL τ hG).toLp _ := by
  apply Lp.ext
  filter_upwards [(memLp_torus_indicator_tau_cr b hL τ hH).coeFn_toLp,
    Lp.coeFn_add (a • (memLp_torus_indicator_tau_cr b hL τ hF).toLp _)
      ((memLp_torus_indicator_tau_cr b hL τ hG).toLp _),
    Lp.coeFn_smul a ((memLp_torus_indicator_tau_cr b hL τ hF).toLp _),
    (memLp_torus_indicator_tau_cr b hL τ hF).coeFn_toLp,
    (memLp_torus_indicator_tau_cr b hL τ hG).coeFn_toLp] with t h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, smul_eq_mul]
  by_cases hm : torusToBoxND b (2 * L) t ∈ boxSetND b3 L
  · simp only [Set.indicator_of_mem hm]; ring
  · simp only [Set.indicator_of_notMem hm]; ring

theorem isCubeVec_of_mem (ξ : R3) {L s c_min C_max : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hc_min : 0 < c_min) (hs_xi : ‖ξ‖ ≤ s) (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) (τ : Fin 3 → ℝ)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) {Φ : l2Zd 3}
    (hΦ : Φ ∈ crTestSubmodule3D ξ hL hs hc_min hs_xi θ hσ τ hγ hbnd) :
    IsCubeVec ξ s θ σ hL τ Φ := by
  set b := rotFrame3D ξ θ
  induction hΦ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, hbe, rfl⟩ := hx
    have hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
    let ζ := rotCgoVec3D ξ s θ σ
    let φ : R3 → ℂ := fun x => conj (cgoPlaneWaveND ζ x * realCondSqrt γ x * (e x : ℂ))
    have hφ : ContDiff ℝ 1 φ := Complex.conjCLE.contDiff.comp
      ((((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).mul
        (contDiff_realCondSqrt_C1 hγ hγ_pos)).mul
        (Complex.ofRealCLM.contDiff.comp (he.of_le (by norm_num))))
    refine ⟨φ, hφ, fun k y hy => ?_, fun n => crTestVec3D_apply ξ hL hs hc_min hs_xi θ hσ τ hγ
      hbnd e he hbe n⟩
    obtain ⟨hp, hn⟩ := hbe k y hy
    exact ⟨by simp [φ, hp], by simp [φ, hn]⟩
  | zero =>
    refine ⟨fun _ => 0, contDiff_const, fun _ _ _ => ⟨rfl, rfl⟩, fun n => ?_⟩
    have h0 : (memLp_torus_indicator_tau_cr b hL τ
        (continuous_const (y := (0 : ℂ)) : Continuous fun _ : R3 => (0 : ℂ))).toLp _ = 0 := by
      apply Lp.ext
      filter_upwards [(memLp_torus_indicator_tau_cr b hL τ
        (continuous_const (y := (0 : ℂ)) : Continuous fun _ : R3 => (0 : ℂ))).coeFn_toLp,
        Lp.coeFn_zero ℂ 2 (torusMeasureND 3)] with t h1 h2
      rw [h1, h2]; simp
    change (0 : l2Zd 3) n = _
    rw [h0, map_zero]; simp
  | add x y _ _ hx hy =>
    obtain ⟨F, hF, hFb, hFx⟩ := hx
    obtain ⟨G, hG, hGb, hGy⟩ := hy
    have hH : ContDiff ℝ 1 (fun x => (1 : ℂ) * F x + G x) := (contDiff_const.mul hF).add hG
    refine ⟨_, hH, fun k z hz => ?_, fun n => ?_⟩
    · obtain ⟨h1, h2⟩ := hFb k z hz; obtain ⟨h3, h4⟩ := hGb k z hz
      exact ⟨by simp [h1, h3], by simp [h2, h4]⟩
    · rw [indicatorLp_add_smul b hL τ 1 hF.continuous hG.continuous hH.continuous, map_add,
        map_smul, lp.coeFn_add, Pi.add_apply, lp.coeFn_add, Pi.add_apply, hFx, hGy, one_smul]
      ring
  | smul a x _ hx =>
    obtain ⟨F, hF, hFb, hFx⟩ := hx
    have hH : ContDiff ℝ 1 (fun x => a * F x + (fun _ => (0 : ℂ)) x) :=
      (contDiff_const.mul hF).add contDiff_const
    refine ⟨_, hH, fun k z hz => ?_, fun n => ?_⟩
    · obtain ⟨h1, h2⟩ := hFb k z hz
      exact ⟨by simp [h1], by simp [h2]⟩
    · rw [indicatorLp_add_smul b hL τ a hF.continuous continuous_const hH.continuous]
      have h0 : (memLp_torus_indicator_tau_cr b hL τ
          (continuous_const (y := (0 : ℂ)))).toLp _ = 0 := by
        apply Lp.ext
        filter_upwards [(memLp_torus_indicator_tau_cr b hL τ
          (continuous_const (y := (0 : ℂ)))).coeFn_toLp,
          Lp.coeFn_zero ℂ 2 (torusMeasureND 3)] with t h1 h2
        rw [h1, h2]; simp
      rw [h0, add_zero, map_smul, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply,
        hFx, smul_eq_mul, smul_eq_mul]
      ring

/-! ## 3. The main estimate -/

/-- The moderation constant of `X_{ζ'}` at size `≥ π / (8L)`. -/
def crModConst (L : ℝ) : ℝ := (12 + 2 / (π / (8 * L))) * (2 * π) ^ 2

theorem crModConst_nonneg {L : ℝ} (hL : 0 < L) : 0 ≤ crModConst L := by
  unfold crModConst; positivity

/-- The `ℝ³` support radius `0.87 L` and the three cutoffs. -/
def crRad (L : ℝ) : ℝ := 87 / 100 * L

def crPsi1 {L : ℝ} (hL : 0 < L) : 𝓢(R3, ℂ) :=
  crCutoff (r := 88 / 100 * L) (R := 92 / 100 * L) (by positivity) (by linarith)

def crPsi2 {L : ℝ} (hL : 0 < L) : 𝓢(R3, ℂ) :=
  crCutoff (r := 90 / 100 * L) (R := 95 / 100 * L) (by positivity) (by linarith)

def crPsi3 {L : ℝ} (hL : 0 < L) : 𝓢(R3, ℂ) :=
  crCutoff (r := 96 / 100 * L) (R := 98 / 100 * L) (by positivity) (by linarith)

/-- The lattice constant `C_CR`. -/
def crLatC {L : ℝ} (hL : 0 < L) (C : ℝ) : ℝ :=
  ((2 * L) ^ 3)⁻¹ * Real.sqrt (crSampConst (crPsi1 hL) (crModConst L) L) * C *
    (Real.sqrt (crSampConst (crPsi3 hL) (crModConst L) L) *
      Real.sqrt (crCutConst (crPsi2 hL) (crModConst L)))

theorem crLatC_nonneg {L : ℝ} (hL : 0 < L) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ crLatC hL C := by
  unfold crLatC; positivity

/-- **R8: the lattice adjoint a priori estimate from the `ℝ³` estimate.** -/
theorem hasCaroRogersAdjointAPrioriEst_of_R3Est {L c_min C_max K : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hK : 0 ≤ K) {C S : ℝ}
    (hR3 : HasCaroRogersR3Est (crRad L) (K / (2 * c_min)) C S) :
    HasCaroRogersAdjointAPrioriEst L c_min C_max K hL hc_min hK (crLatC hL C) (max 1 S) := by
  obtain ⟨hC0, hest⟩ := hR3
  refine ⟨crLatC_nonneg hL hC0, le_max_left _ _, ?_⟩
  intro γ hγ hbnd hgrad ξ s θ σ τ hs hsS hs_xi hs_L hσ hτ Φ hΦ
  set b := rotFrame3D ξ θ
  set ζ' := crLatZeta ξ s θ σ
  set β := cgoBetaND ξ s
  set S_op := crSchrodingerOp3D ξ hL hs hc_min hK hs_xi hs_L θ hσ hτ hγ hbnd hgrad
  set A := crModConst L
  set c : ℝ := ((2 * L) ^ 3)⁻¹
  have hc : 0 ≤ c := by positivity
  have hc2L : (((2 * L) ^ 3 : ℝ)) * c = 1 := by
    have : (0 : ℝ) < (2 * L) ^ 3 := by positivity
    exact mul_inv_cancel₀ this.ne'
  have hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
  have hβs : s ≤ β := by
    unfold β cgoBetaND
    have h1 : s ^ 2 ≤ s ^ 2 + ‖ξ‖ ^ 2 / 4 := by linarith [sq_nonneg ‖ξ‖]
    have hrt := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hs.le] at hrt
  have hζ : IsCRZeta ζ' β := isCRZeta_crLatZeta ξ hs θ hσ
  have hβ : 0 < β := hζ.1
  have hs₀ : 0 < π / (8 * L) := by positivity
  have hmod : ∀ p η, crXWeight ζ' β p ≤ A * (1 + ‖p - η‖) ^ 2 * crXWeight ζ' β η :=
    crXWeight_moderate hζ hs₀ (hs_L.trans hβs)
  have hA : 0 ≤ A := crModConst_nonneg hL
  have hSβ : S ≤ β := (le_max_right 1 S).trans (hsS.trans hβs)
  -- the cube function
  obtain ⟨F, hF, hFb, hΦF⟩ := isCubeVec_of_mem ξ hL hs hc_min hs_xi θ hσ τ hγ hbnd hΦ
  have hbdry := hbdry_of_boxPoint hL hF.continuous hFb
  have hR : 0 < crRad L := by unfold crRad; positivity
  have hLR : 3 * (L / 2) ^ 2 < crRad L ^ 2 := by unfold crRad; nlinarith
  have hRL : crRad L < L := by unfold crRad; linarith
  set Kβ : ℝ := Real.sqrt c * Real.sqrt (25 * β ^ 2 + 6)
  have hKβ : 0 ≤ Kβ := by positivity
  set C₁ := crSampConst (crPsi1 hL) A L
  set C₃ := crSampConst (crPsi3 hL) A L
  set C₂ := crCutConst (crPsi2 hL) A
  have hC₁ : 0 ≤ C₁ := crSampConst_nonneg _ hA L
  have hC₃ : 0 ≤ C₃ := crSampConst_nonneg _ hA L
  have hC₂ : 0 ≤ C₂ := crCutConst_nonneg _ hA
  set Sa := ContinuousLinearMap.adjoint S_op
  -- the estimate up to `ε`
  have key : ∀ ε : ℝ, 0 < ε →
      ‖Φ‖ ≤ crLatC hL C * ‖Sa Φ‖ + (crLatC hL C * ‖Sa‖ + 1) * (Kβ * ε) := by
    intro ε hε
    obtain ⟨u, hu, hu0, hu1⟩ := exists_schwartz_H1_approx_box hL hR hLR hF hbdry hε
    rw [show crBoxSet L = boxSetND b3 L from (boxSetND_b3_eq L).symm] at hu0 hu1
    have hu1' : ∀ j : Fin 3, eLpNorm ((boxSetND b3 L).indicator (fun x => fderiv ℝ F x (b j)) -
        fun x => fderiv ℝ u x (b j)) 2 volume ≤ ENNReal.ofReal ε := fun j => by
      have h := hu1 (b j)
      rwa [b.orthonormal.1 j, mul_one] at h
    set Ωu := crCellVec ξ hs hs_xi hL θ hσ τ hRL u hu
    -- (2) the error
    have hE : ‖Φ - Ωu‖ ≤ Kβ * ε :=
      norm_cubeVec_sub_crCellVec_le ξ hs hs_xi hL θ hσ τ hRL hF hFb u hu hε.le hu0 hu1' Φ hΦF
    -- (3) forward sampling for `u`
    have hψ1u : ∀ x, crPsi1 hL x * u x = u x := fun x => by
      by_cases hx : crRad L < ‖x‖
      · rw [hu x hx, mul_zero]
      · rw [crPsi1, crCutoff_eq_one _ _ (by unfold crRad at hx; linarith [not_lt.1 hx]), one_mul]
    have hΩu : ‖Ωu‖ ≤ c * Real.sqrt C₁ * crX ζ' β (1 / 2) u :=
      norm_crCellVec_le ξ hs hs_xi hL θ hσ τ hRL u hu (crPsi1 hL) hψ1u hA hmod
    -- (4) the `ℝ³` estimate
    set N : ℝ := Real.sqrt C₃ * Real.sqrt C₂ * ‖Sa Ωu‖
    have hN : ∀ v : 𝓢(R3, ℂ), ‖crPair (crZetaOp ζ' u) v + crQForm (crLatPot γ) u v‖ ≤
        N * crX ζ' β (1 / 2) v := by
      intro v
      have hg2 : (⇑(crPsi2 hL)).HasTemperateGrowth := (crPsi2 hL).hasTemperateGrowth
      set w : 𝓢(R3, ℂ) := SchwartzMap.smulLeftCLM ℂ (⇑(crPsi2 hL)) v
      have hw : ∀ x, w x = crPsi2 hL x * v x := fun x => by
        rw [SchwartzMap.smulLeftCLM_apply_apply hg2, smul_eq_mul]
      have hloc := crPair_add_crQForm_eq_of_cutoff (R' := 90 / 100 * L)
        (by unfold crRad; linarith) hu (ψ := crPsi2 hL)
        (fun x hx => by rw [crPsi2, crCutoff_eq_one _ _ hx.le]) hw ζ' (crLatPot γ)
      have hr95 : 95 / 100 * L < L := by linarith
      have hwz : ∀ x : R3, 95 / 100 * L < ‖x‖ → w x = 0 := fun x hx => by
        rw [hw, crPsi2, crCutoff_eq_zero _ _ hx.le, zero_mul]
      have huz : ∀ x : R3, 95 / 100 * L < ‖x‖ → u x = 0 := fun x hx =>
        hu x (by unfold crRad; linarith)
      have hR6 := inner_crCellVec_crSchrodingerOp3D ξ hL hs hc_min hK hs_xi hs_L θ hσ hτ hγ hbnd
        hgrad hr95 u w huz hwz
      have hΩeq : crCellVec ξ hs hs_xi hL θ hσ τ hr95 u huz = Ωu := rfl
      rw [hΩeq, ← ContinuousLinearMap.adjoint_inner_left] at hR6
      set Ωw := crCellVec ξ hs hs_xi hL θ hσ τ hr95 w hwz
      have hψ3w : ∀ x, crPsi3 hL x * w x = w x := fun x => by
        by_cases hx : 95 / 100 * L < ‖x‖
        · rw [hwz x hx, mul_zero]
        · rw [crPsi3, crCutoff_eq_one _ _ (by linarith [not_lt.1 hx]), one_mul]
      have hΩw : ‖Ωw‖ ≤ c * Real.sqrt C₃ * crX ζ' β (1 / 2) w :=
        norm_crCellVec_le ξ hs hs_xi hL θ hσ τ hr95 w hwz (crPsi3 hL) hψ3w hA hmod
      have hXw : crX ζ' β (1 / 2) w ≤ Real.sqrt C₂ * crX ζ' β (1 / 2) v :=
        crX_half_mul_le (crPsi2 hL) v w hw ζ' hβ hA hmod
      rw [hloc]
      have hnorm : ‖crPair (crZetaOp ζ' u) w + crQForm (crLatPot γ) u w‖ =
          ((2 * L) ^ 3) * ‖inner ℂ (Sa Ωu) Ωw‖ := by
        rw [← RCLike.norm_conj, ← hR6, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [hnorm]
      have hX0 : 0 ≤ crX ζ' β (1 / 2) v := norm_nonneg _
      calc ((2 * L) ^ 3) * ‖inner ℂ (Sa Ωu) Ωw‖
          ≤ ((2 * L) ^ 3) * (‖Sa Ωu‖ * ‖Ωw‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)
        _ ≤ ((2 * L) ^ 3) * (‖Sa Ωu‖ * (c * Real.sqrt C₃ *
              (Real.sqrt C₂ * crX ζ' β (1 / 2) v))) := by
            gcongr
            exact hΩw.trans (mul_le_mul_of_nonneg_left hXw (by positivity))
        _ = (((2 * L) ^ 3) * c) * (Real.sqrt C₃ * Real.sqrt C₂ * ‖Sa Ωu‖) *
              crX ζ' β (1 / 2) v := by ring
        _ = N * crX ζ' β (1 / 2) v := by rw [hc2L, one_mul]
    have hXu : crX ζ' β (1 / 2) u ≤ C * N :=
      hest (crLatPot γ) (continuous_crLatPot hγ hγ_pos)
        (fun x j => abs_crLatPot_le hc_min hK hbnd hgrad x j) ζ' β hSβ hζ u hu N hN
    -- (5) perturb back to `Φ`
    have hSa : ‖Sa Ωu‖ ≤ ‖Sa Φ‖ + ‖Sa‖ * (Kβ * ε) := by
      have h1 : Sa Ωu = Sa Φ - Sa (Φ - Ωu) := by rw [map_sub]; abel
      rw [h1]
      refine (norm_sub_le _ _).trans ?_
      gcongr
      exact (Sa.le_opNorm _).trans (mul_le_mul_of_nonneg_left hE (norm_nonneg _))
    have hΦle : ‖Φ‖ ≤ ‖Ωu‖ + Kβ * ε := by
      have h1 : Φ = Ωu + (Φ - Ωu) := by abel
      calc ‖Φ‖ = ‖Ωu + (Φ - Ωu)‖ := by rw [← h1]
        _ ≤ ‖Ωu‖ + ‖Φ - Ωu‖ := norm_add_le _ _
        _ ≤ ‖Ωu‖ + Kβ * ε := by linarith
    have hCC : crLatC hL C = c * Real.sqrt C₁ * C * (Real.sqrt C₃ * Real.sqrt C₂) := rfl
    have hpre : 0 ≤ c * Real.sqrt C₁ := by positivity
    calc ‖Φ‖ ≤ ‖Ωu‖ + Kβ * ε := hΦle
      _ ≤ c * Real.sqrt C₁ * (C * N) + Kβ * ε := by
          gcongr
          exact hΩu.trans (mul_le_mul_of_nonneg_left hXu hpre)
      _ = crLatC hL C * ‖Sa Ωu‖ + Kβ * ε := by rw [hCC]; ring
      _ ≤ crLatC hL C * (‖Sa Φ‖ + ‖Sa‖ * (Kβ * ε)) + Kβ * ε := by
          gcongr
          exact crLatC_nonneg hL hC0
      _ = _ := by ring
  -- let `ε → 0`
  have hM : 0 ≤ crLatC hL C * ‖Sa‖ + 1 := by
    have := crLatC_nonneg hL hC0; positivity
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  by_cases hK0 : Kβ = 0
  · have h := key 1 one_pos
    rw [hK0, zero_mul, mul_zero, add_zero] at h
    linarith
  · have hKpos : 0 < Kβ := lt_of_le_of_ne hKβ (Ne.symm hK0)
    have hMpos : 0 < crLatC hL C * ‖Sa‖ + 1 := by
      have := crLatC_nonneg hL hC0; positivity
    have hε : 0 < δ / ((crLatC hL C * ‖Sa‖ + 1) * Kβ) := div_pos hδ (mul_pos hMpos hKpos)
    have h := key _ hε
    have heq : (crLatC hL C * ‖Sa‖ + 1) * (Kβ * (δ / ((crLatC hL C * ‖Sa‖ + 1) * Kβ))) = δ := by
      have := hMpos.ne'
      field_simp
    rw [heq] at h
    exact h

/-- **The lattice transfer (AH78, second half), proved.** -/
theorem caroRogersLatticeTransfer : CaroRogersLatticeTransfer := by
  intro hR3 L c_min C_max K hL hc_min hK
  have hR : 0 < crRad L := by unfold crRad; positivity
  obtain ⟨C, S, hCS⟩ := hR3 (crRad L) (K / (2 * c_min)) hR (by positivity)
  exact ⟨crLatC hL C, max 1 S, hasCaroRogersAdjointAPrioriEst_of_R3Est hL hc_min hK hCS⟩

/-- **AH76's lattice adjoint a priori estimate holds for every class `(L, c_min, C_max, K)`,
unconditionally** (Caro–Rogers 2016 Proposition 2.4 on the `2L`-lattice). -/
theorem exists_hasCaroRogersAdjointAPrioriEst {L c_min C_max K : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hK : 0 ≤ K) :
    ∃ C_CR S_CR : ℝ, HasCaroRogersAdjointAPrioriEst L c_min C_max K hL hc_min hK C_CR S_CR :=
  caroRogersLatticeTransfer CaroRogersProp24R3.caroRogersR3Target L c_min C_max K hL hc_min hK

/-- **Unrestricted large-Lipschitz 3D Calderón uniqueness (Caro–Rogers 2016, `n = 3`),
with no hypothesis beyond the class and equal Dirichlet-to-Neumann maps.** AH76's
`caro_rogers_unrestricted_lipschitz_calderon_3D_H1` with its lattice contract discharged. -/
theorem caro_rogers_lipschitz_calderon_3D {R L c_min C_max K : ℝ}
    (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L) (hc_min : 0 < c_min) (hK : 0 ≤ K)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁_cont : Continuous γ₁) (hγ₂_cont : Continuous γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hlip₁ : ∀ x y : R3, |γ₁ x - γ₁ y| ≤ K * ‖x - y‖)
    (hlip₂ : ∀ x y : R3, |γ₂ x - γ₂ y| ≤ K * ‖x - y‖)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min
      (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₁_cont)
        (isAnisoElliptic_isoMat3 hbnd₁))
      (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₂_cont)
        (isAnisoElliptic_isoMat3 hbnd₂))) :
    γ₁ = γ₂ :=
  caro_rogers_lipschitz_calderon_3D_of_R3 CaroRogersProp24R3.caroRogersR3Target
    caroRogersLatticeTransfer hL hR hRL hc_min hK hγ₁_cont hγ₂_cont hsupp₁ hsupp₂ hbnd₁ hbnd₂
    hlip₁ hlip₂ hdtn

end MathlibExt.Analysis.Scattering.CaroRogersLatticeAssembly3D
