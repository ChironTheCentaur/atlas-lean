/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NormalCutFlowKernel3D
public import MathlibExt.Analysis.Scattering.ScatBendEFrame3D
public import MathlibExt.Analysis.Scattering.ScatScaleBendEFrame3D
public import MathlibExt.Analysis.Scattering.PolarBoxLargeScale3D
public import MathlibExt.Analysis.Scattering.NormalOpPsiCut3D
public import MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D
public import MathlibExt.Analysis.Scattering.LaunchBoxFeed3D
public import MathlibExt.Analysis.Scattering.LaunchPsiFacts3D
public import MathlibExt.Analysis.Scattering.LaunchFarBox3D
public import MathlibExt.Analysis.Scattering.BoxKernelFactorCompare3D
public import MathlibExt.Analysis.Scattering.BoxKernelRayBounds3D
public import MathlibExt.Analysis.Scattering.CurveShapeRateKernel3D
public import MathlibExt.Analysis.Scattering.ScatCommutatorBound3D
public import MathlibExt.Analysis.Scattering.BoxModelChristoffel3D
public import MathlibExt.Analysis.Scattering.BoxCurveTaylor3D
public import MathlibExt.Analysis.Scattering.BoxModelOwnBend3D
public import MathlibExt.Analysis.Scattering.ChartLaunchPsiBox3D
public import MathlibExt.Analysis.Scattering.NormalKernelChainRule3D
public import MathlibExt.Analysis.Scattering.LaunchStayPositive3D
public import MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D

/-!
# Global Kernel Decay, Schur Bounds, and `GoodNormal` (`NormalCutGlobalSchur3D`, Hook 1)

WIP scratch draft (uncompiled, `0 sorry`): Section 1 helpers + Hook 1 (`sec2`–`sec2g`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NormalCutGlobalSchur3D

open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace FourierTransform
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6 Vec3C CurveFamily ScatChart)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D xc ρc Ψ pullMetric region s₀
  scale)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt TrueFam)
open MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D (NormalKernelCoVAE)
open MathlibExt.Analysis.Scattering.TensorChartClassWitness3D (χ₁ χ₁_ne_zero_iff)
open MathlibExt.Analysis.Scattering.BoxDataTransport3D (AffBox tr tr_ae sT lintegral_sT_sq)
open MathlibExt.Analysis.Scattering.BoxChainPolar3D (PolarBoxFamily mulCut mulCut_ae)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (polarBox boxSet isClosed_boxSet
  norm_le_of_box a1C a2C bC)
open MathlibExt.Analysis.Scattering.PolarBoxCover3D (ovlNum rowT rowT_pos)
open MathlibExt.Analysis.Scattering.PolarBoxFamily3D (boxH1 famA)
open MathlibExt.Analysis.Scattering.PolarBoxLargeScale3D (phiScale psiScale contDiff_phiScale
  abs_phiScale_le phiScale_mul_psiScale etaLarge etaLarge_pos familyR familyR_facts
  tsum_chi_sq_le_R GφUnit GφUnit_nonneg)
open MathlibExt.Analysis.Scattering.DivL2Extension3D (cutL)
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (L2S)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.ScatCutKernelFourier3D (cutEps cutEps_pos psiCut
  psiCut_eq_zero cutNormalKernel)
open MathlibExt.Analysis.Scattering.ScatCutOpL23D (cutNormalOpL2 WIntS6 boxH1_add_le boxH1_sub_le
  boxH1_neg frozenKernel_cutNormal)
open MathlibExt.Analysis.Scattering.ScatBendEFrame3D (cutNormalOp_eframe_boxH1_le
  bend_symbol_fourier_expansion)
open MathlibExt.Analysis.Scattering.NormalOpPsiCut3D (launchOp launchP GoodNormal ntPsi
  normalKernelCoVAE_ntPsi_body psiCutWeight_ne_zero)
open MathlibExt.Analysis.Scattering.CapCoverTrueFam3D (MetricTrueFamData)
open MathlibExt.Analysis.Scattering.NormalCutFlowKernel3D (famMD famMD_pos etaBend etaBend_pos
  ownBendAt bend_floor_of_data wtPsi CapExpPkg exists_capExpPkg expAt psiAt kernelTrue
  kernelTrueAbs etaKernel etaKernel_pos launchOp_eq_global_kernel)
open MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D (CExpKernel decayProf)
open MathlibExt.Analysis.Scattering.ScatCommutatorBound3D (cexp_h1_bound sum_sq_matrix_le)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq halfWeight)
open MathlibExt.Analysis.Scattering.PolarBoxFamily3D (comp)
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (wSq_le_of_weak)



/-- `1 / R` gradient bound for `phiScale R` (alias of `norm_fderiv_phiScale_le`). -/
theorem fderiv_phiScale_le {R : ℝ} (hR : 0 < R) (Z : E3) :
    ‖fderiv ℝ (phiScale R) Z‖ ≤ GφUnit / R :=
  PolarBoxLargeScale3D.norm_fderiv_phiScale_le hR Z

/-- `phiScale R Z ≠ 0` forces `Z ∈ boxSet R` (via `phiScale · psiScale = phiScale`). -/
theorem mem_boxSet_of_phiScale_ne {R : ℝ} (hR : 0 < R) {Z : E3} (h : phiScale R Z ≠ 0) :
    Z ∈ boxSet R := by
  refine PolarBoxLargeScale3D.mem_boxSet_of_psiScale_ne hR fun hψ => h ?_
  have := PolarBoxLargeScale3D.phiScale_mul_psiScale R Z
  rw [hψ, mul_zero] at this
  exact this.symm

/-! ## Section 1: `nbrSet`, `mulInd`, Box Cutoff Identities, and `NormalKernelCoVAE` -/

section Helpers

variable {K : ChartClass}

/-- The `4 R`-dilated neighborhood box `Φ_j(boxSet (4 * R))` in chart coordinates. -/
def nbrSet (_c : ChartAt K) (R : ℝ) (B : AffBox) : Set E3 :=
  B.map '' boxSet (4 * R)

lemma measurableSet_nbrSet (c : ChartAt K) {R : ℝ} (hR : 0 ≤ R) (B : AffBox) :
    MeasurableSet (nbrSet c R B) := by
  have hcomp : IsCompact (boxSet (4 * R)) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_boxSet (4 * R))
      ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨8 * R, fun Z hZ => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_le_of_box hZ).trans (by linarith)⟩)
  exact (hcomp.image B.continuous_map).isClosed.measurableSet

/-- Indicator multiplication `1_S • u` on `c.ch.L2F K.r` (returns `0` if `S` is not measurable). -/
def mulInd {c : ChartAt K} (S : Set E3) (u : c.ch.L2F K.r) : c.ch.L2F K.r :=
  open Classical in
  if hS : MeasurableSet S then
    ((Lp.memLp u).of_le
      ((Lp.aestronglyMeasurable u).indicator hS)
      (Filter.Eventually.of_forall fun z => by
        by_cases hz : z ∈ S <;> simp [Set.indicator, hz])).toLp
      (S.indicator (u : E3 → Sym6))
  else 0

lemma mulInd_ae_of_measurable {c : ChartAt K} {S : Set E3} (hS : MeasurableSet S)
    (u : c.ch.L2F K.r) :
    (mulInd S u : E3 → Sym6) =ᵐ[c.ch.measureF K.r] S.indicator (u : E3 → Sym6) := by
  classical
  unfold mulInd
  rw [dite_eq_left hS]
  exact MemLp.coeFn_toLp _

/-- Convenience form of `mulInd_ae` specialized to `nbrSet c R B` (always compact hence measurable). -/
theorem mulInd_ae {c : ChartAt K} (S : Set E3) (u : c.ch.L2F K.r)
    (hS : MeasurableSet S := by assumption) :
    (mulInd S u : E3 → Sym6) =ᵐ[c.ch.measureF K.r] S.indicator (u : E3 → Sym6) :=
  mulInd_ae_of_measurable hS u

/-- `cutL φ` acts pointwise a.e. by scalar multiplication by `(φ Z : ℂ)`. -/
lemma cutL_ae {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) {M : ℝ} (hM : ∀ Z, |φ Z| ≤ M) (w : L2S) :
    (cutL φ hφ hM w : E3 → Sym6) =ᵐ[volume] fun Z => (φ Z : ℂ) • (w : E3 → Sym6) Z := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hmem : ∀ v : L2S, MemLp (fun Z => (φ Z : ℂ) • (v : E3 → Sym6) Z) 2 volume := fun v =>
    (Lp.memLp v).of_le
      ((Complex.continuous_ofReal.comp hφ.continuous).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable v))
      (Filter.Eventually.of_forall fun Z => by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hM Z) (norm_nonneg _))
  let Tmul : L2S →L[ℂ] L2S :=
    LinearMap.mkContinuous
      { toFun := fun v => (hmem v).toLp _
        map_add' := fun v₁ v₂ => Lp.ext (by
          filter_upwards [(hmem (v₁ + v₂)).coeFn_toLp, (hmem v₁).coeFn_toLp,
            (hmem v₂).coeFn_toLp, Lp.coeFn_add v₁ v₂,
            Lp.coeFn_add ((hmem v₁).toLp _) ((hmem v₂).toLp _)] with Z h1 h2 h3 h4 h5
          rw [h5, Pi.add_apply, h1, h2, h3, h4, Pi.add_apply, smul_add])
        map_smul' := fun a v => Lp.ext (by
          filter_upwards [(hmem (a • v)).coeFn_toLp, (hmem v).coeFn_toLp,
            Lp.coeFn_smul a v, Lp.coeFn_smul a ((hmem v).toLp _)] with Z h1 h2 h3 h4
          rw [RingHom.id_apply, h4, Pi.smul_apply, h1, h2, h3, Pi.smul_apply, smul_comm]) }
      M fun v => by
        change ‖(hmem v).toLp _‖ ≤ M * ‖v‖
        rw [Lp.norm_toLp, Lp.norm_def]
        have hle : eLpNorm (fun Z => (φ Z : ℂ) • (v : E3 → Sym6) Z) 2 volume ≤
            eLpNorm (fun Z => M • (v : E3 → Sym6) Z) 2 volume :=
          eLpNorm_mono_ae (Filter.Eventually.of_forall fun Z => by
            rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_of_nonneg hM0]
            exact mul_le_mul_of_nonneg_right (hM Z) (norm_nonneg _))
        have hsc := eLpNorm_const_smul M (v : E3 → Sym6) (p := 2) (μ := volume)
        rw [Real.enorm_eq_ofReal hM0] at hsc
        have h1 := hle.trans hsc.le
        have hfin : eLpNorm (v : E3 → Sym6) 2 volume ≠ ⊤ := (Lp.memLp v).eLpNorm_ne_top
        calc (eLpNorm (fun Z => (φ Z : ℂ) • (v : E3 → Sym6) Z) 2 volume).toReal
            ≤ (ENNReal.ofReal M * eLpNorm (v : E3 → Sym6) 2 volume).toReal :=
              ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1
          _ = M * (eLpNorm (v : E3 → Sym6) 2 volume).toReal := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0]
  have heq : cutL φ hφ hM = Tmul := by
    refine DivL2Extension3D.eq_of_eq_on_C1c fun s => ?_
    rw [DivL2Extension3D.cutL_toL2 φ hφ hM s]
    refine Lp.ext ?_
    filter_upwards [(hmem (DivL2Extension3D.toL2 s)).coeFn_toLp,
      MemLp.coeFn_toLp (DivL2Extension3D.memLp_vec _),
      MemLp.coeFn_toLp (DivL2Extension3D.memLp_vec _)] with Z h1 h2 h3
    rw [h1, h2, h3]
    ext i; simp [DivL2Extension3D.cutLin, DivL2Extension3D.vec]
  rw [heq]
  exact (hmem w).coeFn_toLp

/-- **`tr (Y.cut j u) = cutL φ₀ (tr (mulInd (nbrSet j) u))`** since `φ₀` vanishes outside
`boxSet R ⊆ boxSet (4 * R)`. -/
theorem tr_cut_eq_cutL_nbr {c : ChartAt K} {R : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    {F : ℝ} (hF : 1 ≤ F) {δ : ℝ}
    (j : (familyR c hR hη F (one_pos.trans_le hF) δ).ι) (u : c.ch.L2F K.r) :
    let P := familyR c hR hη F (one_pos.trans_le hF) δ
    let Y := P.toBoxFamily
    tr c.ch K.r (P.box j).B (Y.cut j u) =
      cutL (Y.B j).φ (Y.B j).contDiff1 (Y.B j).le_one
        (tr c.ch K.r (P.box j).B (mulInd (nbrSet c R (P.box j).B) u)) := by
  intro P Y
  have hS : MeasurableSet (nbrSet c R (P.box j).B) := measurableSet_nbrSet c hR.le (P.box j).B
  refine Lp.ext ?_
  have h1 := tr_ae c.ch K.r (P.box j).B (Y.cut j u)
  have h2 := cutL_ae (Y.B j).contDiff1 (Y.B j).le_one
    (tr c.ch K.r (P.box j).B (mulInd (nbrSet c R (P.box j).B) u))
  have h3 := tr_ae c.ch K.r (P.box j).B (mulInd (nbrSet c R (P.box j).B) u)
  have hmap_ae : ∀ {f g : E3 → Sym6}, f =ᵐ[c.ch.measureF K.r] g →
      ∀ᵐ Z ∂volume, sT c.ch K.r (P.box j).B Z • f ((P.box j).B.map Z) =
        sT c.ch K.r (P.box j).B Z • g ((P.box j).B.map Z) := fun hfg =>
    BoxDataTransport3D.tr_congr_ae c.ch K.r (P.box j).B hfg
  filter_upwards [h1, h2, h3, hmap_ae (P.cut_ae j u),
    hmap_ae (mulInd_ae_of_measurable hS u)] with Z hZ1 hZ2 hZ3 hZ4 hZ5
  rw [hZ1, hZ2, hZ3, hZ4, hZ5]
  change (sT c.ch K.r (P.box j).B Z : ℝ) •
      (((phiScale R ((P.box j).B.inv ((P.box j).B.map Z)) : ℝ) : ℂ) •
        (u : E3 → Sym6) ((P.box j).B.map Z)) =
    ((phiScale R Z : ℝ) : ℂ) •
      ((sT c.ch K.r (P.box j).B Z : ℝ) •
        (nbrSet c R (P.box j).B).indicator (u : E3 → Sym6) ((P.box j).B.map Z))
  rw [AffBox.inv_map]
  by_cases hφ : phiScale R Z = 0
  · simp [hφ]
  · have hZ : Z ∈ boxSet R := mem_boxSet_of_phiScale_ne hR hφ
    have hmem : ((P.box j).B.map Z) ∈ nbrSet c R (P.box j).B :=
      ⟨Z, fun i => (hZ i).trans (by linarith), rfl⟩
    rw [Set.indicator_of_mem hmem, smul_comm]

/-- Linearity of `tr ∘ Y.cut j`. -/
theorem tr_cut_add {c : ChartAt K} {R : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    {F : ℝ} (hF : 1 ≤ F) {δ : ℝ}
    (j : (familyR c hR hη F (one_pos.trans_le hF) δ).ι) (u v : c.ch.L2F K.r) :
    let P := familyR c hR hη F (one_pos.trans_le hF) δ
    let Y := P.toBoxFamily
    tr c.ch K.r (P.box j).B (Y.cut j (u + v)) =
      tr c.ch K.r (P.box j).B (Y.cut j u) + tr c.ch K.r (P.box j).B (Y.cut j v) := by
  intro P Y
  rw [← map_add]
  congr 1
  refine Lp.ext ?_
  filter_upwards [P.cut_ae j (u + v), P.cut_ae j u, P.cut_ae j v,
    Lp.coeFn_add u v, Lp.coeFn_add (Y.cut j u) (Y.cut j v)] with z h1 h2 h3 h4 h5
  rw [h5, Pi.add_apply, h1, h2, h3, h4, Pi.add_apply, smul_add]

/-- **`NormalKernelCoVAE K (ntPsi K (wtPsi K))`** for every class with `K.χ = χ₁`. -/
theorem normalKernelCoVAE_ntPsi (hχ : K.χ = χ₁) :
    NormalKernelCoVAE K (ntPsi K (wtPsi K)) := by
  refine normalKernelCoVAE_ntPsi_body K fun c F z l θ hne => ?_
  have hψ : psiCut cutEps l ≠ 0 := psiCutWeight_ne_zero hne
  have hlt : |l| < 1 / 4 := by
    by_contra hge
    exact hψ (psiCut_eq_zero cutEps_pos (by unfold cutEps; linarith [not_lt.1 hge]))
  rw [hχ, χ₁_ne_zero_iff]
  linarith

end Helpers


/-! ## Hook 1 Core: `exists_goodNormal_and_global_decay` & Far-Threshold Schur Engine -/

section GlobalSchurImpl

variable {K : ChartClass}

/-- For `A ∘ B = id` on `ℝ³` with `‖A - id‖ ≤ 1 / 2`, `|det B|⁻¹ = |det A| ≤ 21`. -/
lemma det_inv_le_of_near_id {A B : E3 →L[ℝ] E3}
    (hcomp : A.comp B = ContinuousLinearMap.id ℝ E3)
    (hA : ‖A - ContinuousLinearMap.id ℝ E3‖ ≤ 1 / 2) :
    |((B : E3 →ₗ[ℝ] E3).det)|⁻¹ ≤ 21 := by
  have hdet_mul : (A : E3 →ₗ[ℝ] E3).det * (B : E3 →ₗ[ℝ] E3).det = 1 := by
    rw [← LinearMap.det_comp]
    have heq : (A : E3 →ₗ[ℝ] E3).comp (B : E3 →ₗ[ℝ] E3) = LinearMap.id := by
      ext v; exact congrArg (fun f : E3 →L[ℝ] E3 => f v) hcomp
    rw [heq, LinearMap.det_id]
  have hBne : (B : E3 →ₗ[ℝ] E3).det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdet_mul; norm_num at hdet_mul
  have hinv : |((B : E3 →ₗ[ℝ] E3).det)|⁻¹ = |((A : E3 →ₗ[ℝ] E3).det)| := by
    have h1 : |((A : E3 →ₗ[ℝ] E3).det)| * |((B : E3 →ₗ[ℝ] E3).det)| = 1 := by
      rw [← abs_mul, hdet_mul, abs_one]
    exact eq_of_mul_eq_mul_right (abs_pos.2 hBne).ne' (by
      rw [inv_mul_cancel₀ (abs_pos.2 hBne).ne', h1])
  rw [hinv, NormalKernelChainRule3D.det_eq_matrix, Matrix.det_fin_three]
  have hAop : ‖A‖ ≤ 3 / 2 := by
    have h1 := norm_sub_norm_le A (ContinuousLinearMap.id ℝ E3)
    have hid : ‖ContinuousLinearMap.id ℝ E3‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith
  have hent : ∀ i j : Fin 3, |A (EuclideanSpace.single j (1 : ℝ)) i| ≤ 3 / 2 := fun i j => by
    have h1 : |A (EuclideanSpace.single j (1 : ℝ)) i| ≤ ‖A (EuclideanSpace.single j (1 : ℝ))‖ := by
      simpa using EuclideanSpace.norm_proj_le i (A (EuclideanSpace.single j (1 : ℝ)))
    have h2 : ‖A (EuclideanSpace.single j (1 : ℝ))‖ ≤ ‖A‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
      A.le_opNorm _
    have h3 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    rw [h3, mul_one] at h2
    exact h1.trans (h2.trans hAop)
  have hprod : ∀ i₁ j₁ i₂ j₂ i₃ j₃ : Fin 3,
      |A (EuclideanSpace.single j₁ 1) i₁ * A (EuclideanSpace.single j₂ 1) i₂ *
        A (EuclideanSpace.single j₃ 1) i₃| ≤ 27 / 8 := fun i₁ j₁ i₂ j₂ i₃ j₃ => by
    rw [abs_mul, abs_mul]
    have h1 := hent i₁ j₁; have h2 := hent i₂ j₂; have h3 := hent i₃ j₃
    calc _ ≤ (3 / 2) * (3 / 2) * (3 / 2) := by gcongr
      _ = 27 / 8 := by norm_num
  simp only [Matrix.of_apply]
  have t1 := hprod 0 0 1 1 2 2
  have t2 := hprod 0 1 1 2 2 0
  have t3 := hprod 0 2 1 0 2 1
  have t4 := hprod 0 2 1 1 2 0
  have t5 := hprod 0 1 1 0 2 2
  have t6 := hprod 0 0 1 2 2 1
  have habs := abs_add_le
    (A (EuclideanSpace.single 0 1) 0 * A (EuclideanSpace.single 1 1) 1 *
        A (EuclideanSpace.single 2 1) 2 +
      A (EuclideanSpace.single 1 1) 0 * A (EuclideanSpace.single 2 1) 1 *
        A (EuclideanSpace.single 0 1) 2 +
      A (EuclideanSpace.single 2 1) 0 * A (EuclideanSpace.single 0 1) 1 *
        A (EuclideanSpace.single 1 1) 2)
    (-(A (EuclideanSpace.single 2 1) 0 * A (EuclideanSpace.single 1 1) 1 *
        A (EuclideanSpace.single 0 1) 2) -
      A (EuclideanSpace.single 1 1) 0 * A (EuclideanSpace.single 0 1) 1 *
        A (EuclideanSpace.single 2 1) 2 -
      A (EuclideanSpace.single 0 1) 0 * A (EuclideanSpace.single 2 1) 1 *
        A (EuclideanSpace.single 1 1) 2)
  have hrew : ∀ a b c d e f : ℝ, a + b + c - d - e - f = (a + b + c) + (-d - e - f) := by
    intros; ring
  rw [hrew]
  have hA1 := abs_add_le
    (A (EuclideanSpace.single 0 1) 0 * A (EuclideanSpace.single 1 1) 1 *
        A (EuclideanSpace.single 2 1) 2 +
      A (EuclideanSpace.single 1 1) 0 * A (EuclideanSpace.single 2 1) 1 *
        A (EuclideanSpace.single 0 1) 2)
    (A (EuclideanSpace.single 2 1) 0 * A (EuclideanSpace.single 0 1) 1 *
      A (EuclideanSpace.single 1 1) 2)
  have hA2 := abs_add_le
    (A (EuclideanSpace.single 0 1) 0 * A (EuclideanSpace.single 1 1) 1 *
      A (EuclideanSpace.single 2 1) 2)
    (A (EuclideanSpace.single 1 1) 0 * A (EuclideanSpace.single 2 1) 1 *
      A (EuclideanSpace.single 0 1) 2)
  have hB1 := abs_sub
    (-(A (EuclideanSpace.single 2 1) 0 * A (EuclideanSpace.single 1 1) 1 *
        A (EuclideanSpace.single 0 1) 2) -
      A (EuclideanSpace.single 1 1) 0 * A (EuclideanSpace.single 0 1) 1 *
        A (EuclideanSpace.single 2 1) 2)
    (A (EuclideanSpace.single 0 1) 0 * A (EuclideanSpace.single 2 1) 1 *
      A (EuclideanSpace.single 1 1) 2)
  have hB2 := abs_sub
    (-(A (EuclideanSpace.single 2 1) 0 * A (EuclideanSpace.single 1 1) 1 *
      A (EuclideanSpace.single 0 1) 2))
    (A (EuclideanSpace.single 1 1) 0 * A (EuclideanSpace.single 0 1) 1 *
      A (EuclideanSpace.single 2 1) 2)
  rw [abs_neg] at hB2
  linarith

/-- Elementary bound `x ^ (-8 : ℝ) * rexp (-1 / (4 * x)) ≤ 4 ^ 8 * (Nat.factorial 8 : ℝ)`
for every `x > 0`. -/
lemma rpow_neg_eight_mul_exp_le {x : ℝ} (hx : 0 < x) :
    x ^ (-8 : ℤ) * rexp (-1 / (4 * x)) ≤ 4 ^ 8 * (Nat.factorial 8 : ℝ) := by
  set t := 1 / (4 * x)
  have ht : 0 < t := by positivity
  have hpow : t ^ 8 / (Nat.factorial 8 : ℝ) ≤ rexp t := by
    have := Real.sum_le_exp_of_nonneg ht.le 9
    have hmem : (8 : ℕ) ∈ Finset.range 9 := by decide
    have hle := Finset.single_le_sum (f := fun i => t ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) hmem
    exact hle.trans this
  have hte : t ^ 8 * rexp (-t) ≤ (Nat.factorial 8 : ℝ) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial 8 : ℝ))).1 hpow
    linarith
  have hrew : x ^ (-8 : ℤ) * rexp (-1 / (4 * x)) = 4 ^ 8 * (t ^ 8 * rexp (-t)) := by
    have hx8 : x ^ (-8 : ℤ) = (x ^ 8)⁻¹ := by simp [zpow_neg]
    have hneg : -1 / (4 * x) = -t := by simp only [t]; ring
    rw [hx8, hneg]
    dsimp only [t]; field_simp [hx.ne']
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hte (by positivity)

/-- Elementary 1D integral bound `∫ t : ℝ, |t| ^ (-1 / 2 : ℝ) * rexp (-b * |t|) ≤ 4 + 2 / b`
and `∫ t : ℝ, rexp (-b * |t|) ≤ 2 / b` for `b > 0`. -/
lemma integrable_abs_rpow_neg_half_exp {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ => |t| ^ (-1 / 2 : ℝ) * rexp (-b * |t|)) ∧
    Integrable (fun t : ℝ => rexp (-b * |t|)) ∧
    (∫ t : ℝ, |t| ^ (-1 / 2 : ℝ) * rexp (-b * |t|)) ≤ 4 + 2 / b ∧
    (∫ t : ℝ, rexp (-b * |t|)) ≤ 2 / b := by
  have he_pos : IntegrableOn (fun t : ℝ => rexp (-b * t)) (Ioi 0) := by
    simpa [mul_comm] using integrableOn_exp_mul_Ioi (a := -b) (by linarith) 0
  have he_int : Integrable (fun t : ℝ => rexp (-b * |t|)) := by
    have h1 : IntegrableOn (fun t : ℝ => rexp (-b * |t|)) (Ioi 0) :=
      he_pos.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
    have h2 : IntegrableOn (fun t : ℝ => rexp (-b * |t|)) (Iio 0) := by
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext t; simp
      rw [← hpre]
      exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (g := fun t : ℝ => rexp (-b * |t|)) (MeasurableEquiv.neg ℝ).measurableEmbedding).2
        (h1.congr_fun (fun t _ => by simp) measurableSet_Ioi)
    have hu : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) =ᵐ[volume] (univ : Set ℝ) := by
      have : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by ext x; simp [lt_or_gt_iff_ne]
      rw [this, ae_eq_univ, compl_compl]; exact measure_singleton 0
    rw [← integrableOn_univ, ← integrableOn_congr_set_ae hu]
    exact h1.union h2
  have he_val : (∫ t : ℝ, rexp (-b * |t|)) ≤ 2 / b := by
    have hu : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) =ᵐ[volume] (univ : Set ℝ) := by
      have : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by ext x; simp [lt_or_gt_iff_ne]
      rw [this, ae_eq_univ, compl_compl]; exact measure_singleton 0
    rw [← setIntegral_univ, ← setIntegral_congr_set hu,
      setIntegral_union (Set.Ioi_disjoint_Iio le_rfl) measurableSet_Iio
        he_int.integrableOn he_int.integrableOn,
      ← integral_comp_neg_Ioi (a := (0 : ℝ))]
    simp only [neg_zero, abs_neg]
    have hpos_eq : ∫ t in Ioi (0 : ℝ), rexp (-b * |t|) = ∫ t in Ioi (0 : ℝ), rexp (-b * t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [abs_of_pos ht]
    rw [hpos_eq, integral_exp_mul_Ioi (a := -b) (by linarith) 0]
    simp only [mul_zero, Real.exp_zero]
    have : -(1 / -b) + -(1 / -b) = 2 / b := by field_simp [hb.ne']; ring
    linarith
  have hr_Ioc : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hr_pos_01 : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ) * rexp (-b * t)) (Ioc 0 1) := by
    refine hr_Ioc.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun t ht => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1.le _),
      abs_of_pos (Real.exp_pos _)]
    have h1 : rexp (-b * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _) h1
  have hr_pos_1 : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ) * rexp (-b * t)) (Ioi 1) := by
    refine (he_pos.mono_set (Ioi_subset_Ioi zero_le_one)).mono' (by fun_prop)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_))
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
      abs_of_pos (Real.exp_pos _)]
    have hr1 : t ^ (-1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
    exact mul_le_of_le_one_left (Real.exp_pos _).le hr1
  have hr_pos : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ) * rexp (-b * t)) (Ioi 0) := by
    have hu : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
    rw [← hu]; exact hr_pos_01.union hr_pos_1
  have hr_int : Integrable (fun t : ℝ => |t| ^ (-1 / 2 : ℝ) * rexp (-b * |t|)) := by
    have h1 : IntegrableOn (fun t : ℝ => |t| ^ (-1 / 2 : ℝ) * rexp (-b * |t|)) (Ioi 0) :=
      hr_pos.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
    have h2 : IntegrableOn (fun t : ℝ => |t| ^ (-1 / 2 : ℝ) * rexp (-b * |t|)) (Iio 0) := by
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext t; simp
      rw [← hpre]
      exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (g := fun t : ℝ => |t| ^ (-1 / 2 : ℝ) * rexp (-b * |t|))
        (MeasurableEquiv.neg ℝ).measurableEmbedding).2
        (h1.congr_fun (fun t _ => by simp) measurableSet_Ioi)
    have hu : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) =ᵐ[volume] (univ : Set ℝ) := by
      have : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by ext x; simp [lt_or_gt_iff_ne]
      rw [this, ae_eq_univ, compl_compl]; exact measure_singleton 0
    rw [← integrableOn_univ, ← integrableOn_congr_set_ae hu]
    exact h1.union h2
  have hr_val : (∫ t : ℝ, |t| ^ (-1 / 2 : ℝ) * rexp (-b * |t|)) ≤ 4 + 2 / b := by
    have hu : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) =ᵐ[volume] (univ : Set ℝ) := by
      have : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by ext x; simp [lt_or_gt_iff_ne]
      rw [this, ae_eq_univ, compl_compl]; exact measure_singleton 0
    rw [← setIntegral_univ, ← setIntegral_congr_set hu,
      setIntegral_union (Set.Ioi_disjoint_Iio le_rfl) measurableSet_Iio
        hr_int.integrableOn hr_int.integrableOn,
      ← integral_comp_neg_Ioi (a := (0 : ℝ))]
    simp only [neg_zero, abs_neg]
    have hpos_eq : ∫ t in Ioi (0 : ℝ), |t| ^ (-1 / 2 : ℝ) * rexp (-b * |t|) =
        ∫ t in Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) * rexp (-b * t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [abs_of_pos ht]
    rw [hpos_eq]
    have hsplit : ∫ t in Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) * rexp (-b * t) =
        (∫ t in Ioc (0 : ℝ) 1, t ^ (-1 / 2 : ℝ) * rexp (-b * t)) +
        (∫ t in Ioi (1 : ℝ), t ^ (-1 / 2 : ℝ) * rexp (-b * t)) := by
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi hr_pos_01 hr_pos_1,
        Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    have hpart1 : ∫ t in Ioc (0 : ℝ) 1, t ^ (-1 / 2 : ℝ) * rexp (-b * t) ≤ 2 := by
      have h1 : ∫ t in Ioc (0 : ℝ) 1, t ^ (-1 / 2 : ℝ) * rexp (-b * t) ≤
          ∫ t in Ioc (0 : ℝ) 1, t ^ (-1 / 2 : ℝ) :=
        setIntegral_mono_on hr_pos_01 hr_Ioc measurableSet_Ioc fun t ht =>
          mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _)
            (Real.exp_le_one_iff.2 (by nlinarith [ht.1]))
      have h2 : ∫ t in Ioc (0 : ℝ) 1, t ^ (-1 / 2 : ℝ) = 2 := by
        rw [← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
        norm_num
      linarith
    have hpart2 : ∫ t in Ioi (1 : ℝ), t ^ (-1 / 2 : ℝ) * rexp (-b * t) ≤ 1 / b := by
      have h1 : ∫ t in Ioi (1 : ℝ), t ^ (-1 / 2 : ℝ) * rexp (-b * t) ≤
          ∫ t in Ioi (1 : ℝ), rexp (-b * t) :=
        setIntegral_mono_on hr_pos_1 (he_pos.mono_set (Ioi_subset_Ioi zero_le_one))
          measurableSet_Ioi fun t ht =>
            mul_le_of_le_one_left (Real.exp_pos _).le
              (Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt ht) (by norm_num))
      have h2 : ∫ t in Ioi (1 : ℝ), rexp (-b * t) ≤ ∫ t in Ioi (0 : ℝ), rexp (-b * t) :=
        setIntegral_mono_set he_pos (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
          (Eventually.of_forall (Ioi_subset_Ioi zero_le_one))
      have h3 : ∫ t in Ioi (0 : ℝ), rexp (-b * t) = 1 / b := by
        rw [integral_exp_mul_Ioi (a := -b) (by linarith) 0]
        simp only [mul_zero, Real.exp_zero]; field_simp [hb.ne']
      linarith
    linarith
  exact ⟨hr_int, he_int, hr_val, he_val⟩

/-- Elementary Cartesian Fubini bound in `ℝ²` (zero polar coordinates!):
`∫ p : ℝ × ℝ, (1 / √(p.1² + p.2²) + 1) * rexp (-a * √(p.1² + p.2²))` is integrable and bounded
by `(4 + 4 / a) ^ 2 + (4 / a) ^ 2` for `a > 0`. -/
lemma integral_2d_inv_norm_exp_le {a : ℝ} (ha : 0 < a) :
    let g : ℝ × ℝ → ℝ := fun p =>
      (if p.1 = 0 ∧ p.2 = 0 then 0 else (√(p.1 ^ 2 + p.2 ^ 2))⁻¹ + 1) *
        rexp (-a * √(p.1 ^ 2 + p.2 ^ 2))
    Integrable g ∧ ∫ p : ℝ × ℝ, g p ≤ (4 + 4 / a) ^ 2 + (4 / a) ^ 2 := by
  intro g
  have hb : 0 < a / 2 := half_pos ha
  obtain ⟨hr_int, he_int, hr_val, he_val⟩ := integrable_abs_rpow_neg_half_exp hb
  set f1 : ℝ → ℝ := fun t => |t| ^ (-1 / 2 : ℝ) * rexp (-(a / 2) * |t|)
  set f2 : ℝ → ℝ := fun t => rexp (-(a / 2) * |t|)
  set dom : ℝ × ℝ → ℝ := fun p => f1 p.1 * f1 p.2 + f2 p.1 * f2 p.2
  have hdom_int : Integrable dom := (hr_int.mul_prod hr_int).add (he_int.mul_prod he_int)
  have hpt : ∀ᵐ p : ℝ × ℝ ∂volume, ‖g p‖ ≤ dom p := by
    have hnull1 : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 0 := by
      have h0 : volume ({0} : Set ℝ) = 0 := measure_singleton 0
      have hpre : Prod.fst ⁻¹' ({0} : Set ℝ) = ({0} : Set ℝ) ×ˢ (univ : Set ℝ) := rfl
      rw [ae_iff]; simp only [not_not]
      have : {p : ℝ × ℝ | p.1 = 0} = ({0} : Set ℝ) ×ˢ (univ : Set ℝ) := by ext p; simp
      rw [this, Measure.volume_eq_prod, Measure.prod_prod, h0, zero_mul]
    have hnull2 : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ 0 := by
      have h0 : volume ({0} : Set ℝ) = 0 := measure_singleton 0
      rw [ae_iff]; simp only [not_not]
      have : {p : ℝ × ℝ | p.2 = 0} = (univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by ext p; simp
      rw [this, Measure.volume_eq_prod, Measure.prod_prod, h0, mul_zero]
    filter_upwards [hnull1, hnull2] with p hp1 hp2
    have hne : ¬ (p.1 = 0 ∧ p.2 = 0) := fun h => hp1 h.1
    have h1p : 0 < |p.1| := abs_pos.2 hp1
    have h2p : 0 < |p.2| := abs_pos.2 hp2
    have hrp : 0 < √(p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hlow : (|p.1| + |p.2|) / 2 ≤ √(p.1 ^ 2 + p.2 ^ 2) := by
      have hsq : ((|p.1| + |p.2|) / 2) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
        have : 0 ≤ (|p.1| - |p.2|) ^ 2 := sq_nonneg _
        rw [← sq_abs p.1, ← sq_abs p.2]; nlinarith
      calc (|p.1| + |p.2|) / 2 = √(((|p.1| + |p.2|) / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ √(p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_le_sqrt hsq
    have hexp : rexp (-a * √(p.1 ^ 2 + p.2 ^ 2)) ≤ f2 p.1 * f2 p.2 := by
      dsimp only [f2]; rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; nlinarith
    have hamgm : |p.1| * |p.2| ≤ p.1 ^ 2 + p.2 ^ 2 := by
      rw [← sq_abs p.1, ← sq_abs p.2]; nlinarith [sq_nonneg (|p.1| - |p.2|)]
    have hinv : (√(p.1 ^ 2 + p.2 ^ 2))⁻¹ ≤ |p.1| ^ (-1 / 2 : ℝ) * |p.2| ^ (-1 / 2 : ℝ) := by
      have hsq : √(|p.1| * |p.2|) ≤ √(p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_le_sqrt hamgm
      have hpos_m : 0 < √(|p.1| * |p.2|) := Real.sqrt_pos.2 (mul_pos h1p h2p)
      have hle := inv_anti₀ hpos_m hsq
      have hrw : (√(|p.1| * |p.2|))⁻¹ = |p.1| ^ (-1 / 2 : ℝ) * |p.2| ^ (-1 / 2 : ℝ) := by
        rw [Real.sqrt_mul h1p.le, mul_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_neg h1p.le, ← Real.rpow_neg h2p.le]
      exact hle.trans_eq hrw
    have hg_nn : 0 ≤ g p := by
      dsimp only [g]; rw [if_neg hne]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hg_nn]
    dsimp only [g, dom, f1]
    rw [if_neg hne, add_mul, one_mul]
    have hpart1 : (√(p.1 ^ 2 + p.2 ^ 2))⁻¹ * rexp (-a * √(p.1 ^ 2 + p.2 ^ 2)) ≤
        (|p.1| ^ (-1 / 2 : ℝ) * f2 p.1) * (|p.2| ^ (-1 / 2 : ℝ) * f2 p.2) := by
      calc _ ≤ (|p.1| ^ (-1 / 2 : ℝ) * |p.2| ^ (-1 / 2 : ℝ)) * (f2 p.1 * f2 p.2) :=
            mul_le_mul hinv hexp (Real.exp_pos _).le (by positivity)
        _ = (|p.1| ^ (-1 / 2 : ℝ) * f2 p.1) * (|p.2| ^ (-1 / 2 : ℝ) * f2 p.2) := by ring
    exact add_le_add hpart1 hexp
  have hg_meas : AEStronglyMeasurable g volume := by
    have hmeas : Measurable g := by
      dsimp only [g]
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 = 0 ∧ p.2 = 0} :=
        (measurableSet_eq_fun measurable_fst measurable_const).inter
          (measurableSet_eq_fun measurable_snd measurable_const)
      refine Measurable.mul ?_ (by fun_prop)
      exact Measurable.ite hset measurable_const (by fun_prop)
    exact hmeas.aestronglyMeasurable
  have hg_int : Integrable g := hdom_int.mono' hg_meas hpt
  have hint_le : ∫ p : ℝ × ℝ, g p ≤ ∫ p : ℝ × ℝ, dom p :=
    integral_mono_ae hg_int hdom_int (hpt.mono fun p hp => (le_abs_self _).trans hp)
  have hdom_val : ∫ p : ℝ × ℝ, dom p ≤ (4 + 4 / a) ^ 2 + (4 / a) ^ 2 := by
    dsimp only [dom]
    rw [integral_add (hr_int.mul_prod hr_int) (he_int.mul_prod he_int),
      Measure.volume_eq_prod, integral_prod_mul, integral_prod_mul]
    have h1 : 0 ≤ ∫ t : ℝ, f1 t := integral_nonneg fun t => by dsimp only [f1]; positivity
    have h2 : 0 ≤ ∫ t : ℝ, f2 t := integral_nonneg fun t => by dsimp only [f2]; positivity
    have h1_le : ∫ t : ℝ, f1 t ≤ 4 + 4 / a := by
      have : 4 + 2 / (a / 2) = 4 + 4 / a := by field_simp [ha.ne']; ring
      linarith
    have h2_le : ∫ t : ℝ, f2 t ≤ 4 / a := by
      have : 2 / (a / 2) = 4 / a := by field_simp [ha.ne']; ring
      linarith
    nlinarith
  exact ⟨hg_int, hint_le.trans hdom_val⟩

end GlobalSchurImpl

/-! ### Hook 1 Part B: Chart Geometry, 2nd-Order Ray Height & Velocity, Global Decay -/

section GlobalDecayCore

variable {K : ChartClass}

/-- Uniform upper bound on `ρc` over all charts `c : ChartAt K` with `c.η ≤ famEta K`. -/
def rhoHi (K : ChartClass) : ℝ :=
  (1 + K.dhi) * K.rhi + (1 + K.l₂) * PolarBoxFamily3D.famEta K

lemma rhoHi_pos (K : ChartClass) : 0 < rhoHi K := by
  unfold rhoHi
  have hr : 0 < K.rhi := K.rlo_pos.trans_le K.rlo_le_rhi
  have hd : 0 ≤ K.dhi := K.dlo_pos.le.trans K.dlo_le_dhi
  have hl : 0 < K.l₂ := K.l₂_pos
  have hf : 0 < PolarBoxFamily3D.famEta K := PolarBoxFamily3D.famEta_pos K.d_ceiling
  positivity

/-- Uniform chart bounds on `c.ch.region` when `c.η ≤ min (etaKernel D hDR pkg) (etaBend D)`. -/
lemma cap_chart_bounds (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) {c : ChartAt K}
    (hη : c.η ≤ min (etaKernel D hDR pkg) (etaBend D)) :
    K.rlo / 2 ≤ s₀ c.rr c.d c.η ∧
    (∀ w ∈ c.ch.region,
      0 < xc c.rr c.d c.η w ∧
      xc c.rr c.d c.η w ≤ (1 + K.l₂) * c.η ∧
      K.rlo / 2 ≤ ρc c.rr c.d c.η w ∧
      ρc c.rr c.d c.η w ≤ rhoHi K) ∧
    (∀ w ∈ c.ch.region, ∀ θ : ℝ,
      famMD D ≤ ownBendAt c w θ) := by
  have hηK : c.η ≤ etaKernel D hDR pkg := hη.trans (min_le_left _ _)
  have hηB : c.η ≤ etaBend D := hη.trans (min_le_right _ _)
  have hηZ : c.η ≤ NormalCutFlowKernel3D.etaZeta D :=
    hηK.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηF : c.η ≤ PolarBoxFamily3D.famEta K :=
    hηZ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hf := PolarBoxFamily3D.famEta_facts c.η_pos.le hηF
  have hm := c.mem
  have hrlo : 0 < K.rlo := K.rlo_pos
  have hd0 : 0 ≤ c.d := hm.d_pos.le
  have hs0_ge : K.rlo / 2 ≤ s₀ c.rr c.d c.η := by
    unfold s₀; nlinarith [hf.2.2.2.2.2.1, hm.rr_mem.1, mul_nonneg hd0 hm.rr_pos.le]
  have hs0_le : s₀ c.rr c.d c.η ≤ (1 + K.dhi) * K.rhi := by
    unfold s₀
    have h1 : (1 + c.d) * c.rr ≤ (1 + K.dhi) * K.rhi :=
      mul_le_mul (by linarith [hm.d_mem.2]) hm.rr_mem.2 hm.rr_pos.le
        (by linarith [K.dlo_pos.le.trans K.dlo_le_dhi])
    linarith [c.η_pos]
  refine ⟨hs0_ge, fun w hw => ?_, fun w hw θ => bend_floor_of_data D c hηB hw θ⟩
  have hxc_pos : 0 < xc c.rr c.d c.η w := hw.1
  have hxc_le : xc c.rr c.d c.η w ≤ (1 + K.l₂) * c.η :=
    BendPositivity3D.xc_le_of_region (O := c.O) hm.rr_pos.le hd0 c.s₀_pos hw
  have hρeq : ρc c.rr c.d c.η w = s₀ c.rr c.d c.η + xc c.rr c.d c.η w :=
    PolarCapScatChart3D.ρc_eq w
  have hρ_lo : K.rlo / 2 ≤ ρc c.rr c.d c.η w := by linarith
  have hρ_hi : ρc c.rr c.d c.η w ≤ rhoHi K := by
    unfold rhoHi
    have : (1 + K.l₂) * c.η ≤ (1 + K.l₂) * PolarBoxFamily3D.famEta K :=
      mul_le_mul_of_nonneg_left hηF (by have := K.l₂_pos; positivity)
    linarith
  exact ⟨hxc_pos, hxc_le, hρ_lo, hρ_hi⟩

/-- Second-order Taylor remainder + own-bend comparison for `psiAt` on `ball (z, z) ρ_diam`. -/
lemma psiAt_taylor_second_order (pkg : CapExpPkg K) (c : ChartAt K)
    (hη : c.η ≤ pkg.η₁) {z y : E3} (hz1 : ‖z‖ ≤ 1) (hyz : ‖y - z‖ ≤ pkg.ρψ / 2) :
    let g := pullMetric c.O c.rr c.d c.η c.G
    let ψ := ChartLaunchPsi3D.launchPsi g
      (pkg.φ (ChartLaunchPsiCap3D.capParam c.O c.rr c.d c.η)) pkg.ε₁
    let h := y - z
    psiAt pkg c z y = ψ (z, y) ∧
    ‖psiAt pkg c z y - h - (1 / 2 : ℝ) • BoxModelOwnBend3D.bil ψ z h h‖ ≤
      pkg.M₃ / 2 * ‖h‖ ^ 3 ∧
    ‖psiAt pkg c z y - h‖ ≤ (pkg.M₂ / 2 + pkg.M₃ / 2 * ‖h‖) * ‖h‖ ^ 2 ∧
    ‖fderiv ℝ (psiAt pkg c z) y - ContinuousLinearMap.id ℝ E3‖ ≤ pkg.M₂ * ‖h‖ := by
  intro g ψ h
  have hy_ball : y ∈ Metric.ball z pkg.ρψ := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith [pkg.hρψ]
  have hpsi_eq : psiAt pkg c z y = ψ (z, y) := by
    simp only [psiAt, hy_ball, ↓reduceIte]
  obtain ⟨h0, h1, _, _⟩ := pkg.hdiag c hη z (by linarith)
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), h)) ∧
      ‖iteratedFDeriv ℝ 2 ψ ((z, z) + r • ((0 : E3), h))‖ ≤ pkg.M₂ ∧
      ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), h))‖ ≤ pkg.M₃ := by
    intro r hr
    have heq : (z, z) + r • ((0 : E3), h) = (z, z + r • h) := by ext <;> simp
    rw [heq]
    have hdist : ‖(z + r • h) - z‖ ≤ pkg.ρψ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1]
      calc r * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)
        _ = ‖h‖ := one_mul _
        _ ≤ pkg.ρψ := by linarith [pkg.hρψ]
    obtain ⟨hc, hm2, hm3, _, _⟩ := pkg.hball c hη z (z + r • h) hz1 hdist
    exact ⟨hc, hm2, hm3⟩
  -- Taylor remainder of order 3 along `(0, h)`
  have ht3 := BoxCurveTaylor3D.taylor2_remainder_le (f := ψ) (x := (z, z)) (y := ((0 : E3), h))
    (M := pkg.M₃) (fun r hr => (hseg r hr).1) (fun r hr => (hseg r hr).2.2)
  have hadd : (z, z) + ((0 : E3), h) = (z, y) := by ext <;> simp [h]
  have hnorm_p : ‖((0 : E3), h)‖ = ‖h‖ := by simp [Prod.norm_def]
  have ht2_eq : BoxCurveTaylor3D.taylor2 ψ (z, z) ((0 : E3), h) =
      h + (1 / 2 : ℝ) • BoxModelOwnBend3D.bil ψ z h h := by
    unfold BoxCurveTaylor3D.taylor2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial, Nat.cast_one, inv_one, one_smul,
      iteratedFDeriv_zero_apply, h0, zero_add, iteratedFDeriv_one_apply, h1]
    have h2 : iteratedFDeriv ℝ 2 ψ (z, z) (fun _ => ((0 : E3), h)) =
        BoxModelOwnBend3D.bil ψ z h h := by
      rw [iteratedFDeriv_two_apply, BoxModelOwnBend3D.bil_apply]; rfl
    rw [h2]; norm_num
  rw [hadd, ht2_eq, hnorm_p, ← hpsi_eq] at ht3
  have hsub_eq : psiAt pkg c z y - (h + (1 / 2 : ℝ) • BoxModelOwnBend3D.bil ψ z h h) =
      psiAt pkg c z y - h - (1 / 2 : ℝ) • BoxModelOwnBend3D.bil ψ z h h := by abel
  rw [hsub_eq] at ht3
  -- Order-2 bound from `ht3` + `norm_bil_le`
  have hbil_le : ‖BoxModelOwnBend3D.bil ψ z h h‖ ≤ pkg.M₂ * ‖h‖ ^ 2 := by
    have h1 := BoxModelOwnBend3D.norm_bil_le ψ z h h
    have h2 := (hseg 0 ⟨le_rfl, zero_le_one⟩).2.1
    have h0' : (z, z) + (0 : ℝ) • ((0 : E3), h) = (z, z) := by simp
    rw [h0'] at h2
    calc _ ≤ pkg.M₂ * ‖h‖ * ‖h‖ := by gcongr
      _ = pkg.M₂ * ‖h‖ ^ 2 := by ring
  have hdiff2 : ‖psiAt pkg c z y - h‖ ≤ (pkg.M₂ / 2 + pkg.M₃ / 2 * ‖h‖) * ‖h‖ ^ 2 := by
    have htri : psiAt pkg c z y - h =
        (psiAt pkg c z y - h - (1 / 2 : ℝ) • BoxModelOwnBend3D.bil ψ z h h) +
        (1 / 2 : ℝ) • BoxModelOwnBend3D.bil ψ z h h := by abel
    rw [htri]
    calc _ ≤ ‖psiAt pkg c z y - h - (1 / 2 : ℝ) • BoxModelOwnBend3D.bil ψ z h h‖ +
            ‖(1 / 2 : ℝ) • BoxModelOwnBend3D.bil ψ z h h‖ := norm_add_le _ _
      _ ≤ pkg.M₃ / 2 * ‖h‖ ^ 3 + (1 / 2) * (pkg.M₂ * ‖h‖ ^ 2) := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          exact add_le_add ht3 (mul_le_mul_of_nonneg_left hbil_le (by norm_num))
      _ = (pkg.M₂ / 2 + pkg.M₃ / 2 * ‖h‖) * ‖h‖ ^ 2 := by ring
  -- Derivative MVT for `y' ↦ fderiv ℝ (psiAt pkg c z) y'` on `closedBall z ‖h‖`
  have hfderiv_sub : ‖fderiv ℝ (psiAt pkg c z) y - ContinuousLinearMap.id ℝ E3‖ ≤ pkg.M₂ * ‖h‖ := by
    let F : E3 → E3 →L[ℝ] E3 := fun y' =>
      (fderiv ℝ ψ (z, y')).comp (ContinuousLinearMap.inr ℝ E3 E3)
    have hF_eq : ∀ y' ∈ Metric.ball z pkg.ρψ, fderiv ℝ (psiAt pkg c z) y' = F y' := by
      intro y' hy'
      have hev : psiAt pkg c z =ᶠ[𝓝 y'] fun u => ψ (z, u) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy'] with u hu
        simp only [psiAt, hu, ↓reduceIte]
      have hcd := (pkg.hball c hη z y' hz1 (by
        rw [Metric.mem_ball, dist_eq_norm] at hy'; exact hy'.le)).1
      have hd : HasFDerivAt (fun u => ψ (z, u)) (F y') y' :=
        (hcd.differentiableAt (by norm_num)).hasFDerivAt.comp y'
          ((hasFDerivAt_const z y').prodMk (hasFDerivAt_id y'))
      exact (hd.congr_of_eventuallyEq hev).fderiv
    have hFz : F z = ContinuousLinearMap.id ℝ E3 := by
      ext v; simp only [F, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.id_apply]; exact h1 v
    rw [hF_eq y hy_ball, ← hFz]
    have hlip := (convex_closedBall z ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := F)
      (f' := fun y' => ((ContinuousLinearMap.compL ℝ E3 (E3 × E3) E3).flip
          (ContinuousLinearMap.inr ℝ E3 E3)).comp
        ((fderiv ℝ (fderiv ℝ ψ) (z, y')).comp (ContinuousLinearMap.inr ℝ E3 E3)))
      (C := pkg.M₂)
      (fun y' hy' => by
        have hy'd : ‖y' - z‖ ≤ pkg.ρψ := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hy'
          linarith [pkg.hρψ]
        have hcd := (pkg.hball c hη z y' hz1 hy'd).1
        have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ ψ) (z, y') :=
          (hcd.fderiv_right (by norm_num)).differentiableAt (by norm_num)
        have hd1 : HasFDerivAt (fun u => fderiv ℝ ψ (z, u))
            ((fderiv ℝ (fderiv ℝ ψ) (z, y')).comp (ContinuousLinearMap.inr ℝ E3 E3)) y' :=
          hdiff_fd.hasFDerivAt.comp y' ((hasFDerivAt_const z y').prodMk (hasFDerivAt_id y'))
        exact (((ContinuousLinearMap.compL ℝ E3 (E3 × E3) E3).flip
          (ContinuousLinearMap.inr ℝ E3 E3)).hasFDerivAt.comp y' hd1).hasFDerivWithinAt)
      (fun y' hy' => by
        have hy'd : ‖y' - z‖ ≤ pkg.ρψ := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hy'
          linarith [pkg.hρψ]
        have hm2 := (pkg.hball c hη z y' hz1 hy'd).2.1
        refine ContinuousLinearMap.opNorm_le_bound _ pkg.hM₂ fun v => ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
        have heq : fderiv ℝ (fderiv ℝ ψ) (z, y') ((0 : E3), v) ((0 : E3), w) =
            iteratedFDeriv ℝ 2 ψ (z, y') ![((0 : E3), v), ((0 : E3), w)] := by
          rw [iteratedFDeriv_two_apply]; rfl
        change ‖fderiv ℝ (fderiv ℝ ψ) (z, y') ((0 : E3), v) ((0 : E3), w)‖ ≤ pkg.M₂ * ‖v‖ * ‖w‖
        rw [heq]
        calc ‖iteratedFDeriv ℝ 2 ψ (z, y') ![((0 : E3), v), ((0 : E3), w)]‖
            ≤ ‖iteratedFDeriv ℝ 2 ψ (z, y')‖ * ∏ i : Fin 2, ‖(![((0 : E3), v), ((0 : E3), w)] i)‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ ≤ pkg.M₂ * (‖v‖ * ‖w‖) := by
              rw [Fin.prod_univ_two]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
              gcongr
          _ = pkg.M₂ * ‖v‖ * ‖w‖ := by ring)
      (Metric.mem_closedBall_self (norm_nonneg h))
      (by rw [Metric.mem_closedBall, dist_eq_norm])
    simpa [dist_eq_norm, h] using hlip
  exact ⟨hpsi_eq, ht3, hdiff2, hfderiv_sub⟩

/-- Exact own-bend identity at `z`:
`-(1/2) * bil ψ z (t • W_tan) (t • W_tan) 0 = (xc z ^ 2 / ρc z) * ownBendAt c z θ * t ^ 2`. -/
lemma neg_half_bil_tan_eq_ownBend (pkg : CapExpPkg K) (c : ChartAt K)
    (hη : c.η ≤ pkg.η₁) {z : E3} (hz1 : ‖z‖ ≤ 1 / 2) (t θ : ℝ) :
    let g := pullMetric c.O c.rr c.d c.η c.G
    let ψ := ChartLaunchPsi3D.launchPsi g
      (pkg.φ (ChartLaunchPsiCap3D.capParam c.O c.rr c.d c.η)) pkg.ε₁
    let W := KernelToBox3D.diagLin (scale c.rr c.d c.η z) (LaunchSphereCoV3D.lv 0 θ);
    -(1 / 2 : ℝ) * BoxModelOwnBend3D.bil ψ z (t • W) (t • W) 0 =
      (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * ownBendAt c z θ * t ^ 2 := by
  intro g ψ W
  obtain ⟨C, S, hF⟩ := pkg.hFam c hη
  have hG4 : ContDiff ℝ 4 g := by
    have h1 := (ChartLaunchPsiCap3D.contDiff_capMetric (c.metric_eq.symm ▸ K.G_smooth)).comp
      (contDiff_const (c := ChartLaunchPsiCap3D.capParam c.O c.rr c.d c.η) |>.prodMk contDiff_id)
    have h2 : (fun x => ChartLaunchPsiCap3D.capMetric c.G
        (ChartLaunchPsiCap3D.capParam c.O c.rr c.d c.η, x)) = g :=
      ChartLaunchPsiCap3D.slice_capMetric c.G c.O c.rr c.d c.η
    rwa [h2] at h1
  have hg_diff : Differentiable ℝ g := hG4.differentiable (by norm_num)
  have hg_sym : ∀ w a b, g w a b = g w b a := fun w a b => by
    simp only [g, PolarCapScatChart3D.pullMetric_apply]
    exact c.metric_eq ▸ K.G_metric.symm _ _ _
  have hg_pos : ∀ w a, a ≠ 0 → 0 < g w a a := fun w a ha =>
    PolarCapScatChart3D.pullMetric_pos c.s₀_pos (fun x => c.metric_eq ▸ K.G_metric.coercive x) w a ha
  have hg_co : GeodesicExpMapKernelSplit3D.IsCoercive (g z) :=
    ChartLaunchPsi3D.isCoercive_of_pos fun a ha => hg_pos z a ha
  have hP0 : (z, (0 : E3)) ∈ ChartLaunchPsi3D.launchP 1 pkg.ε :=
    ⟨by linarith, by simpa using lt_of_lt_of_le pkg.hε₁ (by linarith [pkg.hε₁_le])⟩
  set r := min (pkg.ρψ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos pkg.hρψ) (by norm_num)
  have hball_z : ∀ p ∈ Metric.ball (z, z) r,
      ContDiffAt ℝ 3 ψ p ∧ ‖iteratedFDeriv ℝ 3 ψ p‖ ≤ pkg.M₃ := by
    intro p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hp
    have hp1 : ‖p.1‖ ≤ 1 := by
      have htri : ‖p.1‖ ≤ ‖p.1 - z‖ + ‖z‖ := by
        simpa [sub_add_cancel] using norm_add_le (p.1 - z) z
      have h1 : ‖p.1 - z‖ < 1 / 2 := hp.1.trans_le (min_le_right _ _)
      linarith
    have hp2 : ‖p.2 - p.1‖ ≤ pkg.ρψ := by
      have htri : ‖p.2 - p.1‖ ≤ ‖p.2 - z‖ + ‖p.1 - z‖ := by
        simpa [sub_sub_sub_cancel_right] using norm_sub_le (p.2 - z) (p.1 - z)
      have h1 : ‖p.1 - z‖ < pkg.ρψ / 2 := hp.1.trans_le (min_le_left _ _)
      have h2 : ‖p.2 - z‖ < pkg.ρψ / 2 := hp.2.trans_le (min_le_left _ _)
      linarith
    obtain ⟨hc, _, hm3, _, _⟩ := pkg.hball c hη p.1 p.2 hp1 hp2
    exact ⟨hc, hm3⟩
  have hinv_z : ∀ w : E3, ‖w‖ < pkg.ε₁ →
      ψ (z, GeodesicExpMapKernelSplit3D.expMap g
        (pkg.φ (ChartLaunchPsiCap3D.capParam c.O c.rr c.d c.η)) (z, w)) = w := fun w hw =>
    (pkg.hinv c hη z w (by linarith) hw).2
  have hT1 := (BoxModelChristoffel3D.inv_first_second hF hP0 hr_pos pkg.hε₁
    (fun p hp => (hball_z p hp).1) (fun p hp => (hball_z p hp).2) hinv_z).2.2
  have hbil_chr := BoxModelChristoffel3D.bil_apply_eq_chr hg_diff hg_sym hg_pos hg_co hT1
  have hW_bil : BoxModelOwnBend3D.bil ψ z (t • W) (t • W) 0 =
      t ^ 2 * BoxModelOwnBend3D.bil ψ z W W 0 := by
    simp only [map_smul, ContinuousLinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hW_bil, hbil_chr W 0]
  have hW0 : W 0 = 0 := by simp [W, KernelToBox3D.diagLin_apply, LaunchSphereCoV3D.lv]
  have hW1 : W 1 = xc c.rr c.d c.η z * Real.cos θ := by
    simp [W, KernelToBox3D.diagLin_apply, scale, LaunchSphereCoV3D.lv]
  have hW2 : W 2 = xc c.rr c.d c.η z * Real.sin θ := by
    simp [W, KernelToBox3D.diagLin_apply, scale, LaunchSphereCoV3D.lv]
  have hsym := PolarCapScatChart3D.chr_symm hg_diff hg_sym z 0 2 1
  have hρpos : 0 < ρc c.rr c.d c.η z := PolarCapScatChart3D.ρc_pos c.s₀_pos z
  simp only [Fin.sum_univ_three, hW0, hW1, hW2, mul_zero, zero_mul, zero_add, add_zero, hsym]
  unfold ownBendAt bendForm a1C a2C bC
  field_simp [hρpos.ne']
  ring

/-- Height threshold `etaGlobalDecay` forcing all second-order ray bounds, arrival-velocity bounds,
and Subcase A/B exponential decay on `c.ch.region`. -/
def etaGlobalDecay (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) : ℝ :=
  let κ_min := famMD D
  let ρ_hi := rhoHi K
  let M₂ := pkg.M₂
  let M₃ := pkg.M₃
  let C_err := 12 * M₂ * (1 + M₂ + M₃) * (1 + ρ_hi) + 4 * M₃ * ρ_hi + 32 * M₂ + 1
  let ρ_diam := min (min (1 / 2) (pkg.ρψ / 6))
    (min (min (NormalCutFlowKernel3D.safeExpRad pkg / 4) (1 / (4 * (M₂ + M₃ + 1))))
      (min (κ_min / (40 * C_err)) (2 / (303 * (√κ_min + 1)))))
  min (min (etaKernel D hDR pkg) (etaBend D))
    (min (NormalCutFlowKernel3D.etaDiam K ρ_diam)
      (min (K.rlo / (4 * (1 + K.l₂)))
        (min (3 * κ_min / (5 * (1 + K.l₂)))
          (κ_min / (40 * C_err * (1 + K.l₂))))))

lemma etaGlobalDecay_pos (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) : 0 < etaGlobalDecay D hDR pkg := by
  unfold etaGlobalDecay
  have hκ : 0 < famMD D := famMD_pos D
  have hρ : 0 < rhoHi K := rhoHi_pos K
  have hM₂ : 0 ≤ pkg.M₂ := pkg.hM₂
  have hM₃ : 0 ≤ pkg.M₃ := pkg.hM₃
  have hC : 0 < 12 * pkg.M₂ * (1 + pkg.M₂ + pkg.M₃) * (1 + rhoHi K) +
      4 * pkg.M₃ * rhoHi K + 32 * pkg.M₂ + 1 := by positivity
  have hρd : 0 < min (min (1 / 2) (pkg.ρψ / 6))
      (min (min (NormalCutFlowKernel3D.safeExpRad pkg / 4) (1 / (4 * (pkg.M₂ + pkg.M₃ + 1))))
        (min (famMD D / (40 * (12 * pkg.M₂ * (1 + pkg.M₂ + pkg.M₃) * (1 + rhoHi K) +
          4 * pkg.M₃ * rhoHi K + 32 * pkg.M₂ + 1))) (2 / (303 * (√(famMD D) + 1))))) := by
    have h1 := pkg.hρψ
    have h2 := NormalCutFlowKernel3D.safeExpRad_pos pkg
    exact lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  have hK1 := etaKernel_pos D hDR pkg
  have hB1 := etaBend_pos D
  have hD1 := NormalCutFlowKernel3D.etaDiam_pos (K := K) hρd
  have hrlo := K.rlo_pos
  have hl2 := K.l₂_pos
  exact lt_min (lt_min hK1 hB1) (lt_min hD1 (lt_min (by positivity)
    (lt_min (by positivity) (by positivity))))

/-- **Master 2nd-order ray geometry, height preservation, arrival velocity, and Jacobian bound**
for every pair `z, y ∈ c.ch.region` with `psiAt z y = t • diagLin (scale z) (lv l θ)` and
`|l| < 1 / 4`. -/
lemma exp_ray_second_order (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) {c : ChartAt K} (hη : c.η ≤ etaGlobalDecay D hDR pkg)
    {z y : E3} (hz : z ∈ c.ch.region) (hy : y ∈ c.ch.region)
    {l θ t : ℝ} (hl : |l| < 1 / 4)
    (hpsi : psiAt pkg c z y =
      t • KernelToBox3D.diagLin (scale c.rr c.d c.η z) (LaunchSphereCoV3D.lv l θ)) :
    let d := scale c.rr c.d c.η z
    let W := KernelToBox3D.diagLin d (LaunchSphereCoV3D.lv l θ)
    let κ := ownBendAt c z θ
    let C_z0 := 1 / (2 * K.rlo) + 2 * (pkg.M₂ + pkg.M₃)
    let C_v := 2 * rhoHi K * (1 / (2 * K.rlo) + 8 * pkg.M₂)
    ‖t • W‖ < NormalCutFlowKernel3D.safeExpRad pkg ∧
    expAt pkg c z (t • W) = y ∧
    (1 / 2 : ℝ) * ‖t • W‖ ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ (3 / 2 : ℝ) * ‖t • W‖ ∧
    xc c.rr c.d c.η z * |t| ≤ ‖t • W‖ ∧ ‖t • W‖ ≤ (5 / 4 : ℝ) * xc c.rr c.d c.η z * |t| ∧
    (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * (l * t + (19 / 20) * κ * t ^ 2) ≤ y 0 - z 0 ∧
    |y 0 - z 0| ≤ C_z0 * xc c.rr c.d c.η z ^ 2 * (|t| + t ^ 2) ∧
    xc c.rr c.d c.η z ^ 2 * (l * t + (19 / 20) * κ * t ^ 2) ≤
      xc c.rr c.d c.η y - xc c.rr c.d c.η z ∧
    (99 / 100 : ℝ) * xc c.rr c.d c.η z ≤ xc c.rr c.d c.η y ∧
    |((fderiv ℝ (expAt pkg c z) (t • W) : E3 →ₗ[ℝ] E3).det)|⁻¹ ≤ 21 ∧
    |NormalCutFlowKernel3D.expArrivalVel pkg c z (θ, l, t) 0| ≤ C_v * (1 + |t|) ∧
    |NormalCutFlowKernel3D.expArrivalVel pkg c z (θ, l, t) 1| ≤ 4 ∧
    |NormalCutFlowKernel3D.expArrivalVel pkg c z (θ, l, t) 2| ≤ 4 ∧
    (1 / 2 : ℝ) * xc c.rr c.d c.η z * |t| ≤ √((z 1 - y 1) ^ 2 + (z 2 - y 2) ^ 2) ∧
    √((z 1 - y 1) ^ 2 + (z 2 - y 2) ^ 2) ≤ 2 * xc c.rr c.d c.η z * |t| := by
  intro d W κ C_z0 C_v
  set κ_min := famMD D
  set ρ_hi := rhoHi K
  set M₂ := pkg.M₂
  set M₃ := pkg.M₃
  set C_err := 12 * M₂ * (1 + M₂ + M₃) * (1 + ρ_hi) + 4 * M₃ * ρ_hi + 32 * M₂ + 1
  set ρ_diam := min (min (1 / 2) (pkg.ρψ / 6))
    (min (min (NormalCutFlowKernel3D.safeExpRad pkg / 4) (1 / (4 * (M₂ + M₃ + 1))))
      (min (κ_min / (40 * C_err)) (2 / (303 * (√κ_min + 1)))))
  have hκ_pos : 0 < κ_min := famMD_pos D
  have hC_err_pos : 0 < C_err := by
    have := pkg.hM₂; have := pkg.hM₃; have := rhoHi_pos K; positivity
  have hρd_pos : 0 < ρ_diam := by
    have := pkg.hρψ; have := NormalCutFlowKernel3D.safeExpRad_pos pkg
    have := pkg.hM₂; have := pkg.hM₃
    exact lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  have hηKB : c.η ≤ min (etaKernel D hDR pkg) (etaBend D) := hη.trans (min_le_left _ _)
  have hηD : c.η ≤ NormalCutFlowKernel3D.etaDiam K ρ_diam :=
    hη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_rlo : c.η ≤ K.rlo / (4 * (1 + K.l₂)) :=
    hη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη_99 : c.η ≤ 3 * κ_min / (5 * (1 + K.l₂)) :=
    hη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hη_err : c.η ≤ κ_min / (40 * C_err * (1 + K.l₂)) :=
    hη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hη_pkg : c.η ≤ pkg.η₁ :=
    (hηKB.trans (min_le_left _ _)).trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  obtain ⟨_, hreg, hbend⟩ := cap_chart_bounds D hDR pkg hηKB
  obtain ⟨hxz_pos, hxz_le, hρz_lo, hρz_hi⟩ := hreg z hz
  obtain ⟨hxy_pos, hxy_le, hρy_lo, hρy_hi⟩ := hreg y hy
  have hκ_ge : κ_min ≤ κ := hbend z hz θ
  have hκ_pos' : 0 < κ := hκ_pos.trans_le hκ_ge
  have hz_norm : ‖z‖ ≤ ρ_diam / 2 := NormalCutFlowKernel3D.norm_le_half_of_etaDiam hρd_pos hηD hz
  have hρd_half : ρ_diam ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρd_ρψ : ρ_diam ≤ pkg.ρψ / 6 := (min_le_left _ _).trans (min_le_right _ _)
  have hρd_safe : ρ_diam ≤ NormalCutFlowKernel3D.safeExpRad pkg / 4 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρd_M : ρ_diam ≤ 1 / (4 * (M₂ + M₃ + 1)) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρd_err : ρ_diam ≤ κ_min / (40 * C_err) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hz_half : ‖z‖ ≤ 1 / 2 := by linarith
  have hyz_le : ‖y - z‖ ≤ ρ_diam := NormalCutFlowKernel3D.cap_diam_small hρd_pos hηD hz hy
  set h := y - z
  have htay := psiAt_taylor_second_order pkg c hη_pkg (by linarith : ‖z‖ ≤ 1)
    (by linarith [pkg.hρψ] : ‖h‖ ≤ pkg.ρψ / 2)
  obtain ⟨hpsi_eq, ht3, hdiff2, hfd_sub⟩ := htay
  -- `‖h‖ * (M₂ + M₃) ≤ 1 / 4`, so `‖t • W - h‖ ≤ (1 / 4) * ‖h‖`
  have hM_small : (M₂ / 2 + M₃ / 2 * ‖h‖) * ‖h‖ ≤ 1 / 4 := by
    have hh1 : ‖h‖ ≤ 1 / (4 * (M₂ + M₃ + 1)) := hyz_le.trans hρd_M
    have hh2 : ‖h‖ ≤ 1 := by linarith
    have hmul : (M₂ + M₃ + 1) * ‖h‖ ≤ 1 / 4 := by
      have := (le_div_iff₀ (by have := pkg.hM₂; have := pkg.hM₃; positivity :
        (0 : ℝ) < 4 * (M₂ + M₃ + 1))).1 hh1
      linarith
    have := pkg.hM₂; have := pkg.hM₃
    nlinarith [norm_nonneg h]
  have hwh_le : ‖t • W - h‖ ≤ (1 / 4 : ℝ) * ‖h‖ := by
    rw [← hpsi]
    calc ‖psiAt pkg c z y - h‖ ≤ (M₂ / 2 + M₃ / 2 * ‖h‖) * ‖h‖ ^ 2 := hdiff2
      _ = ((M₂ / 2 + M₃ / 2 * ‖h‖) * ‖h‖) * ‖h‖ := by ring
      _ ≤ (1 / 4) * ‖h‖ := mul_le_mul_of_nonneg_right hM_small (norm_nonneg h)
  have htw_le_h : ‖t • W‖ ≤ (5 / 4 : ℝ) * ‖h‖ := by
    have htri : ‖t • W‖ ≤ ‖t • W - h‖ + ‖h‖ := by
      simpa [sub_add_cancel] using norm_add_le (t • W - h) h
    linarith
  have htw_ge_h : (3 / 4 : ℝ) * ‖h‖ ≤ ‖t • W‖ := by
    have htri := norm_sub_norm_le h (t • W)
    rw [norm_sub_rev] at htri; linarith
  have htw_safe : ‖t • W‖ < NormalCutFlowKernel3D.safeExpRad pkg := by
    have hs0 := NormalCutFlowKernel3D.safeExpRad_pos pkg
    linarith [htw_le_h, hyz_le, hρd_safe]
  have htw_ε₁ : ‖t • W‖ < pkg.ε₁ := htw_safe.trans_le (min_le_left _ _)
  have hexp_y : expAt pkg c z (t • W) = y := by
    have hball := (pkg.hball c hη_pkg z y (by linarith) (by linarith [pkg.hρψ])).2.2.2.2
    rw [← hpsi_eq, hpsi] at hball
    exact (NormalCutFlowKernel3D.expAt_eq_expMap pkg c z
      (by simpa [Metric.mem_ball, dist_zero_right] using htw_ε₁)).trans hball
  have hdist_lo : (1 / 2 : ℝ) * ‖t • W‖ ≤ ‖h‖ := by linarith
  have hdist_hi : ‖h‖ ≤ (3 / 2 : ℝ) * ‖t • W‖ := by linarith
  -- Norm of `t • W` vs `xc z * |t|`
  have hxz_rlo : xc c.rr c.d c.η z ≤ K.rlo / 4 := by
    have h1 := (le_div_iff₀ (by have := K.l₂_pos; positivity : (0 : ℝ) < 4 * (1 + K.l₂))).1 hη_rlo
    linarith
  have hratio : xc c.rr c.d c.η z / ρc c.rr c.d c.η z ≤ 1 / 2 := by
    rw [div_le_iff₀ (by have := K.rlo_pos; linarith)]; linarith
  have hW_norm_sq : ‖W‖ ^ 2 = (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z * l) ^ 2 +
      xc c.rr c.d c.η z ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [W, d, KernelToBox3D.diagLin_apply, scale, LaunchSphereCoV3D.lv, Real.norm_eq_abs,
      sq_abs, ite_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ite_false]
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (xc c.rr c.d c.η z)]
  have hW_lo : xc c.rr c.d c.η z ≤ ‖W‖ := by
    have hsq : xc c.rr c.d c.η z ^ 2 ≤ ‖W‖ ^ 2 := by rw [hW_norm_sq]; nlinarith [sq_nonneg (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z * l)]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hxz_pos.le, Real.sqrt_sq (norm_nonneg W)] at this
  have hW_hi : ‖W‖ ≤ (5 / 4 : ℝ) * xc c.rr c.d c.η z := by
    have h0 : |xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z * l| ≤ (1 / 8) * xc c.rr c.d c.η z := by
      have hrew : xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z * l =
          xc c.rr c.d c.η z * (xc c.rr c.d c.η z / ρc c.rr c.d c.η z) * l := by ring
      rw [hrew, abs_mul, abs_mul, abs_of_pos hxz_pos,
        abs_of_pos (div_pos hxz_pos (by have := K.rlo_pos; linarith))]
      have : (xc c.rr c.d c.η z / ρc c.rr c.d c.η z) * |l| ≤ (1 / 2) * (1 / 4) :=
        mul_le_mul hratio hl.le (abs_nonneg l) (by norm_num)
      nlinarith
    have hsq : ‖W‖ ^ 2 ≤ ((5 / 4) * xc c.rr c.d c.η z) ^ 2 := by
      rw [hW_norm_sq, ← sq_abs (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z * l)]
      nlinarith [sq_nonneg (xc c.rr c.d c.η z), abs_nonneg (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z * l)]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg W), Real.sqrt_sq (by positivity)] at this
  have htw_lo : xc c.rr c.d c.η z * |t| ≤ ‖t • W‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hW_lo (abs_nonneg t)
  have htw_hi : ‖t • W‖ ≤ (5 / 4 : ℝ) * xc c.rr c.d c.η z * |t| := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc, mul_comm |t| _]
    calc |t| * ‖W‖ ≤ |t| * ((5 / 4) * xc c.rr c.d c.η z) :=
          mul_le_mul_of_nonneg_left hW_hi (abs_nonneg t)
      _ = (5 / 4) * xc c.rr c.d c.η z * |t| := by ring
  have hh_le_xt : ‖h‖ ≤ 2 * xc c.rr c.d c.η z * |t| := by linarith
  -- Second-order `0`-th coordinate lower & upper bounds
  set g := pullMetric c.O c.rr c.d c.η c.G
  set ψ := ChartLaunchPsi3D.launchPsi g
    (pkg.φ (ChartLaunchPsiCap3D.capParam c.O c.rr c.d c.η)) pkg.ε₁
  set Wtan := KernelToBox3D.diagLin d (LaunchSphereCoV3D.lv 0 θ)
  have hW_split : t • W = (t * (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * l) •
      BoxModelOwnBend3D.ei 0 + t • Wtan := by
    ext i; fin_cases i <;>
      simp [W, Wtan, d, KernelToBox3D.diagLin_apply, scale, LaunchSphereCoV3D.lv,
        BoxModelOwnBend3D.ei, mul_assoc, mul_comm, mul_left_comm]
  have hWtan_norm : ‖t • Wtan‖ = xc c.rr c.d c.η z * |t| := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    congr 1
    have hsq : ‖Wtan‖ ^ 2 = xc c.rr c.d c.η z ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Wtan, d, KernelToBox3D.diagLin_apply, scale, LaunchSphereCoV3D.lv,
        Real.norm_eq_abs, sq_abs, mul_zero, zero_pow two_ne_zero, zero_add,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ite_false]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    have := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg Wtan), Real.sqrt_sq hxz_pos.le] at this
  have hbil_tan := neg_half_bil_tan_eq_ownBend pkg c hη_pkg hz_half t θ
  have hh_sub_Wtan : ‖h - t • Wtan‖ ≤ (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * (|t| / 4) +
      (M₂ / 2 + M₃ / 2 * ‖h‖) * ‖h‖ ^ 2 := by
    have htri : h - t • Wtan = (h - t • W) +
        (t * (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * l) • BoxModelOwnBend3D.ei 0 := by
      rw [hW_split]; abel
    rw [htri]
    have h1 : ‖h - t • W‖ ≤ (M₂ / 2 + M₃ / 2 * ‖h‖) * ‖h‖ ^ 2 := by
      rw [norm_sub_rev, ← hpsi]; exact hdiff2
    have h2 : ‖(t * (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * l) • BoxModelOwnBend3D.ei 0‖ ≤
        (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * (|t| / 4) := by
      rw [norm_smul, show ‖BoxModelOwnBend3D.ei 0‖ = 1 by simp [BoxModelOwnBend3D.ei], mul_one,
        Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (div_pos (pow_pos hxz_pos 2) (by have := K.rlo_pos; linarith))]
      nlinarith [abs_nonneg t, div_nonneg (sq_nonneg (xc c.rr c.d c.η z))
        (show 0 ≤ ρc c.rr c.d c.η z by have := K.rlo_pos; linarith)]
    exact (norm_add_le _ _).trans (add_le_add h1 h2) |> fun h' => by linarith
  have hM2_zz : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂ :=
    (pkg.hball c hη_pkg z z (by linarith) (by simpa using pkg.hρψ.le)).2.1
  have hbil_diff : ‖BoxModelOwnBend3D.bil ψ z h h -
      BoxModelOwnBend3D.bil ψ z (t • Wtan) (t • Wtan)‖ ≤
      M₂ * ‖h - t • Wtan‖ * (‖h‖ + ‖t • Wtan‖) := by
    have hsplit : BoxModelOwnBend3D.bil ψ z h h -
        BoxModelOwnBend3D.bil ψ z (t • Wtan) (t • Wtan) =
        BoxModelOwnBend3D.bil ψ z (h - t • Wtan) h +
        BoxModelOwnBend3D.bil ψ z (t • Wtan) (h - t • Wtan) := by
      simp only [map_sub, ContinuousLinearMap.sub_apply]; abel
    rw [hsplit]
    have hb1 := (BoxModelOwnBend3D.norm_bil_le ψ z (h - t • Wtan) h).trans (by gcongr)
    have hb2 := (BoxModelOwnBend3D.norm_bil_le ψ z (t • Wtan) (h - t • Wtan)).trans (by gcongr)
    calc _ ≤ _ + _ := norm_add_le _ _
      _ ≤ M₂ * ‖h - t • Wtan‖ * ‖h‖ + M₂ * ‖t • Wtan‖ * ‖h - t • Wtan‖ := add_le_add hb1 hb2
      _ = M₂ * ‖h - t • Wtan‖ * (‖h‖ + ‖t • Wtan‖) := by ring
  have h_sum_norm : ‖h‖ + ‖t • Wtan‖ ≤ 3 * xc c.rr c.d c.η z * |t| := by
    rw [hWtan_norm]; linarith
  have herr_tot : |y 0 - z 0 - ((xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) *
        (l * t + κ * t ^ 2))| ≤
      (1 / 20 : ℝ) * (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * κ * t ^ 2 := by
    have h0_id : y 0 - z 0 - ((xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * (l * t + κ * t ^ 2)) =
        -(psiAt pkg c z y - h - (1 / 2 : ℝ) • BoxModelOwnBend3D.bil ψ z h h) 0 -
        (1 / 2 : ℝ) * (BoxModelOwnBend3D.bil ψ z h h -
          BoxModelOwnBend3D.bil ψ z (t • Wtan) (t • Wtan)) 0 := by
      have hh0 : h 0 = y 0 - z 0 := rfl
      have hw0 : (psiAt pkg c z y) 0 = (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * (l * t) := by
        rw [hpsi]; simp [W, d, KernelToBox3D.diagLin_apply, scale, LaunchSphereCoV3D.lv]; ring
      have hb0 : -(1 / 2 : ℝ) * BoxModelOwnBend3D.bil ψ z (t • Wtan) (t • Wtan) 0 =
          (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * κ * t ^ 2 := hbil_tan
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hh0, hw0]
      linarith
    rw [h0_id]
    have hp1 : |(psiAt pkg c z y - h - (1 / 2 : ℝ) • BoxModelOwnBend3D.bil ψ z h h) 0| ≤
        M₃ / 2 * ‖h‖ ^ 3 :=
      (BoxModelOwnBend3D.abs_apply_le _ 0).trans ht3
    have hp2 : |(BoxModelOwnBend3D.bil ψ z h h -
        BoxModelOwnBend3D.bil ψ z (t • Wtan) (t • Wtan)) 0| ≤
        M₂ * ‖h - t • Wtan‖ * (‖h‖ + ‖t • Wtan‖) :=
      (BoxModelOwnBend3D.abs_apply_le _ 0).trans hbil_diff
    have hρz_pos : 0 < ρc c.rr c.d c.η z := by have := K.rlo_pos; linarith
    have hh3_le : M₃ / 2 * ‖h‖ ^ 3 ≤
        (4 * M₃ * ρ_hi * ρ_diam) * (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * t ^ 2 := by
      have hhsq : ‖h‖ ^ 2 ≤ 4 * xc c.rr c.d c.η z ^ 2 * t ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg h) hh_le_xt 2
        rw [mul_pow, mul_pow, sq_abs] at this; linarith
      have hh3 : ‖h‖ ^ 3 ≤ ρ_diam * (4 * xc c.rr c.d c.η z ^ 2 * t ^ 2) := by
        calc ‖h‖ ^ 3 = ‖h‖ * ‖h‖ ^ 2 := by ring
          _ ≤ ρ_diam * (4 * xc c.rr c.d c.η z ^ 2 * t ^ 2) :=
            mul_le_mul hyz_le hhsq (sq_nonneg _) hρd_pos.le
      have h1 : 1 ≤ ρ_hi / ρc c.rr c.d c.η z := (one_le_div hρz_pos).2 hρz_hi
      have hM3 : 0 ≤ M₃ := pkg.hM₃
      calc M₃ / 2 * ‖h‖ ^ 3 ≤ M₃ / 2 * (ρ_diam * (4 * xc c.rr c.d c.η z ^ 2 * t ^ 2)) :=
            mul_le_mul_of_nonneg_left hh3 (by positivity)
        _ = (2 * M₃ * ρ_diam) * (xc c.rr c.d c.η z ^ 2 * t ^ 2) := by ring
        _ ≤ (2 * M₃ * ρ_diam) * ((ρ_hi / ρc c.rr c.d c.η z) * (xc c.rr c.d c.η z ^ 2 * t ^ 2)) := by
            have : 0 ≤ 2 * M₃ * ρ_diam := by positivity
            have : 0 ≤ xc c.rr c.d c.η z ^ 2 * t ^ 2 := by positivity
            nlinarith
        _ ≤ (4 * M₃ * ρ_hi * ρ_diam) * (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * t ^ 2 := by
            have : 0 ≤ M₃ * ρ_hi * ρ_diam * (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * t ^ 2 := by
              positivity
            have heq : (2 * M₃ * ρ_diam) * ((ρ_hi / ρc c.rr c.d c.η z) *
                (xc c.rr c.d c.η z ^ 2 * t ^ 2)) =
                (2 * M₃ * ρ_hi * ρ_diam) * (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * t ^ 2 := by
              ring
            linarith
    have hb_le : (1 / 2 : ℝ) * (M₂ * ‖h - t • Wtan‖ * (‖h‖ + ‖t • Wtan‖)) ≤
        (M₂ * xc c.rr c.d c.η z + 12 * M₂ * (1 + M₂ + M₃) * (1 + ρ_hi) * ρ_diam) *
          (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * t ^ 2 := by
      have hM2 : 0 ≤ M₂ := pkg.hM₂
      have hM3 : 0 ≤ M₃ := pkg.hM₃
      have hh2_le : (M₂ / 2 + M₃ / 2 * ‖h‖) * ‖h‖ ^ 2 ≤
          2 * (1 + M₂ + M₃) * ρ_diam * (xc c.rr c.d c.η z * |t|) := by
        have h1 : M₂ / 2 + M₃ / 2 * ‖h‖ ≤ 1 + M₂ + M₃ := by nlinarith [hyz_le, hρd_half]
        have h2 : ‖h‖ ^ 2 ≤ ρ_diam * (2 * xc c.rr c.d c.η z * |t|) := by
          calc ‖h‖ ^ 2 = ‖h‖ * ‖h‖ := sq _
            _ ≤ ρ_diam * (2 * xc c.rr c.d c.η z * |t|) :=
              mul_le_mul hyz_le hh_le_xt (norm_nonneg h) hρd_pos.le
        calc _ ≤ (1 + M₂ + M₃) * (ρ_diam * (2 * xc c.rr c.d c.η z * |t|)) :=
              mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
          _ = 2 * (1 + M₂ + M₃) * ρ_diam * (xc c.rr c.d c.η z * |t|) := by ring
      have hprod : M₂ * ‖h - t • Wtan‖ * (‖h‖ + ‖t • Wtan‖) ≤
          M₂ * ((xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * (|t| / 4) +
            2 * (1 + M₂ + M₃) * ρ_diam * (xc c.rr c.d c.η z * |t|)) *
            (3 * xc c.rr c.d c.η z * |t|) := by
        have h1 : ‖h - t • Wtan‖ ≤ (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * (|t| / 4) +
            2 * (1 + M₂ + M₃) * ρ_diam * (xc c.rr c.d c.η z * |t|) := by linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hM2) h_sum_norm (by positivity) (by positivity)
      have hterm1 : (1 / 2) * (M₂ * ((xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * (|t| / 4)) *
            (3 * xc c.rr c.d c.η z * |t|)) ≤
          (M₂ * xc c.rr c.d c.η z) * (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * t ^ 2 := by
        have hrew : (1 / 2) * (M₂ * ((xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * (|t| / 4)) *
            (3 * xc c.rr c.d c.η z * |t|)) =
            (3 / 8) * (M₂ * xc c.rr c.d c.η z) *
              (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * t ^ 2 := by
          have : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
          linear_combination ((3 / 8 : ℝ) * M₂ * xc c.rr c.d c.η z *
            (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z)) * this
        rw [hrew]
        have : 0 ≤ (M₂ * xc c.rr c.d c.η z) * (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * t ^ 2 := by
          positivity
        linarith
      have hterm2 : (1 / 2) * (M₂ * (2 * (1 + M₂ + M₃) * ρ_diam * (xc c.rr c.d c.η z * |t|)) *
            (3 * xc c.rr c.d c.η z * |t|)) ≤
          (12 * M₂ * (1 + M₂ + M₃) * (1 + ρ_hi) * ρ_diam) *
            (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * t ^ 2 := by
        have hrew : (1 / 2) * (M₂ * (2 * (1 + M₂ + M₃) * ρ_diam * (xc c.rr c.d c.η z * |t|)) *
            (3 * xc c.rr c.d c.η z * |t|)) =
            (3 * M₂ * (1 + M₂ + M₃) * ρ_diam) * (xc c.rr c.d c.η z ^ 2 * t ^ 2) := by
          have : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
          linear_combination (3 * M₂ * (1 + M₂ + M₃) * ρ_diam * xc c.rr c.d c.η z ^ 2) * this
        rw [hrew]
        have h1 : 1 ≤ (1 + ρ_hi) / ρc c.rr c.d c.η z := (one_le_div hρz_pos).2 (by linarith)
        have hnn : 0 ≤ (3 * M₂ * (1 + M₂ + M₃) * ρ_diam) * (xc c.rr c.d c.η z ^ 2 * t ^ 2) := by
          positivity
        have h2 : (3 * M₂ * (1 + M₂ + M₃) * ρ_diam) * (xc c.rr c.d c.η z ^ 2 * t ^ 2) ≤
            (3 * M₂ * (1 + M₂ + M₃) * (1 + ρ_hi) * ρ_diam) *
              (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * t ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left h1 hnn
          have heq : (3 * M₂ * (1 + M₂ + M₃) * ρ_diam) * (xc c.rr c.d c.η z ^ 2 * t ^ 2) *
              ((1 + ρ_hi) / ρc c.rr c.d c.η z) =
              (3 * M₂ * (1 + M₂ + M₃) * (1 + ρ_hi) * ρ_diam) *
                (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * t ^ 2 := by ring
          linarith
        have hnn2 : 0 ≤ (M₂ * (1 + M₂ + M₃) * (1 + ρ_hi) * ρ_diam) *
            (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * t ^ 2 := by positivity
        linarith
      nlinarith
    have hcoeff_small : 4 * M₃ * ρ_hi * ρ_diam + M₂ * xc c.rr c.d c.η z +
        12 * M₂ * (1 + M₂ + M₃) * (1 + ρ_hi) * ρ_diam ≤ (1 / 20) * κ_min := by
      have h1 : C_err * ρ_diam ≤ κ_min / 40 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 40 * C_err)).1 hρd_err; linarith
      have h2 : C_err * xc c.rr c.d c.η z ≤ κ_min / 40 := by
        have h2a := (le_div_iff₀ (by have := K.l₂_pos; positivity :
          (0 : ℝ) < 40 * C_err * (1 + K.l₂))).1 hη_err
        nlinarith [hxz_le]
      have hM2 : 0 ≤ M₂ := pkg.hM₂
      have hM3 : 0 ≤ M₃ := pkg.hM₃
      have hρ0 : 0 ≤ ρ_hi := (rhoHi_pos K).le
      have h3 : (4 * M₃ * ρ_hi + 12 * M₂ * (1 + M₂ + M₃) * (1 + ρ_hi)) * ρ_diam ≤
          C_err * ρ_diam := by
        dsimp only [C_err]; nlinarith [hρd_pos]
      have h4 : M₂ * xc c.rr c.d c.η z ≤ C_err * xc c.rr c.d c.η z := by
        dsimp only [C_err]; nlinarith [hxz_pos]
      linarith
    have htri := abs_sub
      (-(psiAt pkg c z y - h - (1 / 2 : ℝ) • BoxModelOwnBend3D.bil ψ z h h) 0)
      ((1 / 2 : ℝ) * (BoxModelOwnBend3D.bil ψ z h h -
        BoxModelOwnBend3D.bil ψ z (t • Wtan) (t • Wtan)) 0)
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
    have htot1 : |-(psiAt pkg c z y - h - (1 / 2 : ℝ) • BoxModelOwnBend3D.bil ψ z h h) 0 -
        (1 / 2 : ℝ) * (BoxModelOwnBend3D.bil ψ z h h -
          BoxModelOwnBend3D.bil ψ z (t • Wtan) (t • Wtan)) 0| ≤
        (4 * M₃ * ρ_hi * ρ_diam + M₂ * xc c.rr c.d c.η z +
          12 * M₂ * (1 + M₂ + M₃) * (1 + ρ_hi) * ρ_diam) *
          (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * t ^ 2 := by linarith
    have hnn3 : 0 ≤ (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * t ^ 2 := by positivity
    calc _ ≤ _ := htot1
      _ ≤ ((1 / 20) * κ_min) * ((xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * t ^ 2) := by
          have : (4 * M₃ * ρ_hi * ρ_diam + M₂ * xc c.rr c.d c.η z +
              12 * M₂ * (1 + M₂ + M₃) * (1 + ρ_hi) * ρ_diam) *
              (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * t ^ 2 =
            (4 * M₃ * ρ_hi * ρ_diam + M₂ * xc c.rr c.d c.η z +
              12 * M₂ * (1 + M₂ + M₃) * (1 + ρ_hi) * ρ_diam) *
              ((xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * t ^ 2) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hcoeff_small hnn3
      _ ≤ (1 / 20) * (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * κ * t ^ 2 := by
          have : (1 / 20) * κ_min * ((xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * t ^ 2) =
              (1 / 20) * (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * κ_min * t ^ 2 := by ring
          rw [this]; gcongr
  have hy0_lo : (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * (l * t + (19 / 20) * κ * t ^ 2) ≤
      y 0 - z 0 := by
    have := (abs_le.1 herr_tot).1
    linarith
  have hy0_abs : |y 0 - z 0| ≤ C_z0 * xc c.rr c.d c.η z ^ 2 * (|t| + t ^ 2) := by
    have h1 : |y 0 - z 0| ≤ |(t • W) 0| + ‖h - t • W‖ := by
      have hsub : y 0 - z 0 = (t • W) 0 + (h - t • W) 0 := by simp [h]
      rw [hsub]
      exact (abs_add_le _ _).trans (add_le_add_left (BoxModelOwnBend3D.abs_apply_le _ 0) _)
    have hw0 : |(t • W) 0| ≤ (1 / (2 * K.rlo)) * xc c.rr c.d c.η z ^ 2 * |t| := by
      have heq : (t • W) 0 = (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * l * t := by
        simp [W, d, KernelToBox3D.diagLin_apply, scale, LaunchSphereCoV3D.lv]; ring
      rw [heq, abs_mul, abs_mul,
        abs_of_pos (div_pos (pow_pos hxz_pos 2) (by have := K.rlo_pos; linarith))]
      have hinv : (ρc c.rr c.d c.η z)⁻¹ ≤ (K.rlo / 2)⁻¹ :=
        inv_anti₀ (by have := K.rlo_pos; positivity) hρz_lo
      have hdiv : xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z ≤
          2 / K.rlo * xc c.rr c.d c.η z ^ 2 := by
        rw [div_eq_mul_inv]
        calc _ ≤ xc c.rr c.d c.η z ^ 2 * (K.rlo / 2)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
          _ = 2 / K.rlo * xc c.rr c.d c.η z ^ 2 := by field_simp [K.rlo_pos.ne']
      have hmul : xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z * |l| ≤
          (1 / (2 * K.rlo)) * xc c.rr c.d c.η z ^ 2 := by
        calc _ ≤ (2 / K.rlo * xc c.rr c.d c.η z ^ 2) * (1 / 4) :=
              mul_le_mul hdiv hl.le (abs_nonneg l) (by have := K.rlo_pos; positivity)
          _ = (1 / (2 * K.rlo)) * xc c.rr c.d c.η z ^ 2 := by ring
      exact mul_le_mul_of_nonneg_right hmul (abs_nonneg t)
    have hrem : ‖h - t • W‖ ≤ 2 * (M₂ + M₃) * xc c.rr c.d c.η z ^ 2 * t ^ 2 := by
      rw [norm_sub_rev, ← hpsi]
      have hhsq : ‖h‖ ^ 2 ≤ 4 * xc c.rr c.d c.η z ^ 2 * t ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg h) hh_le_xt 2
        rw [mul_pow, mul_pow, sq_abs] at this; linarith
      have hM : M₂ / 2 + M₃ / 2 * ‖h‖ ≤ (M₂ + M₃) / 2 := by
        have := pkg.hM₃; nlinarith [hyz_le, hρd_half]
      calc ‖psiAt pkg c z y - h‖ ≤ (M₂ / 2 + M₃ / 2 * ‖h‖) * ‖h‖ ^ 2 := hdiff2
        _ ≤ ((M₂ + M₃) / 2) * (4 * xc c.rr c.d c.η z ^ 2 * t ^ 2) :=
          mul_le_mul hM hhsq (sq_nonneg _) (by have := pkg.hM₂; have := pkg.hM₃; positivity)
        _ = 2 * (M₂ + M₃) * xc c.rr c.d c.η z ^ 2 * t ^ 2 := by ring
    dsimp only [C_z0]
    have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃
    nlinarith [abs_nonneg t, sq_nonneg t, sq_nonneg (xc c.rr c.d c.η z)]
  -- `xc y - xc z ≥ xc z ^ 2 * (l t + (19/20) κ t²)` and `xc y ≥ (99/100) xc z`
  have hxc_diff : xc c.rr c.d c.η z ^ 2 * (l * t + (19 / 20) * κ * t ^ 2) ≤
      xc c.rr c.d c.η y - xc c.rr c.d c.η z := by
    have heq : xc c.rr c.d c.η y - xc c.rr c.d c.η z =
        ρc c.rr c.d c.η z * (rexp (y 0 - z 0) - 1) := by
      unfold xc ρc
      rw [Real.exp_sub, mul_sub, mul_one]
      have hne : rexp (z 0) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hne]; ring
    have hexp_ge : y 0 - z 0 ≤ rexp (y 0 - z 0) - 1 := by linarith [Real.add_one_le_exp (y 0 - z 0)]
    have hρz_pos : 0 < ρc c.rr c.d c.η z := by have := K.rlo_pos; linarith
    rw [heq]
    calc xc c.rr c.d c.η z ^ 2 * (l * t + (19 / 20) * κ * t ^ 2)
        = ρc c.rr c.d c.η z * ((xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) *
            (l * t + (19 / 20) * κ * t ^ 2)) := by field_simp [hρz_pos.ne']
      _ ≤ ρc c.rr c.d c.η z * (y 0 - z 0) := mul_le_mul_of_nonneg_left hy0_lo hρz_pos.le
      _ ≤ ρc c.rr c.d c.η z * (rexp (y 0 - z 0) - 1) := mul_le_mul_of_nonneg_left hexp_ge hρz_pos.le
  have hxy_99 : (99 / 100 : ℝ) * xc c.rr c.d c.η z ≤ xc c.rr c.d c.η y := by
    have hquad : -(1 / (60 * κ_min)) ≤ l * t + (19 / 20) * κ * t ^ 2 := by
      have hsq : 0 ≤ (19 / 20 * κ * t + l / 2) ^ 2 := sq_nonneg _
      have hl2 : l ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg l]
      have h1 : -(5 / (19 * κ) * l ^ 2) ≤ l * t + (19 / 20) * κ * t ^ 2 := by
        have hmul : 0 ≤ (19 / 20) * κ * (l * t + (19 / 20) * κ * t ^ 2 + 5 / (19 * κ) * l ^ 2) := by
          have heq : (19 / 20) * κ * (l * t + (19 / 20) * κ * t ^ 2 + 5 / (19 * κ) * l ^ 2) =
              (19 / 20 * κ * t + l / 2) ^ 2 := by field_simp [hκ_pos'.ne']; ring
          rw [heq]; exact hsq
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 19 / 20 by norm_num) hκ_pos'.le]
      have h2 : 5 / (19 * κ) * l ^ 2 ≤ 1 / (60 * κ_min) := by
        have hκinv : κ⁻¹ ≤ κ_min⁻¹ := inv_anti₀ hκ_pos hκ_ge
        calc 5 / (19 * κ) * l ^ 2 = (5 / 19) * κ⁻¹ * l ^ 2 := by ring
          _ ≤ (5 / 19) * κ_min⁻¹ * (1 / 16) := by
              have : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ_pos'.le
              gcongr
          _ ≤ 1 / (60 * κ_min) := by
              have hrew : (5 / 19 : ℝ) * κ_min⁻¹ * (1 / 16) = (5 / 304) * κ_min⁻¹ := by ring
              have hrew2 : 1 / (60 * κ_min) = (1 / 60) * κ_min⁻¹ := by ring
              rw [hrew, hrew2]; nlinarith [inv_pos.2 hκ_pos]
      linarith
    have hxz_60 : xc c.rr c.d c.η z ≤ (3 / 5) * κ_min := by
      have := (le_div_iff₀ (by have := K.l₂_pos; positivity : (0 : ℝ) < 5 * (1 + K.l₂))).1 hη_99
      linarith
    have hsmall : xc c.rr c.d c.η z / (60 * κ_min) ≤ 1 / 100 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hmul : -(1 / 100) * xc c.rr c.d c.η z ≤
        xc c.rr c.d c.η z ^ 2 * (l * t + (19 / 20) * κ * t ^ 2) := by
      calc -(1 / 100) * xc c.rr c.d c.η z
          ≤ -(xc c.rr c.d c.η z / (60 * κ_min)) * xc c.rr c.d c.η z := by nlinarith
        _ = xc c.rr c.d c.η z ^ 2 * (-(1 / (60 * κ_min))) := by ring
        _ ≤ xc c.rr c.d c.η z ^ 2 * (l * t + (19 / 20) * κ * t ^ 2) :=
          mul_le_mul_of_nonneg_left hquad (sq_nonneg _)
    linarith
  -- Jacobian inverse determinant & arrival velocity bounds
  have hcomp : (fderiv ℝ (psiAt pkg c z) y).comp (fderiv ℝ (expAt pkg c z) (t • W)) =
      ContinuousLinearMap.id ℝ E3 := by
    have he_diff := (NormalCutFlowKernel3D.expAt_diff_and_det pkg c hη_pkg (by linarith)
      (by simpa [Metric.mem_ball, dist_zero_right] using htw_ε₁)).1
    have hy_ball : y ∈ Metric.ball z pkg.ρψ := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith [pkg.hρψ]
    have hp_diff : DifferentiableAt ℝ (psiAt pkg c z) y := by
      have hev : psiAt pkg c z =ᶠ[𝓝 y] fun u => ψ (z, u) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with u hu
        simp only [psiAt, hu, ↓reduceIte]
      have hcd := (pkg.hball c hη_pkg z y (by linarith) (by linarith [pkg.hρψ])).1
      exact ((hcd.differentiableAt (by norm_num)).comp y
        ((differentiableAt_const z).prodMk differentiableAt_id)).congr_of_eventuallyEq hev
    have hcomp_fd : HasFDerivAt (fun u => psiAt pkg c z (expAt pkg c z u))
        ((fderiv ℝ (psiAt pkg c z) y).comp (fderiv ℝ (expAt pkg c z) (t • W))) (t • W) := by
      rw [← hexp_y]; exact hp_diff.hasFDerivAt.comp (t • W) he_diff.hasFDerivAt
    have hev_id : (fun u => psiAt pkg c z (expAt pkg c z u)) =ᶠ[𝓝 (t • W)] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using htw_safe)] with u hu
      exact NormalCutFlowKernel3D.psiAt_expAt pkg c hη_pkg (by linarith) hu
    exact (hcomp_fd.congr_of_eventuallyEq hev_id).unique (hasFDerivAt_id (t • W))
  have hM2h : M₂ * ‖h‖ ≤ 1 / 4 := by
    have hh1 : ‖h‖ ≤ 1 / (4 * (M₂ + M₃ + 1)) := hyz_le.trans hρd_M
    have hmul := (le_div_iff₀ (by have := pkg.hM₂; have := pkg.hM₃; positivity :
      (0 : ℝ) < 4 * (M₂ + M₃ + 1))).1 hh1
    have := pkg.hM₃; nlinarith [norm_nonneg h]
  have hfd_half : ‖fderiv ℝ (psiAt pkg c z) y - ContinuousLinearMap.id ℝ E3‖ ≤ 1 / 2 := by
    linarith
  have hdet_inv : |((fderiv ℝ (expAt pkg c z) (t • W) : E3 →ₗ[ℝ] E3).det)|⁻¹ ≤ 21 :=
    det_inv_le_of_near_id hcomp hfd_half
  -- Arrival velocity `V = fderiv (expAt z) (t • W) W` satisfies `A V = W`, so `‖V - W‖ ≤ 2 M₂ ‖h‖ ‖W‖`
  set A := fderiv ℝ (psiAt pkg c z) y
  set V := fderiv ℝ (expAt pkg c z) (t • W) W
  have hAV : A V = W := by
    have := congrArg (fun L : E3 →L[ℝ] E3 => L W) hcomp
    simpa [A, V] using this
  have hV_norm : ‖V‖ ≤ 2 * ‖W‖ := by
    have h1 : ‖V - W‖ ≤ (1 / 2) * ‖V‖ := by
      have heq : V - W = -((A - ContinuousLinearMap.id ℝ E3) V) := by
        simp [hAV]
      rw [heq, norm_neg]
      exact ((A - ContinuousLinearMap.id ℝ E3).le_opNorm V).trans
        (mul_le_mul_of_nonneg_right hfd_half (norm_nonneg V))
    have htri := norm_sub_norm_le V W
    linarith
  have hVW : ‖V - W‖ ≤ 2 * M₂ * ‖h‖ * ‖W‖ := by
    have heq : V - W = -((A - ContinuousLinearMap.id ℝ E3) V) := by simp [hAV]
    rw [heq, norm_neg]
    calc ‖(A - ContinuousLinearMap.id ℝ E3) V‖
        ≤ ‖A - ContinuousLinearMap.id ℝ E3‖ * ‖V‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M₂ * ‖h‖) * (2 * ‖W‖) := mul_le_mul hfd_sub hV_norm (norm_nonneg V) (by have := pkg.hM₂; positivity)
      _ = 2 * M₂ * ‖h‖ * ‖W‖ := by ring
  have hvel0 : |NormalCutFlowKernel3D.expArrivalVel pkg c z (θ, l, t) 0| ≤ C_v * (1 + |t|) := by
    change |V 0 / (xc c.rr c.d c.η y ^ 2 / ρc c.rr c.d c.η y)| ≤ C_v * (1 + |t|)
    have hV0 : |V 0| ≤ |W 0| + ‖V - W‖ := by
      have hsub : V 0 = W 0 + (V - W) 0 := by simp
      rw [hsub]
      exact (abs_add_le _ _).trans (add_le_add_left (BoxModelOwnBend3D.abs_apply_le _ 0) _)
    have hW0_le : |W 0| ≤ (1 / (2 * K.rlo)) * xc c.rr c.d c.η z ^ 2 := by
      have heq : W 0 = xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z * l := by
        simp [W, d, KernelToBox3D.diagLin_apply, scale, LaunchSphereCoV3D.lv]
      rw [heq, abs_mul, abs_of_pos (div_pos (pow_pos hxz_pos 2) (by have := K.rlo_pos; linarith))]
      have hinv : (ρc c.rr c.d c.η z)⁻¹ ≤ (K.rlo / 2)⁻¹ :=
        inv_anti₀ (by have := K.rlo_pos; positivity) hρz_lo
      have hdiv : xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z ≤
          2 / K.rlo * xc c.rr c.d c.η z ^ 2 := by
        rw [div_eq_mul_inv]
        calc _ ≤ xc c.rr c.d c.η z ^ 2 * (K.rlo / 2)⁻¹ := mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
          _ = 2 / K.rlo * xc c.rr c.d c.η z ^ 2 := by field_simp [K.rlo_pos.ne']
      calc _ ≤ (2 / K.rlo * xc c.rr c.d c.η z ^ 2) * (1 / 4) :=
            mul_le_mul hdiv hl.le (abs_nonneg l) (by have := K.rlo_pos; positivity)
        _ = (1 / (2 * K.rlo)) * xc c.rr c.d c.η z ^ 2 := by ring
    have hVW_le : ‖V - W‖ ≤ 8 * M₂ * xc c.rr c.d c.η z ^ 2 * |t| := by
      have h1 : 2 * M₂ * ‖h‖ * ‖W‖ ≤ 2 * M₂ * (2 * xc c.rr c.d c.η z * |t|) *
          ((5 / 4) * xc c.rr c.d c.η z) := by
        have := pkg.hM₂; gcongr
      linarith [hVW, h1, show (2 : ℝ) * M₂ * (2 * xc c.rr c.d c.η z * |t|) *
        ((5 / 4) * xc c.rr c.d c.η z) = 5 * M₂ * xc c.rr c.d c.η z ^ 2 * |t| by ring,
        show (0 : ℝ) ≤ M₂ * xc c.rr c.d c.η z ^ 2 * |t| by have := pkg.hM₂; positivity]
    have hxz_xy : (xc c.rr c.d c.η z / xc c.rr c.d c.η y) ^ 2 ≤ 2 := by
      have h1 : xc c.rr c.d c.η z / xc c.rr c.d c.η y ≤ 100 / 99 := by
        rw [div_le_iff₀ hxy_pos]; linarith
      calc _ ≤ (100 / 99 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ ≤ 2 := by norm_num
    rw [abs_div, abs_of_pos (div_pos (pow_pos hxy_pos 2) (by have := K.rlo_pos; linarith)),
      div_div_eq_mul_div]
    calc |V 0| * ρc c.rr c.d c.η y / xc c.rr c.d c.η y ^ 2
        ≤ ((1 / (2 * K.rlo) + 8 * M₂ * |t|) * xc c.rr c.d c.η z ^ 2) * ρ_hi /
            xc c.rr c.d c.η y ^ 2 := by
          have hV0' : |V 0| ≤ (1 / (2 * K.rlo) + 8 * M₂ * |t|) * xc c.rr c.d c.η z ^ 2 := by
            linarith
          gcongr
      _ = (xc c.rr c.d c.η z / xc c.rr c.d c.η y) ^ 2 * ρ_hi *
            (1 / (2 * K.rlo) + 8 * M₂ * |t|) := by rw [div_pow]; ring
      _ ≤ 2 * ρ_hi * (1 / (2 * K.rlo) + 8 * M₂ * |t|) := by
          have := K.rlo_pos; have := pkg.hM₂; have := rhoHi_pos K
          gcongr
      _ ≤ C_v * (1 + |t|) := by
          dsimp only [C_v]; have := K.rlo_pos; have := pkg.hM₂; have := rhoHi_pos K
          nlinarith [abs_nonneg t]
  have hvel_lat : ∀ idx : Fin 3, idx ≠ 0 →
      |NormalCutFlowKernel3D.expArrivalVel pkg c z (θ, l, t) idx| ≤ 4 := by
    intro idx hidx
    change |V idx / scale c.rr c.d c.η y idx| ≤ 4
    simp only [scale, hidx, ite_false]
    rw [abs_div, abs_of_pos hxy_pos, div_le_iff₀ hxy_pos]
    have hV_idx : |V idx| ≤ |W idx| + ‖V - W‖ := by
      have hsub : V idx = W idx + (V - W) idx := by simp
      rw [hsub]; exact (abs_add_le _ _).trans (add_le_add_left (BoxModelOwnBend3D.abs_apply_le _ idx) _)
    have hW_idx : |W idx| ≤ xc c.rr c.d c.η z := by
      fin_cases idx
      · exact (hidx rfl).elim
      · simp only [W, d, KernelToBox3D.diagLin_apply, scale, LaunchSphereCoV3D.lv,
          show (1 : Fin 3) ≠ 0 by decide, ite_false, abs_mul, abs_of_pos hxz_pos]
        exact mul_le_of_le_one_right hxz_pos.le (Real.abs_cos_le_one θ)
      · simp only [W, d, KernelToBox3D.diagLin_apply, scale, LaunchSphereCoV3D.lv,
          show (2 : Fin 3) ≠ 0 by decide, ite_false, abs_mul, abs_of_pos hxz_pos]
        exact mul_le_of_le_one_right hxz_pos.le (Real.abs_sin_le_one θ)
    have hVW_small : ‖V - W‖ ≤ xc c.rr c.d c.η z := by
      calc ‖V - W‖ ≤ 2 * (M₂ * ‖h‖) * ‖W‖ := by linarith [hVW]
        _ ≤ 2 * (1 / 4) * ((5 / 4) * xc c.rr c.d c.η z) := by gcongr
        _ ≤ xc c.rr c.d c.η z := by linarith
    linarith
  -- Lateral distance `r_⊥ = √((z 1 - y 1)² + (z 2 - y 2)²) ∈ [xc z |t| / 2, 2 xc z |t|]`
  have hrlat : (1 / 2 : ℝ) * xc c.rr c.d c.η z * |t| ≤ √((z 1 - y 1) ^ 2 + (z 2 - y 2) ^ 2) ∧
      √((z 1 - y 1) ^ 2 + (z 2 - y 2) ^ 2) ≤ 2 * xc c.rr c.d c.η z * |t| := by
    have hlat_eq : √((z 1 - y 1) ^ 2 + (z 2 - y 2) ^ 2) = ‖BoxModelOwnBend3D.tan h‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [BoxModelOwnBend3D.tan, BoxModelOwnBend3D.e0_apply, h, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, mul_one, sub_self, mul_zero, sub_zero, Real.norm_eq_abs,
        sq_abs, zero_pow two_ne_zero, zero_add]
      congr 1; ring
    rw [hlat_eq]
    have htan_diff : ‖BoxModelOwnBend3D.tan h - t • Wtan‖ ≤ (1 / 2 : ℝ) * xc c.rr c.d c.η z * |t| := by
      have heq : BoxModelOwnBend3D.tan h - t • Wtan = BoxModelOwnBend3D.tan (h - t • W) := by
        ext i; fin_cases i <;>
          simp [BoxModelOwnBend3D.tan, BoxModelOwnBend3D.e0_apply, W, Wtan, d,
            KernelToBox3D.diagLin_apply, LaunchSphereCoV3D.lv]
      rw [heq]
      calc ‖BoxModelOwnBend3D.tan (h - t • W)‖ ≤ ‖h - t • W‖ := BoxModelOwnBend3D.norm_tan_le _
        _ = ‖t • W - h‖ := norm_sub_rev _ _
        _ ≤ (1 / 4) * ‖h‖ := hwh_le
        _ ≤ (1 / 2) * xc c.rr c.d c.η z * |t| := by linarith
    have hlo : (1 / 2 : ℝ) * xc c.rr c.d c.η z * |t| ≤ ‖BoxModelOwnBend3D.tan h‖ := by
      have htri := norm_sub_norm_le (t • Wtan) (BoxModelOwnBend3D.tan h)
      rw [norm_sub_rev, hWtan_norm] at htri; linarith
    have hhi : ‖BoxModelOwnBend3D.tan h‖ ≤ 2 * xc c.rr c.d c.η z * |t| := by
      have htri : ‖BoxModelOwnBend3D.tan h‖ ≤ ‖BoxModelOwnBend3D.tan h - t • Wtan‖ + ‖t • Wtan‖ := by
        simpa [sub_add_cancel] using norm_add_le (BoxModelOwnBend3D.tan h - t • Wtan) (t • Wtan)
      rw [hWtan_norm] at htri; linarith
    exact ⟨hlo, hhi⟩
  exact ⟨htw_safe, hexp_y, hdist_lo, hdist_hi, htw_lo, htw_hi, hy0_lo, hy0_abs, hxc_diff, hxy_99,
    hdet_inv, hvel0, hvel_lat 1 (by decide), hvel_lat 2 (by decide), hrlat.1, hrlat.2⟩

end GlobalDecayCore


/-! ### Hook 1 Part C: `launchAmp` Decay, Pointwise `kernelTrueAbs`, Schur `IsSchurKernel`, `GoodNormal` -/

section GlobalSchurFinal

variable {K : ChartClass}

/-- Pointwise exponential decay of `launchAmp` on `c.ch.region` for `‖t • W‖ < safeExpRad pkg`,
with an extra `rexp (-F / (4 * xc z))` factor whenever `2 * xc z < xc y`. -/
lemma launchAmp_abs_decay (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) {F : ℝ} (hF : 1 ≤ F) {c : ChartAt K}
    (hη : c.η ≤ etaGlobalDecay D hDR pkg) {z : E3} (hz : z ∈ c.ch.region)
    (i j : Fin 6) (q : ℝ × ℝ × ℝ)
    (hsmall : ‖q.2.2 • KernelToBox3D.diagLin (scale c.rr c.d c.η z)
      (LaunchSphereCoV3D.lv q.2.1 q.1)‖ < NormalCutFlowKernel3D.safeExpRad pkg) :
    let κ_min := famMD D
    let C_v := 2 * rhoHi K * (1 / (2 * K.rlo) + 8 * pkg.M₂)
    let c_raw := √(F * κ_min) / 2
    let C_poly := 2 * (1 + 32 + 2 * C_v ^ 2) * (1 + (2 / (c_raw / 4)) ^ 2)
    let C_amp := (rexp (1 / (2 * κ_min)) / κ_min) * rexp 1 * 3 * C_poly
    let y := expAt pkg c z (q.2.2 • KernelToBox3D.diagLin (scale c.rr c.d c.η z)
      (LaunchSphereCoV3D.lv q.2.1 q.1))
    |NormalCutFlowKernel3D.launchAmp pkg c F z i j q| ≤ C_amp * rexp (-(c_raw / 2) * |q.2.2|) ∧
    (2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y →
      |NormalCutFlowKernel3D.launchAmp pkg c F z i j q| ≤
        C_amp * rexp (-(c_raw / 4) * |q.2.2|) * rexp (-F / (4 * xc c.rr c.d c.η z))) := by
  intro κ_min C_v c_raw C_poly C_amp y
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF
  have hκ_pos : 0 < κ_min := famMD_pos D
  have hc_raw : 0 < c_raw := by positivity
  have hC_amp : 0 ≤ C_amp := by
    have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity
  by_cases hy : y ∈ c.ch.region
  · by_cases hψ : psiCut cutEps q.2.1 = 0
    · have hw0 : wtPsi K c F z q.2.1 q.1 = 0 := by simp [wtPsi, NormalOpPsiCut3D.psiCutWeight, hψ]
      have ha0 : NormalCutFlowKernel3D.launchAmp pkg c F z i j q = 0 := by
        simp [NormalCutFlowKernel3D.launchAmp, hw0]
      rw [ha0, abs_zero]
      exact ⟨by positivity, fun _ => by positivity⟩
    · have hl : |q.2.1| < 1 / 4 := NormalCutFlowKernel3D.psiCut_cutEps_ne_zero_imp hψ
      have hηKB : c.η ≤ min (etaKernel D hDR pkg) (etaBend D) := hη.trans (min_le_left _ _)
      have hηZ : c.η ≤ NormalCutFlowKernel3D.etaZeta D :=
        (hηKB.trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_left _ _))
      have hη_pkg : c.η ≤ pkg.η₁ :=
        (hηKB.trans (min_le_left _ _)).trans ((min_le_left _ _).trans ((min_le_right _ _).trans
          (min_le_right _ _)))
      set M₂ := pkg.M₂; set M₃ := pkg.M₃; set ρ_hi := rhoHi K
      set C_err := 12 * M₂ * (1 + M₂ + M₃) * (1 + ρ_hi) + 4 * M₃ * ρ_hi + 32 * M₂ + 1
      set ρ_diam := min (min (1 / 2) (pkg.ρψ / 6))
        (min (min (NormalCutFlowKernel3D.safeExpRad pkg / 4) (1 / (4 * (M₂ + M₃ + 1))))
          (min (κ_min / (40 * C_err)) (2 / (303 * (√κ_min + 1)))))
      have hρd_pos : 0 < ρ_diam := by
        have := pkg.hρψ; have := NormalCutFlowKernel3D.safeExpRad_pos pkg
        have := pkg.hM₂; have := pkg.hM₃; have := rhoHi_pos K
        exact lt_min (lt_min (by norm_num) (by positivity))
          (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
      have hηD : c.η ≤ NormalCutFlowKernel3D.etaDiam K ρ_diam :=
        hη.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hz_norm : ‖z‖ ≤ 1 / 2 :=
        (NormalCutFlowKernel3D.norm_le_half_of_etaDiam hρd_pos hηD hz).trans (by
          have : ρ_diam ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith)
      have hpsi : psiAt pkg c z y =
          q.2.2 • KernelToBox3D.diagLin (scale c.rr c.d c.η z) (LaunchSphereCoV3D.lv q.2.1 q.1) :=
        NormalCutFlowKernel3D.psiAt_expAt pkg c hη_pkg (by linarith)
          (by simpa [Metric.mem_ball, dist_zero_right] using hsmall)
      have hray := exp_ray_second_order D hDR pkg hη hz hy hl hpsi
      obtain ⟨_, _, hdist_lo, hdist_hi, htw_lo, _, _, _, hxc_diff, hxy_99, _, hvel0, hvel1, hvel2,
        _, _⟩ := hray
      obtain ⟨_, hreg, hbend⟩ := cap_chart_bounds D hDR pkg hηKB
      obtain ⟨hxz_pos, _, _, _⟩ := hreg z hz
      obtain ⟨hxy_pos, _, _, _⟩ := hreg y hy
      set κ := ownBendAt c z q.1
      have hκ_ge : κ_min ≤ κ := hbend z hz q.1
      have hκ_pos' : 0 < κ := hκ_pos.trans_le hκ_ge
      -- Bound `wtPsi * rexp (F / xc y - F / xc z)`
      have hwt := NormalCutFlowKernel3D.wtPsi_eq_uncut D c hηZ hz F q.2.1 q.1
      have hmom := (ScatCutKernelFourier3D.chiMoment_chiScale_bounds hF0 hκ_pos hκ_ge).2
      have hψ1 : psiCut cutEps q.2.1 ^ 2 ≤ 1 := ScatCutKernelFourier3D.psiCut_sq_le_one _ _
      have hψ0 : 0 ≤ psiCut cutEps q.2.1 ^ 2 := sq_nonneg _
      have hwt_le : |wtPsi K c F z q.2.1 q.1| ≤
          (rexp (1 / (2 * κ_min)) / κ_min) * rexp (-F * q.2.1 ^ 2 / (2 * κ)) := by
        rw [hwt, abs_of_nonneg (mul_nonneg (by
          unfold KernelToBox3D.ownBendWeight KernelToBox3D.launchMoment
          have : 0 ≤ ScatCutKernelFourier3D.chiMoment F (ScatCutKernelFourier3D.chiScaleRadius F)
              (ScatCutKernelFourier3D.chiScale F) κ :=
            le_trans (by norm_num) (ScatCutKernelFourier3D.chiMoment_chiScale_bounds hF0 hκ_pos hκ_ge).1
          positivity) hψ0)]
        have h1 : KernelToBox3D.ownBendWeight F (ScatCutKernelFourier3D.chiScaleRadius F)
            (ScatCutKernelFourier3D.chiScale F) κ q.2.1 * psiCut cutEps q.2.1 ^ 2 ≤
            KernelToBox3D.ownBendWeight F (ScatCutKernelFourier3D.chiScaleRadius F)
              (ScatCutKernelFourier3D.chiScale F) κ q.2.1 :=
          mul_le_of_le_one_right (by
            unfold KernelToBox3D.ownBendWeight KernelToBox3D.launchMoment
            have : 0 ≤ ScatCutKernelFourier3D.chiMoment F (ScatCutKernelFourier3D.chiScaleRadius F)
                (ScatCutKernelFourier3D.chiScale F) κ :=
              le_trans (by norm_num) (ScatCutKernelFourier3D.chiMoment_chiScale_bounds hF0 hκ_pos hκ_ge).1
            positivity) hψ1
        refine h1.trans ?_
        unfold KernelToBox3D.ownBendWeight KernelToBox3D.launchMoment
        have hdiv : ScatCutKernelFourier3D.chiMoment F (ScatCutKernelFourier3D.chiScaleRadius F)
            (ScatCutKernelFourier3D.chiScale F) κ / (2 * κ) ≤ rexp (1 / (2 * κ_min)) / κ_min := by
          calc _ ≤ (2 * rexp (1 / (2 * κ_min))) / (2 * κ_min) :=
                div_le_div₀ (by positivity) hmom (by positivity) (by linarith)
            _ = rexp (1 / (2 * κ_min)) / κ_min := by ring
        have hneg : -(F * q.2.1 ^ 2 / (2 * κ)) = -F * q.2.1 ^ 2 / (2 * κ) := by ring
        rw [hneg]
        exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
      -- Combined exponential decay `rexp (-F l²/(2κ)) * rexp (F/xc y - F/xc z) ≤ rexp 1 * rexp (-c_raw |t|)`
      have hΔ_eq : F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z =
          -F * (1 / xc c.rr c.d c.η z - 1 / xc c.rr c.d c.η y) := by ring
      have hΔ_frac : 1 / xc c.rr c.d c.η z - 1 / xc c.rr c.d c.η y =
          (xc c.rr c.d c.η y - xc c.rr c.d c.η z) / (xc c.rr c.d c.η z * xc c.rr c.d c.η y) := by
        field_simp [hxz_pos.ne', hxy_pos.ne']
      have hexp_main : rexp (-F * q.2.1 ^ 2 / (2 * κ)) *
          rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) ≤
          rexp 1 * rexp (-c_raw * |q.2.2|) := by
        rw [hΔ_eq, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        by_cases hsub : xc c.rr c.d c.η y ≤ (101 / 100 : ℝ) * xc c.rr c.d c.η z
        · -- Subcase A: `xc y / xc z ∈ [99/100, 101/100]`
          have hlower : (2 / 5 : ℝ) * κ * q.2.2 ^ 2 ≤
              q.2.1 ^ 2 / (2 * κ) + (1 / xc c.rr c.d c.η z - 1 / xc c.rr c.d c.η y) := by
            rw [hΔ_frac]
            have hrat_lo : (100 / 101 : ℝ) ≤ xc c.rr c.d c.η z / xc c.rr c.d c.η y := by
              rw [le_div_iff₀ hxy_pos]; linarith
            have hrat_hi : xc c.rr c.d c.η z / xc c.rr c.d c.η y ≤ 100 / 99 := by
              rw [div_le_iff₀ hxy_pos]; linarith
            have hfrac_ge : (xc c.rr c.d c.η z / xc c.rr c.d c.η y) *
                (q.2.1 * q.2.2 + (19 / 20) * κ * q.2.2 ^ 2) ≤
                (xc c.rr c.d c.η y - xc c.rr c.d c.η z) /
                  (xc c.rr c.d c.η z * xc c.rr c.d c.η y) := by
              have h1 : (xc c.rr c.d c.η z / xc c.rr c.d c.η y) *
                  (q.2.1 * q.2.2 + (19 / 20) * κ * q.2.2 ^ 2) =
                  (xc c.rr c.d c.η z ^ 2 * (q.2.1 * q.2.2 + (19 / 20) * κ * q.2.2 ^ 2)) /
                    (xc c.rr c.d c.η z * xc c.rr c.d c.η y) := by
                field_simp [hxz_pos.ne', hxy_pos.ne']
              rw [h1]
              exact div_le_div_of_nonneg_right hxc_diff (by positivity)
            rcases le_total 0 (q.2.1 * q.2.2 + (19 / 20) * κ * q.2.2 ^ 2) with hnn | hnp
            · have h2 : (100 / 101 : ℝ) * (q.2.1 * q.2.2 + (19 / 20) * κ * q.2.2 ^ 2) ≤
                  (xc c.rr c.d c.η z / xc c.rr c.d c.η y) *
                    (q.2.1 * q.2.2 + (19 / 20) * κ * q.2.2 ^ 2) :=
                mul_le_mul_of_nonneg_right hrat_lo hnn
              have hsq : 0 ≤ (q.2.1 / √κ + (100 / 101) * √κ * q.2.2) ^ 2 := sq_nonneg _
              have hκs : √κ ^ 2 = κ := Real.sq_sqrt hκ_pos'.le
              have hκne : √κ ≠ 0 := (Real.sqrt_pos.2 hκ_pos').ne'
              have hquad : (2 / 5 : ℝ) * κ * q.2.2 ^ 2 ≤
                  q.2.1 ^ 2 / (2 * κ) + (100 / 101) * (q.2.1 * q.2.2 + (19 / 20) * κ * q.2.2 ^ 2) := by
                have hid : q.2.1 ^ 2 / (2 * κ) +
                    (100 / 101) * (q.2.1 * q.2.2 + (19 / 20) * κ * q.2.2 ^ 2) -
                    (2 / 5) * κ * q.2.2 ^ 2 =
                    (1 / 2) * (q.2.1 / √κ + (100 / 101) * √κ * q.2.2) ^ 2 +
                      (5146 / 102010) * κ * q.2.2 ^ 2 := by
                  field_simp [hκne]; rw [hκs]; ring
                have : 0 ≤ (5146 / 102010 : ℝ) * κ * q.2.2 ^ 2 := by positivity
                linarith
              linarith
            · have h2 : (100 / 99 : ℝ) * (q.2.1 * q.2.2 + (19 / 20) * κ * q.2.2 ^ 2) ≤
                  (xc c.rr c.d c.η z / xc c.rr c.d c.η y) *
                    (q.2.1 * q.2.2 + (19 / 20) * κ * q.2.2 ^ 2) :=
                mul_le_mul_of_nonpos_right hrat_hi hnp
              have hsq : 0 ≤ (q.2.1 / √κ + (100 / 99) * √κ * q.2.2) ^ 2 := sq_nonneg _
              have hκs : √κ ^ 2 = κ := Real.sq_sqrt hκ_pos'.le
              have hκne : √κ ≠ 0 := (Real.sqrt_pos.2 hκ_pos').ne'
              have hquad : (2 / 5 : ℝ) * κ * q.2.2 ^ 2 ≤
                  q.2.1 ^ 2 / (2 * κ) + (100 / 99) * (q.2.1 * q.2.2 + (19 / 20) * κ * q.2.2 ^ 2) := by
                have hid : q.2.1 ^ 2 / (2 * κ) +
                    (100 / 99) * (q.2.1 * q.2.2 + (19 / 20) * κ * q.2.2 ^ 2) -
                    (2 / 5) * κ * q.2.2 ^ 2 =
                    (1 / 2) * (q.2.1 / √κ + (100 / 99) * √κ * q.2.2) ^ 2 +
                      (4846 / 98010) * κ * q.2.2 ^ 2 := by
                  field_simp [hκne]; rw [hκs]; ring
                have : 0 ≤ (4846 / 98010 : ℝ) * κ * q.2.2 ^ 2 := by positivity
                linarith
              linarith
          have hlin : c_raw * |q.2.2| - 1 ≤ F * ((2 / 5 : ℝ) * κ * q.2.2 ^ 2) := by
            have hsq : 0 ≤ (√(F * κ_min) * |q.2.2| / 2 - 1) ^ 2 := sq_nonneg _
            have hFk : √(F * κ_min) ^ 2 = F * κ_min := Real.sq_sqrt (by positivity)
            have hexp1 : (√(F * κ_min) * |q.2.2| / 2 - 1) ^ 2 =
                (1 / 4) * (F * κ_min) * q.2.2 ^ 2 - √(F * κ_min) * |q.2.2| + 1 := by
              have habs2 : |q.2.2| ^ 2 = q.2.2 ^ 2 := sq_abs _
              calc _ = √(F * κ_min) ^ 2 * |q.2.2| ^ 2 / 4 - √(F * κ_min) * |q.2.2| + 1 := by ring
                _ = (1 / 4) * (F * κ_min) * q.2.2 ^ 2 - √(F * κ_min) * |q.2.2| + 1 := by
                    rw [hFk, habs2]; ring
            have hge : (1 / 4) * (F * κ_min) * q.2.2 ^ 2 ≤ F * ((2 / 5) * κ * q.2.2 ^ 2) := by
              nlinarith [sq_nonneg q.2.2]
            dsimp only [c_raw]; nlinarith [abs_nonneg q.2.2]
          have hmul := mul_le_mul_of_nonneg_left hlower hF0.le
          have hrew : -F * q.2.1 ^ 2 / (2 * κ) +
              -F * (1 / xc c.rr c.d c.η z - 1 / xc c.rr c.d c.η y) =
              -(F * (q.2.1 ^ 2 / (2 * κ) + (1 / xc c.rr c.d c.η z - 1 / xc c.rr c.d c.η y))) := by
            ring
          linarith
        · -- Subcase B: `xc y > (101 / 100) * xc z`, so `1/xc z - 1/xc y > 1/(101 * xc z)`
          push Not at hsub
          have h101 : 1 / (101 * xc c.rr c.d c.η z) ≤
              1 / xc c.rr c.d c.η z - 1 / xc c.rr c.d c.η y := by
            rw [hΔ_frac, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have hxt_le : xc c.rr c.d c.η z * |q.2.2| ≤ 2 * ρ_diam := by
            have hyz_le : ‖y - z‖ ≤ ρ_diam := NormalCutFlowKernel3D.cap_diam_small hρd_pos hηD hz hy
            linarith [htw_lo, hdist_lo]
          have hρd_sub : ρ_diam ≤ 2 / (303 * (√κ_min + 1)) :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
          have h101_ge : √κ_min * |q.2.2| ≤ 1 / (101 * xc c.rr c.d c.η z) := by
            rw [le_div_iff₀ (by positivity)]
            have h1 : 303 * (√κ_min + 1) * ρ_diam ≤ 2 := by
              have := (le_div_iff₀ (by positivity : (0 : ℝ) < 303 * (√κ_min + 1))).1 hρd_sub
              linarith
            have h2 : 101 * √κ_min * (2 * ρ_diam) ≤ 1 := by
              nlinarith [Real.sqrt_nonneg κ_min, hρd_pos]
            calc √κ_min * |q.2.2| * (101 * xc c.rr c.d c.η z)
                = 101 * √κ_min * (xc c.rr c.d c.η z * |q.2.2|) := by ring
              _ ≤ 101 * √κ_min * (2 * ρ_diam) :=
                mul_le_mul_of_nonneg_left hxt_le (by positivity)
              _ ≤ 1 := h2
          have hF_ge_sqrt : √F ≤ F := by
            have h1 : 1 ≤ √F := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hF
            have h2 : √F * 1 ≤ √F * √F := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg F)
            rwa [mul_one, ← sq, Real.sq_sqrt hF0.le] at h2
          have hF101 : c_raw * |q.2.2| ≤ F * (1 / xc c.rr c.d c.η z - 1 / xc c.rr c.d c.η y) := by
            dsimp only [c_raw]
            rw [Real.sqrt_mul hF0.le]
            calc √F * √κ_min / 2 * |q.2.2| ≤ F * (√κ_min * |q.2.2|) := by
                  nlinarith [Real.sqrt_nonneg F, Real.sqrt_nonneg κ_min, abs_nonneg q.2.2]
              _ ≤ F * (1 / (101 * xc c.rr c.d c.η z)) := mul_le_mul_of_nonneg_left h101_ge hF0.le
              _ ≤ F * (1 / xc c.rr c.d c.η z - 1 / xc c.rr c.d c.η y) :=
                mul_le_mul_of_nonneg_left h101 hF0.le
          have hqnn : 0 ≤ F * q.2.1 ^ 2 / (2 * κ) := by positivity
          linarith
      -- Tensor polynomial factor bound `|K_i(l, cos, sin)| * |K_j(v)| * exp(-(c_raw/2)|t|) ≤ 3 * C_poly`
      have hKi : |ScatteringTensorFrozenKernel3D.kernelTensorVec q.2.1 (Real.cos q.1)
          (Real.sin q.1) i| ≤ 3 := by
        have h1 := ScatCutKernelFourier3D.abs_kernelTensorVec_le_local
          (Real.abs_cos_le_one q.1) (Real.abs_sin_le_one q.1) i
        have hl2 : q.2.1 ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg q.2.1]
        linarith
      have hKj : |ScatteringTensorFrozenKernel3D.kernelTensorVec
          (NormalCutFlowKernel3D.expArrivalVel pkg c z q 0)
          (NormalCutFlowKernel3D.expArrivalVel pkg c z q 1)
          (NormalCutFlowKernel3D.expArrivalVel pkg c z q 2) j| ≤
          2 * (1 + 32 + 2 * C_v ^ 2) * (1 + |q.2.2| ^ 2) := by
        set v := NormalCutFlowKernel3D.expArrivalVel pkg c z q
        have hv0 : |v 0| ≤ C_v * (1 + |q.2.2|) := hvel0
        have hv1 : |v 1| ≤ 4 := hvel1
        have hv2 : |v 2| ≤ 4 := hvel2
        have hv0sq : v 0 ^ 2 ≤ 2 * C_v ^ 2 * (1 + |q.2.2| ^ 2) := by
          have h1 : |v 0| ^ 2 ≤ (C_v * (1 + |q.2.2|)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hv0 2
          rw [sq_abs, mul_pow] at h1
          have h2 : (1 + |q.2.2|) ^ 2 ≤ 2 * (1 + |q.2.2| ^ 2) := by
            nlinarith [sq_nonneg (1 - |q.2.2|)]
          have hCv : 0 ≤ C_v ^ 2 := sq_nonneg _
          nlinarith
        have h12 : v 1 ^ 2 ≤ 16 ∧ v 2 ^ 2 ≤ 16 := by
          constructor <;> (rw [← sq_abs]; nlinarith [abs_nonneg (v 1), abs_nonneg (v 2)])
        have hs2 : √2 ≤ 2 := by
          have := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)
          rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at this
        have habs_v0 : |v 0| ≤ 1 + v 0 ^ 2 := by nlinarith [sq_nonneg (|v 0| - 1), sq_abs (v 0)]
        have hCv0 : 0 ≤ C_v ^ 2 := sq_nonneg _
        fin_cases j <;> unfold ScatteringTensorFrozenKernel3D.kernelTensorVec <;> dsimp only
        · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg |q.2.2|]
        · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg |q.2.2|]
        · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg |q.2.2|]
        · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
          have hmul : |v 0| * |v 1| ≤ 4 * (1 + v 0 ^ 2) := by nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
          nlinarith [sq_nonneg |q.2.2|]
        · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
          have hmul : |v 0| * |v 2| ≤ 4 * (1 + v 0 ^ 2) := by nlinarith [abs_nonneg (v 0), abs_nonneg (v 2)]
          nlinarith [sq_nonneg |q.2.2|]
        · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
          have hmul : |v 1| * |v 2| ≤ 16 := by nlinarith [abs_nonneg (v 1), abs_nonneg (v 2)]
          nlinarith [sq_nonneg |q.2.2|]
      have habsorb : ∀ (a : ℝ), 0 < a → (1 + |q.2.2| ^ 2) * rexp (-a * |q.2.2|) ≤ 1 + (2 / a) ^ 2 := by
        intro a ha
        have h1 : rexp (-a * |q.2.2|) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg q.2.2])
        have h2 := ScatCutKernelFourier3D.pow_le_exp_mul_local 2 ha (abs_nonneg q.2.2)
        have h3 : |q.2.2| ^ 2 * rexp (-a * |q.2.2|) ≤ (2 / a) ^ 2 := by
          have : -a * |q.2.2| = -(a * |q.2.2|) := by ring
          rw [this, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          simpa using h2
        linarith
      have hmain : |NormalCutFlowKernel3D.launchAmp pkg c F z i j q| ≤
          C_amp * rexp (-(c_raw / 2) * |q.2.2|) := by
        unfold NormalCutFlowKernel3D.launchAmp
        dsimp only
        rw [Set.indicator_of_mem hy, one_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        have hsplit : rexp (-c_raw * |q.2.2|) =
            rexp (-(c_raw / 2) * |q.2.2|) * rexp (-(c_raw / 2) * |q.2.2|) := by
          rw [← Real.exp_add]; congr 1; ring
        have hpoly := habsorb (c_raw / 2) (half_pos hc_raw)
        have hwt_exp : |wtPsi K c F z q.2.1 q.1| * rexp (F / c.ch.x y - F / c.ch.x z) ≤
            (rexp (1 / (2 * κ_min)) / κ_min) * (rexp 1 * rexp (-c_raw * |q.2.2|)) := by
          calc _ ≤ ((rexp (1 / (2 * κ_min)) / κ_min) * rexp (-F * q.2.1 ^ 2 / (2 * κ))) *
                rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) :=
              mul_le_mul_of_nonneg_right hwt_le (Real.exp_pos _).le
            _ = (rexp (1 / (2 * κ_min)) / κ_min) *
                (rexp (-F * q.2.1 ^ 2 / (2 * κ)) *
                  rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hexp_main (by positivity)
        calc |wtPsi K c F z q.2.1 q.1| * rexp (F / c.ch.x y - F / c.ch.x z) *
              |ScatteringTensorFrozenKernel3D.kernelTensorVec q.2.1 (Real.cos q.1) (Real.sin q.1) i| *
              |ScatteringTensorFrozenKernel3D.kernelTensorVec
                (NormalCutFlowKernel3D.expArrivalVel pkg c z q 0)
                (NormalCutFlowKernel3D.expArrivalVel pkg c z q 1)
                (NormalCutFlowKernel3D.expArrivalVel pkg c z q 2) j|
            ≤ ((rexp (1 / (2 * κ_min)) / κ_min) * (rexp 1 * rexp (-c_raw * |q.2.2|))) * 3 *
                (2 * (1 + 32 + 2 * C_v ^ 2) * (1 + |q.2.2| ^ 2)) := by
              have : 0 ≤ 2 * (1 + 32 + 2 * C_v ^ 2) * (1 + |q.2.2| ^ 2) := by positivity
              gcongr
          _ = (rexp (1 / (2 * κ_min)) / κ_min) * rexp 1 * 3 * (2 * (1 + 32 + 2 * C_v ^ 2)) *
                ((1 + |q.2.2| ^ 2) * rexp (-(c_raw / 2) * |q.2.2|)) *
                rexp (-(c_raw / 2) * |q.2.2|) := by rw [hsplit]; ring
          _ ≤ (rexp (1 / (2 * κ_min)) / κ_min) * rexp 1 * 3 * (2 * (1 + 32 + 2 * C_v ^ 2)) *
                (1 + (2 / (c_raw / 2)) ^ 2) * rexp (-(c_raw / 2) * |q.2.2|) := by
              gcongr
          _ ≤ C_amp * rexp (-(c_raw / 2) * |q.2.2|) := by
              dsimp only [C_amp, C_poly]
              have hle : (2 / (c_raw / 2)) ^ 2 ≤ (2 / (c_raw / 4)) ^ 2 := by
                have h1 : 2 / (c_raw / 2) ≤ 2 / (c_raw / 4) :=
                  div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
                exact pow_le_pow_left₀ (by positivity) h1 2
              gcongr
      refine ⟨hmain, fun h2x => ?_⟩
      -- Extra factor when `2 * xc z < xc y`: `1 / xc z - 1 / xc y ≥ 1 / (2 * xc z)`, split in half!
      have hhalf : 1 / (2 * xc c.rr c.d c.η z) ≤ 1 / xc c.rr c.d c.η z - 1 / xc c.rr c.d c.η y := by
        rw [hΔ_frac, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hsplit_half : F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z =
          (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) / 2 +
          (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) / 2 := by ring
      have hpart_x : (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) / 2 ≤
          -F / (4 * xc c.rr c.d c.η z) := by
        have h1 := mul_le_mul_of_nonneg_left hhalf hF0.le
        have h2 : F * (1 / (2 * xc c.rr c.d c.η z)) = F / (2 * xc c.rr c.d c.η z) := by ring
        have h3 : -F / (4 * xc c.rr c.d c.η z) = -(F / (2 * xc c.rr c.d c.η z)) / 2 := by ring
        rw [h3]; linarith [hΔ_eq]
      have hpart_t : rexp (-F * q.2.1 ^ 2 / (2 * κ)) *
          rexp ((F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) / 2) ≤
          rexp 1 * rexp (-(c_raw / 2) * |q.2.2|) := by
        have hsq : rexp (-F * q.2.1 ^ 2 / (2 * κ)) ≤ rexp (-F * q.2.1 ^ 2 / (4 * κ)) :=
          Real.exp_le_exp.2 (by have : 0 ≤ F * q.2.1 ^ 2 / (4 * κ) := by positivity; linarith)
        have h1 : rexp (-F * q.2.1 ^ 2 / (4 * κ)) *
            rexp ((F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) / 2) =
            √(rexp (-F * q.2.1 ^ 2 / (2 * κ)) *
              rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_half]; congr 1; ring
        have h2 := Real.sqrt_le_sqrt hexp_main
        have h3 : √(rexp 1 * rexp (-c_raw * |q.2.2|)) =
            rexp (1 / 2) * rexp (-(c_raw / 2) * |q.2.2|) := by
          rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half, ← Real.exp_half]; congr 2; ring
        have h4 : rexp (1 / 2) ≤ rexp 1 := Real.exp_le_exp.2 (by norm_num)
        calc _ ≤ rexp (-F * q.2.1 ^ 2 / (4 * κ)) *
                rexp ((F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) / 2) :=
              mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
          _ = √(rexp (-F * q.2.1 ^ 2 / (2 * κ)) *
                rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z)) := h1
          _ ≤ √(rexp 1 * rexp (-c_raw * |q.2.2|)) := h2
          _ = rexp (1 / 2) * rexp (-(c_raw / 2) * |q.2.2|) := h3
          _ ≤ rexp 1 * rexp (-(c_raw / 2) * |q.2.2|) :=
              mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      unfold NormalCutFlowKernel3D.launchAmp
      dsimp only
      rw [Set.indicator_of_mem hy, one_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      have hsplit2 : rexp (-(c_raw / 2) * |q.2.2|) =
          rexp (-(c_raw / 4) * |q.2.2|) * rexp (-(c_raw / 4) * |q.2.2|) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpoly2 := habsorb (c_raw / 4) (by positivity)
      have htot : |wtPsi K c F z q.2.1 q.1| * rexp (F / c.ch.x y - F / c.ch.x z) ≤
          (rexp (1 / (2 * κ_min)) / κ_min) * (rexp 1 * rexp (-(c_raw / 2) * |q.2.2|)) *
            rexp (-F / (4 * xc c.rr c.d c.η z)) := by
        change |wtPsi K c F z q.2.1 q.1| * rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) ≤ _
        rw [hsplit_half, Real.exp_add]
        have he1 : rexp ((F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) / 2) ≤
            rexp (-F / (4 * xc c.rr c.d c.η z)) := Real.exp_le_exp.2 hpart_x
        calc _ ≤ ((rexp (1 / (2 * κ_min)) / κ_min) * rexp (-F * q.2.1 ^ 2 / (2 * κ))) *
              (rexp ((F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) / 2) *
                rexp (-F / (4 * xc c.rr c.d c.η z))) := by
              gcongr
          _ = (rexp (1 / (2 * κ_min)) / κ_min) *
              (rexp (-F * q.2.1 ^ 2 / (2 * κ)) *
                rexp ((F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) / 2)) *
              rexp (-F / (4 * xc c.rr c.d c.η z)) := by ring
          _ ≤ _ := by gcongr
      calc |wtPsi K c F z q.2.1 q.1| * rexp (F / c.ch.x y - F / c.ch.x z) *
            |ScatteringTensorFrozenKernel3D.kernelTensorVec q.2.1 (Real.cos q.1) (Real.sin q.1) i| *
            |ScatteringTensorFrozenKernel3D.kernelTensorVec
              (NormalCutFlowKernel3D.expArrivalVel pkg c z q 0)
              (NormalCutFlowKernel3D.expArrivalVel pkg c z q 1)
              (NormalCutFlowKernel3D.expArrivalVel pkg c z q 2) j|
          ≤ ((rexp (1 / (2 * κ_min)) / κ_min) * (rexp 1 * rexp (-(c_raw / 2) * |q.2.2|)) *
              rexp (-F / (4 * xc c.rr c.d c.η z))) * 3 *
              (2 * (1 + 32 + 2 * C_v ^ 2) * (1 + |q.2.2| ^ 2)) := by
            have : 0 ≤ 2 * (1 + 32 + 2 * C_v ^ 2) * (1 + |q.2.2| ^ 2) := by positivity
            gcongr
        _ = (rexp (1 / (2 * κ_min)) / κ_min) * rexp 1 * 3 * (2 * (1 + 32 + 2 * C_v ^ 2)) *
              ((1 + |q.2.2| ^ 2) * rexp (-(c_raw / 4) * |q.2.2|)) *
              rexp (-(c_raw / 4) * |q.2.2|) * rexp (-F / (4 * xc c.rr c.d c.η z)) := by
            rw [hsplit2]; ring
        _ ≤ (rexp (1 / (2 * κ_min)) / κ_min) * rexp 1 * 3 * (2 * (1 + 32 + 2 * C_v ^ 2)) *
              (1 + (2 / (c_raw / 4)) ^ 2) *
              rexp (-(c_raw / 4) * |q.2.2|) * rexp (-F / (4 * xc c.rr c.d c.η z)) := by
            gcongr
        _ = C_amp * rexp (-(c_raw / 4) * |q.2.2|) * rexp (-F / (4 * xc c.rr c.d c.η z)) := by
            dsimp only [C_amp, C_poly]; ring
  · have ha0 : NormalCutFlowKernel3D.launchAmp pkg c F z i j q = 0 := by
      simp [NormalCutFlowKernel3D.launchAmp, Set.indicator_of_notMem hy]
    rw [ha0, abs_zero]
    exact ⟨by positivity, fun _ => by positivity⟩

end GlobalSchurFinal

/-! ### Hook 1 Part D: `kernelTrueAbs_decay_all`, `isSchurKernel_kernelTrue_cut`, `GoodNormal` -/

section GlobalSchurAssembly

variable {K : ChartClass}

/-- For `v : E3` with `cylS v ≠ 0`, `cylS v • lv (cylL v) (cylθ v) = v`. -/
lemma cylS_smul_lv_cylInv {v : E3} (hs : LaunchKernelCoV3D.cylS v ≠ 0) :
    LaunchKernelCoV3D.cylS v •
      LaunchSphereCoV3D.lv (LaunchKernelCoV3D.cylL v) (LaunchKernelCoV3D.cylθ v) = v := by
  set s := LaunchKernelCoV3D.cylS v
  have hs0 : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
  set c : ℂ := ⟨v 1, v 2⟩
  have hcn : ‖c‖ = s := by
    rw [Complex.norm_def, Complex.normSq_mk]; dsimp only [s, LaunchKernelCoV3D.cylS]; congr 1; ring
  have hc0 : c ≠ 0 := by intro h; apply hs; rw [← hcn, h, norm_zero]
  have hre : s * Real.cos (Complex.arg c) = v 1 := by
    rw [← hcn]; simpa [c] using Complex.norm_mul_cos_arg c
  have him : s * Real.sin (Complex.arg c) = v 2 := by
    rw [← hcn]; simpa [c] using Complex.norm_mul_sin_arg c
  ext i
  fin_cases i
  · simp [LaunchSphereCoV3D.lv, LaunchKernelCoV3D.cylL, mul_div_cancel₀ _ hs]
  · simpa [LaunchSphereCoV3D.lv, LaunchKernelCoV3D.cylθ] using hre
  · simpa [LaunchSphereCoV3D.lv, LaunchKernelCoV3D.cylθ] using him

/-- Scaled coordinate distance `d_sc(z, y) = |Δ₀| + √(Δ₁² + Δ₂²)` where
`Δ = diag(scale z)⁻¹ (psiAt z y)`. -/
def dscLaunch (pkg : CapExpPkg K) (c : ChartAt K) (z y : E3) : ℝ :=
  let w := psiAt pkg c z y
  let d := scale c.rr c.d c.η z
  |w 0 / d 0| + √((w 1 / d 1) ^ 2 + (w 2 / d 2) ^ 2)

lemma dscLaunch_nonneg (pkg : CapExpPkg K) (c : ChartAt K) (z y : E3) :
    0 ≤ dscLaunch pkg c z y := by
  unfold dscLaunch; positivity

/-- Pointwise exponential decay of `kernelTrueAbs`, height preservation `xc z ≤ 2 * xc y`,
and extra `rexp (-F / (4 * xc z))` decay when `2 * xc z < xc y`. -/
lemma kernelTrueAbs_decay_all (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) {F : ℝ} (hF : 1 ≤ F) {c : ChartAt K}
    (hη : c.η ≤ etaGlobalDecay D hDR pkg) {z y : E3} (hz : z ∈ c.ch.region) (hy : y ∈ c.ch.region)
    (hne : z ≠ y) (i j : Fin 6) :
    let κ_min := famMD D
    let C_v := 2 * rhoHi K * (1 / (2 * K.rlo) + 8 * pkg.M₂)
    let c_raw := √(F * κ_min) / 2
    let C_poly := 2 * (1 + 32 + 2 * C_v ^ 2) * (1 + (2 / (c_raw / 4)) ^ 2)
    let C_amp := (rexp (1 / (2 * κ_min)) / κ_min) * rexp 1 * 3 * C_poly
    let c_dec := c_raw / 4
    let A₀ := 21 * (25 / 16) * (2 * C_amp)
    let s := LaunchKernelCoV3D.cylS
      (KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η z)) (psiAt pkg c z y))
    kernelTrueAbs pkg c F z y i j ≤
      A₀ * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
        rexp (-c_dec * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 ∧
    (kernelTrueAbs pkg c F z y i j ≠ 0 →
      xc c.rr c.d c.η z ≤ 2 * xc c.rr c.d c.η y ∧
      s ≤ dscLaunch pkg c z y ∧ dscLaunch pkg c z y ≤ (5 / 4 : ℝ) * s ∧
      |y 0 - z 0| ≤ (1 / (2 * K.rlo) + 2 * (pkg.M₂ + pkg.M₃)) * xc c.rr c.d c.η z ^ 2 *
        (s + s ^ 2) ∧
      (1 / 2 : ℝ) * xc c.rr c.d c.η z * s ≤ √((z 1 - y 1) ^ 2 + (z 2 - y 2) ^ 2) ∧
      √((z 1 - y 1) ^ 2 + (z 2 - y 2) ^ 2) ≤ 2 * xc c.rr c.d c.η z * s) ∧
    (2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y →
      kernelTrueAbs pkg c F z y i j ≤
        A₀ * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
          rexp (-F / (4 * xc c.rr c.d c.η z)) *
          rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2) := by
  intro κ_min C_v c_raw C_poly C_amp c_dec A₀ s
  set d := scale c.rr c.d c.η z
  set w := psiAt pkg c z y
  set v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv d) w
  have hηKB : c.η ≤ min (etaKernel D hDR pkg) (etaBend D) := hη.trans (min_le_left _ _)
  obtain ⟨_, hreg, _⟩ := cap_chart_bounds D hDR pkg hηKB
  obtain ⟨hxz_pos, _, hρz_lo, _⟩ := hreg z hz
  have hρz_pos : 0 < ρc c.rr c.d c.η z := by have := K.rlo_pos; linarith
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF
  have hκ_pos : 0 < κ_min := famMD_pos D
  have hc_raw : 0 < c_raw := by positivity
  have hA₀ : 0 ≤ A₀ := by
    have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity
  by_cases hzero : kernelTrueAbs pkg c F z y i j = 0
  · rw [hzero]
    refine ⟨by positivity, fun h => (h rfl).elim, fun _ => by positivity⟩
  · have hs_ne : s ≠ 0 := by
      intro hs0
      apply hzero
      simp [kernelTrueAbs, LaunchKernelCoV3D.launchDens, s, hs0]
    have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs_ne)
    set qpos := LaunchKernelCoV3D.launchCoord d (psiAt pkg c z) y
    set qneg := LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.launchCoord d (fun y' => -psiAt pkg c z y') y)
    have hd_ne : ∀ idx : Fin 3, d idx ≠ 0 := fun idx =>
      PolarCapScatChart3D.scale_ne_zero c.s₀_pos hxz_pos.ne' idx
    have hv_re : KernelToBox3D.diagLin d v = w := by
      ext idx
      simp [v, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, mul_inv_cancel_left₀ (hd_ne idx)]
    have hqpos_s : qpos.2.2 = s := rfl
    have hqneg_s : qneg.2.2 = -s := by
      simp [qneg, LaunchKernelCoV3D.flipS, LaunchKernelCoV3D.launchCoord,
        LaunchKernelCoV3D.cylInv, LaunchKernelCoV3D.cylS_neg, s, v, w]
    have hqpos_l : qpos.2.1 = LaunchKernelCoV3D.cylL v := rfl
    have hqneg_l : qneg.2.1 = -LaunchKernelCoV3D.cylL v := by
      simp [qneg, LaunchKernelCoV3D.flipS, LaunchKernelCoV3D.launchCoord,
        LaunchKernelCoV3D.cylInv, LaunchKernelCoV3D.cylL, LaunchKernelCoV3D.cylS_neg,
        KernelToBox3D.diagLin_apply, neg_div, v, w]
    have hpsi_pos : psiAt pkg c z y = qpos.2.2 • KernelToBox3D.diagLin d
        (LaunchSphereCoV3D.lv qpos.2.1 qpos.1) := by
      rw [← hv_re, ← map_smul]; congr 1
      exact (cylS_smul_lv_cylInv hs_ne).symm
    have hpsi_neg : psiAt pkg c z y = qneg.2.2 • KernelToBox3D.diagLin d
        (LaunchSphereCoV3D.lv qneg.2.1 qneg.1) := by
      have hs_neg : LaunchKernelCoV3D.cylS (-v) ≠ 0 := by
        rwa [LaunchKernelCoV3D.cylS_neg]
      have h1 : LaunchKernelCoV3D.cylS (-v) • LaunchSphereCoV3D.lv
          (LaunchKernelCoV3D.cylL (-v)) (LaunchKernelCoV3D.cylθ (-v)) = -v :=
        cylS_smul_lv_cylInv hs_neg
      have h2 : (-LaunchKernelCoV3D.cylS (-v)) • LaunchSphereCoV3D.lv
          (LaunchKernelCoV3D.cylL (-v)) (LaunchKernelCoV3D.cylθ (-v)) = v := by
        rw [neg_smul, h1, neg_neg]
      have hv_neg : KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv d) (-psiAt pkg c z y) = -v := by
        ext idx; simp [v, w, KernelToBox3D.diagLin_apply]
      rw [← hv_re, ← map_smul]; congr 1
      simpa [qneg, LaunchKernelCoV3D.flipS, LaunchKernelCoV3D.launchCoord,
        LaunchKernelCoV3D.cylInv, hv_neg] using h2.symm
    -- At least one sheet has `launchAmp ≠ 0`, forcing `|cylL v| < 1 / 4`!
    have hl_lt : |LaunchKernelCoV3D.cylL v| < 1 / 4 := by
      have hsum_ne : |NormalCutFlowKernel3D.launchAmp pkg c F z i j qpos| +
          |NormalCutFlowKernel3D.launchAmp pkg c F z i j qneg| ≠ 0 := by
        intro h0; apply hzero; simp [kernelTrueAbs, qpos, qneg, h0]
      by_contra hge
      have h0p : psiCut cutEps qpos.2.1 = 0 :=
        psiCut_eq_zero cutEps_pos (by unfold cutEps; rw [hqpos_l]; linarith [not_lt.1 hge])
      have h0n : psiCut cutEps qneg.2.1 = 0 :=
        psiCut_eq_zero cutEps_pos (by
          unfold cutEps; rw [hqneg_l, abs_neg]; linarith [not_lt.1 hge])
      have hp0 : NormalCutFlowKernel3D.launchAmp pkg c F z i j qpos = 0 := by
        simp [NormalCutFlowKernel3D.launchAmp, wtPsi, NormalOpPsiCut3D.psiCutWeight, h0p]
      have hn0 : NormalCutFlowKernel3D.launchAmp pkg c F z i j qneg = 0 := by
        simp [NormalCutFlowKernel3D.launchAmp, wtPsi, NormalOpPsiCut3D.psiCutWeight, h0n]
      exact hsum_ne (by simp [hp0, hn0])
    have hl_pos : |qpos.2.1| < 1 / 4 := by rwa [hqpos_l]
    have hl_neg : |qneg.2.1| < 1 / 4 := by rwa [hqneg_l, abs_neg]
    have hray_pos := exp_ray_second_order D hDR pkg hη hz hy hl_pos hpsi_pos
    have hray_neg := exp_ray_second_order D hDR pkg hη hz hy hl_neg hpsi_neg
    have hamp_pos := launchAmp_abs_decay D hDR pkg hF hη hz i j qpos hray_pos.1
    have hamp_neg := launchAmp_abs_decay D hDR pkg hF hη hz i j qneg hray_neg.1
    -- Equivalence `s ≤ dscLaunch ≤ (5 / 4) * s`
    have hdsc_eq : dscLaunch pkg c z y = (|LaunchKernelCoV3D.cylL v| + 1) * s := by
      unfold dscLaunch
      have hv0 : w 0 / d 0 = v 0 := by
        simp [v, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
      have hv1 : w 1 / d 1 = v 1 := by
        simp [v, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
      have hv2 : w 2 / d 2 = v 2 := by
        simp [v, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
      change |w 0 / d 0| + √((w 1 / d 1) ^ 2 + (w 2 / d 2) ^ 2) = _
      rw [hv0, hv1, hv2]
      have hcyl : √(v 1 ^ 2 + v 2 ^ 2) = s := rfl
      rw [hcyl, LaunchKernelCoV3D.cylL, abs_div, abs_of_pos hs_pos]
      field_simp [hs_ne]
    have hdsc_lo : s ≤ dscLaunch pkg c z y := by
      rw [hdsc_eq]; nlinarith [abs_nonneg (LaunchKernelCoV3D.cylL v), hs_pos]
    have hdsc_hi : dscLaunch pkg c z y ≤ (5 / 4 : ℝ) * s := by
      rw [hdsc_eq]; nlinarith [hl_lt, hs_pos]
    have hdsc_pos : 0 < dscLaunch pkg c z y := hs_pos.trans_le hdsc_lo
    -- Bound `launchDens ≤ 21 * (ρc z / xc z ^ 4) * (25 / 16) / dscLaunch ^ 2`
    have hdens_le : LaunchKernelCoV3D.launchDens d (expAt pkg c z) (psiAt pkg c z) y ≤
        21 * (25 / 16 : ℝ) * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) /
          dscLaunch pkg c z y ^ 2 := by
      unfold LaunchKernelCoV3D.launchDens
      have hd_prod : |d 0 * d 1 * d 2| = xc c.rr c.d c.η z ^ 4 / ρc c.rr c.d c.η z := by
        have : d 0 * d 1 * d 2 = xc c.rr c.d c.η z ^ 4 / ρc c.rr c.d c.η z := by
          simp [d, scale]; ring
        rw [this, abs_of_pos (by positivity)]
      have hdet := hray_pos.2.2.2.2.2.2.2.2.2.2.1
      rw [← hpsi_pos] at hdet
      have hs2_inv : (s ^ 2)⁻¹ ≤ (25 / 16 : ℝ) / dscLaunch pkg c z y ^ 2 := by
        rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hs_pos 2) (pow_pos hdsc_pos 2)]
        have hsq := pow_le_pow_left₀ hdsc_pos.le hdsc_hi 2
        linarith
      have hrew : (s ^ 2 * |d 0 * d 1 * d 2| *
            |((fderiv ℝ (expAt pkg c z) (psiAt pkg c z y) : E3 →ₗ[ℝ] E3).det)|)⁻¹ =
          (s ^ 2)⁻¹ * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
            |((fderiv ℝ (expAt pkg c z) (psiAt pkg c z y) : E3 →ₗ[ℝ] E3).det)|⁻¹ := by
        rw [hd_prod, mul_inv, mul_inv, inv_div]
      change (s ^ 2 * |d 0 * d 1 * d 2| *
            |((fderiv ℝ (expAt pkg c z) (psiAt pkg c z y) : E3 →ₗ[ℝ] E3).det)|)⁻¹ ≤ _
      rw [hrew]
      calc (s ^ 2)⁻¹ * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
            |((fderiv ℝ (expAt pkg c z) (psiAt pkg c z y) : E3 →ₗ[ℝ] E3).det)|⁻¹
          ≤ ((25 / 16 : ℝ) / dscLaunch pkg c z y ^ 2) *
              (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) * 21 := by
            have : 0 ≤ ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4 := by positivity
            gcongr
        _ = 21 * (25 / 16 : ℝ) * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) /
              dscLaunch pkg c z y ^ 2 := by ring
    have hexp_s : rexp (-(c_raw / 2) * s) ≤ rexp (-c_dec * dscLaunch pkg c z y) := by
      refine Real.exp_le_exp.2 ?_
      dsimp only [c_dec]; nlinarith [hdsc_hi, hc_raw]
    have hpt_main : kernelTrueAbs pkg c F z y i j ≤
        A₀ * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
          rexp (-c_dec * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 := by
      unfold kernelTrueAbs
      rw [Set.indicator_of_mem hy, one_mul]
      have hamp_sum : |NormalCutFlowKernel3D.launchAmp pkg c F z i j qpos| +
          |NormalCutFlowKernel3D.launchAmp pkg c F z i j qneg| ≤
          2 * C_amp * rexp (-c_dec * dscLaunch pkg c z y) := by
        have h1 : |qpos.2.2| = s := by rw [hqpos_s, abs_of_pos hs_pos]
        have h2 : |qneg.2.2| = s := by rw [hqneg_s, abs_neg, abs_of_pos hs_pos]
        have hp := hamp_pos.1; have hn := hamp_neg.1
        rw [h1] at hp; rw [h2] at hn
        have hC0 : 0 ≤ C_amp := by
          have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity
        have := mul_le_mul_of_nonneg_left hexp_s hC0
        linarith
      calc LaunchKernelCoV3D.launchDens d (expAt pkg c z) (psiAt pkg c z) y *
            (|NormalCutFlowKernel3D.launchAmp pkg c F z i j qpos| +
              |NormalCutFlowKernel3D.launchAmp pkg c F z i j qneg|)
          ≤ (21 * (25 / 16 : ℝ) * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) /
              dscLaunch pkg c z y ^ 2) * (2 * C_amp * rexp (-c_dec * dscLaunch pkg c z y)) := by
            have : 0 ≤ |NormalCutFlowKernel3D.launchAmp pkg c F z i j qpos| +
                |NormalCutFlowKernel3D.launchAmp pkg c F z i j qneg| := by positivity
            gcongr
        _ = A₀ * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
              rexp (-c_dec * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 := by
            dsimp only [A₀]; ring
    refine ⟨hpt_main, fun _ => ?_, fun h2x => ?_⟩
    · have h99 := hray_pos.2.2.2.2.2.2.2.2.2.1
      have hy0 := hray_pos.2.2.2.2.2.2.2.1
      have hlat1 := hray_pos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hlat2 := hray_pos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [hqpos_s, abs_of_pos hs_pos] at hy0 hlat1 hlat2
      exact ⟨by linarith, hdsc_lo, hdsc_hi, hy0, hlat1, hlat2⟩
    · unfold kernelTrueAbs
      rw [Set.indicator_of_mem hy, one_mul]
      have hexp_s2 : rexp (-(c_raw / 4) * s) ≤ rexp (-(c_dec / 2) * dscLaunch pkg c z y) := by
        refine Real.exp_le_exp.2 ?_
        dsimp only [c_dec]; nlinarith [hdsc_hi, hc_raw]
      have hamp_sum2 : |NormalCutFlowKernel3D.launchAmp pkg c F z i j qpos| +
          |NormalCutFlowKernel3D.launchAmp pkg c F z i j qneg| ≤
          2 * C_amp * rexp (-(c_dec / 2) * dscLaunch pkg c z y) *
            rexp (-F / (4 * xc c.rr c.d c.η z)) := by
        have h1 : |qpos.2.2| = s := by rw [hqpos_s, abs_of_pos hs_pos]
        have h2 : |qneg.2.2| = s := by rw [hqneg_s, abs_neg, abs_of_pos hs_pos]
        have hp := hamp_pos.2 (by rwa [hray_pos.2.1])
        have hn := hamp_neg.2 (by rwa [hray_neg.2.1])
        rw [h1] at hp; rw [h2] at hn
        have hC0 : 0 ≤ C_amp := by
          have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_s2 hC0)
          (Real.exp_pos _).le
        linarith
      calc LaunchKernelCoV3D.launchDens d (expAt pkg c z) (psiAt pkg c z) y *
            (|NormalCutFlowKernel3D.launchAmp pkg c F z i j qpos| +
              |NormalCutFlowKernel3D.launchAmp pkg c F z i j qneg|)
          ≤ (21 * (25 / 16 : ℝ) * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) /
              dscLaunch pkg c z y ^ 2) *
              (2 * C_amp * rexp (-(c_dec / 2) * dscLaunch pkg c z y) *
                rexp (-F / (4 * xc c.rr c.d c.η z))) := by
            have : 0 ≤ |NormalCutFlowKernel3D.launchAmp pkg c F z i j qpos| +
                |NormalCutFlowKernel3D.launchAmp pkg c F z i j qneg| := by positivity
            gcongr
        _ = A₀ * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
              rexp (-F / (4 * xc c.rr c.d c.η z)) *
              rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 := by
            dsimp only [A₀]; ring

end GlobalSchurAssembly

/-! ### Hook 1 Part E: `isSchurKernel_kernelTrue_cut`, `launchOp_congr_ae_of_eq_ae`, and `exists_goodNormal_and_global_decay` -/

section GlobalSchurOperator

variable {K : ChartClass}

/-- Additional `eta` cap ensuring `xc z ≤ min 1 (1 / (4 * rhoHi K * C_z0))` so Set 2 forces `s > 1`. -/
def etaGlobalSchur (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) : ℝ :=
  let C_z0 := 1 / (2 * K.rlo) + 2 * (pkg.M₂ + pkg.M₃)
  min (etaGlobalDecay D hDR pkg)
    (min (1 / (1 + K.l₂)) (1 / (4 * rhoHi K * C_z0 * (1 + K.l₂))))

lemma etaGlobalSchur_pos (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) : 0 < etaGlobalSchur D hDR pkg := by
  unfold etaGlobalSchur
  have h1 := etaGlobalDecay_pos D hDR pkg
  have hl := K.l₂_pos
  have hr := K.rlo_pos
  have hρ := rhoHi_pos K
  have hM₂ := pkg.hM₂; have hM₃ := pkg.hM₃
  exact lt_min h1 (lt_min (by positivity) (by positivity))

open Classical in
/-- Cut kernel on `c.ch.measureF 0` with `dscLaunch` threshold `s₀ ≥ 0`:
`kernelTrueCut pkg c F s₀ i j (z, y) = ((kernelTrue z y i j * xc y ^ 4 : ℝ) : ℂ)` on
`z ∈ region ∧ y ∈ region ∧ s₀ ≤ dscLaunch z y`, else `0`. -/
def kernelTrueCut (pkg : CapExpPkg K) (c : ChartAt K) (F s₀ : ℝ) (i j : Fin 6)
    (p : E3 × E3) : ℂ :=
  if p.1 ∈ c.ch.region ∧ p.2 ∈ c.ch.region ∧ s₀ ≤ dscLaunch pkg c p.1 p.2 then
    ((kernelTrue pkg c F p.1 p.2 i j * xc c.rr c.d c.η p.2 ^ 4 : ℝ) : ℂ)
  else 0

open Classical in
/-- Nonnegative absolute-value cut kernel on `c.ch.measureF 0` with `dscLaunch` threshold `s₀ ≥ 0`. -/
def kernelTrueAbsCut (pkg : CapExpPkg K) (c : ChartAt K) (F s₀ : ℝ) (i j : Fin 6)
    (p : E3 × E3) : ℂ :=
  if p.1 ∈ c.ch.region ∧ p.2 ∈ c.ch.region ∧ s₀ ≤ dscLaunch pkg c p.1 p.2 then
    ((kernelTrueAbs pkg c F p.1 p.2 i j * xc c.rr c.d c.η p.2 ^ 4 : ℝ) : ℂ)
  else 0

/-- Absolute value of `kernelTrue` is bounded by `kernelTrueAbs`. -/
lemma abs_kernelTrue_le_kernelTrueAbs (pkg : CapExpPkg K) (c : ChartAt K) (F : ℝ)
    (z y : E3) (i j : Fin 6) :
    |kernelTrue pkg c F z y i j| ≤ kernelTrueAbs pkg c F z y i j := by
  unfold kernelTrue kernelTrueAbs LaunchKernelCoV3D.launchKernel
  by_cases hy : y ∈ c.ch.region
  · rw [Set.indicator_of_mem hy, one_mul, one_mul, abs_mul]
    have hd : 0 ≤ LaunchKernelCoV3D.launchDens (scale c.rr c.d c.η z) (expAt pkg c z)
        (psiAt pkg c z) y := by
      unfold LaunchKernelCoV3D.launchDens; positivity
    rw [abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hd
  · simp [Set.indicator_of_notMem hy]

/-- `c.ch.dens 0 y = Real.toNNReal (xc y ^ (-4 : ℝ))` on `c.ch.region` and `0` outside;
hence `xc y ^ 4 * (c.ch.dens 0 y : ℝ) = 1` on `c.ch.region`. -/
lemma xc_pow_four_mul_dens_zero {c : ChartAt K} {y : E3} (hy : y ∈ c.ch.region) :
    xc c.rr c.d c.η y ^ 4 * (c.ch.dens 0 y : ℝ) = 1 := by
  have hx : 0 < xc c.rr c.d c.η y := hy.1
  have hw : c.ch.weight 0 y = (xc c.rr c.d c.η y ^ 4)⁻¹ := by
    unfold ScatChart.weight
    change xc c.rr c.d c.η y ^ (2 * (0 : ℝ) - 4) = _
    rw [mul_zero, zero_sub, Real.rpow_neg hx.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  unfold ScatChart.dens
  rw [Set.indicator_of_mem hy, hw, Real.coe_toNNReal _ (by positivity)]
  field_simp [hx.ne']

/-- Joint measurability of `kernelTrueCut` on `E3 × E3`. -/
lemma measurable_kernelTrueCut (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) {c : ChartAt K} (hη : c.η ≤ etaGlobalDecay D hDR pkg) (F s₀ : ℝ)
    (i j : Fin 6) :
    Measurable (kernelTrueCut pkg c F s₀ i j) ∧ Measurable (kernelTrueAbsCut pkg c F s₀ i j) := by
  set U : Set (E3 × E3) := c.ch.region ×ˢ c.ch.region
  have hreg_open : IsOpen c.ch.region :=
    (isOpen_lt continuous_const (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous).inter
      (isOpen_lt (PolarCapScatChart3D.contDiff_Ψ (n := 0)).continuous.norm continuous_const)
  have hU_open : IsOpen U := hreg_open.prod hreg_open
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hηKB : c.η ≤ min (etaKernel D hDR pkg) (etaBend D) := hη.trans (min_le_left _ _)
  have hη_pkg : c.η ≤ pkg.η₁ :=
    (hηKB.trans (min_le_left _ _)).trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  set κ_min := famMD D; set ρ_hi := rhoHi K; set M₂ := pkg.M₂; set M₃ := pkg.M₃
  set C_err := 12 * M₂ * (1 + M₂ + M₃) * (1 + ρ_hi) + 4 * M₃ * ρ_hi + 32 * M₂ + 1
  set ρ_diam := min (min (1 / 2) (pkg.ρψ / 6))
    (min (min (NormalCutFlowKernel3D.safeExpRad pkg / 4) (1 / (4 * (M₂ + M₃ + 1))))
      (min (κ_min / (40 * C_err)) (2 / (303 * (√κ_min + 1)))))
  have hρd_pos : 0 < ρ_diam := by
    have := famMD_pos D; have := rhoHi_pos K; have := pkg.hρψ; have := pkg.hM₂; have := pkg.hM₃
    have := NormalCutFlowKernel3D.safeExpRad_pos pkg
    exact lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  have hηD : c.η ≤ NormalCutFlowKernel3D.etaDiam K ρ_diam :=
    hη.trans ((min_le_right _ _).trans (min_le_left _ _))
  set g := pullMetric c.O c.rr c.d c.η c.G
  set ψ := ChartLaunchPsi3D.launchPsi g
    (pkg.φ (ChartLaunchPsiCap3D.capParam c.O c.rr c.d c.η)) pkg.ε₁
  have hψ_cont : ContinuousOn ψ U := by
    intro p hp
    have hp1 : ‖p.1‖ ≤ 1 :=
      (NormalCutFlowKernel3D.norm_le_half_of_etaDiam hρd_pos hηD hp.1).trans (by
        have : ρ_diam ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith)
    have hp2 : ‖p.2 - p.1‖ ≤ pkg.ρψ :=
      (NormalCutFlowKernel3D.cap_diam_small hρd_pos hηD hp.1 hp.2).trans (by
        have : ρ_diam ≤ pkg.ρψ / 6 := (min_le_left _ _).trans (min_le_right _ _)
        linarith [pkg.hρψ])
    exact ((pkg.hball c hη_pkg p.1 p.2 hp1 hp2).1.continuousAt).continuousWithinAt
  have hpsi_eq_U : ∀ p ∈ U, psiAt pkg c p.1 p.2 = ψ p := fun p hp => by
    have hp2 : ‖p.2 - p.1‖ < pkg.ρψ :=
      (NormalCutFlowKernel3D.cap_diam_small hρd_pos hηD hp.1 hp.2).trans_lt (by
        have : ρ_diam ≤ pkg.ρψ / 6 := (min_le_left _ _).trans (min_le_right _ _)
        linarith [pkg.hρψ])
    simp [psiAt, Metric.mem_ball, dist_eq_norm, hp2, ψ]
  -- Helper: any function equal on `U` to a `Measurable` function `H` is measurable when gated by `U`
  have hψ_U : Measurable fun p : E3 × E3 => if p ∈ U then psiAt pkg c p.1 p.2 else 0 := by
    have hcont : ContinuousOn (fun p : E3 × E3 => psiAt pkg c p.1 p.2) U :=
      hψ_cont.congr fun p hp => hpsi_eq_U p hp
    exact ContinuousOn.measurable_piecewise hcont continuous_const.continuousOn hU_meas
  have hsc_m : Measurable fun z : E3 => scale c.rr c.d c.η z := by
    refine measurable_pi_lambda _ fun idx => ?_
    unfold scale
    split_ifs
    · exact ((PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.pow 2 |>.div
        (PolarCapScatChart3D.contDiff_ρc (n := 0)).continuous fun w =>
          (PolarCapScatChart3D.ρc_pos c.s₀_pos w).ne').measurable
    · exact (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.measurable
  have hdinv_m : Measurable fun p : E3 × E3 =>
      KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
        (if p ∈ U then psiAt pkg c p.1 p.2 else 0) := by
    refine Measurable.eval ?_ |> fun _ => ?_
    · exact measurable_const
    · have hcomp : ∀ idx : Fin 3, Measurable fun p : E3 × E3 =>
          (scale c.rr c.d c.η p.1 idx)⁻¹ * (if p ∈ U then psiAt pkg c p.1 p.2 else 0) idx :=
        fun idx => ((measurable_pi_apply idx).comp (hsc_m.comp measurable_fst)).inv.mul
          ((EuclideanSpace.proj idx).continuous.measurable.comp hψ_U)
      exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp (measurable_pi_lambda _ hcomp)
  have hdsc_U : Measurable fun p : E3 × E3 => if p ∈ U then dscLaunch pkg c p.1 p.2 else 0 := by
    have hcont_on : ∀ p ∈ U, dscLaunch pkg c p.1 p.2 =
        |(KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
          (if p ∈ U then psiAt pkg c p.1 p.2 else 0)) 0| +
        √((KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
            (if p ∈ U then psiAt pkg c p.1 p.2 else 0)) 1 ^ 2 +
          (KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
            (if p ∈ U then psiAt pkg c p.1 p.2 else 0)) 2 ^ 2) := fun p hp => by
      simp [dscLaunch, hp, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
    have hmr : Measurable fun p : E3 × E3 =>
        |(KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
          (if p ∈ U then psiAt pkg c p.1 p.2 else 0)) 0| +
        √((KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
            (if p ∈ U then psiAt pkg c p.1 p.2 else 0)) 1 ^ 2 +
          (KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
            (if p ∈ U then psiAt pkg c p.1 p.2 else 0)) 2 ^ 2) := by
      have hm0 := (EuclideanSpace.proj (0 : Fin 3)).continuous.measurable.comp hdinv_m
      have hm1 := (EuclideanSpace.proj (1 : Fin 3)).continuous.measurable.comp hdinv_m
      have hm2 := (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable.comp hdinv_m
      exact hm0.abs.add (((hm1.pow_const 2).add (hm2.pow_const 2)).sqrt)
    have hpiece := Measurable.ite hU_meas hmr measurable_const
    refine hpiece.congr (fun p => ?_)
    by_cases hp : p ∈ U
    · simp only [hp, ite_true]; exact (hcont_on p hp).symm
    · simp [hp]
  -- Continuity of `(p.1, p.2) ↦ fderiv ℝ (expAt pkg c p.1) (psiAt pkg c p.1 p.2)` on `U`
  obtain ⟨C, S, hF⟩ := pkg.hFam c hη_pkg
  have hG4 : ContDiffOn ℝ 4 g univ := by
    have h1 := (ChartLaunchPsiCap3D.contDiff_capMetric (c.metric_eq.symm ▸ K.G_smooth)).comp
      (contDiff_const (c := ChartLaunchPsiCap3D.capParam c.O c.rr c.d c.η) |>.prodMk contDiff_id)
    have h2 : (fun x => ChartLaunchPsiCap3D.capMetric c.G
        (ChartLaunchPsiCap3D.capParam c.O c.rr c.d c.η, x)) = g :=
      ChartLaunchPsiCap3D.slice_capMetric c.G c.O c.rr c.d c.η
    rw [h2] at h1; exact h1.contDiffOn
  have hexpG_fd_cont : ContinuousOn (fun p : E3 × E3 =>
      ContinuousLinearMap.id ℝ E3 +
        (fderiv ℝ (ChartLaunchPsi3D.expG g
          (pkg.φ (ChartLaunchPsiCap3D.capParam c.O c.rr c.d c.η))) (p.1, ψ p)).comp
          (ContinuousLinearMap.inr ℝ E3 E3)) U := by
    have hcd3 := ChartLaunchPsi3D.contDiffOn_expG_three hF hG4
    have hfd_cont : ContinuousOn (fderiv ℝ (ChartLaunchPsi3D.expG g
        (pkg.φ (ChartLaunchPsiCap3D.capParam c.O c.rr c.d c.η))))
        (ChartLaunchPsi3D.launchP 1 pkg.ε) :=
      hcd3.continuousOn_fderiv_of_isOpen (ChartLaunchPsi3D.isOpen_launchP 1 pkg.ε) (by norm_num)
    have hmap : MapsTo (fun p : E3 × E3 => (p.1, ψ p)) U (ChartLaunchPsi3D.launchP 1 pkg.ε) := by
      intro p hp
      have hp1 : ‖p.1‖ ≤ 1 :=
        (NormalCutFlowKernel3D.norm_le_half_of_etaDiam hρd_pos hηD hp.1).trans (by
          have : ρ_diam ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith)
      have hp2 : ‖p.2 - p.1‖ ≤ pkg.ρψ :=
        (NormalCutFlowKernel3D.cap_diam_small hρd_pos hηD hp.1 hp.2).trans (by
          have : ρ_diam ≤ pkg.ρψ / 6 := (min_le_left _ _).trans (min_le_right _ _)
          linarith [pkg.hρψ])
      have hlt : ‖ψ p‖ < pkg.ε₁ := (pkg.hball c hη_pkg p.1 p.2 hp1 hp2).2.2.2.1
      exact ⟨by linarith, by linarith [pkg.hε₁_le, pkg.hε₁]⟩
    have hcomp_c : ContinuousOn (fun p : E3 × E3 =>
        fderiv ℝ (ChartLaunchPsi3D.expG g
          (pkg.φ (ChartLaunchPsiCap3D.capParam c.O c.rr c.d c.η))) (p.1, ψ p)) U :=
      hfd_cont.comp (continuousOn_fst.prodMk hψ_cont) hmap
    exact continuousOn_const.add (((ContinuousLinearMap.compL ℝ E3 (E3 × E3) E3).flip
      (ContinuousLinearMap.inr ℝ E3 E3)).continuous.comp_continuousOn hcomp_c)
  have hexp_fd_eq_U : ∀ p ∈ U, fderiv ℝ (expAt pkg c p.1) (psiAt pkg c p.1 p.2) =
      ContinuousLinearMap.id ℝ E3 +
        (fderiv ℝ (ChartLaunchPsi3D.expG g
          (pkg.φ (ChartLaunchPsiCap3D.capParam c.O c.rr c.d c.η))) (p.1, ψ p)).comp
          (ContinuousLinearMap.inr ℝ E3 E3) := by
    intro p hp
    have hp1 : ‖p.1‖ ≤ 1 :=
      (NormalCutFlowKernel3D.norm_le_half_of_etaDiam hρd_pos hηD hp.1).trans (by
        have : ρ_diam ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith)
    have hp2 : ‖p.2 - p.1‖ ≤ pkg.ρψ :=
      (NormalCutFlowKernel3D.cap_diam_small hρd_pos hηD hp.1 hp.2).trans (by
        have : ρ_diam ≤ pkg.ρψ / 6 := (min_le_left _ _).trans (min_le_right _ _)
        linarith [pkg.hρψ])
    have hlt : ‖ψ p‖ < pkg.ε₁ := (pkg.hball c hη_pkg p.1 p.2 hp1 hp2).2.2.2.1
    rw [hpsi_eq_U p hp]
    have hP : (p.1, ψ p) ∈ ChartLaunchPsi3D.launchP 1 pkg.ε :=
      ⟨by linarith, by linarith [pkg.hε₁_le, pkg.hε₁]⟩
    have hcdG : ContDiffAt ℝ 3 (ChartLaunchPsi3D.expG g
        (pkg.φ (ChartLaunchPsiCap3D.capParam c.O c.rr c.d c.η))) (p.1, ψ p) :=
      (ChartLaunchPsi3D.contDiffOn_expG_three hF hG4).contDiffAt
        ((ChartLaunchPsi3D.isOpen_launchP 1 pkg.ε).mem_nhds hP)
    have hdG : HasFDerivAt (fun u => ChartLaunchPsi3D.expG g
        (pkg.φ (ChartLaunchPsiCap3D.capParam c.O c.rr c.d c.η)) (p.1, u))
        ((fderiv ℝ (ChartLaunchPsi3D.expG g
          (pkg.φ (ChartLaunchPsiCap3D.capParam c.O c.rr c.d c.η))) (p.1, ψ p)).comp
          (ContinuousLinearMap.inr ℝ E3 E3)) (ψ p) :=
      (hcdG.differentiableAt (by norm_num)).hasFDerivAt.comp (ψ p)
        ((hasFDerivAt_const p.1 (ψ p)).prodMk (hasFDerivAt_id (ψ p)))
    have hev : expAt pkg c p.1 =ᶠ[𝓝 (ψ p)] fun u => (p.1 + u) +
        ChartLaunchPsi3D.expG g (pkg.φ (ChartLaunchPsiCap3D.capParam c.O c.rr c.d c.η)) (p.1, u) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hlt)] with u hu
      exact NormalCutFlowKernel3D.expAt_eq_expMap pkg c p.1 hu
    have hlin : HasFDerivAt (fun u : E3 => p.1 + u) (ContinuousLinearMap.id ℝ E3) (ψ p) := by
      simpa using (hasFDerivAt_const p.1 (ψ p)).add (hasFDerivAt_id (ψ p))
    exact ((hlin.add hdG).congr_of_eventuallyEq hev).fderiv
  have hfd_U : Measurable fun p : E3 × E3 =>
      if p ∈ U then fderiv ℝ (expAt pkg c p.1) (psiAt pkg c p.1 p.2) else 0 :=
    ContinuousOn.measurable_piecewise (hexpG_fd_cont.congr fun p hp => hexp_fd_eq_U p hp)
      continuous_const.continuousOn hU_meas
  have hdet_U : Measurable fun p : E3 × E3 =>
      |((if p ∈ U then fderiv ℝ (expAt pkg c p.1) (psiAt pkg c p.1 p.2) else 0 :
        E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3).det| :=
    ((NormalKernelChainRule3D.contDiff_det (n := 0)).continuous.abs.measurable).comp hfd_U
  -- On `U`, `expAt z (q.2.2 • W) = y` for BOTH sheets (`qpos` and `qneg`) when `cylS v ≠ 0`,
  -- so `launchDens` and both sheet `launchAmp` values are explicit measurable compositions of
  -- `p`, `hdinv_m`, `hfd_U`, `hsc_m`!
  have hcyl_pos_m : Measurable fun p : E3 × E3 =>
      LaunchKernelCoV3D.cylInv (KernelToBox3D.diagLin
        (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
        (if p ∈ U then psiAt pkg c p.1 p.2 else 0)) :=
    LaunchKernelCoV3D.measurable_cylInv.comp hdinv_m
  have hcyl_neg_m : Measurable fun p : E3 × E3 =>
      LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.cylInv (-(KernelToBox3D.diagLin
        (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
        (if p ∈ U then psiAt pkg c p.1 p.2 else 0)))) :=
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.neg)).comp
      (LaunchKernelCoV3D.measurable_cylInv.comp hdinv_m.neg)
  have hsheet_m : ∀ (qmap : E3 × E3 → ℝ × ℝ × ℝ), Measurable qmap →
      Measurable fun p : E3 × E3 =>
        let q := qmap p
        let W := KernelToBox3D.diagLin (scale c.rr c.d c.η p.1) (LaunchSphereCoV3D.lv q.2.1 q.1)
        let V := (if p ∈ U then fderiv ℝ (expAt pkg c p.1) (psiAt pkg c p.1 p.2) else 0) W
        let v := WithLp.toLp 2 fun idx => V idx / scale c.rr c.d c.η p.2 idx
        wtPsi K c F p.1 q.2.1 q.1 * rexp (F / c.ch.x p.2 - F / c.ch.x p.1) *
          ScatteringTensorFrozenKernel3D.kernelTensorVec q.2.1 (Real.cos q.1) (Real.sin q.1) i *
          ScatteringTensorFrozenKernel3D.kernelTensorVec (v 0) (v 1) (v 2) j := by
    intro qmap hqmap
    have hW_m : Measurable fun p : E3 × E3 =>
        KernelToBox3D.diagLin (scale c.rr c.d c.η p.1)
          (LaunchSphereCoV3D.lv (qmap p).2.1 (qmap p).1) := by
      have hlv : Measurable fun p : E3 × E3 => LaunchSphereCoV3D.lv (qmap p).2.1 (qmap p).1 :=
        LaunchSphereCoV3D.continuous_lv.measurable.comp
          ((measurable_snd.fst.comp hqmap).prodMk (measurable_fst.comp hqmap))
      refine (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp (measurable_pi_lambda _ fun idx => ?_)
      exact ((measurable_pi_apply idx).comp (hsc_m.comp measurable_fst)).mul
        ((EuclideanSpace.proj idx).continuous.measurable.comp hlv)
    have hV_m : Measurable fun p : E3 × E3 =>
        (if p ∈ U then fderiv ℝ (expAt pkg c p.1) (psiAt pkg c p.1 p.2) else 0)
          (KernelToBox3D.diagLin (scale c.rr c.d c.η p.1)
            (LaunchSphereCoV3D.lv (qmap p).2.1 (qmap p).1)) :=
      (isBoundedBilinearMap_apply.continuous.measurable).comp (hfd_U.prodMk hW_m)
    have hv_m : Measurable fun p : E3 × E3 => WithLp.toLp 2 fun idx =>
        ((if p ∈ U then fderiv ℝ (expAt pkg c p.1) (psiAt pkg c p.1 p.2) else 0)
          (KernelToBox3D.diagLin (scale c.rr c.d c.η p.1)
            (LaunchSphereCoV3D.lv (qmap p).2.1 (qmap p).1))) idx /
        scale c.rr c.d c.η p.2 idx :=
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp (measurable_pi_lambda _ fun idx =>
        ((EuclideanSpace.proj idx).continuous.measurable.comp hV_m).div
          ((measurable_pi_apply idx).comp (hsc_m.comp measurable_snd)))
    have hwt_m : Measurable fun p : E3 × E3 => wtPsi K c F p.1 (qmap p).2.1 (qmap p).1 := by
      unfold wtPsi NormalOpPsiCut3D.psiCutWeight KernelToBox3D.ownBendWeightCut
        KernelToBox3D.ownBendWeight KernelToBox3D.launchMoment ownBendAt bendForm
      have hchr_c : ∀ m a b : Fin 3, Continuous fun w : E3 =>
          PolarCapScatChart3D.chr g w m a b := fun m a b =>
        (PolarCapScatChart3D.contDiff_chr (n := 0) (by
          have := hG4.contDiff_iff_univ.2 hG4; exact this)
          (fun w x y => c.metric_eq ▸ K.G_metric.symm _ _ _)
          (fun w => ChartLaunchPsi3D.isCoercive_of_pos fun a ha =>
            PolarCapScatChart3D.pullMetric_pos c.s₀_pos
              (fun x => c.metric_eq ▸ K.G_metric.coercive x) w a ha) m a b).continuous
      have hκ_m : Measurable fun p : E3 × E3 => ownBendAt c p.1 (qmap p).1 := by
        unfold ownBendAt bendForm a1C a2C bC
        have hρ_m : Measurable fun p : E3 × E3 => ρc c.rr c.d c.η p.1 :=
          (PolarCapScatChart3D.contDiff_ρc (n := 0)).continuous.measurable.comp measurable_fst
        have hc11 : Measurable fun p : E3 × E3 => PolarCapScatChart3D.chr g p.1 0 1 1 :=
          (hchr_c 0 1 1).measurable.comp measurable_fst
        have hc22 : Measurable fun p : E3 × E3 => PolarCapScatChart3D.chr g p.1 0 2 2 :=
          (hchr_c 0 2 2).measurable.comp measurable_fst
        have hc12 : Measurable fun p : E3 × E3 => PolarCapScatChart3D.chr g p.1 0 1 2 :=
          (hchr_c 0 1 2).measurable.comp measurable_fst
        have hcos : Measurable fun p : E3 × E3 => Real.cos (qmap p).1 :=
          Real.continuous_cos.measurable.comp (measurable_fst.comp hqmap)
        have hsin : Measurable fun p : E3 × E3 => Real.sin (qmap p).1 :=
          Real.continuous_sin.measurable.comp (measurable_fst.comp hqmap)
        fun_prop
      have hmom_m : Measurable fun κ : ℝ =>
          ScatCutKernelFourier3D.chiMoment F (ScatCutKernelFourier3D.chiScaleRadius F)
            (ScatCutKernelFourier3D.chiScale F) κ := by
        unfold ScatCutKernelFourier3D.chiMoment
        have hcont : ContinuousOn (fun κ : ℝ => ∫ lam in
            (-ScatCutKernelFourier3D.chiScaleRadius F)..(ScatCutKernelFourier3D.chiScaleRadius F),
            ScatCutKernelFourier3D.chiScale F lam ^ 2 * rexp (F * lam ^ 2 / (2 * κ)))
            ({0}ᶜ : Set ℝ) := by
          intro κ hκ
          have hκne : κ ≠ 0 := hκ
          refine (intervalIntegral.continuousAt_of_dominated_interval
            (bound := fun _ => (ScatCutKernelFourier3D.chiScale F 0 ^ 2) *
              rexp (|F| * ScatCutKernelFourier3D.chiScaleRadius F ^ 2 / |κ|))
            (Filter.Eventually.of_forall fun k =>
              ((ScatCutKernelFourier3D.continuous_chiScale F).pow 2 |>.mul
                (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable)
            ?_ (intervalIntegrable_const)
            (Filter.Eventually.of_forall fun _ _ =>
              ((continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
                (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
                  (by positivity : 2 * κ ≠ 0))))))).continuousWithinAt
          filter_upwards [Metric.isOpen_ball.mem_nhds
            (Metric.mem_ball_self (half_pos (abs_pos.2 hκne)))] with k hk
          filter_upwards with lam hlam
          have hkne : |κ| / 2 ≤ |k| := by
            rw [Metric.mem_ball, Real.dist_eq] at hk
            have := abs_sub_abs_le_abs_sub κ k; rw [abs_sub_comm] at this; linarith
          have hk0 : 0 < |k| := lt_of_lt_of_le (half_pos (abs_pos.2 hκne)) hkne
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
          simp only [ScatCutKernelFourier3D.chiScale]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
          have hlam2 : lam ^ 2 ≤ ScatCutKernelFourier3D.chiScaleRadius F ^ 2 := by
            rw [Set.mem_uIoc] at hlam
            have habs : |lam| ≤ |ScatCutKernelFourier3D.chiScaleRadius F| := by
              rw [abs_of_nonneg (by unfold ScatCutKernelFourier3D.chiScaleRadius; positivity)]
              rcases hlam with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.2 ⟨by linarith, by linarith⟩
            rw [← sq_abs lam, ← sq_abs (ScatCutKernelFourier3D.chiScaleRadius F)]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          calc F * lam ^ 2 / (2 * k) ≤ |F * lam ^ 2 / (2 * k)| := le_abs_self _
            _ = |F| * lam ^ 2 / (2 * |k|) := by
                rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg lam), abs_of_pos two_pos]
            _ ≤ |F| * ScatCutKernelFourier3D.chiScaleRadius F ^ 2 / |κ| := by
                have hnum : |F| * lam ^ 2 ≤ |F| * ScatCutKernelFourier3D.chiScaleRadius F ^ 2 :=
                  mul_le_mul_of_nonneg_left hlam2 (abs_nonneg F)
                exact div_le_div₀ (by positivity) hnum (abs_pos.2 hκne) (by linarith)
        have hpiece := ContinuousOn.measurable_piecewise hcont continuous_const.continuousOn
          (measurableSet_singleton (0 : ℝ)).compl
        refine hpiece.congr fun κ => ?_
        by_cases h0 : κ = 0
        · subst h0; simp [ScatCutKernelFourier3D.chiScale]
        · simp [h0]
      have hl_m : Measurable fun p : E3 × E3 => (qmap p).2.1 := measurable_snd.fst.comp hqmap
      have hxc_m : Measurable fun p : E3 × E3 => xc c.rr c.d c.η p.1 :=
        (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.measurable.comp measurable_fst
      have hzeta_m : Measurable NormalCutFlowKernel3D.zetaCut :=
        (ScatCutKernelFourier3D.contDiff_psiCut (by norm_num)).continuous.measurable
      have hpsi_m : Measurable (psiCut cutEps) :=
        (ScatCutKernelFourier3D.contDiff_psiCut cutEps_pos).continuous.measurable
      refine (((((hmom_m.comp hκ_m).div (measurable_const.mul hκ_m)).mul
        (Real.continuous_exp.measurable.comp
          (((measurable_const.mul (hl_m.pow_const 2)).div
            (measurable_const.mul hκ_m)).neg))).mul
        (hzeta_m.comp ((hxc_m.mul (hl_m.pow_const 2)).div
          (measurable_const.mul hκ_m)))).mul ((hpsi_m.comp hl_m).pow_const 2))
    have hkt_m : ∀ (idx : Fin 6), Measurable fun v : E3 =>
        ScatteringTensorFrozenKernel3D.kernelTensorVec (v 0) (v 1) (v 2) idx := fun idx => by
      fin_cases idx <;> (unfold ScatteringTensorFrozenKernel3D.kernelTensorVec; dsimp only; fun_prop)
    have hki_m : Measurable fun p : E3 × E3 =>
        ScatteringTensorFrozenKernel3D.kernelTensorVec (qmap p).2.1
          (Real.cos (qmap p).1) (Real.sin (qmap p).1) i := by
      have h1 : Measurable fun p : E3 × E3 => (qmap p).2.1 := measurable_snd.fst.comp hqmap
      have h2 : Measurable fun p : E3 × E3 => Real.cos (qmap p).1 :=
        Real.continuous_cos.measurable.comp (measurable_fst.comp hqmap)
      have h3 : Measurable fun p : E3 × E3 => Real.sin (qmap p).1 :=
        Real.continuous_sin.measurable.comp (measurable_fst.comp hqmap)
      fin_cases i <;> (unfold ScatteringTensorFrozenKernel3D.kernelTensorVec; dsimp only; fun_prop)
    have hexp_m : Measurable fun p : E3 × E3 => rexp (F / c.ch.x p.2 - F / c.ch.x p.1) := by
      have hxc1 : Measurable fun p : E3 × E3 => c.ch.x p.1 :=
        (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.measurable.comp measurable_fst
      have hxc2 : Measurable fun p : E3 × E3 => c.ch.x p.2 :=
        (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.measurable.comp measurable_snd
      exact Real.continuous_exp.measurable.comp
        ((measurable_const.div hxc2).sub (measurable_const.div hxc1))
    exact ((hwt_m.mul hexp_m).mul hki_m).mul ((hkt_m j).comp hv_m)
  have hdens_m : Measurable fun p : E3 × E3 =>
      (LaunchKernelCoV3D.cylS (KernelToBox3D.diagLin
        (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
        (if p ∈ U then psiAt pkg c p.1 p.2 else 0)) ^ 2 *
        |scale c.rr c.d c.η p.1 0 * scale c.rr c.d c.η p.1 1 * scale c.rr c.d c.η p.1 2| *
        |((if p ∈ U then fderiv ℝ (expAt pkg c p.1) (psiAt pkg c p.1 p.2) else 0 :
          E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3).det|)⁻¹ := by
    have hs_m : Measurable fun p : E3 × E3 => LaunchKernelCoV3D.cylS (KernelToBox3D.diagLin
        (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
        (if p ∈ U then psiAt pkg c p.1 p.2 else 0)) := by
      have h1 := (EuclideanSpace.proj (1 : Fin 3)).continuous.measurable.comp hdinv_m
      have h2 := (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable.comp hdinv_m
      exact ((h1.pow_const 2).add (h2.pow_const 2)).sqrt
    have hdp_m : Measurable fun p : E3 × E3 =>
        |scale c.rr c.d c.η p.1 0 * scale c.rr c.d c.η p.1 1 * scale c.rr c.d c.η p.1 2| :=
      ((((measurable_pi_apply (0 : Fin 3)).comp (hsc_m.comp measurable_fst)).mul
        ((measurable_pi_apply (1 : Fin 3)).comp (hsc_m.comp measurable_fst))).mul
        ((measurable_pi_apply (2 : Fin 3)).comp (hsc_m.comp measurable_fst))).abs
    exact (((hs_m.pow_const 2).mul hdp_m).mul hdet_U).inv
  -- Check agreement of `kernelTrueCut` and `kernelTrueAbsCut` pointwise!
  have hset_m : MeasurableSet {p : E3 × E3 | p ∈ U ∧ s₀ ≤ if p ∈ U then dscLaunch pkg c p.1 p.2 else 0} :=
    hU_meas.inter (measurableSet_le measurable_const hdsc_U)
  have hx4_m : Measurable fun p : E3 × E3 => xc c.rr c.d c.η p.2 ^ 4 :=
    ((PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.pow 4).measurable.comp measurable_snd
  have hcongr_common : ∀ (absMode : Bool),
      Measurable (fun p : E3 × E3 =>
        if p.1 ∈ c.ch.region ∧ p.2 ∈ c.ch.region ∧ s₀ ≤ dscLaunch pkg c p.1 p.2 then
          (((if absMode then kernelTrueAbs pkg c F p.1 p.2 i j
             else kernelTrue pkg c F p.1 p.2 i j) * xc c.rr c.d c.η p.2 ^ 4 : ℝ) : ℂ)
        else 0) := by
    intro absMode
    have hp_m := hsheet_m _ hcyl_pos_m
    have hn_m := hsheet_m _ hcyl_neg_m
    cases absMode
    · refine (Measurable.ite hset_m (Complex.continuous_ofReal.measurable.comp
        ((hdens_m.mul (hp_m.add hn_m)).mul hx4_m)) measurable_const).congr fun p => ?_
      by_cases hp : p ∈ U
      · by_cases hs : s₀ ≤ dscLaunch pkg c p.1 p.2
        · have hcond1 : p ∈ U ∧ s₀ ≤ if p ∈ U then dscLaunch pkg c p.1 p.2 else 0 := by
            simpa [hp] using hs
          have hcond2 : p.1 ∈ c.ch.region ∧ p.2 ∈ c.ch.region ∧ s₀ ≤ dscLaunch pkg c p.1 p.2 :=
            ⟨hp.1, hp.2, hs⟩
          simp only [hcond1, hcond2, Bool.false_eq_true, ite_false, ite_true]
          congr 1; congr 1
          unfold kernelTrue LaunchKernelCoV3D.launchKernel LaunchKernelCoV3D.launchDens
          rw [Set.indicator_of_mem hp.2, one_mul]
          simp only [hp, ite_true]
          by_cases hc0 : LaunchKernelCoV3D.cylS (KernelToBox3D.diagLin
              (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1)) (psiAt pkg c p.1 p.2)) = 0
          · simp [hc0]
          · have hd_ne : ∀ idx : Fin 3, scale c.rr c.d c.η p.1 idx ≠ 0 := fun idx =>
              PolarCapScatChart3D.scale_ne_zero c.s₀_pos hp.1.1.ne' idx
            have hre : KernelToBox3D.diagLin (scale c.rr c.d c.η p.1)
                (KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
                  (psiAt pkg c p.1 p.2)) = psiAt pkg c p.1 p.2 := by
              ext idx; simp [KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv,
                mul_inv_cancel_left₀ (hd_ne idx)]
            have hp1 : ‖p.1‖ ≤ 1 :=
              (NormalCutFlowKernel3D.norm_le_half_of_etaDiam hρd_pos hηD hp.1).trans (by
                have : ρ_diam ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith)
            have hp2 : ‖p.2 - p.1‖ ≤ pkg.ρψ :=
              (NormalCutFlowKernel3D.cap_diam_small hρd_pos hηD hp.1 hp.2).trans (by
                have : ρ_diam ≤ pkg.ρψ / 6 := (min_le_left _ _).trans (min_le_right _ _)
                linarith [pkg.hρψ])
            have hexp_psi : expAt pkg c p.1 (psiAt pkg c p.1 p.2) = p.2 := by
              have hball := (pkg.hball c hη_pkg p.1 p.2 hp1 hp2).2.2.2.2
              have hlt := (pkg.hball c hη_pkg p.1 p.2 hp1 hp2).2.2.2.1
              rw [hpsi_eq_U p hp]
              exact (NormalCutFlowKernel3D.expAt_eq_expMap pkg c p.1
                (by simpa [Metric.mem_ball, dist_zero_right] using hlt)).trans hball
            set v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
              (psiAt pkg c p.1 p.2)
            have hpos_eq : (LaunchKernelCoV3D.cylInv v).2.2 •
                KernelToBox3D.diagLin (scale c.rr c.d c.η p.1)
                  (LaunchSphereCoV3D.lv (LaunchKernelCoV3D.cylInv v).2.1
                    (LaunchKernelCoV3D.cylInv v).1) = psiAt pkg c p.1 p.2 := by
              rw [← map_smul, cylS_smul_lv_cylInv hc0, hre]
            have hneg_eq : (LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.cylInv (-v))).2.2 •
                KernelToBox3D.diagLin (scale c.rr c.d c.η p.1)
                  (LaunchSphereCoV3D.lv (LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.cylInv (-v))).2.1
                    (LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.cylInv (-v))).1) =
                psiAt pkg c p.1 p.2 := by
              have hc0' : LaunchKernelCoV3D.cylS (-v) ≠ 0 := by rwa [LaunchKernelCoV3D.cylS_neg]
              rw [← map_smul]
              have h1 : (LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.cylInv (-v))).2.2 •
                  LaunchSphereCoV3D.lv (LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.cylInv (-v))).2.1
                    (LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.cylInv (-v))).1 = v := by
                simp only [LaunchKernelCoV3D.flipS, LaunchKernelCoV3D.cylInv, neg_smul]
                rw [cylS_smul_lv_cylInv hc0', neg_neg]
              rw [h1, hre]
            have hneg_v : KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
                (-psiAt pkg c p.1 p.2) = -v := by
              ext idx; simp [v, KernelToBox3D.diagLin_apply]
            congr 1
            simp only [NormalCutFlowKernel3D.launchAmp, NormalCutFlowKernel3D.expArrivalVel,
              LaunchKernelCoV3D.launchCoord, hneg_v, hpos_eq, hneg_eq, hexp_psi,
              Set.indicator_of_mem hp.2, one_mul]
        · have hcond1 : ¬ (p ∈ U ∧ s₀ ≤ if p ∈ U then dscLaunch pkg c p.1 p.2 else 0) := by
            simp [hp, hs]
          have hcond2 : ¬ (p.1 ∈ c.ch.region ∧ p.2 ∈ c.ch.region ∧ s₀ ≤ dscLaunch pkg c p.1 p.2) := by
            simp [hp.1, hp.2, hs]
          simp [hcond1, hcond2]
      · have hcond1 : ¬ (p ∈ U ∧ s₀ ≤ if p ∈ U then dscLaunch pkg c p.1 p.2 else 0) := fun h => hp h.1
        have hcond2 : ¬ (p.1 ∈ c.ch.region ∧ p.2 ∈ c.ch.region ∧ s₀ ≤ dscLaunch pkg c p.1 p.2) :=
          fun h => hp ⟨h.1, h.2.1⟩
        simp [hcond1, hcond2]
    · refine (Measurable.ite hset_m (Complex.continuous_ofReal.measurable.comp
        ((hdens_m.mul (hp_m.abs.add hn_m.abs)).mul hx4_m)) measurable_const).congr fun p => ?_
      by_cases hp : p ∈ U
      · by_cases hs : s₀ ≤ dscLaunch pkg c p.1 p.2
        · have hcond1 : p ∈ U ∧ s₀ ≤ if p ∈ U then dscLaunch pkg c p.1 p.2 else 0 := by
            simpa [hp] using hs
          have hcond2 : p.1 ∈ c.ch.region ∧ p.2 ∈ c.ch.region ∧ s₀ ≤ dscLaunch pkg c p.1 p.2 :=
            ⟨hp.1, hp.2, hs⟩
          simp only [hcond1, hcond2, ite_true]
          congr 1; congr 1
          unfold kernelTrueAbs LaunchKernelCoV3D.launchDens
          rw [Set.indicator_of_mem hp.2, one_mul]
          simp only [hp, ite_true]
          by_cases hc0 : LaunchKernelCoV3D.cylS (KernelToBox3D.diagLin
              (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1)) (psiAt pkg c p.1 p.2)) = 0
          · simp [hc0]
          · have hd_ne : ∀ idx : Fin 3, scale c.rr c.d c.η p.1 idx ≠ 0 := fun idx =>
              PolarCapScatChart3D.scale_ne_zero c.s₀_pos hp.1.1.ne' idx
            have hre : KernelToBox3D.diagLin (scale c.rr c.d c.η p.1)
                (KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
                  (psiAt pkg c p.1 p.2)) = psiAt pkg c p.1 p.2 := by
              ext idx; simp [KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv,
                mul_inv_cancel_left₀ (hd_ne idx)]
            have hp1 : ‖p.1‖ ≤ 1 :=
              (NormalCutFlowKernel3D.norm_le_half_of_etaDiam hρd_pos hηD hp.1).trans (by
                have : ρ_diam ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith)
            have hp2 : ‖p.2 - p.1‖ ≤ pkg.ρψ :=
              (NormalCutFlowKernel3D.cap_diam_small hρd_pos hηD hp.1 hp.2).trans (by
                have : ρ_diam ≤ pkg.ρψ / 6 := (min_le_left _ _).trans (min_le_right _ _)
                linarith [pkg.hρψ])
            have hexp_psi : expAt pkg c p.1 (psiAt pkg c p.1 p.2) = p.2 := by
              have hball := (pkg.hball c hη_pkg p.1 p.2 hp1 hp2).2.2.2.2
              have hlt := (pkg.hball c hη_pkg p.1 p.2 hp1 hp2).2.2.2.1
              rw [hpsi_eq_U p hp]
              exact (NormalCutFlowKernel3D.expAt_eq_expMap pkg c p.1
                (by simpa [Metric.mem_ball, dist_zero_right] using hlt)).trans hball
            set v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
              (psiAt pkg c p.1 p.2)
            have hpos_eq : (LaunchKernelCoV3D.cylInv v).2.2 •
                KernelToBox3D.diagLin (scale c.rr c.d c.η p.1)
                  (LaunchSphereCoV3D.lv (LaunchKernelCoV3D.cylInv v).2.1
                    (LaunchKernelCoV3D.cylInv v).1) = psiAt pkg c p.1 p.2 := by
              rw [← map_smul, cylS_smul_lv_cylInv hc0, hre]
            have hneg_eq : (LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.cylInv (-v))).2.2 •
                KernelToBox3D.diagLin (scale c.rr c.d c.η p.1)
                  (LaunchSphereCoV3D.lv (LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.cylInv (-v))).2.1
                    (LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.cylInv (-v))).1) =
                psiAt pkg c p.1 p.2 := by
              have hc0' : LaunchKernelCoV3D.cylS (-v) ≠ 0 := by rwa [LaunchKernelCoV3D.cylS_neg]
              rw [← map_smul]
              have h1 : (LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.cylInv (-v))).2.2 •
                  LaunchSphereCoV3D.lv (LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.cylInv (-v))).2.1
                    (LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.cylInv (-v))).1 = v := by
                simp only [LaunchKernelCoV3D.flipS, LaunchKernelCoV3D.cylInv, neg_smul]
                rw [cylS_smul_lv_cylInv hc0', neg_neg]
              rw [h1, hre]
            have hneg_v : KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
                (-psiAt pkg c p.1 p.2) = -v := by
              ext idx; simp [v, KernelToBox3D.diagLin_apply]
            congr 1
            simp only [NormalCutFlowKernel3D.launchAmp, NormalCutFlowKernel3D.expArrivalVel,
              LaunchKernelCoV3D.launchCoord, hneg_v, hpos_eq, hneg_eq, hexp_psi,
              Set.indicator_of_mem hp.2, one_mul]
        · have hcond1 : ¬ (p ∈ U ∧ s₀ ≤ if p ∈ U then dscLaunch pkg c p.1 p.2 else 0) := by
            simp [hp, hs]
          have hcond2 : ¬ (p.1 ∈ c.ch.region ∧ p.2 ∈ c.ch.region ∧ s₀ ≤ dscLaunch pkg c p.1 p.2) := by
            simp [hp.1, hp.2, hs]
          simp [hcond1, hcond2]
      · have hcond1 : ¬ (p ∈ U ∧ s₀ ≤ if p ∈ U then dscLaunch pkg c p.1 p.2 else 0) := fun h => hp h.1
        have hcond2 : ¬ (p.1 ∈ c.ch.region ∧ p.2 ∈ c.ch.region ∧ s₀ ≤ dscLaunch pkg c p.1 p.2) :=
          fun h => hp ⟨h.1, h.2.1⟩
        simp [hcond1, hcond2]
  exact ⟨hcongr_common false, hcongr_common true⟩

end GlobalSchurOperator

/-! ### Hook 1 Part F: Row & Column Schur Bounds, `launchOp_congr_ae`, and `exists_goodNormal_and_global_decay` -/

section GlobalSchurFinish

variable {K : ChartClass}

/-- Row & column `IsSchurKernel` bound for `kernelTrueAbsCut pkg c F s₀ i j` on `c.ch.measureF 0`. -/
lemma isSchurKernel_kernelTrueAbsCut (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) {F : ℝ} (hF : 1 ≤ F) :
    let κ_min := famMD D
    let c_raw := √(F * κ_min) / 2
    let c_dec := c_raw / 4
    ∃ C_S : ℝ, 0 < C_S ∧
      ∀ (c : ChartAt K), c.η ≤ etaGlobalSchur D hDR pkg →
        ∀ (s₀ : ℝ), 0 ≤ s₀ → ∀ (i j : Fin 6),
          BukhgeimCauchyTransform2D.IsSchurKernel (c.ch.measureF 0)
            (kernelTrueAbsCut pkg c F s₀ i j)
            (Real.toNNReal (C_S * rexp (-(c_dec / 2) * s₀))) := by
  intro κ_min c_raw c_dec
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF
  have hκ_pos : 0 < κ_min := famMD_pos D
  have hc_raw : 0 < c_raw := by positivity
  have hc_dec : 0 < c_dec := by positivity
  set C_v := 2 * rhoHi K * (1 / (2 * K.rlo) + 8 * pkg.M₂)
  set C_poly := 2 * (1 + 32 + 2 * C_v ^ 2) * (1 + (2 / (c_raw / 4)) ^ 2)
  set C_amp := (rexp (1 / (2 * κ_min)) / κ_min) * rexp 1 * 3 * C_poly
  set A₀ := 21 * (25 / 16 : ℝ) * (2 * C_amp)
  set C_z0 := 1 / (2 * K.rlo) + 2 * (pkg.M₂ + pkg.M₃)
  set C_row := 4 * π * C_amp * (4 / c_raw)
  set a_col := c_dec / 8
  have ha_col : 0 < a_col := by positivity
  set C_col1 := 256 * A₀ * rhoHi K * (32 * C_z0) * 64 *
    ((4 + 4 / a_col) ^ 2 + (4 / a_col) ^ 2)
  set C_col2 := 8 * A₀ * rhoHi K * (4 ^ 8 * (Nat.factorial 8 : ℝ))
  set C_S := max C_row (C_col1 + C_col2) + 1
  have hCS_pos : 0 < C_S := by
    have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃; positivity
  refine ⟨C_S, hCS_pos, fun c hη s₀ hs₀ i j => ?_⟩
  have hηD : c.η ≤ etaGlobalDecay D hDR pkg := hη.trans (min_le_left _ _)
  have hη1 : c.η ≤ 1 / (1 + K.l₂) := hη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηS2 : c.η ≤ 1 / (4 * rhoHi K * C_z0 * (1 + K.l₂)) :=
    hη.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hηKB : c.η ≤ min (etaKernel D hDR pkg) (etaBend D) := hηD.trans (min_le_left _ _)
  have hη_pkg : c.η ≤ pkg.η₁ :=
    (hηKB.trans (min_le_left _ _)).trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  set M₂ := pkg.M₂; set M₃ := pkg.M₃; set ρ_hi := rhoHi K
  set C_err := 12 * M₂ * (1 + M₂ + M₃) * (1 + ρ_hi) + 4 * M₃ * ρ_hi + 32 * M₂ + 1
  set ρ_diam := min (min (1 / 2) (pkg.ρψ / 6))
    (min (min (NormalCutFlowKernel3D.safeExpRad pkg / 4) (1 / (4 * (M₂ + M₃ + 1))))
      (min (κ_min / (40 * C_err)) (2 / (303 * (√κ_min + 1)))))
  have hρd_pos : 0 < ρ_diam := by
    have := pkg.hρψ; have := NormalCutFlowKernel3D.safeExpRad_pos pkg
    have := pkg.hM₂; have := pkg.hM₃; have := rhoHi_pos K
    exact lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  have hηDiam : c.η ≤ NormalCutFlowKernel3D.etaDiam K ρ_diam :=
    hηD.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨_, hreg, _⟩ := cap_chart_bounds D hDR pkg hηKB
  have hreg_open : IsOpen c.ch.region :=
    (isOpen_lt continuous_const (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous).inter
      (isOpen_lt (PolarCapScatChart3D.contDiff_Ψ (n := 0)).continuous.norm continuous_const)
  have hreg_meas : MeasurableSet c.ch.region := hreg_open.measurableSet
  have hmeas_k : Measurable (kernelTrueAbsCut pkg c F s₀ i j) :=
    (measurable_kernelTrueCut D hDR pkg hηD F s₀ i j).2
  have hdens_meas : Measurable fun w : E3 => (c.ch.dens 0 w : ℝ≥0∞) := by
    have hw : Measurable fun w : E3 => c.ch.weight 0 w := by
      unfold ScatChart.weight
      exact ((PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.measurable).pow_const _
    exact ENNReal.continuous_coe.measurable.comp
      (Real.continuous_toNNReal.measurable.comp (hw.indicator hreg_meas))
  refine ⟨hmeas_k.aestronglyMeasurable, ?_, ?_⟩
  · -- **ROW BOUND** via `LaunchKernelCoV3D.integral_twoSheet_eq_launchKernel`
    refine Filter.Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ c.ch.region
    · set d := scale c.rr c.d c.η z
      set ρ₂ := NormalCutFlowKernel3D.safeExpRad pkg / 2
      have hρ₂ : 0 < ρ₂ := half_pos (NormalCutFlowKernel3D.safeExpRad_pos pkg)
      have hz_half : ‖z‖ ≤ 1 / 2 :=
        (NormalCutFlowKernel3D.norm_le_half_of_etaDiam hρd_pos hηDiam hz).trans (by
          have : ρ_diam ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith)
      have hd_ne : ∀ idx : Fin 3, d idx ≠ 0 := fun idx =>
        PolarCapScatChart3D.scale_ne_zero c.s₀_pos hz.1.ne' idx
      -- `∫⁻ y, ‖k(z, y)‖ₑ ∂μ₀ = ∫⁻ y in region, ofReal (if s₀ ≤ dsc then |kernelTrue| else 0)`
      have hlhs_eq : ∫⁻ y, ‖kernelTrueAbsCut pkg c F s₀ i j (z, y)‖ₑ ∂c.ch.measureF 0 =
          ∫⁻ y in c.ch.region, ENNReal.ofReal
            (if s₀ ≤ dscLaunch pkg c z y then kernelTrueAbs pkg c F z y i j else 0) := by
        unfold ScatChart.measureF
        rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas
          (hmeas_k.comp (measurable_const.prodMk measurable_id)).enorm]
        rw [← lintegral_indicator hreg_meas]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ c.ch.region
        · rw [Set.indicator_of_mem hy]
          by_cases hs : s₀ ≤ dscLaunch pkg c z y
          · simp only [kernelTrueAbsCut, hz, hy, hs, and_self, ite_true]
            have hka_nn : 0 ≤ kernelTrueAbs pkg c F z y i j := (abs_nonneg _).trans (abs_kernelTrue_le_kernelTrueAbs pkg c F z y i j)
            rw [Complex.enorm_real, Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hka_nn,
              abs_of_pos (pow_pos hy.1 4), ← ENNReal.coe_ofNNReal, ← ENNReal.ofReal_eq_coe_nnreal,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h1 := xc_pow_four_mul_dens_zero hy
            calc (c.ch.dens 0 y : ℝ) * (kernelTrueAbs pkg c F z y i j * xc c.rr c.d c.η y ^ 4)
                = kernelTrueAbs pkg c F z y i j * (xc c.rr c.d c.η y ^ 4 * (c.ch.dens 0 y : ℝ)) := by
                  ring
              _ = kernelTrueAbs pkg c F z y i j := by rw [h1, mul_one]
          · simp [kernelTrueAbsCut, hz, hy, hs]
        · rw [Set.indicator_of_notMem hy]
          have h0 : c.ch.dens 0 y = 0 := by simp [ScatChart.dens, Set.indicator_of_notMem hy]
          simp [h0]
      rw [hlhs_eq]
      -- Define nonnegative amplitude `A q := if (4 / 5) * s₀ ≤ |q.2.2| then |launchAmp q| else 0`
      let A : ℝ × ℝ × ℝ → ℝ := fun q =>
        if (4 / 5 : ℝ) * s₀ ≤ |q.2.2| then |NormalCutFlowKernel3D.launchAmp pkg c F z i j q| else 0
      have hA_meas : Measurable A :=
        Measurable.ite (measurableSet_le measurable_const measurable_snd.snd.abs)
          (NormalCutFlowKernel3D.measurable_launchAmp pkg c hη_pkg F (by linarith) i j).abs
          measurable_const
      -- Bound `A q ≤ C_amp * rexp (-(c_dec / 2) * s₀) * rexp (-(c_raw / 4) * |q.2.2|)` on `|l| < 1/4`
      have hA_bd : ∀ q ∈ LaunchKernelCoV3D.nearDom d ρ₂,
          A q ≤ (if |q.2.1| < 1 / 4 then
            C_amp * rexp (-(c_dec / 2) * s₀) * rexp (-(c_raw / 4) * |q.2.2|) else 0) ∧
          A (LaunchKernelCoV3D.flipS q) ≤ (if |q.2.1| < 1 / 4 then
            C_amp * rexp (-(c_dec / 2) * s₀) * rexp (-(c_raw / 4) * |q.2.2|) else 0) := by
        intro q hq
        have hlt_ρ₂ : ‖q.2.2 • KernelToBox3D.diagLin d (LaunchSphereCoV3D.lv q.2.1 q.1)‖ < ρ₂ := by
          simpa [LaunchKernelCoV3D.nearDom, LaunchKernelCoV3D.launchPt, Metric.mem_ball,
            dist_zero_right, map_smul] using hq
        have hlt_safe : ‖q.2.2 • KernelToBox3D.diagLin d (LaunchSphereCoV3D.lv q.2.1 q.1)‖ <
            NormalCutFlowKernel3D.safeExpRad pkg :=
          hlt_ρ₂.trans (half_lt_self (NormalCutFlowKernel3D.safeExpRad_pos pkg))
        have hlt_safe_neg : ‖(-q.2.2) • KernelToBox3D.diagLin d (LaunchSphereCoV3D.lv q.2.1 q.1)‖ <
            NormalCutFlowKernel3D.safeExpRad pkg := by
          rwa [neg_smul, norm_neg]
        have hstep : ∀ (r : ℝ × ℝ × ℝ), r.2.1 = q.2.1 → |r.2.2| = |q.2.2| →
            ‖r.2.2 • KernelToBox3D.diagLin d (LaunchSphereCoV3D.lv r.2.1 r.1)‖ <
              NormalCutFlowKernel3D.safeExpRad pkg →
            A r ≤ (if |q.2.1| < 1 / 4 then
              C_amp * rexp (-(c_dec / 2) * s₀) * rexp (-(c_raw / 4) * |q.2.2|) else 0) := by
          intro r hr1 hr2 hr_safe
          by_cases hl : |q.2.1| < 1 / 4
          · rw [if_pos hl]
            dsimp only [A]
            split_ifs with hs45
            · have hdec := (launchAmp_abs_decay D hDR pkg hF hηD hz i j r hr_safe).1
              have hsplit : rexp (-(c_raw / 2) * |r.2.2|) =
                  rexp (-(c_raw / 4) * |r.2.2|) * rexp (-(c_raw / 4) * |r.2.2|) := by
                rw [← Real.exp_add]; congr 1; ring
              have hexp_s0 : rexp (-(c_raw / 4) * |r.2.2|) ≤ rexp (-(c_dec / 2) * s₀) := by
                refine Real.exp_le_exp.2 ?_
                dsimp only [c_dec]; nlinarith [hs45, hc_raw, hs₀]
              rw [hsplit, hr2] at hdec
              have hC0 : 0 ≤ C_amp := by
                have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity
              calc _ ≤ C_amp * (rexp (-(c_raw / 4) * |q.2.2|) * rexp (-(c_raw / 4) * |q.2.2|)) :=
                    hdec
                _ ≤ C_amp * (rexp (-(c_dec / 2) * s₀) * rexp (-(c_raw / 4) * |q.2.2|)) := by
                    rw [← hr2]; gcongr
                _ = C_amp * rexp (-(c_dec / 2) * s₀) * rexp (-(c_raw / 4) * |q.2.2|) := by ring
            · have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity
          · rw [if_neg hl]
            have hψ0 : psiCut cutEps r.2.1 = 0 :=
              psiCut_eq_zero cutEps_pos (by unfold cutEps; rw [hr1]; linarith [not_lt.1 hl])
            have ha0 : NormalCutFlowKernel3D.launchAmp pkg c F z i j r = 0 := by
              simp [NormalCutFlowKernel3D.launchAmp, wtPsi, NormalOpPsiCut3D.psiCutWeight, hψ0]
            simp [A, ha0]
        exact ⟨hstep q rfl rfl hlt_safe,
          hstep (LaunchKernelCoV3D.flipS q) rfl (abs_neg q.2.2) hlt_safe_neg⟩
      -- Integrability and bound of the launch-coordinate majorant on `launchVol`
      set M_maj : ℝ × ℝ × ℝ → ℝ := fun q =>
        if |q.2.1| < 1 / 4 then C_amp * rexp (-(c_dec / 2) * s₀) * rexp (-(c_raw / 4) * q.2.2)
        else 0
      have hmaj_int : Integrable M_maj LaunchKernelCoV3D.launchVol := by
        have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-π) π) :=
          integrableOn_const (by simp [Real.volume_Ioo])
        have h2 : Integrable (fun l : ℝ => if |l| < 1 / 4 then (1 : ℝ) else 0) := by
          have heq : (fun l : ℝ => if |l| < 1 / 4 then (1 : ℝ) else 0) =
              (Ioo (-1 / 4 : ℝ) (1 / 4)).indicator (fun _ => (1 : ℝ)) := by
            ext l; simp [Set.indicator, abs_lt]
          rw [heq]; exact (integrableOn_const (by simp [Real.volume_Ioo])).integrable_indicator
            measurableSet_Ioo
        have h3 : IntegrableOn (fun s : ℝ => C_amp * rexp (-(c_dec / 2) * s₀) *
            rexp (-(c_raw / 4) * s)) (Ioi 0) :=
          (integrableOn_exp_mul_Ioi (a := -(c_raw / 4)) (by linarith) 0).const_mul _ |>.congr_fun
            (fun s _ => by ring) measurableSet_Ioi
        have hprod := h1.integrable.mul_prod (h2.mul_prod h3.integrable)
        exact hprod.congr (Filter.Eventually.of_forall fun q => by
          dsimp only [M_maj]; split_ifs <;> ring)
      have hmaj_val : ∫ q, M_maj q ∂LaunchKernelCoV3D.launchVol =
          π * C_amp * (4 / c_raw) * rexp (-(c_dec / 2) * s₀) := by
        unfold LaunchKernelCoV3D.launchVol
        have hrew : (fun q : ℝ × ℝ × ℝ => M_maj q) =
            fun q => (1 : ℝ) * ((if |q.2.1| < 1 / 4 then (1 : ℝ) else 0) *
              (C_amp * rexp (-(c_dec / 2) * s₀) * rexp (-(c_raw / 4) * q.2.2))) := by
          ext q; dsimp only [M_maj]; split_ifs <;> ring
        rw [hrew, integral_prod_mul, integral_prod_mul]
        have hI1 : ∫ _ in Ioo (-π) π, (1 : ℝ) = 2 * π := by
          simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * π)]
          ring
        have hI2 : ∫ l : ℝ, (if |l| < 1 / 4 then (1 : ℝ) else 0) = 1 / 2 := by
          have heq : (fun l : ℝ => if |l| < 1 / 4 then (1 : ℝ) else 0) =
              (Ioo (-1 / 4 : ℝ) (1 / 4)).indicator (fun _ => (1 : ℝ)) := by
            ext l; simp [Set.indicator, abs_lt]
          rw [heq, integral_indicator measurableSet_Ioo]
          simp [Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4 - -1 / 4)]
          norm_num
        have hI3 : ∫ s in Ioi (0 : ℝ), C_amp * rexp (-(c_dec / 2) * s₀) *
            rexp (-(c_raw / 4) * s) = C_amp * rexp (-(c_dec / 2) * s₀) * (4 / c_raw) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (a := -(c_raw / 4)) (by linarith) 0]
          simp only [mul_zero, Real.exp_zero]; field_simp [hc_raw.ne']; ring
        rw [hI1, hI2, hI3]; ring
      have hpos_int : Integrable (fun q => A q • (1 : ℝ))
          (LaunchKernelCoV3D.launchVol.restrict (LaunchKernelCoV3D.nearDom d ρ₂)) := by
        refine hmaj_int.integrableOn.mono' ((hA_meas.smul measurable_const).aestronglyMeasurable) ?_
        have h1 := ae_restrict_mem (LaunchKernelCoV3D.measurableSet_nearDom d ρ₂)
        have h2 := ae_restrict_of_ae (s := LaunchKernelCoV3D.nearDom d ρ₂)
          LaunchKernelCoV3D.ae_launchVol
        filter_upwards [h1, h2] with q hq hqvol
        rw [smul_eq_mul, mul_one, Real.norm_eq_abs, abs_of_nonneg (by dsimp only [A]; split_ifs <;> positivity)]
        simpa [M_maj, abs_of_pos hqvol.2] using (hA_bd q hq).1
      have hneg_int : Integrable (fun q => A (LaunchKernelCoV3D.flipS q) • (1 : ℝ))
          (LaunchKernelCoV3D.launchVol.restrict (LaunchKernelCoV3D.nearDom d ρ₂)) := by
        refine hmaj_int.integrableOn.mono'
          (((hA_meas.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
            measurable_snd.snd.neg))).smul measurable_const).aestronglyMeasurable) ?_
        have h1 := ae_restrict_mem (LaunchKernelCoV3D.measurableSet_nearDom d ρ₂)
        have h2 := ae_restrict_of_ae (s := LaunchKernelCoV3D.nearDom d ρ₂)
          LaunchKernelCoV3D.ae_launchVol
        filter_upwards [h1, h2] with q hq hqvol
        rw [smul_eq_mul, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (by dsimp only [A]; split_ifs <;> positivity)]
        simpa [M_maj, abs_of_pos hqvol.2] using (hA_bd q hq).2
      have hcov := LaunchKernelCoV3D.integral_twoSheet_eq_launchKernel hd_ne
        (e := expAt pkg c z) (ψz := psiAt pkg c z) (ρ := ρ₂)
        (fun w hw => (NormalCutFlowKernel3D.expAt_diff_and_det pkg c hη_pkg (by linarith)
          (Metric.ball_subset_ball (by
            have : ρ₂ ≤ pkg.ε₁ := (half_le_self (NormalCutFlowKernel3D.safeExpRad_pos pkg).le).trans
              (min_le_left _ _); exact this) hw)).1)
        (fun w hw => (NormalCutFlowKernel3D.expAt_diff_and_det pkg c hη_pkg (by linarith)
          (Metric.ball_subset_ball (by
            have : ρ₂ ≤ pkg.ε₁ := (half_le_self (NormalCutFlowKernel3D.safeExpRad_pos pkg).le).trans
              (min_le_left _ _); exact this) hw)).2.2)
        (fun w hw => NormalCutFlowKernel3D.psiAt_expAt pkg c hη_pkg (by linarith)
          (Metric.ball_subset_ball (half_le_self (NormalCutFlowKernel3D.safeExpRad_pos pkg).le) hw))
        (NormalCutFlowKernel3D.measurable_psiAt pkg c hη_pkg (by linarith))
        hA_meas (stronglyMeasurable_const (c := (1 : ℝ))) hpos_int hneg_int
      -- `c.ch.region ⊆ expAt z '' ball 0 ρ₂`
      have hsub_img : c.ch.region ⊆ expAt pkg c z '' Metric.ball (0 : E3) ρ₂ := by
        intro y hy
        have hyz : ‖y - z‖ ≤ ρ_diam := NormalCutFlowKernel3D.cap_diam_small hρd_pos hηDiam hz hy
        have htay := psiAt_taylor_second_order pkg c hη_pkg (by linarith)
          (by have : ρ_diam ≤ pkg.ρψ / 6 := (min_le_left _ _).trans (min_le_right _ _)
              linarith [pkg.hρψ])
        have hsmall : ‖psiAt pkg c z y‖ < ρ₂ := by
          have h1 : ‖psiAt pkg c z y - (y - z)‖ ≤ (1 / 4) * ‖y - z‖ := by
            have hM : (M₂ / 2 + M₃ / 2 * ‖y - z‖) * ‖y - z‖ ≤ 1 / 4 := by
              have hρM : ρ_diam ≤ 1 / (4 * (M₂ + M₃ + 1)) :=
                (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
              have hρh : ρ_diam ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
              have hmul := (le_div_iff₀ (by have := pkg.hM₂; have := pkg.hM₃; positivity :
                (0 : ℝ) < 4 * (M₂ + M₃ + 1))).1 (hyz.trans hρM)
              have := pkg.hM₂; have := pkg.hM₃; nlinarith [norm_nonneg (y - z)]
            calc ‖psiAt pkg c z y - (y - z)‖ ≤ (M₂ / 2 + M₃ / 2 * ‖y - z‖) * ‖y - z‖ ^ 2 := htay.2.2.1
              _ = ((M₂ / 2 + M₃ / 2 * ‖y - z‖) * ‖y - z‖) * ‖y - z‖ := by ring
              _ ≤ (1 / 4) * ‖y - z‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg _)
          have htri : ‖psiAt pkg c z y‖ ≤ ‖psiAt pkg c z y - (y - z)‖ + ‖y - z‖ := by
            simpa [sub_add_cancel] using norm_add_le (psiAt pkg c z y - (y - z)) (y - z)
          have hρsafe : ρ_diam ≤ NormalCutFlowKernel3D.safeExpRad pkg / 4 :=
            (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
          have hs0 := NormalCutFlowKernel3D.safeExpRad_pos pkg
          dsimp only [ρ₂]; linarith
        refine ⟨psiAt pkg c z y, by simpa [Metric.mem_ball, dist_zero_right] using hsmall, ?_⟩
        have hball := (pkg.hball c hη_pkg z y (by linarith)
          (by have : ρ_diam ≤ pkg.ρψ / 6 := (min_le_left _ _).trans (min_le_right _ _)
              linarith [pkg.hρψ])).2.2.2.2
        have hlt_ε₁ : ‖psiAt pkg c z y‖ < pkg.ε₁ :=
          hsmall.trans_le ((half_le_self (NormalCutFlowKernel3D.safeExpRad_pos pkg).le).trans
            (min_le_left _ _))
        rw [htay.1] at hlt_ε₁ ⊢
        exact (NormalCutFlowKernel3D.expAt_eq_expMap pkg c z
          (by simpa [Metric.mem_ball, dist_zero_right] using hlt_ε₁)).trans hball
      -- Pointwise comparison on `c.ch.region`: `if s₀ ≤ dsc then |kernelTrue| else 0 ≤ launchKernel A`
      have hpt_row : ∀ y ∈ c.ch.region,
          (if s₀ ≤ dscLaunch pkg c z y then kernelTrueAbs pkg c F z y i j else 0) ≤
            LaunchKernelCoV3D.launchKernel d (expAt pkg c z) (psiAt pkg c z) A y := by
        intro y hy
        split_ifs with hs
        · by_cases h0 : kernelTrueAbs pkg c F z y i j = 0
          · have hk0 : kernelTrueAbs pkg c F z y i j = 0 := h0
            rw [hk0]; unfold LaunchKernelCoV3D.launchKernel LaunchKernelCoV3D.launchDens A
            have h1 : 0 ≤ (LaunchKernelCoV3D.cylS (KernelToBox3D.diagLin
                (LaunchKernelCoV3D.dinv d) (psiAt pkg c z y)) ^ 2 * |d 0 * d 1 * d 2| *
                |((fderiv ℝ (expAt pkg c z) (psiAt pkg c z y) : E3 →ₗ[ℝ] E3).det)|)⁻¹ := by
              positivity
            have h2 : 0 ≤ (if 4 / 5 * s₀ ≤ |(LaunchKernelCoV3D.launchCoord d (psiAt pkg c z) y).2.2|
                then |NormalCutFlowKernel3D.launchAmp pkg c F z i j
                  (LaunchKernelCoV3D.launchCoord d (psiAt pkg c z) y)| else 0) +
                (if 4 / 5 * s₀ ≤ |(LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.launchCoord d
                  (fun y' => -psiAt pkg c z y') y)).2.2|
                then |NormalCutFlowKernel3D.launchAmp pkg c F z i j
                  (LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.launchCoord d
                    (fun y' => -psiAt pkg c z y') y))| else 0) := by
              apply add_nonneg <;> split_ifs <;> positivity
            exact mul_nonneg h1 h2
          · by_cases hzy : z = y
            · subst hzy
              have hpsi0 : psiAt pkg c z z = 0 := by
                simp [psiAt, Metric.mem_ball_self pkg.hρψ, (pkg.hdiag c hη_pkg z (by linarith)).1]
              exact (h0 (by simp [kernelTrueAbs, LaunchKernelCoV3D.launchDens, hpsi0,
                KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.cylS])).elim
            · have hdec := (kernelTrueAbs_decay_all D hDR pkg hF hηD hz hy hzy i j).2.1 h0
              have hs_ge : (4 / 5 : ℝ) * s₀ ≤ LaunchKernelCoV3D.cylS
                  (KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv d) (psiAt pkg c z y)) := by
                linarith [hdec.2.2.1]
              have hs_nn : 0 ≤ LaunchKernelCoV3D.cylS
                  (KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv d) (psiAt pkg c z y)) :=
                Real.sqrt_nonneg _
              have hp_s : |(LaunchKernelCoV3D.launchCoord d (psiAt pkg c z) y).2.2| =
                  LaunchKernelCoV3D.cylS (KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv d)
                    (psiAt pkg c z y)) := abs_of_nonneg hs_nn
              have hn_s : |(LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.launchCoord d
                  (fun y' => -psiAt pkg c z y') y)).2.2| =
                  LaunchKernelCoV3D.cylS (KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv d)
                    (psiAt pkg c z y)) := by
                have hneg : KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv d) (-psiAt pkg c z y) =
                    -KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv d) (psiAt pkg c z y) := by
                  ext idx; simp [KernelToBox3D.diagLin_apply]
                simp [LaunchKernelCoV3D.flipS, LaunchKernelCoV3D.launchCoord,
                  LaunchKernelCoV3D.cylInv, hneg, LaunchKernelCoV3D.cylS_neg, abs_of_nonneg hs_nn]
              refine le_of_eq ?_
              unfold kernelTrueAbs LaunchKernelCoV3D.launchKernel A
              rw [Set.indicator_of_mem hy, one_mul, hp_s, hn_s, if_pos hs_ge, if_pos hs_ge]
        · unfold LaunchKernelCoV3D.launchKernel LaunchKernelCoV3D.launchDens A
          have h1 : 0 ≤ (LaunchKernelCoV3D.cylS (KernelToBox3D.diagLin
              (LaunchKernelCoV3D.dinv d) (psiAt pkg c z y)) ^ 2 * |d 0 * d 1 * d 2| *
              |((fderiv ℝ (expAt pkg c z) (psiAt pkg c z y) : E3 →ₗ[ℝ] E3).det)|)⁻¹ := by
            positivity
          have h2 : 0 ≤ (if 4 / 5 * s₀ ≤ |(LaunchKernelCoV3D.launchCoord d (psiAt pkg c z) y).2.2|
              then |NormalCutFlowKernel3D.launchAmp pkg c F z i j
                (LaunchKernelCoV3D.launchCoord d (psiAt pkg c z) y)| else 0) +
              (if 4 / 5 * s₀ ≤ |(LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.launchCoord d
                (fun y' => -psiAt pkg c z y') y)).2.2|
              then |NormalCutFlowKernel3D.launchAmp pkg c F z i j
                (LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.launchCoord d
                  (fun y' => -psiAt pkg c z y') y))| else 0) := by
            apply add_nonneg <;> split_ifs <;> positivity
          exact mul_nonneg h1 h2
      have hcov_int : IntegrableOn
          (fun y => LaunchKernelCoV3D.launchKernel d (expAt pkg c z) (psiAt pkg c z) A y)
          (expAt pkg c z '' Metric.ball (0 : E3) ρ₂) := by
        have := LaunchKernelCoV3D.integrable_launchKernel_of_twoSheet hd_ne
          (e := expAt pkg c z) (ψz := psiAt pkg c z) (ρ := ρ₂)
          (fun w hw => (NormalCutFlowKernel3D.expAt_diff_and_det pkg c hη_pkg (by linarith)
            (Metric.ball_subset_ball (by
              have : ρ₂ ≤ pkg.ε₁ := (half_le_self (NormalCutFlowKernel3D.safeExpRad_pos pkg).le).trans
                (min_le_left _ _); exact this) hw)).1)
          (fun w hw => (NormalCutFlowKernel3D.expAt_diff_and_det pkg c hη_pkg (by linarith)
            (Metric.ball_subset_ball (by
              have : ρ₂ ≤ pkg.ε₁ := (half_le_self (NormalCutFlowKernel3D.safeExpRad_pos pkg).le).trans
                (min_le_left _ _); exact this) hw)).2.2)
          (fun w hw => NormalCutFlowKernel3D.psiAt_expAt pkg c hη_pkg (by linarith)
            (Metric.ball_subset_ball (half_le_self (NormalCutFlowKernel3D.safeExpRad_pos pkg).le) hw))
          (NormalCutFlowKernel3D.measurable_psiAt pkg c hη_pkg (by linarith))
          hA_meas (stronglyMeasurable_const (c := (1 : ℝ))) hpos_int hneg_int
        simpa only [smul_eq_mul, mul_one] using this
      have hrow_real : ∫ y in expAt pkg c z '' Metric.ball (0 : E3) ρ₂,
          LaunchKernelCoV3D.launchKernel d (expAt pkg c z) (psiAt pkg c z) A y ≤
          C_S * rexp (-(c_dec / 2) * s₀) := by
        have hcov' : ∫ y in expAt pkg c z '' Metric.ball (0 : E3) ρ₂,
            LaunchKernelCoV3D.launchKernel d (expAt pkg c z) (psiAt pkg c z) A y =
            (∫ q in LaunchKernelCoV3D.nearDom d ρ₂, A q ∂LaunchKernelCoV3D.launchVol) +
            (∫ q in LaunchKernelCoV3D.nearDom d ρ₂, A (LaunchKernelCoV3D.flipS q)
              ∂LaunchKernelCoV3D.launchVol) := by
          simpa only [smul_eq_mul, mul_one] using hcov.symm
        rw [hcov']
        have hp_le : ∫ q in LaunchKernelCoV3D.nearDom d ρ₂, A q ∂LaunchKernelCoV3D.launchVol ≤
            ∫ q, M_maj q ∂LaunchKernelCoV3D.launchVol := by
          calc _ ≤ ∫ q in LaunchKernelCoV3D.nearDom d ρ₂, M_maj q ∂LaunchKernelCoV3D.launchVol := by
                refine setIntegral_mono_ae_restrict (by simpa using hpos_int) hmaj_int.integrableOn ?_
                have h1 := ae_restrict_mem (LaunchKernelCoV3D.measurableSet_nearDom d ρ₂)
                have h2 := ae_restrict_of_ae (s := LaunchKernelCoV3D.nearDom d ρ₂)
                  LaunchKernelCoV3D.ae_launchVol
                filter_upwards [h1, h2] with q hq hqvol
                simpa [M_maj, abs_of_pos hqvol.2] using (hA_bd q hq).1
            _ ≤ ∫ q, M_maj q ∂LaunchKernelCoV3D.launchVol :=
                setIntegral_le_integral hmaj_int (Filter.Eventually.of_forall fun q => by
                  dsimp only [M_maj]; split_ifs <;>
                    (have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity))
        have hn_le : ∫ q in LaunchKernelCoV3D.nearDom d ρ₂, A (LaunchKernelCoV3D.flipS q)
            ∂LaunchKernelCoV3D.launchVol ≤ ∫ q, M_maj q ∂LaunchKernelCoV3D.launchVol := by
          calc _ ≤ ∫ q in LaunchKernelCoV3D.nearDom d ρ₂, M_maj q ∂LaunchKernelCoV3D.launchVol := by
                refine setIntegral_mono_ae_restrict (by simpa using hneg_int) hmaj_int.integrableOn ?_
                have h1 := ae_restrict_mem (LaunchKernelCoV3D.measurableSet_nearDom d ρ₂)
                have h2 := ae_restrict_of_ae (s := LaunchKernelCoV3D.nearDom d ρ₂)
                  LaunchKernelCoV3D.ae_launchVol
                filter_upwards [h1, h2] with q hq hqvol
                simpa [M_maj, abs_of_pos hqvol.2] using (hA_bd q hq).2
            _ ≤ ∫ q, M_maj q ∂LaunchKernelCoV3D.launchVol :=
                setIntegral_le_integral hmaj_int (Filter.Eventually.of_forall fun q => by
                  dsimp only [M_maj]; split_ifs <;>
                    (have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity))
        rw [hmaj_val] at hp_le hn_le
        have hC_ge : 2 * π * C_amp * (4 / c_raw) ≤ C_S := by
          have : C_row ≤ C_S := le_trans (le_max_left _ _) (by linarith)
          dsimp only [C_row] at this
          have : 0 ≤ π * C_amp * (4 / c_raw) := by
            have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity
          linarith
        calc _ ≤ 2 * (π * C_amp * (4 / c_raw) * rexp (-(c_dec / 2) * s₀)) := by linarith
          _ = (2 * π * C_amp * (4 / c_raw)) * rexp (-(c_dec / 2) * s₀) := by ring
          _ ≤ C_S * rexp (-(c_dec / 2) * s₀) :=
              mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le
      have h_le_ofReal : ∫⁻ y in c.ch.region, ENNReal.ofReal
            (if s₀ ≤ dscLaunch pkg c z y then kernelTrueAbs pkg c F z y i j else 0) ≤
          ENNReal.ofReal (C_S * rexp (-(c_dec / 2) * s₀)) := by
        calc _ ≤ ∫⁻ y in c.ch.region, ENNReal.ofReal
              (LaunchKernelCoV3D.launchKernel d (expAt pkg c z) (psiAt pkg c z) A y) :=
              setLIntegral_mono' hreg_meas fun y hy => ENNReal.ofReal_le_ofReal (hpt_row y hy)
          _ ≤ ∫⁻ y in expAt pkg c z '' Metric.ball (0 : E3) ρ₂, ENNReal.ofReal
              (LaunchKernelCoV3D.launchKernel d (expAt pkg c z) (psiAt pkg c z) A y) :=
              lintegral_mono_set hsub_img
          _ = ENNReal.ofReal (∫ y in expAt pkg c z '' Metric.ball (0 : E3) ρ₂,
              LaunchKernelCoV3D.launchKernel d (expAt pkg c z) (psiAt pkg c z) A y) :=
              (ofReal_integral_eq_lintegral_ofReal hcov_int (Filter.Eventually.of_forall fun y => by
                unfold LaunchKernelCoV3D.launchKernel LaunchKernelCoV3D.launchDens A
                have h1 : 0 ≤ (LaunchKernelCoV3D.cylS (KernelToBox3D.diagLin
                    (LaunchKernelCoV3D.dinv d) (psiAt pkg c z y)) ^ 2 * |d 0 * d 1 * d 2| *
                    |((fderiv ℝ (expAt pkg c z) (psiAt pkg c z y) : E3 →ₗ[ℝ] E3).det)|)⁻¹ := by
                  positivity
                have h2 : 0 ≤ (if 4 / 5 * s₀ ≤ |(LaunchKernelCoV3D.launchCoord d (psiAt pkg c z) y).2.2|
                    then |NormalCutFlowKernel3D.launchAmp pkg c F z i j
                      (LaunchKernelCoV3D.launchCoord d (psiAt pkg c z) y)| else 0) +
                    (if 4 / 5 * s₀ ≤ |(LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.launchCoord d
                      (fun y' => -psiAt pkg c z y') y)).2.2|
                    then |NormalCutFlowKernel3D.launchAmp pkg c F z i j
                      (LaunchKernelCoV3D.flipS (LaunchKernelCoV3D.launchCoord d
                        (fun y' => -psiAt pkg c z y') y))| else 0) := by
                  apply add_nonneg <;> split_ifs <;> positivity
                exact mul_nonneg h1 h2)).symm
          _ ≤ ENNReal.ofReal (C_S * rexp (-(c_dec / 2) * s₀)) :=
              ENNReal.ofReal_le_ofReal hrow_real
      simpa [ENNReal.ofReal_eq_coe_nnreal (by positivity : 0 ≤ C_S * rexp (-(c_dec / 2) * s₀))]
        using h_le_ofReal
    · have h0 : ∀ y, ‖kernelTrueAbsCut pkg c F s₀ i j (z, y)‖ₑ = 0 := fun y => by
        simp [kernelTrueAbsCut, hz]
      simp [h0]
  · -- **COLUMN BOUND** via Set 1 (`xc y ≤ 2 xc z`, Fubini + `integral_2d_inv_norm_exp_le`) +
    -- Set 2 (`2 xc z < xc y`, `rpow_neg_eight_mul_exp_le` on `ball 0 1`)!
    refine Filter.Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ c.ch.region
    · obtain ⟨hxy_pos, hxy_le, _, _⟩ := hreg y hy
      have hlhs_eq : ∫⁻ z, ‖kernelTrueAbsCut pkg c F s₀ i j (z, y)‖ₑ ∂c.ch.measureF 0 =
          ∫⁻ z in c.ch.region, ENNReal.ofReal
            (if s₀ ≤ dscLaunch pkg c z y then
              kernelTrueAbs pkg c F z y i j * (xc c.rr c.d c.η y / xc c.rr c.d c.η z) ^ 4
            else 0) := by
        unfold ScatChart.measureF
        rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas
          (hmeas_k.comp (measurable_id.prodMk measurable_const)).enorm]
        rw [← lintegral_indicator hreg_meas]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ c.ch.region
        · rw [Set.indicator_of_mem hz]
          by_cases hs : s₀ ≤ dscLaunch pkg c z y
          · simp only [kernelTrueAbsCut, hz, hy, hs, and_self, ite_true]
            have hka_nn : 0 ≤ kernelTrueAbs pkg c F z y i j := (abs_nonneg _).trans (abs_kernelTrue_le_kernelTrueAbs pkg c F z y i j)
            rw [Complex.enorm_real, Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hka_nn,
              abs_of_pos (pow_pos hxy_pos 4), ← ENNReal.coe_ofNNReal, ← ENNReal.ofReal_eq_coe_nnreal,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h1 := xc_pow_four_mul_dens_zero hz
            have hxz : xc c.rr c.d c.η z ≠ 0 := hz.1.ne'
            have hd_eq : (c.ch.dens 0 z : ℝ) = (xc c.rr c.d c.η z ^ 4)⁻¹ := by
              exact eq_inv_of_mul_eq_one_right h1
            rw [hd_eq, div_pow]; ring
          · simp [kernelTrueAbsCut, hz, hy, hs]
        · rw [Set.indicator_of_notMem hz]
          have h0 : c.ch.dens 0 z = 0 := by simp [ScatChart.dens, Set.indicator_of_notMem hz]
          simp [h0]
      rw [hlhs_eq]
      -- Split `c.ch.region` into `S1 = {z ∈ region | xc y ≤ 2 xc z}` and `S2 = {z ∈ region | 2 xc z < xc y}`
      set S1 : Set E3 := {z ∈ c.ch.region | xc c.rr c.d c.η y ≤ 2 * xc c.rr c.d c.η z}
      set S2 : Set E3 := {z ∈ c.ch.region | 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y}
      have hS1_m : MeasurableSet S1 := hreg_meas.inter
        (measurableSet_le measurable_const
          (measurable_const.mul (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.measurable))
      have hS2_m : MeasurableSet S2 := hreg_meas.inter
        (measurableSet_lt
          (measurable_const.mul (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.measurable)
          measurable_const)
      have hunion : c.ch.region = S1 ∪ S2 := by
        ext z; simp only [S1, S2, Set.mem_union, Set.mem_setOf_eq]
        exact ⟨fun hz => by rcases le_or_gt (xc c.rr c.d c.η y) (2 * xc c.rr c.d c.η z) with h | h
          · exact Or.inl ⟨hz, h⟩
          · exact Or.inr ⟨hz, h⟩, fun h => h.elim And.left And.left⟩
      have hdisj : Disjoint S1 S2 := Set.disjoint_left.2 fun z h1 h2 => not_lt.2 h1.2 h2.2
      rw [hunion, lintegral_union hS2_m hdisj]
      -- **Set 1 bound (`≤ C_col1 * rexp (-(c_dec / 2) * s₀)`)**
      have hS1_le : ∫⁻ z in S1, ENNReal.ofReal
            (if s₀ ≤ dscLaunch pkg c z y then
              kernelTrueAbs pkg c F z y i j * (xc c.rr c.d c.η y / xc c.rr c.d c.η z) ^ 4
            else 0) ≤ ENNReal.ofReal (C_col1 * rexp (-(c_dec / 2) * s₀)) := by
        -- Build explicit separable `(z 0, (z 1, z 2))` majorant `H1 z`!
        let uOf : E3 → ℝ := fun z => √((z 1 - y 1) ^ 2 + (z 2 - y 2) ^ 2) / xc c.rr c.d c.η y
        let H1 : E3 → ℝ := fun z =>
          if z 1 = y 1 ∧ z 2 = y 2 then 0
          else if |z 0 - y 0| ≤ 16 * C_z0 * xc c.rr c.d c.η y ^ 2 * (uOf z + 4 * uOf z ^ 2) then
            256 * A₀ * ρ_hi / xc c.rr c.d c.η y ^ 4 * rexp (-(c_dec / 2) * s₀) *
              (16 * rexp (-a_col * uOf z) / uOf z ^ 2)
          else 0
        have hpt1 : ∀ᵐ z ∂volume.restrict S1,
            (if s₀ ≤ dscLaunch pkg c z y then
              kernelTrueAbs pkg c F z y i j * (xc c.rr c.d c.η y / xc c.rr c.d c.η z) ^ 4
            else 0) ≤ H1 z := by
          have hne_y : ∀ᵐ z : E3 ∂volume, z ≠ y := by
            rw [ae_iff]; simp [measure_singleton]
          filter_upwards [ae_restrict_mem hS1_m, ae_restrict_of_ae hne_y] with z hzS1 hzy
          split_ifs with hs
          · by_cases h0 : kernelTrueAbs pkg c F z y i j = 0
            · have hk0 : kernelTrueAbs pkg c F z y i j = 0 := h0
              rw [hk0, zero_mul]
              dsimp only [H1]; split_ifs <;>
                (have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity)
            · have hdec := kernelTrueAbs_decay_all D hDR pkg hF hηD hzS1.1 hy hzy i j
              obtain ⟨hxz_2y, hs_le, hdsc_le, hy0_le, hlat_lo, hlat_hi⟩ := hdec.2.1 h0
              obtain ⟨hxz_pos, _, _, hρz_hi⟩ := hreg z hzS1.1
              have hxy_2z : xc c.rr c.d c.η y ≤ 2 * xc c.rr c.d c.η z := hzS1.2
              set s := LaunchKernelCoV3D.cylS (KernelToBox3D.diagLin
                (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η z)) (psiAt pkg c z y))
              have hs_pos : 0 < s := by
                by_contra hle; apply h0
                have hs0' : s = 0 := le_antisymm (not_lt.1 hle) (Real.sqrt_nonneg _)
                simp [kernelTrueAbs, LaunchKernelCoV3D.launchDens, s] at hs0' ⊢
                rw [hs0']; simp
              have hlat_pos : 0 < √((z 1 - y 1) ^ 2 + (z 2 - y 2) ^ 2) :=
                lt_of_lt_of_le (by positivity) hlat_lo
              have hne12 : ¬ (z 1 = y 1 ∧ z 2 = y 2) := by
                rintro ⟨h1, h2⟩; rw [h1, h2] at hlat_pos; simp at hlat_pos
              have hu_pos : 0 < uOf z := div_pos hlat_pos hxy_pos
              have hu_lo : s / 4 ≤ uOf z := by
                dsimp only [uOf]; rw [le_div_iff₀ hxy_pos]; nlinarith
              have hu_hi : uOf z ≤ 4 * s := by
                dsimp only [uOf]; rw [div_le_iff₀ hxy_pos]; nlinarith
              have hz0_in : |z 0 - y 0| ≤
                  16 * C_z0 * xc c.rr c.d c.η y ^ 2 * (uOf z + 4 * uOf z ^ 2) := by
                rw [abs_sub_comm]
                have hxz2 : xc c.rr c.d c.η z ^ 2 ≤ 4 * xc c.rr c.d c.η y ^ 2 := by
                  nlinarith [hxz_pos, hxy_pos]
                have hs_u : s ≤ 4 * uOf z := by linarith
                have hs2_u : s ^ 2 ≤ 16 * uOf z ^ 2 := by
                  have := pow_le_pow_left₀ hs_pos.le hs_u 2; linarith
                have hC0 : 0 ≤ C_z0 := by have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃; positivity
                calc |y 0 - z 0| ≤ C_z0 * xc c.rr c.d c.η z ^ 2 * (s + s ^ 2) := hy0_le
                  _ ≤ C_z0 * (4 * xc c.rr c.d c.η y ^ 2) * (4 * uOf z + 16 * uOf z ^ 2) := by
                      gcongr
                  _ = 16 * C_z0 * xc c.rr c.d c.η y ^ 2 * (uOf z + 4 * uOf z ^ 2) := by ring
              dsimp only [H1]
              rw [if_neg hne12, if_pos hz0_in]
              have hrat4 : (xc c.rr c.d c.η y / xc c.rr c.d c.η z) ^ 4 ≤ 16 := by
                have h1 : xc c.rr c.d c.η y / xc c.rr c.d c.η z ≤ 2 := by
                  rw [div_le_iff₀ hxz_pos]; linarith
                calc _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
                  _ = 16 := by norm_num
              have hxz4_inv : (xc c.rr c.d c.η z ^ 4)⁻¹ ≤ 16 / xc c.rr c.d c.η y ^ 4 := by
                rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hxz_pos 4) (pow_pos hxy_pos 4)]
                have h1 : xc c.rr c.d c.η y ^ 4 ≤ (2 * xc c.rr c.d c.η z) ^ 4 :=
                  pow_le_pow_left₀ hxy_pos.le hxy_2z 4
                linarith
              have hdsc_u : uOf z / 4 ≤ dscLaunch pkg c z y := by linarith
              have hdsc_inv : (dscLaunch pkg c z y ^ 2)⁻¹ ≤ 16 / uOf z ^ 2 := by
                have hd0 : 0 < dscLaunch pkg c z y := hs_pos.trans_le hs_le
                rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hd0 2) (pow_pos hu_pos 2)]
                have hsq := pow_le_pow_left₀ (by positivity) hdsc_u 2
                linarith
              have hexp_split : rexp (-c_dec * dscLaunch pkg c z y) ≤
                  rexp (-(c_dec / 2) * s₀) * rexp (-a_col * uOf z) := by
                rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
                dsimp only [a_col]; nlinarith [hs, hdsc_u, hc_dec]
              have hA0_nn : 0 ≤ A₀ := by
                have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity
              have hk_le := hdec.1
              calc kernelTrueAbs pkg c F z y i j * (xc c.rr c.d c.η y / xc c.rr c.d c.η z) ^ 4
                  ≤ (A₀ * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                      rexp (-c_dec * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2) * 16 := by
                    have : 0 ≤ A₀ * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                        rexp (-c_dec * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 := by positivity
                    exact mul_le_mul hk_le hrat4 (by positivity) this
                _ = 16 * A₀ * ρc c.rr c.d c.η z * (xc c.rr c.d c.η z ^ 4)⁻¹ *
                      rexp (-c_dec * dscLaunch pkg c z y) * (dscLaunch pkg c z y ^ 2)⁻¹ := by
                    ring
                _ ≤ 16 * A₀ * ρ_hi * (16 / xc c.rr c.d c.η y ^ 4) *
                      (rexp (-(c_dec / 2) * s₀) * rexp (-a_col * uOf z)) * (16 / uOf z ^ 2) := by
                    gcongr
                _ = 256 * A₀ * ρ_hi / xc c.rr c.d c.η y ^ 4 * rexp (-(c_dec / 2) * s₀) *
                      (16 * rexp (-a_col * uOf z) / uOf z ^ 2) := by ring
          · dsimp only [H1]; split_ifs <;>
              (have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity)
        -- Integrate `H1` over `E3` via `e3ToProd` Fubini + linear rescaling `(z 1, z 2) = (y 1 + x_y p.1, y 2 + x_y p.2)`!
        have hH1_le : ∫⁻ z, ENNReal.ofReal (H1 z) ≤ ENNReal.ofReal (C_col1 * rexp (-(c_dec / 2) * s₀)) := by
          have hmp := ScatteringTensorFrozenKernel3D.volume_preserving_e3ToProd
          rw [← hmp.symm.lintegral_comp_emb
            ScatteringTensorFrozenKernel3D.e3ToProd.symm.toHomeomorph.measurableEmbedding]
          rw [Measure.volume_eq_prod, lintegral_prod_symm']
          · -- Inner `z 0`-integral over `Icc (y 0 - L) (y 0 + L)` gives `≤ 2 L`!
            have hinner : ∀ p : ℝ × ℝ,
                ∫⁻ t : ℝ, ENNReal.ofReal (H1 (ScatteringTensorFrozenKernel3D.e3ToProd.symm (t, p))) ≤
                ENNReal.ofReal (256 * A₀ * ρ_hi / xc c.rr c.d c.η y ^ 2 *
                  rexp (-(c_dec / 2) * s₀) * (32 * C_z0 * 64) *
                  ((if p.1 = y 1 ∧ p.2 = y 2 then 0 else
                    (√((p.1 - y 1) ^ 2 + (p.2 - y 2) ^ 2) / xc c.rr c.d c.η y)⁻¹ + 1) *
                    rexp (-a_col * (√((p.1 - y 1) ^ 2 + (p.2 - y 2) ^ 2) / xc c.rr c.d c.η y)))) := by
              intro p
              by_cases hp : p.1 = y 1 ∧ p.2 = y 2
              · have h0 : ∀ t : ℝ, H1 (ScatteringTensorFrozenKernel3D.e3ToProd.symm (t, p)) = 0 := by
                  intro t; simp [H1, ScatteringTensorFrozenKernel3D.e3ToProd_symm_apply, hp]
                simp [h0]
              · set u := √((p.1 - y 1) ^ 2 + (p.2 - y 2) ^ 2) / xc c.rr c.d c.η y
                have hu_pos : 0 < u := div_pos (Real.sqrt_pos.2 (by
                  by_contra hle
                  have h1 : (p.1 - y 1) ^ 2 + (p.2 - y 2) ^ 2 = 0 :=
                    le_antisymm (not_lt.1 hle) (by positivity)
                  have h2 : p.1 - y 1 = 0 ∧ p.2 - y 2 = 0 := by
                    constructor <;> nlinarith [sq_nonneg (p.1 - y 1), sq_nonneg (p.2 - y 2)]
                  exact hp ⟨sub_eq_zero.1 h2.1, sub_eq_zero.1 h2.2⟩)) hxy_pos
                set L := 16 * C_z0 * xc c.rr c.d c.η y ^ 2 * (u + 4 * u ^ 2)
                have hL_nn : 0 ≤ L := by have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃; positivity
                set val := 256 * A₀ * ρ_hi / xc c.rr c.d c.η y ^ 4 *
                  rexp (-(c_dec / 2) * s₀) * (16 * rexp (-a_col * u) / u ^ 2)
                have hval_nn : 0 ≤ val := by
                  have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity
                have hfun_eq : ∀ t : ℝ, ENNReal.ofReal
                    (H1 (ScatteringTensorFrozenKernel3D.e3ToProd.symm (t, p))) =
                    (Icc (y 0 - L) (y 0 + L)).indicator (fun _ => ENNReal.ofReal val) t := by
                  intro t
                  have h1 : (ScatteringTensorFrozenKernel3D.e3ToProd.symm (t, p)) 0 = t := by
                    simp [ScatteringTensorFrozenKernel3D.e3ToProd_symm_apply]
                  have h2 : (ScatteringTensorFrozenKernel3D.e3ToProd.symm (t, p)) 1 = p.1 := by
                    simp [ScatteringTensorFrozenKernel3D.e3ToProd_symm_apply]
                  have h3 : (ScatteringTensorFrozenKernel3D.e3ToProd.symm (t, p)) 2 = p.2 := by
                    simp [ScatteringTensorFrozenKernel3D.e3ToProd_symm_apply]
                  dsimp only [H1, uOf]
                  rw [h1, h2, h3, if_neg hp]
                  by_cases ht : |t - y 0| ≤ L
                  · have hmem : t ∈ Icc (y 0 - L) (y 0 + L) := by
                      rw [abs_le] at ht; exact ⟨by linarith, by linarith⟩
                    rw [if_pos ht, Set.indicator_of_mem hmem]
                  · have hmem : t ∉ Icc (y 0 - L) (y 0 + L) := by
                      intro hm; apply ht; rw [abs_le]; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
                    rw [if_neg ht, Set.indicator_of_notMem hmem, ENNReal.ofReal_zero]
                simp_rw [hfun_eq]
                rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
                  show y 0 + L - (y 0 - L) = 2 * L by ring,
                  ← ENNReal.ofReal_mul hval_nn]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [if_neg hp]
                have hrew : val * (2 * L) =
                    256 * A₀ * ρ_hi / xc c.rr c.d c.η y ^ 2 * rexp (-(c_dec / 2) * s₀) *
                      (32 * C_z0 * 16) * ((u⁻¹ + 4) * rexp (-a_col * u)) := by
                  dsimp only [val, L]; field_simp [hxy_pos.ne', hu_pos.ne']; ring
                rw [hrew]
                have h4 : u⁻¹ + 4 ≤ 4 * (u⁻¹ + 1) := by nlinarith [inv_pos.2 hu_pos]
                have hnn : 0 ≤ 256 * A₀ * ρ_hi / xc c.rr c.d c.η y ^ 2 *
                    rexp (-(c_dec / 2) * s₀) * (32 * C_z0 * 16) := by
                  have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃; positivity
                calc _ ≤ 256 * A₀ * ρ_hi / xc c.rr c.d c.η y ^ 2 * rexp (-(c_dec / 2) * s₀) *
                      (32 * C_z0 * 16) * (4 * (u⁻¹ + 1) * rexp (-a_col * u)) := by gcongr
                  _ = _ := by ring
            calc ∫⁻ p : ℝ × ℝ, ∫⁻ t : ℝ, ENNReal.ofReal
                  (H1 (ScatteringTensorFrozenKernel3D.e3ToProd.symm (t, p)))
                ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (256 * A₀ * ρ_hi / xc c.rr c.d c.η y ^ 2 *
                    rexp (-(c_dec / 2) * s₀) * (32 * C_z0 * 64) *
                    ((if p.1 = y 1 ∧ p.2 = y 2 then 0 else
                      (√((p.1 - y 1) ^ 2 + (p.2 - y 2) ^ 2) / xc c.rr c.d c.η y)⁻¹ + 1) *
                      rexp (-a_col * (√((p.1 - y 1) ^ 2 + (p.2 - y 2) ^ 2) / xc c.rr c.d c.η y)))) :=
                  lintegral_mono hinner
              _ = ENNReal.ofReal (256 * A₀ * ρ_hi / xc c.rr c.d c.η y ^ 2 *
                    rexp (-(c_dec / 2) * s₀) * (32 * C_z0 * 64)) *
                  ∫⁻ p : ℝ × ℝ, ENNReal.ofReal
                    ((if p.1 = y 1 ∧ p.2 = y 2 then 0 else
                      (√((p.1 - y 1) ^ 2 + (p.2 - y 2) ^ 2) / xc c.rr c.d c.η y)⁻¹ + 1) *
                      rexp (-a_col * (√((p.1 - y 1) ^ 2 + (p.2 - y 2) ^ 2) / xc c.rr c.d c.η y))) := by
                  simp_rw [ENNReal.ofReal_mul (show 0 ≤ 256 * A₀ * ρ_hi / xc c.rr c.d c.η y ^ 2 *
                    rexp (-(c_dec / 2) * s₀) * (32 * C_z0 * 64) by
                    have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃; positivity)]
                  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              _ ≤ ENNReal.ofReal (C_col1 * rexp (-(c_dec / 2) * s₀)) := by
                  -- Translate `(p.1, p.2) ↦ (p.1 + y 1, p.2 + y 2)` and scale by `xc y`!
                  let g2 : ℝ × ℝ → ℝ := fun p =>
                    (if p.1 = 0 ∧ p.2 = 0 then 0 else (√(p.1 ^ 2 + p.2 ^ 2))⁻¹ + 1) *
                      rexp (-a_col * √(p.1 ^ 2 + p.2 ^ 2))
                  obtain ⟨hg2_int, hg2_val⟩ := integral_2d_inv_norm_exp_le ha_col
                  have hg2_nn : ∀ q : ℝ × ℝ, 0 ≤ g2 q := fun q => by
                    dsimp only [g2]; split_ifs <;> positivity
                  have hg2_scale_int : Integrable (fun p : ℝ × ℝ =>
                      g2 (xc c.rr c.d c.η y⁻¹ * p.1, xc c.rr c.d c.η y⁻¹ * p.2)) := by
                    have hinv_ne : (xc c.rr c.d c.η y)⁻¹ ≠ 0 := inv_ne_zero hxy_pos.ne'
                    have h1 : Integrable (fun p : ℝ × ℝ => g2 (p.1, xc c.rr c.d c.η y⁻¹ * p.2)) := by
                      rw [Measure.volume_eq_prod] at hg2_int ⊢
                      refine (MeasureTheory.integrable_prod_iff (by
                        exact hg2_int.aestronglyMeasurable.comp_measurable
                          (measurable_fst.prodMk (measurable_const.mul measurable_snd)))).2 ⟨?_, ?_⟩
                      · filter_upwards [hg2_int.prod_right_ae] with a ha
                        exact ha.comp_mul_left' hinv_ne
                      · have hfn : (fun a : ℝ => ∫ b : ℝ, ‖g2 (a, xc c.rr c.d c.η y⁻¹ * b)‖) =
                            fun a : ℝ => |xc c.rr c.d c.η y⁻¹|⁻¹ * ∫ b : ℝ, ‖g2 (a, b)‖ := by
                          ext a
                          simpa [smul_eq_mul] using MeasureTheory.integral_comp_mul_left
                            (fun b => ‖g2 (a, b)‖) (xc c.rr c.d c.η y)⁻¹
                        rw [hfn]
                        exact hg2_int.norm.integral_prod_left.const_mul _
                    rw [Measure.volume_eq_prod] at h1 ⊢
                    refine (MeasureTheory.integrable_prod_iff' (by
                      exact h1.aestronglyMeasurable.comp_measurable
                        ((measurable_const.mul measurable_fst).prodMk measurable_snd))).2 ⟨?_, ?_⟩
                    · filter_upwards [h1.prod_left_ae] with b hb
                      exact hb.comp_mul_left' hinv_ne
                    · have hfn : (fun b : ℝ => ∫ a : ℝ,
                            ‖g2 (xc c.rr c.d c.η y⁻¹ * a, xc c.rr c.d c.η y⁻¹ * b)‖) =
                          fun b : ℝ => |xc c.rr c.d c.η y⁻¹|⁻¹ *
                            ∫ a : ℝ, ‖g2 (a, xc c.rr c.d c.η y⁻¹ * b)‖ := by
                        ext b
                        simpa [smul_eq_mul] using MeasureTheory.integral_comp_mul_left
                          (fun a => ‖g2 (a, xc c.rr c.d c.η y⁻¹ * b)‖) (xc c.rr c.d c.η y)⁻¹
                      rw [hfn]
                      exact h1.norm.integral_prod_right.const_mul _
                  have hg2_scale_val : ∫ p : ℝ × ℝ,
                      g2 (xc c.rr c.d c.η y⁻¹ * p.1, xc c.rr c.d c.η y⁻¹ * p.2) =
                      xc c.rr c.d c.η y ^ 2 * ∫ q : ℝ × ℝ, g2 q := by
                    have habs_inv : |xc c.rr c.d c.η y⁻¹|⁻¹ = xc c.rr c.d c.η y := by
                      rw [abs_of_pos (inv_pos.2 hxy_pos), inv_inv]
                    rw [Measure.volume_eq_prod, integral_prod _ hg2_scale_int,
                      integral_prod _ hg2_int]
                    have hinner_s : ∀ a : ℝ, ∫ b : ℝ,
                        g2 (xc c.rr c.d c.η y⁻¹ * a, xc c.rr c.d c.η y⁻¹ * b) =
                        xc c.rr c.d c.η y * ∫ b : ℝ, g2 (xc c.rr c.d c.η y⁻¹ * a, b) := fun a => by
                      simpa [smul_eq_mul, habs_inv] using MeasureTheory.integral_comp_mul_left
                        (fun b => g2 (xc c.rr c.d c.η y⁻¹ * a, b)) (xc c.rr c.d c.η y)⁻¹
                    simp_rw [hinner_s]
                    rw [integral_const_mul]
                    have houter_s : ∫ a : ℝ, (∫ b : ℝ, g2 (xc c.rr c.d c.η y⁻¹ * a, b)) =
                        xc c.rr c.d c.η y * ∫ a : ℝ, ∫ b : ℝ, g2 (a, b) := by
                      simpa [smul_eq_mul, habs_inv] using MeasureTheory.integral_comp_mul_left
                        (fun a => ∫ b : ℝ, g2 (a, b)) (xc c.rr c.d c.η y)⁻¹
                    rw [houter_s]; ring
                  have hcov2 : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal
                      ((if p.1 = y 1 ∧ p.2 = y 2 then 0 else
                        (√((p.1 - y 1) ^ 2 + (p.2 - y 2) ^ 2) / xc c.rr c.d c.η y)⁻¹ + 1) *
                        rexp (-a_col * (√((p.1 - y 1) ^ 2 + (p.2 - y 2) ^ 2) / xc c.rr c.d c.η y))) =
                      ENNReal.ofReal (xc c.rr c.d c.η y ^ 2 * ∫ q : ℝ × ℝ, g2 q) := by
                    have hshift : ∀ f : ℝ × ℝ → ℝ≥0∞,
                        ∫⁻ p : ℝ × ℝ, f (p.1 - y 1, p.2 - y 2) = ∫⁻ p : ℝ × ℝ, f p := fun f => by
                      have hmp1 := Measure.measurePreserving_sub_right (volume : Measure ℝ) (y 1)
                      have hmp2 := Measure.measurePreserving_sub_right (volume : Measure ℝ) (y 2)
                      exact (hmp1.prod hmp2).lintegral_comp_emb
                        ((MeasurableEquiv.subRight (y 1)).prodCongr
                          (MeasurableEquiv.subRight (y 2))).measurableEmbedding f
                    rw [hshift (fun p => ENNReal.ofReal
                      ((if p.1 = 0 ∧ p.2 = 0 then 0 else
                        (√(p.1 ^ 2 + p.2 ^ 2) / xc c.rr c.d c.η y)⁻¹ + 1) *
                        rexp (-a_col * (√(p.1 ^ 2 + p.2 ^ 2) / xc c.rr c.d c.η y))))]
                    have heq_g2 : (fun p : ℝ × ℝ =>
                        (if p.1 = 0 ∧ p.2 = 0 then 0 else
                          (√(p.1 ^ 2 + p.2 ^ 2) / xc c.rr c.d c.η y)⁻¹ + 1) *
                          rexp (-a_col * (√(p.1 ^ 2 + p.2 ^ 2) / xc c.rr c.d c.η y))) =
                        fun p : ℝ × ℝ => g2 (xc c.rr c.d c.η y⁻¹ * p.1, xc c.rr c.d c.η y⁻¹ * p.2) := by
                      ext p
                      have hrad : √((xc c.rr c.d c.η y⁻¹ * p.1) ^ 2 + (xc c.rr c.d c.η y⁻¹ * p.2) ^ 2) =
                          √(p.1 ^ 2 + p.2 ^ 2) / xc c.rr c.d c.η y := by
                        rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _),
                          Real.sqrt_sq (inv_pos.2 hxy_pos).le, inv_mul_eq_div]
                      have hzero_iff : (xc c.rr c.d c.η y⁻¹ * p.1 = 0 ∧
                          xc c.rr c.d c.η y⁻¹ * p.2 = 0) ↔ (p.1 = 0 ∧ p.2 = 0) := by
                        simp [inv_ne_zero hxy_pos.ne']
                      dsimp only [g2]
                      rw [hrad, if_congr hzero_iff rfl rfl]
                    rw [heq_g2, ← ofReal_integral_eq_lintegral_ofReal hg2_scale_int
                      (Filter.Eventually.of_forall fun p => hg2_nn _), hg2_scale_val]
                  rw [hcov2, ← ENNReal.ofReal_mul (by
                    have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃; positivity)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hrew : 256 * A₀ * ρ_hi / xc c.rr c.d c.η y ^ 2 * rexp (-(c_dec / 2) * s₀) *
                      (32 * C_z0 * 64) * (xc c.rr c.d c.η y ^ 2 * ∫ q, g2 q) =
                      256 * A₀ * ρ_hi * (32 * C_z0) * 64 * (∫ q, g2 q) * rexp (-(c_dec / 2) * s₀) := by
                    field_simp [hxy_pos.ne']; ring
                  rw [hrew]
                  have : 0 ≤ 256 * A₀ * ρ_hi * (32 * C_z0) * 64 := by
                    have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃; positivity
                  dsimp only [C_col1]
                  gcongr
          · -- `AEMeasurable` for `lintegral_prod_symm'`
            exact (Measurable.ofReal (by
              dsimp only [H1, uOf]
              have h0 : Measurable fun p : ℝ × ℝ × ℝ => p.1 := measurable_fst
              have h1 : Measurable fun p : ℝ × ℝ × ℝ => p.2.1 := measurable_snd.fst
              have h2 : Measurable fun p : ℝ × ℝ × ℝ => p.2.2 := measurable_snd.snd
              have he1 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 = y 1 ∧ p.2.2 = y 2} :=
                (measurableSet_eq_fun h1 measurable_const).inter
                  (measurableSet_eq_fun h2 measurable_const)
              have hu_m : Measurable fun p : ℝ × ℝ × ℝ =>
                  √((p.2.1 - y 1) ^ 2 + (p.2.2 - y 2) ^ 2) / xc c.rr c.d c.η y := by fun_prop
              have he2 : MeasurableSet {p : ℝ × ℝ × ℝ | |p.1 - y 0| ≤
                  16 * C_z0 * xc c.rr c.d c.η y ^ 2 * (√((p.2.1 - y 1) ^ 2 + (p.2.2 - y 2) ^ 2) /
                    xc c.rr c.d c.η y + 4 * (√((p.2.1 - y 1) ^ 2 + (p.2.2 - y 2) ^ 2) /
                    xc c.rr c.d c.η y) ^ 2)} :=
                measurableSet_le (h0.sub measurable_const).abs
                  (measurable_const.mul (hu_m.add (measurable_const.mul (hu_m.pow_const 2))))
              exact Measurable.ite he1 measurable_const
                (Measurable.ite he2 (by fun_prop) measurable_const))).aemeasurable
        calc _ ≤ ∫⁻ z in S1, ENNReal.ofReal (H1 z) :=
              lintegral_mono_ae (hpt1.mono fun z hz => ENNReal.ofReal_le_ofReal hz)
          _ ≤ ∫⁻ z, ENNReal.ofReal (H1 z) := setLIntegral_le_lintegral _ _
          _ ≤ ENNReal.ofReal (C_col1 * rexp (-(c_dec / 2) * s₀)) := hH1_le
      -- **Set 2 bound (`≤ C_col2 * rexp (-(c_dec / 2) * s₀)`)**
      have hS2_le : ∫⁻ z in S2, ENNReal.ofReal
            (if s₀ ≤ dscLaunch pkg c z y then
              kernelTrueAbs pkg c F z y i j * (xc c.rr c.d c.η y / xc c.rr c.d c.η z) ^ 4
            else 0) ≤ ENNReal.ofReal (C_col2 * rexp (-(c_dec / 2) * s₀)) := by
        have hvol_S2 : volume S2 ≤ ENNReal.ofReal 8 := by
          have hsub_cube : S2 ⊆ {z : E3 | z 0 ∈ Icc (-1) 1 ∧ z 1 ∈ Icc (-1) 1 ∧ z 2 ∈ Icc (-1) 1} := by
            intro z hz
            have hz1 : ‖z‖ ≤ 1 / 2 :=
              (NormalCutFlowKernel3D.norm_le_half_of_etaDiam hρd_pos hηDiam hz.1).trans (by
                have : ρ_diam ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith)
            refine ⟨?_, ?_, ?_⟩ <;>
              (have h := (BoxModelOwnBend3D.abs_apply_le z _).trans hz1
               rw [abs_le] at h; exact ⟨by linarith, by linarith⟩)
          have hcube_vol : volume {z : E3 | z 0 ∈ Icc (-1) 1 ∧ z 1 ∈ Icc (-1) 1 ∧ z 2 ∈ Icc (-1) 1} =
              ENNReal.ofReal 8 := by
            have hmp := ScatteringTensorFrozenKernel3D.volume_preserving_e3ToProd
            have hpre : ScatteringTensorFrozenKernel3D.e3ToProd ⁻¹'
                (Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) =
                {z : E3 | z 0 ∈ Icc (-1) 1 ∧ z 1 ∈ Icc (-1) 1 ∧ z 2 ∈ Icc (-1) 1} := by
              ext z; simp [ScatteringTensorFrozenKernel3D.e3ToProd]
            rw [← hpre, hmp.measure_preimage
              (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)).nullMeasurableSet]
            rw [Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
              Real.volume_Icc]
            norm_num
            rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]; norm_num
          exact (measure_mono hsub_cube).trans_eq hcube_vol
        have hpt2 : ∀ z ∈ S2,
            (if s₀ ≤ dscLaunch pkg c z y then
              kernelTrueAbs pkg c F z y i j * (xc c.rr c.d c.η y / xc c.rr c.d c.η z) ^ 4
            else 0) ≤ A₀ * ρ_hi * (4 ^ 8 * (Nat.factorial 8 : ℝ)) * rexp (-(c_dec / 2) * s₀) := by
          intro z hzS2
          split_ifs with hs
          · by_cases h0 : kernelTrueAbs pkg c F z y i j = 0
            · have hk0 : kernelTrueAbs pkg c F z y i j = 0 := h0
              rw [hk0, zero_mul]
              have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity
            · have hzy : z ≠ y := by intro h; subst h; linarith [hzS2.2, hzS2.1.1]
              have hdec := kernelTrueAbs_decay_all D hDR pkg hF hηD hzS2.1 hy hzy i j
              obtain ⟨_, hs_le, _, hy0_le, _, _⟩ := hdec.2.1 h0
              obtain ⟨hxz_pos, hxz_le, _, hρz_hi⟩ := hreg z hzS2.1
              have hk2 := hdec.2.2 hzS2.2
              -- Show `s > 1`, so `dscLaunch ≥ s > 1` and `1 / dscLaunch² ≤ 1`!
              set s := LaunchKernelCoV3D.cylS (KernelToBox3D.diagLin
                (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η z)) (psiAt pkg c z y))
              have hdiff_le : xc c.rr c.d c.η y - xc c.rr c.d c.η z ≤
                  2 * ρ_hi * C_z0 * xc c.rr c.d c.η z ^ 2 * (s + s ^ 2) := by
                have heq : xc c.rr c.d c.η y - xc c.rr c.d c.η z =
                    ρc c.rr c.d c.η z * (rexp (y 0 - z 0) - 1) := by
                  unfold xc ρc; rw [Real.exp_sub, mul_sub, mul_one]
                  field_simp [(Real.exp_pos (z 0)).ne']; ring
                have hyz_half : |y 0 - z 0| ≤ 1 / 2 :=
                  (BoxModelOwnBend3D.abs_apply_le (y - z) 0).trans
                    ((NormalCutFlowKernel3D.cap_diam_small hρd_pos hηDiam hzS2.1 hy).trans
                      ((min_le_left _ _).trans (min_le_left _ _)))
                have hexp_2t : rexp (y 0 - z 0) - 1 ≤ 2 * |y 0 - z 0| := by
                  have h1 : y 0 - z 0 ≤ |y 0 - z 0| := le_abs_self _
                  have h2 := Real.exp_le_exp.2 h1
                  have h3 := Real.exp_bound (x := |y 0 - z 0|) (n := 1) (by linarith) (by norm_num)
                  have h4 : rexp |y 0 - z 0| - (1 + |y 0 - z 0|) ≤ |y 0 - z 0| ^ 2 := by
                    have hsum : ∑ m ∈ Finset.range 1, |y 0 - z 0| ^ m / (m.factorial : ℝ) = 1 := by
                      simp
                    -- Use `Real.exp_bound` at `n = 2` or simpler: `exp t ≤ 1 + 2 t` on `[0, 1/2]`
                    -- via `1 - t ≤ exp(-t)` -> `exp t ≤ 1 / (1 - t) ≤ 1 + 2 t` for `t ≤ 1/2`!
                    have hneg := Real.add_one_le_exp (-|y 0 - z 0|)
                    have hpos : 0 < 1 - |y 0 - z 0| := by linarith
                    have hinv : rexp |y 0 - z 0| ≤ (1 - |y 0 - z 0|)⁻¹ := by
                      rw [← inv_inv (rexp |y 0 - z 0|), ← Real.exp_neg]
                      exact inv_anti₀ hpos (by linarith)
                    have hrat : (1 - |y 0 - z 0|)⁻¹ ≤ 1 + 2 * |y 0 - z 0| := by
                      rw [inv_le_iff_one_le_mul₀' hpos]
                      nlinarith [abs_nonneg (y 0 - z 0)]
                    linarith
                  linarith
                rw [heq]
                have hρz_pos : 0 < ρc c.rr c.d c.η z := PolarCapScatChart3D.ρc_pos c.s₀_pos z
                calc ρc c.rr c.d c.η z * (rexp (y 0 - z 0) - 1)
                    ≤ ρ_hi * (2 * |y 0 - z 0|) :=
                      mul_le_mul hρz_hi hexp_2t (by
                        have : 0 < xc c.rr c.d c.η y - xc c.rr c.d c.η z := by linarith [hzS2.2]
                        rw [heq] at this; exact (mul_pos_iff_of_pos_left hρz_pos).1 this |>.le)
                        (rhoHi_pos K).le
                  _ ≤ ρ_hi * (2 * (C_z0 * xc c.rr c.d c.η z ^ 2 * (s + s ^ 2))) := by gcongr
                  _ = 2 * ρ_hi * C_z0 * xc c.rr c.d c.η z ^ 2 * (s + s ^ 2) := by ring
              have hxz_small : 4 * ρ_hi * C_z0 * xc c.rr c.d c.η z ≤ 1 := by
                have h1 := (le_div_iff₀ (by have := K.l₂_pos; have := K.rlo_pos; have := pkg.hM₂
                  have := pkg.hM₃; have := rhoHi_pos K; positivity :
                  (0 : ℝ) < 4 * ρ_hi * C_z0 * (1 + K.l₂))).1 hηS2
                nlinarith [hxz_le]
              have hs_gt1 : 1 < s := by
                have hss : 2 < s + s ^ 2 := by
                  have h1 : xc c.rr c.d c.η z < 2 * ρ_hi * C_z0 * xc c.rr c.d c.η z ^ 2 * (s + s ^ 2) :=
                    lt_of_lt_of_le (by linarith [hzS2.2]) hdiff_le
                  nlinarith [hxz_pos, hxz_small]
                by_contra hle; push Not at hle
                have : s ^ 2 ≤ 1 := by nlinarith [Real.sqrt_nonneg (KernelToBox3D.diagLin
                  (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η z)) (psiAt pkg c z y) 1 ^ 2 +
                  KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η z))
                    (psiAt pkg c z y) 2 ^ 2)]
                linarith
              have hdsc_gt1 : 1 < dscLaunch pkg c z y := hs_gt1.trans_le hs_le
              have hdsc_inv1 : (dscLaunch pkg c z y ^ 2)⁻¹ ≤ 1 :=
                inv_le_one_of_one_le₀ (by nlinarith)
              have hxy_le1 : xc c.rr c.d c.η y ≤ 1 := by
                have h1 := (le_div_iff₀ (by have := K.l₂_pos; positivity : (0 : ℝ) < 1 + K.l₂)).1 hη1
                linarith
              have hxy4_le1 : xc c.rr c.d c.η y ^ 4 ≤ 1 := pow_le_one₀ hxy_pos.le hxy_le1
              have hexp_x : rexp (-F / (4 * xc c.rr c.d c.η z)) ≤ rexp (-1 / (4 * xc c.rr c.d c.η z)) :=
                Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) (by positivity))
              have hexp_8 := rpow_neg_eight_mul_exp_le hxz_pos
              have hx8_eq : (xc c.rr c.d c.η z ^ 4)⁻¹ * (xc c.rr c.d c.η z ^ 4)⁻¹ =
                  xc c.rr c.d c.η z ^ (-8 : ℤ) := by
                rw [zpow_neg, show (8 : ℤ) = ((8 : ℕ) : ℤ) by norm_num, zpow_natCast]
                field_simp [hxz_pos.ne']; ring
              have hexp_s0 : rexp (-(c_dec / 2) * dscLaunch pkg c z y) ≤ rexp (-(c_dec / 2) * s₀) :=
                Real.exp_le_exp.2 (by nlinarith [hs, hc_dec])
              calc kernelTrueAbs pkg c F z y i j * (xc c.rr c.d c.η y / xc c.rr c.d c.η z) ^ 4
                  ≤ (A₀ * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                      rexp (-F / (4 * xc c.rr c.d c.η z)) *
                      rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2) *
                      (xc c.rr c.d c.η y / xc c.rr c.d c.η z) ^ 4 :=
                    mul_le_mul_of_nonneg_right hk2 (by positivity)
                _ = A₀ * ρc c.rr c.d c.η z * xc c.rr c.d c.η y ^ 4 *
                      ((xc c.rr c.d c.η z ^ 4)⁻¹ * (xc c.rr c.d c.η z ^ 4)⁻¹ *
                        rexp (-F / (4 * xc c.rr c.d c.η z))) *
                      rexp (-(c_dec / 2) * dscLaunch pkg c z y) * (dscLaunch pkg c z y ^ 2)⁻¹ := by
                    rw [div_pow]; ring
                _ ≤ A₀ * ρ_hi * 1 * (xc c.rr c.d c.η z ^ (-8 : ℤ) *
                      rexp (-1 / (4 * xc c.rr c.d c.η z))) *
                      rexp (-(c_dec / 2) * s₀) * 1 := by
                    rw [hx8_eq]
                    have : 0 ≤ A₀ := by have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity
                    gcongr
                _ ≤ A₀ * ρ_hi * 1 * (4 ^ 8 * (Nat.factorial 8 : ℝ)) *
                      rexp (-(c_dec / 2) * s₀) * 1 := by
                    have : 0 ≤ A₀ := by have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity
                    gcongr
                _ = A₀ * ρ_hi * (4 ^ 8 * (Nat.factorial 8 : ℝ)) * rexp (-(c_dec / 2) * s₀) := by ring
          · have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity
        calc _ ≤ ∫⁻ _ in S2, ENNReal.ofReal
              (A₀ * ρ_hi * (4 ^ 8 * (Nat.factorial 8 : ℝ)) * rexp (-(c_dec / 2) * s₀)) :=
              setLIntegral_mono' hS2_m fun z hz => ENNReal.ofReal_le_ofReal (hpt2 z hz)
          _ = ENNReal.ofReal (A₀ * ρ_hi * (4 ^ 8 * (Nat.factorial 8 : ℝ)) *
                rexp (-(c_dec / 2) * s₀)) * volume S2 := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal (A₀ * ρ_hi * (4 ^ 8 * (Nat.factorial 8 : ℝ)) *
                rexp (-(c_dec / 2) * s₀)) * ENNReal.ofReal 8 := by gcongr
          _ = ENNReal.ofReal (C_col2 * rexp (-(c_dec / 2) * s₀)) := by
              rw [← ENNReal.ofReal_mul (by have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity)]
              congr 1; dsimp only [C_col2]; ring
      -- Combine Set 1 + Set 2 ≤ `C_S * rexp (-(c_dec / 2) * s₀)`
      have htot : ∫⁻ z in S1, ENNReal.ofReal
            (if s₀ ≤ dscLaunch pkg c z y then
              kernelTrueAbs pkg c F z y i j * (xc c.rr c.d c.η y / xc c.rr c.d c.η z) ^ 4
            else 0) +
          ∫⁻ z in S2, ENNReal.ofReal
            (if s₀ ≤ dscLaunch pkg c z y then
              kernelTrueAbs pkg c F z y i j * (xc c.rr c.d c.η y / xc c.rr c.d c.η z) ^ 4
            else 0) ≤ ENNReal.ofReal (C_S * rexp (-(c_dec / 2) * s₀)) := by
        calc _ ≤ ENNReal.ofReal (C_col1 * rexp (-(c_dec / 2) * s₀)) +
              ENNReal.ofReal (C_col2 * rexp (-(c_dec / 2) * s₀)) := add_le_add hS1_le hS2_le
          _ = ENNReal.ofReal ((C_col1 + C_col2) * rexp (-(c_dec / 2) * s₀)) := by
              rw [← ENNReal.ofReal_add (by have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂
                have := pkg.hM₃; positivity)
                (by have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity)]
              congr 1; ring
          _ ≤ ENNReal.ofReal (C_S * rexp (-(c_dec / 2) * s₀)) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                (le_trans (le_max_right _ _) (by linarith)) (Real.exp_pos _).le)
      simpa [ENNReal.ofReal_eq_coe_nnreal (by positivity : 0 ≤ C_S * rexp (-(c_dec / 2) * s₀))]
        using htot
    · have h0 : ∀ z, ‖kernelTrueAbsCut pkg c F s₀ i j (z, y)‖ₑ = 0 := fun z => by
        simp [kernelTrueAbsCut, hy]
      simp [h0]


/-- Corollary: `IsSchurKernel` for the signed `kernelTrueCut` with the exact same constant. -/
lemma isSchurKernel_kernelTrueCut (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) {F : ℝ} (hF : 1 ≤ F) :
    let κ_min := famMD D
    let c_raw := √(F * κ_min) / 2
    let c_dec := c_raw / 4
    ∃ C_S : ℝ, 0 < C_S ∧
      ∀ (c : ChartAt K), c.η ≤ etaGlobalSchur D hDR pkg →
        ∀ (s₀ : ℝ), 0 ≤ s₀ → ∀ (i j : Fin 6),
          BukhgeimCauchyTransform2D.IsSchurKernel (c.ch.measureF 0)
            (kernelTrueAbsCut pkg c F s₀ i j)
            (Real.toNNReal (C_S * rexp (-(c_dec / 2) * s₀))) ∧
          BukhgeimCauchyTransform2D.IsSchurKernel (c.ch.measureF 0)
            (kernelTrueCut pkg c F s₀ i j)
            (Real.toNNReal (C_S * rexp (-(c_dec / 2) * s₀))) := by
  obtain ⟨C_S, hCS, hAbs⟩ := isSchurKernel_kernelTrueAbsCut D hDR pkg hF
  refine ⟨C_S, hCS, fun c hη s₀ hs₀ i j => ?_⟩
  have hηD : c.η ≤ etaGlobalDecay D hDR pkg := hη.trans (min_le_left _ _)
  have habs := hAbs c hη s₀ hs₀ i j
  have hle : ∀ p : E3 × E3,
      ‖kernelTrueCut pkg c F s₀ i j p‖ₑ ≤ ‖kernelTrueAbsCut pkg c F s₀ i j p‖ₑ := fun p => by
    unfold kernelTrueCut kernelTrueAbsCut
    split_ifs with h
    · rw [Complex.enorm_real, Complex.enorm_real, Real.enorm_eq_ofReal_abs,
        Real.enorm_eq_ofReal_abs, abs_mul, abs_mul]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      exact (abs_kernelTrue_le_kernelTrueAbs pkg c F p.1 p.2 i j).trans (le_abs_self _)
    · rfl
  refine ⟨habs, ⟨(measurable_kernelTrueCut D hDR pkg hηD F s₀ i j).1.aestronglyMeasurable, ?_, ?_⟩⟩
  · filter_upwards [habs.row_bound] with z hz
    exact (lintegral_mono fun y => hle (z, y)).trans hz
  · filter_upwards [habs.col_bound] with y hy
    exact (lintegral_mono fun z => hle (z, y)).trans hy

end GlobalSchurFinish

/-! ### Hook 1 Part G: `launchOp_congr_ae_of_eq_ae`, `build_sym6_schurOp`, and Hook 1 Closure -/

section GlobalGoodNormal

variable {K : ChartClass}

/-- Coordinate injection `ℂ →L[ℂ] Sym6` sending `a ↦ a • e_i`. -/
def sym6InjCLM (i : Fin 6) : ℂ →L[ℂ] Sym6 :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (EuclideanSpace.single i (1 : ℂ))

lemma sym6InjCLM_apply (i k : Fin 6) (a : ℂ) :
    (sym6InjCLM i a) k = if k = i then a else 0 := by
  simp [sym6InjCLM, EuclideanSpace.single_apply]

lemma norm_sym6InjCLM_le (i : Fin 6) : ‖sym6InjCLM i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
  simp only [sym6InjCLM, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, one_mul, le_refl]

/-- Lift a `6 × 6` family of Schur kernels on `μ` to a bounded operator on `Lp Sym6 2 μ`,
with `‖T‖ ≤ 36 * M` and pointwise a.e. coordinate formula
`(T f z) i = ∑ j : Fin 6, ∫ y, K i j (z, y) * f y j ∂μ`. -/
lemma build_sym6_schurOp {μ : Measure E3} [SigmaFinite μ]
    {Kmat : Fin 6 → Fin 6 → E3 × E3 → ℂ} {M : ℝ≥0}
    (hk : ∀ i j : Fin 6, BukhgeimCauchyTransform2D.IsSchurKernel μ (Kmat i j) M) :
    ∃ T : Lp Sym6 2 μ →L[ℂ] Lp Sym6 2 μ,
      ‖T‖ ≤ 36 * (M : ℝ) ∧
      ∀ (f : Lp Sym6 2 μ) (i : Fin 6), ∀ᵐ z ∂μ,
        ((T f : E3 → Sym6) z) i =
          ∑ j : Fin 6, ∫ y, Kmat i j (z, y) * ((f : E3 → Sym6) y) j ∂μ := by
  let S : Fin 6 → Fin 6 → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
    fun i j => BukhgeimCauchyTransform2D.schurOp (hk i j)
  let proj : Fin 6 → (Lp Sym6 2 μ →L[ℂ] Lp ℂ 2 μ) :=
    fun j => (EuclideanSpace.proj (𝕜 := ℂ) j).compLpL 2 μ
  let inj : Fin 6 → (Lp ℂ 2 μ →L[ℂ] Lp Sym6 2 μ) :=
    fun i => (sym6InjCLM i).compLpL 2 μ
  let T : Lp Sym6 2 μ →L[ℂ] Lp Sym6 2 μ :=
    ∑ i : Fin 6, ∑ j : Fin 6, (inj i).comp ((S i j).comp (proj j))
  refine ⟨T, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
    have hterm : ∀ i j : Fin 6,
        ‖((inj i).comp ((S i j).comp (proj j))) f‖ ≤ (M : ℝ) * ‖f‖ := fun i j => by
      simp only [ContinuousLinearMap.comp_apply]
      have h1 : ‖inj i (S i j (proj j f))‖ ≤ ‖sym6InjCLM i‖ * ‖S i j (proj j f)‖ :=
        ContinuousLinearMap.norm_compLp_le (sym6InjCLM i) (S i j (proj j f))
      have h2 : ‖S i j (proj j f)‖ ≤ (M : ℝ) * ‖proj j f‖ :=
        BukhgeimCauchyTransform2D.norm_schurApply_le (hk i j) (proj j f)
      have h3 : ‖proj j f‖ ≤ ‖EuclideanSpace.proj (𝕜 := ℂ) j‖ * ‖f‖ :=
        ContinuousLinearMap.norm_compLp_le (EuclideanSpace.proj (𝕜 := ℂ) j) f
      have hproj_le : ‖EuclideanSpace.proj (𝕜 := ℂ) j‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        simpa using PiLp.norm_apply_le v j
      have hinj_le : ‖sym6InjCLM i‖ ≤ 1 := norm_sym6InjCLM_le i
      calc ‖inj i (S i j (proj j f))‖
          ≤ 1 * ‖S i j (proj j f)‖ := h1.trans (mul_le_mul_of_nonneg_right hinj_le (norm_nonneg _))
        _ = ‖S i j (proj j f)‖ := one_mul _
        _ ≤ (M : ℝ) * ‖proj j f‖ := h2
        _ ≤ (M : ℝ) * (1 * ‖f‖) :=
            mul_le_mul_of_nonneg_left
              (h3.trans (mul_le_mul_of_nonneg_right hproj_le (norm_nonneg _))) M.2
        _ = (M : ℝ) * ‖f‖ := by ring
    have hsum : ‖T f‖ ≤ ∑ i : Fin 6, ∑ j : Fin 6, ‖((inj i).comp ((S i j).comp (proj j))) f‖ := by
      change ‖(∑ i : Fin 6, ∑ j : Fin 6, (inj i).comp ((S i j).comp (proj j))) f‖ ≤ _
      simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    calc ‖T f‖ ≤ ∑ _i : Fin 6, ∑ _j : Fin 6, ((M : ℝ) * ‖f‖) :=
          hsum.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j)
      _ = 36 * (M : ℝ) * ‖f‖ := by simp; ring
  · intro f i
    have hsum_ae : (T f : E3 → Sym6) =ᵐ[μ] fun z =>
        ∑ a : Fin 6, ∑ b : Fin 6, (((inj a) (S a b (proj b f)) : E3 → Sym6) z) := by
      have h1 : (T f : Lp Sym6 2 μ) =
          ∑ a : Fin 6, ∑ b : Fin 6, inj a (S a b (proj b f)) := by
        simp [T]
      rw [h1]
      have houter := Lp.coeFn_finset_sum (Finset.univ : Finset (Fin 6))
        (fun a => ∑ b : Fin 6, inj a (S a b (proj b f)))
      have hinner : ∀ a : Fin 6,
          ((∑ b : Fin 6, inj a (S a b (proj b f)) : Lp Sym6 2 μ) : E3 → Sym6) =ᵐ[μ]
            fun z => ∑ b : Fin 6, ((inj a (S a b (proj b f)) : E3 → Sym6) z) := fun a =>
        Lp.coeFn_finset_sum (Finset.univ : Finset (Fin 6)) (fun b => inj a (S a b (proj b f)))
      rw [← ae_all_iff] at hinner
      filter_upwards [houter, hinner] with z hz1 hz2
      rw [hz1, Finset.sum_apply]
      exact Finset.sum_congr rfl fun a _ => by simpa [Finset.sum_apply] using hz2 a
    have hcomp_ae : ∀ a b : Fin 6,
        ((inj a (S a b (proj b f)) : E3 → Sym6)) =ᵐ[μ]
          fun z => sym6InjCLM a (∫ y, Kmat a b (z, y) * ((f : E3 → Sym6) y) b ∂μ) := by
      intro a b
      have hinj_ae := (sym6InjCLM a).coeFn_compLpL 2 μ (S a b (proj b f))
      have hschur_ae := BukhgeimCauchyTransform2D.schurOp_ae_eq (hk a b) (proj b f)
      have hproj_ae := (EuclideanSpace.proj (𝕜 := ℂ) b).coeFn_compLpL 2 μ f
      filter_upwards [hinj_ae, hschur_ae] with z hz1 hz2
      rw [hz1, hz2]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hproj_ae] with y hy
      rw [hy]; rfl
    rw [← ae_all_iff] at hcomp_ae
    have hcomp_ae' : ∀ᵐ z ∂μ, ∀ a b : Fin 6,
        ((inj a (S a b (proj b f)) : E3 → Sym6) z) =
          sym6InjCLM a (∫ y, Kmat a b (z, y) * ((f : E3 → Sym6) y) b ∂μ) := by
      filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 fun b => hcomp_ae a b] with z hz
      exact hz
    filter_upwards [hsum_ae, hcomp_ae'] with z hz1 hz2
    rw [hz1]
    simp only [Finset.sum_apply, PiLp.sum_apply, hz2, sym6InjCLM_apply]
    have hcollapse : ∀ a : Fin 6,
        (∑ b : Fin 6, if i = a then ∫ y, Kmat a b (z, y) * ((f : E3 → Sym6) y) b ∂μ else 0) =
        if a = i then ∑ b : Fin 6, ∫ y, Kmat i b (z, y) * ((f : E3 → Sym6) y) b ∂μ else 0 := by
      intro a
      by_cases hai : a = i
      · subst hai; simp
      · have hia : i ≠ a := Ne.symm hai
        simp [hai, hia]
    simp_rw [hcollapse]
    simp

/-- A.e. representative invariance of `launchOp`: if `u₁ =ᵐ[c.ch.measureF 0] u₂` (for ANY functions
`u₁ u₂ : E3 → Sym6`, NOT assumed `StronglyMeasurable`!), then for every `z ∈ c.ch.region` with
`c.η ≤ etaKernel D hDR pkg`, `launchOp ... (fam.BF F u₁) z = launchOp ... (fam.BF F u₂) z`. -/
lemma launchOp_congr_ae_of_eq_ae (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (hχ : K.χ = χ₁) (pkg : CapExpPkg K) {c : ChartAt K} (hη : c.η ≤ etaKernel D hDR pkg)
    {fam : CurveFamily c.ch} (hfam : TrueFam K fam) (F : ℝ)
    {u₁ u₂ : E3 → Sym6} (hu_eq : u₁ =ᵐ[c.ch.measureF 0] u₂)
    {z : E3} (hz : z ∈ c.ch.region) :
    launchOp (wtPsi K c F) (launchP fam) (fun z' l θ => fam.BF F u₁ z' l θ) z =
      launchOp (wtPsi K c F) (launchP fam) (fun z' l θ => fam.BF F u₂ z' l θ) z := by
  have hη_can : c.η ≤ NormalCutFlowKernel3D.etaCanon D :=
    hη.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη_pkg : c.η ≤ pkg.η₁ :=
    hη.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hη_diam : c.η ≤ NormalCutFlowKernel3D.etaDiam K (min 1 (pkg.ρψ / 6)) :=
    hη.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hη_len : c.η ≤ (NormalCutFlowKernel3D.chord_arclength_le_sqrt_eta D hDR).choose_spec.2.choose :=
    hη.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hη_sq : c.η ≤ (NormalCutFlowKernel3D.safeExpRad pkg /
      (2 * (NormalCutFlowKernel3D.chord_arclength_le_sqrt_eta D hDR).choose)) ^ 2 :=
    hη.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ6_pos : 0 < min (1 : ℝ) (pkg.ρψ / 6) := lt_min one_pos (by have := pkg.hρψ; positivity)
  have hz1 : ‖z‖ ≤ 1 := (NormalCutFlowKernel3D.norm_le_half_of_etaDiam hρ6_pos hη_diam hz).trans
    (by linarith [min_le_left (1 : ℝ) (pkg.ρψ / 6)])
  have hreg_open : IsOpen c.ch.region :=
    (isOpen_lt continuous_const (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous).inter
      (isOpen_lt (PolarCapScatChart3D.contDiff_Ψ (n := 0)).continuous.norm continuous_const)
  have hreg_meas : MeasurableSet c.ch.region := hreg_open.measurableSet
  -- Extract a measurable null set `S ⊆ c.ch.region` with `volume S = 0` covering `{y ∈ region | u₁ y ≠ u₂ y}`
  have hmeas0 : c.ch.measureF 0 {y : E3 | u₁ y ≠ u₂ y} = 0 := by
    simpa [ae_iff] using hu_eq
  obtain ⟨S₀, hsub0, hS₀_meas, hS₀_null⟩ := exists_measurable_superset_of_null hmeas0
  set S : Set E3 := S₀ ∩ c.ch.region
  have hS_meas : MeasurableSet S := hS₀_meas.inter hreg_meas
  have hS_vol : volume S = 0 := by
    have hS_mu0 : c.ch.measureF 0 S = 0 :=
      measure_mono_null Set.inter_subset_left hS₀_null
    have hdens_meas : Measurable fun w : E3 => (c.ch.dens 0 w : ℝ≥0∞) := by
      have hw : Measurable fun w : E3 => c.ch.weight 0 w := by
        unfold ScatChart.weight
        exact ((PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.measurable).pow_const _
      exact ENNReal.continuous_coe.measurable.comp
        (Real.continuous_toNNReal.measurable.comp (hw.indicator hreg_meas))
    have hint0 : ∫⁻ y in S, (c.ch.dens 0 y : ℝ≥0∞) ∂volume = 0 := by
      simpa [ScatChart.measureF, withDensity_apply _ hS_meas] using hS_mu0
    have hae0 := (lintegral_eq_zero_iff hdens_meas).1 hint0
    have hae_false : ∀ᵐ y ∂(volume.restrict S), False := by
      filter_upwards [hae0, ae_restrict_mem hS_meas] with y hy0 hyS
      have h1 := xc_pow_four_mul_dens_zero hyS.2
      have hd0 : (c.ch.dens 0 y : ℝ) = 0 := by
        have : c.ch.dens 0 y = 0 := by exact_mod_cast hy0
        simp [this]
      rw [hd0, mul_zero] at h1
      exact zero_ne_one h1
    have h1 : (volume.restrict S) Set.univ = 0 := by
      rw [← measure_empty (μ := volume.restrict S)]
      exact measure_congr (by filter_upwards [hae_false] with y hy; exact hy.elim)
    simpa [Measure.restrict_apply_univ] using h1
  -- Apply two-sheet CoV with strictly positive amplitude `A_null` on `|l| < 1/4` and `g_null = 1_S`
  set d := scale c.rr c.d c.η z
  set e := expAt pkg c z
  set ψz := psiAt pkg c z
  set ρ₂ := NormalCutFlowKernel3D.safeExpRad pkg
  have hd_ne : ∀ idx : Fin 3, d idx ≠ 0 := fun idx =>
    PolarCapScatChart3D.scale_ne_zero c.s₀_pos hz.1.ne' idx
  let A_null : ℝ × ℝ × ℝ → ℝ := fun q => if |q.2.1| < 1 / 4 then rexp (-|q.2.2|) else 0
  let g_null : E3 → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hA_meas : Measurable A_null :=
    Measurable.ite (measurableSet_lt measurable_snd.fst.abs measurable_const)
      (Real.continuous_exp.measurable.comp measurable_snd.snd.abs.neg) measurable_const
  have hg_sm : StronglyMeasurable g_null := stronglyMeasurable_const.indicator hS_meas
  have hM_int : Integrable (fun q : ℝ × ℝ × ℝ =>
      if |q.2.1| < 1 / 4 then rexp (-q.2.2) else 0) LaunchKernelCoV3D.launchVol := by
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-π) π) :=
      integrableOn_const (by simp [Real.volume_Ioo])
    have h2 : Integrable (fun l : ℝ => if |l| < 1 / 4 then (1 : ℝ) else 0) := by
      have heq : (fun l : ℝ => if |l| < 1 / 4 then (1 : ℝ) else 0) =
          (Ioo (-1 / 4 : ℝ) (1 / 4)).indicator (fun _ => (1 : ℝ)) := by
        ext l; simp [Set.indicator, abs_lt]
      rw [heq]; exact (integrableOn_const (by simp [Real.volume_Ioo])).integrable_indicator
        measurableSet_Ioo
    have h3 : IntegrableOn (fun s : ℝ => rexp (-s)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).congr_fun
        (fun s _ => by ring_nf) measurableSet_Ioi
    exact (h1.integrable.mul_prod (h2.mul_prod h3.integrable)).congr
      (Filter.Eventually.of_forall fun q => by split_ifs <;> ring)
  have hpos_int : Integrable (fun q => A_null q • g_null (LaunchKernelCoV3D.curvePt d e q))
      (LaunchKernelCoV3D.launchVol.restrict (LaunchKernelCoV3D.nearDom d ρ₂)) := by
    have he_diff := fun w hw => (NormalCutFlowKernel3D.expAt_diff_and_det pkg c hη_pkg hz1
      (Metric.ball_subset_ball (min_le_left _ _) hw)).1
    refine hM_int.integrableOn.mono' (hA_meas.aestronglyMeasurable.smul
      (hg_sm.comp_aemeasurable (LaunchKernelCoV3D.aemeasurable_curvePt he_diff))) ?_
    filter_upwards [ae_restrict_of_ae (s := LaunchKernelCoV3D.nearDom d ρ₂)
      LaunchKernelCoV3D.ae_launchVol] with q hqvol
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul]
    have hg1 : |g_null (LaunchKernelCoV3D.curvePt d e q)| ≤ 1 := by
      dsimp only [g_null]; by_cases h : LaunchKernelCoV3D.curvePt d e q ∈ S <;> simp [h]
    have hA_nn : 0 ≤ A_null q := by dsimp only [A_null]; split_ifs <;> positivity
    calc |A_null q| * |g_null (LaunchKernelCoV3D.curvePt d e q)|
        ≤ A_null q * 1 := by rw [abs_of_nonneg hA_nn]; exact mul_le_mul_of_nonneg_left hg1 hA_nn
      _ = if |q.2.1| < 1 / 4 then rexp (-q.2.2) else 0 := by
          simp [A_null, abs_of_pos hqvol.2]
  have hneg_int : Integrable
      (fun q => A_null (LaunchKernelCoV3D.flipS q) •
        g_null (e (-KernelToBox3D.diagLin d (LaunchKernelCoV3D.launchPt q))))
      (LaunchKernelCoV3D.launchVol.restrict (LaunchKernelCoV3D.nearDom d ρ₂)) := by
    have he_diff' : ∀ w ∈ Metric.ball (0 : E3) ρ₂, DifferentiableAt ℝ (fun x => e (-x)) w :=
      fun w hw => (NormalCutFlowKernel3D.expAt_diff_and_det pkg c hη_pkg hz1
        (Metric.ball_subset_ball (min_le_left _ _) (by simpa using hw))).1.comp w
          differentiableAt_id.neg
    refine hM_int.integrableOn.mono'
      ((hA_meas.comp LaunchKernelCoV3D.measurable_flipS).aestronglyMeasurable.smul
        (hg_sm.comp_aemeasurable (LaunchKernelCoV3D.aemeasurable_curvePt he_diff'))) ?_
    filter_upwards [ae_restrict_of_ae (s := LaunchKernelCoV3D.nearDom d ρ₂)
      LaunchKernelCoV3D.ae_launchVol] with q hqvol
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul]
    have hg1 : |g_null (e (-KernelToBox3D.diagLin d (LaunchKernelCoV3D.launchPt q)))| ≤ 1 := by
      dsimp only [g_null]
      by_cases h : e (-KernelToBox3D.diagLin d (LaunchKernelCoV3D.launchPt q)) ∈ S <;> simp [h]
    have hA_nn : 0 ≤ A_null (LaunchKernelCoV3D.flipS q) := by
      dsimp only [A_null]; split_ifs <;> positivity
    calc |A_null (LaunchKernelCoV3D.flipS q)| *
          |g_null (e (-KernelToBox3D.diagLin d (LaunchKernelCoV3D.launchPt q)))|
        ≤ A_null (LaunchKernelCoV3D.flipS q) * 1 := by
          rw [abs_of_nonneg hA_nn]; exact mul_le_mul_of_nonneg_left hg1 hA_nn
      _ = if |q.2.1| < 1 / 4 then rexp (-q.2.2) else 0 := by
          simp [A_null, LaunchKernelCoV3D.flipS, abs_of_pos hqvol.2]
  have hcov := LaunchKernelCoV3D.integral_twoSheet_eq_launchKernel hd_ne
    (e := e) (ψz := ψz) (ρ := ρ₂)
    (fun w hw => (NormalCutFlowKernel3D.expAt_diff_and_det pkg c hη_pkg hz1
      (Metric.ball_subset_ball (min_le_left _ _) hw)).1)
    (fun w hw => (NormalCutFlowKernel3D.expAt_diff_and_det pkg c hη_pkg hz1
      (Metric.ball_subset_ball (min_le_left _ _) hw)).2.2)
    (fun w hw => NormalCutFlowKernel3D.psiAt_expAt pkg c hη_pkg hz1 hw)
    (NormalCutFlowKernel3D.measurable_psiAt pkg c hη_pkg hz1)
    hA_meas hg_sm hpos_int hneg_int
  have hrhs0 : ∫ y in e '' Metric.ball (0 : E3) ρ₂,
      LaunchKernelCoV3D.launchKernel d e ψz A_null y • g_null y = 0 := by
    have hzero_ae : ∀ᵐ y ∂volume, g_null y = 0 := by
      have : ∀ᵐ y ∂volume, y ∉ S := by rwa [ae_iff, Set.compl_setOf, Classical.not_not]
      filter_upwards [this] with y hy
      simp [g_null, Set.indicator_of_notMem hy]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_restrict_of_ae hzero_ae] with y hy
    simp [hy]
  rw [hrhs0] at hcov
  have hpos_nn : ∀ q, 0 ≤ A_null q • g_null (LaunchKernelCoV3D.curvePt d e q) := fun q => by
    rw [smul_eq_mul]
    have h1 : 0 ≤ A_null q := by dsimp only [A_null]; split_ifs <;> positivity
    have h2 : 0 ≤ g_null (LaunchKernelCoV3D.curvePt d e q) := by
      dsimp only [g_null]; by_cases h : LaunchKernelCoV3D.curvePt d e q ∈ S <;> simp [h]
    exact mul_nonneg h1 h2
  have hneg_nn : ∀ q, 0 ≤ A_null (LaunchKernelCoV3D.flipS q) •
      g_null (e (-KernelToBox3D.diagLin d (LaunchKernelCoV3D.launchPt q))) := fun q => by
    rw [smul_eq_mul]
    have h1 : 0 ≤ A_null (LaunchKernelCoV3D.flipS q) := by
      dsimp only [A_null]; split_ifs <;> positivity
    have h2 : 0 ≤ g_null (e (-KernelToBox3D.diagLin d (LaunchKernelCoV3D.launchPt q))) := by
      dsimp only [g_null]
      by_cases h : e (-KernelToBox3D.diagLin d (LaunchKernelCoV3D.launchPt q)) ∈ S <;> simp [h]
    exact mul_nonneg h1 h2
  have hIpos0 : ∫ q in LaunchKernelCoV3D.nearDom d ρ₂,
      A_null q • g_null (LaunchKernelCoV3D.curvePt d e q) ∂LaunchKernelCoV3D.launchVol = 0 := by
    have h1 := integral_nonneg hpos_nn
    have h2 := integral_nonneg hneg_nn
    linarith
  have hIneg0 : ∫ q in LaunchKernelCoV3D.nearDom d ρ₂,
      A_null (LaunchKernelCoV3D.flipS q) •
        g_null (e (-KernelToBox3D.diagLin d (LaunchKernelCoV3D.launchPt q)))
      ∂LaunchKernelCoV3D.launchVol = 0 := by
    have h1 := integral_nonneg hpos_nn
    have h2 := integral_nonneg hneg_nn
    linarith
  have hae_pos := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hpos_nn)
    hpos_int).1 hIpos0
  have hae_neg := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hneg_nn)
    hneg_int).1 hIneg0
  -- Transfer a.e. vanishing on `nearDom` to `∀ᵐ (l, θ) ∂(volume × volume.restrict (Ioc 0 (2π)))`,
  -- `∀ᵐ s ∂(volume.restrict (Ioi 0))`!
  have hae_both_ioo : ∀ᵐ q : ℝ × ℝ × ℝ ∂LaunchKernelCoV3D.launchVol,
      q ∈ LaunchKernelCoV3D.nearDom d ρ₂ →
        A_null q • g_null (LaunchKernelCoV3D.curvePt d e q) = 0 ∧
        A_null (LaunchKernelCoV3D.flipS q) •
          g_null (e (-KernelToBox3D.diagLin d (LaunchKernelCoV3D.launchPt q))) = 0 := by
    have h1 := (ae_restrict_iff' (LaunchKernelCoV3D.measurableSet_nearDom d ρ₂)).1 hae_pos
    have h2 := (ae_restrict_iff' (LaunchKernelCoV3D.measurableSet_nearDom d ρ₂)).1 hae_neg
    filter_upwards [h1, h2] with q hq1 hq2 hmem
    exact ⟨hq1 hmem, hq2 hmem⟩
  have hae_slice_ioo : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioo (-π) π)).prod volume),
      ∀ᵐ s : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
        (p.1, p.2, s) ∈ LaunchKernelCoV3D.nearDom d ρ₂ →
          A_null (p.1, p.2, s) • g_null (LaunchKernelCoV3D.curvePt d e (p.1, p.2, s)) = 0 ∧
          A_null (LaunchKernelCoV3D.flipS (p.1, p.2, s)) •
            g_null (e (-KernelToBox3D.diagLin d (LaunchKernelCoV3D.launchPt (p.1, p.2, s)))) = 0 := by
    have hmp := Measure.measurePreserving_prodAssoc (volume.restrict (Ioo (-π) π)) volume
      (volume.restrict (Ioi (0 : ℝ)))
    have h1 := hmp.quasiMeasurePreserving.ae (LaunchKernelCoV3D.launchVol_eq ▸ hae_both_ioo)
    exact Measure.ae_ae_of_ae_prod h1
  -- Shift `θ` from `Ioo (-π) π` to `Ioc 0 (2π)` and swap to `(l, θ)`
  have hae_slice_ioc : ∀ᵐ q : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioc (0 : ℝ) (2 * π)))),
      ∀ᵐ s : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
        (q.2, q.1, s) ∈ LaunchKernelCoV3D.nearDom d ρ₂ →
          A_null (q.2, q.1, s) • g_null (LaunchKernelCoV3D.curvePt d e (q.2, q.1, s)) = 0 ∧
          A_null (LaunchKernelCoV3D.flipS (q.2, q.1, s)) •
            g_null (e (-KernelToBox3D.diagLin d (LaunchKernelCoV3D.launchPt (q.2, q.1, s)))) = 0 := by
    have hshift : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume),
        ∀ᵐ s : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
          (p.1, p.2, s) ∈ LaunchKernelCoV3D.nearDom d ρ₂ →
            A_null (p.1, p.2, s) • g_null (LaunchKernelCoV3D.curvePt d e (p.1, p.2, s)) = 0 ∧
            A_null (LaunchKernelCoV3D.flipS (p.1, p.2, s)) •
              g_null (e (-KernelToBox3D.diagLin d (LaunchKernelCoV3D.launchPt (p.1, p.2, s)))) = 0 := by
      have hsplit_set : Ioc (0 : ℝ) (2 * π) = Ioc 0 π ∪ Ioc π (2 * π) :=
        (Set.Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos])).symm
      rw [hsplit_set, Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        Measure.add_prod, ae_add_measure_iff]
      refine ⟨?_, ?_⟩
      · have hle : (volume.restrict (Ioc (0 : ℝ) π)).prod volume ≤
            (volume.restrict (Ioo (-π) π)).prod volume := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact Measure.prod_mono (Measure.restrict_mono
            (Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl) le_rfl) le_rfl
        exact Measure.ae_mono hle hae_slice_ioo
      · have hmp_sub : MeasurePreserving (fun p : ℝ × ℝ => (p.1 - 2 * π, p.2))
            ((volume.restrict (Ioc π (2 * π))).prod volume)
            ((volume.restrict (Ioo (-π) 0)).prod volume) := by
          have h1 : MeasurePreserving (fun θ : ℝ => θ - 2 * π) (volume.restrict (Ioc π (2 * π)))
              (volume.restrict (Ioo (-π) 0)) := by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            have hsub := measurePreserving_sub_right volume (2 * π)
            have himg : (fun θ : ℝ => θ - 2 * π) ⁻¹' Ioo (-π) 0 = Ioo π (2 * π) := by
              ext θ; simp [mem_Ioo]
              exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
                fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
            simpa [himg] using hsub.restrict_preimage measurableSet_Ioo
          exact h1.prod (MeasurePreserving.id volume)
        have hle2 : (volume.restrict (Ioo (-π) 0)).prod volume ≤
            (volume.restrict (Ioo (-π) π)).prod volume :=
          Measure.prod_mono (Measure.restrict_mono
            (Set.Ioo_subset_Ioo le_rfl Real.pi_pos.le) le_rfl) le_rfl
        filter_upwards [hmp_sub.quasiMeasurePreserving.ae (Measure.ae_mono hle2 hae_slice_ioo)]
          with p hp
        simpa [Real.cos_sub_two_pi, Real.sin_sub_two_pi, A_null, LaunchKernelCoV3D.nearDom,
          LaunchKernelCoV3D.launchPt, LaunchKernelCoV3D.curvePt, LaunchKernelCoV3D.flipS,
          LaunchSphereCoV3D.lv] using hp
    exact (Measure.measurePreserving_swap (μ := volume)
      (ν := volume.restrict (Ioc (0 : ℝ) (2 * π)))).quasiMeasurePreserving.ae hshift
  -- Conclude equality of `launchOp` integrals via `integral_congr_ae`!
  unfold launchOp
  have hrest : volume.prod (volume.restrict (Ioc (0 : ℝ) (2 * π))) =
      volume.restrict (univ ×ˢ Ioc (0 : ℝ) (2 * π)) := by
    rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_restrict, Measure.restrict_univ]
  rw [hrest, ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)] at hae_slice_ioc
  refine integral_congr_ae ?_
  filter_upwards [hae_slice_ioc] with q hq
  by_cases hq2 : q.2 ∈ Ioc (0 : ℝ) (2 * π)
  · simp only [Set.indicator_of_mem hq2, one_smul]
    by_cases hwt0 : wtPsi K c F z q.1 q.2 = 0
    · simp [hwt0]
    · have hψ : psiCut cutEps q.1 ≠ 0 := psiCutWeight_ne_zero hwt0
      have hlt : |q.1| < 1 / 4 := by
        by_contra hge
        exact hψ (psiCut_eq_zero cutEps_pos (by unfold cutEps; linarith [not_lt.1 hge]))
      have hlam : q.1 ∈ Function.support K.χ := by
        rw [Function.mem_support, hχ, χ₁_ne_zero_iff]; linarith
      obtain ⟨a', b', ha'0, hb'0, hiff1, _, heq, hnorm⟩ :=
        NormalCutFlowKernel3D.trueFam_eq_canonicalGeo D hDR c hη_can hfam hz hlam
      have hlen := (NormalCutFlowKernel3D.chord_arclength_le_sqrt_eta D hDR).choose_spec.2.choose_spec.2.2
        c hη_len hz hlam ha'0 hb'0 hnorm
      have hclen_pos : 0 < (NormalCutFlowKernel3D.chord_arclength_le_sqrt_eta D hDR).choose :=
        (NormalCutFlowKernel3D.chord_arclength_le_sqrt_eta D hDR).choose_spec.1
      have hbound_rad : (NormalCutFlowKernel3D.chord_arclength_le_sqrt_eta D hDR).choose * √c.η < ρ₂ := by
        have hsq : √c.η ≤ ρ₂ / (2 * (NormalCutFlowKernel3D.chord_arclength_le_sqrt_eta D hDR).choose) := by
          calc √c.η ≤ √((ρ₂ / (2 * (NormalCutFlowKernel3D.chord_arclength_le_sqrt_eta D hDR).choose)) ^ 2) :=
                Real.sqrt_le_sqrt hη_sq
            _ = ρ₂ / (2 * (NormalCutFlowKernel3D.chord_arclength_le_sqrt_eta D hDR).choose) :=
                Real.sqrt_sq (by positivity)
        have hmul := (le_div_iff₀ (by positivity :
          (0 : ℝ) < 2 * (NormalCutFlowKernel3D.chord_arclength_le_sqrt_eta D hDR).choose)).1 hsq
        linarith
      -- From `hq ⟨mem_univ _, hq2⟩`, get `∀ᵐ t ∂volume`, `t ∈ Ioo a' b' → e (t • launchW) ∉ S`!
      have hs_pos : ∀ᵐ t : ℝ ∂volume, 0 < t →
          (q.2, q.1, t) ∈ LaunchKernelCoV3D.nearDom d ρ₂ →
          e (t • GeneralFamily3D.launchW c z q.1 q.2) ∉ S := by
        have h1 := (ae_restrict_iff' measurableSet_Ioi).1 (hq ⟨mem_univ _, hq2⟩)
        filter_upwards [h1] with t ht ht0 hmem
        have h0 := (ht ht0 hmem).1
        rw [smul_eq_mul] at h0
        have hApos : 0 < A_null (q.2, q.1, t) := by
          simp only [A_null, hlt, ite_true]; exact Real.exp_pos _
        have hg0 : g_null (LaunchKernelCoV3D.curvePt d e (q.2, q.1, t)) = 0 :=
          (mul_eq_zero.1 h0).resolve_left hApos.ne'
        have hpt : LaunchKernelCoV3D.curvePt d e (q.2, q.1, t) =
            e (t • GeneralFamily3D.launchW c z q.1 q.2) := by
          simp [LaunchKernelCoV3D.curvePt, LaunchKernelCoV3D.launchPt, map_smul,
            NormalCutFlowKernel3D.diagLin_scale_lv]
        rw [hpt] at hg0
        intro hmemS
        simp [g_null, Set.indicator_of_mem hmemS] at hg0
      have hs_neg : ∀ᵐ t : ℝ ∂volume, t < 0 →
          (q.2, q.1, -t) ∈ LaunchKernelCoV3D.nearDom d ρ₂ →
          e (t • GeneralFamily3D.launchW c z q.1 q.2) ∉ S := by
        have h1 := (ae_restrict_iff' measurableSet_Ioi).1 (hq ⟨mem_univ _, hq2⟩)
        have h2 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h1
        filter_upwards [h2] with t ht ht0 hmem
        have h0 := (ht (neg_pos.2 ht0) hmem).2
        rw [smul_eq_mul] at h0
        have hApos : 0 < A_null (LaunchKernelCoV3D.flipS (q.2, q.1, -t)) := by
          simp only [A_null, LaunchKernelCoV3D.flipS, hlt, ite_true]; exact Real.exp_pos _
        have hg0 : g_null (e (-KernelToBox3D.diagLin d (LaunchKernelCoV3D.launchPt (q.2, q.1, -t)))) = 0 :=
          (mul_eq_zero.1 h0).resolve_left hApos.ne'
        have hpt : -KernelToBox3D.diagLin d (LaunchKernelCoV3D.launchPt (q.2, q.1, -t)) =
            t • GeneralFamily3D.launchW c z q.1 q.2 := by
          simp [LaunchKernelCoV3D.launchPt, map_smul, NormalCutFlowKernel3D.diagLin_scale_lv]
        rw [hpt] at hg0
        intro hmemS
        simp [g_null, Set.indicator_of_mem hmemS] at hg0
      have ht_ne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
      have hBF_eq : fam.BF F u₁ z q.1 q.2 = fam.BF F u₂ z q.1 q.2 := by
        unfold CurveFamily.BF
        refine integral_congr_ae ?_
        filter_upwards [hs_pos, hs_neg, ht_ne0] with t htp htn ht0
        by_cases hmem : fam.γ z q.1 q.2 t ∈ c.ch.region
        · have hab : t ∈ Ioo a' b' := (hiff1 t).1 hmem
          have hrad : ‖t • GeneralFamily3D.launchW c z q.1 q.2‖ < ρ₂ :=
            (hlen t hab).trans_lt hbound_rad
          have hγeq : fam.γ z q.1 q.2 t = e (t • GeneralFamily3D.launchW c z q.1 q.2) := by
            rw [(heq t hab).1]
            exact NormalCutFlowKernel3D.canonicalGeo_eq_expMap D pkg c ⟨hη_can, hη_pkg⟩ hz1
              (hrad.trans_le (min_le_left _ _))
          have hnotS : fam.γ z q.1 q.2 t ∉ S := by
            rw [hγeq]
            rcases lt_or_gt_of_ne ht0 with hneg | hpos
            · refine htn hneg ?_
              have : ‖(-t) • KernelToBox3D.diagLin d (LaunchSphereCoV3D.lv q.1 q.2)‖ < ρ₂ := by
                rw [neg_smul, norm_neg, NormalCutFlowKernel3D.diagLin_scale_lv]; exact hrad
              simpa [LaunchKernelCoV3D.nearDom, LaunchKernelCoV3D.launchPt, Metric.mem_ball,
                dist_zero_right, map_smul] using this
            · refine htp hpos ?_
              have : ‖t • KernelToBox3D.diagLin d (LaunchSphereCoV3D.lv q.1 q.2)‖ < ρ₂ := by
                rw [NormalCutFlowKernel3D.diagLin_scale_lv]; exact hrad
              simpa [LaunchKernelCoV3D.nearDom, LaunchKernelCoV3D.launchPt, Metric.mem_ball,
                dist_zero_right, map_smul] using this
          have hu12 : u₁ (fam.γ z q.1 q.2 t) = u₂ (fam.γ z q.1 q.2 t) := by
            by_contra hne
            exact hnotS ⟨hsub0 hne, hmem⟩
          rw [hu12]
        · simp [Set.indicator_of_notMem hmem]
      rw [hBF_eq]
  · simp [Set.indicator_of_notMem hq2]

/-- **Complete Hook 1 Implementation**: constructs `η_g = etaGlobalSchur D hDR pkg`, pointwise decay
constants `(A₀, A₁, c_dec)`, and for every `c.η ≤ η_g` and `TrueFam K fam` builds the Schur
operator `T : c.ch.L2F K.r →L[ℂ] c.ch.L2F K.r` satisfying `GoodNormal` and the exact kernel formula. -/
theorem global_decay_and_schur_impl (hr : K.r = 0) (hχ : K.χ = χ₁)
    (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁) (pkg : CapExpPkg K)
    {F : ℝ} (hF : 1 ≤ F) :
    ∃ (η_g : ℝ) (hηg : 0 < η_g) (A₀ A₁ c_dec : ℝ),
      η_g ≤ min (etaKernel D hDR pkg) (etaBend D) ∧
      0 < A₀ ∧ 0 < A₁ ∧ 0 < c_dec ∧
      ∀ (c : ChartAt K), c.η ≤ η_g →
        (∀ z ∈ c.ch.region, ∀ y ∈ c.ch.region, z ≠ y → ∀ i j : Fin 6,
          kernelTrueAbs pkg c F z y i j ≤
            A₀ * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
              rexp (-c_dec * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 ∧
          (kernelTrueAbs pkg c F z y i j ≠ 0 → xc c.rr c.d c.η z ≤ 2 * xc c.rr c.d c.η y)) ∧
        (∀ fam : CurveFamily c.ch, TrueFam K fam →
          ∃ T : c.ch.L2F K.r →L[ℂ] c.ch.L2F K.r,
            GoodNormal c F fam (wtPsi K c F) T ∧
            ∀ (u : c.ch.L2F K.r) (i : Fin 6),
              ∀ᵐ z ∂c.ch.measureF K.r,
                ((T u : E3 → Sym6) z) i =
                  ∑ j : Fin 6, ∫ y in c.ch.region,
                    ((kernelTrue pkg c F z y i j : ℝ) : ℂ) * ((u : E3 → Sym6) y) j) := by
  subst hr
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF
  set κ_min := famMD D
  have hκ_pos : 0 < κ_min := famMD_pos D
  set C_v := 2 * rhoHi K * (1 / (2 * K.rlo) + 8 * pkg.M₂)
  set c_raw := √(F * κ_min) / 2
  have hc_raw : 0 < c_raw := by positivity
  set C_poly := 2 * (1 + 32 + 2 * C_v ^ 2) * (1 + (2 / (c_raw / 4)) ^ 2)
  set C_amp := (rexp (1 / (2 * κ_min)) / κ_min) * rexp 1 * 3 * C_poly
  set c_dec := c_raw / 4
  set A₀ := 21 * (25 / 16 : ℝ) * (2 * C_amp)
  have hA₀ : 0 < A₀ := by
    have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; positivity
  have hc_dec : 0 < c_dec := by positivity
  obtain ⟨C_S, _, hSchur⟩ := isSchurKernel_kernelTrueCut D hDR pkg hF
  refine ⟨etaGlobalSchur D hDR pkg, etaGlobalSchur_pos D hDR pkg, A₀, 1, c_dec,
    (min_le_left _ _).trans (min_le_left _ _), hA₀, one_pos, hc_dec, fun c hη => ⟨?_, ?_⟩⟩
  · intro z hz y hy hne i j
    have hηD : c.η ≤ etaGlobalDecay D hDR pkg := hη.trans (min_le_left _ _)
    have hdec := kernelTrueAbs_decay_all D hDR pkg hF hηD hz hy hne i j
    exact ⟨hdec.1, fun h0 => (hdec.2.1 h0).1⟩
  · intro fam hfam
    have hηD : c.η ≤ etaGlobalDecay D hDR pkg := hη.trans (min_le_left _ _)
    have hηK : c.η ≤ etaKernel D hDR pkg := (hηD.trans (min_le_left _ _)).trans (min_le_left _ _)
    have hS_abs : ∀ i j : Fin 6,
        BukhgeimCauchyTransform2D.IsSchurKernel (c.ch.measureF 0)
          (kernelTrueAbsCut pkg c F 0 i j)
          (Real.toNNReal (C_S * rexp (-(c_dec / 2) * 0))) :=
      fun i j => (hSchur c hη 0 le_rfl i j).1
    have hS_signed : ∀ i j : Fin 6,
        BukhgeimCauchyTransform2D.IsSchurKernel (c.ch.measureF 0)
          (kernelTrueCut pkg c F 0 i j)
          (Real.toNNReal (C_S * rexp (-(c_dec / 2) * 0))) :=
      fun i j => (hSchur c hη 0 le_rfl i j).2
    obtain ⟨T, _, hT_ae⟩ := build_sym6_schurOp hS_signed
    have hreg_open : IsOpen c.ch.region :=
      (isOpen_lt continuous_const (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous).inter
        (isOpen_lt (PolarCapScatChart3D.contDiff_Ψ (n := 0)).continuous.norm continuous_const)
    have hreg_meas : MeasurableSet c.ch.region := hreg_open.measurableSet
    have hdens_meas : Measurable fun w : E3 => (c.ch.dens 0 w : ℝ≥0∞) := by
      have hw : Measurable fun w : E3 => c.ch.weight 0 w := by
        unfold ScatChart.weight
        exact ((PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.measurable).pow_const _
      exact ENNReal.continuous_coe.measurable.comp
        (Real.continuous_toNNReal.measurable.comp (hw.indicator hreg_meas))
    have hae_reg : ∀ᵐ z ∂c.ch.measureF 0, z ∈ c.ch.region := by
      have h0 : c.ch.measureF 0 c.ch.regionᶜ = 0 := by
        unfold ScatChart.measureF
        rw [withDensity_apply _ hreg_meas.compl]
        refine setLIntegral_eq_zero hreg_meas.compl fun y hy => ?_
        simp [ScatChart.dens, Set.indicator_of_notMem hy]
      simpa [ae_iff] using h0
    -- Helper converting `∫ y, kernelTrueCut (z, y) * v y ∂μ₀` to `∫ y in region, kernelTrue z y * v y`
    have hkern_eq : ∀ (z : E3) (hz : z ∈ c.ch.region) (i j : Fin 6) (v : E3 → ℂ),
        ∫ y, kernelTrueCut pkg c F 0 i j (z, y) * v y ∂c.ch.measureF 0 =
          ∫ y in c.ch.region, ((kernelTrue pkg c F z y i j : ℝ) : ℂ) * v y := by
      intro z hz i j v
      unfold ScatChart.measureF
      rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
        (Filter.Eventually.of_forall fun _ => ENNReal.coe_lt_top)]
      rw [← integral_indicator hreg_meas]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ c.ch.region
      · rw [Set.indicator_of_mem hy]
        have hdsc0 : 0 ≤ dscLaunch pkg c z y := dscLaunch_nonneg pkg c z y
        simp only [kernelTrueCut, hz, hy, hdsc0, and_self, ite_true, ENNReal.coe_toReal,
          Complex.real_smul]
        have h1 : ((c.ch.dens 0 y : ℝ) : ℂ) * ((xc c.rr c.d c.η y ^ 4 : ℝ) : ℂ) = 1 := by
          exact_mod_cast (mul_comm _ _).trans (xc_pow_four_mul_dens_zero hy)
        push_cast
        calc ((c.ch.dens 0 y : ℝ) : ℂ) *
              (((kernelTrue pkg c F z y i j : ℝ) : ℂ) * ((xc c.rr c.d c.η y ^ 4 : ℝ) : ℂ) * v y)
            = (((c.ch.dens 0 y : ℝ) : ℂ) * ((xc c.rr c.d c.η y ^ 4 : ℝ) : ℂ)) *
                (((kernelTrue pkg c F z y i j : ℝ) : ℂ) * v y) := by ring
          _ = ((kernelTrue pkg c F z y i j : ℝ) : ℂ) * v y := by rw [h1, one_mul]
      · rw [Set.indicator_of_notMem hy]
        simp [kernelTrueCut, hy]
    have hT_formula : ∀ (u : c.ch.L2F 0) (i : Fin 6), ∀ᵐ z ∂c.ch.measureF 0,
        ((T u : E3 → Sym6) z) i =
          ∑ j : Fin 6, ∫ y in c.ch.region,
            ((kernelTrue pkg c F z y i j : ℝ) : ℂ) * ((u : E3 → Sym6) y) j := by
      intro u i
      filter_upwards [hT_ae u i, hae_reg] with z hz_eq hz_mem
      rw [hz_eq]
      exact Finset.sum_congr rfl fun j _ => hkern_eq z hz_mem i j (fun y => ((u : E3 → Sym6) y) j)
    refine ⟨T, ?_, hT_formula⟩
    -- Prove `GoodNormal c F fam (wtPsi K c F) T`!
    intro f u hfu
    set u' : E3 → Sym6 := (Lp.aestronglyMeasurable f).mk f
    have hu'_sm : StronglyMeasurable u' := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
    have hf_u' : (f : E3 → Sym6) =ᵐ[c.ch.measureF 0] u' := (Lp.aestronglyMeasurable f).ae_eq_mk
    have hu'_u : u' =ᵐ[c.ch.measureF 0] u := hf_u'.symm.trans hfu
    -- Integrability of `kernelTrueAbs * ‖u' y j‖` on `c.ch.region` for a.e. `z ∂μ₀` via `hS_abs`!
    have habs_ae : ∀ᵐ z ∂c.ch.measureF 0, ∀ i j : Fin 6,
        IntegrableOn (fun y => kernelTrueAbs pkg c F z y i j * ‖u' y j‖) c.ch.region := by
      have hsec : ∀ i j : Fin 6, ∀ᵐ z ∂c.ch.measureF 0,
          Integrable (fun y => kernelTrueAbsCut pkg c F 0 i j (z, y) * u' y j) (c.ch.measureF 0) := by
        intro i j
        have hcomp_lp : MemLp (fun y => u' y j) 2 (c.ch.measureF 0) := by
          have hf_lp := Lp.memLp f
          have hj_lp : MemLp (fun y => ((f : E3 → Sym6) y) j) 2 (c.ch.measureF 0) :=
            (EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp hf_lp
          exact hj_lp.ae_eq (by filter_upwards [hf_u'] with y hy; rw [hy])
        exact BukhgeimCauchyTransform2D.ae_integrable_section_of_isSchurKernel (hS_abs i j)
          hcomp_lp.aestronglyMeasurable hcomp_lp.eLpNorm_lt_top
      filter_upwards [hae_reg, ae_all_iff.2 fun i => ae_all_iff.2 fun j => hsec i j]
        with z hz_mem hz_int i j
      have hnorm_int : Integrable (fun y => ‖kernelTrueAbsCut pkg c F 0 i j (z, y) * u' y j‖)
          (c.ch.measureF 0) := (hz_int i j).norm
      unfold ScatChart.measureF at hnorm_int
      rw [integrable_withDensity_iff_integrable_smul' hdens_meas
        (Filter.Eventually.of_forall fun _ => ENNReal.coe_lt_top)] at hnorm_int
      have hcongr : Integrable (c.ch.region.indicator
          (fun y => kernelTrueAbs pkg c F z y i j * ‖u' y j‖)) volume := by
        refine hnorm_int.congr (Filter.Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ c.ch.region
        · rw [Set.indicator_of_mem hy]
          have hdsc0 : 0 ≤ dscLaunch pkg c z y := dscLaunch_nonneg pkg c z y
          have hka_nn : 0 ≤ kernelTrueAbs pkg c F z y i j :=
            (abs_nonneg _).trans (abs_kernelTrue_le_kernelTrueAbs pkg c F z y i j)
          simp only [kernelTrueAbsCut, hz_mem, hy, hdsc0, and_self, ite_true, ENNReal.coe_toReal,
            smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg hka_nn, abs_of_pos (pow_pos hy.1 4)]
          have h1 := xc_pow_four_mul_dens_zero hy
          calc (c.ch.dens 0 y : ℝ) *
                (kernelTrueAbs pkg c F z y i j * xc c.rr c.d c.η y ^ 4 * ‖u' y j‖)
              = (xc c.rr c.d c.η y ^ 4 * (c.ch.dens 0 y : ℝ)) *
                  (kernelTrueAbs pkg c F z y i j * ‖u' y j‖) := by ring
            _ = kernelTrueAbs pkg c F z y i j * ‖u' y j‖ := by rw [h1, one_mul]
        · rw [Set.indicator_of_notMem hy]
          simp [kernelTrueAbsCut, hy]
      exact (integrable_indicator_iff hreg_meas).1 hcongr
    have hT_all : ∀ᵐ z ∂c.ch.measureF 0, ∀ i : Fin 6,
        ((T f : E3 → Sym6) z) i =
          ∑ j : Fin 6, ∫ y in c.ch.region,
            ((kernelTrue pkg c F z y i j : ℝ) : ℂ) * ((f : E3 → Sym6) y) j :=
      ae_all_iff.2 fun i => hT_formula f i
    -- Transfer `f =ᵐ u'` inside the `c.ch.region` integral!
    have hfu'_vol : (f : E3 → Sym6) =ᵐ[volume.restrict c.ch.region] u' := by
      have h0 : c.ch.measureF 0 {y : E3 | (f : E3 → Sym6) y ≠ u' y} = 0 := by
        simpa [ae_iff] using hf_u'
      obtain ⟨S₀, hsub0, hS₀_meas, hS₀_null⟩ := exists_measurable_superset_of_null h0
      have hS_vol : volume (S₀ ∩ c.ch.region) = 0 := by
        have hS_mu0 : c.ch.measureF 0 (S₀ ∩ c.ch.region) = 0 :=
          measure_mono_null Set.inter_subset_left hS₀_null
        have hint0 : ∫⁻ y in S₀ ∩ c.ch.region, (c.ch.dens 0 y : ℝ≥0∞) ∂volume = 0 := by
          simpa [ScatChart.measureF, withDensity_apply _ (hS₀_meas.inter hreg_meas)] using hS_mu0
        have hae0 := (lintegral_eq_zero_iff hdens_meas).1 hint0
        have hae_false : ∀ᵐ y ∂(volume.restrict (S₀ ∩ c.ch.region)), False := by
          filter_upwards [hae0, ae_restrict_mem (hS₀_meas.inter hreg_meas)] with y hy0 hyS
          have h1 := xc_pow_four_mul_dens_zero hyS.2
          have hd0 : (c.ch.dens 0 y : ℝ) = 0 := by
            have : c.ch.dens 0 y = 0 := by exact_mod_cast hy0
            simp [this]
          rw [hd0, mul_zero] at h1
          exact zero_ne_one h1
        have h1 : (volume.restrict (S₀ ∩ c.ch.region)) Set.univ = 0 := by
          rw [← measure_empty (μ := volume.restrict (S₀ ∩ c.ch.region))]
          exact measure_congr (by filter_upwards [hae_false] with y hy; exact hy.elim)
        simpa [Measure.restrict_apply_univ] using h1
      have hnotS : ∀ᵐ y ∂volume, y ∉ S₀ ∩ c.ch.region := by
        rwa [ae_iff, Set.compl_setOf, Classical.not_not]
      filter_upwards [ae_restrict_of_ae hnotS, ae_restrict_mem hreg_meas] with y hy_not hy_reg
      by_contra hne
      exact hy_not ⟨hsub0 hne, hy_reg⟩
    filter_upwards [hae_reg, hT_all, habs_ae] with z hz_mem hz_T hz_abs
    ext i
    rw [hz_T i, ← launchOp_congr_ae_of_eq_ae D hDR hχ pkg hηK hfam F hu'_u hz_mem,
      NormalCutFlowKernel3D.launchOp_eq_global_kernel D hDR hχ pkg c hηK hfam F hu'_sm hz_mem
        hz_abs i]
    refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
    filter_upwards [hfu'_vol] with y hy
    rw [hy]

end GlobalGoodNormal

end MathlibExt.Analysis.Scattering.NormalCutGlobalSchur3D
