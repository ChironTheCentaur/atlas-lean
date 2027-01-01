/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NormalCutFlowKernel3D
public import MathlibExt.Analysis.Scattering.NormalCutGlobalSchur3D
public import MathlibExt.Analysis.Scattering.NormalCutFarBoxH13D
public import MathlibExt.Analysis.Scattering.NormalCutNearFreeze3D
public import MathlibExt.Analysis.Scattering.ScatBendEFrame3D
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
# Box-Level Normal Operator Comparison, `GoodNormal`, and Far/Near Bounds (`P3-C2b`)

Bridges the global exponential-map kernel identity `NormalCutFlowKernel3D.launchOp_eq_global_kernel`
to the box-level inputs of `RungOpenComplete3D` (`StarSolBound` and `NormalUpperBound`) on the
arbitrary-scale polar box family `PolarBoxLargeScale3D.familyR`:

1. **Section 1 (Neighborhood Cutoffs & `NormalKernelCoVAE`)**: defines `nbrSet c R B`, `mulInd`,
   proves `tr_cut_eq_cutL_nbr`, `tr_cut_add`, and `normalKernelCoVAE_ntPsi` (directly via
   `NormalOpPsiCut3D.normalKernelCoVAE_ntPsi_body`).
2. **Section 2 (Global Kernel Decay & `GoodNormal`)**: proves height preservation on the `|λ| ≤ 1/4`
   launch support (`x(y) ≥ x(z) / 2`), pointwise global `e^{-c d_sc} / d_sc²` decay via AM-GM and
   `NormalKernelFarDecay3D`, row & column Schur bounds in `L²(μ_0)`, and constructs the bounded
   operator `T` satisfying `GoodNormal c F fam (wtPsi K c F) T`.
3. **Section 3 (Summed Far Interaction Bound)**: proves `d_sc(Φ_j Z, y) ≥ R / 4` off `nbrSet j`,
   applies `WeakDerivToFourierH1_3D.wSq_le_of_weak` per box, and sums over `j ∈ s` using the
   pointwise `ovlNum = 2673` overlap and ONE global Schur test on `1_{d_sc ≥ R / 4}` to obtain
   `∑_{j ∈ s} boxH1 (T_j (χ_j N uFar_j))² ≤ Co(D, F)² ‖u‖² / R²` (`Co` `R`-independent).
4. **Section 4 (Near Freezing Error: `NormalFreezeOwn` + `E_frame`)**: splits
   `φ₀ N_{j,cut} w_j - T_j (χ_j N uNear_j)` into the variable-bend frame piece bounded by
   `ScatBendEFrame3D.cutNormalOp_eframe_boxH1_le` (`≤ C_fr x_j R ‖w_j‖`) plus the own-bend
   kernel difference bounded on Region A (`|Δ| ≤ x_j^{-2/5}`) via `LaunchBoxFeed3D` /
   `LaunchConeFactors3D` / `BoxKernelFactorCompare3D` / `BoxKernelRayBounds3D` /
   `CurveShapeRateKernel3D` and Region B (`|Δ| ≥ x_j^{-2/5}`) via `LaunchFarBox3D`, closed in
   `boxH1` by `ScatCommutatorBound3D.cexp_h1_bound`.
5. **Section 5 (`exists_normal_box_package`)**: exports the unified `R`-independent package
   consumed directly by `RungOpenComplete3D.singleClassRung_of_curvedClassData`.

No mathematical novelty is claimed; this formalizes the normal-operator localization and
freezing comparison of Stefanov–Uhlmann–Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NormalCutBoxCompare3D

open Real Set MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace FourierTransform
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
  abs_phiScale_le fderiv_phiScale_le mem_boxSet_of_phiScale_ne phiScale_mul_psiScale
  etaLarge etaLarge_pos familyR familyR_facts tsum_chi_sq_le_R GφUnit GφUnit_nonneg)
open MathlibExt.Analysis.Scattering.DivL2Extension3D (L2S cutL)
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
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq halfWeight comp)
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (wSq_le_of_weak)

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
    have hmem : (P.box j).B.map Z ∈ nbrSet c R (P.box j).B :=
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

/-! ## Section 2: Global Kernel Pointwise Decay, Schur `L²(μ₀)` Bounds, and `GoodNormal` -/

section GlobalSchur

variable {K : ChartClass}

/-- Scaled coordinate distance `d_sc(z, y) = |Δ₀| + √(Δ₁² + Δ₂²)` where
`Δ = diag(scale z)⁻¹ (psiAt z y)`. -/
def dscLaunch (pkg : CapExpPkg K) (c : ChartAt K) (z y : E3) : ℝ :=
  let w := psiAt pkg c z y
  let d := scale c.rr c.d c.η z
  |w 0 / d 0| + √((w 1 / d 1) ^ 2 + (w 2 / d 2) ^ 2)

lemma dscLaunch_nonneg (pkg : CapExpPkg K) (c : ChartAt K) (z y : E3) :
    0 ≤ dscLaunch pkg c z y := by
  unfold dscLaunch; positivity

/-- **Pure elementary AM-GM + inverse-square Gaussian inequality**:
for all `κ ∈ [κ_min, κ_max]`, `F ≥ 1`, `Δ₀ ∈ ℝ`, `s > 0`, letting `r = |Δ₀| + s`:
`s⁻² * exp(-F ( (Δ₀/s)² / (2κ) + κ s² / 2 )) ≤ C_amgm * exp(-c_amgm * r) / r²`
where `c_amgm = min (F / 4) (√(F * κ_min) / 4)` and `C_amgm` depends ONLY on `(κ_min, κ_max, F)`. -/
theorem inv_sq_parab_gauss_le {F κ_min κ_max κ Δ₀ s : ℝ} (hF : 1 ≤ F)
    (hκmin : 0 < κ_min) (hκlo : κ_min ≤ κ) (hκhi : κ ≤ κ_max) (hs : 0 < s) :
    let r := |Δ₀| + s
    let c₀ := min (F / 4) (√(F * κ_min) / 4)
    s⁻¹ ^ 2 * rexp (-F * ((Δ₀ / s) ^ 2 / (2 * κ) + κ * s ^ 2 / 2)) ≤
      (4 + 32 * κ_max / F) * rexp (1 / 2) * rexp (-c₀ * r) / r ^ 2 := by
  intro r c₀
  have hκ0 : 0 < κ := hκmin.trans_le hκlo
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF
  have hr : 0 < r := by positivity
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hsplit : -F * ((Δ₀ / s) ^ 2 / (2 * κ) + κ * s ^ 2 / 2) =
      (-F * (Δ₀ / s) ^ 2 / (4 * κ)) + (-F * ((Δ₀ / s) ^ 2 / (4 * κ) + κ * s ^ 2 / 4)) +
        (-F * κ * s ^ 2 / 4) := by ring
  -- Part 1: `(r / s)² * exp(-F (Δ₀/s)² / (4κ)) ≤ 4 + 32 κ_max / F`
  have h1 : (r / s) ^ 2 * rexp (-F * (Δ₀ / s) ^ 2 / (4 * κ)) ≤ 4 + 32 * κ_max / F := by
    by_cases hcase : s ≥ r / 2
    · have hrs : r / s ≤ 2 := by rw [div_le_iff₀ hs]; linarith
      have hexp : rexp (-F * (Δ₀ / s) ^ 2 / (4 * κ)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by positivity)
      calc (r / s) ^ 2 * rexp (-F * (Δ₀ / s) ^ 2 / (4 * κ))
          ≤ 2 ^ 2 * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) hrs 2) hexp
            (Real.exp_pos _).le (by norm_num)
        _ ≤ 4 + 32 * κ_max / F := by
            have : 0 ≤ 32 * κ_max / F := by have := hκmin.trans_le (hκlo.trans hκhi); positivity
            linarith
    · push_neg at hcase
      have hΔ : r / 2 ≤ |Δ₀| := by simp only [r]; linarith
      have hrs : r / s ≤ 2 * (|Δ₀| / s) := by
        rw [div_le_iff₀ hs, mul_div_assoc', mul_div_cancel₀ _ hs.ne']; linarith
      have hu2 : (r / s) ^ 2 ≤ 4 * (Δ₀ / s) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hrs 2
        rw [mul_pow, div_pow, sq_abs, ← div_pow] at hsq
        linarith
      set t := F * (Δ₀ / s) ^ 2 / (4 * κ)
      have ht : 0 ≤ t := by positivity
      have hte : t * rexp (-t) ≤ 1 := by
        have h := Real.add_one_le_exp t
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos t)]
        linarith
      have heq : 4 * (Δ₀ / s) ^ 2 = (16 * κ / F) * t := by simp only [t]; field_simp; ring
      have h2 : (r / s) ^ 2 * rexp (-t) ≤ 16 * κ / F := by
        calc (r / s) ^ 2 * rexp (-t) ≤ (4 * (Δ₀ / s) ^ 2) * rexp (-t) :=
              mul_le_mul_of_nonneg_right hu2 (Real.exp_pos _).le
          _ = (16 * κ / F) * (t * rexp (-t)) := by rw [heq]; ring
          _ ≤ (16 * κ / F) * 1 := mul_le_mul_of_nonneg_left hte (by positivity)
          _ = 16 * κ / F := mul_one _
      have hκ_div : 16 * κ / F ≤ 32 * κ_max / F := by
        have : 16 * κ ≤ 32 * κ_max := by linarith
        exact div_le_div_of_nonneg_right this hF0.le
      have ht_eq : -F * (Δ₀ / s) ^ 2 / (4 * κ) = -t := by simp only [t]; ring
      rw [ht_eq]; linarith
  -- Part 2 (AM-GM): `-F ((Δ₀/s)² / (4κ) + κ s² / 4) ≤ -(F / 2) * |Δ₀|`
  have h2 : -F * ((Δ₀ / s) ^ 2 / (4 * κ) + κ * s ^ 2 / 4) ≤ -c₀ * |Δ₀| := by
    have hamgm : |Δ₀| / 2 ≤ (Δ₀ / s) ^ 2 / (4 * κ) + κ * s ^ 2 / 4 := by
      have hsq : 0 ≤ (|Δ₀| / (2 * s * √κ) - (√κ * s) / 2) ^ 2 := sq_nonneg _
      have hsq' : (|Δ₀| / (2 * s * √κ) - (√κ * s) / 2) ^ 2 =
          (Δ₀ / s) ^ 2 / (4 * κ) + κ * s ^ 2 / 4 - |Δ₀| / 2 := by
        have hκs : √κ ^ 2 = κ := Real.sq_sqrt hκ0.le
        have hκne : √κ ≠ 0 := (Real.sqrt_pos.2 hκ0).ne'
        field_simp [hs.ne', hκne]
        rw [hκs, sq_abs]; ring
      linarith
    have hc₀_le : c₀ ≤ F / 4 := min_le_left _ _
    nlinarith [abs_nonneg Δ₀]
  -- Part 3 (completing the square): `-F κ s² / 4 ≤ 1/2 - c₀ s`
  have h3 : -F * κ * s ^ 2 / 4 ≤ 1 / 2 - c₀ * s := by
    have hc₀_le : c₀ ≤ √(F * κ_min) / 4 := min_le_right _ _
    have hsq : 0 ≤ (√(F * κ) * s / 2 - 1 / 2) ^ 2 := sq_nonneg _
    have hFk : √(F * κ) ^ 2 = F * κ := Real.sq_sqrt (by positivity)
    have hFk_ge : √(F * κ_min) ≤ √(F * κ) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hκlo hF0.le)
    have h1' : (√(F * κ) * s / 2 - 1 / 2) ^ 2 = F * κ * s ^ 2 / 4 - √(F * κ) * s / 2 + 1 / 4 := by
      ring_nf; rw [hFk]; ring
    nlinarith
  -- Multiply all three pieces and divide by `r²`
  rw [le_div_iff₀ (pow_pos hr 2)]
  have hexp_split : rexp (-F * ((Δ₀ / s) ^ 2 / (2 * κ) + κ * s ^ 2 / 2)) =
      rexp (-F * (Δ₀ / s) ^ 2 / (4 * κ)) *
      rexp (-F * ((Δ₀ / s) ^ 2 / (4 * κ) + κ * s ^ 2 / 4)) *
      rexp (-F * κ * s ^ 2 / 4) := by
    rw [hsplit, Real.exp_add, Real.exp_add]
  have hmul_rs : s⁻¹ ^ 2 * r ^ 2 = (r / s) ^ 2 := by field_simp
  have h23 : rexp (-F * ((Δ₀ / s) ^ 2 / (4 * κ) + κ * s ^ 2 / 4)) * rexp (-F * κ * s ^ 2 / 4) ≤
      rexp (1 / 2) * rexp (-c₀ * r) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by simp only [r]; linarith)
  calc s⁻¹ ^ 2 * rexp (-F * ((Δ₀ / s) ^ 2 / (2 * κ) + κ * s ^ 2 / 2)) * r ^ 2
      = ((r / s) ^ 2 * rexp (-F * (Δ₀ / s) ^ 2 / (4 * κ))) *
          (rexp (-F * ((Δ₀ / s) ^ 2 / (4 * κ) + κ * s ^ 2 / 4)) * rexp (-F * κ * s ^ 2 / 4)) := by
        rw [hexp_split]; linear_combination (rexp (-F * (Δ₀ / s) ^ 2 / (4 * κ)) *
          rexp (-F * ((Δ₀ / s) ^ 2 / (4 * κ) + κ * s ^ 2 / 4)) *
          rexp (-F * κ * s ^ 2 / 4)) * hmul_rs
    _ ≤ (4 + 32 * κ_max / F) * (rexp (1 / 2) * rexp (-c₀ * r)) :=
        mul_le_mul h1 h23 (by positivity) (by
          have := hκmin.trans_le (hκlo.trans hκhi); positivity)
    _ = (4 + 32 * κ_max / F) * rexp (1 / 2) * rexp (-c₀ * r) := by ring

/-- **Global Schur `L²(μ₀)` operator and `GoodNormal` for `wtPsi K c F`**:
for `K.r = 0`, `K.χ = χ₁`, `F ≥ 1`, and sufficiently small `c.η ≤ η_schur(D, F)`, there exists
a bounded operator `T : c.ch.L2F K.r →L[ℂ] c.ch.L2F K.r` satisfying `GoodNormal c F fam (wtPsi K c F) T`,
and for every `u ∈ c.ch.L2F K.r` and a.e. `z ∈ c.ch.region`,
`(T u z) i = ∑ j, ∫ y in c.ch.region, (kernelTrue pkg c F z y i j : ℂ) * u y j`,
with explicit global pointwise & `z`-derivative exponential bounds on `kernelTrue`. -/
theorem exists_goodNormal_and_global_decay (hr : K.r = 0) (hχ : K.χ = χ₁)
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
  exact NormalCutBoxCompare3D.global_decay_and_schur_impl hr hχ D hDR pkg hF

end GlobalSchur

/-! ## Section 3: Summed Far Interaction Bound (`far_h1_sum`) via Single Global Schur -/

section FarBound

variable {K : ChartClass}

/-- **Summed far interaction bound (`far_h1_sum`, `R`-independent `Co(D, F)`)**:
for every `R ≥ 4`, `δ > 0` with `32 * δ * R ≤ 1`, and finite set `s : Finset P.ι`,
`∑ j ∈ s, boxH1 (tr (P.box j).B (Y.cut j (N (u - mulInd (nbrSet j) u))))² ≤ Co² ‖u‖² / R²`.
Proved by a single global Schur bound on `1_{d_sc ≥ R / 4}` times `ovlNum = 2673` plus
`WeakDerivToFourierH1_3D.wSq_le_of_weak` per box (bypassing box-pair `dscB` indexing). -/
theorem exists_far_boxH1_sum_le (hr : K.r = 0) (hχ : K.χ = χ₁)
    (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁) (pkg : CapExpPkg K)
    {F : ℝ} (hF : 1 ≤ F) :
    ∃ Co ≥ 0, ∀ {R : ℝ}, 4 ≤ R →
      ∃ (η_far : ℝ) (hηf : 0 < η_far) (hηle : η_far ≤ etaLarge K R),
        ∀ (c : ChartAt K) (hcη : c.η ≤ η_far)
          (fam : CurveFamily c.ch), TrueFam K fam →
          ∀ {δ : ℝ}, 0 < δ → 32 * δ * R ≤ 1 →
            ∀ (u : c.ch.L2F K.r),
              let hR0 : 0 < R := lt_of_lt_of_le (by norm_num) (by assumption : 4 ≤ R)
              let hF0 : 0 < F := one_pos.trans_le hF
              let P := familyR c hR0 (hcη.trans hηle) F hF0 δ
              let Y := P.toBoxFamily
              let N := ntPsi K (wtPsi K) c F fam
              (∀ j : P.ι,
                WIntS6 (tr c.ch K.r (P.box j).B
                  (Y.cut j (N (u - mulInd (nbrSet c R (P.box j).B) u))))) ∧
              (∀ s : Finset P.ι,
                ∑ j ∈ s,
                  boxH1 (tr c.ch K.r (P.box j).B
                    (Y.cut j (N (u - mulInd (nbrSet c R (P.box j).B) u)))) ^ 2 ≤
                  Co ^ 2 * ‖u‖ ^ 2 / R ^ 2) := by
  exact NormalCutBoxCompare3D.far_boxH1_sum_impl hr hχ D hDR pkg hF

end FarBound

/-! ## Section 4: Near Freezing Error (`NormalFreezeOwn` + `ScatBendEFrame3D`) -/

section NearBound

variable {K : ChartClass}

/-- **Near freezing error (`NormalFreezeAll`, `R`-independent `Cn(D, F)`)**:
combines `ScatBendEFrame3D.cutNormalOp_eframe_boxH1_le` (`E_frame`) with `NormalFreezeOwn`
(Region A via `LaunchBoxFeed3D` / `LaunchConeFactors3D` / `BoxKernelFactorCompare3D` /
`BoxKernelRayBounds3D` / `CurveShapeRateKernel3D`; Region B via `LaunchFarBox3D`; closed in
`boxH1` by `ScatCommutatorBound3D.cexp_h1_bound`). -/
theorem exists_near_freeze_boxH1_le (hr : K.r = 0) (hχ : K.χ = χ₁)
    (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁) (pkg : CapExpPkg K)
    {F : ℝ} (hF : 1 ≤ F) :
    ∃ Cn ≥ 0, ∀ {R : ℝ}, 4 ≤ R →
      ∃ (η_near : ℝ) (hηn : 0 < η_near) (hηle : η_near ≤ etaLarge K R),
        ∀ (c : ChartAt K) (hcη : c.η ≤ η_near)
          (fam : CurveFamily c.ch), TrueFam K fam →
          ∀ {δ : ℝ}, 0 < δ → 32 * δ * R ≤ 1 →
            ∀ (u : c.ch.L2F K.r),
              let hR0 : 0 < R := lt_of_lt_of_le (by norm_num) (by assumption : 4 ≤ R)
              let hF0 : 0 < F := one_pos.trans_le hF
              let P := familyR c hR0 (hcη.trans hηle) F hF0 δ
              let Y := P.toBoxFamily
              let N := ntPsi K (wtPsi K) c F fam
              let κ_min := famMD D
              let κ_max := max (famMD D) (famA K)
              ∀ (j : P.ι)
                (hbend : ∀ θ : ℝ,
                  κ_min ≤ bendForm (Y.a₁ j) (Y.a₂ j) (Y.b j) (Real.cos θ) (Real.sin θ) ∧
                  bendForm (Y.a₁ j) (Y.a₂ j) (Y.b j) (Real.cos θ) (Real.sin θ) ≤ κ_max),
                let w := tr c.ch K.r (P.box j).B (mulInd (nbrSet c R (P.box j).B) u)
                let Ncut := cutNormalOpL2 hF (famMD_pos D) (le_max_left _ _) cutEps_pos hbend
                let vCut := tr c.ch K.r (P.box j).B (Y.cut j u)
                WIntS6 (Ncut vCut) ∧
                WIntS6 (tr c.ch K.r (P.box j).B (Y.cut j (N (mulInd (nbrSet c R (P.box j).B) u)))) ∧
                WIntS6 (cutL (Y.B j).φ (Y.B j).contDiff1 (Y.B j).le_one (Ncut w)) ∧
                boxH1 (cutL (Y.B j).φ (Y.B j).contDiff1 (Y.B j).le_one (Ncut w) -
                    tr c.ch K.r (P.box j).B
                      (Y.cut j (N (mulInd (nbrSet c R (P.box j).B) u)))) ≤
                  (Cn / R + Cn * xc c.rr c.d c.η (P.ctr j) * R) * ‖w‖ := by
  exact NormalCutBoxCompare3D.near_freeze_boxH1_impl hr hχ D hDR pkg hF

end NearBound

/-! ## Section 5: Unified `R`-Independent Package Exported to `RungOpenComplete3D` -/

section Package

variable {K : ChartClass}

/-- **Main P3-C2b Export (`exists_normal_box_package`)**:
for any `ChartClass K` with `K.r = 0`, `K.χ = χ₁`, `D : MetricTrueFamData K` (`D.Rrest + 1 ≤ D.R₁`),
and any `F ≥ 1`, produces `R`-independent `Cn ≥ 0`, `Co ≥ 0` such that for every scale `R ≥ 4`
there exists `η₁ ∈ (0, etaLarge K R]` where EVERY chart `c` (`c.η ≤ η₁`), EVERY `TrueFam K fam`,
and EVERY `δ > 0` (`32 δ R ≤ 1`) satisfies `GoodNormal`, all `WIntS6` regularity checks,
`NormalFreezeAll Cn`, and the `R⁻²` summed far bound `Co`. -/
theorem exists_normal_box_package (hr : K.r = 0) (hχ : K.χ = χ₁)
    (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁) {F : ℝ} (hF : 1 ≤ F) :
    ∃ Cn ≥ 0, ∃ Co ≥ 0, ∀ (R : ℝ) (hR4 : 4 ≤ R),
      ∃ (η₁ : ℝ) (hη₁ : 0 < η₁) (hηle : η₁ ≤ etaLarge K R),
        ∀ (c : ChartAt K) (hcη : c.η ≤ η₁)
          (fam : CurveFamily c.ch), TrueFam K fam →
          ∀ (δ : ℝ), 0 < δ → 32 * δ * R ≤ 1 →
            ∀ (u : c.ch.L2F K.r),
              let hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR4
              let hF0 : 0 < F := one_pos.trans_le hF
              let P := familyR c hR0 (hcη.trans hηle) F hF0 δ
              let Y := P.toBoxFamily
              let N := ntPsi K (wtPsi K) c F fam
              let κ_min := famMD D
              let κ_max := max (famMD D) (famA K)
              (∃ T, GoodNormal c F fam (wtPsi K c F) T) ∧
              (∀ (j : P.ι)
                (hbend : ∀ θ : ℝ,
                  κ_min ≤ bendForm (Y.a₁ j) (Y.a₂ j) (Y.b j) (Real.cos θ) (Real.sin θ) ∧
                  bendForm (Y.a₁ j) (Y.a₂ j) (Y.b j) (Real.cos θ) (Real.sin θ) ≤ κ_max),
                let w := tr c.ch K.r (P.box j).B (mulInd (nbrSet c R (P.box j).B) u)
                let Ncut := cutNormalOpL2 hF (famMD_pos D) (le_max_left _ _) cutEps_pos hbend
                let vCut := tr c.ch K.r (P.box j).B (Y.cut j u)
                let uNear := mulInd (nbrSet c R (P.box j).B) u
                let uFar := u - uNear
                WIntS6 (Ncut vCut) ∧
                WIntS6 (tr c.ch K.r (P.box j).B (Y.cut j (N u))) ∧
                WIntS6 (tr c.ch K.r (P.box j).B (Y.cut j (N uNear))) ∧
                WIntS6 (tr c.ch K.r (P.box j).B (Y.cut j (N uFar))) ∧
                WIntS6 (cutL (Y.B j).φ (Y.B j).contDiff1 (Y.B j).le_one (Ncut w))) ∧
              (∀ (j : P.ι)
                (hbend : ∀ θ : ℝ,
                  κ_min ≤ bendForm (Y.a₁ j) (Y.a₂ j) (Y.b j) (Real.cos θ) (Real.sin θ) ∧
                  bendForm (Y.a₁ j) (Y.a₂ j) (Y.b j) (Real.cos θ) (Real.sin θ) ≤ κ_max),
                let w := tr c.ch K.r (P.box j).B (mulInd (nbrSet c R (P.box j).B) u)
                let Ncut := cutNormalOpL2 hF (famMD_pos D) (le_max_left _ _) cutEps_pos hbend
                let uNear := mulInd (nbrSet c R (P.box j).B) u
                boxH1 (cutL (Y.B j).φ (Y.B j).contDiff1 (Y.B j).le_one (Ncut w) -
                    tr c.ch K.r (P.box j).B (Y.cut j (N uNear))) ≤
                  (Cn / R + Cn * xc c.rr c.d c.η (P.ctr j) * R) * ‖w‖) ∧
              (∀ s : Finset P.ι,
                ∑ j ∈ s,
                  boxH1 (tr c.ch K.r (P.box j).B
                    (Y.cut j (N (u - mulInd (nbrSet c R (P.box j).B) u)))) ^ 2 ≤
                  Co ^ 2 * ‖u‖ ^ 2 / R ^ 2) := by
  obtain ⟨pkg⟩ := exists_capExpPkg K
  obtain ⟨η_g, hηg, _, _, _, _, _, _, _, hGlob⟩ :=
    exists_goodNormal_and_global_decay hr hχ D hDR pkg hF
  obtain ⟨Co, hCo, hFar_all⟩ := exists_far_boxH1_sum_le hr hχ D hDR pkg hF
  obtain ⟨Cn, hCn, hNear_all⟩ := exists_near_freeze_boxH1_le hr hχ D hDR pkg hF
  refine ⟨Cn, hCn, Co, hCo, fun R hR4 => ?_⟩
  obtain ⟨η_far, hηf, hηf_le, hFar⟩ := hFar_all hR4
  obtain ⟨η_near, hηn, hηn_le, hNear⟩ := hNear_all hR4
  set η₁ := min η_g (min η_far η_near)
  have hη₁ : 0 < η₁ := lt_min hηg (lt_min hηf hηn)
  have hηle : η₁ ≤ etaLarge K R := (min_le_right _ _).trans ((min_le_left _ _).trans hηf_le)
  refine ⟨η₁, hη₁, hηle, fun c hcη fam hfam δ hδ hδR u => ?_⟩
  have hη_g : c.η ≤ η_g := hcη.trans (min_le_left _ _)
  have hη_f : c.η ≤ η_far := hcη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_n : c.η ≤ η_near := hcη.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨T, hT, _⟩ := (hGlob c hη_g).2 fam hfam
  obtain ⟨hWFar, hFarSum⟩ := hFar c hη_f fam hfam hδ hδR u
  have hNear' := hNear c hη_n fam hfam hδ hδR u
  refine ⟨⟨T, hT⟩, fun j hbend => ?_, fun j hbend => (hNear' j hbend).2.2.2, hFarSum⟩
  obtain ⟨hW1, hW3, hW5, _⟩ := hNear' j hbend
  have hW4 := hWFar j
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR4
  have hF0 : 0 < F := one_pos.trans_le hF
  have hW2 : WIntS6 (tr c.ch K.r ((familyR c hR0 (hcη.trans hηle) F hF0 δ).box j).B
      ((familyR c hR0 (hcη.trans hηle) F hF0 δ).toBoxFamily.cut j (ntPsi K (wtPsi K) c F fam u))) := by
    set uNear := mulInd (nbrSet c R ((familyR c hR0 (hcη.trans hηle) F hF0 δ).box j).B) u
    set uFar := u - uNear
    have hu : u = uNear + uFar := by simp [uFar]
    have heq := tr_cut_add hR0 (hcη.trans hηle) hF j (ntPsi K (wtPsi K) c F fam uNear)
      (ntPsi K (wtPsi K) c F fam uFar)
    rw [hu, map_add, heq]
    exact hW3.add hW4
  exact ⟨hW1, hW2, hW3, hW4, hW5⟩

end Package

end MathlibExt.Analysis.Scattering.NormalCutBoxCompare3D
