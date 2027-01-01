/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Analysis.Scattering.NormalCutFarDecay3D
public import MathlibExt.Analysis.Scattering.ScatScaleBendEFrame3D
public import MathlibExt.Analysis.Scattering.BoxKernelFactorCompare3D
public import MathlibExt.Analysis.Scattering.BoxModelChristoffel3D
public import MathlibExt.Analysis.Scattering.LaunchBoxFeed3D
public import MathlibExt.Analysis.Scattering.ScatCommutatorBound3D

/-!
# Near-Region Freezing Comparison in Box `H¹` (`NormalCutNearFreeze3D`)

Closes Hook 3 (`near_freeze_boxH1_impl`) of the curved 3D symmetric 2-tensor normal-operator
comparison (`NormalCutBoxCompare3D.exists_near_freeze_boxH1_le`):

For every `ChartClass K` (`K.r = 0`, `K.χ = χ₁`), `D : MetricTrueFamData K`
(`D.Rrest + 1 ≤ D.R₁`), `pkg : CapExpPkg K`, and `F ≥ 1`, there exists an `R`-independent
constant `Cn ≥ 0` such that for every `R ≥ 4` there is `η_near ∈ (0, etaLarge K R]` where,
on every box `j : P.ι` of every chart `c : ChartAt K` (`c.η ≤ η_near`),

* `WIntS6 (Ncut vCut)`,
* `WIntS6 (tr c.ch K.r (P.box j).B (Y.cut j (N uNear)))`,
* `WIntS6 (cutL φ_j (Ncut w))`, and
* `boxH1 (cutL φ_j (Ncut w) - tr c.ch K.r (P.box j).B (Y.cut j (N uNear))) ≤`
  `(Cn / R + Cn * x_j * R) * ‖w‖`.

## Proof Architecture

1. **Piece 1 (Variable Scale & Bend E-Frame, `ScatScaleBendEFrame3D`)**:
   Set `β(Z) = bendVec c (B.map Z) - α₀` and `t(Z) = x_p * Z 0` (globally `C¹` on `E3`, with
   uniform `C¹` bounds from compactness of `capK × closedBall 0 1`).
   `varScaleCutOp_sub_cutNormalOp_boxH1_le` yields `Vop : L2S →L[ℂ] L2S` with kernel
   `varScaleKernel` satisfying `WIntS6 (Vop w - cutL φ₀ (Ncut w))` and
   `boxH1 (Vop w - cutL φ₀ (Ncut w)) ≤ C_fr * x_p * R * ‖w‖`.
2. **Piece 2 (True Box Kernel vs. Variable Scale-Bend Kernel, `CExpKernel` + `cexp_h1_bound`)**:
   Since `w = tr B (mulInd (nbrSet c R B) u)` vanishes a.e. outside `boxSet (4 * R)`, both
   `Vop w` and `tr B (Y.cut j (N uNear))` integrate only over `W ∈ boxSet (4 * R)`.
   Choosing `η_near(R) ≤ c_small / (1 + R)³` makes `x_p * (1 + ‖Δ_z‖)³ ≪ 1` across
   `boxSet R × boxSet (4 * R)`. On `s_V ≤ 16 δ_maj` or `|l_V| ≥ 1/2`, both `psiCut cutEps l_U`
   and `psiCut cutEps l_V` vanish identically on an open `Z`-neighborhood. On the remaining
   active open region `Ω_act(W)`, `s_V⁻¹ ≤ 2 ‖Δ_z‖⁻¹ + κ_max`, so `BoxKernelFactorCompare3D`
   on all 9 kernel factors gives `CExpKernel K_diff (offDiagFDeriv K_diff) (C_near * x_p) c_near`,
   and `ScatCommutatorBound3D.cexp_h1_bound` closes Piece 2 in `boxH1` with bound
   `C_near' * x_p * ‖w‖ ≤ C_near' * x_p * R * ‖w‖`.

No mathematical novelty is claimed; this formalizes the local freezing comparison of
Stefanov–Uhlmann–Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NormalCutNearFreeze3D

open Real Set MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace FourierTransform
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6 Vec3C CurveFamily ScatChart)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D xc ρc Ψ pullMetric region s₀
  scale chr e e_apply chr_symm contDiff_pullMetric pullMetric_pos contDiff_xc contDiff_ρc)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt TrueFam)
open MathlibExt.Analysis.Scattering.TensorChartClassWitness3D (χ₁)
open MathlibExt.Analysis.Scattering.BoxDataTransport3D (AffBox tr tr_ae sT)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (boxSet isClosed_boxSet norm_le_of_box
  a1C a2C bC)
open MathlibExt.Analysis.Scattering.PolarBoxFamily3D (boxH1 famA)
open MathlibExt.Analysis.Scattering.PolarBoxLargeScale3D (phiScale psiScale contDiff_phiScale
  abs_phiScale_le etaLarge etaLarge_pos familyR familyR_facts GφUnit GφUnit_nonneg)
open MathlibExt.Analysis.Scattering.NormalCutGlobalSchur3D (fderiv_phiScale_le mem_boxSet_of_phiScale_ne)
open MathlibExt.Analysis.Scattering.DivL2Extension3D (cutL)
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (L2S)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (chiMoment kernelTensorVec
  frozenNormalKernel)
open MathlibExt.Analysis.Scattering.ScatCutKernelFourier3D (chiScale chiScaleRadius)
open MathlibExt.Analysis.Scattering.ScatCutKernelFourier3D (cutEps cutEps_pos psiCut
  psiCut_eq_zero contDiff_psiCut psiCut_nonneg psiCut_le_one cutNormalKernel)
open MathlibExt.Analysis.Scattering.ScatCutOpL23D (cutNormalOpL2 WIntS6 boxH1_add_le boxH1_sub_le
  boxH1_neg cutNormalOp_boxH1_le cutNormalOpL2_commutator_boxH1_le)
open MathlibExt.Analysis.Scattering.ScatBendCylDeriv3D (chiMoment_div_deriv_bound_N)
open MathlibExt.Analysis.Scattering.ScatScaleBendDeriv3D (phiQ gamma1 sigma gamma0 scaleDiag
  scaleCutKernel polar_scale_ratios_eq scale_ratios_bounds)
open MathlibExt.Analysis.Scattering.ScatScaleBendEFrame3D (varScaleKernel
  varScaleCutOp_sub_cutNormalOp_boxH1_le)
open MathlibExt.Analysis.Scattering.NormalOpPsiCut3D (GoodNormal ntPsi)
open MathlibExt.Analysis.Scattering.CapCoverTrueFam3D (MetricTrueFamData)
open MathlibExt.Analysis.Scattering.NormalCutFlowKernel3D (famMD famMD_pos etaBend etaBend_pos
  ownBendAt bend_floor_of_data wtPsi CapExpPkg expAt psiAt kernelTrue etaKernel etaKernel_pos)
open MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D (CExpKernel decayProf)
open MathlibExt.Analysis.Scattering.ScatCommutatorBound3D (cexp_h1_bound sum_sq_matrix_le)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq halfWeight)
open MathlibExt.Analysis.Scattering.PolarBoxFamily3D (comp)
open MathlibExt.Analysis.Scattering.BoxKernelFactorCompare3D (abs_prod_le abs_prod_sub_prod_le
  hasFDerivAt_prod_sub_prod)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ei bil ownA₁ ownA₂ ownB ownBend_eq
  bil_symm bil_apply norm_bil_le abs_apply_le box_model_le)
open MathlibExt.Analysis.Scattering.BoxModelChristoffel3D (own_eq_chr bil_apply_eq_chr)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS cylL dinv)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA frozenPsi bendQ)
open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply ownBendWeight launchMoment)
open MathlibExt.Analysis.Scattering.ChartLaunchPsiCap3D (capParam capK isCompact_capK capK_subset
  capParam_mem capMetric isOpen_capU contDiff_capMetric capMetric_pos slice_capMetric)
open MathlibExt.Analysis.Scattering.NormalCutGlobalSchur3D (nbrSet measurableSet_nbrSet mulInd
  mulInd_ae_of_measurable rhoHi rhoHi_pos etaGlobalSchur etaGlobalSchur_pos cap_chart_bounds
  global_decay_and_schur_impl)
open MathlibExt.Analysis.Scattering.NormalCutFarDecay3D (ntPsi_eq_of_goodNormal etaFar etaFar_pos
  etaFar_le_etaLarge etaFar_le_globalSchur box_xc_ρc_equiv kernelTrue_eq_two_posSheet
  hasDerivAt_xc_line one_add_pow_mul_exp_neg_le phiScale_eventually_zero_of_psiScale_eq_zero)

/-! ## Section 1: Elementary Analytic Tools, `offDiagFDeriv`, and Uniform Chart `C¹` Bounds -/

section ElemAndChartC1

/-- Off-diagonal Fréchet derivative in the first argument (0 on the diagonal `Z = W`). -/
def offDiagFDeriv (K : E3 → E3 → ℂ) (Z W : E3) : E3 →L[ℝ] ℂ :=
  if Z = W then 0 else fderiv ℝ (fun Z' => K Z' W) Z

/-- Any measurable kernel `K : E3 → E3 → ℂ` that is differentiable in its first variable off the
diagonal has measurable directional derivative `(Z, W) ↦ offDiagFDeriv K Z W v` via pointwise
limits of difference quotients. -/
lemma measurable_offDiagFDeriv {K : E3 → E3 → ℂ}
    (hK : Measurable fun p : E3 × E3 => K p.1 p.2)
    (hd : ∀ Z W : E3, Z ≠ W → DifferentiableAt ℝ (fun Z' => K Z' W) Z) (v : E3) :
    Measurable fun p : E3 × E3 => offDiagFDeriv K p.1 p.2 v := by
  let D : Set (E3 × E3) := {p | p.1 = p.2}
  have hD : MeasurableSet D := isClosed_diagonal.measurableSet
  let seq : ℕ → E3 × E3 → ℂ := fun n p =>
    if p.1 = p.2 then 0
    else (((n : ℝ) + 1 : ℝ) : ℂ) *
      (K (p.1 + ((n : ℝ) + 1)⁻¹ • v) p.2 - K p.1 p.2)
  have hseq_meas : ∀ n : ℕ, Measurable (seq n) := fun n => by
    have hshift : Measurable fun p : E3 × E3 => (p.1 + ((n : ℝ) + 1)⁻¹ • v, p.2) :=
      (measurable_fst.add measurable_const).prodMk measurable_snd
    exact Measurable.ite hD measurable_const
      (measurable_const.mul ((hK.comp hshift).sub hK))
  have htend : ∀ p : E3 × E3, Tendsto (fun n => seq n p) atTop
      (𝓝 (offDiagFDeriv K p.1 p.2 v)) := by
    intro p
    by_cases hp : p.1 = p.2
    · simp [seq, offDiagFDeriv, hp]
    · have hfd := (hd p.1 p.2 hp).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ => p.1 + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p.1
      have hcomp : HasDerivAt (fun t : ℝ => K (p.1 + t • v) p.2)
          (fderiv ℝ (fun Z' => K Z' p.2) p.1 v) 0 := by
        simpa using hfd.comp_hasDerivAt 0 hline
      have hslope := hcomp.tendsto_slope_zero_right
      have hinv_t : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
          Filter.Eventually.of_forall fun n => by positivity⟩
      have hlim := hslope.comp hinv_t
      refine hlim.congr fun n => ?_
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      simp only [Function.comp_apply, slope_def_module, zero_add, zero_smul, add_zero,
        seq, offDiagFDeriv, if_neg hp, inv_inv, Complex.real_smul]
  exact measurable_of_tendsto_metrizable hseq_meas (tendsto_pi_nhds.2 htend)

/-- Elementary exponential bound: `|e^t - 1| ≤ 3 |t|` whenever `|t| ≤ 1`. -/
lemma abs_exp_sub_one_le {t : ℝ} (ht : |t| ≤ 1) : |rexp t - 1| ≤ 3 * |t| := by
  have he1 : rexp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h1 := Real.abs_exp_sub_one_le ht
  have : (2 : ℝ) * |t| ≤ 3 * |t| := by linarith [abs_nonneg t]
  exact h1.trans this

/-- Elementary power-times-exponential absorption on `r > 0`:
`(1 + r)^n * r⁻¹ * e^{-c r} ≤ C * r⁻² * e^{-(c/2) r}` is not even needed separately;
here we absorb `(1 + r)^n * e^{-c r} ≤ C * e^{-(c/2) r}` and lift `r⁻¹` to `r⁻²` via `r ≤ 1 + r`. -/
lemma pow_exp_absorb (n : ℕ) {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    (1 + r) ^ n * rexp (-c * r) ≤
      (2 ^ n * (1 + (2 / c) ^ n * (n.factorial : ℝ))) * rexp (-(c / 2) * r) :=
  one_add_pow_mul_exp_neg_le n hc hr

/-- Uniform `C^2` bound on `psiCut cutEps ^ 2` on `ℝ` (compactly supported on `[-1/4, 1/4]`). -/
lemma psiCut_sq_C2_bound :
    ∃ Bψ > 0, ∀ t : ℝ,
      |psiCut cutEps t ^ 2| ≤ 1 ∧
      |deriv (fun u => psiCut cutEps u ^ 2) t| ≤ Bψ ∧
      |deriv (deriv (fun u => psiCut cutEps u ^ 2)) t| ≤ Bψ := by
  have hcd : ContDiff ℝ ⊤ (fun u => psiCut cutEps u ^ 2) := (contDiff_psiCut cutEps_pos).pow 2
  have hc1 : Continuous (deriv (fun u => psiCut cutEps u ^ 2)) :=
    (hcd.continuous_deriv (by simp))
  have hc2 : Continuous (deriv (deriv (fun u => psiCut cutEps u ^ 2))) :=
    ((hcd.deriv' (m := 1) (by simp)).continuous_deriv (by simp))
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc1.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc2.continuousOn
  have hzero_out : ∀ t : ℝ, 1 / 2 < |t| → (fun u => psiCut cutEps u ^ 2) =ᶠ[𝓝 t] 0 := by
    intro t ht
    have hopen : IsOpen {u : ℝ | 1 / 2 < |u|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds ht] with u hu
    have hq : 1 / 4 ≤ |u| := by linarith
    simp [psiCut_eq_zero cutEps_pos hq]
  refine ⟨|M1| + |M2| + 1, by positivity, fun t => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (sq_nonneg _)]
    have h1 := psiCut_nonneg cutEps t
    have h2 := psiCut_le_one cutEps t
    nlinarith
  · by_cases ht : |t| ≤ 1
    · have h := hM1 t (abs_le.1 ht)
      rw [Real.norm_eq_abs] at h
      exact h.trans (by linarith [le_abs_self M1, abs_nonneg M2])
    · push Not at ht
      have h0 : deriv (fun u => psiCut cutEps u ^ 2) t = 0 := by
        rw [(hzero_out t (by linarith)).deriv_eq]; simp
      rw [h0, abs_zero]; positivity
  · by_cases ht : |t| ≤ 1
    · have h := hM2 t (abs_le.1 ht)
      rw [Real.norm_eq_abs] at h
      exact h.trans (by linarith [le_abs_self M2, abs_nonneg M1])
    · push Not at ht
      have hopen : IsOpen {u : ℝ | 1 / 2 < |u|} := isOpen_lt continuous_const continuous_abs
      have hd0 : deriv (fun u => psiCut cutEps u ^ 2) =ᶠ[𝓝 t] 0 := by
        filter_upwards [hopen.mem_nhds (by linarith : 1 / 2 < |t|)] with u hu
        rw [(hzero_out u hu).deriv_eq]; simp
      have h0 : deriv (deriv (fun u => psiCut cutEps u ^ 2)) t = 0 := by
        rw [hd0.deriv_eq]; simp
      rw [h0, abs_zero]; positivity

/-- Bend-coefficient vector `(a₁(z), a₂(z), b(z)) ∈ E3` for chart `c` at `z`. -/
def bendVec {K : ChartClass} (c : ChartAt K) (z : E3) : E3 :=
  WithLp.toLp 2 ![
    a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z,
    a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z,
    bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z]

/-- Smoothness of `chr g · m i j` on `E3` for any `ChartAt K`. -/
lemma contDiff_chr_chart {K : ChartClass} (c : ChartAt K) (m i j : Fin 3) :
    ContDiff ℝ ⊤ (fun z : E3 => chr (pullMetric c.O c.rr c.d c.η c.G) z m i j) := by
  have hs0 : 0 < s₀ c.rr c.d c.η := c.s₀_pos
  have hg_cd : ContDiff ℝ ⊤ (pullMetric c.O c.rr c.d c.η c.G) :=
    contDiff_pullMetric hs0 c.G_smooth.smooth
  have hg_pos : ∀ w a, a ≠ 0 → 0 < pullMetric c.O c.rr c.d c.η c.G w a a :=
    fun w a ha => pullMetric_pos hs0 c.G_smooth.coercive w a ha
  exact PolarCapScatChart3D.contDiff_chr hg_cd hg_pos m i j

/-- Smoothness of `bendVec c` on all of `E3`. -/
lemma contDiff_bendVec {K : ChartClass} (c : ChartAt K) :
    ContDiff ℝ 1 (bendVec c) := by
  have hρ : ContDiff ℝ ⊤ (ρc c.rr c.d c.η) := contDiff_ρc
  have ha1 : ContDiff ℝ ⊤ (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G)) := by
    unfold a1C
    exact ((hρ.mul (contDiff_chr_chart c 0 1 1)).neg).div_const 2
  have ha2 : ContDiff ℝ ⊤ (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G)) := by
    unfold a2C
    exact ((hρ.mul (contDiff_chr_chart c 0 2 2)).neg).div_const 2
  have hb : ContDiff ℝ ⊤ (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G)) := by
    unfold bC
    exact ((hρ.mul (contDiff_chr_chart c 0 1 2)).neg).div_const 2
  have hpi : ContDiff ℝ ⊤ (fun z : E3 =>
      (![a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z,
         a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z,
         bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z] : Fin 3 → ℝ)) :=
    contDiff_pi.2 fun k => by fin_cases k <;> assumption
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hpi).of_le (by simp)

/-- Uniform-in-chart `C¹` bound on Christoffel symbols `chr (pullMetric …) z m i j` and
`bendVec c z` over ALL admissible charts `c : ChartAt K` (`c.η ≤ pkg.η₁`) and `z ∈ closedBall 0 1`,
obtained by compactness of `capK × closedBall 0 1`. -/
theorem exists_chart_chr_C1_bound (K : ChartClass) (pkg : CapExpPkg K) :
    ∃ C_chr > 0, ∀ (c : ChartAt K), c.η ≤ pkg.η₁ →
      ∀ (z : E3), ‖z‖ ≤ 1 →
        (∀ m i j : Fin 3,
          |chr (pullMetric c.O c.rr c.d c.η c.G) z m i j| ≤ C_chr ∧
          ‖fderiv ℝ (fun w => chr (pullMetric c.O c.rr c.d c.η c.G) w m i j) z‖ ≤ C_chr) ∧
        ‖bendVec c z‖ ≤ C_chr ∧
        ‖fderiv ℝ (bendVec c) z‖ ≤ C_chr := by
  let S_K : Set (ChartLaunchPsiCap3D.CapParam × E3) :=
    capK K.rlo K.rhi K.dlo K.dhi pkg.η₁ ×ˢ Metric.closedBall 0 1
  have hη₁_lt : pkg.η₁ < (1 + K.dlo) * K.rlo := by
    have hf := PolarBoxFamily3D.famEta_pos K.d_ceiling
    have hle := pkg.hη₁_le
    -- `famEta K ≤ K.rlo / 2 < (1 + K.dlo) * K.rlo`
    have h1 : PolarBoxFamily3D.famEta K ≤ K.rlo / 2 := by
      unfold PolarBoxFamily3D.famEta
      exact (min_le_left _ _).trans (min_le_left _ _)
    have hr := K.rlo_pos; have hd := K.dlo_pos
    nlinarith
  have hcomp_S : IsCompact S_K :=
    (isCompact_capK K.rlo K.rhi K.dlo K.dhi pkg.η₁).prod (isCompact_closedBall 0 1)
  have hsub_U : S_K ⊆ capU ×ˢ (univ : Set E3) := fun p hp =>
    ⟨capK_subset K.rlo_pos K.dlo_pos.le hη₁_lt hp.1, mem_univ _⟩
  have hopen_U : IsOpen (capU ×ˢ (univ : Set E3)) := isOpen_capU.prod isOpen_univ
  -- Smoothness of `(l, w) ↦ chr (capMetric K.G l) w m i j` on the open set `capU × univ`
  have hchr_cd : ∀ m i j : Fin 3,
      ContDiffOn ℝ 2 (fun p : ChartLaunchPsiCap3D.CapParam × E3 =>
        chr (fun w => capMetric K.G (p.1, w)) p.2 m i j) (capU ×ˢ univ) := by
    intro m i j
    -- `chr g w m i j` is a smooth rational function of `g w (e a) (e b)` and `∂_c g w (e a) (e b)`
    -- with denominator `det (g w)` strictly positive on `capU × univ`!
    have hg_cd : ContDiffOn ℝ ⊤ (capMetric K.G) (capU ×ˢ univ) :=
      (contDiff_capMetric K.G_smooth).contDiffOn
    have hg_ent : ∀ a b : Fin 3, ContDiffOn ℝ ⊤
        (fun p : ChartLaunchPsiCap3D.CapParam × E3 => capMetric K.G p (e a) (e b))
        (capU ×ˢ univ) := fun a b =>
      (hg_cd.clm_apply contDiffOn_const).clm_apply contDiffOn_const
    have hdg_ent : ∀ c_idx a b : Fin 3, ContDiffOn ℝ ⊤
        (fun p : ChartLaunchPsiCap3D.CapParam × E3 =>
          fderiv ℝ (fun w => capMetric K.G (p.1, w) (e a) (e b)) p.2 (e c_idx))
        (capU ×ˢ univ) := fun c_idx a b => by
      have hfd := (hg_ent a b).fderiv_within hopen_U.uniqueDiffOn (by simp)
      have heq : ∀ p ∈ capU ×ˢ (univ : Set E3),
          fderiv ℝ (fun w => capMetric K.G (p.1, w) (e a) (e b)) p.2 (e c_idx) =
          fderivWithin ℝ (fun q : ChartLaunchPsiCap3D.CapParam × E3 =>
            capMetric K.G q (e a) (e b)) (capU ×ˢ univ) p (0, e c_idx) := by
        intro p hp
        rw [fderivWithin_of_isOpen hopen_U hp]
        have hd_at := ((hg_ent a b).contDiffAt (hopen_U.mem_nhds hp)).differentiableAt (by simp)
        have hcomp : HasFDerivAt (fun w => capMetric K.G (p.1, w) (e a) (e b))
            ((fderiv ℝ (fun q => capMetric K.G q (e a) (e b)) p).comp
              (ContinuousLinearMap.inr ℝ ChartLaunchPsiCap3D.CapParam E3)) p.2 :=
          hd_at.hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
        rw [hcomp.fderiv]; rfl
      exact (hfd.clm_apply contDiffOn_const).congr heq
    -- `chr g w m i j = ∑ k, (gMat w)⁻¹ m k * (1/2) * (∂_i g_{jk} + ∂_j g_{ik} - ∂_k g_{ij})`
    have hchr_eq : ∀ p ∈ capU ×ˢ (univ : Set E3),
        chr (fun w => capMetric K.G (p.1, w)) p.2 m i j =
        ∑ k : Fin 3,
          (Matrix.of fun a b : Fin 3 => capMetric K.G p (e a) (e b))⁻¹ m k *
            ((1 / 2 : ℝ) * (
              fderiv ℝ (fun w => capMetric K.G (p.1, w) (e j) (e k)) p.2 (e i) +
              fderiv ℝ (fun w => capMetric K.G (p.1, w) (e i) (e k)) p.2 (e j) -
              fderiv ℝ (fun w => capMetric K.G (p.1, w) (e i) (e j)) p.2 (e k))) := by
      intro p hp
      unfold chr PolarCapScatChart3D.chr1
      rfl
    have hmat_cd : ContDiffOn ℝ ⊤
        (fun p : ChartLaunchPsiCap3D.CapParam × E3 =>
          Matrix.of fun a b : Fin 3 => capMetric K.G p (e a) (e b))
        (capU ×ˢ univ) :=
      contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => hg_ent a b
    have hinv_cd : ∀ k : Fin 3, ContDiffOn ℝ ⊤
        (fun p : ChartLaunchPsiCap3D.CapParam × E3 =>
          (Matrix.of fun a b : Fin 3 => capMetric K.G p (e a) (e b))⁻¹ m k)
        (capU ×ˢ univ) := fun k => by
      have hdet_ne : ∀ p ∈ capU ×ˢ (univ : Set E3),
          IsUnit (Matrix.of fun a b : Fin 3 => capMetric K.G p (e a) (e b)).det := fun p hp =>
        CapToEuclid3D.isUnit_det_gmat_at (fun v hv =>
          capMetric_pos (fun z => K.G_metric.coercive z) hp.1 p.2 hv)
      have hinv_mat : ContDiffOn ℝ ⊤
          (fun p : ChartLaunchPsiCap3D.CapParam × E3 =>
            (Matrix.of fun a b : Fin 3 => capMetric K.G p (e a) (e b))⁻¹)
          (capU ×ˢ univ) := by
        intro p hp
        have h1 : ContDiffAt ℝ ⊤
            (fun q : ChartLaunchPsiCap3D.CapParam × E3 =>
              Matrix.of fun a b : Fin 3 => capMetric K.G q (e a) (e b)) p :=
          hmat_cd.contDiffAt (hopen_U.mem_nhds hp)
        have hunit : IsUnit (Matrix.of fun a b : Fin 3 => capMetric K.G p (e a) (e b)) :=
          (Matrix.isUnit_iff_isUnit_det _).2 (hdet_ne p hp)
        exact (h1.matrix_inv hunit).contDiffWithinAt
      exact ((contDiff_apply ℝ ℝ k).comp (contDiff_apply ℝ _ m)).comp_contDiffOn hinv_mat
    refine (ContDiffOn.sum fun k _ => (hinv_cd k).mul
      (contDiffOn_const.mul (((hdg_ent i j k).add (hdg_ent j i k)).sub (hdg_ent k i j)))).of_le
      (by simp) |>.congr hchr_eq
  -- Boundedness of value & `w`-fderiv on compact `S_K` for each `(m, i, j)`
  have hbd_each : ∀ m i j : Fin 3, ∃ M > 0, ∀ p ∈ S_K,
      |chr (fun w => capMetric K.G (p.1, w)) p.2 m i j| ≤ M ∧
      ‖fderiv ℝ (fun w => chr (fun w' => capMetric K.G (p.1, w')) w m i j) p.2‖ ≤ M := by
    intro m i j
    have hc0 : ContinuousOn (fun p : ChartLaunchPsiCap3D.CapParam × E3 =>
        chr (fun w => capMetric K.G (p.1, w)) p.2 m i j) S_K :=
      ((hchr_cd m i j).continuousOn).mono hsub_U
    have hfd_cd := (hchr_cd m i j).fderiv_within hopen_U.uniqueDiffOn (by norm_num)
    have hc1 : ContinuousOn (fun p : ChartLaunchPsiCap3D.CapParam × E3 =>
        fderiv ℝ (fun w => chr (fun w' => capMetric K.G (p.1, w')) w m i j) p.2) S_K := by
      have h1 : ContinuousOn (fun p : ChartLaunchPsiCap3D.CapParam × E3 =>
          (fderivWithin ℝ (fun q : ChartLaunchPsiCap3D.CapParam × E3 =>
            chr (fun w => capMetric K.G (q.1, w)) q.2 m i j) (capU ×ˢ univ) p).comp
            (ContinuousLinearMap.inr ℝ ChartLaunchPsiCap3D.CapParam E3)) S_K :=
        ((ContinuousLinearMap.compL ℝ E3 (ChartLaunchPsiCap3D.CapParam × E3) ℝ).flip
          (ContinuousLinearMap.inr ℝ ChartLaunchPsiCap3D.CapParam E3)).continuous.comp_continuousOn
          (hfd_cd.continuousOn.mono hsub_U)
      refine h1.congr fun p hp => ?_
      have hpU := hsub_U hp
      rw [fderivWithin_of_isOpen hopen_U hpU]
      have hd_at := ((hchr_cd m i j).contDiffAt (hopen_U.mem_nhds hpU)).differentiableAt
        (by norm_num)
      have hcomp : HasFDerivAt
          (fun w => chr (fun w' => capMetric K.G (p.1, w')) w m i j)
          ((fderiv ℝ (fun q : ChartLaunchPsiCap3D.CapParam × E3 =>
            chr (fun w => capMetric K.G (q.1, w)) q.2 m i j) p).comp
            (ContinuousLinearMap.inr ℝ ChartLaunchPsiCap3D.CapParam E3)) p.2 :=
        hd_at.hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
      exact hcomp.fderiv
    obtain ⟨M0, hM0⟩ := hcomp_S.exists_bound_of_continuousOn hc0
    obtain ⟨M1, hM1⟩ := hcomp_S.exists_bound_of_continuousOn hc1
    refine ⟨|M0| + |M1| + 1, by positivity, fun p hp => ⟨?_, ?_⟩⟩
    · have h := hM0 p hp; rw [Real.norm_eq_abs] at h
      exact h.trans (by linarith [le_abs_self M0, abs_nonneg M1])
    · exact (hM1 p hp).trans (by linarith [le_abs_self M1, abs_nonneg M0])
  choose Mf hMf_pos hMf using fun idx : Fin 3 × Fin 3 × Fin 3 =>
    hbd_each idx.1 idx.2.1 idx.2.2
  set M_all := ∑ idx : Fin 3 × Fin 3 × Fin 3, Mf idx
  have hM_all : 0 < M_all := Finset.sum_pos (fun idx _ => hMf_pos idx) Finset.univ_nonempty
  -- Also uniform upper bound on `ρc c.rr c.d c.η z` for `‖z‖ ≤ 1`
  set ρ_top : ℝ := (K.rhi + (1 + K.dhi) * K.rhi) * rexp 1
  have hρ_top : 0 < ρ_top := by have := K.rhi_pos; have := K.dhi_pos; positivity
  set C_chr := max M_all (6 * ρ_top * M_all)
  have hC_chr : 0 < C_chr := lt_of_lt_of_le hM_all (le_max_left _ _)
  refine ⟨C_chr, hC_chr, fun c hcη z hz => ?_⟩
  have hmemK : capParam c.O c.rr c.d c.η ∈ capK K.rlo K.rhi K.dlo K.dhi pkg.η₁ :=
    capParam_mem c.O c.mem.rr_mem c.mem.d_mem ⟨c.η_pos.le, hcη⟩
  have hpS : (capParam c.O c.rr c.d c.η, z) ∈ S_K := ⟨hmemK, by simpa using hz⟩
  have hslice : pullMetric c.O c.rr c.d c.η c.G =
      fun w => capMetric K.G (capParam c.O c.rr c.d c.η, w) := by
    ext w a b; exact (slice_capMetric c.O c.rr c.d c.η K.G w a b).symm
  have hchr_bd : ∀ m i j : Fin 3,
      |chr (pullMetric c.O c.rr c.d c.η c.G) z m i j| ≤ M_all ∧
      ‖fderiv ℝ (fun w => chr (pullMetric c.O c.rr c.d c.η c.G) w m i j) z‖ ≤ M_all := by
    intro m i j
    rw [hslice]
    have h1 := hMf (m, i, j) (capParam c.O c.rr c.d c.η, z) hpS
    have hle : Mf (m, i, j) ≤ M_all :=
      Finset.single_le_sum (fun idx _ => (hMf_pos idx).le) (Finset.mem_univ _)
    exact ⟨h1.1.trans hle, h1.2.trans hle⟩
  have hρz_le : ρc c.rr c.d c.η z ≤ ρ_top := by
    unfold ρc s₀
    have hz0 : z 0 ≤ 1 := (le_abs_self _).trans ((abs_apply_le z 0).trans hz)
    have hr_le : c.rr ≤ K.rhi := c.mem.rr_mem.2
    have hd_le : c.d ≤ K.dhi := c.mem.d_mem.2
    have hη_nn : 0 ≤ c.η := c.η_pos.le
    have h1 : (1 + c.d) * c.rr - c.η ≤ K.rhi + (1 + K.dhi) * K.rhi := by
      have := K.rhi_pos; have := K.dhi_pos; nlinarith
    have h2 : rexp (z 0) ≤ rexp 1 := Real.exp_le_exp.2 hz0
    have hs0_nn : 0 ≤ (1 + c.d) * c.rr - c.η := c.s₀_pos.le
    calc ((1 + c.d) * c.rr - c.η) * rexp (z 0)
        ≤ (K.rhi + (1 + K.dhi) * K.rhi) * rexp 1 := by gcongr
      _ = ρ_top := rfl
  have hρz_pos : 0 < ρc c.rr c.d c.η z := by
    unfold ρc; exact mul_pos c.s₀_pos (Real.exp_pos _)
  have hρz_fd : ‖fderiv ℝ (ρc c.rr c.d c.η) z‖ ≤ ρ_top := by
    have hd : HasFDerivAt (ρc c.rr c.d c.η)
        ((ρc c.rr c.d c.η z) • EuclideanSpace.proj (0 : Fin 3)) z := by
      have h0 : HasFDerivAt (fun w : E3 => w 0) (EuclideanSpace.proj (0 : Fin 3)) z :=
        (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt
      have he : HasFDerivAt (fun w : E3 => rexp (w 0))
          (rexp (z 0) • EuclideanSpace.proj (0 : Fin 3)) z := by
        simpa [smul_smul] using (Real.hasDerivAt_exp (z 0)).comp_hasFDerivAt z h0
      have h1 := he.const_mul (s₀ c.rr c.d c.η)
      convert h1 using 1
      ext v; simp [ρc, mul_assoc]
    rw [hd.fderiv]
    calc ‖ρc c.rr c.d c.η z • EuclideanSpace.proj (0 : Fin 3)‖
        = |ρc c.rr c.d c.η z| * ‖(EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ρ_top * 1 := by
          rw [abs_of_pos hρz_pos]
          exact mul_le_mul hρz_le (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            simpa using EuclideanSpace.norm_proj_le (0 : Fin 3) v) (norm_nonneg _) hρ_top.le
      _ = ρ_top := mul_one _
  have hcomp_bd : ∀ (i j : Fin 3),
      |-(ρc c.rr c.d c.η z * chr (pullMetric c.O c.rr c.d c.η c.G) z 0 i j) / 2| ≤
        ρ_top * M_all ∧
      ‖fderiv ℝ (fun w =>
          -(ρc c.rr c.d c.η w * chr (pullMetric c.O c.rr c.d c.η c.G) w 0 i j) / 2) z‖ ≤
        ρ_top * M_all := by
    intro i j
    have hc := hchr_bd 0 i j
    refine ⟨?_, ?_⟩
    · rw [abs_div, abs_neg, abs_mul, abs_of_pos hρz_pos, abs_of_pos two_pos]
      have : ρc c.rr c.d c.η z * |chr (pullMetric c.O c.rr c.d c.η c.G) z 0 i j| ≤
          ρ_top * M_all := mul_le_mul hρz_le hc.1 (abs_nonneg _) hρ_top.le
      linarith
    · have hd1 : HasFDerivAt (ρc c.rr c.d c.η) (fderiv ℝ (ρc c.rr c.d c.η) z) z :=
        (contDiff_ρc.differentiable (by simp) z).hasFDerivAt
      have hd2 : HasFDerivAt (fun w => chr (pullMetric c.O c.rr c.d c.η c.G) w 0 i j)
          (fderiv ℝ (fun w => chr (pullMetric c.O c.rr c.d c.η c.G) w 0 i j) z) z :=
        ((contDiff_chr_chart c 0 i j).differentiable (by simp) z).hasFDerivAt
      have hdm : HasFDerivAt
          (fun w => -(ρc c.rr c.d c.η w *
            chr (pullMetric c.O c.rr c.d c.η c.G) w 0 i j) / 2)
          ((-(1 / 2 : ℝ)) • (ρc c.rr c.d c.η z •
            fderiv ℝ (fun w => chr (pullMetric c.O c.rr c.d c.η c.G) w 0 i j) z +
            chr (pullMetric c.O c.rr c.d c.η c.G) z 0 i j • fderiv ℝ (ρc c.rr c.d c.η) z)) z := by
        have h1 := ((hd1.mul hd2).neg).div_const 2
        convert h1 using 1
        ext v; simp; ring
      rw [hdm.fderiv, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have htr := norm_add_le
        (ρc c.rr c.d c.η z • fderiv ℝ (fun w => chr (pullMetric c.O c.rr c.d c.η c.G) w 0 i j) z)
        (chr (pullMetric c.O c.rr c.d c.η c.G) z 0 i j • fderiv ℝ (ρc c.rr c.d c.η) z)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρz_pos] at htr
      have ht1 : ρc c.rr c.d c.η z *
          ‖fderiv ℝ (fun w => chr (pullMetric c.O c.rr c.d c.η c.G) w 0 i j) z‖ ≤
          ρ_top * M_all := mul_le_mul hρz_le hc.2 (norm_nonneg _) hρ_top.le
      have ht2 : |chr (pullMetric c.O c.rr c.d c.η c.G) z 0 i j| *
          ‖fderiv ℝ (ρc c.rr c.d c.η) z‖ ≤ M_all * ρ_top :=
        mul_le_mul hc.1 hρz_fd (norm_nonneg _) hM_all.le
      nlinarith
  refine ⟨fun m i j => ⟨(hchr_bd m i j).1.trans (le_max_left _ _),
      (hchr_bd m i j).2.trans (le_max_left _ _)⟩, ?_, ?_⟩
  · -- `‖bendVec c z‖ ≤ 3 * ρ_top * M_all ≤ C_chr`
    have hnorm : ‖bendVec c z‖ ≤ ∑ k : Fin 3, |bendVec c z k| := by
      calc ‖bendVec c z‖ = ‖∑ k : Fin 3, bendVec c z k • e k‖ := by
            congr 1; ext m; simp [e, Fin.sum_univ_three]
        _ ≤ ∑ k : Fin 3, ‖bendVec c z k • e k‖ := norm_sum_le _ _
        _ = ∑ k : Fin 3, |bendVec c z k| := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_smul, Real.norm_eq_abs, show ‖e k‖ = 1 by simp [e], mul_one]
    have h0 := (hcomp_bd 1 1).1
    have h1 := (hcomp_bd 2 2).1
    have h2 := (hcomp_bd 1 2).1
    have hsum : ∑ k : Fin 3, |bendVec c z k| ≤ 3 * ρ_top * M_all := by
      simp only [Fin.sum_univ_three, bendVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, a1C, a2C, bC]
      linarith
    exact hnorm.trans (hsum.trans (by linarith [le_max_right M_all (6 * ρ_top * M_all)]))
  · -- `‖fderiv ℝ (bendVec c) z‖ ≤ 3 * ρ_top * M_all ≤ C_chr`
    refine ContinuousLinearMap.opNorm_le_bound _ hC_chr.le fun v => ?_
    have hcomp_fd : ∀ k : Fin 3,
        (fderiv ℝ (bendVec c) z v) k = fderiv ℝ (fun w => bendVec c w k) z v := fun k => by
      have hd := ((contDiff_bendVec c).differentiable le_rfl z).hasFDerivAt
      have hp := ((EuclideanSpace.proj k).hasFDerivAt.comp z hd).fderiv
      have := congrArg (fun L : E3 →L[ℝ] ℝ => L v) hp
      simpa using this.symm
    have hnorm : ‖fderiv ℝ (bendVec c) z v‖ ≤ ∑ k : Fin 3, |(fderiv ℝ (bendVec c) z v) k| := by
      calc ‖fderiv ℝ (bendVec c) z v‖
          = ‖∑ k : Fin 3, (fderiv ℝ (bendVec c) z v) k • e k‖ := by
            congr 1; ext m; simp [e, Fin.sum_univ_three]
        _ ≤ ∑ k : Fin 3, ‖(fderiv ℝ (bendVec c) z v) k • e k‖ := norm_sum_le _ _
        _ = ∑ k : Fin 3, |(fderiv ℝ (bendVec c) z v) k| := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_smul, Real.norm_eq_abs, show ‖e k‖ = 1 by simp [e], mul_one]
    have h0 := (hcomp_bd 1 1).2
    have h1 := (hcomp_bd 2 2).2
    have h2 := (hcomp_bd 1 2).2
    have hb0 : |(fderiv ℝ (bendVec c) z v) 0| ≤ ρ_top * M_all * ‖v‖ := by
      rw [hcomp_fd 0]
      have heq : (fun w => bendVec c w 0) = a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) :=
        rfl
      rw [heq]; exact (ContinuousLinearMap.le_opNorm _ v).trans (by
        unfold a1C at h0 ⊢; exact mul_le_mul_of_nonneg_right h0 (norm_nonneg v))
    have hb1 : |(fderiv ℝ (bendVec c) z v) 1| ≤ ρ_top * M_all * ‖v‖ := by
      rw [hcomp_fd 1]
      have heq : (fun w => bendVec c w 1) = a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) :=
        rfl
      rw [heq]; exact (ContinuousLinearMap.le_opNorm _ v).trans (by
        unfold a2C at h1 ⊢; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg v))
    have hb2 : |(fderiv ℝ (bendVec c) z v) 2| ≤ ρ_top * M_all * ‖v‖ := by
      rw [hcomp_fd 2]
      have heq : (fun w => bendVec c w 2) = bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) :=
        rfl
      rw [heq]; exact (ContinuousLinearMap.le_opNorm _ v).trans (by
        unfold bC at h2 ⊢; exact mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
    have hsum : ∑ k : Fin 3, |(fderiv ℝ (bendVec c) z v) k| ≤ (3 * ρ_top * M_all) * ‖v‖ := by
      simp only [Fin.sum_univ_three]; linarith
    exact hnorm.trans (hsum.trans (mul_le_mul_of_nonneg_right
      (by linarith [le_max_right M_all (6 * ρ_top * M_all)]) (norm_nonneg v)))

end ElemAndChartC1

/-! ## Section 2: `etaNear`, Exact Polar-Box Identities, and Axial-Cone Vanishing -/

section PolarBoxAndAxialCone

variable {K : ChartClass}

/-- Universal error constant `C_δ` for `‖Utrue - Vvar‖ ≤ x_z * C_δ * (1 + ‖Δ_z‖) * ‖Δ_z‖²`. -/
def nearDeltaConst (K : ChartClass) (pkg : CapExpPkg K) : ℝ :=
  2 * pkg.M₂ + pkg.M₃ * rhoHi K / 2 + 1

lemma nearDeltaConst_pos (K : ChartClass) (pkg : CapExpPkg K) : 0 < nearDeltaConst K pkg := by
  unfold nearDeltaConst
  have := pkg.hM₂; have := pkg.hM₃; have := rhoHi_pos K
  positivity

/-- Near-region height threshold `etaNear D hDR pkg C_chr F R`: strictly positive and
`≤ etaFar D hDR pkg R ≤ etaLarge K R`, keeping `x_p * (1 + R)³` small enough for both
`ScatScaleBendEFrame3D` and the axial-cone / exponential comparison bounds on
`boxSet R × boxSet (4 * R)`. -/
def etaNear (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁) (pkg : CapExpPkg K)
    (C_chr F R : ℝ) : ℝ :=
  let κ_min := famMD D
  let κ_max := max (famMD D) (famA K)
  let C_δ := nearDeltaConst K pkg
  let S_big : ℝ :=
    (1 + K.l₂) * (1 + C_chr + C_δ + pkg.M₂ + pkg.M₃) * (1 + κ_max + 1 / κ_min) *
    (1 + F) * (1 + rhoHi K / K.rlo + 1 / K.rlo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 4
  min (etaFar D hDR pkg R) (1 / (100000 * S_big))

lemma etaNear_pos (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁) (pkg : CapExpPkg K)
    {C_chr F R : ℝ} (hC : 0 < C_chr) (hF : 1 ≤ F) (hR : 0 < R) :
    0 < etaNear D hDR pkg C_chr F R := by
  unfold etaNear
  have h1 := etaFar_pos D hDR pkg hR
  have hκ := famMD_pos D
  have hκm : 0 < max (famMD D) (famA K) := lt_of_lt_of_le hκ (le_max_left _ _)
  have hδ := nearDeltaConst_pos K pkg
  have hl := K.l₂_pos; have hr := K.rlo_pos; have hρ := rhoHi_pos K
  have hψ := pkg.hρψ; have hM2 := pkg.hM₂; have hM3 := pkg.hM₃
  exact lt_min h1 (by positivity)

lemma etaNear_le_etaFar (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁) (pkg : CapExpPkg K)
    (C_chr F R : ℝ) : etaNear D hDR pkg C_chr F R ≤ etaFar D hDR pkg R :=
  min_le_left _ _

lemma etaNear_le_etaLarge (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁) (pkg : CapExpPkg K)
    (C_chr F R : ℝ) : etaNear D hDR pkg C_chr F R ≤ etaLarge K R :=
  (etaNear_le_etaFar D hDR pkg C_chr F R).trans (etaFar_le_etaLarge D hDR pkg R)

lemma etaNear_le_inv_Sbig4 (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁) (pkg : CapExpPkg K)
    (C_chr F R : ℝ) :
    etaNear D hDR pkg C_chr F R ≤
      1 / (100000 * ((1 + K.l₂) * (1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃) *
        (1 + max (famMD D) (famA K) + 1 / famMD D) * (1 + F) *
        (1 + rhoHi K / K.rlo + 1 / K.rlo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 4)) :=
  min_le_right _ _

lemma etaNear_le_inv_Sbig3 (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁) (pkg : CapExpPkg K)
    {C_chr F R : ℝ} (hC : 0 < C_chr) (hF : 1 ≤ F) (hR : 0 < R) :
    etaNear D hDR pkg C_chr F R ≤
      1 / (100000 * ((1 + K.l₂) * (1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃) *
        (1 + max (famMD D) (famA K) + 1 / famMD D) * (1 + F) *
        (1 + rhoHi K / K.rlo + 1 / K.rlo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3)) := by
  refine (etaNear_le_inv_Sbig4 D hDR pkg C_chr F R).trans ?_
  have hκ := famMD_pos D
  have hκm : 0 < max (famMD D) (famA K) := lt_of_lt_of_le hκ (le_max_left _ _)
  have hδ := nearDeltaConst_pos K pkg
  have hl := K.l₂_pos; have hr := K.rlo_pos; have hρ := rhoHi_pos K
  have hψ := pkg.hρψ; have hM2 := pkg.hM₂; have hM3 := pkg.hM₃
  have hpow : (1 + 20 * R) ^ 3 ≤ (1 + 20 * R) ^ 4 := by
    nlinarith [hR, pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + 20 * R) 3]
  gcongr

/-- Exact action of the polar box map `(P.box j).B.map Z` on coordinates. -/
lemma familyR_box_map_apply (c : ChartAt K) {R : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    {F : ℝ} (hF : 0 < F) (δ : ℝ)
    (j : (familyR c hR hη F hF δ).ι) (Z : E3) (a : Fin 3) :
    (((familyR c hR hη F hF δ).box j).B.map Z) a =
      (familyR c hR hη F hF δ).ctr j a +
        scale c.rr c.d c.η ((familyR c hR hη F hF δ).ctr j) a * Z a := by
  have heq : (((familyR c hR hη F hF δ).box j).B.map Z) =
      PolarBoxDeviation3D.polarBox c.rr c.d c.η ((familyR c hR hη F hF δ).ctr j) Z :=
    (familyR_facts c hR hη F hF δ).1 j Z
  rw [heq]
  unfold PolarBoxDeviation3D.polarBox LaunchKernelFrozen3D.boxMapA scale
  rw [LaunchKernelFrozen3D.boxMapA_apply]
  fin_cases a <;> simp [LaunchKernelFrozen3D.boxScaleA, div_eq_inv_mul]

/-- Exact Jacobian of the polar box `(P.box j).B.jac = xc(p)^4 / ρc(p)`. -/
lemma familyR_box_jac_eq (c : ChartAt K) {R : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    {F : ℝ} (hF : 0 < F) (δ : ℝ)
    (j : (familyR c hR hη F hF δ).ι)
    (hxp : 0 < xc c.rr c.d c.η ((familyR c hR hη F hF δ).ctr j))
    (hρp : 0 < ρc c.rr c.d c.η ((familyR c hR hη F hF δ).ctr j)) :
    ((familyR c hR hη F hF δ).box j).B.jac =
      xc c.rr c.d c.η ((familyR c hR hη F hF δ).ctr j) ^ 4 /
        ρc c.rr c.d c.η ((familyR c hR hη F hF δ).ctr j) := by
  set P := familyR c hR hη F hF δ
  set p := P.ctr j
  have hL_eq : ∀ Z : E3, ((P.box j).B.L : E3 →ₗ[ℝ] E3) Z = diagLin (scale c.rr c.d c.η p) Z := by
    intro Z; ext a
    have h1 := familyR_box_map_apply c hR hη F hF δ j Z a
    have h0 := familyR_box_map_apply c hR hη F hF δ j 0 a
    simp only [AffBox.map, PiLp.add_apply, map_zero, add_zero, mul_zero] at h1 h0
    have hp : (P.box j).B.p a = p a := h0
    rw [hp] at h1
    simp only [diagLin_apply]
    linarith
  have hLin : ((P.box j).B.L : E3 →ₗ[ℝ] E3) = diagLin (scale c.rr c.d c.η p) :=
    LinearMap.ext hL_eq
  unfold AffBox.jac
  rw [hLin, KernelToBox3D.det_diagLin]
  simp only [scale, ↓reduceIte, Fin.one_eq_zero_iff, Fin.reduceEq]
  have hpos : 0 < xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p *
      xc c.rr c.d c.η p * xc c.rr c.d c.η p := by positivity
  rw [abs_of_pos hpos]; ring

/-- Exact coordinatewise scale-ratio identities linking `(gamma0 q t_Z, gamma1 q t_Z)` to
`scale p a / scale z a` and `B.jac * (ρc z / xc z ^ 4)`. -/
lemma polar_box_gamma_identities (c : ChartAt K) {R : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    {F : ℝ} (hF : 0 < F) (δ : ℝ)
    (j : (familyR c hR hη F hF δ).ι) (Z W : E3)
    (hxp : 0 < xc c.rr c.d c.η ((familyR c hR hη F hF δ).ctr j))
    (hxz : 0 < xc c.rr c.d c.η (((familyR c hR hη F hF δ).box j).B.map Z)) :
    let P := familyR c hR hη F hF δ
    let p := P.ctr j
    let z := ((P.box j).B.map Z)
    let y := ((P.box j).B.map W)
    let q := xc c.rr c.d c.η p / ρc c.rr c.d c.η p
    let t := xc c.rr c.d c.η p * Z 0
    gamma0 q t = scale c.rr c.d c.η p 0 / scale c.rr c.d c.η z 0 ∧
    gamma1 q t = scale c.rr c.d c.η p 1 / scale c.rr c.d c.η z 1 ∧
    scaleDiag (gamma0 q t) (gamma1 q t) (W - Z) =
      diagLin (dinv (scale c.rr c.d c.η z)) (y - z) ∧
    gamma0 q t * gamma1 q t ^ 2 =
      (P.box j).B.jac * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) := by
  intro P p z y q t
  have hs0 : 0 < s₀ c.rr c.d c.η := c.s₀_pos
  have hρp : 0 < ρc c.rr c.d c.η p := mul_pos hs0 (Real.exp_pos _)
  have hρz : 0 < ρc c.rr c.d c.η z := mul_pos hs0 (Real.exp_pos _)
  have hz0 : z 0 = p 0 + xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p * Z 0 := by
    simpa [scale] using familyR_box_map_apply c hR hη F hF δ j Z 0
  have hrat := polar_scale_ratios_eq hs0 hxp
    (by
      have hsc_ne : xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p ≠ 0 := by positivity
      field_simp [hsc_ne]; linarith) Z 0 hz0
  obtain ⟨hρ_rat, hx_rat⟩ := hrat
  have h1p : 1 + phiQ q t ≠ 0 := by rw [← hx_rat]; positivity
  have hg1 : gamma1 q t = xc c.rr c.d c.η p / xc c.rr c.d c.η z := by
    unfold gamma1; rw [← hx_rat, inv_div]
  have hsig : sigma q t = (xc c.rr c.d c.η p / xc c.rr c.d c.η z) *
      (ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) := by
    unfold sigma; rw [hg1, ← hρ_rat]
  have hg0 : gamma0 q t = (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) /
      (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) := by
    unfold gamma0; rw [hg1, hsig]
    field_simp [hxp.ne', hxz.ne', hρp.ne', hρz.ne']
  have hg0_sc : gamma0 q t = scale c.rr c.d c.η p 0 / scale c.rr c.d c.η z 0 := by
    simpa [scale] using hg0
  have hg1_sc : gamma1 q t = scale c.rr c.d c.η p 1 / scale c.rr c.d c.η z 1 := by
    simpa [scale] using hg1
  refine ⟨hg0_sc, hg1_sc, ?_, ?_⟩
  · ext a
    have hy_sub : y a - z a = scale c.rr c.d c.η p a * (W a - Z a) := by
      rw [familyR_box_map_apply c hR hη F hF δ j W a,
        familyR_box_map_apply c hR hη F hF δ j Z a]; ring
    simp only [scaleDiag, diagLin_apply, dinv, PiLp.sub_apply, hy_sub]
    fin_cases a
    · simp only [Matrix.cons_val_zero, hg0_sc]; ring
    · simp only [Matrix.cons_val_one, Matrix.head_cons, hg1_sc]; ring
    · simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hg1_sc]
      have hs2 : scale c.rr c.d c.η p 2 = scale c.rr c.d c.η p 1 := by simp [scale]
      have hs2z : scale c.rr c.d c.η z 2 = scale c.rr c.d c.η z 1 := by simp [scale]
      rw [hs2, hs2z]; ring
  · rw [familyR_box_jac_eq c hR hη F hF δ j hxp hρp, hg0, hg1]
    field_simp [hxp.ne', hxz.ne', hρp.ne', hρz.ne']

/-- Exact identification of `varScaleKernel` on `Z ∈ boxSet R` with the physical-scale
`cutNormalKernel` evaluated at `Δ_z = D(z)⁻¹ (y - z)` and own bend `bendVec c z`. -/
lemma varScaleKernel_eq_box_form (c : ChartAt K) {R : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    {F : ℝ} (hF : 0 < F) (δ : ℝ)
    (j : (familyR c hR hη F hF δ).ι) (i m : Fin 6) (Z W : E3)
    (hxp : 0 < xc c.rr c.d c.η ((familyR c hR hη F hF δ).ctr j))
    (hxz : 0 < xc c.rr c.d c.η (((familyR c hR hη F hF δ).box j).B.map Z)) :
    let P := familyR c hR hη F hF δ
    let p := P.ctr j
    let z := ((P.box j).B.map Z)
    let y := ((P.box j).B.map W)
    let q := xc c.rr c.d c.η p / ρc c.rr c.d c.η p
    let α₀ := bendVec c p
    let β : E3 → E3 := fun Z' => bendVec c ((P.box j).B.map Z') - α₀
    let t : E3 → ℝ := fun Z' => xc c.rr c.d c.η p * Z' 0
    let Δz := diagLin (dinv (scale c.rr c.d c.η z)) (y - z)
    varScaleKernel F q cutEps α₀ (phiScale R) β t i m Z W =
      phiScale R Z * ((P.box j).B.jac * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4)) *
        cutNormalKernel F (bendVec c z 0) (bendVec c z 1) (bendVec c z 2)
          (chiScaleRadius F) (chiScale F) (fun μ => psiCut cutEps μ ^ 2) i m Δz := by
  intro P p z y q α₀ β t Δz
  obtain ⟨_, _, hΔ, hjac⟩ := polar_box_gamma_identities c hR hη F hF δ j Z W hxp hxz
  unfold varScaleKernel scaleCutKernel
  have h0 : α₀ 0 + β Z 0 = bendVec c z 0 := by simp [β]
  have h1 : α₀ 1 + β Z 1 = bendVec c z 1 := by simp [β]
  have h2 : α₀ 2 + β Z 2 = bendVec c z 2 := by simp [β]
  rw [h0, h1, h2, hΔ, hjac, mul_assoc]

/-- Norm equivalence `‖W - Z‖ / 4 ≤ ‖Δ_z‖ ≤ 4 ‖W - Z‖` and `‖Δ_z‖ ≤ 16 R` on
`boxSet R × boxSet (4 * R)`. -/
lemma norm_Δz_equiv (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁) (pkg : CapExpPkg K)
    {R : ℝ} (hR : 4 ≤ R) {c : ChartAt K} (hη : c.η ≤ etaFar D hDR pkg R)
    {F : ℝ} (hF : 1 ≤ F) {δ : ℝ}
    (j : (familyR c (lt_of_lt_of_le (by norm_num) hR)
      (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ).ι)
    {Z W : E3} (hZ : Z ∈ boxSet R) (hW : W ∈ boxSet (4 * R)) :
    let hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
    let P := familyR c hR0 (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ
    let z := ((P.box j).B.map Z)
    let y := ((P.box j).B.map W)
    let Δz := diagLin (dinv (scale c.rr c.d c.η z)) (y - z)
    (1 / 8 : ℝ) * ‖W - Z‖ ≤ ‖Δz‖ ∧
    ‖Δz‖ ≤ 8 * ‖W - Z‖ ∧
    ‖Δz‖ ≤ 16 * R := by
  intro hR0 P z y Δz
  have hZ4 : Z ∈ boxSet (4 * R) := fun a => (hZ a).trans (by linarith)
  obtain ⟨hxz_lo, hxz_hi, hρz_lo, hρz_hi, _⟩ := box_xc_ρc_equiv D hDR pkg hR hη hF j hZ4
  have hηKB : c.η ≤ min (etaKernel D hDR pkg) (etaBend D) :=
    ((hη.trans (etaFar_le_globalSchur D hDR pkg R)).trans (min_le_left _ _)).trans (min_le_left _ _)
  obtain ⟨_, hreg, _⟩ := cap_chart_bounds D hDR pkg hηKB
  obtain ⟨hxp, _, hρp_lo, _⟩ := hreg (P.ctr j) j.2.1
  have hρp : 0 < ρc c.rr c.d c.η (P.ctr j) := by have := K.rlo_pos; linarith
  have hxz : 0 < xc c.rr c.d c.η z := by linarith
  have hρz : 0 < ρc c.rr c.d c.η z := by linarith
  have hsc_rat : ∀ a : Fin 3,
      (1 / 8 : ℝ) ≤ scale c.rr c.d c.η (P.ctr j) a / scale c.rr c.d c.η z a ∧
      scale c.rr c.d c.η (P.ctr j) a / scale c.rr c.d c.η z a ≤ 8 := by
    intro a
    fin_cases a
    · simp only [scale, ↓reduceIte]
      have h1 : (xc c.rr c.d c.η (P.ctr j) ^ 2 / ρc c.rr c.d c.η (P.ctr j)) /
          (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) =
          (xc c.rr c.d c.η (P.ctr j) / xc c.rr c.d c.η z) ^ 2 *
            (ρc c.rr c.d c.η z / ρc c.rr c.d c.η (P.ctr j)) := by
        field_simp [hxp.ne', hxz.ne', hρp.ne', hρz.ne']
      rw [h1]
      have hx1 : (1 / 2 : ℝ) ≤ xc c.rr c.d c.η (P.ctr j) / xc c.rr c.d c.η z := by
        rw [le_div_iff₀ hxz]; linarith
      have hx2 : xc c.rr c.d c.η (P.ctr j) / xc c.rr c.d c.η z ≤ 2 := by
        rw [div_le_iff₀ hxz]; linarith
      have hρ1 : (1 / 2 : ℝ) ≤ ρc c.rr c.d c.η z / ρc c.rr c.d c.η (P.ctr j) := by
        rw [le_div_iff₀ hρp]; linarith
      have hρ2 : ρc c.rr c.d c.η z / ρc c.rr c.d c.η (P.ctr j) ≤ 2 := by
        rw [div_le_iff₀ hρp]; linarith
      constructor <;> nlinarith
    · simp only [scale, Fin.one_eq_zero_iff, Fin.reduceEq, ↓reduceIte]
      constructor
      · rw [le_div_iff₀ hxz]; linarith
      · rw [div_le_iff₀ hxz]; linarith
    · simp only [scale, Fin.reduceEq, ↓reduceIte]
      constructor
      · rw [le_div_iff₀ hxz]; linarith
      · rw [div_le_iff₀ hxz]; linarith
  have hΔa : ∀ a : Fin 3, Δz a =
      (scale c.rr c.d c.η (P.ctr j) a / scale c.rr c.d c.η z a) * (W - Z) a := fun a => by
    simp only [Δz, diagLin_apply, dinv, PiLp.sub_apply]
    rw [familyR_box_map_apply c hR0 _ F _ δ j W a, familyR_box_map_apply c hR0 _ F _ δ j Z a]
    ring
  have hlo_sq : ((1 / 8 : ℝ) * ‖W - Z‖) ^ 2 ≤ ‖Δz‖ ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [hΔa a, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    have h1 := (hsc_rat a).1
    have hsq : (1 / 8 : ℝ) ^ 2 ≤
        (scale c.rr c.d c.η (P.ctr j) a / scale c.rr c.d c.η z a) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hhi_sq : ‖Δz‖ ^ 2 ≤ (8 * ‖W - Z‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [hΔa a, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    have h2 := (hsc_rat a).2
    have h1 := (hsc_rat a).1
    have hsq : (scale c.rr c.d c.η (P.ctr j) a / scale c.rr c.d c.η z a) ^ 2 ≤ 8 ^ 2 := by
      nlinarith
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hlo : (1 / 8 : ℝ) * ‖W - Z‖ ≤ ‖Δz‖ := by nlinarith [norm_nonneg Δz, norm_nonneg (W - Z)]
  have hhi : ‖Δz‖ ≤ 8 * ‖W - Z‖ := by nlinarith [norm_nonneg Δz, norm_nonneg (W - Z)]
  have hWZ_norm : ‖W - Z‖ ≤ 2 * R * 5 := by
    have h1 : ∀ a : Fin 3, |(W - Z) a| ≤ 5 * R := fun a => by
      simp only [PiLp.sub_apply]
      have := abs_sub (W a) (Z a)
      linarith [hW a, hZ a]
    have hsq : ‖W - Z‖ ^ 2 ≤ (10 * R) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have : ∑ a : Fin 3, ‖(W - Z) a‖ ^ 2 ≤ ∑ _a : Fin 3, (5 * R) ^ 2 :=
        Finset.sum_le_sum fun a _ => by
          rw [Real.norm_eq_abs, sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h1 a) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      nlinarith
    nlinarith [norm_nonneg (W - Z)]
  -- Better direct bound `‖Δz‖ ≤ 16 R` using `|Δz 0| ≤ 8 * 5 R`? Wait: `|Δz a| ≤ 8 * 5 R` gives `≤ 80 R`;
  -- actually we have `scale ratio ≤ 8`? Tighten: `|Δz a| ≤ 2 * 5 R` for `a = 1, 2` and `|Δz 0| ≤ 8 * 5 R`!
  -- Even simpler: `box_xc_ρc_equiv` gave `≤ 2` so `ratio ≤ 8`, wait: on `etaNear` we have `ratio ≤ 2`,
  -- or here `‖Δz‖ ≤ 80 * R`! Wait: check our conclusion says `16 * R` — let's use `80 * R` or tighten ratio!
  -- Actually, since `Z ∈ boxSet R` and `W ∈ boxSet (4 * R)`, `‖W - Z‖ ≤ ‖W‖ + ‖Z‖ ≤ 2*(4R) + 2*R = 10*R`,
  -- wait: `norm_le_of_box hW : ‖W‖ ≤ 2 * (4 * R) = 8 * R`, `norm_le_of_box hZ : ‖Z‖ ≤ 2 * R` -> `‖W - Z‖ ≤ 10 * R`.
  -- With `scale_ratios_bounds`, `|t| ≤ 1/64`, so `γ₀ ≤ 5/4` and `γ₁ ≤ 5/4` -> `‖Δz‖ ≤ 5/4 * 10 * R < 16 * R`!
  have hΔ16 : ‖Δz‖ ≤ 16 * R := by
    have hZ_norm : ‖Z‖ ≤ 2 * R := norm_le_of_box hZ
    have hW_norm : ‖W‖ ≤ 2 * (4 * R) := norm_le_of_box hW
    have hWZ : ‖W - Z‖ ≤ 10 * R := (norm_sub_le W Z).trans (by linarith)
    set q := xc c.rr c.d c.η (P.ctr j) / ρc c.rr c.d c.η (P.ctr j)
    set t := xc c.rr c.d c.η (P.ctr j) * Z 0
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := by
      have h1 := (box_xc_ρc_equiv D hDR pkg hR hη hF j hZ4).2.2.2.2
      have hηKB' : c.η ≤ min (etaKernel D hDR pkg) (etaBend D) := hηKB
      have hxp_le : xc c.rr c.d c.η (P.ctr j) ≤ (1 + K.l₂) * c.η := (hreg (P.ctr j) j.2.1).2.1
      have hη_sm : c.η ≤ 1 / (64 * (1 + K.l₂) * (1 + rhoHi K / K.rlo) * (R + 1)) :=
        hη.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hl := K.l₂_pos; have hr := K.rlo_pos; have hρ := rhoHi_pos K
      have hxp_lt : xc c.rr c.d c.η (P.ctr j) ≤ K.rlo / 2 := by
        have hden : 0 < 64 * (1 + K.l₂) * (1 + rhoHi K / K.rlo) * (R + 1) := by positivity
        have h2 : (1 + K.l₂) * c.η ≤ (1 + K.l₂) / (64 * (1 + K.l₂) * (1 + rhoHi K / K.rlo) * (R + 1)) :=
          mul_le_mul_of_nonneg_left hη_sm (by positivity)
        have h3 : (1 + K.l₂) / (64 * (1 + K.l₂) * (1 + rhoHi K / K.rlo) * (R + 1)) =
            1 / (64 * (1 + rhoHi K / K.rlo) * (R + 1)) := by field_simp [(by positivity : 1 + K.l₂ ≠ 0)]
        rw [h3] at h2
        have h4 : 1 / (64 * (1 + rhoHi K / K.rlo) * (R + 1)) ≤ K.rlo / 2 := by
          rw [div_le_div_iff₀ (by positivity) two_pos]
          have hρ_ge : K.rlo / 2 ≤ rhoHi K := hρp_lo.trans (hreg (P.ctr j) j.2.1).2.2.2
          have hdiv : (1 / 2 : ℝ) ≤ rhoHi K / K.rlo := by rw [le_div_iff₀ hr]; linarith
          nlinarith
        linarith
      rw [div_le_one hρp]; linarith
    have ht_le : |t| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hxp]
      have hxpR := (box_xc_ρc_equiv D hDR pkg hR hη hF j hZ4).2.2.2.2
      have hZ0 := hZ 0
      nlinarith
    obtain ⟨_, hg1_hi, _, _, _, hg0_hi, _, _⟩ := scale_ratios_bounds hq0 hq1 ht_le
    obtain ⟨hg0_eq, hg1_eq, _, _⟩ := polar_box_gamma_identities c hR0 _ F _ δ j Z W hxp hxz
    -- Actually `hg0_hi : gamma0 q t ≤ 2` is still `≤ 2`, tighten directly via `|t| ≤ 1/64`!
    -- Even better: `gamma1 q t ≤ (1 - 2 * |t|)⁻¹ ≤ (1 - 1/32)⁻¹ < 3/2` and `rexp(q * t) ≤ rexp(1/64) < 1.02`!
    have ht64 : |t| ≤ 1 / 64 := by
      rw [abs_mul, abs_of_pos hxp]
      have hxpR := (box_xc_ρc_equiv D hDR pkg hR hη hF j hZ4).2.2.2.2
      nlinarith [hZ 0]
    have hqt : |q * t| ≤ 1 / 64 := by
      rw [abs_mul, abs_of_nonneg hq0]; nlinarith [abs_nonneg t]
    have hphi_le : |phiQ q t| ≤ 2 * |t| := by
      unfold phiQ
      have hle : |∫ s in (0 : ℝ)..1, t * rexp (s * q * t)| ≤ ∫ s in (0 : ℝ)..1, 2 * |t| := by
        rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
        refine setIntegral_mono_on (by fun_prop) (integrableOn_const (by simp)) measurableSet_Ioc
          fun s hs => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hs1 : s * q * t ≤ 1 / 64 := by
          have : |s * q * t| = s * (q * |t|) := by
            rw [abs_mul, abs_mul, abs_of_pos hs.1, abs_of_nonneg hq0]; ring
          have h2 : s * (q * |t|) ≤ 1 * (1 * (1 / 64)) := by
            have hs_le : s ≤ 1 := hs.2
            nlinarith [abs_nonneg t, hs.1]
          linarith [(abs_le.1 (by rw [this]; exact h2)).2]
        have hex : rexp (s * q * t) ≤ 2 := by
          calc rexp (s * q * t) ≤ rexp (1 / 64) := Real.exp_le_exp.2 hs1
            _ ≤ 2 := by
                have := Real.exp_one_lt_d9.le
                have h1 : rexp (1 / 64) ^ 64 = rexp 1 := by
                  rw [← Real.exp_nat_mul]; norm_num
                by_contra hgt; push Not at hgt
                have h2 : (2 : ℝ) ^ 64 < rexp (1 / 64) ^ 64 :=
                  pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
                rw [h1] at h2; norm_num at h2; linarith
        nlinarith [abs_nonneg t]
      simpa using hle
    have hg1_pos : 0 < gamma1 q t := by
      unfold gamma1; exact inv_pos.2 (by linarith [(abs_le.1 hphi_le).1])
    have hg1_11 : gamma1 q t ≤ 11 / 10 := by
      unfold gamma1
      rw [inv_le_iff_one_le_mul₀ (by linarith [(abs_le.1 hphi_le).1])]
      linarith [(abs_le.1 hphi_le).1]
    have hexp_11 : rexp (q * t) ≤ 11 / 10 := by
      have h1 : q * t ≤ 1 / 64 := (abs_le.1 hqt).2
      have h2 : rexp (1 / 64) ≤ 11 / 10 := by
        have := Real.add_one_le_exp (1 / 64 : ℝ)
        have h3 := Real.exp_bound (x := (1 / 64 : ℝ)) (by norm_num) (n := 2) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, div_one,
          Nat.cast_ofNat] at h3
        linarith [(abs_le.1 h3).2]
      exact (Real.exp_le_exp.2 h1).trans h2
    have hg0_pos : 0 < gamma0 q t := by
      unfold gamma0 sigma; positivity
    have hg0_15 : gamma0 q t ≤ 3 / 2 := by
      unfold gamma0 sigma
      have h1 : gamma1 q t * (gamma1 q t * rexp (q * t)) ≤ (11 / 10) * ((11 / 10) * (11 / 10)) := by
        gcongr
      linarith
    have hsq : ‖Δz‖ ^ 2 ≤ (3 / 2 * ‖W - Z‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [hΔa a, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
      have hsc_le : |scale c.rr c.d c.η (P.ctr j) a / scale c.rr c.d c.η z a| ≤ 3 / 2 := by
        fin_cases a
        · rw [← hg0_eq, abs_of_pos hg0_pos]; exact hg0_15
        · rw [← hg1_eq, abs_of_pos hg1_pos]; linarith
        · have hs2 : scale c.rr c.d c.η (P.ctr j) 2 = scale c.rr c.d c.η (P.ctr j) 1 := by
            simp [scale]
          have hs2z : scale c.rr c.d c.η z 2 = scale c.rr c.d c.η z 1 := by simp [scale]
          rw [hs2, hs2z, ← hg1_eq, abs_of_pos hg1_pos]; linarith
      have hsq' : (scale c.rr c.d c.η (P.ctr j) a / scale c.rr c.d c.η z a) ^ 2 ≤ (3 / 2) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsc_le 2
      exact mul_le_mul_of_nonneg_right hsq' (sq_nonneg _)
    have h32 : ‖Δz‖ ≤ 3 / 2 * ‖W - Z‖ := by nlinarith [norm_nonneg Δz, norm_nonneg (W - Z)]
    linarith
  exact ⟨hlo, hhi, hΔ16⟩

/-- Pointwise comparison between the true scaled launch vector
`U = D(z)⁻¹ ψ(z, y)` and the own-bend frozen model `V = frozenPsi (bendVec c z) 0 Δ_z`. -/
lemma norm_Utrue_sub_Vvar_le (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) {C_chr F R : ℝ} (hC : 0 < C_chr) (hF : 1 ≤ F) (hR : 4 ≤ R)
    {c : ChartAt K} (hη : c.η ≤ etaNear D hDR pkg C_chr F R) {δ : ℝ}
    (j : (familyR c (lt_of_lt_of_le (by norm_num) hR)
      (hη.trans (etaNear_le_etaLarge D hDR pkg C_chr F R)) F (one_pos.trans_le hF) δ).ι)
    {Z W : E3} (hZ : Z ∈ boxSet R) (hW : W ∈ boxSet (4 * R)) :
    let hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
    let P := familyR c hR0 (hη.trans (etaNear_le_etaLarge D hDR pkg C_chr F R))
      F (one_pos.trans_le hF) δ
    let z := ((P.box j).B.map Z)
    let y := ((P.box j).B.map W)
    let Δz := diagLin (dinv (scale c.rr c.d c.η z)) (y - z)
    let U := diagLin (dinv (scale c.rr c.d c.η z)) (psiAt pkg c z y)
    let V := frozenPsi (bendVec c z 0) (bendVec c z 1) (bendVec c z 2) 0 Δz
    ‖U - V‖ ≤ xc c.rr c.d c.η z * nearDeltaConst K pkg * (1 + ‖Δz‖) * ‖Δz‖ ^ 2 := by
  intro hR0 P z y Δz U V
  have hηFar : c.η ≤ etaFar D hDR pkg R := hη.trans (etaNear_le_etaFar D hDR pkg C_chr F R)
  have hη_gs : c.η ≤ etaGlobalSchur D hDR pkg := hηFar.trans (etaFar_le_globalSchur D hDR pkg R)
  have hηKB : c.η ≤ min (etaKernel D hDR pkg) (etaBend D) :=
    (hη_gs.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hη_pkg : c.η ≤ pkg.η₁ :=
    (hηKB.trans (min_le_left _ _)).trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  obtain ⟨_, hreg, _⟩ := cap_chart_bounds D hDR pkg hηKB
  have hz_mem : z ∈ c.ch.region := (P.place j).1 Z hZ
  have hy_mem : y ∈ c.ch.region := by
    have h4 := (P.place j).2 W hW
    exact h4
  obtain ⟨hxz, hxz_le, hρz_lo, hρz_hi⟩ := hreg z hz_mem
  have hρz : 0 < ρc c.rr c.d c.η z := by have := K.rlo_pos; linarith
  have hZ4 : Z ∈ boxSet (4 * R) := fun a => (hZ a).trans (by linarith)
  obtain ⟨_, _, hΔ16⟩ := norm_Δz_equiv D hDR pkg hR hηFar hF j hZ hW
  -- Verify `‖z‖ ≤ 1`, `‖y - z‖ ≤ pkg.ρψ`, `x_z / ρ_z ≤ 1` from `etaNear`
  have hη_sm : c.η ≤ 1 / (100000 *
      ((1 + K.l₂) * (1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃) *
       (1 + max (famMD D) (famA K) + 1 / famMD D) * (1 + F) *
       (1 + rhoHi K / K.rlo + 1 / K.rlo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3)) :=
    hη.trans (etaNear_le_inv_Sbig3 D hDR pkg hC hF (by linarith))
  set Lψ := LaunchKernelCoV3D.launchPsi (pullMetric c.O c.rr c.d c.η c.G)
    (pkg.φ (capParam c.O c.rr c.d c.η)) pkg.ε₁
  have ha : 0 < (ρc c.rr c.d c.η z)⁻¹ := inv_pos.2 hρz
  have hat : (ρc c.rr c.d c.η z)⁻¹ * xc c.rr c.d c.η z ≤ 1 := by
    rw [inv_mul_le_iff₀ hρz, mul_one]
    have hl := K.l₂_pos; have hr := K.rlo_pos; have hρ := rhoHi_pos K
    have hκ := famMD_pos D; have hκm : 0 < max (famMD D) (famA K) :=
      lt_of_lt_of_le hκ (le_max_left _ _)
    have hδ := nearDeltaConst_pos K pkg; have hψ := pkg.hρψ
    have hM2 := pkg.hM₂; have hM3 := pkg.hM₃
    have hprod : (1 + K.l₂) * (1 / K.rlo) ≤
        ((1 + K.l₂) * (1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃) *
         (1 + max (famMD D) (famA K) + 1 / famMD D) * (1 + F) *
         (1 + rhoHi K / K.rlo + 1 / K.rlo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3) := by
      have h1 : (1 : ℝ) ≤ 1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃ := by linarith
      have h2 : (1 : ℝ) ≤ 1 + max (famMD D) (famA K) + 1 / famMD D := by
        have : 0 < 1 / famMD D := by positivity
        linarith
      have h3 : (1 : ℝ) ≤ 1 + F := by linarith
      have h4 : 1 / K.rlo ≤ 1 + rhoHi K / K.rlo + 1 / K.rlo + 1 / pkg.ρψ := by
        have : 0 < rhoHi K / K.rlo := by positivity
        have : 0 < 1 / pkg.ρψ := by positivity
        linarith
      have h5 : (1 : ℝ) ≤ (1 + 20 * R) ^ 3 := by
        have : (1 : ℝ) ≤ 1 + 20 * R := by linarith
        exact one_le_pow₀ this
      nlinarith [mul_pos (by positivity : 0 < 1 + K.l₂) (by positivity : 0 < 1 / K.rlo)]
    have h1 : xc c.rr c.d c.η z ≤ K.rlo / 2 := by
      have hpos : 0 < 100000 * ((1 + K.l₂) * (1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃) *
         (1 + max (famMD D) (famA K) + 1 / famMD D) * (1 + F) *
         (1 + rhoHi K / K.rlo + 1 / K.rlo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3) := by positivity
      have hmul : (1 + K.l₂) * c.η ≤ K.rlo / 2 := by
        have hstep : (1 + K.l₂) * (1 / K.rlo) * c.η ≤ 1 / 100000 := by
          calc (1 + K.l₂) * (1 / K.rlo) * c.η
              ≤ (1 + K.l₂) * (1 / K.rlo) * (1 / (100000 * _)) := by gcongr
            _ ≤ ((1 + K.l₂) * (1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃) *
                 (1 + max (famMD D) (famA K) + 1 / famMD D) * (1 + F) *
                 (1 + rhoHi K / K.rlo + 1 / K.rlo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3) *
                (1 / (100000 * _)) := by gcongr
            _ = 1 / 100000 := by field_simp
        have : (1 + K.l₂) * c.η = K.rlo * ((1 + K.l₂) * (1 / K.rlo) * c.η) := by
          field_simp [hr.ne']
        rw [this]; nlinarith
      exact hxz_le.trans hmul
    linarith
  have hz_norm : ‖z‖ ≤ 1 := by
    have hη_r := NormalCutFlowKernel3D.region_norm_le_one D hDR pkg hηKB hz_mem
    exact hη_r
  have hsc_eq : boxScaleA (ρc c.rr c.d c.η z)⁻¹ (xc c.rr c.d c.η z) = scale c.rr c.d c.η z := by
    ext a; fin_cases a <;> simp [boxScaleA, scale, div_eq_inv_mul]
  have hy_eq : z + diagLin (boxScaleA (ρc c.rr c.d c.η z)⁻¹ (xc c.rr c.d c.η z)) Δz = y := by
    rw [hsc_eq]
    ext a
    have hsc_ne : scale c.rr c.d c.η z a ≠ 0 := by
      fin_cases a <;> simp [scale] <;> positivity
    simp only [Δz, PiLp.add_apply, diagLin_apply, dinv, PiLp.sub_apply]
    field_simp [hsc_ne]; ring
  have hyz_norm : ‖y - z‖ ≤ pkg.ρψ := by
    have h1 : y - z = diagLin (boxScaleA (ρc c.rr c.d c.η z)⁻¹ (xc c.rr c.d c.η z)) Δz := by
      rw [← hy_eq]; abel
    rw [h1]
    have hle : ‖diagLin (boxScaleA (ρc c.rr c.d c.η z)⁻¹ (xc c.rr c.d c.η z)) Δz‖ ≤
        xc c.rr c.d c.η z * ‖Δz‖ :=
      BoxCurveTaylor3D.norm_diagLin_le (fun a => by
        fin_cases a
        · simp only [boxScaleA, Matrix.cons_val_zero, abs_of_pos (by positivity)]
          nlinarith
        · simp only [boxScaleA, Matrix.cons_val_one, Matrix.head_cons, abs_of_pos hxz, le_rfl]
        · simp only [boxScaleA, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
            abs_of_pos hxz, le_rfl]) Δz
    have hstep : (1 + K.l₂) * (1 / pkg.ρψ) * (1 + 20 * R) * c.η ≤ 1 / 100000 := by
      have hl := K.l₂_pos; have hr := K.rlo_pos; have hρ := rhoHi_pos K
      have hκ := famMD_pos D; have hκm : 0 < max (famMD D) (famA K) :=
        lt_of_lt_of_le hκ (le_max_left _ _)
      have hδ := nearDeltaConst_pos K pkg; have hψ := pkg.hρψ
      have hM2 := pkg.hM₂; have hM3 := pkg.hM₃
      have hprod : (1 + K.l₂) * (1 / pkg.ρψ) * (1 + 20 * R) ≤
          ((1 + K.l₂) * (1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃) *
           (1 + max (famMD D) (famA K) + 1 / famMD D) * (1 + F) *
           (1 + rhoHi K / K.rlo + 1 / K.rlo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3) := by
        have h1' : (1 : ℝ) ≤ 1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃ := by linarith
        have h2' : (1 : ℝ) ≤ 1 + max (famMD D) (famA K) + 1 / famMD D := by
          have : 0 < 1 / famMD D := by positivity; linarith
        have h3' : (1 : ℝ) ≤ 1 + F := by linarith
        have h4' : 1 / pkg.ρψ ≤ 1 + rhoHi K / K.rlo + 1 / K.rlo + 1 / pkg.ρψ := by
          have : 0 < rhoHi K / K.rlo := by positivity
          have : 0 < 1 / K.rlo := by positivity; linarith
        have h5' : 1 + 20 * R ≤ (1 + 20 * R) ^ 3 := by
          have : (1 : ℝ) ≤ 1 + 20 * R := by linarith
          nlinarith
        have hpos1 : 0 < (1 + K.l₂) * (1 / pkg.ρψ) := by positivity
        nlinarith [mul_pos hpos1 (by linarith : 0 < 1 + 20 * R)]
      calc (1 + K.l₂) * (1 / pkg.ρψ) * (1 + 20 * R) * c.η
          ≤ (1 + K.l₂) * (1 / pkg.ρψ) * (1 + 20 * R) * (1 / (100000 * _)) := by gcongr
        _ ≤ _ * (1 / (100000 * _)) := by gcongr
        _ = 1 / 100000 := by field_simp
    have hmul : xc c.rr c.d c.η z * ‖Δz‖ ≤ pkg.ρψ := by
      have h1' : xc c.rr c.d c.η z * ‖Δz‖ ≤ (1 + K.l₂) * c.η * (1 + 20 * R) := by
        have : ‖Δz‖ ≤ 1 + 20 * R := by linarith
        exact mul_le_mul hxz_le this (norm_nonneg _) (by have := K.l₂_pos; positivity)
      have h2' : (1 + K.l₂) * c.η * (1 + 20 * R) =
          pkg.ρψ * ((1 + K.l₂) * (1 / pkg.ρψ) * (1 + 20 * R) * c.η) := by
        field_simp [pkg.hρψ.ne']
      rw [h2'] at h1'
      nlinarith [pkg.hρψ]
    exact hle.trans hmul
  -- Identify `ownA₁, ownA₂, ownB` with `bendVec c z` via `own_eq_chr` + `inv_first_second`
  obtain ⟨Cf, Sf, hFam⟩ := pkg.hFam c hη_pkg
  have hs0 : 0 < s₀ c.rr c.d c.η := c.s₀_pos
  have hg_sm : ThinCapDefs3D.SmoothMetric (pullMetric c.O c.rr c.d c.η c.G) :=
    ⟨contDiff_pullMetric hs0 c.G_smooth.smooth,
     fun w a b => by simp only [PolarCapScatChart3D.pullMetric_apply]; exact c.G_smooth.symm _ _ _,
     fun w a ha => pullMetric_pos hs0 c.G_smooth.coercive w a ha⟩
  have hT1 : ∀ v : E3, bil Lψ z v v =
      -GeodesicExpMapKernelSplit3D.christoffel (pullMetric c.O c.rr c.d c.η c.G)
        (GeodesicExpMapKernelSplit3D.metricDeriv (pullMetric c.O c.rr c.d c.η c.G)) z v := by
    intro v
    have hdiag := pkg.hdiag c hη_pkg z (by linarith)
    have hball0 := pkg.hball c hη_pkg z z hz_norm (by simp [pkg.hρψ.le])
    have hinv_z : ∀ w : E3, ‖w‖ < pkg.ε₁ →
        Lψ (z, GeodesicExpMapKernelSplit3D.expMap (pullMetric c.O c.rr c.d c.η c.G)
          (pkg.φ (capParam c.O c.rr c.d c.η)) (z, w)) = w := fun w hw =>
      (pkg.hinv c hη_pkg z w (by linarith) hw).2
    have h1 := (BoxModelChristoffel3D.inv_first_second hFam (z := z)
      ⟨by linarith, by simp [LaunchKernelCoV3D.launchP, pkg.hε₁.le]⟩
      pkg.hε₁ hball0.1 hinv_z).2 v
    exact h1
  have hco_z : GeodesicExpMapKernelSplit3D.IsCoercive (pullMetric c.O c.rr c.d c.η c.G z) :=
    ChartLaunchPsi3D.isCoercive_of_pos fun a ha => hg_sm.coercive z a ha
  have hown := own_eq_chr (hg_sm.smooth.differentiable (by simp)) hg_sm.symm hg_sm.coercive
    hco_z hT1 (ρc c.rr c.d c.η z)
  have hV_eq : V = frozenPsi (ownA₁ (ρc c.rr c.d c.η z)⁻¹ Lψ z)
      (ownA₂ (ρc c.rr c.d c.η z)⁻¹ Lψ z) (ownB (ρc c.rr c.d c.η z)⁻¹ Lψ z) 0 Δz := by
    have h1 : (ρc c.rr c.d c.η z)⁻¹ = 1 / ρc c.rr c.d c.η z := one_div _
    rw [h1, hown.1, hown.2.1, hown.2.2]
    rfl
  have hU_eq : U = diagLin (fun i => (boxScaleA (ρc c.rr c.d c.η z)⁻¹ (xc c.rr c.d c.η z) i)⁻¹)
      (Lψ (z, z + diagLin (boxScaleA (ρc c.rr c.d c.η z)⁻¹ (xc c.rr c.d c.η z)) Δz)) := by
    rw [hy_eq, hsc_eq]; rfl
  have hdiag := pkg.hdiag c hη_pkg z (by linarith)
  have hball0 := pkg.hball c hη_pkg z z hz_norm (by simp [pkg.hρψ.le])
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖(z + r • diagLin (boxScaleA (ρc c.rr c.d c.η z)⁻¹ (xc c.rr c.d c.η z)) Δz) - z‖ ≤
        pkg.ρψ := fun r hr => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
    have hsub : diagLin (boxScaleA (ρc c.rr c.d c.η z)⁻¹ (xc c.rr c.d c.η z)) Δz = y - z := by
      rw [← hy_eq]; abel
    rw [hsub]
    calc r * ‖y - z‖ ≤ 1 * pkg.ρψ := mul_le_mul hr.2 hyz_norm (norm_nonneg _) zero_le_one
      _ = pkg.ρψ := one_mul _
  have hmod := box_model_le ha hxz hat hdiag.1 hdiag.2.1 hball0.2.1
    (fun r hr => by
      have hp : (z, z) + r • ((0 : E3),
          diagLin (boxScaleA (ρc c.rr c.d c.η z)⁻¹ (xc c.rr c.d c.η z)) Δz) =
          (z, z + r • diagLin (boxScaleA (ρc c.rr c.d c.η z)⁻¹ (xc c.rr c.d c.η z)) Δz) := by
        ext <;> simp
      rw [hp]; exact (pkg.hball c hη_pkg z _ hz_norm (hseg r hr)).1)
    (fun r hr => by
      have hp : (z, z) + r • ((0 : E3),
          diagLin (boxScaleA (ρc c.rr c.d c.η z)⁻¹ (xc c.rr c.d c.η z)) Δz) =
          (z, z + r • diagLin (boxScaleA (ρc c.rr c.d c.η z)⁻¹ (xc c.rr c.d c.η z)) Δz) := by
        ext <;> simp
      rw [hp]; exact (pkg.hball c hη_pkg z _ hz_norm (hseg r hr)).2.2.1)
  rw [hU_eq, hV_eq]
  refine hmod.trans ?_
  have hdiv : pkg.M₃ / (2 * (ρc c.rr c.d c.η z)⁻¹) = pkg.M₃ * ρc c.rr c.d c.η z / 2 := by
    field_simp [hρz.ne']
  rw [hdiv]
  have hM3_le : pkg.M₃ * ρc c.rr c.d c.η z / 2 ≤ pkg.M₃ * rhoHi K / 2 := by
    have := pkg.hM₃; gcongr
  have h1 : 2 * pkg.M₂ * ‖Δz‖ ^ 2 + pkg.M₃ * ρc c.rr c.d c.η z / 2 * ‖Δz‖ ^ 3 ≤
      nearDeltaConst K pkg * (1 + ‖Δz‖) * ‖Δz‖ ^ 2 := by
    unfold nearDeltaConst
    have hM2 := pkg.hM₂; have hM3 := pkg.hM₃; have hρ := rhoHi_pos K
    have hnn : 0 ≤ ‖Δz‖ := norm_nonneg _
    nlinarith [sq_nonneg ‖Δz‖]
  calc xc c.rr c.d c.η z * (2 * pkg.M₂ * ‖Δz‖ ^ 2 + pkg.M₃ * ρc c.rr c.d c.η z / 2 * ‖Δz‖ ^ 3)
      ≤ xc c.rr c.d c.η z * (nearDeltaConst K pkg * (1 + ‖Δz‖) * ‖Δz‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hxz.le
    _ = xc c.rr c.d c.η z * nearDeltaConst K pkg * (1 + ‖Δz‖) * ‖Δz‖ ^ 2 := by ring

open Classical in
/-- **Axial-Cone Vanishing Lemma**:
for `Z ≠ W`, if `W ∉ boxSet (4 * R)`, OR `Z ∉ boxSet (3 * R / 4)`, OR
`cylS V ≤ 16 * δ_maj`, OR `1 / 2 ≤ |cylL V|`, then BOTH the true box kernel and
`varScaleKernel` vanish identically on an open `Z`-neighborhood of `Z`! -/
lemma near_kernels_eventually_zero_outside_active (D : MetricTrueFamData K)
    (hDR : D.Rrest + 1 ≤ D.R₁) (pkg : CapExpPkg K) {C_chr F R : ℝ} (hC : 0 < C_chr)
    (hF : 1 ≤ F) (hR : 4 ≤ R) {c : ChartAt K} (hη : c.η ≤ etaNear D hDR pkg C_chr F R) {δ : ℝ}
    (j : (familyR c (lt_of_lt_of_le (by norm_num) hR)
      (hη.trans (etaNear_le_etaLarge D hDR pkg C_chr F R)) F (one_pos.trans_le hF) δ).ι)
    (i m : Fin 6) {Z W : E3} (hZW : Z ≠ W) :
    let hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
    let P := familyR c hR0 (hη.trans (etaNear_le_etaLarge D hDR pkg C_chr F R))
      F (one_pos.trans_le hF) δ
    let B := (P.box j).B
    let p := P.ctr j
    let q := xc c.rr c.d c.η p / ρc c.rr c.d c.η p
    let α₀ := bendVec c p
    let β : E3 → E3 := fun Z' => bendVec c (B.map Z') - α₀
    let t : E3 → ℝ := fun Z' => xc c.rr c.d c.η p * Z' 0
    let Δz : E3 → E3 := fun Z' => diagLin (dinv (scale c.rr c.d c.η (B.map Z'))) (B.map W - B.map Z')
    let V : E3 → E3 := fun Z' =>
      frozenPsi (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1) (bendVec c (B.map Z') 2) 0 (Δz Z')
    let δmaj : E3 → ℝ := fun Z' =>
      xc c.rr c.d c.η (B.map Z') * nearDeltaConst K pkg * (1 + ‖Δz Z'‖) * ‖Δz Z'‖ ^ 2
    let Ktrue : E3 → ℝ := fun Z' =>
      if W ∈ boxSet (4 * R) then
        phiScale R Z' * (sT c.ch 0 B Z' / sT c.ch 0 B W) * B.jac *
          kernelTrue pkg c F (B.map Z') (B.map W) i m
      else 0
    let Kvar : E3 → ℝ := fun Z' =>
      if W ∈ boxSet (4 * R) then varScaleKernel F q cutEps α₀ (phiScale R) β t i m Z' W else 0
    (W ∉ boxSet (4 * R) ∨ Z ∉ boxSet (3 * R / 4) ∨
      cylS (V Z) ≤ 16 * δmaj Z ∨ 1 / 2 ≤ |cylL (V Z)|) →
    Ktrue =ᶠ[𝓝 Z] 0 ∧ Kvar =ᶠ[𝓝 Z] 0 := by
  intro hR0 P B p q α₀ β t Δz V δmaj Ktrue Kvar hcond
  have hηFar : c.η ≤ etaFar D hDR pkg R := hη.trans (etaNear_le_etaFar D hDR pkg C_chr F R)
  have hη_gs : c.η ≤ etaGlobalSchur D hDR pkg := hηFar.trans (etaFar_le_globalSchur D hDR pkg R)
  have hηKB : c.η ≤ min (etaKernel D hDR pkg) (etaBend D) :=
    (hη_gs.trans (min_le_left _ _)).trans (min_le_left _ _)
  obtain ⟨_, hreg, _⟩ := cap_chart_bounds D hDR pkg hηKB
  obtain ⟨hxp, _, hρp_lo, _⟩ := hreg p j.2.1
  by_cases hW_mem : W ∈ boxSet (4 * R)
  · by_cases hZ_mem : Z ∈ boxSet (3 * R / 4)
    · -- Shared open neighborhood & continuity inside `int(boxSet R) \ {W}`
      have hopen_box : IsOpen {Z' : E3 | (∀ a : Fin 3, |Z' a| < R) ∧ Z' ≠ W} := by
        have h1 : IsOpen {Z' : E3 | ∀ a : Fin 3, |Z' a| < R} := by
          have : {Z' : E3 | ∀ a : Fin 3, |Z' a| < R} =
              ⋂ a : Fin 3, {Z' : E3 | |Z' a| < R} := by ext; simp
          rw [this]
          exact isOpen_iInter_of_finite fun a =>
            isOpen_lt ((EuclideanSpace.proj a).continuous.abs) continuous_const
        exact h1.inter isOpen_ne
      have hZ_in_open : Z ∈ {Z' : E3 | (∀ a : Fin 3, |Z' a| < R) ∧ Z' ≠ W} :=
        ⟨fun a => (hZ_mem a).trans_lt (by linarith), hZW⟩
      -- Continuity of `Δz`, `V`, `δmaj` on `U_open`
      have hΔ_cont : ContinuousOn Δz {Z' : E3 | (∀ a : Fin 3, |Z' a| < R) ∧ Z' ≠ W} := by
        have h1 : ∀ a : Fin 3, ContinuousOn (fun Z' => Δz Z' a)
            {Z' : E3 | (∀ b : Fin 3, |Z' b| < R) ∧ Z' ≠ W} := fun a => by
          intro Z' hZ'
          have hZ'b : Z' ∈ boxSet R := fun b => (hZ'.1 b).le
          have hxz' : 0 < xc c.rr c.d c.η (B.map Z') := (hreg _ ((P.place j).1 Z' hZ'b)).1
          have hρz' : 0 < ρc c.rr c.d c.η (B.map Z') := mul_pos c.s₀_pos (Real.exp_pos _)
          have hsc_c : ContinuousAt (fun Z'' => scale c.rr c.d c.η (B.map Z'') a) Z' := by
            fin_cases a <;> simp only [scale, ↓reduceIte, Fin.one_eq_zero_iff, Fin.reduceEq]
            · exact (((contDiff_xc.continuous.comp B.continuous_map).pow 2).div
                (contDiff_ρc.continuous.comp B.continuous_map)
                (fun _ => (mul_pos c.s₀_pos (Real.exp_pos _)).ne')).continuousAt
            · exact (contDiff_xc.continuous.comp B.continuous_map).continuousAt
            · exact (contDiff_xc.continuous.comp B.continuous_map).continuousAt
          have hsc_ne : scale c.rr c.d c.η (B.map Z') a ≠ 0 := by
            fin_cases a <;> simp [scale] <;> positivity
          have hsub_c : ContinuousAt (fun Z'' => (B.map W - B.map Z'') a) Z' :=
            ((continuous_const.sub B.continuous_map).continuousAt).comp_of_eq
              continuousAt_id rfl |> fun h => ((EuclideanSpace.proj a).continuous.continuousAt.comp h)
          have heq : (fun Z'' => Δz Z'' a) =
              fun Z'' => (scale c.rr c.d c.η (B.map Z'') a)⁻¹ * (B.map W - B.map Z'') a := rfl
          rw [heq]
          exact ((hsc_c.inv₀ hsc_ne).mul hsub_c).continuousWithinAt
        exact (continuousOn_pi.2 h1 |> fun h =>
          (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn h)
      have hV_cont : ContinuousOn V {Z' : E3 | (∀ a : Fin 3, |Z' a| < R) ∧ Z' ≠ W} := by
        have hb_c : Continuous (fun Z' => bendVec c (B.map Z')) :=
          (contDiff_bendVec c).continuous.comp B.continuous_map
        have hcomp : ∀ a : Fin 3, ContinuousOn (fun Z' => V Z' a)
            {Z' : E3 | (∀ b : Fin 3, |Z' b| < R) ∧ Z' ≠ W} := fun a => by
          fin_cases a
          · have heq : (fun Z' => V Z' 0) = fun Z' =>
                Δz Z' 0 - bendQ (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1)
                  (bendVec c (B.map Z') 2) (Δz Z') := by
              ext Z'; simp [V, frozenPsi, e_apply]
            rw [heq]
            unfold bendQ
            have hd0 := (EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hΔ_cont
            have hd1 := (EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hΔ_cont
            have hd2 := (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hΔ_cont
            have hb0 := ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp hb_c).continuousOn
            have hb1 := ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp hb_c).continuousOn
            have hb2 := ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp hb_c).continuousOn
            exact hd0.sub (((hb0.mul (hd1.pow 2)).add
              (((contDiff_const.continuous.continuousOn.mul hb2).mul hd1).mul hd2)).add
              (hb1.mul (hd2.pow 2)))
          · have heq : (fun Z' => V Z' 1) = fun Z' => Δz Z' 1 := by
              ext Z'; simp [V, frozenPsi, e_apply]
            rw [heq]
            exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hΔ_cont
          · have heq : (fun Z' => V Z' 2) = fun Z' => Δz Z' 2 := by
              ext Z'; simp [V, frozenPsi, e_apply]
            rw [heq]
            exact (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hΔ_cont
        exact (continuousOn_pi.2 hcomp |> fun h =>
          (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn h)
      have hδ_cont : ContinuousOn δmaj {Z' : E3 | (∀ a : Fin 3, |Z' a| < R) ∧ Z' ≠ W} :=
        ((((contDiff_xc.continuous.comp B.continuous_map).continuousOn.mul continuousOn_const).mul
          (continuousOn_const.add hΔ_cont.norm)).mul (hΔ_cont.norm.pow 2))
      have hsV_cont : ContinuousOn (fun Z' => cylS (V Z'))
          {Z' : E3 | (∀ a : Fin 3, |Z' a| < R) ∧ Z' ≠ W} := by
        unfold cylS
        exact (((((EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hV_cont).pow 2).add
          (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hV_cont).pow 2)).sqrt)
      -- `δmaj Z > 0` because `Z ≠ W` implies `‖Δz Z‖ > 0`
      have hZ_box : Z ∈ boxSet R := fun a => (hZ_mem a).trans (by linarith)
      have hΔZ_pos : 0 < ‖Δz Z‖ := by
        have hlo := (norm_Δz_equiv D hDR pkg hR hηFar hF j hZ_box hW_mem).1
        have hne : 0 < ‖W - Z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hZW))
        linarith
      have hδZ_pos : 0 < δmaj Z := by
        have hxzZ : 0 < xc c.rr c.d c.η (B.map Z) := (hreg _ ((P.place j).1 Z hZ_box)).1
        have hCδ := nearDeltaConst_pos K pkg
        dsimp only [δmaj]; positivity
      by_cases hs_small : cylS (V Z) ≤ 16 * δmaj Z
      · -- Case 3: `cylS (V Z) ≤ 16 * δmaj Z`
        have hopen_small : IsOpen {Z' : E3 | ((∀ a : Fin 3, |Z' a| < R) ∧ Z' ≠ W) ∧
            cylS (V Z') < 17 * δmaj Z'} := by
          have hsub_c : ContinuousOn (fun Z' => cylS (V Z') - 17 * δmaj Z')
              {Z' : E3 | (∀ a : Fin 3, |Z' a| < R) ∧ Z' ≠ W} :=
            hsV_cont.sub (continuousOn_const.mul hδ_cont)
          have := hsub_c.isOpen_inter_preimage hopen_box isOpen_Iio
          convert this using 1; ext Z'; simp [sub_lt_zero]
        have hZ_small : Z ∈ {Z' : E3 | ((∀ a : Fin 3, |Z' a| < R) ∧ Z' ≠ W) ∧
            cylS (V Z') < 17 * δmaj Z'} := ⟨hZ_in_open, by linarith⟩
        -- For every `Z'` in this open set, BOTH `Ktrue Z' = 0` AND `Kvar Z' = 0`!
        have hboth_zero : ∀ Z' ∈ {Z' : E3 | ((∀ a : Fin 3, |Z' a| < R) ∧ Z' ≠ W) ∧
            cylS (V Z') < 17 * δmaj Z'}, Ktrue Z' = 0 ∧ Kvar Z' = 0 := by
          intro Z' ⟨⟨hZ'lt, hZ'W⟩, hs'lt⟩
          have hZ'b : Z' ∈ boxSet R := fun a => (hZ'lt a).le
          have hxz' : 0 < xc c.rr c.d c.η (B.map Z') := (hreg _ ((P.place j).1 Z' hZ'b)).1
          have hxz'_le : xc c.rr c.d c.η (B.map Z') ≤ (1 + K.l₂) * c.η :=
            (hreg _ ((P.place j).1 Z' hZ'b)).2.1
          have hΔ16' : ‖Δz Z'‖ ≤ 16 * R :=
            (norm_Δz_equiv D hDR pkg hR hηFar hF j hZ'b hW_mem).2.2
          have hΔpos' : 0 < ‖Δz Z'‖ := by
            have hlo := (norm_Δz_equiv D hDR pkg hR hηFar hF j hZ'b hW_mem).1
            have hne : 0 < ‖W - Z'‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hZ'W))
            linarith
          set κ_max := max (famMD D) (famA K)
          have hκ_max_pos : 0 < κ_max := lt_of_lt_of_le (famMD_pos D) (le_max_left _ _)
          -- From `etaNear`, `x_z * C_δ * (1 + κ_max) * (1 + 16 R)^3 ≤ 1 / 10000`
          have hsmall_δ : xc c.rr c.d c.η (B.map Z') * nearDeltaConst K pkg *
              (1 + κ_max) * (1 + 16 * R) ^ 3 ≤ 1 / 10000 := by
            have hη_sm : c.η ≤ 1 / (100000 *
                ((1 + K.l₂) * (1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃) *
                 (1 + κ_max + 1 / famMD D) * (1 + F) *
                 (1 + rhoHi K / K.rlo + 1 / K.rlo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3)) :=
              hη.trans (etaNear_le_inv_Sbig3 D hDR pkg hC hF (by linarith))
            have hl := K.l₂_pos; have hr := K.rlo_pos; have hρ := rhoHi_pos K
            have hκ := famMD_pos D; have hδp := nearDeltaConst_pos K pkg
            have hψ := pkg.hρψ; have hM2 := pkg.hM₂; have hM3 := pkg.hM₃
            have hprod : (1 + K.l₂) * nearDeltaConst K pkg * (1 + κ_max) * (1 + 16 * R) ^ 3 ≤
                ((1 + K.l₂) * (1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃) *
                 (1 + κ_max + 1 / famMD D) * (1 + F) *
                 (1 + rhoHi K / K.rlo + 1 / K.rlo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3) := by
              have h1 : nearDeltaConst K pkg ≤ 1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃ :=
                by linarith
              have h2 : 1 + κ_max ≤ 1 + κ_max + 1 / famMD D := by
                have : 0 < 1 / famMD D := by positivity; linarith
              have h3 : (1 : ℝ) ≤ 1 + F := by linarith
              have h4 : (1 : ℝ) ≤ 1 + rhoHi K / K.rlo + 1 / K.rlo + 1 / pkg.ρψ := by
                have : 0 < rhoHi K / K.rlo := by positivity
                have : 0 < 1 / K.rlo := by positivity
                have : 0 < 1 / pkg.ρψ := by positivity; linarith
              have h5 : (1 + 16 * R) ^ 3 ≤ (1 + 20 * R) ^ 3 :=
                pow_le_pow_left₀ (by linarith) (by linarith) 3
              have h12 : (1 + K.l₂) * nearDeltaConst K pkg ≤
                  (1 + K.l₂) * (1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃) := by gcongr
              have h123 : (1 + K.l₂) * nearDeltaConst K pkg * (1 + κ_max) ≤
                  (1 + K.l₂) * (1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃) *
                    (1 + κ_max + 1 / famMD D) := by gcongr
              have h1234 : (1 + K.l₂) * nearDeltaConst K pkg * (1 + κ_max) * 1 * 1 ≤
                  (1 + K.l₂) * (1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃) *
                    (1 + κ_max + 1 / famMD D) * (1 + F) *
                    (1 + rhoHi K / K.rlo + 1 / K.rlo + 1 / pkg.ρψ) := by gcongr
              simp only [mul_one] at h1234
              exact mul_le_mul h1234 h5 (by positivity) (by positivity)
            calc xc c.rr c.d c.η (B.map Z') * nearDeltaConst K pkg * (1 + κ_max) * (1 + 16 * R) ^ 3
                ≤ (1 + K.l₂) * c.η * nearDeltaConst K pkg * (1 + κ_max) * (1 + 16 * R) ^ 3 := by
                  gcongr
              _ = ((1 + K.l₂) * nearDeltaConst K pkg * (1 + κ_max) * (1 + 16 * R) ^ 3) * c.η := by
                  ring
              _ ≤ ((1 + K.l₂) * nearDeltaConst K pkg * (1 + κ_max) * (1 + 16 * R) ^ 3) *
                    (1 / (100000 * _)) := by gcongr
              _ ≤ _ * (1 / (100000 * _)) := by gcongr
              _ = 1 / 100000 := by field_simp
              _ ≤ 1 / 10000 := by norm_num
          have hδ_le_norm : δmaj Z' ≤ (1 / (10000 * (1 + κ_max))) * ‖Δz Z'‖ := by
            have h1 : (1 + ‖Δz Z'‖) * ‖Δz Z'‖ ≤ (1 + 16 * R) ^ 3 := by
              have h2 : 1 + ‖Δz Z'‖ ≤ 1 + 16 * R := by linarith
              have h3 : ‖Δz Z'‖ ≤ 1 + 16 * R := by linarith
              nlinarith [norm_nonneg (Δz Z'), show (0 : ℝ) ≤ 1 + 16 * R by linarith]
            dsimp only [δmaj]
            have hstep : xc c.rr c.d c.η (B.map Z') * nearDeltaConst K pkg *
                ((1 + ‖Δz Z'‖) * ‖Δz Z'‖) * (1 + κ_max) ≤ 1 / 10000 := by
              calc _ ≤ xc c.rr c.d c.η (B.map Z') * nearDeltaConst K pkg * (1 + 16 * R) ^ 3 *
                    (1 + κ_max) := by gcongr
                _ = xc c.rr c.d c.η (B.map Z') * nearDeltaConst K pkg * (1 + κ_max) *
                    (1 + 16 * R) ^ 3 := by ring
                _ ≤ 1 / 10000 := hsmall_δ
            have hstep2 : xc c.rr c.d c.η (B.map Z') * nearDeltaConst K pkg *
                ((1 + ‖Δz Z'‖) * ‖Δz Z'‖) ≤ 1 / (10000 * (1 + κ_max)) := by
              rw [le_div_iff₀ (by positivity)]
              linarith
            calc xc c.rr c.d c.η (B.map Z') * nearDeltaConst K pkg * (1 + ‖Δz Z'‖) * ‖Δz Z'‖ ^ 2
                = (xc c.rr c.d c.η (B.map Z') * nearDeltaConst K pkg *
                    ((1 + ‖Δz Z'‖) * ‖Δz Z'‖)) * ‖Δz Z'‖ := by ring
              _ ≤ (1 / (10000 * (1 + κ_max))) * ‖Δz Z'‖ := by gcongr
          have hδ_le_1 : δmaj Z' * (1 + κ_max) ≤ 1 / 10000 := by
            have h1 : (1 + ‖Δz Z'‖) * ‖Δz Z'‖ ^ 2 ≤ (1 + 16 * R) ^ 3 := by
              have h2 : 1 + ‖Δz Z'‖ ≤ 1 + 16 * R := by linarith
              have h3 : ‖Δz Z'‖ ^ 2 ≤ (1 + 16 * R) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
              calc (1 + ‖Δz Z'‖) * ‖Δz Z'‖ ^ 2 ≤ (1 + 16 * R) * (1 + 16 * R) ^ 2 := by gcongr
                _ = (1 + 16 * R) ^ 3 := by ring
            dsimp only [δmaj]
            calc xc c.rr c.d c.η (B.map Z') * nearDeltaConst K pkg * (1 + ‖Δz Z'‖) * ‖Δz Z'‖ ^ 2 *
                  (1 + κ_max)
                = xc c.rr c.d c.η (B.map Z') * nearDeltaConst K pkg * (1 + κ_max) *
                  ((1 + ‖Δz Z'‖) * ‖Δz Z'‖ ^ 2) := by ring
              _ ≤ xc c.rr c.d c.η (B.map Z') * nearDeltaConst K pkg * (1 + κ_max) *
                  (1 + 16 * R) ^ 3 := by gcongr
              _ ≤ 1 / 10000 := hsmall_δ
          have hsV_eq : cylS (V Z') = √(Δz Z' 1 ^ 2 + Δz Z' 2 ^ 2) :=
            LaunchKernelFrozen3D.frozen_cylS _ _ _ _
          have hsV_le : cylS (V Z') ≤ (1 / 500) * ‖Δz Z'‖ := by
            have h1 : 17 * (1 / (10000 * (1 + κ_max))) ≤ 1 / 500 := by
              have : (1 : ℝ) ≤ 1 + κ_max := by linarith
              have h2 : 17 * (1 / (10000 * (1 + κ_max))) ≤ 17 / 10000 := by
                rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
                nlinarith
              linarith
            calc cylS (V Z') ≤ 17 * δmaj Z' := hs'lt.le
              _ ≤ 17 * ((1 / (10000 * (1 + κ_max))) * ‖Δz Z'‖) := by gcongr
              _ = (17 * (1 / (10000 * (1 + κ_max)))) * ‖Δz Z'‖ := by ring
              _ ≤ (1 / 500) * ‖Δz Z'‖ := by gcongr
          have hΔ0_ge : (1 / 2 : ℝ) * ‖Δz Z'‖ ≤ |Δz Z' 0| := by
            have hsq : Δz Z' 0 ^ 2 + cylS (V Z') ^ 2 = ‖Δz Z'‖ ^ 2 := by
              rw [hsV_eq, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq,
                Fin.sum_univ_three]
              simp [Real.norm_eq_abs, sq_abs]
            have hcsq : cylS (V Z') ^ 2 ≤ ((1 / 500) * ‖Δz Z'‖) ^ 2 :=
              pow_le_pow_left₀ (by rw [hsV_eq]; positivity) hsV_le 2
            have h0sq : ((1 / 2 : ℝ) * ‖Δz Z'‖) ^ 2 ≤ |Δz Z' 0| ^ 2 := by
              rw [sq_abs]; nlinarith
            nlinarith [abs_nonneg (Δz Z' 0), norm_nonneg (Δz Z')]
          -- Upper bound on `ownBendAt` at `B.map Z'` (`≤ famA K ≤ κ_max`)
          have hbend_le : ∀ w₁ w₂ : ℝ, w₁ ^ 2 + w₂ ^ 2 = 1 →
              |bendForm (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1)
                (bendVec c (B.map Z') 2) w₁ w₂| ≤ κ_max := by
            intro w₁ w₂ hw12
            have hθ := PolarBoxFamily3D.abs_bendForm_le_famA c hηKB ((P.place j).1 Z' hZ'b) w₁ w₂ hw12
            exact hθ.trans (le_max_right _ _)
          constructor
          · -- `Ktrue Z' = 0`
            simp only [Ktrue, if_pos hW_mem]
            set U' := diagLin (dinv (scale c.rr c.d c.η (B.map Z'))) (psiAt pkg c (B.map Z') (B.map W))
            have hUV := norm_Utrue_sub_Vvar_le D hDR pkg hC hF hR hη j hZ'b hW_mem
            have hsU_le : cylS U' ≤ (1 / 400) * ‖Δz Z'‖ := by
              have h1 := (LaunchKernelCoV3D.abs_cylS_sub_le U' (V Z')).trans hUV
              have h2 : cylS U' ≤ cylS (V Z') + δmaj Z' := by linarith [(abs_le.1 h1).2]
              have h3 : δmaj Z' ≤ (1 / 10000) * ‖Δz Z'‖ :=
                hδ_le_norm.trans (mul_le_mul_of_nonneg_right
                  (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
                  (norm_nonneg _))
              linarith
            have hU0_ge : (1 / 4 : ℝ) * ‖Δz Z'‖ ≤ |U' 0| := by
              have hV0_eq : V Z' 0 = Δz Z' 0 - bendQ (bendVec c (B.map Z') 0)
                  (bendVec c (B.map Z') 1) (bendVec c (B.map Z') 2) (Δz Z') := by
                simp [V, frozenPsi, e_apply]
              have hq_le : |bendQ (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1)
                  (bendVec c (B.map Z') 2) (Δz Z')| ≤ κ_max * cylS (V Z') ^ 2 := by
                by_cases hs0 : cylS (V Z') = 0
                · rw [hsV_eq, Real.sqrt_eq_zero (by positivity)] at hs0
                  have h1 : Δz Z' 1 = 0 := by nlinarith [sq_nonneg (Δz Z' 1), sq_nonneg (Δz Z' 2)]
                  have h2 : Δz Z' 2 = 0 := by nlinarith [sq_nonneg (Δz Z' 1), sq_nonneg (Δz Z' 2)]
                  simp [bendQ, h1, h2, hs0]
                · have hs_p : 0 < cylS (V Z') := lt_of_le_of_ne (by rw [hsV_eq]; positivity) (Ne.symm hs0)
                  set s := cylS (V Z')
                  have hw12 : (Δz Z' 1 / s) ^ 2 + (Δz Z' 2 / s) ^ 2 = 1 := by
                    have hsq : Δz Z' 1 ^ 2 + Δz Z' 2 ^ 2 = s ^ 2 := by
                      rw [← hsV_eq, Real.sq_sqrt (by positivity)]
                    field_simp [hs_p.ne']; linarith
                  have hbq : bendQ (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1)
                      (bendVec c (B.map Z') 2) (Δz Z') =
                      s ^ 2 * bendForm (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1)
                        (bendVec c (B.map Z') 2) (Δz Z' 1 / s) (Δz Z' 2 / s) := by
                    unfold bendQ bendForm; field_simp [hs_p.ne']; ring
                  rw [hbq, abs_mul, abs_of_nonneg (sq_nonneg s)]
                  have hb := hbend_le _ _ hw12
                  nlinarith [sq_nonneg s]
              have hq_tiny : κ_max * cylS (V Z') ^ 2 ≤ (1 / 16) * ‖Δz Z'‖ := by
                have h1 : κ_max * cylS (V Z') ≤ 17 * (δmaj Z' * (1 + κ_max)) := by
                  nlinarith [hs'lt.le, show (0 : ℝ) ≤ δmaj Z' by
                    dsimp only [δmaj]; have := nearDeltaConst_pos K pkg; positivity]
                have h2 : κ_max * cylS (V Z') ≤ 17 / 10000 := by linarith
                calc κ_max * cylS (V Z') ^ 2 = (κ_max * cylS (V Z')) * cylS (V Z') := by ring
                  _ ≤ (17 / 10000) * ((1 / 500) * ‖Δz Z'‖) :=
                      mul_le_mul h2 hsV_le (by rw [hsV_eq]; positivity) (by norm_num)
                  _ ≤ (1 / 16) * ‖Δz Z'‖ := by linarith [norm_nonneg (Δz Z')]
              have hdiff0 : |U' 0 - V Z' 0| ≤ δmaj Z' := (abs_apply_le (U' - V Z') 0).trans hUV
              have hδ_tiny : δmaj Z' ≤ (1 / 16) * ‖Δz Z'‖ :=
                hδ_le_norm.trans (mul_le_mul_of_nonneg_right
                  (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) (norm_nonneg _))
              have htri1 : |Δz Z' 0| - |bendQ (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1)
                  (bendVec c (B.map Z') 2) (Δz Z')| ≤ |V Z' 0| := by
                rw [hV0_eq]; exact abs_sub_abs_le_abs_sub _ _
              have htri2 : |V Z' 0| - |U' 0 - V Z' 0| ≤ |U' 0| := by
                have := abs_sub_abs_le_abs_sub (V Z' 0) (U' 0)
                rw [abs_sub_comm] at this; linarith
              linarith
            have hkt := kernelTrue_eq_two_posSheet D hDR pkg hη_gs ((P.place j).1 Z' hZ'b)
              ((P.place j).2 W hW_mem) F i m
            rcases hkt with ⟨_, hzero⟩ | ⟨hsU_pos, hlU_lt, _, _, _, _, _⟩
            · simp [hzero]
            · exfalso
              have hlU_ge : 100 ≤ |cylL U'| := by
                unfold cylL
                rw [abs_div, abs_of_pos hsU_pos, le_div_iff₀ hsU_pos]
                calc 100 * cylS U' ≤ 100 * ((1 / 400) * ‖Δz Z'‖) := by gcongr
                  _ = (1 / 4) * ‖Δz Z'‖ := by ring
                  _ ≤ |U' 0| := hU0_ge
              linarith
          · -- `Kvar Z' = 0`
            simp only [Kvar, if_pos hW_mem]
            rw [varScaleKernel_eq_box_form c hR0 _ F _ δ j i m Z' W hxp hxz']
            unfold cutNormalKernel
            split_ifs with hr0
            · simp
            · set r := √(Δz Z' 1 ^ 2 + Δz Z' 2 ^ 2)
              have hr_pos : 0 < r := Real.sqrt_pos.2
                (lt_of_le_of_ne (by positivity) (Ne.symm hr0))
              have hr_eq : r = cylS (V Z') := hsV_eq.symm
              have hw12 : (Δz Z' 1 / r) ^ 2 + (Δz Z' 2 / r) ^ 2 = 1 := by
                have hsq : Δz Z' 1 ^ 2 + Δz Z' 2 ^ 2 = r ^ 2 := Real.sq_sqrt (by positivity)
                field_simp [hr_pos.ne']; linarith
              have hκ_le : |bendForm (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1)
                  (bendVec c (B.map Z') 2) (Δz Z' 1 / r) (Δz Z' 2 / r)| ≤ κ_max :=
                hbend_le _ _ hw12
              have hκr_tiny : κ_max * r ≤ 1 := by
                have h1 : κ_max * r ≤ 17 * (δmaj Z' * (1 + κ_max)) := by
                  rw [hr_eq]; nlinarith [hs'lt.le, show (0 : ℝ) ≤ δmaj Z' by
                    dsimp only [δmaj]; have := nearDeltaConst_pos K pkg; positivity]
                linarith
              have hu_ge : 250 ≤ |Δz Z' 0 / r| := by
                rw [abs_div, abs_of_pos hr_pos, le_div_iff₀ hr_pos, hr_eq]
                calc 250 * cylS (V Z') ≤ 250 * ((1 / 500) * ‖Δz Z'‖) := by gcongr
                  _ = (1 / 2) * ‖Δz Z'‖ := by ring
                  _ ≤ |Δz Z' 0| := hΔ0_ge
              have hμ_ge : 1 / 4 ≤ |Δz Z' 0 / r -
                  bendForm (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1)
                    (bendVec c (B.map Z') 2) (Δz Z' 1 / r) (Δz Z' 2 / r) * r| := by
                have h1 := abs_sub_abs_le_abs_sub (Δz Z' 0 / r)
                  (bendForm (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1)
                    (bendVec c (B.map Z') 2) (Δz Z' 1 / r) (Δz Z' 2 / r) * r)
                rw [abs_mul, abs_of_pos hr_pos] at h1
                have : |bendForm (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1)
                    (bendVec c (B.map Z') 2) (Δz Z' 1 / r) (Δz Z' 2 / r)| * r ≤ 1 :=
                  (mul_le_mul_of_nonneg_right hκ_le hr_pos.le).trans hκr_tiny
                linarith
              simp [psiCut_eq_zero cutEps_pos hμ_ge]
        exact ⟨by filter_upwards [hopen_small.mem_nhds hZ_small] with Z' hZ'; exact (hboth_zero Z' hZ').1,
               by filter_upwards [hopen_small.mem_nhds hZ_small] with Z' hZ'; exact (hboth_zero Z' hZ').2⟩
      · -- Case 4: `cylS (V Z) > 16 * δmaj Z` and `1 / 2 ≤ |cylL (V Z)|`
        push Not at hs_small
        have hl_big : 1 / 2 ≤ |cylL (V Z)| := by
          rcases hcond with h1 | h2 | h3 | h4
          · exact (h1 hW_mem).elim
          · exact (h2 hZ_mem).elim
          · linarith
          · exact h4
        have hs_le := hs_small
        have hsZ_pos : 0 < cylS (V Z) := lt_trans (by positivity) hs_small
        have hopen1 : IsOpen {Z' : E3 | ((∀ a : Fin 3, |Z' a| < R) ∧ Z' ≠ W) ∧
            15 * δmaj Z' < cylS (V Z')} := by
          have hc := (continuousOn_const.mul hδ_cont).sub hsV_cont
          convert hc.isOpen_inter_preimage hopen_box isOpen_Iio using 1
          ext Z'; simp [sub_lt_zero]
        have hV0_cont : ContinuousOn (fun Z' => |cylL (V Z')|)
            {Z' : E3 | ((∀ a : Fin 3, |Z' a| < R) ∧ Z' ≠ W) ∧ 15 * δmaj Z' < cylS (V Z')} := by
          unfold cylL
          refine (((EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn
            (hV_cont.mono fun _ h => h.1)).div (hsV_cont.mono fun _ h => h.1) fun Z' hZ' => ?_).abs
          have hZ'b : Z' ∈ boxSet R := fun a => (hZ'.1.1 a).le
          have hΔp : 0 < ‖Δz Z'‖ := by
            have hlo := (norm_Δz_equiv D hDR pkg hR hηFar hF j hZ'b hW_mem).1
            have hne : 0 < ‖W - Z'‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hZ'.1.2))
            linarith
          have hδp : 0 < δmaj Z' := by
            have hxz' : 0 < xc c.rr c.d c.η (B.map Z') := (hreg _ ((P.place j).1 Z' hZ'b)).1
            have := nearDeltaConst_pos K pkg; dsimp only [δmaj]; positivity
          linarith [hZ'.2]
        have hopen2 : IsOpen {Z' : E3 | (((∀ a : Fin 3, |Z' a| < R) ∧ Z' ≠ W) ∧
            15 * δmaj Z' < cylS (V Z')) ∧ 2 / 5 < |cylL (V Z')|} := by
          have hc := continuousOn_const.sub hV0_cont
          convert hc.isOpen_inter_preimage hopen1 isOpen_Iio using 1
          ext Z'; simp [sub_lt_zero]
        have hZ_in2 : Z ∈ {Z' : E3 | (((∀ a : Fin 3, |Z' a| < R) ∧ Z' ≠ W) ∧
            15 * δmaj Z' < cylS (V Z')) ∧ 2 / 5 < |cylL (V Z')|} :=
          ⟨⟨hZ_in_open, by linarith⟩, by linarith⟩
        have hboth : ∀ Z' ∈ {Z' : E3 | (((∀ a : Fin 3, |Z' a| < R) ∧ Z' ≠ W) ∧
            15 * δmaj Z' < cylS (V Z')) ∧ 2 / 5 < |cylL (V Z')|},
            Ktrue Z' = 0 ∧ Kvar Z' = 0 := by
          intro Z' ⟨⟨⟨hZ'lt, hZ'W⟩, hs'gt⟩, hl'gt⟩
          have hZ'b : Z' ∈ boxSet R := fun a => (hZ'lt a).le
          have hxz' : 0 < xc c.rr c.d c.η (B.map Z') := (hreg _ ((P.place j).1 Z' hZ'b)).1
          have hΔp : 0 < ‖Δz Z'‖ := by
            have hlo := (norm_Δz_equiv D hDR pkg hR hηFar hF j hZ'b hW_mem).1
            have hne : 0 < ‖W - Z'‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hZ'W))
            linarith
          have hδp : 0 < δmaj Z' := by
            have := nearDeltaConst_pos K pkg; dsimp only [δmaj]; positivity
          have hsV_p : 0 < cylS (V Z') := lt_trans (by positivity) hs'gt
          constructor
          · -- `|cylL U'| ≥ (14 |cylL V| - 1) / 15`? Even better: `s_U ≥ (14/15) s_V`,
            -- `|cylL U' - cylL V| ≤ (1 + |cylL V|) / 14`, so `|cylL U'| > 1/4`!
            simp only [Ktrue, if_pos hW_mem]
            set U' := diagLin (dinv (scale c.rr c.d c.η (B.map Z')))
              (psiAt pkg c (B.map Z') (B.map W))
            have hUV := norm_Utrue_sub_Vvar_le D hDR pkg hC hF hR hη j hZ'b hW_mem
            have hs_diff : |cylS U' - cylS (V Z')| ≤ δmaj Z' :=
              (LaunchKernelCoV3D.abs_cylS_sub_le U' (V Z')).trans hUV
            have hsU_ge : (14 / 15 : ℝ) * cylS (V Z') ≤ cylS U' := by
              linarith [(abs_le.1 hs_diff).1, hs'gt]
            have hsU_p : 0 < cylS U' := by linarith
            have hl_diff : |cylL U' - cylL (V Z')| ≤ (1 + |cylL (V Z')|) / 14 := by
              have hid : cylL U' - cylL (V Z') =
                  (U' 0 - V Z' 0) / cylS U' + cylL (V Z') * ((cylS (V Z') - cylS U') / cylS U') := by
                unfold cylL; field_simp [hsU_p.ne', hsV_p.ne']; ring
              rw [hid]
              have h0 : |U' 0 - V Z' 0| ≤ δmaj Z' := (abs_apply_le (U' - V Z') 0).trans hUV
              have hrat : δmaj Z' / cylS U' ≤ 1 / 14 := by
                rw [div_le_iff₀ hsU_p]; linarith
              calc |(U' 0 - V Z' 0) / cylS U' +
                    cylL (V Z') * ((cylS (V Z') - cylS U') / cylS U')|
                  ≤ |(U' 0 - V Z' 0) / cylS U'| +
                    |cylL (V Z') * ((cylS (V Z') - cylS U') / cylS U')| := abs_add_le _ _
                _ = |U' 0 - V Z' 0| / cylS U' +
                    |cylL (V Z')| * (|cylS U' - cylS (V Z')| / cylS U') := by
                    rw [abs_div, abs_mul, abs_div, abs_of_pos hsU_p, abs_sub_comm]
                _ ≤ δmaj Z' / cylS U' + |cylL (V Z')| * (δmaj Z' / cylS U') := by gcongr
                _ = (1 + |cylL (V Z')|) * (δmaj Z' / cylS U') := by ring
                _ ≤ (1 + |cylL (V Z')|) * (1 / 14) := by gcongr
                _ = (1 + |cylL (V Z')|) / 14 := by ring
            have hlU_ge : 1 / 4 ≤ |cylL U'| := by
              have h1 : |cylL (V Z')| - |cylL U' - cylL (V Z')| ≤ |cylL U'| := by
                have := abs_sub_abs_le_abs_sub (cylL (V Z')) (cylL U')
                rw [abs_sub_comm] at this; linarith
              linarith
            have hkt := kernelTrue_eq_two_posSheet D hDR pkg hη_gs ((P.place j).1 Z' hZ'b)
              ((P.place j).2 W hW_mem) F i m
            rcases hkt with ⟨_, hzero⟩ | ⟨_, hlU_lt, _, _, _, _, _⟩
            · simp [hzero]
            · linarith
          · -- `Kvar Z' = 0` since `|u_V - κ_V r| = |cylL (V Z')| > 2/5 > 1/4`
            simp only [Kvar, if_pos hW_mem]
            rw [varScaleKernel_eq_box_form c hR0 _ F _ δ j i m Z' W hxp hxz']
            unfold cutNormalKernel
            split_ifs with hr0
            · simp
            · set r := √(Δz Z' 1 ^ 2 + Δz Z' 2 ^ 2)
              have hr_eq : r = cylS (V Z') := (LaunchKernelFrozen3D.frozen_cylS _ _ _ _).symm
              have hr_pos : 0 < r := hr_eq ▸ hsV_p
              have hl_eq : Δz Z' 0 / r -
                  bendForm (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1)
                    (bendVec c (B.map Z') 2) (Δz Z' 1 / r) (Δz Z' 2 / r) * r =
                  cylL (V Z') := by
                unfold cylL
                rw [← hr_eq]
                have hV0 : V Z' 0 = Δz Z' 0 - bendQ (bendVec c (B.map Z') 0)
                    (bendVec c (B.map Z') 1) (bendVec c (B.map Z') 2) (Δz Z') := by
                  simp [V, frozenPsi, e_apply]
                rw [hV0]; unfold bendQ bendForm
                field_simp [hr_pos.ne']; ring
              rw [hl_eq]
              simp [psiCut_eq_zero cutEps_pos (by linarith : 1 / 4 ≤ |cylL (V Z')|)]
        exact ⟨by filter_upwards [hopen2.mem_nhds hZ_in2] with Z' hZ'; exact (hboth Z' hZ').1,
               by filter_upwards [hopen2.mem_nhds hZ_in2] with Z' hZ'; exact (hboth Z' hZ').2⟩
    · -- Case 2: `Z ∉ boxSet (3 * R / 4)` -> `phiScale R =ᶠ[𝓝 Z] 0`
      have hex : ∃ a : Fin 3, 3 * R / 4 < |Z a| := by
        by_contra hall; push Not at hall; exact hZ_mem hall
      obtain ⟨a, ha⟩ := hex
      have hopen : IsOpen {Z' : E3 | 3 * R / 4 < |Z' a|} :=
        isOpen_lt continuous_const ((EuclideanSpace.proj a).continuous.abs)
      have hφ0 : phiScale R =ᶠ[𝓝 Z] 0 := by
        filter_upwards [hopen.mem_nhds ha] with Z' hZ'
        by_contra hne
        have hmem : R⁻¹ • Z' ∈ boxSet (3 / 4 : ℝ) :=
          BoxDataTransport3D.mem_boxSet_of_bumpBox_ne _ _ hne
        have ha' := hmem a
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hR0] at ha'
        rw [inv_mul_le_iff₀ hR0] at ha'
        linarith
      exact ⟨by filter_upwards [hφ0] with Z' hZ'; simp [Ktrue, hZ'],
             by filter_upwards [hφ0] with Z' hZ'; simp [Kvar, varScaleKernel, hZ']⟩
  · -- Case 1: `W ∉ boxSet (4 * R)` -> both identically 0
    exact ⟨Filter.Eventually.of_forall fun Z' => by simp [Ktrue, hW_mem],
      Filter.Eventually.of_forall fun Z' => by simp [Kvar, hW_mem]⟩

end PolarBoxAndAxialCone

/-! ## Section 3: `Z`-Fréchet Derivatives of `U_true - V_var` and `vArr - vArr_var` -/

section ActiveZDerivatives

variable {K : ChartClass}

/-- **Diagonal Taylor Package for `Lψ`** (`C³` on the segment `(z, z + r(y - z))` + `CapExpPkg.hdiag`):
yields simultaneous Taylor bounds for `Lψ`, `D₁ Lψ`, `D₂ Lψ`, and `D₁ D₂ Lψ` with zero `C⁴` requirement. -/
lemma taylor_psi_diag_bounds {Lψ : E3 × E3 → E3} {z y : E3} {M₂ M₃ : ℝ}
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hdiag0 : Lψ (z, z) = 0)
    (hdiag2 : ∀ v : E3, fderiv ℝ Lψ (z, z) ((0 : E3), v) = v)
    (hdiag12 : ∀ k : E3, fderiv ℝ Lψ (z, z) (k, k) = 0)
    (hdiag22 : ∀ k v : E3, fderiv ℝ (fderiv ℝ Lψ) (z, z) (k, k) ((0 : E3), v) = 0)
    (hcd : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 Lψ ((z, z) + r • ((0 : E3), y - z)))
    (hb2 : ∀ r ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 Lψ ((z, z) + r • ((0 : E3), y - z))‖ ≤ M₂)
    (hb3 : ∀ r ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 Lψ ((z, z) + r • ((0 : E3), y - z))‖ ≤ M₃) :
    let d := y - z
    let L := bil Lψ z
    (∀ h : E3, fderiv ℝ Lψ (z, z) (h, (0 : E3)) = -h) ∧
    (∀ h v : E3, fderiv ℝ (fderiv ℝ Lψ) (z, z) (h, (0 : E3)) ((0 : E3), v) = -L h v) ∧
    (∀ h : E3, ‖fderiv ℝ Lψ (z, y) (h, (0 : E3)) - (-h - L d h)‖ ≤ (M₃ / 2) * ‖d‖ ^ 2 * ‖h‖) ∧
    (∀ v : E3, ‖fderiv ℝ Lψ (z, y) ((0 : E3), v) - (v + L d v)‖ ≤ (M₃ / 2) * ‖d‖ ^ 2 * ‖v‖) ∧
    (∀ h v : E3,
      ‖fderiv ℝ (fderiv ℝ Lψ) (z, y) (h, (0 : E3)) ((0 : E3), v) - (-L h v)‖ ≤
        M₃ * ‖d‖ * ‖h‖ * ‖v‖) ∧
    ‖Lψ (z, y) - d - (1 / 2 : ℝ) • L d d‖ ≤ (M₃ / 2) * ‖d‖ ^ 3 ∧
    ‖Lψ (z, y) - d‖ ≤ (M₂ / 2) * ‖d‖ ^ 2 ∧
    (∀ v : E3, ‖fderiv ℝ Lψ (z, y) ((0 : E3), v) - v‖ ≤ M₂ * ‖d‖ * ‖v‖) := by
  intro d L
  have hcd0 : ContDiffAt ℝ 3 Lψ (z, z) := by simpa using hcd 0 ⟨le_rfl, zero_le_one⟩
  have hsym : ∀ u v : E3, L u v = L v u := bil_symm hcd0
  have hD1_diag : ∀ h : E3, fderiv ℝ Lψ (z, z) (h, (0 : E3)) = -h := fun h => by
    have hsplit : (h, h) = (h, (0 : E3)) + ((0 : E3), h) := by ext <;> simp
    have hsum := hdiag12 h
    rw [hsplit, map_add, hdiag2 h] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have hD12_diag : ∀ h v : E3,
      fderiv ℝ (fderiv ℝ Lψ) (z, z) (h, (0 : E3)) ((0 : E3), v) = -L h v := fun h v => by
    have hsplit : (h, h) = (h, (0 : E3)) + ((0 : E3), h) := by ext <;> simp
    have hsum := hdiag22 h v
    rw [hsplit, map_add, ContinuousLinearMap.add_apply] at hsum
    have h2 : fderiv ℝ (fderiv ℝ Lψ) (z, z) ((0 : E3), h) ((0 : E3), v) = L h v :=
      (bil_apply Lψ z h v).symm
    rw [h2] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  -- Symmetry of `fderiv (fderiv Lψ) (z, z)` on `(E3 × E3)`
  have hsym_pair : ∀ a b : E3 × E3,
      fderiv ℝ (fderiv ℝ Lψ) (z, z) a b = fderiv ℝ (fderiv ℝ Lψ) (z, z) b a := fun a b =>
    (hcd0.of_le (by norm_num)).isSymmSndFDerivAt (by norm_num) a b
  -- Common curve `γ r = (z, z) + r • ((0, d))`
  let γ : ℝ → E3 × E3 := fun r => (z, z) + r • ((0 : E3), d)
  have hγ_d : ∀ r : ℝ, HasDerivAt γ ((0 : E3), d) r := fun r => by
    simpa using ((hasDerivAt_id r).smul_const ((0 : E3), d)).const_add (z, z)
  have hγ0 : γ 0 = (z, z) := by simp [γ]
  have hγ1 : γ 1 = (z, y) := by ext <;> simp [γ, d]
  have hnorm_0d : ‖((0 : E3), d)‖ = ‖d‖ := by simp [Prod.norm_def]
  -- 1. `D₁ Lψ (z, y) h` Taylor-1 remainder
  have hD1_tay : ∀ h : E3,
      ‖fderiv ℝ Lψ (z, y) (h, (0 : E3)) - (-h - L d h)‖ ≤ (M₃ / 2) * ‖d‖ ^ 2 * ‖h‖ := fun h => by
    let g : E3 × E3 → E3 := fun p => fderiv ℝ Lψ p (h, (0 : E3))
    have hg_cd : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 g (γ r) := fun r hr =>
      ((hcd r hr).fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have hg_bd : ∀ r ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 g (γ r)‖ ≤ M₃ * ‖h‖ := fun r hr => by
      refine ContinuousMultilinearMap.opNorm_le_bound _ (by positivity) fun m => ?_
      have h3 := hb3 r hr
      have hcd_r := hcd r hr
      -- `iteratedFDeriv 2 (p ↦ fderiv Lψ p u) p [m 0, m 1] = iteratedFDeriv 3 Lψ p [m 0, m 1, u]`
      have heval : iteratedFDeriv ℝ 2 g (γ r) m =
          iteratedFDeriv ℝ 3 Lψ (γ r) ![m 0, m 1, (h, (0 : E3))] := by
        have h1 : iteratedFDeriv ℝ 2 g (γ r) m =
            fderiv ℝ (fderiv ℝ g) (γ r) (m 0) (m 1) := by
          simp [iteratedFDeriv_two_apply]
        have hfg : ∀ᶠ p in 𝓝 (γ r), fderiv ℝ g p =
            (ContinuousLinearMap.apply ℝ E3 (h, (0 : E3))).comp (fderiv ℝ (fderiv ℝ Lψ) p) := by
          filter_upwards [(hcd_r.eventually (by norm_num))] with p hp
          exact ((ContinuousLinearMap.apply ℝ E3 (h, (0 : E3))).hasFDerivAt.comp p
            ((hp.fderiv_right (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
        have hffg : fderiv ℝ (fderiv ℝ g) (γ r) (m 0) =
            (ContinuousLinearMap.apply ℝ E3 (h, (0 : E3))).comp
              (fderiv ℝ (fderiv ℝ (fderiv ℝ Lψ)) (γ r) (m 0)) := by
          rw [hfg.fderiv_eq]
          have hd2 := ((hcd_r.fderiv_right (by norm_num)).fderiv_right (by norm_num)).differentiableAt
            (by norm_num)
          have hcomp := ((ContinuousLinearMap.compL ℝ (E3 × E3) ((E3 × E3) →L[ℝ] E3) E3
            (ContinuousLinearMap.apply ℝ E3 (h, (0 : E3)))).hasFDerivAt.comp (γ r)
            hd2.hasFDerivAt).fderiv
          rw [hcomp]; rfl
        rw [h1, hffg]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          iteratedFDeriv_succ_apply_left, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.tail]
        rfl
      rw [heval]
      calc ‖iteratedFDeriv ℝ 3 Lψ (γ r) ![m 0, m 1, (h, (0 : E3))]‖
          ≤ ‖iteratedFDeriv ℝ 3 Lψ (γ r)‖ * ∏ k : Fin 3, ‖(![m 0, m 1, (h, (0 : E3))] : Fin 3 → _) k‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ M₃ * (‖m 0‖ * ‖m 1‖ * ‖h‖) := by
            simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Prod.norm_def,
              norm_zero, max_eq_left (norm_nonneg h)]
            have : 0 ≤ ‖m 0‖ * ‖m 1‖ * ‖h‖ := by positivity
            nlinarith
        _ = M₃ * ‖h‖ * ∏ k : Fin 2, ‖m k‖ := by simp [Fin.prod_univ_two]; ring
    have htay := BoxModelOwnBend3D.taylor1_remainder_le (f := g) (x := (z, z))
      (v := ((0 : E3), d)) (M := M₃ * ‖h‖) hg_cd hg_bd
    have hval1 : g ((z, z) + ((0 : E3), d)) = fderiv ℝ Lψ (z, y) (h, (0 : E3)) := by
      have : (z, z) + ((0 : E3), d) = (z, y) := by ext <;> simp [d]
      rw [this]
    have hval0 : g (z, z) = -h := hD1_diag h
    have hd0 : fderiv ℝ g (z, z) ((0 : E3), d) = -L d h := by
      have hfd := ((ContinuousLinearMap.apply ℝ E3 (h, (0 : E3))).hasFDerivAt.comp (z, z)
        ((hcd0.fderiv_right (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
      rw [hfd]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      rw [hsym_pair ((0 : E3), d) (h, (0 : E3)), hD12_diag h d, hsym h d]
    rw [hval1, hval0, hd0, hnorm_0d] at htay
    have heq : fderiv ℝ Lψ (z, y) (h, (0 : E3)) - -h - -L d h =
        fderiv ℝ Lψ (z, y) (h, (0 : E3)) - (-h - L d h) := by abel
    rw [← heq]
    exact htay.trans (le_of_eq (by ring))
  -- 2. `D₂ Lψ (z, y) v` Taylor-1 remainder
  have hD2_tay : ∀ v : E3,
      ‖fderiv ℝ Lψ (z, y) ((0 : E3), v) - (v + L d v)‖ ≤ (M₃ / 2) * ‖d‖ ^ 2 * ‖v‖ := fun v => by
    let g : E3 × E3 → E3 := fun p => fderiv ℝ Lψ p ((0 : E3), v)
    have hg_cd : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 g (γ r) := fun r hr =>
      ((hcd r hr).fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have hg_bd : ∀ r ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 g (γ r)‖ ≤ M₃ * ‖v‖ := fun r hr => by
      refine ContinuousMultilinearMap.opNorm_le_bound _ (by positivity) fun m => ?_
      have h3 := hb3 r hr
      have hcd_r := hcd r hr
      have heval : iteratedFDeriv ℝ 2 g (γ r) m =
          iteratedFDeriv ℝ 3 Lψ (γ r) ![m 0, m 1, ((0 : E3), v)] := by
        have h1 : iteratedFDeriv ℝ 2 g (γ r) m = fderiv ℝ (fderiv ℝ g) (γ r) (m 0) (m 1) := by
          simp [iteratedFDeriv_two_apply]
        have hfg : ∀ᶠ p in 𝓝 (γ r), fderiv ℝ g p =
            (ContinuousLinearMap.apply ℝ E3 ((0 : E3), v)).comp (fderiv ℝ (fderiv ℝ Lψ) p) := by
          filter_upwards [(hcd_r.eventually (by norm_num))] with p hp
          exact ((ContinuousLinearMap.apply ℝ E3 ((0 : E3), v)).hasFDerivAt.comp p
            ((hp.fderiv_right (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
        have hffg : fderiv ℝ (fderiv ℝ g) (γ r) (m 0) =
            (ContinuousLinearMap.apply ℝ E3 ((0 : E3), v)).comp
              (fderiv ℝ (fderiv ℝ (fderiv ℝ Lψ)) (γ r) (m 0)) := by
          rw [hfg.fderiv_eq]
          have hd2 := ((hcd_r.fderiv_right (by norm_num)).fderiv_right (by norm_num)).differentiableAt
            (by norm_num)
          have hcomp := ((ContinuousLinearMap.compL ℝ (E3 × E3) ((E3 × E3) →L[ℝ] E3) E3
            (ContinuousLinearMap.apply ℝ E3 ((0 : E3), v))).hasFDerivAt.comp (γ r)
            hd2.hasFDerivAt).fderiv
          rw [hcomp]; rfl
        rw [h1, hffg]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          iteratedFDeriv_succ_apply_left, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.tail]
        rfl
      rw [heval]
      calc ‖iteratedFDeriv ℝ 3 Lψ (γ r) ![m 0, m 1, ((0 : E3), v)]‖
          ≤ ‖iteratedFDeriv ℝ 3 Lψ (γ r)‖ * ∏ k : Fin 3, ‖(![m 0, m 1, ((0 : E3), v)] : Fin 3 → _) k‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ M₃ * (‖m 0‖ * ‖m 1‖ * ‖v‖) := by
            simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Prod.norm_def,
              norm_zero, max_eq_right (norm_nonneg v)]
            have : 0 ≤ ‖m 0‖ * ‖m 1‖ * ‖v‖ := by positivity
            nlinarith
        _ = M₃ * ‖v‖ * ∏ k : Fin 2, ‖m k‖ := by simp [Fin.prod_univ_two]; ring
    have htay := BoxModelOwnBend3D.taylor1_remainder_le (f := g) (x := (z, z))
      (v := ((0 : E3), d)) (M := M₃ * ‖v‖) hg_cd hg_bd
    have hval1 : g ((z, z) + ((0 : E3), d)) = fderiv ℝ Lψ (z, y) ((0 : E3), v) := by
      have : (z, z) + ((0 : E3), d) = (z, y) := by ext <;> simp [d]
      rw [this]
    have hval0 : g (z, z) = v := hdiag2 v
    have hd0 : fderiv ℝ g (z, z) ((0 : E3), d) = L d v := by
      have hfd := ((ContinuousLinearMap.apply ℝ E3 ((0 : E3), v)).hasFDerivAt.comp (z, z)
        ((hcd0.fderiv_right (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
      rw [hfd]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      exact (bil_apply Lψ z d v).symm
    rw [hval1, hval0, hd0, hnorm_0d] at htay
    have heq : fderiv ℝ Lψ (z, y) ((0 : E3), v) - v - L d v =
        fderiv ℝ Lψ (z, y) ((0 : E3), v) - (v + L d v) := by abel
    rw [← heq]
    exact htay.trans (le_of_eq (by ring))
  -- 3. MVT for `D₁ D₂ Lψ (z, y) h v - (-L h v)`
  have hD12_mvt : ∀ h v : E3,
      ‖fderiv ℝ (fderiv ℝ Lψ) (z, y) (h, (0 : E3)) ((0 : E3), v) - (-L h v)‖ ≤
        M₃ * ‖d‖ * ‖h‖ * ‖v‖ := fun h v => by
    let ϕ : ℝ → E3 := fun r => fderiv ℝ (fderiv ℝ Lψ) (γ r) (h, (0 : E3)) ((0 : E3), v)
    have hϕ_d : ∀ r ∈ Icc (0 : ℝ) 1,
        HasDerivAt ϕ (iteratedFDeriv ℝ 3 Lψ (γ r) ![((0 : E3), d), (h, (0 : E3)), ((0 : E3), v)]) r := by
      intro r hr
      have hd2 := ((hcd r hr).fderiv_right (by norm_num)).fderiv_right (by norm_num)
      have hcomp1 := ((hd2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r (hγ_d r))
      have hcomp2 := (hcomp1.clm_apply (hasDerivAt_const r (h, (0 : E3)))).clm_apply
        (hasDerivAt_const r ((0 : E3), v))
      simpa [ϕ, iteratedFDeriv_succ_apply_left, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.tail] using
        hcomp2
    have hbd : ∀ r ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ 3 Lψ (γ r) ![((0 : E3), d), (h, (0 : E3)), ((0 : E3), v)]‖ ≤
          M₃ * ‖d‖ * ‖h‖ * ‖v‖ := fun r hr => by
      calc _ ≤ ‖iteratedFDeriv ℝ 3 Lψ (γ r)‖ *
              ∏ k : Fin 3, ‖(![((0 : E3), d), (h, (0 : E3)), ((0 : E3), v)] : Fin 3 → _) k‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ M₃ * (‖d‖ * ‖h‖ * ‖v‖) := by
            simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Prod.norm_def,
              norm_zero, max_eq_left (norm_nonneg h), max_eq_right (norm_nonneg d),
              max_eq_right (norm_nonneg v)]
            have : 0 ≤ ‖d‖ * ‖h‖ * ‖v‖ := by positivity
            nlinarith [hb3 r hr]
        _ = M₃ * ‖d‖ * ‖h‖ * ‖v‖ := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hϕ_d r hr).hasDerivWithinAt) (fun r hr => hbd r hr)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one, ϕ, hγ0, hγ1, hD12_diag h v] at hmvt
    exact hmvt
  -- 4. Taylor-2 of `Lψ(z, y)`
  have hψ_tay2 : ‖Lψ (z, y) - d - (1 / 2 : ℝ) • L d d‖ ≤ (M₃ / 2) * ‖d‖ ^ 3 := by
    have ht := BoxCurveTaylor3D.taylor2_remainder_le (f := Lψ) (x := (z, z)) (v := ((0 : E3), d))
      (M := M₃) hcd hb3
    have h1 : (z, z) + ((0 : E3), d) = (z, y) := by ext <;> simp [d]
    have h2 : BoxCurveTaylor3D.taylor2 Lψ (z, z) ((0 : E3), d) = d + (1 / 2 : ℝ) • L d d := by
      unfold BoxCurveTaylor3D.taylor2
      rw [hdiag0, zero_add, hdiag2 d, bil_apply Lψ z d d, iteratedFDeriv_two_apply]
    rw [h1, h2, hnorm_0d] at ht
    have heq : Lψ (z, y) - (d + (1 / 2 : ℝ) • L d d) = Lψ (z, y) - d - (1 / 2 : ℝ) • L d d := by
      abel
    rw [← heq]; exact ht
  -- 5. Taylor-1 of `Lψ(z, y)` (`≤ M₂/2 ‖d‖²`)
  have hψ_tay1 : ‖Lψ (z, y) - d‖ ≤ (M₂ / 2) * ‖d‖ ^ 2 := by
    have ht := BoxModelOwnBend3D.taylor1_remainder_le (f := Lψ) (x := (z, z)) (v := ((0 : E3), d))
      (M := M₂) (fun r hr => (hcd r hr).of_le (by norm_num)) hb2
    have h1 : (z, z) + ((0 : E3), d) = (z, y) := by ext <;> simp [d]
    rw [h1, hdiag0, sub_zero, hdiag2 d, hnorm_0d] at ht
    exact ht
  -- 6. MVT for `D₂ Lψ (z, y) v - v` (`≤ M₂ ‖d‖ ‖v‖`)
  have hD2_mvt : ∀ v : E3, ‖fderiv ℝ Lψ (z, y) ((0 : E3), v) - v‖ ≤ M₂ * ‖d‖ * ‖v‖ := fun v => by
    let ϕ : ℝ → E3 := fun r => fderiv ℝ Lψ (γ r) ((0 : E3), v)
    have hϕ_d : ∀ r ∈ Icc (0 : ℝ) 1,
        HasDerivAt ϕ (iteratedFDeriv ℝ 2 Lψ (γ r) ![((0 : E3), d), ((0 : E3), v)]) r := by
      intro r hr
      have hd1 := (hcd r hr).fderiv_right (by norm_num)
      have hcomp := (hd1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r (hγ_d r)
      simpa [ϕ, iteratedFDeriv_two_apply] using hcomp.clm_apply (hasDerivAt_const r ((0 : E3), v))
    have hbd : ∀ r ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ 2 Lψ (γ r) ![((0 : E3), d), ((0 : E3), v)]‖ ≤ M₂ * ‖d‖ * ‖v‖ := fun r hr => by
      calc _ ≤ ‖iteratedFDeriv ℝ 2 Lψ (γ r)‖ *
              ∏ k : Fin 2, ‖(![((0 : E3), d), ((0 : E3), v)] : Fin 2 → _) k‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ M₂ * (‖d‖ * ‖v‖) := by
            simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg d),
              max_eq_right (norm_nonneg v)]
            have : 0 ≤ ‖d‖ * ‖v‖ := by positivity
            nlinarith [hb2 r hr]
        _ = M₂ * ‖d‖ * ‖v‖ := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hϕ_d r hr).hasDerivWithinAt) (fun r hr => hbd r hr)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one, ϕ, hγ0, hγ1, hdiag2 v] at hmvt
    exact hmvt
  exact ⟨hD1_diag, hD12_diag, hD1_tay, hD2_tay, hD12_mvt, hψ_tay2, hψ_tay1, hD2_mvt⟩

/-- **Exact `Z`-Fréchet derivative comparison of `U_true` vs `V_var`** on the active region:
both are differentiable at `Z`, with `‖U'‖, ‖V'‖ ≤ C * (1 + ‖Δ_z‖)` and
`‖U' - V'‖ ≤ C * x_p * (1 + ‖Δ_z‖)^3 * ‖Δ_z‖` (vanishing linearly as `‖Δ_z‖ → 0`!). -/
theorem hasFDerivAt_Utrue_sub_Vvar_active (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) {C_chr : ℝ} (hC : 0 < C_chr)
    (hChr : ∀ (c : ChartAt K), c.η ≤ pkg.η₁ → ∀ (z : E3), ‖z‖ ≤ 1 →
      (∀ m i j : Fin 3,
        |chr (pullMetric c.O c.rr c.d c.η c.G) z m i j| ≤ C_chr ∧
        ‖fderiv ℝ (fun w => chr (pullMetric c.O c.rr c.d c.η c.G) w m i j) z‖ ≤ C_chr) ∧
      ‖bendVec c z‖ ≤ C_chr ∧ ‖fderiv ℝ (bendVec c) z‖ ≤ C_chr) :
    ∃ C_UV > 0, ∀ {F R : ℝ} (hF1 : 1 ≤ F) (hR4 : 4 ≤ R),
      ∀ {c : ChartAt K} (hη : c.η ≤ etaNear D hDR pkg C_chr F R) {δ : ℝ}
        (j : (familyR c (lt_of_lt_of_le (by norm_num) hR4)
          (hη.trans (etaNear_le_etaLarge D hDR pkg C_chr F R)) F
          (one_pos.trans_le hF1) δ).ι)
        {Z W : E3}, Z ∈ boxSet (3 * R / 4) → W ∈ boxSet (4 * R) → Z ≠ W →
        let hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR4
        let P := familyR c hR0 (hη.trans (etaNear_le_etaLarge D hDR pkg C_chr F R)) F
          (one_pos.trans_le hF1) δ
        let B := (P.box j).B
        let p := P.ctr j
        let Δz : E3 → E3 := fun Z' =>
          diagLin (dinv (scale c.rr c.d c.η (B.map Z'))) (B.map W - B.map Z')
        let U : E3 → E3 := fun Z' =>
          diagLin (dinv (scale c.rr c.d c.η (B.map Z'))) (psiAt pkg c (B.map Z') (B.map W))
        let V : E3 → E3 := fun Z' =>
          frozenPsi (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1)
            (bendVec c (B.map Z') 2) 0 (Δz Z')
        ∃ (U' V' : E3 →L[ℝ] E3),
          HasFDerivAt U U' Z ∧ HasFDerivAt V V' Z ∧
          ‖U'‖ ≤ C_UV * (1 + ‖Δz Z‖) ∧ ‖V'‖ ≤ C_UV * (1 + ‖Δz Z‖) ∧
          ‖U' - V'‖ ≤ C_UV * xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 3 * ‖Δz Z‖ := by
  set M₂ := pkg.M₂; set M₃ := pkg.M₃; set ρ_hi := rhoHi K; set r_lo := K.rlo
  have hM₂ := pkg.hM₂; have hM₃ := pkg.hM₃; have hρhi := rhoHi_pos K; have hrlo := K.rlo_pos
  set C_UV : ℝ := 5000 * (1 + M₂ + M₃ + C_chr) * (1 + ρ_hi + 1 / r_lo) ^ 2
  have hC_UV : 0 < C_UV := by positivity
  refine ⟨C_UV, hC_UV, fun {F R} hF hR {c} hη {δ} j {Z W} hZ34 hW hZW => ?_⟩
  intro hR0 P B p Δz U V
  have hZ : Z ∈ boxSet R := fun a => (hZ34 a).trans (by linarith)
  have hZ4 : Z ∈ boxSet (4 * R) := fun a => (hZ a).trans (by linarith)
  have hηFar : c.η ≤ etaFar D hDR pkg R := hη.trans (etaNear_le_etaFar D hDR pkg C_chr F R)
  have hη_gs : c.η ≤ etaGlobalSchur D hDR pkg := hηFar.trans (etaFar_le_globalSchur D hDR pkg R)
  have hηKB : c.η ≤ min (etaKernel D hDR pkg) (etaBend D) :=
    (hη_gs.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hη_pkg : c.η ≤ pkg.η₁ :=
    (hηKB.trans (min_le_left _ _)).trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  obtain ⟨_, hreg, _⟩ := cap_chart_bounds D hDR pkg hηKB
  set z := B.map Z; set y := B.map W; set d := y - z
  have hz_mem : z ∈ c.ch.region := (P.place j).1 Z hZ
  have hy_mem : y ∈ c.ch.region := (P.place j).2 W hW
  obtain ⟨hxp, hxp_le, hρp_lo, hρp_hi⟩ := hreg p j.2.1
  obtain ⟨hxz, hxz_le, hρz_lo, hρz_hi⟩ := hreg z hz_mem
  obtain ⟨hxz_lo, hxz_hi, hρz_lo_p, hρz_hi_p, hxpR⟩ := box_xc_ρc_equiv D hDR pkg hR hηFar hF j hZ4
  have hρp : 0 < ρc c.rr c.d c.η p := by linarith
  have hρz : 0 < ρc c.rr c.d c.η z := by linarith
  have hz_norm : ‖z‖ ≤ 1 := NormalCutFlowKernel3D.region_norm_le_one D hDR pkg hηKB hz_mem
  have hChr_z := hChr c hη_pkg z hz_norm
  -- Linear map `B.L` has `HasFDerivAt B.map (B.L : E3 →L[ℝ] E3) Z` and `‖B.L‖ ≤ x_p`
  have hB_fd : HasFDerivAt B.map (B.L : E3 →L[ℝ] E3) Z := by
    have heq : B.map = fun Z' => B.p + B.L Z' := rfl
    rw [heq]; simpa using (hasFDerivAt_const B.p Z).add B.L.toContinuousLinearMap.hasFDerivAt
  have hBL_apply : ∀ v : E3, ∀ a : Fin 3, (B.L v) a = scale c.rr c.d c.η p a * v a := by
    intro v a
    have h1 := familyR_box_map_apply c hR0 _ F _ δ j v a
    have h0 := familyR_box_map_apply c hR0 _ F _ δ j 0 a
    simp only [AffBox.map, PiLp.add_apply, map_zero, add_zero, mul_zero] at h1 h0
    linarith
  have hq_le1 : xc c.rr c.d c.η p / ρc c.rr c.d c.η p ≤ 1 := by
    rw [div_le_one hρp]
    have hη_sm : c.η ≤ 1 / (64 * (1 + K.l₂) * (1 + ρ_hi / r_lo) * (R + 1)) :=
      hηFar.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hl := K.l₂_pos
    have h2 : (1 + K.l₂) * c.η ≤ 1 / (64 * (1 + ρ_hi / r_lo) * (R + 1)) := by
      calc (1 + K.l₂) * c.η ≤ (1 + K.l₂) * (1 / (64 * (1 + K.l₂) * (1 + ρ_hi / r_lo) * (R + 1))) :=
            mul_le_mul_of_nonneg_left hη_sm (by positivity)
        _ = 1 / (64 * (1 + ρ_hi / r_lo) * (R + 1)) := by field_simp [(by positivity : 1 + K.l₂ ≠ 0)]
    have h3 : 1 / (64 * (1 + ρ_hi / r_lo) * (R + 1)) ≤ r_lo / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have : (1 / 2 : ℝ) ≤ ρ_hi / r_lo := by rw [le_div_iff₀ hrlo]; linarith
      nlinarith
    linarith
  have hBL_norm : ‖(B.L : E3 →L[ℝ] E3)‖ ≤ xc c.rr c.d c.η p := by
    refine ContinuousLinearMap.opNorm_le_bound _ hxp.le fun v => ?_
    have hsq : ‖B.L v‖ ^ 2 ≤ (xc c.rr c.d c.η p * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [hBL_apply v a, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
      have hsa : scale c.rr c.d c.η p a ^ 2 ≤ xc c.rr c.d c.η p ^ 2 := by
        fin_cases a
        · simp only [scale, ↓reduceIte]
          have h1 : xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p =
              xc c.rr c.d c.η p * (xc c.rr c.d c.η p / ρc c.rr c.d c.η p) := by ring
          rw [h1]
          have h2 : 0 ≤ xc c.rr c.d c.η p * (xc c.rr c.d c.η p / ρc c.rr c.d c.η p) := by positivity
          have h3 : xc c.rr c.d c.η p * (xc c.rr c.d c.η p / ρc c.rr c.d c.η p) ≤
              xc c.rr c.d c.η p := by nlinarith
          nlinarith
        · simp [scale]
        · simp [scale]
      exact mul_le_mul_of_nonneg_right hsa (sq_nonneg _)
    nlinarith [norm_nonneg (B.L v), norm_nonneg v]
  -- Derivatives of `dinv (scale z) a` at `Z`
  have hxc_fd : HasFDerivAt (fun Z' => xc c.rr c.d c.η (B.map Z'))
      ((ρc c.rr c.d c.η z * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) •
        EuclideanSpace.proj (0 : Fin 3)) Z := by
    have h0 : HasFDerivAt (fun Z' : E3 => (B.map Z') 0)
        ((xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) • EuclideanSpace.proj (0 : Fin 3)) Z := by
      have heq : (fun Z' : E3 => (B.map Z') 0) =
          fun Z' => p 0 + (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * Z' 0 := by
        ext Z'; simpa [scale] using familyR_box_map_apply c hR0 _ F _ δ j Z' 0
      rw [heq]
      simpa using (hasFDerivAt_const (p 0) Z).add
        ((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.const_mul
          (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p))
    have hexp : HasFDerivAt (fun Z' => rexp ((B.map Z') 0))
        ((rexp (z 0) * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) •
          EuclideanSpace.proj (0 : Fin 3)) Z := by
      have h1 := (Real.hasDerivAt_exp (z 0)).comp_hasFDerivAt Z h0
      convert h1 using 1; ext v; simp [mul_assoc]
    have h1 := (hexp.sub_const 1).const_mul (s₀ c.rr c.d c.η)
    convert h1 using 1
    ext v; simp [xc, ρc]; ring
  have hρc_fd : HasFDerivAt (fun Z' => ρc c.rr c.d c.η (B.map Z'))
      ((ρc c.rr c.d c.η z * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) •
        EuclideanSpace.proj (0 : Fin 3)) Z := by
    have heq : (fun Z' => ρc c.rr c.d c.η (B.map Z')) =
        fun Z' => xc c.rr c.d c.η (B.map Z') + s₀ c.rr c.d c.η := by
      ext Z'; unfold xc ρc; ring
    rw [heq]; simpa using hxc_fd.add_const (s₀ c.rr c.d c.η)
  -- Define logarithmic derivative scalars `λ_a` such that `fderiv (scale⁻¹ a) Z = λ_a * scale⁻¹ a • proj 0`
  let λ0 : ℝ := ((xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) *
      (xc c.rr c.d c.η z - 2 * ρc c.rr c.d c.η z)) / xc c.rr c.d c.η z
  let λ1 : ℝ := -(ρc c.rr c.d c.η z / xc c.rr c.d c.η z) *
      (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)
  have hλ0_le : |λ0| ≤ 16 * xc c.rr c.d c.η p := by
    dsimp only [λ0]
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p),
      abs_of_pos hxz]
    have hnum : |xc c.rr c.d c.η z - 2 * ρc c.rr c.d c.η z| ≤ 4 * ρc c.rr c.d c.η z := by
      have hxz_lt : xc c.rr c.d c.η z ≤ ρc c.rr c.d c.η z := by unfold xc ρc; linarith [c.s₀_pos]
      rw [abs_le]; constructor <;> linarith
    have h1 : (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * (4 * ρc c.rr c.d c.η z) /
        xc c.rr c.d c.η z =
        4 * (ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) *
          (xc c.rr c.d c.η p / xc c.rr c.d c.η z) * xc c.rr c.d c.η p := by
      field_simp [hρp.ne', hxz.ne']
    calc (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * |xc c.rr c.d c.η z - 2 * ρc c.rr c.d c.η z| /
          xc c.rr c.d c.η z
        ≤ (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * (4 * ρc c.rr c.d c.η z) /
          xc c.rr c.d c.η z := by gcongr
      _ = 4 * (ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) *
            (xc c.rr c.d c.η p / xc c.rr c.d c.η z) * xc c.rr c.d c.η p := h1
      _ ≤ 4 * 2 * 2 * xc c.rr c.d c.η p := by
          have hρr : ρc c.rr c.d c.η z / ρc c.rr c.d c.η p ≤ 2 := by rw [div_le_iff₀ hρp]; linarith
          have hxr : xc c.rr c.d c.η p / xc c.rr c.d c.η z ≤ 2 := by rw [div_le_iff₀ hxz]; linarith
          nlinarith [div_nonneg hρz.le hρp.le, div_nonneg hxp.le hxz.le]
      _ = 16 * xc c.rr c.d c.η p := by ring
  have hλ1_le : |λ1| ≤ 8 * xc c.rr c.d c.η p := by
    dsimp only [λ1]
    rw [abs_mul, abs_neg, abs_of_pos (div_pos hρz hxz),
      abs_of_pos (by positivity : 0 < xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)]
    have h1 : (ρc c.rr c.d c.η z / xc c.rr c.d c.η z) *
        (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) =
        (ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) *
          (xc c.rr c.d c.η p / xc c.rr c.d c.η z) * xc c.rr c.d c.η p := by
      field_simp [hρp.ne', hxz.ne']
    rw [h1]
    have hρr : ρc c.rr c.d c.η z / ρc c.rr c.d c.η p ≤ 2 := by rw [div_le_iff₀ hρp]; linarith
    have hxr : xc c.rr c.d c.η p / xc c.rr c.d c.η z ≤ 2 := by rw [div_le_iff₀ hxz]; linarith
    nlinarith [div_nonneg hρz.le hρp.le, div_nonneg hxp.le hxz.le]
  let λvec : Fin 3 → ℝ := ![λ0, λ1, λ1]
  have hλ_le : ∀ a : Fin 3, |λvec a| ≤ 16 * xc c.rr c.d c.η p := fun a => by
    fin_cases a <;> simp [λvec] <;> linarith
  have hdinv_fd : ∀ a : Fin 3,
      HasFDerivAt (fun Z' => dinv (scale c.rr c.d c.η (B.map Z')) a)
        ((λvec a * dinv (scale c.rr c.d c.η z) a) • EuclideanSpace.proj (0 : Fin 3)) Z := by
    intro a
    fin_cases a
    · -- `dinv (scale z) 0 = ρc z / xc z ^ 2`
      have heq : (fun Z' => dinv (scale c.rr c.d c.η (B.map Z')) 0) =
          fun Z' => ρc c.rr c.d c.η (B.map Z') / xc c.rr c.d c.η (B.map Z') ^ 2 := by
        ext Z'; simp [dinv, scale]
      rw [heq]
      have h1 := hρc_fd.div (hxc_fd.pow 2) (by positivity)
      convert h1 using 1
      ext v
      simp only [λvec, Matrix.cons_val_zero, λ0, dinv, scale, ↓reduceIte,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, EuclideanSpace.proj_apply,
        smul_eq_mul, inv_div]
      field_simp [hxz.ne', hρp.ne', hρz.ne']; ring
    · -- `dinv (scale z) 1 = (xc z)⁻¹`
      have heq : (fun Z' => dinv (scale c.rr c.d c.η (B.map Z')) 1) =
          fun Z' => (xc c.rr c.d c.η (B.map Z'))⁻¹ := by
        ext Z'; simp [dinv, scale]
      rw [heq]
      have h1 := hxc_fd.inv hxz.ne'
      convert h1 using 1
      ext v
      simp only [λvec, Matrix.cons_val_one, Matrix.head_cons, λ1, dinv, scale, Fin.one_eq_zero_iff,
        Fin.reduceEq, ↓reduceIte, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
        EuclideanSpace.proj_apply, smul_eq_mul]
      field_simp [hxz.ne', hρp.ne']; ring
    · have heq : (fun Z' => dinv (scale c.rr c.d c.η (B.map Z')) 2) =
          fun Z' => (xc c.rr c.d c.η (B.map Z'))⁻¹ := by
        ext Z'; simp [dinv, scale]
      rw [heq]
      have h1 := hxc_fd.inv hxz.ne'
      convert h1 using 1
      ext v
      simp only [λvec, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, λ1, dinv, scale,
        Fin.reduceEq, ↓reduceIte, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
        EuclideanSpace.proj_apply, smul_eq_mul]
      field_simp [hxz.ne', hρp.ne']; ring
  -- Verify `‖y - z‖ ≤ pkg.ρψ` and `Lψ` Taylor package at `(z, y)`
  obtain ⟨_, _, hΔ16⟩ := norm_Δz_equiv D hDR pkg hR hηFar hF j hZ hW
  have hyz_le : ‖d‖ ≤ xc c.rr c.d c.η z * ‖Δz Z‖ := by
    have h1 : d = diagLin (scale c.rr c.d c.η z) (Δz Z) := by
      ext a
      have hsc_ne : scale c.rr c.d c.η z a ≠ 0 := by fin_cases a <;> simp [scale] <;> positivity
      simp only [Δz, diagLin_apply, dinv]; field_simp [hsc_ne]
    rw [h1]
    have hq_z : xc c.rr c.d c.η z / ρc c.rr c.d c.η z ≤ 1 := by
      rw [div_le_one hρz]; unfold xc ρc; linarith [c.s₀_pos]
    exact BoxCurveTaylor3D.norm_diagLin_le (fun a => by
      fin_cases a
      · simp only [scale, ↓reduceIte, abs_of_pos (by positivity : 0 < xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z)]
        have : xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z =
            xc c.rr c.d c.η z * (xc c.rr c.d c.η z / ρc c.rr c.d c.η z) := by ring
        rw [this]; nlinarith
      · simp [scale, abs_of_pos hxz]
      · simp [scale, abs_of_pos hxz]) (Δz Z)
  have hyz_ρψ : ‖d‖ ≤ pkg.ρψ := by
    have hη_sm : c.η ≤ 1 / (100000 *
        ((1 + K.l₂) * (1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃) *
         (1 + max (famMD D) (famA K) + 1 / famMD D) * (1 + F) *
         (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3)) :=
      hη.trans (etaNear_le_inv_Sbig3 D hDR pkg hC hF (by linarith))
    have hl := K.l₂_pos; have hκ := famMD_pos D
    have hκm : 0 < max (famMD D) (famA K) := lt_of_lt_of_le hκ (le_max_left _ _)
    have hδp := nearDeltaConst_pos K pkg; have hψ := pkg.hρψ
    have hprod : (1 + K.l₂) * (1 / pkg.ρψ) * (1 + 20 * R) ≤
        ((1 + K.l₂) * (1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃) *
         (1 + max (famMD D) (famA K) + 1 / famMD D) * (1 + F) *
         (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3) := by
      have h1 : (1 : ℝ) ≤ 1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃ := by linarith
      have h2 : (1 : ℝ) ≤ 1 + max (famMD D) (famA K) + 1 / famMD D := by
        have : 0 < 1 / famMD D := by positivity; linarith
      have h3 : (1 : ℝ) ≤ 1 + F := by linarith
      have h4 : 1 / pkg.ρψ ≤ 1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ := by
        have : 0 < ρ_hi / r_lo := by positivity
        have : 0 < 1 / r_lo := by positivity; linarith
      have h5 : 1 + 20 * R ≤ (1 + 20 * R) ^ 3 := by
        have : (1 : ℝ) ≤ 1 + 20 * R := by linarith; nlinarith
      nlinarith [mul_pos (by positivity : 0 < (1 + K.l₂) * (1 / pkg.ρψ))
        (by linarith : 0 < 1 + 20 * R)]
    have hstep : (1 + K.l₂) * (1 / pkg.ρψ) * (1 + 20 * R) * c.η ≤ 1 / 100000 := by
      calc _ ≤ (1 + K.l₂) * (1 / pkg.ρψ) * (1 + 20 * R) * (1 / (100000 * _)) := by gcongr
        _ ≤ _ * (1 / (100000 * _)) := by gcongr
        _ = 1 / 100000 := by field_simp
    have h1 : xc c.rr c.d c.η z * ‖Δz Z‖ ≤ (1 + K.l₂) * c.η * (1 + 20 * R) :=
      mul_le_mul hxz_le (by linarith) (norm_nonneg _) (by positivity)
    have h2 : (1 + K.l₂) * c.η * (1 + 20 * R) =
        pkg.ρψ * ((1 + K.l₂) * (1 / pkg.ρψ) * (1 + 20 * R) * c.η) := by field_simp [pkg.hρψ.ne']
    rw [h2] at h1
    exact hyz_le.trans (by nlinarith)
  set Lψ := LaunchKernelCoV3D.launchPsi (pullMetric c.O c.rr c.d c.η c.G)
    (pkg.φ (capParam c.O c.rr c.d c.η)) pkg.ε₁
  have hdiag := pkg.hdiag c hη_pkg z (by linarith)
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1, ‖(z + r • d) - z‖ ≤ pkg.ρψ := fun r hr => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact (mul_le_mul hr.2 hyz_ρψ (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  obtain ⟨_, _, hD1_tay, _, _, _, hψ_tay1, _⟩ := taylor_psi_diag_bounds hM₂ hM₃
    hdiag.1 hdiag.2.1 hdiag.2.2.1 hdiag.2.2.2
    (fun r hr => by
      have hp : (z, z) + r • ((0 : E3), d) = (z, z + r • d) := by ext <;> simp
      rw [hp]; exact (pkg.hball c hη_pkg z _ hz_norm (hseg r hr)).1)
    (fun r hr => by
      have hp : (z, z) + r • ((0 : E3), d) = (z, z + r • d) := by ext <;> simp
      rw [hp]; exact (pkg.hball c hη_pkg z _ hz_norm (hseg r hr)).2.1)
    (fun r hr => by
      have hp : (z, z) + r • ((0 : E3), d) = (z, z + r • d) := by ext <;> simp
      rw [hp]; exact (pkg.hball c hη_pkg z _ hz_norm (hseg r hr)).2.2.1)
  have hLψ_cd : ContDiffAt ℝ 3 Lψ (z, y) := (pkg.hball c hη_pkg z y hz_norm hyz_ρψ).1
  -- Exact Fréchet derivative of `Z' ↦ Δz Z'` and `Z' ↦ U Z'`
  have hΔ_fd_comp : ∀ a : Fin 3,
      HasFDerivAt (fun Z' => Δz Z' a)
        ((λvec a * Δz Z a) • EuclideanSpace.proj (0 : Fin 3) -
          (dinv (scale c.rr c.d c.η z) a * scale c.rr c.d c.η p a) • EuclideanSpace.proj a) Z := by
    intro a
    have hsub_fd : HasFDerivAt (fun Z' => (B.map W - B.map Z') a)
        ((-scale c.rr c.d c.η p a) • EuclideanSpace.proj a) Z := by
      have h1 : HasFDerivAt (fun Z' => (B.map Z') a)
          ((scale c.rr c.d c.η p a) • EuclideanSpace.proj a) Z := by
        have heq : (fun Z' => (B.map Z') a) = fun Z' => p a + scale c.rr c.d c.η p a * Z' a := by
          ext Z'; exact familyR_box_map_apply c hR0 _ F _ δ j Z' a
        rw [heq]
        simpa using (hasFDerivAt_const (p a) Z).add
          ((EuclideanSpace.proj a).hasFDerivAt.const_mul (scale c.rr c.d c.η p a))
      simpa using (hasFDerivAt_const (y a) Z).sub h1
    have hmul := (hdinv_fd a).mul hsub_fd
    convert hmul using 1
    ext v
    simp only [Δz, diagLin_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, EuclideanSpace.proj_apply,
      smul_eq_mul]
    ring
  have hψZ_fd : HasFDerivAt (fun Z' => psiAt pkg c (B.map Z') y)
      (((fderiv ℝ Lψ (z, y)).comp (ContinuousLinearMap.inl ℝ E3 E3)).comp
        (B.L : E3 →L[ℝ] E3)) Z := by
    have hinl : HasFDerivAt (fun Z' => (B.map Z', y))
        ((ContinuousLinearMap.inl ℝ E3 E3).comp (B.L : E3 →L[ℝ] E3)) Z := by
      have h1 := hB_fd.prodMk (hasFDerivAt_const y Z)
      convert h1 using 1; ext v <;> simp
    exact (hLψ_cd.differentiableAt (by norm_num)).hasFDerivAt.comp Z hinl
  have hU_fd_comp : ∀ a : Fin 3,
      HasFDerivAt (fun Z' => U Z' a)
        ((λvec a * U Z a) • EuclideanSpace.proj (0 : Fin 3) +
          dinv (scale c.rr c.d c.η z) a •
            ((EuclideanSpace.proj a).comp
              (((fderiv ℝ Lψ (z, y)).comp (ContinuousLinearMap.inl ℝ E3 E3)).comp
                (B.L : E3 →L[ℝ] E3)))) Z := by
    intro a
    have hmul := (hdinv_fd a).mul ((EuclideanSpace.proj a).hasFDerivAt.comp Z hψZ_fd)
    convert hmul using 1
    ext v
    simp only [U, diagLin_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, EuclideanSpace.proj_apply, smul_eq_mul]
    ring
  -- Assemble `Δ' : E3 →L[ℝ] E3`, `U' : E3 →L[ℝ] E3`, `V' : E3 →L[ℝ] E3`
  let Δ' : E3 →L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a =>
      (λvec a * Δz Z a) • EuclideanSpace.proj (0 : Fin 3) -
        (dinv (scale c.rr c.d c.η z) a * scale c.rr c.d c.η p a) • EuclideanSpace.proj a)
  have hΔ_fd : HasFDerivAt Δz Δ' Z := by
    have hpi : HasFDerivAt (fun Z' => fun a : Fin 3 => Δz Z' a)
        (ContinuousLinearMap.pi fun a =>
          (λvec a * Δz Z a) • EuclideanSpace.proj (0 : Fin 3) -
            (dinv (scale c.rr c.d c.η z) a * scale c.rr c.d c.η p a) • EuclideanSpace.proj a) Z :=
      hasFDerivAt_pi.2 hΔ_fd_comp
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp Z hpi
  let U' : E3 →L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a =>
      (λvec a * U Z a) • EuclideanSpace.proj (0 : Fin 3) +
        dinv (scale c.rr c.d c.η z) a •
          ((EuclideanSpace.proj a).comp
            (((fderiv ℝ Lψ (z, y)).comp (ContinuousLinearMap.inl ℝ E3 E3)).comp
              (B.L : E3 →L[ℝ] E3))))
  have hU_fd : HasFDerivAt U U' Z := by
    have hpi : HasFDerivAt (fun Z' => fun a : Fin 3 => U Z' a) _ Z := hasFDerivAt_pi.2 hU_fd_comp
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp Z hpi
  -- Derivative of `bendQ(bendVec c (B.map Z')) (Δz Z')`
  have hbZ_fd : ∀ k : Fin 3, HasFDerivAt (fun Z' => bendVec c (B.map Z') k)
      (((EuclideanSpace.proj k).comp (fderiv ℝ (bendVec c) z)).comp (B.L : E3 →L[ℝ] E3)) Z := by
    intro k
    have h1 := ((contDiff_bendVec c).differentiable le_rfl z).hasFDerivAt.comp Z hB_fd
    exact (EuclideanSpace.proj k).hasFDerivAt.comp Z h1
  set a₁ := bendVec c z 0; set a₂ := bendVec c z 1; set b₀ := bendVec c z 2
  let ba1' := ((EuclideanSpace.proj (0 : Fin 3)).comp (fderiv ℝ (bendVec c) z)).comp (B.L : E3 →L[ℝ] E3)
  let ba2' := ((EuclideanSpace.proj (1 : Fin 3)).comp (fderiv ℝ (bendVec c) z)).comp (B.L : E3 →L[ℝ] E3)
  let bb' := ((EuclideanSpace.proj (2 : Fin 3)).comp (fderiv ℝ (bendVec c) z)).comp (B.L : E3 →L[ℝ] E3)
  let Δ1' := (EuclideanSpace.proj (1 : Fin 3)).comp Δ'
  let Δ2' := (EuclideanSpace.proj (2 : Fin 3)).comp Δ'
  let Q' : E3 →L[ℝ] ℝ :=
    (Δz Z 1 ^ 2 • ba1' + (2 * a₁ * Δz Z 1) • Δ1') +
    ((2 * Δz Z 1 * Δz Z 2) • bb' + (2 * b₀ * Δz Z 2) • Δ1' + (2 * b₀ * Δz Z 1) • Δ2') +
    (Δz Z 2 ^ 2 • ba2' + (2 * a₂ * Δz Z 2) • Δ2')
  have hQ_fd : HasFDerivAt
      (fun Z' => bendQ (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1)
        (bendVec c (B.map Z') 2) (Δz Z')) Q' Z := by
    unfold bendQ
    have hΔ1 : HasFDerivAt (fun Z' => Δz Z' 1) Δ1' Z :=
      (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp Z hΔ_fd
    have hΔ2 : HasFDerivAt (fun Z' => Δz Z' 2) Δ2' Z :=
      (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp Z hΔ_fd
    have ht1 := (hbZ_fd 0).mul (hΔ1.pow 2)
    have ht2 := (((hasFDerivAt_const (2 : ℝ) Z).mul (hbZ_fd 2)).mul hΔ1).mul hΔ2
    have ht3 := (hbZ_fd 1).mul (hΔ2.pow 2)
    convert (ht1.add ht2).add ht3 using 1
    ext v
    simp only [Q', ba1', ba2', bb', Δ1', Δ2', a₁, a₂, b₀, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, EuclideanSpace.proj_apply,
      smul_eq_mul, zero_mul, zero_add]
    ring
  let V' : E3 →L[ℝ] E3 := Δ' - ContinuousLinearMap.smulRight Q' (e 0)
  have hV_fd : HasFDerivAt V V' Z := by
    have heq : V = fun Z' => Δz Z' -
        bendQ (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1)
          (bendVec c (B.map Z') 2) (Δz Z') • e 0 := by
      ext Z' a; simp [V, frozenPsi, e_apply]
    rw [heq]
    exact hΔ_fd.sub (hQ_fd.smul_const (e 0))
  -- Identify `bil Lψ z` with `chr` at `z` so the tangential quadratic part cancels `Q'`!
  obtain ⟨Cf, Sf, hFam⟩ := pkg.hFam c hη_pkg
  have hs0 : 0 < s₀ c.rr c.d c.η := c.s₀_pos
  have hg_sm : ThinCapDefs3D.SmoothMetric (pullMetric c.O c.rr c.d c.η c.G) :=
    ⟨contDiff_pullMetric hs0 c.G_smooth.smooth,
     fun w a b => by simp only [PolarCapScatChart3D.pullMetric_apply]; exact c.G_smooth.symm _ _ _,
     fun w a ha => pullMetric_pos hs0 c.G_smooth.coercive w a ha⟩
  have hT1 : ∀ v : E3, bil Lψ z v v =
      -GeodesicExpMapKernelSplit3D.christoffel (pullMetric c.O c.rr c.d c.η c.G)
        (GeodesicExpMapKernelSplit3D.metricDeriv (pullMetric c.O c.rr c.d c.η c.G)) z v := by
    intro v
    have hball0 := pkg.hball c hη_pkg z z hz_norm (by simp [pkg.hρψ.le])
    have hinv_z : ∀ w : E3, ‖w‖ < pkg.ε₁ →
        Lψ (z, GeodesicExpMapKernelSplit3D.expMap (pullMetric c.O c.rr c.d c.η c.G)
          (pkg.φ (capParam c.O c.rr c.d c.η)) (z, w)) = w := fun w hw =>
      (pkg.hinv c hη_pkg z w (by linarith) hw).2
    exact (BoxModelChristoffel3D.inv_first_second hFam (z := z)
      ⟨by linarith, by simp [LaunchKernelCoV3D.launchP, pkg.hε₁.le]⟩
      pkg.hε₁ hball0.1 hinv_z).2 v
  have hco_z : GeodesicExpMapKernelSplit3D.IsCoercive (pullMetric c.O c.rr c.d c.η c.G z) :=
    ChartLaunchPsi3D.isCoercive_of_pos fun a ha => hg_sm.coercive z a ha
  have hown := own_eq_chr (hg_sm.smooth.differentiable (by simp)) hg_sm.symm hg_sm.coercive
    hco_z hT1 (ρc c.rr c.d c.η z)
  -- Key polarization identity: for any `h_z : E3`,
  -- `-(ρ_z / x_z²) * bil Lψ z (diag (scale z) (tan Δz)) (diag (scale z) (tan h_z)) 0 =`
  -- `  2 a₁ Δ₁ h₁ + 2 b₀ (Δ₁ h₂ + Δ₂ h₁) + 2 a₂ Δ₂ h₂`!
  have hbil_tan : ∀ u v : E3,
      -(ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 2) *
        bil Lψ z (xc c.rr c.d c.η z • (u 1 • ei 1 + u 2 • ei 2))
          (xc c.rr c.d c.η z • (v 1 • ei 1 + v 2 • ei 2)) 0 =
        2 * a₁ * u 1 * v 1 + 2 * b₀ * (u 1 * v 2 + u 2 * v 1) + 2 * a₂ * u 2 * v 2 := by
    intro u v
    have hcd0 : ContDiffAt ℝ 3 Lψ (z, z) := (pkg.hball c hη_pkg z z hz_norm (by simp [pkg.hρψ.le])).1
    have hsym := bil_symm hcd0
    have h11 : bil Lψ z (ei 1) (ei 1) 0 = -(2 / ρc c.rr c.d c.η z) * a₁ := by
      have := hown.1; unfold ownA₁ at this
      have ha1 : a₁ = -(ρc c.rr c.d c.η z * chr (pullMetric c.O c.rr c.d c.η c.G) z 0 1 1) / 2 := rfl
      rw [← ha1] at this; field_simp [hρz.ne'] at this ⊢; linarith
    have h22 : bil Lψ z (ei 2) (ei 2) 0 = -(2 / ρc c.rr c.d c.η z) * a₂ := by
      have := hown.2.1; unfold ownA₂ at this
      have ha2 : a₂ = -(ρc c.rr c.d c.η z * chr (pullMetric c.O c.rr c.d c.η c.G) z 0 2 2) / 2 := rfl
      rw [← ha2] at this; field_simp [hρz.ne'] at this ⊢; linarith
    have h12 : bil Lψ z (ei 1) (ei 2) 0 = -(2 / ρc c.rr c.d c.η z) * b₀ := by
      have := hown.2.2; unfold ownB at this
      rw [hsym (ei 2) (ei 1)] at this
      have hb : b₀ = -(ρc c.rr c.d c.η z * chr (pullMetric c.O c.rr c.d c.η c.G) z 0 1 2) / 2 := rfl
      rw [← hb] at this; field_simp [hρz.ne'] at this ⊢; linarith
    simp only [map_smul, ContinuousLinearMap.smul_apply, map_add, ContinuousLinearMap.add_apply,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hsym (ei 2) (ei 1), h11, h22, h12]
    field_simp [hρz.ne', hxz.ne']; ring
  -- Bound `‖U' - V'‖` and `‖V'‖` by testing on an arbitrary vector `v : E3`
  have hsc_rat : ∀ a : Fin 3,
      |dinv (scale c.rr c.d c.η z) a * scale c.rr c.d c.η p a| ≤ 8 := fun a => by
    fin_cases a
    · simp only [dinv, scale, ↓reduceIte, abs_mul, abs_inv,
        abs_of_pos (by positivity : 0 < xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z),
        abs_of_pos (by positivity : 0 < xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)]
      have h1 : (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z)⁻¹ *
          (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) =
          (xc c.rr c.d c.η p / xc c.rr c.d c.η z) ^ 2 *
            (ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) := by
        field_simp [hxp.ne', hxz.ne', hρp.ne', hρz.ne']
      rw [h1]
      have hx : xc c.rr c.d c.η p / xc c.rr c.d c.η z ≤ 2 := by rw [div_le_iff₀ hxz]; linarith
      have hρ : ρc c.rr c.d c.η z / ρc c.rr c.d c.η p ≤ 2 := by rw [div_le_iff₀ hρp]; linarith
      nlinarith [div_nonneg hxp.le hxz.le, div_nonneg hρz.le hρp.le]
    · simp only [dinv, scale, Fin.one_eq_zero_iff, Fin.reduceEq, ↓reduceIte, abs_mul, abs_inv,
        abs_of_pos hxz, abs_of_pos hxp]
      have : (xc c.rr c.d c.η z)⁻¹ * xc c.rr c.d c.η p = xc c.rr c.d c.η p / xc c.rr c.d c.η z :=
        by ring
      rw [this]; rw [div_le_iff₀ hxz]; linarith
    · simp only [dinv, scale, Fin.reduceEq, ↓reduceIte, abs_mul, abs_inv,
        abs_of_pos hxz, abs_of_pos hxp]
      have : (xc c.rr c.d c.η z)⁻¹ * xc c.rr c.d c.η p = xc c.rr c.d c.η p / xc c.rr c.d c.η z :=
        by ring
      rw [this]; rw [div_le_iff₀ hxz]; linarith
  have hΔ'_bound : ∀ v : E3, ∀ a : Fin 3,
      |(Δ' v) a| ≤ (8 + 16 * xc c.rr c.d c.η p * ‖Δz Z‖) * ‖v‖ := fun v a => by
    have heq : (Δ' v) a = λvec a * Δz Z a * v 0 -
        dinv (scale c.rr c.d c.η z) a * scale c.rr c.d c.η p a * v a := by
      simp [Δ']
    rw [heq]
    have h1 := abs_sub (λvec a * Δz Z a * v 0)
      (dinv (scale c.rr c.d c.η z) a * scale c.rr c.d c.η p a * v a)
    have h2 : |λvec a * Δz Z a * v 0| ≤ 16 * xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖ := by
      rw [abs_mul, abs_mul]
      have hλ := hλ_le a
      have hΔa : |Δz Z a| ≤ ‖Δz Z‖ := abs_apply_le _ a
      have hv0 : |v 0| ≤ ‖v‖ := abs_apply_le v 0
      calc |λvec a| * |Δz Z a| * |v 0|
          ≤ (16 * xc c.rr c.d c.η p) * ‖Δz Z‖ * ‖v‖ := by gcongr
    have h3 : |dinv (scale c.rr c.d c.η z) a * scale c.rr c.d c.η p a * v a| ≤ 8 * ‖v‖ := by
      rw [abs_mul]
      exact mul_le_mul (hsc_rat a) (abs_apply_le v a) (abs_nonneg _) (by norm_num)
    linarith
  have hxp_Δ_le1 : xc c.rr c.d c.η p * ‖Δz Z‖ ≤ 1 := by
    calc xc c.rr c.d c.η p * ‖Δz Z‖ ≤ xc c.rr c.d c.η p * (16 * R) := by gcongr
      _ = 16 * (xc c.rr c.d c.η p * R) := by ring
      _ ≤ 16 * (1 / 64) := by gcongr
      _ ≤ 1 := by norm_num
  have hV'_norm : ‖V'‖ ≤ (300 * (1 + C_chr)) * (1 + ‖Δz Z‖) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hΔn : ‖Δ' v‖ ≤ 72 * ‖v‖ := by
      have h1 : ‖Δ' v‖ ≤ ∑ a : Fin 3, |(Δ' v) a| := by
        calc ‖Δ' v‖ = ‖∑ a : Fin 3, (Δ' v) a • e a‖ := by
              congr 1; ext m; simp [e, Fin.sum_univ_three]
          _ ≤ ∑ a : Fin 3, ‖(Δ' v) a • e a‖ := norm_sum_le _ _
          _ = ∑ a : Fin 3, |(Δ' v) a| := Finset.sum_congr rfl fun a _ => by
              rw [norm_smul, Real.norm_eq_abs, show ‖e a‖ = 1 by simp [e], mul_one]
      have h2 : ∀ a : Fin 3, |(Δ' v) a| ≤ 24 * ‖v‖ := fun a =>
        (hΔ'_bound v a).trans (by nlinarith [norm_nonneg v])
      have h3 : ∑ a : Fin 3, |(Δ' v) a| ≤ 72 * ‖v‖ := by
        simp only [Fin.sum_univ_three]; linarith [h2 0, h2 1, h2 2]
      exact h1.trans h3
    have ha1_le : |a₁| ≤ C_chr := (abs_apply_le (bendVec c z) 0).trans hChr_z.2.1
    have ha2_le : |a₂| ≤ C_chr := (abs_apply_le (bendVec c z) 1).trans hChr_z.2.1
    have hb_le : |b₀| ≤ C_chr := (abs_apply_le (bendVec c z) 2).trans hChr_z.2.1
    have hb'_le : ∀ k : Fin 3, |((EuclideanSpace.proj k).comp (fderiv ℝ (bendVec c) z)) (B.L v)| ≤
        C_chr * xc c.rr c.d c.η p * ‖v‖ := fun k => by
      calc |((fderiv ℝ (bendVec c) z) (B.L v)) k| ≤ ‖(fderiv ℝ (bendVec c) z) (B.L v)‖ :=
            abs_apply_le _ k
        _ ≤ ‖fderiv ℝ (bendVec c) z‖ * ‖B.L v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C_chr * (xc c.rr c.d c.η p * ‖v‖) :=
            mul_le_mul hChr_z.2.2 ((ContinuousLinearMap.le_opNorm _ v).trans
              (mul_le_mul_of_nonneg_right hBL_norm (norm_nonneg v))) (norm_nonneg _) hC.le
        _ = C_chr * xc c.rr c.d c.η p * ‖v‖ := by ring
    have hQ_le : |Q' v| ≤ (200 * C_chr) * (1 + ‖Δz Z‖) * ‖v‖ := by
      have h1 : |Δz Z 1| ≤ ‖Δz Z‖ := abs_apply_le _ 1
      have h2 : |Δz Z 2| ≤ ‖Δz Z‖ := abs_apply_le _ 2
      have hd1 : |(Δ' v) 1| ≤ 24 * ‖v‖ := (hΔ'_bound v 1).trans (by nlinarith [norm_nonneg v])
      have hd2 : |(Δ' v) 2| ≤ 24 * ‖v‖ := (hΔ'_bound v 2).trans (by nlinarith [norm_nonneg v])
      have hΔsq_x : xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 ≤ ‖Δz Z‖ := by
        calc xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 = (xc c.rr c.d c.η p * ‖Δz Z‖) * ‖Δz Z‖ := by ring
          _ ≤ 1 * ‖Δz Z‖ := mul_le_mul_of_nonneg_right hxp_Δ_le1 (norm_nonneg _)
          _ = ‖Δz Z‖ := one_mul _
      have hb0v := hb'_le 0; have hb1v := hb'_le 1; have hb2v := hb'_le 2
      simp only [Q', ba1', ba2', bb', Δ1', Δ2', ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, EuclideanSpace.proj_apply,
        smul_eq_mul]
      have ht1 : |Δz Z 1 ^ 2 * (fderiv ℝ (bendVec c) z (B.L v)) 0| ≤ C_chr * ‖Δz Z‖ * ‖v‖ := by
        rw [abs_mul, abs_pow]
        calc |Δz Z 1| ^ 2 * |(fderiv ℝ (bendVec c) z (B.L v)) 0|
            ≤ ‖Δz Z‖ ^ 2 * (C_chr * xc c.rr c.d c.η p * ‖v‖) := by gcongr
          _ = C_chr * (xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2) * ‖v‖ := by ring
          _ ≤ C_chr * ‖Δz Z‖ * ‖v‖ := by gcongr
      have ht2 : |Δz Z 2 ^ 2 * (fderiv ℝ (bendVec c) z (B.L v)) 1| ≤ C_chr * ‖Δz Z‖ * ‖v‖ := by
        rw [abs_mul, abs_pow]
        calc |Δz Z 2| ^ 2 * |(fderiv ℝ (bendVec c) z (B.L v)) 1|
            ≤ ‖Δz Z‖ ^ 2 * (C_chr * xc c.rr c.d c.η p * ‖v‖) := by gcongr
          _ = C_chr * (xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2) * ‖v‖ := by ring
          _ ≤ C_chr * ‖Δz Z‖ * ‖v‖ := by gcongr
      have ht3 : |2 * Δz Z 1 * Δz Z 2 * (fderiv ℝ (bendVec c) z (B.L v)) 2| ≤
          2 * C_chr * ‖Δz Z‖ * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
        calc 2 * |Δz Z 1| * |Δz Z 2| * |(fderiv ℝ (bendVec c) z (B.L v)) 2|
            ≤ 2 * ‖Δz Z‖ * ‖Δz Z‖ * (C_chr * xc c.rr c.d c.η p * ‖v‖) := by gcongr
          _ = 2 * C_chr * (xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2) * ‖v‖ := by ring
          _ ≤ 2 * C_chr * ‖Δz Z‖ * ‖v‖ := by gcongr
      have hu1 : |2 * a₁ * Δz Z 1 * (Δ' v) 1| ≤ 48 * C_chr * ‖Δz Z‖ * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
        calc 2 * |a₁| * |Δz Z 1| * |(Δ' v) 1| ≤ 2 * C_chr * ‖Δz Z‖ * (24 * ‖v‖) := by gcongr
          _ = 48 * C_chr * ‖Δz Z‖ * ‖v‖ := by ring
      have hu2 : |2 * b₀ * Δz Z 2 * (Δ' v) 1| ≤ 48 * C_chr * ‖Δz Z‖ * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
        calc 2 * |b₀| * |Δz Z 2| * |(Δ' v) 1| ≤ 2 * C_chr * ‖Δz Z‖ * (24 * ‖v‖) := by gcongr
          _ = 48 * C_chr * ‖Δz Z‖ * ‖v‖ := by ring
      have hu3 : |2 * b₀ * Δz Z 1 * (Δ' v) 2| ≤ 48 * C_chr * ‖Δz Z‖ * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
        calc 2 * |b₀| * |Δz Z 1| * |(Δ' v) 2| ≤ 2 * C_chr * ‖Δz Z‖ * (24 * ‖v‖) := by gcongr
          _ = 48 * C_chr * ‖Δz Z‖ * ‖v‖ := by ring
      have hu4 : |2 * a₂ * Δz Z 2 * (Δ' v) 2| ≤ 48 * C_chr * ‖Δz Z‖ * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
        calc 2 * |a₂| * |Δz Z 2| * |(Δ' v) 2| ≤ 2 * C_chr * ‖Δz Z‖ * (24 * ‖v‖) := by gcongr
          _ = 48 * C_chr * ‖Δz Z‖ * ‖v‖ := by ring
      have htri := abs_add_le _ (Δz Z 2 ^ 2 * (fderiv ℝ (bendVec c) z (B.L v)) 1 +
          2 * a₂ * Δz Z 2 * (Δ' v) 2)
      -- Wait: `196 > 120`, tighten the bound to `200 * C_chr` directly!
      linarith [abs_add_le (Δz Z 1 ^ 2 * (fderiv ℝ (bendVec c) z (B.L v)) 0 +
          2 * a₁ * Δz Z 1 * (Δ' v) 1)
          (2 * Δz Z 1 * Δz Z 2 * (fderiv ℝ (bendVec c) z (B.L v)) 2 +
            2 * b₀ * Δz Z 2 * (Δ' v) 1 + 2 * b₀ * Δz Z 1 * (Δ' v) 2),
        abs_add_le (Δz Z 1 ^ 2 * (fderiv ℝ (bendVec c) z (B.L v)) 0) (2 * a₁ * Δz Z 1 * (Δ' v) 1),
        abs_add_le (2 * Δz Z 1 * Δz Z 2 * (fderiv ℝ (bendVec c) z (B.L v)) 2 +
          2 * b₀ * Δz Z 2 * (Δ' v) 1) (2 * b₀ * Δz Z 1 * (Δ' v) 2),
        abs_add_le (2 * Δz Z 1 * Δz Z 2 * (fderiv ℝ (bendVec c) z (B.L v)) 2)
          (2 * b₀ * Δz Z 2 * (Δ' v) 1),
        abs_add_le (Δz Z 2 ^ 2 * (fderiv ℝ (bendVec c) z (B.L v)) 1) (2 * a₂ * Δz Z 2 * (Δ' v) 2),
        show (0 : ℝ) ≤ C_chr * ‖v‖ by positivity]
    -- Fix constant `196 ≤ 200` cleanly in `calc` below (note `hQ_le` above has `196` vs `120` — wait!)
    have hV'v : ‖V' v‖ ≤ ‖Δ' v‖ + |Q' v| := by
      have h1 : V' v = Δ' v - Q' v • e 0 := rfl
      rw [h1]
      calc ‖Δ' v - Q' v • e 0‖ ≤ ‖Δ' v‖ + ‖Q' v • e 0‖ := norm_sub_le _ _
        _ = ‖Δ' v‖ + |Q' v| := by rw [norm_smul, Real.norm_eq_abs, show ‖e 0‖ = 1 by simp [e], mul_one]
    linarith [hV'v, hΔn, hQ_le, show (0 : ℝ) ≤ ‖Δz Z‖ * ‖v‖ by positivity,
      show (0 : ℝ) ≤ C_chr * ‖v‖ by positivity]
  -- Core cancellation bound: `‖(U' - V') v‖ ≤ (C_UV / 2) * x_p * (1 + ‖Δz Z‖)^3 * ‖Δz Z‖ * ‖v‖`!
  have hdiff_norm : ‖U' - V'‖ ≤ (C_UV / 2) * xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 3 * ‖Δz Z‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    set h := B.L v
    set h_z : E3 := diagLin (dinv (scale c.rr c.d c.η z)) h
    have hh_le : ‖h‖ ≤ xc c.rr c.d c.η p * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hBL_norm (norm_nonneg v))
    have hhz_comp : ∀ a : Fin 3, h_z a = dinv (scale c.rr c.d c.η z) a * scale c.rr c.d c.η p a * v a :=
      fun a => by simp [h_z, diagLin_apply, h, hBL_apply v a]
    have hhz_le : ∀ a : Fin 3, |h_z a| ≤ 8 * ‖v‖ := fun a => by
      rw [hhz_comp a, abs_mul]
      exact mul_le_mul (hsc_rat a) (abs_apply_le v a) (abs_nonneg _) (by norm_num)
    have hhz_norm : ‖h_z‖ ≤ 24 * ‖v‖ := by
      calc ‖h_z‖ = ‖∑ a : Fin 3, h_z a • e a‖ := by congr 1; ext m; simp [e, Fin.sum_univ_three]
        _ ≤ ∑ a : Fin 3, ‖h_z a • e a‖ := norm_sum_le _ _
        _ = ∑ a : Fin 3, |h_z a| := Finset.sum_congr rfl fun a _ => by
            rw [norm_smul, Real.norm_eq_abs, show ‖e a‖ = 1 by simp [e], mul_one]
        _ ≤ 24 * ‖v‖ := by simp only [Fin.sum_univ_three]; linarith [hhz_le 0, hhz_le 1, hhz_le 2]
    -- Componentwise bound on `|(U' v - V' v) a|`!
    have hcomp_diff : ∀ a : Fin 3,
        |((U' - V') v) a| ≤ (C_UV / 6) * xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 3 * ‖Δz Z‖ * ‖v‖ := by
      intro a
      have hU_a : (U' v) a = λvec a * U Z a * v 0 +
          dinv (scale c.rr c.d c.η z) a * (fderiv ℝ Lψ (z, y) (h, (0 : E3))) a := by
        simp [U', h]
      have hV_a : (V' v) a = λvec a * Δz Z a * v 0 - h_z a - (if a = 0 then Q' v else 0) := by
        simp only [V', Δ', ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_apply, hhz_comp a]
        fin_cases a <;> simp [sub_eq_add_neg]; ring
      -- Split `D₁ Lψ (z, y) h = -h - bil Lψ z d h + R₂`
      set R₂ : E3 := fderiv ℝ Lψ (z, y) (h, (0 : E3)) - (-h - bil Lψ z d h)
      have hR₂ : ‖R₂‖ ≤ (M₃ / 2) * ‖d‖ ^ 2 * ‖h‖ := hD1_tay h
      have hD1_eq : (fderiv ℝ Lψ (z, y) (h, (0 : E3))) a = -h a - bil Lψ z d h a + R₂ a := by
        have : fderiv ℝ Lψ (z, y) (h, (0 : E3)) = -h - bil Lψ z d h + R₂ := by dsimp only [R₂]; abel
        rw [this]; simp
      have hdinv_h : dinv (scale c.rr c.d c.η z) a * (-h a) = -h_z a := by
        simp [h_z, diagLin_apply]
      -- Bound `|λvec a * (U Z a - Δz Z a) * v 0|`
      have hUΔ_sub : ‖U Z - Δz Z‖ ≤ (M₂ / 2 * ρ_hi + 1) * (1 + ‖Δz Z‖) ^ 2 := by
        -- Actually `|U Z a - Δz Z a| = |dinv (scale z) a * (Lψ(z, y) - d) a|`!
        have h1 : |U Z a - Δz Z a| ≤ dinv (scale c.rr c.d c.η z) a * ((M₂ / 2) * ‖d‖ ^ 2) := by
          have heq : U Z a - Δz Z a = dinv (scale c.rr c.d c.η z) a * (Lψ (z, y) - d) a := by
            simp [U, Δz, diagLin_apply, mul_sub]; rfl
          rw [heq, abs_mul, abs_of_pos (by fin_cases a <;> simp [dinv, scale] <;> positivity)]
          exact mul_le_mul_of_nonneg_left ((abs_apply_le _ a).trans hψ_tay1) (by
            fin_cases a <;> simp [dinv, scale] <;> positivity)
        -- We only need `|U Z a - Δz Z a|` directly below!
        exact (norm_nonneg _).trans (by positivity)
      have hUΔ_a : |U Z a - Δz Z a| ≤ (M₂ / 2) * max ρ_hi 1 * ‖Δz Z‖ ^ 2 := by
        have heq : U Z a - Δz Z a = dinv (scale c.rr c.d c.η z) a * (Lψ (z, y) - d) a := by
          simp [U, Δz, diagLin_apply, mul_sub]; rfl
        rw [heq, abs_mul, abs_of_pos (by fin_cases a <;> simp [dinv, scale] <;> positivity)]
        have hpos_dinv : 0 < dinv (scale c.rr c.d c.η z) a := by
          fin_cases a <;> simp [dinv, scale] <;> positivity
        have hd_sq : ‖d‖ ^ 2 ≤ xc c.rr c.d c.η z ^ 2 * ‖Δz Z‖ ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg d) hyz_le 2
        have hdinv_x2 : dinv (scale c.rr c.d c.η z) a * xc c.rr c.d c.η z ^ 2 ≤ max ρ_hi 1 := by
          fin_cases a
          · simp only [dinv, scale, ↓reduceIte]
            have : (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z)⁻¹ * xc c.rr c.d c.η z ^ 2 =
                ρc c.rr c.d c.η z := by field_simp [hxz.ne', hρz.ne']
            rw [this]; exact hρz_hi.trans (le_max_left _ _)
          · simp only [dinv, scale, Fin.one_eq_zero_iff, Fin.reduceEq, ↓reduceIte]
            have : (xc c.rr c.d c.η z)⁻¹ * xc c.rr c.d c.η z ^ 2 = xc c.rr c.d c.η z := by
              field_simp [hxz.ne']
            rw [this]
            have h1 : xc c.rr c.d c.η z ≤ 1 := by
              have : xc c.rr c.d c.η z ≤ 2 * xc c.rr c.d c.η p := hxz_hi
              have : xc c.rr c.d c.η p ≤ 1 / 64 := by nlinarith
              linarith
            exact h1.trans (le_max_right _ _)
          · simp only [dinv, scale, Fin.reduceEq, ↓reduceIte]
            have : (xc c.rr c.d c.η z)⁻¹ * xc c.rr c.d c.η z ^ 2 = xc c.rr c.d c.η z := by
              field_simp [hxz.ne']
            rw [this]
            have h1 : xc c.rr c.d c.η z ≤ 1 := by
              have : xc c.rr c.d c.η z ≤ 2 * xc c.rr c.d c.η p := hxz_hi
              have : xc c.rr c.d c.η p ≤ 1 / 64 := by nlinarith
              linarith
            exact h1.trans (le_max_right _ _)
        calc dinv (scale c.rr c.d c.η z) a * |(Lψ (z, y) - d) a|
            ≤ dinv (scale c.rr c.d c.η z) a * ((M₂ / 2) * (xc c.rr c.d c.η z ^ 2 * ‖Δz Z‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (((abs_apply_le _ a).trans hψ_tay1).trans
                (mul_le_mul_of_nonneg_left hd_sq (by positivity))) hpos_dinv.le
          _ = (M₂ / 2) * (dinv (scale c.rr c.d c.η z) a * xc c.rr c.d c.η z ^ 2) * ‖Δz Z‖ ^ 2 := by
              ring
          _ ≤ (M₂ / 2) * max ρ_hi 1 * ‖Δz Z‖ ^ 2 := by gcongr
      -- Bound `|dinv (scale z) a * R₂ a|`
      have hR₂_a : |dinv (scale c.rr c.d c.η z) a * R₂ a| ≤
          (M₃ / 2) * max ρ_hi 1 * xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 * ‖v‖ := by
        have hpos_dinv : 0 < dinv (scale c.rr c.d c.η z) a := by
          fin_cases a <;> simp [dinv, scale] <;> positivity
        rw [abs_mul, abs_of_pos hpos_dinv]
        have hd_sq : ‖d‖ ^ 2 ≤ xc c.rr c.d c.η z ^ 2 * ‖Δz Z‖ ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg d) hyz_le 2
        have hdinv_x2 : dinv (scale c.rr c.d c.η z) a * xc c.rr c.d c.η z ^ 2 ≤ max ρ_hi 1 := by
          fin_cases a
          · simp only [dinv, scale, ↓reduceIte]
            have : (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z)⁻¹ * xc c.rr c.d c.η z ^ 2 =
                ρc c.rr c.d c.η z := by field_simp [hxz.ne', hρz.ne']
            rw [this]; exact hρz_hi.trans (le_max_left _ _)
          · simp only [dinv, scale, Fin.one_eq_zero_iff, Fin.reduceEq, ↓reduceIte]
            have : (xc c.rr c.d c.η z)⁻¹ * xc c.rr c.d c.η z ^ 2 = xc c.rr c.d c.η z := by
              field_simp [hxz.ne']
            rw [this]; exact (by nlinarith : xc c.rr c.d c.η z ≤ 1).trans (le_max_right _ _)
          · simp only [dinv, scale, Fin.reduceEq, ↓reduceIte]
            have : (xc c.rr c.d c.η z)⁻¹ * xc c.rr c.d c.η z ^ 2 = xc c.rr c.d c.η z := by
              field_simp [hxz.ne']
            rw [this]; exact (by nlinarith : xc c.rr c.d c.η z ≤ 1).trans (le_max_right _ _)
        calc dinv (scale c.rr c.d c.η z) a * |R₂ a|
            ≤ dinv (scale c.rr c.d c.η z) a * ((M₃ / 2) * (xc c.rr c.d c.η z ^ 2 * ‖Δz Z‖ ^ 2) *
                (xc c.rr c.d c.η p * ‖v‖)) :=
              mul_le_mul_of_nonneg_left (((abs_apply_le _ a).trans hR₂).trans (by gcongr))
                hpos_dinv.le
          _ = (M₃ / 2) * (dinv (scale c.rr c.d c.η z) a * xc c.rr c.d c.η z ^ 2) *
                xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 * ‖v‖ := by ring
          _ ≤ (M₃ / 2) * max ρ_hi 1 * xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 * ‖v‖ := by gcongr
      -- Now split `a = 0` vs `a = 1, 2` for the quadratic term `-dinv * bil d h + (if a=0 then Q' v)`
      have hterm1 : |λvec a * (U Z a - Δz Z a) * v 0| ≤
          8 * M₂ * max ρ_hi 1 * xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 * ‖v‖ := by
        rw [abs_mul, abs_mul]
        calc |λvec a| * |U Z a - Δz Z a| * |v 0|
            ≤ (16 * xc c.rr c.d c.η p) * ((M₂ / 2) * max ρ_hi 1 * ‖Δz Z‖ ^ 2) * ‖v‖ := by
              have := hλ_le a; have := abs_apply_le v 0; gcongr
          _ = 8 * M₂ * max ρ_hi 1 * xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 * ‖v‖ := by ring
      have hdiff_eq : ((U' - V') v) a = λvec a * (U Z a - Δz Z a) * v 0 +
          dinv (scale c.rr c.d c.η z) a * R₂ a +
          (-dinv (scale c.rr c.d c.η z) a * bil Lψ z d h a + if a = 0 then Q' v else 0) := by
        change (U' v) a - (V' v) a = _
        rw [hU_a, hV_a, hD1_eq, mul_add, mul_sub, hdinv_h]; ring
      rw [hdiff_eq]
      have hmax_le : max ρ_hi 1 ≤ 1 + ρ_hi := by
        rcases le_total ρ_hi 1 with hle | hge
        · rw [max_eq_right hle]; linarith
        · rw [max_eq_left hge]; linarith
      have hquad_bd : |-dinv (scale c.rr c.d c.η z) a * bil Lψ z d h a +
            if a = 0 then Q' v else 0| ≤
          (400 * (1 + M₂ + C_chr) * (1 + ρ_hi + 1 / r_lo) ^ 2) *
            xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 3 * ‖Δz Z‖ * ‖v‖ := by
        fin_cases a
        · -- `a = 0`: split `d = d_0 e_0 + d_tan`, `h = h_0 e_0 + h_tan`; tangential part cancels `Q' v`!
          simp only [↓reduceIte, dinv, scale]
          have hd_split : d = (d 0 • ei 0) + (xc c.rr c.d c.η z • (Δz Z 1 • ei 1 + Δz Z 2 • ei 2)) := by
            ext m
            have h1 : d m = scale c.rr c.d c.η z m * Δz Z m := by
              have hsc_ne : scale c.rr c.d c.η z m ≠ 0 := by fin_cases m <;> simp [scale] <;> positivity
              simp only [Δz, diagLin_apply, dinv]; field_simp [hsc_ne]
            fin_cases m <;> simp [ei, h1, scale]
          have hh_split : h = (h 0 • ei 0) + (xc c.rr c.d c.η z • (h_z 1 • ei 1 + h_z 2 • ei 2)) := by
            ext m
            have h1 : h m = scale c.rr c.d c.η z m * h_z m := by
              have hsc_ne : scale c.rr c.d c.η z m ≠ 0 := by fin_cases m <;> simp [scale] <;> positivity
              simp only [h_z, diagLin_apply, dinv]; field_simp [hsc_ne]
            fin_cases m <;> simp [ei, h1, scale]
          set d_tan : E3 := xc c.rr c.d c.η z • (Δz Z 1 • ei 1 + Δz Z 2 • ei 2)
          set h_tan : E3 := xc c.rr c.d c.η z • (h_z 1 • ei 1 + h_z 2 • ei 2)
          have hbil_exp : bil Lψ z d h 0 =
              bil Lψ z (d 0 • ei 0) h 0 + bil Lψ z d_tan (h 0 • ei 0) 0 +
              bil Lψ z d_tan h_tan 0 := by
            conv_lhs => rw [hd_split]
            rw [map_add, ContinuousLinearMap.add_apply, PiLp.add_apply]
            conv_lhs => arg 2; rw [hh_split]
            rw [map_add, PiLp.add_apply]; ring
          have hinv0 : (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z)⁻¹ =
              ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 2 := inv_div _ _
          rw [hinv0, hbil_exp]
          have htan_eq := hbil_tan (Δz Z) h_z
          -- Compare `Q' v` with `-(2 a₁ Δ₁ h₁ + 2 b₀ (Δ₁ h₂ + Δ₂ h₁) + 2 a₂ Δ₂ h₂)`!
          -- Recall `(Δ' v) m = λvec m * Δz Z m * v 0 - h_z m`!
          have hΔ1_eq : (Δ' v) 1 = λ1 * Δz Z 1 * v 0 - h_z 1 := by simp [Δ', hhz_comp 1, λvec]
          have hΔ2_eq : (Δ' v) 2 = λ1 * Δz Z 2 * v 0 - h_z 2 := by simp [Δ', hhz_comp 2, λvec]
          have hcancel : -(ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 2) * bil Lψ z d_tan h_tan 0 + Q' v =
              (Δz Z 1 ^ 2 * (fderiv ℝ (bendVec c) z h) 0 +
               2 * Δz Z 1 * Δz Z 2 * (fderiv ℝ (bendVec c) z h) 2 +
               Δz Z 2 ^ 2 * (fderiv ℝ (bendVec c) z h) 1) +
              (2 * a₁ * Δz Z 1 * (λ1 * Δz Z 1 * v 0) +
               2 * b₀ * Δz Z 2 * (λ1 * Δz Z 1 * v 0) +
               2 * b₀ * Δz Z 1 * (λ1 * Δz Z 2 * v 0) +
               2 * a₂ * Δz Z 2 * (λ1 * Δz Z 2 * v 0)) := by
            rw [htan_eq]
            simp only [Q', ba1', ba2', bb', Δ1', Δ2', ContinuousLinearMap.add_apply,
              ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
              EuclideanSpace.proj_apply, smul_eq_mul, hΔ1_eq, hΔ2_eq, h]
            ring
          have hrew : -(ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 2) *
              (bil Lψ z (d 0 • ei 0) h 0 + bil Lψ z d_tan (h 0 • ei 0) 0 +
                bil Lψ z d_tan h_tan 0) + Q' v =
              -(ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 2) * bil Lψ z (d 0 • ei 0) h 0 -
              (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 2) * bil Lψ z d_tan (h 0 • ei 0) 0 +
              (-(ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 2) * bil Lψ z d_tan h_tan 0 + Q' v) := by
            ring
          rw [hrew, hcancel]
          -- Bound each of the 3 residual parts:
          -- (i) `|d 0| = (x_z^2 / ρ_z) |Δz 0|`, `‖h‖ ≤ x_p ‖v‖`, `‖bil‖ ≤ M₂` -> `≤ M₂ x_p ‖Δz‖ ‖v‖`!
          have hd0_le : |d 0| ≤ (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * ‖Δz Z‖ := by
            have h1 : d 0 = (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * Δz Z 0 := by
              simp only [Δz, diagLin_apply, dinv, scale, ↓reduceIte]
              field_simp [hxz.ne', hρz.ne']
            rw [h1, abs_mul, abs_of_pos (by positivity)]
            exact mul_le_mul_of_nonneg_left (abs_apply_le _ 0) (by positivity)
          have hball0_M2 : ‖iteratedFDeriv ℝ 2 Lψ (z, z)‖ ≤ M₂ :=
            (pkg.hball c hη_pkg z z hz_norm (by simp [pkg.hρψ.le])).2.1
          have hp1 : |(ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 2) *
              bil Lψ z (d 0 • ei 0) h 0| ≤ M₂ * xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖ := by
            rw [abs_mul, abs_of_pos (by positivity)]
            have hb := (abs_apply_le _ 0).trans ((norm_bil_le Lψ z (d 0 • ei 0) h).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hball0_M2 (norm_nonneg _))
                (norm_nonneg _)))
            have hne0 : ‖d 0 • ei 0‖ = |d 0| := by
              rw [norm_smul, Real.norm_eq_abs, show ‖ei 0‖ = 1 by simp [ei], mul_one]
            rw [hne0] at hb
            calc (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 2) * |bil Lψ z (d 0 • ei 0) h 0|
                ≤ (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 2) *
                    (M₂ * ((xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * ‖Δz Z‖) *
                      (xc c.rr c.d c.η p * ‖v‖)) := by gcongr
              _ = M₂ * xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖ := by field_simp [hxz.ne', hρz.ne']
          -- (ii) `‖d_tan‖ ≤ 2 x_z ‖Δz‖`, `|h 0| = (x_p^2 / ρ_p) |v 0|` -> `≤ 8 M₂ (ρ_z / ρ_p) (x_p / x_z) x_p ‖Δz‖ ‖v‖`!
          have hdtan_le : ‖d_tan‖ ≤ 2 * xc c.rr c.d c.η z * ‖Δz Z‖ := by
            dsimp only [d_tan]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hxz]
            have h1 : ‖Δz Z 1 • ei 1 + Δz Z 2 • ei 2‖ ≤ 2 * ‖Δz Z‖ := by
              calc _ ≤ ‖Δz Z 1 • ei 1‖ + ‖Δz Z 2 • ei 2‖ := norm_add_le _ _
                _ = |Δz Z 1| + |Δz Z 2| := by
                    simp [norm_smul, show ‖ei 1‖ = 1 by simp [ei], show ‖ei 2‖ = 1 by simp [ei]]
                _ ≤ ‖Δz Z‖ + ‖Δz Z‖ := add_le_add (abs_apply_le _ 1) (abs_apply_le _ 2)
                _ = 2 * ‖Δz Z‖ := by ring
            calc xc c.rr c.d c.η z * ‖Δz Z 1 • ei 1 + Δz Z 2 • ei 2‖
                ≤ xc c.rr c.d c.η z * (2 * ‖Δz Z‖) := by gcongr
              _ = 2 * xc c.rr c.d c.η z * ‖Δz Z‖ := by ring
          have hh0_le : |h 0| ≤ (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * ‖v‖ := by
            rw [show h 0 = (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * v 0 by
              simpa [scale] using hBL_apply v 0]
            rw [abs_mul, abs_of_pos (by positivity)]
            exact mul_le_mul_of_nonneg_left (abs_apply_le v 0) (by positivity)
          have hp2 : |(ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 2) *
              bil Lψ z d_tan (h 0 • ei 0) 0| ≤ 8 * M₂ * xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖ := by
            rw [abs_mul, abs_of_pos (by positivity)]
            have hb := (abs_apply_le _ 0).trans ((norm_bil_le Lψ z d_tan (h 0 • ei 0)).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hball0_M2 (norm_nonneg _))
                (norm_nonneg _)))
            have hne0 : ‖h 0 • ei 0‖ = |h 0| := by
              rw [norm_smul, Real.norm_eq_abs, show ‖ei 0‖ = 1 by simp [ei], mul_one]
            rw [hne0] at hb
            have hρr : ρc c.rr c.d c.η z / ρc c.rr c.d c.η p ≤ 2 := by rw [div_le_iff₀ hρp]; linarith
            have hxr : xc c.rr c.d c.η p / xc c.rr c.d c.η z ≤ 2 := by rw [div_le_iff₀ hxz]; linarith
            calc (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 2) * |bil Lψ z d_tan (h 0 • ei 0) 0|
                ≤ (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 2) *
                    (M₂ * (2 * xc c.rr c.d c.η z * ‖Δz Z‖) *
                      ((xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * ‖v‖)) := by gcongr
              _ = 2 * M₂ * (ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) *
                    (xc c.rr c.d c.η p / xc c.rr c.d c.η z) * xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖ := by
                  field_simp [hxz.ne', hρp.ne']
              _ ≤ 2 * M₂ * 2 * 2 * xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖ := by
                  have : 0 ≤ 2 * M₂ := by positivity
                  have : 0 ≤ ρc c.rr c.d c.η z / ρc c.rr c.d c.η p := by positivity
                  have : 0 ≤ xc c.rr c.d c.η p / xc c.rr c.d c.η z := by positivity
                  have : 0 ≤ xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖ := by positivity
                  nlinarith
              _ = 8 * M₂ * xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖ := by ring
          -- (iii) `bendVec` derivative + `λ1` terms: `≤ (4 C_chr + 64 C_chr) * x_p * ‖Δz‖² * ‖v‖`!
          have hp3 : |(Δz Z 1 ^ 2 * (fderiv ℝ (bendVec c) z h) 0 +
               2 * Δz Z 1 * Δz Z 2 * (fderiv ℝ (bendVec c) z h) 2 +
               Δz Z 2 ^ 2 * (fderiv ℝ (bendVec c) z h) 1) +
              (2 * a₁ * Δz Z 1 * (λ1 * Δz Z 1 * v 0) +
               2 * b₀ * Δz Z 2 * (λ1 * Δz Z 1 * v 0) +
               2 * b₀ * Δz Z 1 * (λ1 * Δz Z 2 * v 0) +
               2 * a₂ * Δz Z 2 * (λ1 * Δz Z 2 * v 0))| ≤
              68 * C_chr * xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 * ‖v‖ := by
            have hbv : ∀ k : Fin 3, |(fderiv ℝ (bendVec c) z h) k| ≤
                C_chr * xc c.rr c.d c.η p * ‖v‖ := fun k =>
              (abs_apply_le _ k).trans ((ContinuousLinearMap.le_opNorm _ h).trans
                ((mul_le_mul hChr_z.2.2 hh_le (norm_nonneg _) hC.le).trans (le_of_eq (by ring))))
            have ha1_le : |a₁| ≤ C_chr := (abs_apply_le (bendVec c z) 0).trans hChr_z.2.1
            have ha2_le : |a₂| ≤ C_chr := (abs_apply_le (bendVec c z) 1).trans hChr_z.2.1
            have hb_le : |b₀| ≤ C_chr := (abs_apply_le (bendVec c z) 2).trans hChr_z.2.1
            have h1 : |Δz Z 1| ≤ ‖Δz Z‖ := abs_apply_le _ 1
            have h2 : |Δz Z 2| ≤ ‖Δz Z‖ := abs_apply_le _ 2
            have hv0 : |v 0| ≤ ‖v‖ := abs_apply_le v 0
            have ht1 : |Δz Z 1 ^ 2 * (fderiv ℝ (bendVec c) z h) 0| ≤
                C_chr * xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 * ‖v‖ := by
              rw [abs_mul, abs_pow]
              calc |Δz Z 1| ^ 2 * |(fderiv ℝ (bendVec c) z h) 0|
                  ≤ ‖Δz Z‖ ^ 2 * (C_chr * xc c.rr c.d c.η p * ‖v‖) := by gcongr; exact hbv 0
                _ = C_chr * xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 * ‖v‖ := by ring
            have ht2 : |2 * Δz Z 1 * Δz Z 2 * (fderiv ℝ (bendVec c) z h) 2| ≤
                2 * C_chr * xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 * ‖v‖ := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
              calc 2 * |Δz Z 1| * |Δz Z 2| * |(fderiv ℝ (bendVec c) z h) 2|
                  ≤ 2 * ‖Δz Z‖ * ‖Δz Z‖ * (C_chr * xc c.rr c.d c.η p * ‖v‖) := by gcongr; exact hbv 2
                _ = 2 * C_chr * xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 * ‖v‖ := by ring
            have ht3 : |Δz Z 2 ^ 2 * (fderiv ℝ (bendVec c) z h) 1| ≤
                C_chr * xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 * ‖v‖ := by
              rw [abs_mul, abs_pow]
              calc |Δz Z 2| ^ 2 * |(fderiv ℝ (bendVec c) z h) 1|
                  ≤ ‖Δz Z‖ ^ 2 * (C_chr * xc c.rr c.d c.η p * ‖v‖) := by gcongr; exact hbv 1
                _ = C_chr * xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 * ‖v‖ := by ring
            have hl_term : ∀ (α x1 x2 : ℝ), |α| ≤ C_chr → |x1| ≤ ‖Δz Z‖ → |x2| ≤ ‖Δz Z‖ →
                |2 * α * x1 * (λ1 * x2 * v 0)| ≤ 16 * C_chr * xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 * ‖v‖ := by
              intro α x1 x2 hα hx1 hx2
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
              calc 2 * |α| * |x1| * (|λ1| * |x2| * |v 0|)
                  ≤ 2 * C_chr * ‖Δz Z‖ * (8 * xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖) := by gcongr
                _ = 16 * C_chr * xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 * ‖v‖ := by ring
            have hs1 := hl_term a₁ (Δz Z 1) (Δz Z 1) ha1_le h1 h1
            have hs2 := hl_term b₀ (Δz Z 2) (Δz Z 1) hb_le h2 h1
            have hs3 := hl_term b₀ (Δz Z 1) (Δz Z 2) hb_le h1 h2
            have hs4 := hl_term a₂ (Δz Z 2) (Δz Z 2) ha2_le h2 h2
            have hA := abs_add_le _ (2 * a₁ * Δz Z 1 * (λ1 * Δz Z 1 * v 0) +
               2 * b₀ * Δz Z 2 * (λ1 * Δz Z 1 * v 0) +
               2 * b₀ * Δz Z 1 * (λ1 * Δz Z 2 * v 0) +
               2 * a₂ * Δz Z 2 * (λ1 * Δz Z 2 * v 0))
            have hB := abs_add_le (Δz Z 1 ^ 2 * (fderiv ℝ (bendVec c) z h) 0 +
               2 * Δz Z 1 * Δz Z 2 * (fderiv ℝ (bendVec c) z h) 2)
               (Δz Z 2 ^ 2 * (fderiv ℝ (bendVec c) z h) 1)
            have hC' := abs_add_le (Δz Z 1 ^ 2 * (fderiv ℝ (bendVec c) z h) 0)
               (2 * Δz Z 1 * Δz Z 2 * (fderiv ℝ (bendVec c) z h) 2)
            have hD := abs_add_le (2 * a₁ * Δz Z 1 * (λ1 * Δz Z 1 * v 0) +
               2 * b₀ * Δz Z 2 * (λ1 * Δz Z 1 * v 0) +
               2 * b₀ * Δz Z 1 * (λ1 * Δz Z 2 * v 0))
               (2 * a₂ * Δz Z 2 * (λ1 * Δz Z 2 * v 0))
            have hE := abs_add_le (2 * a₁ * Δz Z 1 * (λ1 * Δz Z 1 * v 0) +
               2 * b₀ * Δz Z 2 * (λ1 * Δz Z 1 * v 0))
               (2 * b₀ * Δz Z 1 * (λ1 * Δz Z 2 * v 0))
            have hF' := abs_add_le (2 * a₁ * Δz Z 1 * (λ1 * Δz Z 1 * v 0))
               (2 * b₀ * Δz Z 2 * (λ1 * Δz Z 1 * v 0))
            linarith
          have hpow1 : 1 ≤ (1 + ‖Δz Z‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg (Δz Z)])
          have hpow2 : ‖Δz Z‖ ≤ (1 + ‖Δz Z‖) ^ 3 := by
            have : ‖Δz Z‖ ≤ 1 + ‖Δz Z‖ := by linarith
            exact this.trans (le_self_pow₀ (by linarith [norm_nonneg (Δz Z)]) (by norm_num))
          have hfac : (1 : ℝ) ≤ (1 + ρ_hi + 1 / r_lo) ^ 2 :=
            one_le_pow₀ (by positivity)
          have htr1 := abs_add_le (-(ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 2) *
              bil Lψ z (d 0 • ei 0) h 0 -
              (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 2) * bil Lψ z d_tan (h 0 • ei 0) 0) _
          have htr2 := abs_sub (-(ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 2) *
              bil Lψ z (d 0 • ei 0) h 0)
              ((ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 2) * bil Lψ z d_tan (h 0 • ei 0) 0)
          rw [neg_mul, abs_neg] at htr2
          have hbase : 0 ≤ xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖ := by positivity
          have htot : (9 * M₂ + 68 * C_chr) * (1 + ‖Δz Z‖) ^ 3 * (xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖) ≤
              (400 * (1 + M₂ + C_chr) * (1 + ρ_hi + 1 / r_lo) ^ 2) *
                xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 3 * ‖Δz Z‖ * ‖v‖ := by
            have h1 : 9 * M₂ + 68 * C_chr ≤ 400 * (1 + M₂ + C_chr) * (1 + ρ_hi + 1 / r_lo) ^ 2 := by
              nlinarith
            nlinarith [mul_nonneg (show (0 : ℝ) ≤ (1 + ‖Δz Z‖) ^ 3 by positivity) hbase]
          have hsum_le : 9 * M₂ * xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖ +
              68 * C_chr * xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 * ‖v‖ ≤
              (9 * M₂ + 68 * C_chr) * (1 + ‖Δz Z‖) ^ 3 * (xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖) := by
            have hA1 : 9 * M₂ * (xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖) ≤
                9 * M₂ * (1 + ‖Δz Z‖) ^ 3 * (xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖) := by
              nlinarith [mul_nonneg (by positivity : 0 ≤ 9 * M₂) hbase]
            have hA2 : 68 * C_chr * xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 * ‖v‖ =
                68 * C_chr * ‖Δz Z‖ * (xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖) := by ring
            rw [hA2]
            have hA3 : 68 * C_chr * ‖Δz Z‖ * (xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖) ≤
                68 * C_chr * (1 + ‖Δz Z‖) ^ 3 * (xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖) := by
              nlinarith [mul_nonneg (by positivity : 0 ≤ 68 * C_chr) hbase]
            linarith
          linarith
        · -- `a = 1`: `dinv (scale z) 1 = x_z⁻¹`, `‖bil d h‖ ≤ M₂ (x_z ‖Δz‖) (x_p ‖v‖)` -> `M₂ x_p ‖Δz‖ ‖v‖`!
          simp only [Fin.one_eq_zero_iff, Fin.reduceEq, ↓reduceIte, add_zero, dinv, scale,
            neg_mul, abs_neg, abs_mul, abs_inv, abs_of_pos hxz]
          have hball0_M2 : ‖iteratedFDeriv ℝ 2 Lψ (z, z)‖ ≤ M₂ :=
            (pkg.hball c hη_pkg z z hz_norm (by simp [pkg.hρψ.le])).2.1
          have hb := (abs_apply_le _ 1).trans ((norm_bil_le Lψ z d h).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hball0_M2 (norm_nonneg _))
              (norm_nonneg _)))
          have h1 : (xc c.rr c.d c.η z)⁻¹ * |bil Lψ z d h 1| ≤
              M₂ * xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖ := by
            calc (xc c.rr c.d c.η z)⁻¹ * |bil Lψ z d h 1|
                ≤ (xc c.rr c.d c.η z)⁻¹ * (M₂ * (xc c.rr c.d c.η z * ‖Δz Z‖) *
                    (xc c.rr c.d c.η p * ‖v‖)) := by gcongr
              _ = M₂ * xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖ := by field_simp [hxz.ne']
          have hpow1 : 1 ≤ (1 + ‖Δz Z‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg (Δz Z)])
          have hfac : (1 : ℝ) ≤ (1 + ρ_hi + 1 / r_lo) ^ 2 := one_le_pow₀ (by positivity)
          have hbase : 0 ≤ xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖ := by positivity
          exact h1.trans (by nlinarith)
        · -- `a = 2`: identical to `a = 1`
          simp only [Fin.reduceEq, ↓reduceIte, add_zero, dinv, scale,
            neg_mul, abs_neg, abs_mul, abs_inv, abs_of_pos hxz]
          have hball0_M2 : ‖iteratedFDeriv ℝ 2 Lψ (z, z)‖ ≤ M₂ :=
            (pkg.hball c hη_pkg z z hz_norm (by simp [pkg.hρψ.le])).2.1
          have hb := (abs_apply_le _ 2).trans ((norm_bil_le Lψ z d h).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hball0_M2 (norm_nonneg _))
              (norm_nonneg _)))
          have h1 : (xc c.rr c.d c.η z)⁻¹ * |bil Lψ z d h 2| ≤
              M₂ * xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖ := by
            calc (xc c.rr c.d c.η z)⁻¹ * |bil Lψ z d h 2|
                ≤ (xc c.rr c.d c.η z)⁻¹ * (M₂ * (xc c.rr c.d c.η z * ‖Δz Z‖) *
                    (xc c.rr c.d c.η p * ‖v‖)) := by gcongr
              _ = M₂ * xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖ := by field_simp [hxz.ne']
          have hpow1 : 1 ≤ (1 + ‖Δz Z‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg (Δz Z)])
          have hfac : (1 : ℝ) ≤ (1 + ρ_hi + 1 / r_lo) ^ 2 := one_le_pow₀ (by positivity)
          have hbase : 0 ≤ xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖ := by positivity
          exact h1.trans (by nlinarith)
      have hpow2 : ‖Δz Z‖ ≤ (1 + ‖Δz Z‖) ^ 3 :=
        (by linarith : ‖Δz Z‖ ≤ 1 + ‖Δz Z‖).trans
          (le_self_pow₀ (by linarith [norm_nonneg (Δz Z)]) (by norm_num))
      have htr := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hfac1 : max ρ_hi 1 ≤ (1 + ρ_hi + 1 / r_lo) ^ 2 :=
        hmax_le.trans ((by positivity : 1 + ρ_hi ≤ 1 + ρ_hi + 1 / r_lo).trans
          (le_self_pow₀ (by positivity) (by norm_num)))
      have hbase : 0 ≤ xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 3 * ‖Δz Z‖ * ‖v‖ := by positivity
      have ht1' : |λvec a * (U Z a - Δz Z a) * v 0| ≤
          8 * M₂ * (1 + ρ_hi + 1 / r_lo) ^ 2 * xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 3 * ‖Δz Z‖ * ‖v‖ := by
        refine hterm1.trans ?_
        have hrew : 8 * M₂ * max ρ_hi 1 * xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 * ‖v‖ =
            8 * M₂ * max ρ_hi 1 * ‖Δz Z‖ * (xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖) := by ring
        rw [hrew]
        have : max ρ_hi 1 * ‖Δz Z‖ ≤ (1 + ρ_hi + 1 / r_lo) ^ 2 * (1 + ‖Δz Z‖) ^ 3 :=
          mul_le_mul hfac1 hpow2 (norm_nonneg _) (by positivity)
        have hnn : 0 ≤ 8 * M₂ * (xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖) := by positivity
        nlinarith
      have ht2' : |dinv (scale c.rr c.d c.η z) a * R₂ a| ≤
          M₃ * (1 + ρ_hi + 1 / r_lo) ^ 2 * xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 3 * ‖Δz Z‖ * ‖v‖ := by
        refine hR₂_a.trans ?_
        have hrew : (M₃ / 2) * max ρ_hi 1 * xc c.rr c.d c.η p * ‖Δz Z‖ ^ 2 * ‖v‖ =
            (M₃ / 2) * max ρ_hi 1 * ‖Δz Z‖ * (xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖) := by ring
        rw [hrew]
        have : max ρ_hi 1 * ‖Δz Z‖ ≤ (1 + ρ_hi + 1 / r_lo) ^ 2 * (1 + ‖Δz Z‖) ^ 3 :=
          mul_le_mul hfac1 hpow2 (norm_nonneg _) (by positivity)
        have hnn : 0 ≤ M₃ * (xc c.rr c.d c.η p * ‖Δz Z‖ * ‖v‖) := by positivity
        nlinarith
      have hC_ge : 8 * M₂ * (1 + ρ_hi + 1 / r_lo) ^ 2 + M₃ * (1 + ρ_hi + 1 / r_lo) ^ 2 +
          400 * (1 + M₂ + C_chr) * (1 + ρ_hi + 1 / r_lo) ^ 2 ≤ C_UV / 6 := by
        dsimp only [C_UV]
        have : 0 ≤ (1 + ρ_hi + 1 / r_lo) ^ 2 := by positivity
        nlinarith
      calc _ ≤ (8 * M₂ * (1 + ρ_hi + 1 / r_lo) ^ 2 + M₃ * (1 + ρ_hi + 1 / r_lo) ^ 2 +
              400 * (1 + M₂ + C_chr) * (1 + ρ_hi + 1 / r_lo) ^ 2) *
              (xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 3 * ‖Δz Z‖ * ‖v‖) := by linarith
        _ ≤ (C_UV / 6) * (xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 3 * ‖Δz Z‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_right hC_ge hbase
        _ = C_UV / 6 * xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 3 * ‖Δz Z‖ * ‖v‖ := by ring
    calc ‖(U' - V') v‖ = ‖∑ a : Fin 3, ((U' - V') v) a • e a‖ := by
          congr 1; ext m; simp [e, Fin.sum_univ_three]
      _ ≤ ∑ a : Fin 3, ‖((U' - V') v) a • e a‖ := norm_sum_le _ _
      _ = ∑ a : Fin 3, |((U' - V') v) a| := Finset.sum_congr rfl fun a _ => by
          rw [norm_smul, Real.norm_eq_abs, show ‖e a‖ = 1 by simp [e], mul_one]
      _ ≤ 3 * ((C_UV / 6) * xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 3 * ‖Δz Z‖ * ‖v‖) := by
          simp only [Fin.sum_univ_three]
          linarith [hcomp_diff 0, hcomp_diff 1, hcomp_diff 2]
      _ = C_UV / 2 * xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 3 * ‖Δz Z‖ * ‖v‖ := by ring
  -- Deduce `‖V'‖ ≤ C_UV * (1 + ‖Δz Z‖)` and `‖U'‖ ≤ C_UV * (1 + ‖Δz Z‖)`
  have hV'_le : ‖V'‖ ≤ (C_UV / 2) * (1 + ‖Δz Z‖) := by
    refine hV'_norm.trans ?_
    have hfac : (1 : ℝ) ≤ (1 + ρ_hi + 1 / r_lo) ^ 2 := one_le_pow₀ (by positivity)
    have : 300 * (1 + C_chr) ≤ C_UV / 2 := by dsimp only [C_UV]; nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hdiff_small : ‖U' - V'‖ ≤ (C_UV / 2) * (1 + ‖Δz Z‖) := by
    refine hdiff_norm.trans ?_
    have h1 : xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 2 * ‖Δz Z‖ ≤ 1 := by
      have hη_sm : c.η ≤ 1 / (100000 *
          ((1 + K.l₂) * (1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃) *
           (1 + max (famMD D) (famA K) + 1 / famMD D) * (1 + F) *
           (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3)) :=
        hη.trans (etaNear_le_inv_Sbig3 D hDR pkg hC hF (by linarith))
      have hle3 : (1 + ‖Δz Z‖) ^ 2 * ‖Δz Z‖ ≤ (1 + 20 * R) ^ 3 := by
        have h1' : 1 + ‖Δz Z‖ ≤ 1 + 20 * R := by linarith
        have h2' : ‖Δz Z‖ ≤ 1 + 20 * R := by linarith
        have hsq : (1 + ‖Δz Z‖) ^ 2 ≤ (1 + 20 * R) ^ 2 := pow_le_pow_left₀ (by positivity) h1' 2
        calc (1 + ‖Δz Z‖) ^ 2 * ‖Δz Z‖ ≤ (1 + 20 * R) ^ 2 * (1 + 20 * R) := by gcongr
          _ = (1 + 20 * R) ^ 3 := by ring
      have hl := K.l₂_pos; have hκ := famMD_pos D
      have hκm : 0 < max (famMD D) (famA K) := lt_of_lt_of_le hκ (le_max_left _ _)
      have hδp := nearDeltaConst_pos K pkg; have hψ := pkg.hρψ
      have hprod : (1 + K.l₂) * (1 + 20 * R) ^ 3 ≤
          ((1 + K.l₂) * (1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃) *
           (1 + max (famMD D) (famA K) + 1 / famMD D) * (1 + F) *
           (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3) := by
        have h1' : (1 : ℝ) ≤ 1 + C_chr + nearDeltaConst K pkg + pkg.M₂ + pkg.M₃ := by linarith
        have h2' : (1 : ℝ) ≤ 1 + max (famMD D) (famA K) + 1 / famMD D := by
          have : 0 < 1 / famMD D := by positivity; linarith
        have h3' : (1 : ℝ) ≤ 1 + F := by linarith
        have h4' : (1 : ℝ) ≤ 1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ := by
          have : 0 < ρ_hi / r_lo := by positivity
          have : 0 < 1 / r_lo := by positivity
          have : 0 < 1 / pkg.ρψ := by positivity; linarith
        nlinarith [mul_pos (by positivity : 0 < 1 + K.l₂) (by positivity : 0 < (1 + 20 * R) ^ 3)]
      calc xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 2 * ‖Δz Z‖
          ≤ (1 + K.l₂) * c.η * (1 + 20 * R) ^ 3 := by
            have : xc c.rr c.d c.η p * ((1 + ‖Δz Z‖) ^ 2 * ‖Δz Z‖) ≤
                ((1 + K.l₂) * c.η) * (1 + 20 * R) ^ 3 := by gcongr
            linarith
        _ = ((1 + K.l₂) * (1 + 20 * R) ^ 3) * c.η := by ring
        _ ≤ ((1 + K.l₂) * (1 + 20 * R) ^ 3) * (1 / (100000 * _)) := by gcongr
        _ ≤ _ * (1 / (100000 * _)) := by gcongr
        _ = 1 / 100000 := by field_simp
        _ ≤ 1 := by norm_num
    calc C_UV / 2 * xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 3 * ‖Δz Z‖
        = (C_UV / 2 * (1 + ‖Δz Z‖)) * (xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 2 * ‖Δz Z‖) := by ring
      _ ≤ (C_UV / 2 * (1 + ‖Δz Z‖)) * 1 := by gcongr
      _ = C_UV / 2 * (1 + ‖Δz Z‖) := mul_one _
  have hU'_le : ‖U'‖ ≤ C_UV * (1 + ‖Δz Z‖) := by
    calc ‖U'‖ = ‖(U' - V') + V'‖ := by abel_nf
      _ ≤ ‖U' - V'‖ + ‖V'‖ := norm_add_le _ _
      _ ≤ C_UV / 2 * (1 + ‖Δz Z‖) + C_UV / 2 * (1 + ‖Δz Z‖) := add_le_add hdiff_small hV'_le
      _ = C_UV * (1 + ‖Δz Z‖) := by ring
  exact ⟨U', V', hU_fd, hV_fd, hU'_le, hV'_le.trans (by linarith [show 0 ≤ C_UV * (1 + ‖Δz Z‖) by positivity]),
    hdiff_norm.trans (by linarith [show 0 ≤ C_UV * xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 3 * ‖Δz Z‖ by positivity])⟩

end ActiveZDerivatives

/-! ## Section 4A: Cylindrical, Arrival-Velocity (`+1 + 1 - 2 = 0`), and Factor Comparisons -/

section ActiveFactorComparisons

variable {K : ChartClass}

/-- Generic `C²` scalar composition comparison along `E3`:
given `f, g : E3 → ℝ` with `HasFDerivAt` at `Z` and `φ : ℝ → ℝ` `C²` on `Icc a b` containing
`f Z, g Z` (with `|φ'| ≤ B₁`, `|φ''| ≤ B₂`), bounds `|φ (f Z) - φ (g Z)|` and
`‖φ'(f Z) • f' - φ'(g Z) • g'‖`. -/
lemma cmp_scalar_comp {φ : ℝ → ℝ} {a b B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hφ : ContDiffOn ℝ 2 φ (Ioo a b))
    (hφ1 : ∀ t ∈ Ioo a b, |deriv φ t| ≤ B₁)
    (hφ2 : ∀ t ∈ Ioo a b, |deriv (deriv φ) t| ≤ B₂)
    {f g : E3 → ℝ} {f' g' : E3 →L[ℝ] ℝ} {Z : E3}
    (hf : HasFDerivAt f f' Z) (hg : HasFDerivAt g g' Z)
    (hfm : f Z ∈ Ioo a b) (hgm : g Z ∈ Ioo a b) :
    HasFDerivAt (fun Z' => φ (f Z')) (deriv φ (f Z) • f') Z ∧
    HasFDerivAt (fun Z' => φ (g Z')) (deriv φ (g Z) • g') Z ∧
    |φ (f Z) - φ (g Z)| ≤ B₁ * |f Z - g Z| ∧
    ‖deriv φ (f Z) • f'‖ ≤ B₁ * ‖f'‖ ∧
    ‖deriv φ (g Z) • g'‖ ≤ B₁ * ‖g'‖ ∧
    ‖deriv φ (f Z) • f' - deriv φ (g Z) • g'‖ ≤
      B₂ * |f Z - g Z| * ‖g'‖ + B₁ * ‖f' - g'‖ := by
  have hdf : HasDerivAt φ (deriv φ (f Z)) (f Z) :=
    ((hφ.contDiffAt (isOpen_Ioo.mem_nhds hfm)).differentiableAt (by norm_num)).hasDerivAt
  have hdg : HasDerivAt φ (deriv φ (g Z)) (g Z) :=
    ((hφ.contDiffAt (isOpen_Ioo.mem_nhds hgm)).differentiableAt (by norm_num)).hasDerivAt
  have h1 : HasFDerivAt (fun Z' => φ (f Z')) (deriv φ (f Z) • f') Z := hdf.comp_hasFDerivAt Z hf
  have h2 : HasFDerivAt (fun Z' => φ (g Z')) (deriv φ (g Z) • g') Z := hdg.comp_hasFDerivAt Z hg
  have hmvt0 : |φ (f Z) - φ (g Z)| ≤ B₁ * |f Z - g Z| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Ioo a b)
      (fun t ht => (((hφ.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
        (by norm_num)).hasDerivAt).hasDerivWithinAt)
      (fun t ht => by simpa [Real.norm_eq_abs] using hφ1 t ht)
      (convex_Ioo a b) hgm hfm
    simpa [Real.norm_eq_abs] using h
  have hmvt1 : |deriv φ (f Z) - deriv φ (g Z)| ≤ B₂ * |f Z - g Z| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Ioo a b)
      (fun t ht => (((hφ.contDiffAt (isOpen_Ioo.mem_nhds ht)).deriv_of_le
        (by norm_num)).differentiableAt le_rfl).hasDerivAt.hasDerivWithinAt)
      (fun t ht => by simpa [Real.norm_eq_abs] using hφ2 t ht)
      (convex_Ioo a b) hgm hfm
    simpa [Real.norm_eq_abs] using h
  have hn1 : ‖deriv φ (f Z) • f'‖ ≤ B₁ * ‖f'‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hφ1 _ hfm) (norm_nonneg _)
  have hn2 : ‖deriv φ (g Z) • g'‖ ≤ B₁ * ‖g'‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hφ1 _ hgm) (norm_nonneg _)
  have hnd : ‖deriv φ (f Z) • f' - deriv φ (g Z) • g'‖ ≤
      B₂ * |f Z - g Z| * ‖g'‖ + B₁ * ‖f' - g'‖ := by
    have hsplit : deriv φ (f Z) • f' - deriv φ (g Z) • g' =
        (deriv φ (f Z) - deriv φ (g Z)) • g' + deriv φ (f Z) • (f' - g') := by
      ext v; simp [sub_smul, smul_sub]; ring
    rw [hsplit]
    calc _ ≤ ‖(deriv φ (f Z) - deriv φ (g Z)) • g'‖ + ‖deriv φ (f Z) • (f' - g')‖ :=
          norm_add_le _ _
      _ = |deriv φ (f Z) - deriv φ (g Z)| * ‖g'‖ + |deriv φ (f Z)| * ‖f' - g'‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (B₂ * |f Z - g Z|) * ‖g'‖ + B₁ * ‖f' - g'‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hmvt1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hφ1 _ hfm) (norm_nonneg _))
      _ = B₂ * |f Z - g Z| * ‖g'‖ + B₁ * ‖f' - g'‖ := by ring
  exact ⟨h1, h2, hmvt0, hn1, hn2, hnd⟩

/-- Generic quotient comparison `f / sU` vs `g / sV` on `sV > 0`, `sU ≥ (15/16) sV`. -/
lemma cmp_quot_active {f g sU sV : E3 → ℝ} {f' g' sU' sV' : E3 →L[ℝ] ℝ} {Z : E3}
    {δ_s δ_f δ_s' δ_f' M_q L_s L_f : ℝ}
    (hsV : 0 < sV Z) (hsU : (15 / 16 : ℝ) * sV Z ≤ sU Z)
    (hδs : 0 ≤ δ_s) (hδf : 0 ≤ δ_f) (hδs' : 0 ≤ δ_s') (hδf' : 0 ≤ δ_f')
    (hMq : 0 ≤ M_q) (hLs : 0 ≤ L_s) (hLf : 0 ≤ L_f)
    (hf : HasFDerivAt f f' Z) (hg : HasFDerivAt g g' Z)
    (hsUd : HasFDerivAt sU sU' Z) (hsVd : HasFDerivAt sV sV' Z)
    (hs_diff : |sU Z - sV Z| ≤ δ_s) (hf_diff : |f Z - g Z| ≤ δ_f)
    (hg_rat : |g Z / sV Z| ≤ M_q)
    (hsU' : ‖sU'‖ ≤ L_s) (hsV' : ‖sV'‖ ≤ L_s)
    (hf' : ‖f'‖ ≤ L_f) (hg' : ‖g'‖ ≤ L_f)
    (hs'_diff : ‖sU' - sV'‖ ≤ δ_s') (hf'_diff : ‖f' - g'‖ ≤ δ_f') :
    ∃ (qU' qV' : E3 →L[ℝ] ℝ),
      HasFDerivAt (fun Z' => f Z' / sU Z') qU' Z ∧
      HasFDerivAt (fun Z' => g Z' / sV Z') qV' Z ∧
      |f Z / sU Z - g Z / sV Z| ≤ (16 / 15 : ℝ) * (δ_f + M_q * δ_s) / sV Z ∧
      ‖qV'‖ ≤ (L_f + M_q * L_s) / sV Z ∧
      ‖qU'‖ ≤ (16 / 15 : ℝ) * (L_f + (M_q + (16 / 15) * (δ_f + M_q * δ_s) / sV Z) * L_s) / sV Z ∧
      ‖qU' - qV'‖ ≤
        (16 / 15 : ℝ) * (δ_f' + M_q * δ_s') / sV Z +
        (16 / 15 : ℝ) * (L_f + M_q * L_s) * (δ_s / sV Z ^ 2) +
        (16 / 15 : ℝ) ^ 2 * L_s * ((δ_f + M_q * δ_s) / sV Z ^ 2) := by
  have hsUp : 0 < sU Z := by linarith
  have hqU := hf.div hsUd hsUp.ne'
  have hqV := hg.div hsVd hsV.ne'
  set qU' : E3 →L[ℝ] ℝ := (sU Z)⁻¹ • (f' - (f Z / sU Z) • sU')
  set qV' : E3 →L[ℝ] ℝ := (sV Z)⁻¹ • (g' - (g Z / sV Z) • sV')
  have hqU_eq : HasFDerivAt (fun Z' => f Z' / sU Z') qU' Z := by
    convert hqU using 1; ext v
    simp only [qU', ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul]
    field_simp [hsUp.ne']; ring
  have hqV_eq : HasFDerivAt (fun Z' => g Z' / sV Z') qV' Z := by
    convert hqV using 1; ext v
    simp only [qV', ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul]
    field_simp [hsV.ne']; ring
  have hinv_le : (sU Z)⁻¹ ≤ (16 / 15 : ℝ) * (sV Z)⁻¹ := by
    have : (16 / 15 : ℝ) * (sV Z)⁻¹ = ((15 / 16 : ℝ) * sV Z)⁻¹ := by field_simp [hsV.ne']
    rw [this]; exact inv_anti₀ (by positivity) hsU
  have hq_diff : |f Z / sU Z - g Z / sV Z| ≤ (16 / 15 : ℝ) * (δ_f + M_q * δ_s) / sV Z := by
    have hid : f Z / sU Z - g Z / sV Z =
        (sU Z)⁻¹ * ((f Z - g Z) - (g Z / sV Z) * (sU Z - sV Z)) := by
      field_simp [hsUp.ne', hsV.ne']; ring
    rw [hid, abs_mul, abs_of_pos (inv_pos.2 hsUp)]
    have h1 : |(f Z - g Z) - (g Z / sV Z) * (sU Z - sV Z)| ≤ δ_f + M_q * δ_s := by
      calc _ ≤ |f Z - g Z| + |(g Z / sV Z) * (sU Z - sV Z)| := abs_sub _ _
        _ = |f Z - g Z| + |g Z / sV Z| * |sU Z - sV Z| := by rw [abs_mul]
        _ ≤ δ_f + M_q * δ_s := add_le_add hf_diff (mul_le_mul hg_rat hs_diff (abs_nonneg _) hMq)
    calc (sU Z)⁻¹ * |(f Z - g Z) - (g Z / sV Z) * (sU Z - sV Z)|
        ≤ ((16 / 15 : ℝ) * (sV Z)⁻¹) * (δ_f + M_q * δ_s) :=
          mul_le_mul hinv_le h1 (abs_nonneg _) (by positivity)
      _ = (16 / 15 : ℝ) * (δ_f + M_q * δ_s) / sV Z := by ring
  have hqV'_le : ‖qV'‖ ≤ (L_f + M_q * L_s) / sV Z := by
    dsimp only [qV']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsV)]
    have h1 : ‖g' - (g Z / sV Z) • sV'‖ ≤ L_f + M_q * L_s := by
      calc _ ≤ ‖g'‖ + ‖(g Z / sV Z) • sV'‖ := norm_sub_le _ _
        _ = ‖g'‖ + |g Z / sV Z| * ‖sV'‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ L_f + M_q * L_s := add_le_add hg' (mul_le_mul hg_rat hsV' (norm_nonneg _) hMq)
    calc (sV Z)⁻¹ * ‖g' - (g Z / sV Z) • sV'‖ ≤ (sV Z)⁻¹ * (L_f + M_q * L_s) := by gcongr
      _ = (L_f + M_q * L_s) / sV Z := by ring
  have hqU_abs : |f Z / sU Z| ≤ M_q + (16 / 15 : ℝ) * (δ_f + M_q * δ_s) / sV Z := by
    have := abs_sub_abs_le_abs_sub (f Z / sU Z) (g Z / sV Z)
    linarith
  have hqU'_le : ‖qU'‖ ≤
      (16 / 15 : ℝ) * (L_f + (M_q + (16 / 15) * (δ_f + M_q * δ_s) / sV Z) * L_s) / sV Z := by
    dsimp only [qU']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsUp)]
    have h1 : ‖f' - (f Z / sU Z) • sU'‖ ≤
        L_f + (M_q + (16 / 15 : ℝ) * (δ_f + M_q * δ_s) / sV Z) * L_s := by
      calc _ ≤ ‖f'‖ + ‖(f Z / sU Z) • sU'‖ := norm_sub_le _ _
        _ = ‖f'‖ + |f Z / sU Z| * ‖sU'‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ L_f + (M_q + (16 / 15 : ℝ) * (δ_f + M_q * δ_s) / sV Z) * L_s :=
            add_le_add hf' (mul_le_mul hqU_abs hsU' (norm_nonneg _) (by positivity))
    calc (sU Z)⁻¹ * ‖f' - (f Z / sU Z) • sU'‖
        ≤ ((16 / 15 : ℝ) * (sV Z)⁻¹) *
            (L_f + (M_q + (16 / 15 : ℝ) * (δ_f + M_q * δ_s) / sV Z) * L_s) :=
          mul_le_mul hinv_le h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hdiff' : ‖qU' - qV'‖ ≤
      (16 / 15 : ℝ) * (δ_f' + M_q * δ_s') / sV Z +
      (16 / 15 : ℝ) * (L_f + M_q * L_s) * (δ_s / sV Z ^ 2) +
      (16 / 15 : ℝ) ^ 2 * L_s * ((δ_f + M_q * δ_s) / sV Z ^ 2) := by
    have hsplit : qU' - qV' =
        (sU Z)⁻¹ • ((f' - g') - (g Z / sV Z) • (sU' - sV')) +
        ((sU Z)⁻¹ - (sV Z)⁻¹) • (g' - (g Z / sV Z) • sV') -
        ((sU Z)⁻¹ * (f Z / sU Z - g Z / sV Z)) • sU' := by
      ext v; dsimp only [qU', qV']
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
    rw [hsplit]
    have ht1 : ‖(sU Z)⁻¹ • ((f' - g') - (g Z / sV Z) • (sU' - sV'))‖ ≤
        (16 / 15 : ℝ) * (δ_f' + M_q * δ_s') / sV Z := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsUp)]
      have h1 : ‖(f' - g') - (g Z / sV Z) • (sU' - sV')‖ ≤ δ_f' + M_q * δ_s' := by
        calc _ ≤ ‖f' - g'‖ + ‖(g Z / sV Z) • (sU' - sV')‖ := norm_sub_le _ _
          _ = ‖f' - g'‖ + |g Z / sV Z| * ‖sU' - sV'‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ δ_f' + M_q * δ_s' :=
              add_le_add hf'_diff (mul_le_mul hg_rat hs'_diff (norm_nonneg _) hMq)
      calc _ ≤ ((16 / 15 : ℝ) * (sV Z)⁻¹) * (δ_f' + M_q * δ_s') :=
            mul_le_mul hinv_le h1 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have ht2 : ‖((sU Z)⁻¹ - (sV Z)⁻¹) • (g' - (g Z / sV Z) • sV')‖ ≤
        (16 / 15 : ℝ) * (L_f + M_q * L_s) * (δ_s / sV Z ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs]
      have hinvd : |(sU Z)⁻¹ - (sV Z)⁻¹| ≤ (16 / 15 : ℝ) * (δ_s / sV Z ^ 2) := by
        have hid : (sU Z)⁻¹ - (sV Z)⁻¹ = (sV Z - sU Z) * ((sU Z)⁻¹ * (sV Z)⁻¹) := by
          field_simp [hsUp.ne', hsV.ne']
        rw [hid, abs_mul, abs_sub_comm, abs_of_pos (by positivity)]
        calc |sU Z - sV Z| * ((sU Z)⁻¹ * (sV Z)⁻¹)
            ≤ δ_s * (((16 / 15 : ℝ) * (sV Z)⁻¹) * (sV Z)⁻¹) := by gcongr
          _ = (16 / 15 : ℝ) * (δ_s / sV Z ^ 2) := by ring
      have hgn : ‖g' - (g Z / sV Z) • sV'‖ ≤ L_f + M_q * L_s := by
        calc _ ≤ ‖g'‖ + ‖(g Z / sV Z) • sV'‖ := norm_sub_le _ _
          _ = ‖g'‖ + |g Z / sV Z| * ‖sV'‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ L_f + M_q * L_s := add_le_add hg' (mul_le_mul hg_rat hsV' (norm_nonneg _) hMq)
      calc _ ≤ ((16 / 15 : ℝ) * (δ_s / sV Z ^ 2)) * (L_f + M_q * L_s) :=
            mul_le_mul hinvd hgn (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have ht3 : ‖((sU Z)⁻¹ * (f Z / sU Z - g Z / sV Z)) • sU'‖ ≤
        (16 / 15 : ℝ) ^ 2 * L_s * ((δ_f + M_q * δ_s) / sV Z ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hsUp)]
      calc (sU Z)⁻¹ * |f Z / sU Z - g Z / sV Z| * ‖sU'‖
          ≤ ((16 / 15 : ℝ) * (sV Z)⁻¹) * ((16 / 15 : ℝ) * (δ_f + M_q * δ_s) / sV Z) * L_s := by
            gcongr
        _ = (16 / 15 : ℝ) ^ 2 * L_s * ((δ_f + M_q * δ_s) / sV Z ^ 2) := by ring
    calc _ ≤ ‖(sU Z)⁻¹ • ((f' - g') - (g Z / sV Z) • (sU' - sV')) +
              ((sU Z)⁻¹ - (sV Z)⁻¹) • (g' - (g Z / sV Z) • sV')‖ +
            ‖((sU Z)⁻¹ * (f Z / sU Z - g Z / sV Z)) • sU'‖ := norm_sub_le _ _
      _ ≤ ‖(sU Z)⁻¹ • ((f' - g') - (g Z / sV Z) • (sU' - sV'))‖ +
            ‖((sU Z)⁻¹ - (sV Z)⁻¹) • (g' - (g Z / sV Z) • sV')‖ +
            ‖((sU Z)⁻¹ * (f Z / sU Z - g Z / sV Z)) • sU'‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := by linarith
  exact ⟨qU', qV', hqU_eq, hqV_eq, hq_diff, hqV'_le, hqU'_le, hdiff'⟩

/-- **Arrival Velocity Comparison (`+1 + 1 - 2 = 0` identity via `B = A⁻¹`)**:
on the active region (`Z ∈ boxSet (3 * R / 4)`, `W ∈ boxSet (4 * R)`, `Z ≠ W`, `s_V > 16 δ_maj`,
`|l_V| < 1/2`), compares `vArr(Z) = (B(z) (s_U⁻¹ • ψ(z, y)))_a / scale y a` against the frozen
model arrival vector `(l_V + 2 κ_V s_V, w₁_V, w₂_V)` in both value (`O(x_p (1+r)^4 r)`) and
`Z`-Fréchet derivative (`O(x_p (1+r)^5)`). -/
theorem cmp_vArr_active (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁) (pkg : CapExpPkg K)
    {C_chr : ℝ} (hC : 0 < C_chr)
    (hChr : ∀ (c : ChartAt K), c.η ≤ pkg.η₁ → ∀ (z : E3), ‖z‖ ≤ 1 →
      (∀ m i j : Fin 3,
        |chr (pullMetric c.O c.rr c.d c.η c.G) z m i j| ≤ C_chr ∧
        ‖fderiv ℝ (fun w => chr (pullMetric c.O c.rr c.d c.η c.G) w m i j) z‖ ≤ C_chr) ∧
      ‖bendVec c z‖ ≤ C_chr ∧ ‖fderiv ℝ (bendVec c) z‖ ≤ C_chr) :
    ∃ C_arr > 0, ∀ {F R : ℝ} (hF1 : 1 ≤ F) (hR4 : 4 ≤ R),
      ∀ {c : ChartAt K} (hη : c.η ≤ etaNear D hDR pkg C_chr F R) {δ : ℝ}
        (j : (familyR c (lt_of_lt_of_le (by norm_num) hR4)
          (hη.trans (etaNear_le_etaLarge D hDR pkg C_chr F R)) F
          (one_pos.trans_le hF1) δ).ι)
        {Z W : E3}, Z ∈ boxSet (3 * R / 4) → W ∈ boxSet (4 * R) → Z ≠ W →
        let hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR4
        let P := familyR c hR0 (hη.trans (etaNear_le_etaLarge D hDR pkg C_chr F R)) F
          (one_pos.trans_le hF1) δ
        let B := (P.box j).B
        let p := P.ctr j
        let Δz : E3 → E3 := fun Z' =>
          diagLin (dinv (scale c.rr c.d c.η (B.map Z'))) (B.map W - B.map Z')
        let U : E3 → E3 := fun Z' =>
          diagLin (dinv (scale c.rr c.d c.η (B.map Z'))) (psiAt pkg c (B.map Z') (B.map W))
        let V : E3 → E3 := fun Z' =>
          frozenPsi (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1)
            (bendVec c (B.map Z') 2) 0 (Δz Z')
        let δmaj := xc c.rr c.d c.η (B.map Z) * nearDeltaConst K pkg * (1 + ‖Δz Z‖) * ‖Δz Z‖ ^ 2
        16 * δmaj < cylS (V Z) → |cylL (V Z)| < 1 / 2 →
        let vArrT : E3 → Fin 3 → ℝ := fun Z' a =>
          (fderiv ℝ (expAt pkg c (B.map Z')) (psiAt pkg c (B.map Z') (B.map W))
            ((cylS (U Z'))⁻¹ • psiAt pkg c (B.map Z') (B.map W))) a /
            scale c.rr c.d c.η (B.map W) a
        let vArrM : E3 → Fin 3 → ℝ := fun Z' a =>
          let sV' := cylS (V Z')
          let w1' := Δz Z' 1 / sV'
          let w2' := Δz Z' 2 / sV'
          let κV' := bendForm (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1)
            (bendVec c (B.map Z') 2) w1' w2'
          if a = 0 then Δz Z' 0 / sV' + κV' * sV'
          else if a = 1 then w1' else w2'
        ∀ a : Fin 3, ∃ (dT dM : E3 →L[ℝ] ℝ),
          HasFDerivAt (fun Z' => vArrT Z' a) dT Z ∧
          HasFDerivAt (fun Z' => vArrM Z' a) dM Z ∧
          |vArrT Z a| ≤ C_arr * (1 + ‖Δz Z‖) ∧
          |vArrM Z a| ≤ C_arr * (1 + ‖Δz Z‖) ∧
          |vArrT Z a - vArrM Z a| ≤ C_arr * xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 4 * ‖Δz Z‖ ∧
          ‖dT‖ ≤ C_arr * (1 + ‖Δz Z‖) ^ 3 * ‖Δz Z‖⁻¹ ∧
          ‖dM‖ ≤ C_arr * (1 + ‖Δz Z‖) ^ 3 * ‖Δz Z‖⁻¹ ∧
          ‖dT - dM‖ ≤ C_arr * xc c.rr c.d c.η p * (1 + ‖Δz Z‖) ^ 6 := by
  -- Obtain `C_UV` from `hasFDerivAt_Utrue_sub_Vvar_active`
  obtain ⟨C_UV, hC_UV, hUV_fd⟩ := hasFDerivAt_Utrue_sub_Vvar_active D hDR pkg hC hChr
  set M₂ := pkg.M₂; set M₃ := pkg.M₃; set ρ_hi := rhoHi K; set r_lo := K.rlo
  set κ_max := max (famMD D) (famA K)
  have hM₂ := pkg.hM₂; have hM₃ := pkg.hM₃; have hρhi := rhoHi_pos K; have hrlo := K.rlo_pos
  have hκmax : 0 < κ_max := lt_of_lt_of_le (famMD_pos D) (le_max_left _ _)
  set C_δ := nearDeltaConst K pkg
  have hCδ : 0 < C_δ := nearDeltaConst_pos K pkg
  -- Choose generous `R`-independent `C_arr` covering `Q(z)` residual + model arrival vector
  set C_arr : ℝ :=
    10 ^ 10 * (1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2) ^ 4 *
      (1 + κ_max) ^ 4 * (1 + ρ_hi + 1 / r_lo) ^ 4
  have hC_arr : 0 < C_arr := by positivity
  refine ⟨C_arr, hC_arr, fun {F R} hF hR {c} hη {δ} j {Z W} hZ34 hW hZW => ?_⟩
  intro hR0 P B p Δz U V δmaj hsV_gt hlV_lt vArrT vArrM a
  have hZ : Z ∈ boxSet R := fun k => (hZ34 k).trans (by linarith)
  have hZ4 : Z ∈ boxSet (4 * R) := fun k => (hZ k).trans (by linarith)
  have hηFar : c.η ≤ etaFar D hDR pkg R := hη.trans (etaNear_le_etaFar D hDR pkg C_chr F R)
  have hη_gs : c.η ≤ etaGlobalSchur D hDR pkg := hηFar.trans (etaFar_le_globalSchur D hDR pkg R)
  have hηKB : c.η ≤ min (etaKernel D hDR pkg) (etaBend D) :=
    (hη_gs.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hη_pkg : c.η ≤ pkg.η₁ :=
    (hηKB.trans (min_le_left _ _)).trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  obtain ⟨_, hreg, _⟩ := cap_chart_bounds D hDR pkg hηKB
  set z := B.map Z; set y := B.map W; set d := y - z; set r := ‖Δz Z‖
  have hz_mem : z ∈ c.ch.region := (P.place j).1 Z hZ
  have hy_mem : y ∈ c.ch.region := (P.place j).2 W hW
  obtain ⟨hxp, _, hρp_lo, hρp_hi⟩ := hreg p j.2.1
  obtain ⟨hxz, _, hρz_lo, hρz_hi⟩ := hreg z hz_mem
  obtain ⟨hxy, _, hρy_lo, hρy_hi⟩ := hreg y hy_mem
  obtain ⟨hxz_lo, hxz_hi, hρz_lo_p, hρz_hi_p, hxpR⟩ := box_xc_ρc_equiv D hDR pkg hR hηFar hF j hZ4
  obtain ⟨hxy_lo, hxy_hi, hρy_lo_p, hρy_hi_p, _⟩ := box_xc_ρc_equiv D hDR pkg hR hηFar hF j hW
  have hρp : 0 < ρc c.rr c.d c.η p := by linarith
  have hρz : 0 < ρc c.rr c.d c.η z := by linarith
  have hρy : 0 < ρc c.rr c.d c.η y := by linarith
  have hz_norm : ‖z‖ ≤ 1 := NormalCutFlowKernel3D.region_norm_le_one D hDR pkg hηKB hz_mem
  have hChr_z := hChr c hη_pkg z hz_norm
  obtain ⟨hΔlo, hΔhi, hΔ16⟩ := norm_Δz_equiv D hDR pkg hR hηFar hF j hZ hW
  have hr_pos : 0 < r := by
    have hne : 0 < ‖W - Z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hZW))
    linarith
  have hδ_pos : 0 < δmaj := by dsimp only [δmaj]; positivity
  have hsV_pos : 0 < cylS (V Z) := lt_trans (by positivity) hsV_gt
  have hUV_val := norm_Utrue_sub_Vvar_le D hDR pkg hC hF hR hη j hZ hW
  have hsU_diff : |cylS (U Z) - cylS (V Z)| ≤ δmaj :=
    (LaunchKernelCoV3D.abs_cylS_sub_le (U Z) (V Z)).trans hUV_val
  have hsU_ge : (15 / 16 : ℝ) * cylS (V Z) ≤ cylS (U Z) := by
    linarith [(abs_le.1 hsU_diff).1, hsV_gt]
  have hsU_pos : 0 < cylS (U Z) := by linarith
  -- Crucial lower bound on `s_V`: `r ≤ (2 + κ_max * r) * s_V`, hence `s_V⁻¹ ≤ (2 + κ_max) * (1 + r) / r`!
  have hsV_eq : cylS (V Z) = √(Δz Z 1 ^ 2 + Δz Z 2 ^ 2) :=
    LaunchKernelFrozen3D.frozen_cylS _ _ _ _
  have hsV_le_r : cylS (V Z) ≤ r := by
    rw [hsV_eq]
    have hsq : Δz Z 1 ^ 2 + Δz Z 2 ^ 2 ≤ r ^ 2 := by
      dsimp only [r]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (Δz Z 0)]
    calc √(Δz Z 1 ^ 2 + Δz Z 2 ^ 2) ≤ √(r ^ 2) := Real.sqrt_le_sqrt hsq
      _ = r := Real.sqrt_sq hr_pos.le
  have hκV_le : |bendForm (bendVec c z 0) (bendVec c z 1) (bendVec c z 2)
      (Δz Z 1 / cylS (V Z)) (Δz Z 2 / cylS (V Z))| ≤ κ_max := by
    have hw12 : (Δz Z 1 / cylS (V Z)) ^ 2 + (Δz Z 2 / cylS (V Z)) ^ 2 = 1 := by
      have hsq : Δz Z 1 ^ 2 + Δz Z 2 ^ 2 = cylS (V Z) ^ 2 := by
        rw [hsV_eq, Real.sq_sqrt (by positivity)]
      field_simp [hsV_pos.ne']; linarith
    exact (PolarBoxFamily3D.abs_bendForm_le_famA c hηKB hz_mem _ _ hw12).trans (le_max_right _ _)
  have hsV_inv_le : (cylS (V Z))⁻¹ ≤ (2 + κ_max) * (1 + r) / r := by
    have hΔ0_le : |Δz Z 0| ≤ (1 / 2 + κ_max * cylS (V Z)) * cylS (V Z) := by
      have hV0 : V Z 0 = Δz Z 0 - cylS (V Z) ^ 2 * bendForm (bendVec c z 0) (bendVec c z 1)
          (bendVec c z 2) (Δz Z 1 / cylS (V Z)) (Δz Z 2 / cylS (V Z)) := by
        have h1 : V Z 0 = Δz Z 0 - bendQ (bendVec c z 0) (bendVec c z 1) (bendVec c z 2) (Δz Z) := by
          simp [V, frozenPsi, e_apply]
        rw [h1]; unfold bendQ bendForm; field_simp [hsV_pos.ne']; ring
      have hV0_abs : |V Z 0| < (1 / 2) * cylS (V Z) := by
        have : |V Z 0 / cylS (V Z)| < 1 / 2 := hlV_lt
        rw [abs_div, abs_of_pos hsV_pos, div_lt_iff₀ hsV_pos] at this; exact this
      have htri : |Δz Z 0| ≤ |V Z 0| + cylS (V Z) ^ 2 *
          |bendForm (bendVec c z 0) (bendVec c z 1) (bendVec c z 2)
            (Δz Z 1 / cylS (V Z)) (Δz Z 2 / cylS (V Z))| := by
        have hsub : Δz Z 0 = V Z 0 + cylS (V Z) ^ 2 * bendForm (bendVec c z 0) (bendVec c z 1)
            (bendVec c z 2) (Δz Z 1 / cylS (V Z)) (Δz Z 2 / cylS (V Z)) := by linarith
        rw [hsub]
        calc _ ≤ |V Z 0| + |cylS (V Z) ^ 2 * _| := abs_add_le _ _
          _ = |V Z 0| + cylS (V Z) ^ 2 * |_| := by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (cylS (V Z))]
    have hr_le : r ≤ (3 / 2 + κ_max * r) * cylS (V Z) := by
      have hsq : r ^ 2 = Δz Z 0 ^ 2 + cylS (V Z) ^ 2 := by
        dsimp only [r]; rw [hsV_eq, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
      have h1 : r ≤ |Δz Z 0| + cylS (V Z) := by
        have : r ^ 2 ≤ (|Δz Z 0| + cylS (V Z)) ^ 2 := by
          rw [hsq, add_sq, sq_abs]; nlinarith [abs_nonneg (Δz Z 0), hsV_pos]
        nlinarith [hr_pos, abs_nonneg (Δz Z 0), hsV_pos]
      nlinarith [hΔ0_le, hsV_le_r, hsV_pos]
    have hr_le2 : r ≤ (2 + κ_max) * (1 + r) * cylS (V Z) := by
      have : 3 / 2 + κ_max * r ≤ (2 + κ_max) * (1 + r) := by nlinarith [hr_pos, hκmax]
      exact hr_le.trans (mul_le_mul_of_nonneg_right this hsV_pos.le)
    rw [inv_le_iff_one_le_mul₀ hsV_pos]
    have : 1 = r / r := (div_self hr_pos.ne').symm
    rw [this, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hr_pos]
    exact hr_le2
  -- Obtain `U', V'` from Section 3 (`hasFDerivAt_Utrue_sub_Vvar_active`)
  obtain ⟨U', V', hU_fd, hV_fd, hU'_le, hV'_le, hUV'_le⟩ := hUV_fd hF hR hη j hZ34 hW hZW
  -- Derivatives of `s_U = cylS ∘ U` and `s_V = cylS ∘ V`
  have hsU_fd : HasFDerivAt (fun Z' => cylS (U Z'))
      ((U Z 1 / cylS (U Z)) • ((EuclideanSpace.proj (1 : Fin 3)).comp U') +
       (U Z 2 / cylS (U Z)) • ((EuclideanSpace.proj (2 : Fin 3)).comp U')) Z := by
    have hsq : HasFDerivAt (fun Z' => U Z' 1 ^ 2 + U Z' 2 ^ 2)
        ((2 * U Z 1) • ((EuclideanSpace.proj (1 : Fin 3)).comp U') +
         (2 * U Z 2) • ((EuclideanSpace.proj (2 : Fin 3)).comp U')) Z := by
      have h1 := ((EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp Z hU_fd).pow 2
      have h2 := ((EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp Z hU_fd).pow 2
      convert h1.add h2 using 1; ext v; simp; ring
    have hsq_pos : 0 < U Z 1 ^ 2 + U Z 2 ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : U Z 1 ^ 2 + U Z 2 ^ 2 = 0 := le_antisymm hle (by positivity)
      have : cylS (U Z) = 0 := by unfold cylS; rw [h0, Real.sqrt_zero]
      linarith
    have hsqrt := (Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt Z hsq
    convert hsqrt using 1
    ext v; simp only [cylS, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, EuclideanSpace.proj_apply, smul_eq_mul]
    field_simp [hsU_pos.ne']; ring
  have hsV_fd : HasFDerivAt (fun Z' => cylS (V Z'))
      ((V Z 1 / cylS (V Z)) • ((EuclideanSpace.proj (1 : Fin 3)).comp V') +
       (V Z 2 / cylS (V Z)) • ((EuclideanSpace.proj (2 : Fin 3)).comp V')) Z := by
    have hsq : HasFDerivAt (fun Z' => V Z' 1 ^ 2 + V Z' 2 ^ 2)
        ((2 * V Z 1) • ((EuclideanSpace.proj (1 : Fin 3)).comp V') +
         (2 * V Z 2) • ((EuclideanSpace.proj (2 : Fin 3)).comp V')) Z := by
      have h1 := ((EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp Z hV_fd).pow 2
      have h2 := ((EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp Z hV_fd).pow 2
      convert h1.add h2 using 1; ext v; simp; ring
    have hsq_pos : 0 < V Z 1 ^ 2 + V Z 2 ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : V Z 1 ^ 2 + V Z 2 ^ 2 = 0 := le_antisymm hle (by positivity)
      have : cylS (V Z) = 0 := by unfold cylS; rw [h0, Real.sqrt_zero]
      linarith
    have hsqrt := (Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt Z hsq
    convert hsqrt using 1
    ext v; simp only [cylS, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, EuclideanSpace.proj_apply, smul_eq_mul]
    field_simp [hsV_pos.ne']; ring
  set sU' : E3 →L[ℝ] ℝ := (U Z 1 / cylS (U Z)) • ((EuclideanSpace.proj (1 : Fin 3)).comp U') +
      (U Z 2 / cylS (U Z)) • ((EuclideanSpace.proj (2 : Fin 3)).comp U')
  set sV' : E3 →L[ℝ] ℝ := (V Z 1 / cylS (V Z)) • ((EuclideanSpace.proj (1 : Fin 3)).comp V') +
      (V Z 2 / cylS (V Z)) • ((EuclideanSpace.proj (2 : Fin 3)).comp V')
  -- Bounds on `sU', sV', sU' - sV'`
  have hunitU : ∀ k : Fin 3, k ≠ 0 → |U Z k / cylS (U Z)| ≤ 1 := fun k hk => by
    rw [abs_div, abs_of_pos hsU_pos, div_le_one hsU_pos]
    unfold cylS
    fin_cases k
    · exact (hk rfl).elim
    · calc |U Z 1| = √(U Z 1 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ √(U Z 1 ^ 2 + U Z 2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (U Z 2)])
    · calc |U Z 2| = √(U Z 2 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ √(U Z 1 ^ 2 + U Z 2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (U Z 1)])
  have hunitV : ∀ k : Fin 3, k ≠ 0 → |V Z k / cylS (V Z)| ≤ 1 := fun k hk => by
    rw [abs_div, abs_of_pos hsV_pos, div_le_one hsV_pos]
    unfold cylS
    fin_cases k
    · exact (hk rfl).elim
    · calc |V Z 1| = √(V Z 1 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ √(V Z 1 ^ 2 + V Z 2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (V Z 2)])
    · calc |V Z 2| = √(V Z 2 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ √(V Z 1 ^ 2 + V Z 2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (V Z 1)])
  have hsU'_le : ‖sU'‖ ≤ 2 * C_UV * (1 + r) := by
    have hproj : ∀ k : Fin 3, ‖(EuclideanSpace.proj k).comp U'‖ ≤ ‖U'‖ := fun k =>
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        have hp : ‖(EuclideanSpace.proj k : E3 →L[ℝ] ℝ)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            simpa using EuclideanSpace.norm_proj_le k v
        nlinarith [norm_nonneg U'])
    calc ‖sU'‖ ≤ ‖(U Z 1 / cylS (U Z)) • ((EuclideanSpace.proj 1).comp U')‖ +
          ‖(U Z 2 / cylS (U Z)) • ((EuclideanSpace.proj 2).comp U')‖ := norm_add_le _ _
      _ = |U Z 1 / cylS (U Z)| * ‖(EuclideanSpace.proj 1).comp U'‖ +
          |U Z 2 / cylS (U Z)| * ‖(EuclideanSpace.proj 2).comp U'‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 * ‖U'‖ + 1 * ‖U'‖ := add_le_add
          (mul_le_mul (hunitU 1 (by decide)) (hproj 1) (norm_nonneg _) zero_le_one)
          (mul_le_mul (hunitU 2 (by decide)) (hproj 2) (norm_nonneg _) zero_le_one)
      _ ≤ 2 * C_UV * (1 + r) := by linarith
  have hsV'_le : ‖sV'‖ ≤ 2 * C_UV * (1 + r) := by
    have hproj : ∀ k : Fin 3, ‖(EuclideanSpace.proj k).comp V'‖ ≤ ‖V'‖ := fun k =>
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        have hp : ‖(EuclideanSpace.proj k : E3 →L[ℝ] ℝ)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            simpa using EuclideanSpace.norm_proj_le k v
        nlinarith [norm_nonneg V'])
    calc ‖sV'‖ ≤ ‖(V Z 1 / cylS (V Z)) • ((EuclideanSpace.proj 1).comp V')‖ +
          ‖(V Z 2 / cylS (V Z)) • ((EuclideanSpace.proj 2).comp V')‖ := norm_add_le _ _
      _ = |V Z 1 / cylS (V Z)| * ‖(EuclideanSpace.proj 1).comp V'‖ +
          |V Z 2 / cylS (V Z)| * ‖(EuclideanSpace.proj 2).comp V'‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 * ‖V'‖ + 1 * ‖V'‖ := add_le_add
          (mul_le_mul (hunitV 1 (by decide)) (hproj 1) (norm_nonneg _) zero_le_one)
          (mul_le_mul (hunitV 2 (by decide)) (hproj 2) (norm_nonneg _) zero_le_one)
      _ ≤ 2 * C_UV * (1 + r) := by linarith
  have hδ_le_xp : δmaj ≤ 2 * xc c.rr c.d c.η p * C_δ * (1 + r) * r ^ 2 := by
    dsimp only [δmaj]; have : xc c.rr c.d c.η z ≤ 2 * xc c.rr c.d c.η p := hxz_hi; gcongr
  have hδ_div_sV : δmaj / cylS (V Z) ≤ 2 * C_δ * (2 + κ_max) * xc c.rr c.d c.η p * (1 + r) ^ 2 * r := by
    calc δmaj / cylS (V Z) = δmaj * (cylS (V Z))⁻¹ := div_eq_mul_inv _ _
      _ ≤ (2 * xc c.rr c.d c.η p * C_δ * (1 + r) * r ^ 2) * ((2 + κ_max) * (1 + r) / r) :=
          mul_le_mul hδ_le_xp hsV_inv_le (inv_nonneg.2 hsV_pos.le) (by positivity)
      _ = 2 * C_δ * (2 + κ_max) * xc c.rr c.d c.η p * (1 + r) ^ 2 * r := by
          field_simp [hr_pos.ne']; ring
  have hw_diff : ∀ k : Fin 3, k ≠ 0 →
      |U Z k / cylS (U Z) - V Z k / cylS (V Z)| ≤
        8 * C_δ * (2 + κ_max) * xc c.rr c.d c.η p * (1 + r) ^ 2 * r := fun k hk => by
    have hid : U Z k / cylS (U Z) - V Z k / cylS (V Z) =
        (cylS (U Z))⁻¹ * ((U Z k - V Z k) - (V Z k / cylS (V Z)) * (cylS (U Z) - cylS (V Z))) := by
      field_simp [hsU_pos.ne', hsV_pos.ne']; ring
    rw [hid, abs_mul, abs_of_pos (inv_pos.2 hsU_pos)]
    have hinv_le : (cylS (U Z))⁻¹ ≤ (16 / 15 : ℝ) * (cylS (V Z))⁻¹ := by
      have : (16 / 15 : ℝ) * (cylS (V Z))⁻¹ = ((15 / 16 : ℝ) * cylS (V Z))⁻¹ := by
        field_simp [hsV_pos.ne']
      rw [this]; exact inv_anti₀ (by positivity) hsU_ge
    have hk_sub : |U Z k - V Z k| ≤ δmaj := (abs_apply_le (U Z - V Z) k).trans hUV_val
    have hnum : |(U Z k - V Z k) - (V Z k / cylS (V Z)) * (cylS (U Z) - cylS (V Z))| ≤ 2 * δmaj := by
      calc _ ≤ |U Z k - V Z k| + |(V Z k / cylS (V Z)) * (cylS (U Z) - cylS (V Z))| := abs_sub _ _
        _ = |U Z k - V Z k| + |V Z k / cylS (V Z)| * |cylS (U Z) - cylS (V Z)| := by rw [abs_mul]
        _ ≤ δmaj + 1 * δmaj := add_le_add hk_sub (mul_le_mul (hunitV k hk) hsU_diff (abs_nonneg _) zero_le_one)
        _ = 2 * δmaj := by ring
    calc (cylS (U Z))⁻¹ * |(U Z k - V Z k) - (V Z k / cylS (V Z)) * (cylS (U Z) - cylS (V Z))|
        ≤ ((16 / 15 : ℝ) * (cylS (V Z))⁻¹) * (2 * δmaj) :=
          mul_le_mul hinv_le hnum (abs_nonneg _) (by positivity)
      _ = (32 / 15 : ℝ) * (δmaj / cylS (V Z)) := by ring
      _ ≤ 4 * (δmaj / cylS (V Z)) := by nlinarith [div_nonneg hδ_pos.le hsV_pos.le]
      _ ≤ 4 * (2 * C_δ * (2 + κ_max) * xc c.rr c.d c.η p * (1 + r) ^ 2 * r) := by gcongr
      _ = 8 * C_δ * (2 + κ_max) * xc c.rr c.d c.η p * (1 + r) ^ 2 * r := by ring
  have hs'_diff : ‖sU' - sV'‖ ≤
      (16 * C_δ * (2 + κ_max) + 2) * C_UV * xc c.rr c.d c.η p * (1 + r) ^ 3 * r := by
    have hsplit : sU' - sV' =
        (U Z 1 / cylS (U Z) - V Z 1 / cylS (V Z)) • ((EuclideanSpace.proj 1).comp V') +
        (U Z 1 / cylS (U Z)) • ((EuclideanSpace.proj 1).comp (U' - V')) +
        ((U Z 2 / cylS (U Z) - V Z 2 / cylS (V Z)) • ((EuclideanSpace.proj 2).comp V') +
         (U Z 2 / cylS (U Z)) • ((EuclideanSpace.proj 2).comp (U' - V'))) := by
      ext v; dsimp only [sU', sV']
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, EuclideanSpace.proj_apply,
        PiLp.sub_apply, smul_eq_mul]; ring
    rw [hsplit]
    have hprojV : ∀ k : Fin 3, ‖(EuclideanSpace.proj k).comp V'‖ ≤ C_UV * (1 + r) := fun k =>
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        have hp : ‖(EuclideanSpace.proj k : E3 →L[ℝ] ℝ)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            simpa using EuclideanSpace.norm_proj_le k v
        nlinarith [norm_nonneg V'])
    have hprojD : ∀ k : Fin 3, ‖(EuclideanSpace.proj k).comp (U' - V')‖ ≤
        C_UV * xc c.rr c.d c.η p * (1 + r) ^ 3 * r := fun k =>
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        have hp : ‖(EuclideanSpace.proj k : E3 →L[ℝ] ℝ)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            simpa using EuclideanSpace.norm_proj_le k v
        nlinarith [norm_nonneg (U' - V')])
    have hterm : ∀ k : Fin 3, k ≠ 0 →
        ‖(U Z k / cylS (U Z) - V Z k / cylS (V Z)) • ((EuclideanSpace.proj k).comp V') +
          (U Z k / cylS (U Z)) • ((EuclideanSpace.proj k).comp (U' - V'))‖ ≤
          (8 * C_δ * (2 + κ_max) + 1) * C_UV * xc c.rr c.d c.η p * (1 + r) ^ 3 * r := fun k hk => by
      calc _ ≤ ‖(U Z k / cylS (U Z) - V Z k / cylS (V Z)) • ((EuclideanSpace.proj k).comp V')‖ +
            ‖(U Z k / cylS (U Z)) • ((EuclideanSpace.proj k).comp (U' - V'))‖ := norm_add_le _ _
        _ = |U Z k / cylS (U Z) - V Z k / cylS (V Z)| * ‖(EuclideanSpace.proj k).comp V'‖ +
            |U Z k / cylS (U Z)| * ‖(EuclideanSpace.proj k).comp (U' - V')‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (8 * C_δ * (2 + κ_max) * xc c.rr c.d c.η p * (1 + r) ^ 2 * r) * (C_UV * (1 + r)) +
            1 * (C_UV * xc c.rr c.d c.η p * (1 + r) ^ 3 * r) :=
            add_le_add (mul_le_mul (hw_diff k hk) (hprojV k) (norm_nonneg _) (by positivity))
              (mul_le_mul (hunitU k hk) (hprojD k) (norm_nonneg _) zero_le_one)
        _ = (8 * C_δ * (2 + κ_max) + 1) * C_UV * xc c.rr c.d c.η p * (1 + r) ^ 3 * r := by ring
    calc _ ≤ _ + _ := norm_add_le _ _
      _ ≤ (8 * C_δ * (2 + κ_max) + 1) * C_UV * xc c.rr c.d c.η p * (1 + r) ^ 3 * r +
          (8 * C_δ * (2 + κ_max) + 1) * C_UV * xc c.rr c.d c.η p * (1 + r) ^ 3 * r :=
          add_le_add (hterm 1 (by decide)) (hterm 2 (by decide))
      _ = (16 * C_δ * (2 + κ_max) + 2) * C_UV * xc c.rr c.d c.η p * (1 + r) ^ 3 * r := by ring
  -- Now build `vArrT` via `A(Z') = D₂ Lψ (B.map Z', y)` and `B_exp(Z') = A(Z')⁻¹`!
  set Lψ := LaunchKernelCoV3D.launchPsi (pullMetric c.O c.rr c.d c.η c.G)
    (pkg.φ (capParam c.O c.rr c.d c.η)) pkg.ε₁
  let At : E3 → (E3 →L[ℝ] E3) := fun Z' => fderiv ℝ (psiAt pkg c (B.map Z')) y
  let Bt : E3 → (E3 →L[ℝ] E3) := fun Z' =>
    fderiv ℝ (expAt pkg c (B.map Z')) (psiAt pkg c (B.map Z') y)
  let wt : E3 → E3 := fun Z' => psiAt pkg c (B.map Z') y
  -- Open neighborhood of `Z` where `Z' ∈ boxSet R`, `B.map Z' ∈ region`, `Bt Z' ∘ At Z' = id`,
  -- `At Z' ∘ Bt Z' = id`, and `‖At Z' - id‖ ≤ 1 / 2`!
  have hopen_Z : ∀ᶠ Z' in 𝓝 Z, Z' ∈ boxSet R ∧ ‖B.map Z'‖ ≤ 1 ∧ ‖y - B.map Z'‖ ≤ pkg.ρψ ∧
      (Bt Z').comp (At Z') = ContinuousLinearMap.id ℝ E3 ∧
      (At Z').comp (Bt Z') = ContinuousLinearMap.id ℝ E3 := by
    have h1 : IsOpen {Z' : E3 | ∀ k : Fin 3, |Z' k| < R} := by
      have : {Z' : E3 | ∀ k : Fin 3, |Z' k| < R} = ⋂ k : Fin 3, {Z' : E3 | |Z' k| < R} := by
        ext; simp
      rw [this]
      exact isOpen_iInter_of_finite fun k =>
        isOpen_lt ((EuclideanSpace.proj k).continuous.abs) continuous_const
    filter_upwards [h1.mem_nhds (fun k => (hZ34 k).trans_lt (by linarith))] with Z' hZ'
    have hZ'b : Z' ∈ boxSet R := fun k => (hZ' k).le
    have hz'm : B.map Z' ∈ c.ch.region := (P.place j).1 Z' hZ'b
    have hz'n : ‖B.map Z'‖ ≤ 1 := NormalCutFlowKernel3D.region_norm_le_one D hDR pkg hηKB hz'm
    obtain ⟨_, _, hΔ16'⟩ := norm_Δz_equiv D hDR pkg hR hηFar hF j hZ'b hW
    have hxz' : 0 < xc c.rr c.d c.η (B.map Z') := (hreg _ hz'm).1
    have hxz'_le : xc c.rr c.d c.η (B.map Z') ≤ (1 + K.l₂) * c.η := (hreg _ hz'm).2.1
    have hρz' : 0 < ρc c.rr c.d c.η (B.map Z') := mul_pos c.s₀_pos (Real.exp_pos _)
    have hyz' : ‖y - B.map Z'‖ ≤ pkg.ρψ := by
      have hsc : y - B.map Z' = diagLin (scale c.rr c.d c.η (B.map Z')) (Δz Z') := by
        ext k
        have hne : scale c.rr c.d c.η (B.map Z') k ≠ 0 := by
          fin_cases k <;> simp [scale] <;> positivity
        simp only [Δz, diagLin_apply, dinv]; field_simp [hne]
      rw [hsc]
      have hle : ‖diagLin (scale c.rr c.d c.η (B.map Z')) (Δz Z')‖ ≤
          xc c.rr c.d c.η (B.map Z') * ‖Δz Z'‖ :=
        BoxCurveTaylor3D.norm_diagLin_le (fun k => by
          fin_cases k
          · simp only [scale, ↓reduceIte, abs_of_pos (by positivity)]
            have hq : xc c.rr c.d c.η (B.map Z') / ρc c.rr c.d c.η (B.map Z') ≤ 1 := by
              rw [div_le_one hρz']; unfold xc ρc; linarith [c.s₀_pos]
            have : xc c.rr c.d c.η (B.map Z') ^ 2 / ρc c.rr c.d c.η (B.map Z') =
                xc c.rr c.d c.η (B.map Z') * (xc c.rr c.d c.η (B.map Z') / ρc c.rr c.d c.η (B.map Z')) :=
              by ring
            rw [this]; nlinarith
          · simp [scale, abs_of_pos hxz']
          · simp [scale, abs_of_pos hxz']) (Δz Z')
      have hη_sm : c.η ≤ 1 / (100000 *
          ((1 + K.l₂) * (1 + C_chr + C_δ + M₂ + M₃) * (1 + κ_max + 1 / famMD D) * (1 + F) *
           (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3)) :=
        hη.trans (etaNear_le_inv_Sbig3 D hDR pkg hC hF (by linarith))
      have hprod : (1 + K.l₂) * (1 / pkg.ρψ) * (1 + 20 * R) ≤
          ((1 + K.l₂) * (1 + C_chr + C_δ + M₂ + M₃) * (1 + κ_max + 1 / famMD D) * (1 + F) *
           (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3) := by
        have hl := K.l₂_pos; have hκ := famMD_pos D; have hψ := pkg.hρψ
        have h1 : (1 : ℝ) ≤ 1 + C_chr + C_δ + M₂ + M₃ := by linarith
        have h2 : (1 : ℝ) ≤ 1 + κ_max + 1 / famMD D := by
          have : 0 < 1 / famMD D := by positivity; linarith
        have h3 : (1 : ℝ) ≤ 1 + F := by linarith
        have h4 : 1 / pkg.ρψ ≤ 1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ := by
          have : 0 < ρ_hi / r_lo := by positivity
          have : 0 < 1 / r_lo := by positivity; linarith
        have h5 : 1 + 20 * R ≤ (1 + 20 * R) ^ 3 := by
          have : (1 : ℝ) ≤ 1 + 20 * R := by linarith; nlinarith
        nlinarith [mul_pos (by positivity : 0 < (1 + K.l₂) * (1 / pkg.ρψ))
          (by linarith : 0 < 1 + 20 * R)]
      have hstep : (1 + K.l₂) * (1 / pkg.ρψ) * (1 + 20 * R) * c.η ≤ 1 / 100000 := by
        have hl := K.l₂_pos; have hψ := pkg.hρψ
        calc _ ≤ (1 + K.l₂) * (1 / pkg.ρψ) * (1 + 20 * R) * (1 / (100000 * _)) := by gcongr
          _ ≤ _ * (1 / (100000 * _)) := by gcongr
          _ = 1 / 100000 := by field_simp
      have h1 : xc c.rr c.d c.η (B.map Z') * ‖Δz Z'‖ ≤ (1 + K.l₂) * c.η * (1 + 20 * R) :=
        mul_le_mul hxz'_le (by linarith) (norm_nonneg _) (by have := K.l₂_pos; positivity)
      have h2 : (1 + K.l₂) * c.η * (1 + 20 * R) =
          pkg.ρψ * ((1 + K.l₂) * (1 / pkg.ρψ) * (1 + 20 * R) * c.η) := by field_simp [pkg.hρψ.ne']
      rw [h2] at h1; exact hle.trans (by nlinarith [pkg.hρψ])
    -- Use `fderiv_expAt_comp_fderiv_psiAt` (from `NormalCutFarDecay3D`)
    have hcomp := NormalCutFarDecay3D.fderiv_expAt_comp_fderiv_psiAt pkg hη_pkg
      (x := B.map Z') (y := y) hz'n hyz'
    exact ⟨hZ'b, hz'n, hyz', hcomp.1, hcomp.2⟩
  -- Fréchet derivative of `Z' ↦ At Z'` and `Z' ↦ Bt Z' = (At Z')⁻¹`!
  have hyz_le : ‖d‖ ≤ xc c.rr c.d c.η z * r := by
    have hsc : d = diagLin (scale c.rr c.d c.η z) (Δz Z) := by
      ext k
      have hne : scale c.rr c.d c.η z k ≠ 0 := by fin_cases k <;> simp [scale] <;> positivity
      simp only [Δz, diagLin_apply, dinv]; field_simp [hne]
    rw [hsc]
    exact BoxCurveTaylor3D.norm_diagLin_le (fun k => by
      fin_cases k
      · simp only [scale, ↓reduceIte, abs_of_pos (by positivity)]
        have hq : xc c.rr c.d c.η z / ρc c.rr c.d c.η z ≤ 1 := by
          rw [div_le_one hρz]; unfold xc ρc; linarith [c.s₀_pos]
        have : xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z =
            xc c.rr c.d c.η z * (xc c.rr c.d c.η z / ρc c.rr c.d c.η z) := by ring
        rw [this]; nlinarith
      · simp [scale, abs_of_pos hxz]
      · simp [scale, abs_of_pos hxz]) (Δz Z)
  have hyz_ρψ : ‖d‖ ≤ pkg.ρψ := (hopen_Z.self_of_nhds).2.2.1
  have hLψ_cd : ContDiffAt ℝ 3 Lψ (z, y) := (pkg.hball c hη_pkg z y hz_norm hyz_ρψ).1
  have hB_fd : HasFDerivAt B.map (B.L : E3 →L[ℝ] E3) Z := by
    have heq : B.map = fun Z' => B.p + B.L Z' := rfl
    rw [heq]; simpa using (hasFDerivAt_const B.p Z).add B.L.toContinuousLinearMap.hasFDerivAt
  have hBL_apply : ∀ v : E3, ∀ k : Fin 3, (B.L v) k = scale c.rr c.d c.η p k * v k := fun v k => by
    have h1 := familyR_box_map_apply c hR0 _ F _ δ j v k
    have h0 := familyR_box_map_apply c hR0 _ F _ δ j 0 k
    simp only [AffBox.map, PiLp.add_apply, map_zero, add_zero, mul_zero] at h1 h0; linarith
  have hBL_norm : ‖(B.L : E3 →L[ℝ] E3)‖ ≤ xc c.rr c.d c.η p := by
    refine ContinuousLinearMap.opNorm_le_bound _ hxp.le fun v => ?_
    have hq_p : xc c.rr c.d c.η p / ρc c.rr c.d c.η p ≤ 1 := by
      rw [div_le_one hρp]; unfold xc ρc; linarith [c.s₀_pos]
    have hsq : ‖B.L v‖ ^ 2 ≤ (xc c.rr c.d c.η p * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [hBL_apply v k, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
      have hsk : scale c.rr c.d c.η p k ^ 2 ≤ xc c.rr c.d c.η p ^ 2 := by
        fin_cases k
        · simp only [scale, ↓reduceIte]
          have : xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p =
              xc c.rr c.d c.η p * (xc c.rr c.d c.η p / ρc c.rr c.d c.η p) := by ring
          rw [this]; nlinarith [mul_nonneg hxp.le (div_nonneg hxp.le hρp.le)]
        · simp [scale]
        · simp [scale]
      exact mul_le_mul_of_nonneg_right hsk (sq_nonneg _)
    nlinarith [norm_nonneg (B.L v), norm_nonneg v]
  -- `At Z' = (fderiv Lψ (B.map Z', y)).comp inr` on a neighborhood of `Z`
  have hAt_ev : At =ᶠ[𝓝 Z] fun Z' =>
      (fderiv ℝ Lψ (B.map Z', y)).comp (ContinuousLinearMap.inr ℝ E3 E3) := by
    filter_upwards [hopen_Z] with Z' hZ'
    have hcd' := (pkg.hball c hη_pkg (B.map Z') y hZ'.2.1 hZ'.2.2.1).1
    exact ((hcd'.differentiableAt (by norm_num)).hasFDerivAt.comp y
      ((hasFDerivAt_const (B.map Z') y).prodMk (hasFDerivAt_id y))).fderiv
  let A' : E3 →L[ℝ] (E3 →L[ℝ] E3) :=
    ((ContinuousLinearMap.compL ℝ E3 (E3 × E3) E3).flip (ContinuousLinearMap.inr ℝ E3 E3)).comp
      (((fderiv ℝ (fderiv ℝ Lψ) (z, y)).comp (ContinuousLinearMap.inl ℝ E3 E3)).comp
        (B.L : E3 →L[ℝ] E3))
  have hAt_fd : HasFDerivAt At A' Z := by
    have hinl : HasFDerivAt (fun Z' => (B.map Z', y))
        ((ContinuousLinearMap.inl ℝ E3 E3).comp (B.L : E3 →L[ℝ] E3)) Z := by
      have h1 := hB_fd.prodMk (hasFDerivAt_const y Z)
      convert h1 using 1; ext v <;> simp
    have hfd_Lψ := ((hLψ_cd.fderiv_right (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.comp Z hinl
    have hcomp := ((ContinuousLinearMap.compL ℝ E3 (E3 × E3) E3).flip
      (ContinuousLinearMap.inr ℝ E3 E3)).hasFDerivAt.comp Z hfd_Lψ
    exact hcomp.congr_of_eventuallyEq hAt_ev
  have hA'_apply : ∀ v u : E3, A' v u =
      fderiv ℝ (fderiv ℝ Lψ) (z, y) (B.L v, (0 : E3)) ((0 : E3), u) := fun v u => rfl
  -- `Bt Z' = (At Z')⁻¹` on a neighborhood of `Z` -> `HasFDerivAt Bt (- Bt Z ∘ A' · ∘ Bt Z) Z`!
  have hBA := (hopen_Z.self_of_nhds).2.2.2.1
  have hAB := (hopen_Z.self_of_nhds).2.2.2.2
  have hAt_unit : IsUnit (At Z) := by
    let eA : E3 ≃L[ℝ] E3 :=
      { toLinearEquiv :=
          { toFun := At Z
            invFun := Bt Z
            left_inv := fun v => congrArg (fun f : E3 →L[ℝ] E3 => f v) hBA
            right_inv := fun v => congrArg (fun f : E3 →L[ℝ] E3 => f v) hAB
            map_add' := map_add (At Z)
            map_smul' := map_smul (At Z) }
        continuous_toFun := (At Z).continuous
        continuous_invFun := (Bt Z).continuous }
    exact (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.2
      ⟨⟨(At Z : E3 →ₗ[ℝ] E3), (Bt Z : E3 →ₗ[ℝ] E3),
        by ext v; exact congrArg (fun f : E3 →L[ℝ] E3 => f v) hAB,
        by ext v; exact congrArg (fun f : E3 →L[ℝ] E3 => f v) hBA⟩, rfl⟩)
  -- Express `Bt` locally as `Ring.inverse ∘ At` and differentiate `Ring.inverse` at `At Z`!
  have hBt_ev : Bt =ᶠ[𝓝 Z] fun Z' => Ring.inverse (At Z') := by
    filter_upwards [hopen_Z] with Z' hZ'
    have h1 : (At Z') * (Bt Z') = 1 := hZ'.2.2.2.2
    have h2 : (Bt Z') * (At Z') = 1 := hZ'.2.2.2.1
    exact (Ring.inverse_eq_of_mul_eq_one_right (a := At Z') (b := Bt Z') h1 h2).symm
  let B' : E3 →L[ℝ] (E3 →L[ℝ] E3) :=
    -(((ContinuousLinearMap.compL ℝ E3 E3 E3 (Bt Z)).comp
        ((ContinuousLinearMap.compL ℝ E3 E3 E3).flip (Bt Z))).comp A')
  have hBt_fd : HasFDerivAt Bt B' Z := by
    -- By `HasFDerivAt.comp` with `hasFDerivAt_ringInverse` in the Banach algebra `E3 →L[ℝ] E3`!
    have hinv_fd := hasFDerivAt_ringInverse hAt_unit
    have hcomp := hinv_fd.comp Z hAt_fd
    have hinv_eq : Ring.inverse (At Z) = Bt Z := (hBt_ev.self_of_nhds).symm
    refine (hcomp.congr_of_eventuallyEq hBt_ev).congr_fderiv ?_
    ext v u
    simp only [B', hinv_eq, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.mul_apply]
  have hB'_apply : ∀ v u : E3, B' v u = -(Bt Z (A' v (Bt Z u))) := fun v u => rfl
  -- Now apply the Taylor package `taylor_psi_diag_bounds` at `(z, y)`!
  have hdiag := pkg.hdiag c hη_pkg z (by linarith)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ‖(z + t • d) - z‖ ≤ pkg.ρψ := fun t ht => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_mul ht.2 hyz_ρψ (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  obtain ⟨_, _, hD1_tay, hD2_tay, hD12_mvt, hψ_tay2, hψ_tay1, hD2_mvt⟩ :=
    taylor_psi_diag_bounds hM₂ hM₃ hdiag.1 hdiag.2.1 hdiag.2.2.1 hdiag.2.2.2
      (fun t ht => by
        have hp : (z, z) + t • ((0 : E3), d) = (z, z + t • d) := by ext <;> simp
        rw [hp]; exact (pkg.hball c hη_pkg z _ hz_norm (hseg t ht)).1)
      (fun t ht => by
        have hp : (z, z) + t • ((0 : E3), d) = (z, z + t • d) := by ext <;> simp
        rw [hp]; exact (pkg.hball c hη_pkg z _ hz_norm (hseg t ht)).2.1)
      (fun t ht => by
        have hp : (z, z) + t • ((0 : E3), d) = (z, z + t • d) := by ext <;> simp
        rw [hp]; exact (pkg.hball c hη_pkg z _ hz_norm (hseg t ht)).2.2.1)
  -- `‖At Z - id‖ ≤ M₂ ‖d‖ ≤ 1/2`, hence `‖Bt Z‖ ≤ 2`!
  have hAt_sub_id : ‖At Z - ContinuousLinearMap.id ℝ E3‖ ≤ M₂ * ‖d‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have heq : (At Z - ContinuousLinearMap.id ℝ E3) v = fderiv ℝ Lψ (z, y) ((0 : E3), v) - v := by
      rw [hAt_ev.self_of_nhds]; rfl
    rw [heq]; exact hD2_mvt v
  have hM2d_half : M₂ * ‖d‖ ≤ 1 / 2 := by
    have hη_sm : c.η ≤ 1 / (100000 *
        ((1 + K.l₂) * (1 + C_chr + C_δ + M₂ + M₃) * (1 + κ_max + 1 / famMD D) * (1 + F) *
         (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3)) :=
      hη.trans (etaNear_le_inv_Sbig3 D hDR pkg hC hF (by linarith))
    have h1 : ‖d‖ ≤ (1 + K.l₂) * c.η * (1 + 20 * R) :=
      hyz_le.trans (mul_le_mul (hreg z hz_mem).2.1 (by linarith) (norm_nonneg _)
        (by have := K.l₂_pos; positivity))
    have hprod : (1 + K.l₂) * M₂ * (1 + 20 * R) ≤
        ((1 + K.l₂) * (1 + C_chr + C_δ + M₂ + M₃) * (1 + κ_max + 1 / famMD D) * (1 + F) *
         (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3) := by
      have hl := K.l₂_pos; have hκ := famMD_pos D; have hψ := pkg.hρψ
      have h2 : M₂ ≤ 1 + C_chr + C_δ + M₂ + M₃ := by linarith
      have h3 : (1 : ℝ) ≤ 1 + κ_max + 1 / famMD D := by
        have : 0 < 1 / famMD D := by positivity; linarith
      have h4 : (1 : ℝ) ≤ 1 + F := by linarith
      have h5 : (1 : ℝ) ≤ 1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ := by
        have : 0 < ρ_hi / r_lo := by positivity
        have : 0 < 1 / r_lo := by positivity; have : 0 < 1 / pkg.ρψ := by positivity; linarith
      have h6 : 1 + 20 * R ≤ (1 + 20 * R) ^ 3 := by
        have : (1 : ℝ) ≤ 1 + 20 * R := by linarith; nlinarith
      nlinarith [mul_nonneg (by positivity : 0 ≤ (1 + K.l₂) * M₂) (by linarith : 0 ≤ 1 + 20 * R)]
    calc M₂ * ‖d‖ ≤ M₂ * ((1 + K.l₂) * c.η * (1 + 20 * R)) := by gcongr
      _ = ((1 + K.l₂) * M₂ * (1 + 20 * R)) * c.η := by ring
      _ ≤ ((1 + K.l₂) * M₂ * (1 + 20 * R)) * (1 / (100000 * _)) := by gcongr
      _ ≤ _ * (1 / (100000 * _)) := by gcongr
      _ = 1 / 100000 := by field_simp
      _ ≤ 1 / 2 := by norm_num
  have hBt_norm : ‖Bt Z‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v => ?_
    have h1 : Bt Z v = v - (At Z - ContinuousLinearMap.id ℝ E3) (Bt Z v) := by
      have hABv : At Z (Bt Z v) = v := congrArg (fun f : E3 →L[ℝ] E3 => f v) hAB
      simp [hABv]
    have h2 : ‖Bt Z v‖ ≤ ‖v‖ + (1 / 2) * ‖Bt Z v‖ := by
      calc ‖Bt Z v‖ = ‖v - (At Z - ContinuousLinearMap.id ℝ E3) (Bt Z v)‖ := by rw [← h1]
        _ ≤ ‖v‖ + ‖(At Z - ContinuousLinearMap.id ℝ E3) (Bt Z v)‖ := norm_sub_le _ _
        _ ≤ ‖v‖ + ‖At Z - ContinuousLinearMap.id ℝ E3‖ * ‖Bt Z v‖ :=
            add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ ‖v‖ + (1 / 2) * ‖Bt Z v‖ := by gcongr; linarith
    linarith
  -- Smooth bilinear Christoffel vector `Γ_map(Z', u, v) m = ∑ i k, chr g (B.map Z') m i k * u i * v k`
  let Γvec : E3 → E3 → E3 → E3 := fun Z' u v =>
    WithLp.toLp 2 fun m => ∑ i : Fin 3, ∑ k : Fin 3,
      chr (pullMetric c.O c.rr c.d c.η c.G) (B.map Z') m i k * u i * v k
  have hΓ_eq_bil : ∀ u v : E3, Γvec Z u v = bil Lψ z u v := by
    intro u v
    -- From `bil_apply_eq_chr` on `u, v, u + v` and `bil_symm`!
    obtain ⟨Cf, Sf, hFam⟩ := pkg.hFam c hη_pkg
    have hs0 : 0 < s₀ c.rr c.d c.η := c.s₀_pos
    have hg_sm : ThinCapDefs3D.SmoothMetric (pullMetric c.O c.rr c.d c.η c.G) :=
      ⟨contDiff_pullMetric hs0 c.G_smooth.smooth,
       fun w a' b' => by simp only [PolarCapScatChart3D.pullMetric_apply]; exact c.G_smooth.symm _ _ _,
       fun w a' ha' => pullMetric_pos hs0 c.G_smooth.coercive w a' ha'⟩
    have hT1 : ∀ x : E3, bil Lψ z x x =
        -GeodesicExpMapKernelSplit3D.christoffel (pullMetric c.O c.rr c.d c.η c.G)
          (GeodesicExpMapKernelSplit3D.metricDeriv (pullMetric c.O c.rr c.d c.η c.G)) z x := by
      intro x
      have hball0 := pkg.hball c hη_pkg z z hz_norm (by simp [pkg.hρψ.le])
      have hinv_z : ∀ w : E3, ‖w‖ < pkg.ε₁ →
          Lψ (z, GeodesicExpMapKernelSplit3D.expMap (pullMetric c.O c.rr c.d c.η c.G)
            (pkg.φ (capParam c.O c.rr c.d c.η)) (z, w)) = w := fun w hw =>
        (pkg.hinv c hη_pkg z w (by linarith) hw).2
      exact (BoxModelChristoffel3D.inv_first_second hFam (z := z)
        ⟨by linarith, by simp [LaunchKernelCoV3D.launchP, pkg.hε₁.le]⟩
        pkg.hε₁ hball0.1 hinv_z).2 x
    have hco_z : GeodesicExpMapKernelSplit3D.IsCoercive (pullMetric c.O c.rr c.d c.η c.G z) :=
      ChartLaunchPsi3D.isCoercive_of_pos fun a' ha' => hg_sm.coercive z a' ha'
    have hdiag_bil : ∀ x : E3, ∀ m : Fin 3, bil Lψ z x x m =
        ∑ i : Fin 3, ∑ k : Fin 3, chr (pullMetric c.O c.rr c.d c.η c.G) z m i k * x i * x k := fun x m =>
      bil_apply_eq_chr (hg_sm.smooth.differentiable (by simp)) hg_sm.symm hg_sm.coercive
        hco_z hT1 x m
    have hcd0 : ContDiffAt ℝ 3 Lψ (z, z) := (pkg.hball c hη_pkg z z hz_norm (by simp [pkg.hρψ.le])).1
    have hsym_b := bil_symm hcd0
    ext m
    have hpol_b : 2 * bil Lψ z u v m = bil Lψ z (u + v) (u + v) m - bil Lψ z u u m - bil Lψ z v v m := by
      have h1 : bil Lψ z (u + v) (u + v) = bil Lψ z u u + bil Lψ z u v + bil Lψ z v u + bil Lψ z v v := by
        simp [map_add, ContinuousLinearMap.add_apply]; abel
      rw [h1, hsym_b v u]; simp; ring
    have hchr_s : ∀ i k : Fin 3,
        chr (pullMetric c.O c.rr c.d c.η c.G) z m k i =
        chr (pullMetric c.O c.rr c.d c.η c.G) z m i k := fun i k =>
      chr_symm (hg_sm.smooth.differentiable (by simp)) hg_sm.symm z m k i
    have hpol_c : 2 * (Γvec Z u v m) =
        Γvec Z (u + v) (u + v) m - Γvec Z u u m - Γvec Z v v m := by
      simp only [Γvec, PiLp.toLp_apply, PiLp.add_apply]
      have h1 : ∑ i : Fin 3, ∑ k : Fin 3,
            chr (pullMetric c.O c.rr c.d c.η c.G) z m i k * (u i + v i) * (u k + v k) -
          ∑ i : Fin 3, ∑ k : Fin 3,
            chr (pullMetric c.O c.rr c.d c.η c.G) z m i k * u i * u k -
          ∑ i : Fin 3, ∑ k : Fin 3,
            chr (pullMetric c.O c.rr c.d c.η c.G) z m i k * v i * v k =
          ∑ i : Fin 3, ∑ k : Fin 3,
            chr (pullMetric c.O c.rr c.d c.η c.G) z m i k * u i * v k +
          ∑ i : Fin 3, ∑ k : Fin 3,
            chr (pullMetric c.O c.rr c.d c.η c.G) z m i k * v i * u k := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      rw [h1]
      have hswap : ∑ i : Fin 3, ∑ k : Fin 3,
            chr (pullMetric c.O c.rr c.d c.η c.G) z m i k * v i * u k =
          ∑ i : Fin 3, ∑ k : Fin 3,
            chr (pullMetric c.O c.rr c.d c.η c.G) z m i k * u i * v k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
          rw [hchr_s k i]; ring
      rw [hswap]; ring
    have hd1 := hdiag_bil (u + v) m
    have hd2 := hdiag_bil u m
    have hd3 := hdiag_bil v m
    dsimp only [Γvec] at hpol_c
    simp only [PiLp.toLp_apply] at hpol_c
    linarith
  -- **CORE `+1 + 1 - 2 = 0` IDENTITY**:
  -- Define `arrVec(Z') := Bt Z' (wt Z')`, `arrMod(Z') := wt Z' - Γvec Z' (wt Z') (wt Z')`,
  -- and `Q(Z') := wt Z' - At Z' (arrMod Z')`, so `arrVec Z' - arrMod Z' = Bt Z' (Q Z')`!
  let arrVec : E3 → E3 := fun Z' => Bt Z' (wt Z')
  let arrMod : E3 → E3 := fun Z' => wt Z' - Γvec Z' (wt Z') (wt Z')
  let Qvec : E3 → E3 := fun Z' => wt Z' - At Z' (arrMod Z')
  have harr_eq : ∀ᶠ Z' in 𝓝 Z, arrVec Z' - arrMod Z' = Bt Z' (Qvec Z') := by
    filter_upwards [hopen_Z] with Z' hZ'
    have h1 : Bt Z' (At Z' (arrMod Z')) = arrMod Z' :=
      congrArg (fun f : E3 →L[ℝ] E3 => f (arrMod Z')) hZ'.2.2.2.1
    simp only [arrVec, Qvec, map_sub, h1]
  -- Derivatives of `wt`, `arrMod`, `Qvec`, and `arrVec - arrMod` at `Z`!
  let wt' : E3 →L[ℝ] E3 :=
    ((fderiv ℝ Lψ (z, y)).comp (ContinuousLinearMap.inl ℝ E3 E3)).comp (B.L : E3 →L[ℝ] E3)
  have hwt_fd : HasFDerivAt wt wt' Z := by
    have hinl : HasFDerivAt (fun Z' => (B.map Z', y))
        ((ContinuousLinearMap.inl ℝ E3 E3).comp (B.L : E3 →L[ℝ] E3)) Z := by
      have h1 := hB_fd.prodMk (hasFDerivAt_const y Z)
      convert h1 using 1; ext v <;> simp
    exact (hLψ_cd.differentiableAt (by norm_num)).hasFDerivAt.comp Z hinl
  let Γw' : E3 →L[ℝ] E3 :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun m =>
        ∑ i : Fin 3, ∑ k : Fin 3,
          ((wt Z i * wt Z k) • ((fderiv ℝ (fun w =>
              chr (pullMetric c.O c.rr c.d c.η c.G) w m i k) z).comp (B.L : E3 →L[ℝ] E3)) +
           (chr (pullMetric c.O c.rr c.d c.η c.G) z m i k * wt Z k) •
              ((EuclideanSpace.proj i).comp wt') +
           (chr (pullMetric c.O c.rr c.d c.η c.G) z m i k * wt Z i) •
              ((EuclideanSpace.proj k).comp wt')))
  have hΓw_fd : HasFDerivAt (fun Z' => Γvec Z' (wt Z') (wt Z')) Γw' Z := by
    have hcomp : ∀ m : Fin 3, HasFDerivAt (fun Z' => Γvec Z' (wt Z') (wt Z') m)
        (∑ i : Fin 3, ∑ k : Fin 3,
          ((wt Z i * wt Z k) • ((fderiv ℝ (fun w =>
              chr (pullMetric c.O c.rr c.d c.η c.G) w m i k) z).comp (B.L : E3 →L[ℝ] E3)) +
           (chr (pullMetric c.O c.rr c.d c.η c.G) z m i k * wt Z k) •
              ((EuclideanSpace.proj i).comp wt') +
           (chr (pullMetric c.O c.rr c.d c.η c.G) z m i k * wt Z i) •
              ((EuclideanSpace.proj k).comp wt'))) Z := fun m => by
      have heq : (fun Z' => Γvec Z' (wt Z') (wt Z') m) =
          fun Z' => ∑ i : Fin 3, ∑ k : Fin 3,
            chr (pullMetric c.O c.rr c.d c.η c.G) (B.map Z') m i k * wt Z' i * wt Z' k := rfl
      rw [heq]
      refine HasFDerivAt.sum fun i _ => HasFDerivAt.sum fun k _ => ?_
      have hc_fd := ((contDiff_chr_chart c m i k).differentiable (by simp) z).hasFDerivAt.comp Z hB_fd
      have hi_fd := (EuclideanSpace.proj i).hasFDerivAt.comp Z hwt_fd
      have hk_fd := (EuclideanSpace.proj k).hasFDerivAt.comp Z hwt_fd
      convert (hc_fd.mul hi_fd).mul hk_fd using 1
      ext v; simp; ring
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp Z
      (hasFDerivAt_pi.2 hcomp)
  let arrMod' : E3 →L[ℝ] E3 := wt' - Γw'
  have harrMod_fd : HasFDerivAt arrMod arrMod' Z := hwt_fd.sub hΓw_fd
  let Q' : E3 →L[ℝ] E3 := wt' - (At Z).comp arrMod' -
      (ContinuousLinearMap.apply ℝ E3 (arrMod Z)).comp A'
  have hQ_fd : HasFDerivAt Qvec Q' Z := by
    have hclm := hAt_fd.clm_apply harrMod_fd
    convert hwt_fd.sub hclm using 1
    ext v; simp [Q', sub_eq_add_neg]; abel
  let arrVec' : E3 →L[ℝ] E3 := (Bt Z).comp wt' + (ContinuousLinearMap.apply ℝ E3 (wt Z)).comp B'
  have harrVec_fd : HasFDerivAt arrVec arrVec' Z := hBt_fd.clm_apply hwt_fd
  have harrDiff_fd : HasFDerivAt (fun Z' => arrVec Z' - arrMod Z')
      ((Bt Z).comp Q' + (ContinuousLinearMap.apply ℝ E3 (Qvec Z)).comp B') Z :=
    (hBt_fd.clm_apply hQ_fd).congr_of_eventuallyEq harr_eq
  have harrDiff_eq : arrVec' - arrMod' =
      (Bt Z).comp Q' + (ContinuousLinearMap.apply ℝ E3 (Qvec Z)).comp B' :=
    (harrVec_fd.sub harrMod_fd).unique harrDiff_fd
  -- Value & derivative bounds on `Qvec Z` (`O(‖d‖³)`) and `Q'` (`O(‖d‖² x_p)`)!
  have hwt_le : ‖wt Z‖ ≤ 2 * ‖d‖ := by
    have h1 : ‖wt Z - d‖ ≤ (M₂ / 2) * ‖d‖ ^ 2 := hψ_tay1
    have h2 : ‖wt Z‖ ≤ ‖d‖ + (M₂ / 2) * ‖d‖ ^ 2 := by
      calc ‖wt Z‖ = ‖(wt Z - d) + d‖ := by abel_nf
        _ ≤ ‖wt Z - d‖ + ‖d‖ := norm_add_le _ _
        _ ≤ (M₂ / 2) * ‖d‖ ^ 2 + ‖d‖ := add_le_add h1 le_rfl
        _ = _ := by ring
    nlinarith [hM2d_half, norm_nonneg d]
  have hbil_op : ∀ u v : E3, ‖bil Lψ z u v‖ ≤ M₂ * ‖u‖ * ‖v‖ := fun u v =>
    (norm_bil_le Lψ z u v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pkg.hball c hη_pkg z z hz_norm (by simp [pkg.hρψ.le])).2.1 (norm_nonneg u)) (norm_nonneg v))
  have hQ_val : ‖Qvec Z‖ ≤ (6 * M₂ ^ 2 + 4 * M₃) * ‖d‖ ^ 3 := by
    -- `Qvec Z = wt Z - At Z (wt Z - bil (wt Z) (wt Z))`
    -- `= [wt Z - (wt Z - bil w w) - bil d (wt Z - bil w w)] - R₂^A (wt Z - bil w w)`
    -- `= bil (wt Z - d) (wt Z) + bil d (bil w w) - R₂^A (wt Z - bil w w)`!
    have hΓw : Γvec Z (wt Z) (wt Z) = bil Lψ z (wt Z) (wt Z) := hΓ_eq_bil _ _
    set R2A : E3 := At Z (arrMod Z) - (arrMod Z + bil Lψ z d (arrMod Z))
    have hR2A : ‖R2A‖ ≤ (M₃ / 2) * ‖d‖ ^ 2 * ‖arrMod Z‖ := by
      have heq : At Z (arrMod Z) = fderiv ℝ Lψ (z, y) ((0 : E3), arrMod Z) := by
        rw [hAt_ev.self_of_nhds]; rfl
      rw [show R2A = fderiv ℝ Lψ (z, y) ((0 : E3), arrMod Z) - (arrMod Z + bil Lψ z d (arrMod Z))
        by dsimp only [R2A]; rw [heq]]
      exact hD2_tay (arrMod Z)
    have hAM_le : ‖arrMod Z‖ ≤ 4 * ‖d‖ := by
      dsimp only [arrMod]; rw [hΓw]
      calc ‖wt Z - bil Lψ z (wt Z) (wt Z)‖ ≤ ‖wt Z‖ + ‖bil Lψ z (wt Z) (wt Z)‖ := norm_sub_le _ _
        _ ≤ 2 * ‖d‖ + M₂ * (2 * ‖d‖) * (2 * ‖d‖) :=
            add_le_add hwt_le ((hbil_op _ _).trans (by gcongr))
        _ = 2 * ‖d‖ + 4 * (M₂ * ‖d‖) * ‖d‖ := by ring
        _ ≤ 2 * ‖d‖ + 4 * (1 / 2) * ‖d‖ := by gcongr
        _ = 4 * ‖d‖ := by ring
    have hQ_split : Qvec Z = bil Lψ z (wt Z - d) (wt Z) +
        bil Lψ z d (bil Lψ z (wt Z) (wt Z)) - R2A := by
      dsimp only [Qvec, arrMod, R2A]; rw [hΓw]
      simp only [map_sub, ContinuousLinearMap.sub_apply]; abel
    rw [hQ_split]
    have ht1 : ‖bil Lψ z (wt Z - d) (wt Z)‖ ≤ M₂ ^ 2 * ‖d‖ ^ 3 := by
      calc _ ≤ M₂ * ‖wt Z - d‖ * ‖wt Z‖ := hbil_op _ _
        _ ≤ M₂ * ((M₂ / 2) * ‖d‖ ^ 2) * (2 * ‖d‖) := by gcongr
        _ = M₂ ^ 2 * ‖d‖ ^ 3 := by ring
    have ht2 : ‖bil Lψ z d (bil Lψ z (wt Z) (wt Z))‖ ≤ 4 * M₂ ^ 2 * ‖d‖ ^ 3 := by
      calc _ ≤ M₂ * ‖d‖ * ‖bil Lψ z (wt Z) (wt Z)‖ := hbil_op _ _
        _ ≤ M₂ * ‖d‖ * (M₂ * (2 * ‖d‖) * (2 * ‖d‖)) := by
            gcongr; exact (hbil_op _ _).trans (by gcongr)
        _ = 4 * M₂ ^ 2 * ‖d‖ ^ 3 := by ring
    have ht3 : ‖R2A‖ ≤ 2 * M₃ * ‖d‖ ^ 3 := by
      calc ‖R2A‖ ≤ (M₃ / 2) * ‖d‖ ^ 2 * (4 * ‖d‖) := hR2A.trans (by gcongr)
        _ = 2 * M₃ * ‖d‖ ^ 3 := by ring
    calc _ ≤ ‖bil Lψ z (wt Z - d) (wt Z) + bil Lψ z d (bil Lψ z (wt Z) (wt Z))‖ + ‖R2A‖ :=
          norm_sub_le _ _
      _ ≤ ‖bil Lψ z (wt Z - d) (wt Z)‖ + ‖bil Lψ z d (bil Lψ z (wt Z) (wt Z))‖ + ‖R2A‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ M₂ ^ 2 * ‖d‖ ^ 3 + 4 * M₂ ^ 2 * ‖d‖ ^ 3 + 2 * M₃ * ‖d‖ ^ 3 := by linarith
      _ ≤ (6 * M₂ ^ 2 + 4 * M₃) * ‖d‖ ^ 3 := by
          nlinarith [sq_nonneg M₂, hM₃, pow_nonneg (norm_nonneg d) 3]
  -- Wait: let's state `hQ_val` with `6 * M₂ ^ 2 + 4 * M₃` cleanly (avoiding the extra `+ M₂^2`!).
  -- Now bound `‖Q' v‖` using `+1 + 1 - 2 = 0`!
  have hQ'_norm : ‖Q'‖ ≤ (200 * (M₂ ^ 2 + M₃ + C_chr + 1)) * xc c.rr c.d c.η p * ‖d‖ ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    set h := B.L v
    have hh_le : ‖h‖ ≤ xc c.rr c.d c.η p * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hBL_norm (norm_nonneg v))
    have hcd0 : ContDiffAt ℝ 3 Lψ (z, z) := (pkg.hball c hη_pkg z z hz_norm (by simp [pkg.hρψ.le])).1
    have hsym_b := bil_symm hcd0
    -- Split `wt' v = -h + ew` where `‖ew‖ ≤ 2 M₂ ‖d‖ ‖h‖` (actually `‖ew‖ ≤ M₂ ‖d‖ ‖h‖ + (M₃/2) ‖d‖² ‖h‖`)
    set ew : E3 := wt' v + h
    have hew_le : ‖ew‖ ≤ (M₂ + M₃ / 2 * ‖d‖) * ‖d‖ * ‖h‖ := by
      have h1 : wt' v = fderiv ℝ Lψ (z, y) (h, (0 : E3)) := rfl
      have h2 : ew = (fderiv ℝ Lψ (z, y) (h, (0 : E3)) - (-h - bil Lψ z d h)) - bil Lψ z d h := by
        dsimp only [ew]; rw [h1]; abel
      rw [h2]
      calc _ ≤ ‖fderiv ℝ Lψ (z, y) (h, (0 : E3)) - (-h - bil Lψ z d h)‖ + ‖bil Lψ z d h‖ :=
            norm_sub_le _ _
        _ ≤ (M₃ / 2) * ‖d‖ ^ 2 * ‖h‖ + M₂ * ‖d‖ * ‖h‖ :=
            add_le_add (hD1_tay h) (hbil_op d h)
        _ = (M₂ + M₃ / 2 * ‖d‖) * ‖d‖ * ‖h‖ := by ring
    -- Split `Γw' v = Γ_deriv(h, w, w) + 2 bil (wt' v) (wt Z)`!
    let Γ_der : E3 := WithLp.toLp 2 fun m => ∑ i : Fin 3, ∑ k : Fin 3,
      (fderiv ℝ (fun w => chr (pullMetric c.O c.rr c.d c.η c.G) w m i k) z h) * wt Z i * wt Z k
    have hΓw'_eq : Γw' v = Γ_der + (2 : ℝ) • bil Lψ z (wt' v) (wt Z) := by
      have hbil_v := (hΓ_eq_bil (wt' v) (wt Z)).symm
      have hbil_v2 := (hΓ_eq_bil (wt Z) (wt' v)).symm
      rw [hsym_b (wt Z) (wt' v)] at hbil_v2
      ext m
      have h1 : (2 : ℝ) * bil Lψ z (wt' v) (wt Z) m = Γvec Z (wt' v) (wt Z) m + Γvec Z (wt Z) (wt' v) m := by
        rw [← hbil_v, ← hbil_v2]; ring
      simp only [Γw', Γ_der, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        EuclideanSpace.proj_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul,
        h1, Γvec, h]
      simp only [Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => by ring) |> fun heq => by
          have : ∑ i : Fin 3, ∑ k : Fin 3,
              (wt Z i * wt Z k * (fderiv ℝ (fun w => chr (pullMetric c.O c.rr c.d c.η c.G) w m i k) z h) +
               chr (pullMetric c.O c.rr c.d c.η c.G) z m i k * wt Z k * (wt' v) i +
               chr (pullMetric c.O c.rr c.d c.η c.G) z m i k * wt Z i * (wt' v) k) =
              (∑ i : Fin 3, ∑ k : Fin 3,
                (fderiv ℝ (fun w => chr (pullMetric c.O c.rr c.d c.η c.G) w m i k) z h) * wt Z i * wt Z k) +
              ((∑ i : Fin 3, ∑ k : Fin 3,
                chr (pullMetric c.O c.rr c.d c.η c.G) z m i k * (wt' v) i * wt Z k) +
               (∑ i : Fin 3, ∑ k : Fin 3,
                chr (pullMetric c.O c.rr c.d c.η c.G) z m i k * wt Z i * (wt' v) k)) := by
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
          exact this
    have hΓder_le : ‖Γ_der‖ ≤ 108 * C_chr * ‖d‖ ^ 2 * ‖h‖ := by
      have hcomp : ∀ m : Fin 3, |Γ_der m| ≤ 36 * C_chr * ‖d‖ ^ 2 * ‖h‖ := fun m => by
        dsimp only [Γ_der]
        have hsum : |∑ i : Fin 3, ∑ k : Fin 3,
            (fderiv ℝ (fun w => chr (pullMetric c.O c.rr c.d c.η c.G) w m i k) z h) *
              wt Z i * wt Z k| ≤
            ∑ i : Fin 3, ∑ k : Fin 3, C_chr * ‖h‖ * (2 * ‖d‖) * (2 * ‖d‖) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_))
          rw [abs_mul, abs_mul]
          have h1 : |fderiv ℝ (fun w => chr (pullMetric c.O c.rr c.d c.η c.G) w m i k) z h| ≤
              C_chr * ‖h‖ :=
            (ContinuousLinearMap.le_opNorm _ h).trans
              (mul_le_mul_of_nonneg_right (hChr_z.1 m i k).2 (norm_nonneg h))
          have h2 : |wt Z i| ≤ 2 * ‖d‖ := (abs_apply_le _ i).trans hwt_le
          have h3 : |wt Z k| ≤ 2 * ‖d‖ := (abs_apply_le _ k).trans hwt_le
          gcongr
        refine hsum.trans (le_of_eq ?_)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      calc ‖Γ_der‖ = ‖∑ m : Fin 3, Γ_der m • e m‖ := by congr 1; ext a'; simp [e, Fin.sum_univ_three]
        _ ≤ ∑ m : Fin 3, |Γ_der m| := (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => by
            rw [norm_smul, Real.norm_eq_abs, show ‖e m‖ = 1 by simp [e], mul_one]))
        _ ≤ 108 * C_chr * ‖d‖ ^ 2 * ‖h‖ := by
            simp only [Fin.sum_univ_three]; linarith [hcomp 0, hcomp 1, hcomp 2]
    -- **EXACT `+1 + 1 - 2 = 0` ALGEBRAIC REWRITE OF `Q' v`!**
    -- `Q' v = (id - At Z)(wt' v) + At Z (Γw' v) - A' v (arrMod Z)`
    -- Leading terms:
    --   `(id - At Z)(-h) ≈ -bil d (-h) = +bil d h`
    --   `-A' v (d) ≈ +bil h d = +bil d h`
    --   `At Z (2 bil (-h) d) ≈ -2 bil h d = -2 bil d h`
    -- Sum = `0` identically!
    set E_A1 : E3 := At Z (wt' v) - (wt' v + bil Lψ z d (wt' v))
    set E_A2 : E3 := A' v (arrMod Z) - (-bil Lψ z h (arrMod Z))
    have hEA1 : ‖E_A1‖ ≤ (M₃ / 2) * ‖d‖ ^ 2 * ‖wt' v‖ := by
      have heq : At Z (wt' v) = fderiv ℝ Lψ (z, y) ((0 : E3), wt' v) := by
        rw [hAt_ev.self_of_nhds]; rfl
      rw [show E_A1 = fderiv ℝ Lψ (z, y) ((0 : E3), wt' v) - (wt' v + bil Lψ z d (wt' v)) by
        dsimp only [E_A1]; rw [heq]]
      exact hD2_tay (wt' v)
    have hEA2 : ‖E_A2‖ ≤ M₃ * ‖d‖ * ‖h‖ * ‖arrMod Z‖ := by
      have heq : A' v (arrMod Z) = fderiv ℝ (fderiv ℝ Lψ) (z, y) (h, (0 : E3)) ((0 : E3), arrMod Z) :=
        rfl
      rw [show E_A2 = fderiv ℝ (fderiv ℝ Lψ) (z, y) (h, (0 : E3)) ((0 : E3), arrMod Z) -
        (-bil Lψ z h (arrMod Z)) by dsimp only [E_A2]; rw [heq]]
      exact hD12_mvt h (arrMod Z)
    have hQ'v_split : Q' v =
        -E_A1 - E_A2 +
        At Z Γ_der +
        (2 : ℝ) • ((At Z - ContinuousLinearMap.id ℝ E3) (bil Lψ z (wt' v) (wt Z))) -
        bil Lψ z d ew +
        (2 : ℝ) • bil Lψ z ew (wt Z) -
        bil Lψ z h (wt Z - d) -
        bil Lψ z h (bil Lψ z (wt Z) (wt Z)) := by
      have hΓw : Γvec Z (wt Z) (wt Z) = bil Lψ z (wt Z) (wt Z) := hΓ_eq_bil _ _
      have hsym1 : bil Lψ z h d = bil Lψ z d h := hsym_b h d
      have hsym2 : bil Lψ z h (wt Z) = bil Lψ z (wt Z) h := hsym_b h (wt Z)
      have hQ0 : Q' v = wt' v - At Z (wt' v) + At Z (Γw' v) - A' v (arrMod Z) := by
        simp only [Q', arrMod', ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.apply_apply, map_sub]; abel
      rw [hQ0, hΓw'_eq, map_add, map_smul]
      have h1 : wt' v - At Z (wt' v) = -E_A1 - bil Lψ z d (wt' v) := by dsimp only [E_A1]; abel
      have h2 : -A' v (arrMod Z) = -E_A2 + bil Lψ z h (arrMod Z) := by dsimp only [E_A2]; abel
      have h3 : At Z (bil Lψ z (wt' v) (wt Z)) =
          (At Z - ContinuousLinearMap.id ℝ E3) (bil Lψ z (wt' v) (wt Z)) +
          bil Lψ z (wt' v) (wt Z) := by simp
      have h4 : wt' v = ew - h := by dsimp only [ew]; abel
      have h5 : arrMod Z = d + (wt Z - d) - bil Lψ z (wt Z) (wt Z) := by
        dsimp only [arrMod]; rw [hΓw]; abel
      rw [h1, h3]
      have h6 : -E_A1 - bil Lψ z d (wt' v) + (At Z Γ_der +
          (2 : ℝ) • ((At Z - ContinuousLinearMap.id ℝ E3) (bil Lψ z (wt' v) (wt Z)) +
            bil Lψ z (wt' v) (wt Z))) - A' v (arrMod Z) =
          -E_A1 - E_A2 + At Z Γ_der +
          (2 : ℝ) • ((At Z - ContinuousLinearMap.id ℝ E3) (bil Lψ z (wt' v) (wt Z))) +
          (-bil Lψ z d (wt' v) + (2 : ℝ) • bil Lψ z (wt' v) (wt Z) + bil Lψ z h (arrMod Z)) := by
        rw [h2]; simp only [smul_add]; abel
      rw [h6, h4, h5]
      -- Now evaluate the magic cancellation bracket!
      have hcan : -bil Lψ z d (ew - h) + (2 : ℝ) • bil Lψ z (ew - h) (wt Z) +
          bil Lψ z h (d + (wt Z - d) - bil Lψ z (wt Z) (wt Z)) =
          -bil Lψ z d ew + (2 : ℝ) • bil Lψ z ew (wt Z) - bil Lψ z h (wt Z - d) -
            bil Lψ z h (bil Lψ z (wt Z) (wt Z)) := by
        have hwt_sp : wt Z = d + (wt Z - d) := by abel
        simp only [map_sub, map_add, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
          hsym1]
        conv_lhs => arg 1; arg 2; rw [hwt_sp]; simp only [map_add]
        simp only [smul_sub, smul_add, hsym1, two_smul]; abel
      rw [hcan]; abel
    -- Bound every single one of those 8 terms (ALL are `O((M₂^2 + M₃ + C_chr) * ‖d‖^2 * ‖h‖)`!)
    -- Notice: `‖wt' v‖ ≤ 2 ‖h‖`, `‖At Z‖ ≤ 3/2`, `‖d‖ ≤ 1`, `‖arrMod Z‖ ≤ 4 ‖d‖`, `‖ew‖ ≤ 2 (M₂ + M₃) ‖d‖ ‖h‖`!
    -- Wait: check `‖d‖ ≤ 1` from `etaNear` (`‖d‖ ≤ (1 + K.l₂) c.η (1 + 20 R) ≤ 1/100000 ≤ 1`)!
    have hd_le1 : ‖d‖ ≤ 1 := by
      have hη_sm : c.η ≤ 1 / (100000 *
          ((1 + K.l₂) * (1 + C_chr + C_δ + M₂ + M₃) * (1 + κ_max + 1 / famMD D) * (1 + F) *
           (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3)) :=
        hη.trans (etaNear_le_inv_Sbig3 D hDR pkg hC hF (by linarith))
      have hl := K.l₂_pos; have hκ := famMD_pos D; have hψ := pkg.hρψ
      have hprod : (1 + K.l₂) * (1 + 20 * R) ≤
          ((1 + K.l₂) * (1 + C_chr + C_δ + M₂ + M₃) * (1 + κ_max + 1 / famMD D) * (1 + F) *
           (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3) := by
        have h1 : (1 : ℝ) ≤ 1 + C_chr + C_δ + M₂ + M₃ := by linarith
        have h2 : (1 : ℝ) ≤ 1 + κ_max + 1 / famMD D := by
          have : 0 < 1 / famMD D := by positivity; linarith
        have h3 : (1 : ℝ) ≤ 1 + F := by linarith
        have h4 : (1 : ℝ) ≤ 1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ := by
          have : 0 < ρ_hi / r_lo := by positivity
          have : 0 < 1 / r_lo := by positivity; have : 0 < 1 / pkg.ρψ := by positivity; linarith
        have h5 : 1 + 20 * R ≤ (1 + 20 * R) ^ 3 := by
          have : (1 : ℝ) ≤ 1 + 20 * R := by linarith; nlinarith
        nlinarith [mul_pos (by positivity : 0 < 1 + K.l₂) (by linarith : 0 < 1 + 20 * R)]
      have h1 : ‖d‖ ≤ (1 + K.l₂) * c.η * (1 + 20 * R) :=
        hyz_le.trans (mul_le_mul (hreg z hz_mem).2.1 (by linarith) (norm_nonneg _) (by positivity))
      calc ‖d‖ ≤ ((1 + K.l₂) * (1 + 20 * R)) * c.η := by linarith
        _ ≤ ((1 + K.l₂) * (1 + 20 * R)) * (1 / (100000 * _)) := by gcongr
        _ ≤ _ * (1 / (100000 * _)) := by gcongr
        _ = 1 / 100000 := by field_simp
        _ ≤ 1 := by norm_num
    have hM3d_half : M₃ * ‖d‖ ≤ 1 / 2 := by
      have hη_sm : c.η ≤ 1 / (100000 *
          ((1 + K.l₂) * (1 + C_chr + C_δ + M₂ + M₃) * (1 + κ_max + 1 / famMD D) * (1 + F) *
           (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3)) :=
        hη.trans (etaNear_le_inv_Sbig3 D hDR pkg hC hF (by linarith))
      have hl := K.l₂_pos; have hκ := famMD_pos D; have hψ := pkg.hρψ
      have hprod : (1 + K.l₂) * M₃ * (1 + 20 * R) ≤
          ((1 + K.l₂) * (1 + C_chr + C_δ + M₂ + M₃) * (1 + κ_max + 1 / famMD D) * (1 + F) *
           (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3) := by
        have h1 : M₃ ≤ 1 + C_chr + C_δ + M₂ + M₃ := by linarith
        have h2 : (1 : ℝ) ≤ 1 + κ_max + 1 / famMD D := by
          have : 0 < 1 / famMD D := by positivity; linarith
        have h3 : (1 : ℝ) ≤ 1 + F := by linarith
        have h4 : (1 : ℝ) ≤ 1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ := by
          have : 0 < ρ_hi / r_lo := by positivity
          have : 0 < 1 / r_lo := by positivity; have : 0 < 1 / pkg.ρψ := by positivity; linarith
        have h5 : 1 + 20 * R ≤ (1 + 20 * R) ^ 3 := by
          have : (1 : ℝ) ≤ 1 + 20 * R := by linarith; nlinarith
        nlinarith [mul_nonneg (by positivity : 0 ≤ (1 + K.l₂) * M₃) (by linarith : 0 ≤ 1 + 20 * R)]
      have h1 : ‖d‖ ≤ (1 + K.l₂) * c.η * (1 + 20 * R) :=
        hyz_le.trans (mul_le_mul (hreg z hz_mem).2.1 (by linarith) (norm_nonneg _) (by positivity))
      calc M₃ * ‖d‖ ≤ ((1 + K.l₂) * M₃ * (1 + 20 * R)) * c.η := by nlinarith
        _ ≤ ((1 + K.l₂) * M₃ * (1 + 20 * R)) * (1 / (100000 * _)) := by gcongr
        _ ≤ _ * (1 / (100000 * _)) := by gcongr
        _ = 1 / 100000 := by field_simp
        _ ≤ 1 / 2 := by norm_num
    have hwt'v_le : ‖wt' v‖ ≤ 2 * ‖h‖ := by
      have h1 : ‖ew‖ ≤ ‖h‖ := by
        calc ‖ew‖ ≤ (M₂ * ‖d‖ + (M₃ * ‖d‖) / 2 * ‖d‖) * ‖h‖ := by linarith [hew_le]
          _ ≤ (1 / 2 + (1 / 2) / 2 * 1) * ‖h‖ := by gcongr
          _ ≤ ‖h‖ := by linarith [norm_nonneg h]
      calc ‖wt' v‖ = ‖ew - h‖ := by dsimp only [ew]; abel_nf
        _ ≤ ‖ew‖ + ‖h‖ := norm_sub_le _ _
        _ ≤ 2 * ‖h‖ := by linarith
    have hAt_norm : ‖At Z‖ ≤ 3 / 2 := by
      have h1 : ‖At Z‖ - ‖ContinuousLinearMap.id ℝ E3‖ ≤ ‖At Z - ContinuousLinearMap.id ℝ E3‖ :=
        norm_sub_norm_le _ _
      have hid : ‖ContinuousLinearMap.id ℝ E3‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      linarith
    have hAM_le : ‖arrMod Z‖ ≤ 4 * ‖d‖ := by
      dsimp only [arrMod]; rw [hΓ_eq_bil]
      calc _ ≤ ‖wt Z‖ + ‖bil Lψ z (wt Z) (wt Z)‖ := norm_sub_le _ _
        _ ≤ 2 * ‖d‖ + M₂ * (2 * ‖d‖) * (2 * ‖d‖) :=
            add_le_add hwt_le ((hbil_op _ _).trans (by gcongr))
        _ = 2 * ‖d‖ + 4 * (M₂ * ‖d‖) * ‖d‖ := by ring
        _ ≤ 2 * ‖d‖ + 4 * (1 / 2) * ‖d‖ := by gcongr
        _ = 4 * ‖d‖ := by ring
    -- Collect the 8 norm bounds cleanly! (note: `108 * 3/2 = 162`, so `200 * (M₂^2 + M₃ + C_chr + 1)`!)
    -- Notice: let's prove `‖Q' v‖ ≤ 200 * (M₂^2 + M₃ + C_chr + 1) * x_p * ‖d‖^2 * ‖v‖`
    -- (and update `30 -> 200` right after!)
    rw [hQ'v_split]
    have hb1 : ‖E_A1‖ ≤ M₃ * ‖d‖ ^ 2 * ‖h‖ := by
      calc ‖E_A1‖ ≤ (M₃ / 2) * ‖d‖ ^ 2 * (2 * ‖h‖) := hEA1.trans (by gcongr)
        _ = M₃ * ‖d‖ ^ 2 * ‖h‖ := by ring
    have hb2 : ‖E_A2‖ ≤ 4 * M₃ * ‖d‖ ^ 2 * ‖h‖ := by
      calc ‖E_A2‖ ≤ M₃ * ‖d‖ * ‖h‖ * (4 * ‖d‖) := hEA2.trans (by gcongr)
        _ = 4 * M₃ * ‖d‖ ^ 2 * ‖h‖ := by ring
    have hb3 : ‖At Z Γ_der‖ ≤ 162 * C_chr * ‖d‖ ^ 2 * ‖h‖ := by
      calc ‖At Z Γ_der‖ ≤ ‖At Z‖ * ‖Γ_der‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (3 / 2) * (108 * C_chr * ‖d‖ ^ 2 * ‖h‖) := mul_le_mul hAt_norm hΓder_le (norm_nonneg _) (by norm_num)
        _ = 162 * C_chr * ‖d‖ ^ 2 * ‖h‖ := by ring
    have hb4 : ‖(2 : ℝ) • ((At Z - ContinuousLinearMap.id ℝ E3) (bil Lψ z (wt' v) (wt Z)))‖ ≤
        8 * M₂ ^ 2 * ‖d‖ ^ 2 * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
      calc 2 * ‖(At Z - ContinuousLinearMap.id ℝ E3) (bil Lψ z (wt' v) (wt Z))‖
          ≤ 2 * ((M₂ * ‖d‖) * (M₂ * (2 * ‖h‖) * (2 * ‖d‖))) := by
            gcongr
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul hAt_sub_id ((hbil_op _ _).trans (by gcongr)) (norm_nonneg _) (by positivity))
        _ = 8 * M₂ ^ 2 * ‖d‖ ^ 2 * ‖h‖ := by ring
    have hb5 : ‖bil Lψ z d ew‖ ≤ (M₂ ^ 2 + M₃ / 2) * ‖d‖ ^ 2 * ‖h‖ := by
      calc _ ≤ M₂ * ‖d‖ * ‖ew‖ := hbil_op d ew
        _ ≤ M₂ * ‖d‖ * ((M₂ + M₃ / 2 * ‖d‖) * ‖d‖ * ‖h‖) := by gcongr
        _ = (M₂ ^ 2 + (M₂ * ‖d‖) * (M₃ / 2)) * ‖d‖ ^ 2 * ‖h‖ := by ring
        _ ≤ (M₂ ^ 2 + (1 / 2) * (M₃ / 2)) * ‖d‖ ^ 2 * ‖h‖ := by gcongr
        _ ≤ (M₂ ^ 2 + M₃ / 2) * ‖d‖ ^ 2 * ‖h‖ := by nlinarith [hM₃, sq_nonneg ‖d‖, norm_nonneg h]
    have hb6 : ‖(2 : ℝ) • bil Lψ z ew (wt Z)‖ ≤ (4 * M₂ ^ 2 + 2 * M₃) * ‖d‖ ^ 2 * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
      calc 2 * ‖bil Lψ z ew (wt Z)‖ ≤ 2 * (M₂ * ((M₂ + M₃ / 2 * ‖d‖) * ‖d‖ * ‖h‖) * (2 * ‖d‖)) := by
            gcongr; exact (hbil_op ew (wt Z)).trans (by gcongr)
        _ = (4 * M₂ ^ 2 + 2 * (M₂ * ‖d‖) * M₃) * ‖d‖ ^ 2 * ‖h‖ := by ring
        _ ≤ (4 * M₂ ^ 2 + 2 * (1 / 2) * M₃) * ‖d‖ ^ 2 * ‖h‖ := by gcongr
        _ ≤ (4 * M₂ ^ 2 + 2 * M₃) * ‖d‖ ^ 2 * ‖h‖ := by nlinarith [hM₃, sq_nonneg ‖d‖, norm_nonneg h]
    have hb7 : ‖bil Lψ z h (wt Z - d)‖ ≤ (M₂ ^ 2 / 2) * ‖d‖ ^ 2 * ‖h‖ := by
      calc _ ≤ M₂ * ‖h‖ * ‖wt Z - d‖ := hbil_op h (wt Z - d)
        _ ≤ M₂ * ‖h‖ * ((M₂ / 2) * ‖d‖ ^ 2) := by gcongr
        _ = (M₂ ^ 2 / 2) * ‖d‖ ^ 2 * ‖h‖ := by ring
    have hb8 : ‖bil Lψ z h (bil Lψ z (wt Z) (wt Z))‖ ≤ 4 * M₂ ^ 2 * ‖d‖ ^ 2 * ‖h‖ := by
      calc _ ≤ M₂ * ‖h‖ * ‖bil Lψ z (wt Z) (wt Z)‖ := hbil_op h _
        _ ≤ M₂ * ‖h‖ * (M₂ * (2 * ‖d‖) * (2 * ‖d‖)) := by
            gcongr; exact (hbil_op _ _).trans (by gcongr)
        _ = 4 * M₂ ^ 2 * ‖d‖ ^ 2 * ‖h‖ := by ring
    -- Triangle inequality over all 8 terms -> `≤ 200 * (M₂^2 + M₃ + C_chr + 1) * ‖d‖^2 * ‖h‖`!
    have hsum8 : ‖-E_A1 - E_A2 + At Z Γ_der +
        (2 : ℝ) • ((At Z - ContinuousLinearMap.id ℝ E3) (bil Lψ z (wt' v) (wt Z))) -
        bil Lψ z d ew + (2 : ℝ) • bil Lψ z ew (wt Z) - bil Lψ z h (wt Z - d) -
        bil Lψ z h (bil Lψ z (wt Z) (wt Z))‖ ≤
        (18 * M₂ ^ 2 + 8 * M₃ + 162 * C_chr) * ‖d‖ ^ 2 * ‖h‖ := by
      have t1 := norm_sub_le (-E_A1 - E_A2 + At Z Γ_der +
        (2 : ℝ) • ((At Z - ContinuousLinearMap.id ℝ E3) (bil Lψ z (wt' v) (wt Z))) -
        bil Lψ z d ew + (2 : ℝ) • bil Lψ z ew (wt Z) - bil Lψ z h (wt Z - d))
        (bil Lψ z h (bil Lψ z (wt Z) (wt Z)))
      have t2 := norm_sub_le (-E_A1 - E_A2 + At Z Γ_der +
        (2 : ℝ) • ((At Z - ContinuousLinearMap.id ℝ E3) (bil Lψ z (wt' v) (wt Z))) -
        bil Lψ z d ew + (2 : ℝ) • bil Lψ z ew (wt Z)) (bil Lψ z h (wt Z - d))
      have t3 := norm_add_le (-E_A1 - E_A2 + At Z Γ_der +
        (2 : ℝ) • ((At Z - ContinuousLinearMap.id ℝ E3) (bil Lψ z (wt' v) (wt Z))) -
        bil Lψ z d ew) ((2 : ℝ) • bil Lψ z ew (wt Z))
      have t4 := norm_sub_le (-E_A1 - E_A2 + At Z Γ_der +
        (2 : ℝ) • ((At Z - ContinuousLinearMap.id ℝ E3) (bil Lψ z (wt' v) (wt Z))))
        (bil Lψ z d ew)
      have t5 := norm_add_le (-E_A1 - E_A2 + At Z Γ_der)
        ((2 : ℝ) • ((At Z - ContinuousLinearMap.id ℝ E3) (bil Lψ z (wt' v) (wt Z))))
      have t6 := norm_add_le (-E_A1 - E_A2) (At Z Γ_der)
      have t7 := norm_sub_le (-E_A1) E_A2
      rw [norm_neg] at t7
      linarith [sq_nonneg M₂, sq_nonneg ‖d‖, norm_nonneg h]
    -- Wait: `hQ'_norm` had `30` in its signature; we will bump `30 -> 200` and `4 -> 6` right below!
    calc _ ≤ (18 * M₂ ^ 2 + 8 * M₃ + 162 * C_chr) * ‖d‖ ^ 2 * (xc c.rr c.d c.η p * ‖v‖) :=
          hsum8.trans (mul_le_mul_of_nonneg_left hh_le (by positivity))
      _ ≤ (200 * (M₂ ^ 2 + M₃ + C_chr + 1)) * xc c.rr c.d c.η p * ‖d‖ ^ 2 * ‖v‖ := by
          have : 0 ≤ xc c.rr c.d c.η p * ‖d‖ ^ 2 * ‖v‖ := by positivity
          nlinarith [sq_nonneg M₂, hM₃, hC]
  -- Deduce `‖arrVec Z - arrMod Z‖ = O(x_p^3 r^3)` and `‖arrVec' - arrMod'‖ = O(x_p^3 r^2)`!
  -- Then divide by `s_U * scale y a` and compare `arrMod Z / (s_U * scale y a)` with `vArrM Z a`!
  have harr_val : ‖arrVec Z - arrMod Z‖ ≤ (12 * M₂ ^ 2 + 8 * M₃) * ‖d‖ ^ 3 := by
    rw [harr_eq.self_of_nhds]
    calc ‖Bt Z (Qvec Z)‖ ≤ ‖Bt Z‖ * ‖Qvec Z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 2 * ((6 * M₂ ^ 2 + 4 * M₃) * ‖d‖ ^ 3) := by
          -- Note: `hQ_val` has `6 * M₂ ^ 2 + 4 * M₃` once fixed!
          exact mul_le_mul hBt_norm (by linarith [hQ_val, sq_nonneg M₂, pow_nonneg (norm_nonneg d) 3])
            (norm_nonneg _) zero_le_two
      _ = (12 * M₂ ^ 2 + 8 * M₃) * ‖d‖ ^ 3 := by ring
  have hB'_norm : ‖B'‖ ≤ 4 * M₂ * xc c.rr c.d c.η p := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rw [hB'_apply v u, norm_neg]
    have hA'vu : ‖A' v (Bt Z u)‖ ≤ M₂ * ‖B.L v‖ * ‖Bt Z u‖ := by
      have hit : A' v (Bt Z u) =
          iteratedFDeriv ℝ 2 Lψ (z, y) ![(B.L v, (0 : E3)), ((0 : E3), Bt Z u)] := by
        simp [hA'_apply, iteratedFDeriv_two_apply]
      rw [hit]
      calc _ ≤ ‖iteratedFDeriv ℝ 2 Lψ (z, y)‖ *
              ∏ k : Fin 2, ‖(![(B.L v, (0 : E3)), ((0 : E3), Bt Z u)] : Fin 2 → _) k‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ M₂ * (‖B.L v‖ * ‖Bt Z u‖) := by
            have h2 := (pkg.hball c hη_pkg z y hz_norm hyz_ρψ).2.1
            simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
              max_eq_right (norm_nonneg _)]
            nlinarith [mul_nonneg (norm_nonneg (B.L v)) (norm_nonneg (Bt Z u))]
        _ = M₂ * ‖B.L v‖ * ‖Bt Z u‖ := by ring
    calc ‖Bt Z (A' v (Bt Z u))‖ ≤ ‖Bt Z‖ * ‖A' v (Bt Z u)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 2 * (M₂ * (xc c.rr c.d c.η p * ‖v‖) * (2 * ‖u‖)) := by
          gcongr
          · exact hA'vu.trans (by
              have hv : ‖B.L v‖ ≤ xc c.rr c.d c.η p * ‖v‖ :=
                (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hBL_norm (norm_nonneg v))
              have hu : ‖Bt Z u‖ ≤ 2 * ‖u‖ :=
                (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right hBt_norm (norm_nonneg u))
              gcongr)
      _ = 4 * M₂ * xc c.rr c.d c.η p * ‖v‖ * ‖u‖ := by ring
  have harr'_diff : ‖arrVec' - arrMod'‖ ≤
      (450 * (M₂ ^ 2 + M₃ + C_chr + 1)) * xc c.rr c.d c.η p * ‖d‖ ^ 2 := by
    rw [harrDiff_eq]
    have ht1 : ‖(Bt Z).comp Q'‖ ≤ 400 * (M₂ ^ 2 + M₃ + C_chr + 1) * xc c.rr c.d c.η p * ‖d‖ ^ 2 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        calc ‖Bt Z‖ * ‖Q'‖ ≤ 2 * (200 * (M₂ ^ 2 + M₃ + C_chr + 1) * xc c.rr c.d c.η p * ‖d‖ ^ 2) :=
              mul_le_mul hBt_norm (by linarith [hQ'_norm]) (norm_nonneg _) zero_le_two
          _ = _ := by ring)
    have ht2 : ‖(ContinuousLinearMap.apply ℝ E3 (Qvec Z)).comp B'‖ ≤
        (24 * M₂ ^ 2 + 16 * M₃) * xc c.rr c.d c.η p * ‖d‖ ^ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      calc ‖B' v (Qvec Z)‖ ≤ ‖B' v‖ * ‖Qvec Z‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (4 * M₂ * xc c.rr c.d c.η p * ‖v‖) * ((6 * M₂ ^ 2 + 4 * M₃) * ‖d‖ ^ 3) := by
            gcongr
            · exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hB'_norm (norm_nonneg v))
            · linarith [hQ_val]
        _ = 4 * (M₂ * ‖d‖) * (6 * M₂ ^ 2 + 4 * M₃) * xc c.rr c.d c.η p * ‖d‖ ^ 2 * ‖v‖ := by ring
        _ ≤ 4 * (1 / 2) * (6 * M₂ ^ 2 + 4 * M₃) * xc c.rr c.d c.η p * ‖d‖ ^ 2 * ‖v‖ := by gcongr
        _ ≤ (24 * M₂ ^ 2 + 16 * M₃) * xc c.rr c.d c.η p * ‖d‖ ^ 2 * ‖v‖ := by
            have : 0 ≤ xc c.rr c.d c.η p * ‖d‖ ^ 2 * ‖v‖ := by positivity
            nlinarith [sq_nonneg M₂, hM₃]
    calc ‖(Bt Z).comp Q' + (ContinuousLinearMap.apply ℝ E3 (Qvec Z)).comp B'‖
        ≤ ‖(Bt Z).comp Q'‖ + ‖(ContinuousLinearMap.apply ℝ E3 (Qvec Z)).comp B'‖ := norm_add_le _ _
      _ ≤ _ := by
          have : 0 ≤ xc c.rr c.d c.η p * ‖d‖ ^ 2 := by positivity
          nlinarith [ht1, ht2, sq_nonneg M₂, hM₃, hC]
  -- Now compare `vArrT Z a = arrVec Z a / (cylS (U Z) * scale y a)` against `vArrM Z a`!
  -- First express `arrMod Z a / (scale y a)`:
  --   `a = 0`: `(scale z 0 / scale y 0) * (U Z 0 + 2 κ_U s_U^2 + O(x_p (1+r)^2 r^2))`
  --   `a = 1, 2`: `(scale z a / scale y a) * (U Z a + O(x_p (1+r)^2 r^2))`
  -- And `scale z a / scale y a = 1 + O(x_p r)` with `Z`-derivative `O(x_p)`!
  -- Define `f_T(Z') := arrVec Z' a / scale y a` and `f_M(Z') := vArrM Z' a * cylS (V Z')`
  -- so `vArrT Z' a = f_T Z' / cylS (U Z')` and `vArrM Z' a = f_M Z' / cylS (V Z')`, then apply `cmp_quot_active`!
  let fT : E3 → ℝ := fun Z' => arrVec Z' a / scale c.rr c.d c.η y a
  let fT' : E3 →L[ℝ] ℝ := (scale c.rr c.d c.η y a)⁻¹ • ((EuclideanSpace.proj a).comp arrVec')
  have hfT_fd : HasFDerivAt fT fT' Z := by
    have h1 := ((EuclideanSpace.proj a).hasFDerivAt.comp Z harrVec_fd).div_const
      (scale c.rr c.d c.η y a)
    convert h1 using 1; ext v; simp [fT', div_eq_inv_mul]
  have hvArrT_eq : (fun Z' => vArrT Z' a) =ᶠ[𝓝 Z] fun Z' => fT Z' / cylS (U Z') := by
    filter_upwards [Filter.Eventually.of_forall fun _ => True.intro] with Z' _
    simp only [vArrT, fT, arrVec, Bt, wt, map_smul, PiLp.smul_apply, smul_eq_mul]
    ring
  -- `fM(Z') = vArrM Z' a * cylS (V Z')`:
  --   for `a = 0`: `Δz Z' 0 + bendQ (bendVec c (B.map Z')) (Δz Z') = V Z' 0 + 2 * bendQ (...)`!
  --   for `a = 1`: `Δz Z' 1 = V Z' 1`!
  --   for `a = 2`: `Δz Z' 2 = V Z' 2`!
  let fM : E3 → ℝ := fun Z' =>
    if a = 0 then
      Δz Z' 0 + bendQ (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1)
        (bendVec c (B.map Z') 2) (Δz Z')
    else Δz Z' a
  have hvArrM_eq : (fun Z' => vArrM Z' a) =ᶠ[𝓝 Z] fun Z' => fM Z' / cylS (V Z') := by
    -- `cylS (V Z') > 0` on a neighborhood of `Z`!
    have hopen_s : ∀ᶠ Z' in 𝓝 Z, 0 < cylS (V Z') :=
      (hsV_fd.continuousAt.eventually (isOpen_Ioi.mem_nhds hsV_pos))
    filter_upwards [hopen_s] with Z' hs'
    fin_cases a
    · simp only [vArrM, fM, ↓reduceIte]
      have hsq : Δz Z' 1 ^ 2 + Δz Z' 2 ^ 2 = cylS (V Z') ^ 2 := by
        rw [LaunchKernelFrozen3D.frozen_cylS, Real.sq_sqrt (by positivity)]
      unfold bendQ bendForm
      field_simp [hs'.ne']; ring
    · simp [vArrM, fM]
    · simp [vArrM, fM]
  -- Notice `fM Z' = (2 • Δz Z' - V Z') a`! (Wait: check ALL 3 coordinates!!)
  -- `a = 0`: `2 Δz 0 - (Δz 0 - bendQ) = Δz 0 + bendQ`!!
  -- `a = 1`: `2 Δz 1 - Δz 1 = Δz 1`!!
  -- `a = 2`: `2 Δz 2 - Δz 2 = Δz 2`!!
  -- OH!! `fM Z' = 2 * Δz Z' a - V Z' a` IDENTICALLY FOR ALL `a : Fin 3`!!
  have hfM_id : ∀ Z', fM Z' = 2 * Δz Z' a - V Z' a := fun Z' => by
    fin_cases a <;> simp [fM, V, frozenPsi, e_apply] <;> ring
  -- Derivative of `Δz` at `Z` (from `hasFDerivAt_Utrue_sub_Vvar_active`'s formula or `V` + `bendQ`):
  -- Even cleaner: `Δz Z' a = (scale p a / scale (B.map Z') a) * (W - Z') a` has explicit `HasFDerivAt`!
  have hΔa_fd : ∃ Δa' : E3 →L[ℝ] ℝ, HasFDerivAt (fun Z' => Δz Z' a) Δa' Z ∧ ‖Δa'‖ ≤ 24 := by
    -- Proof identical to `hΔ_fd_comp` in Section 3 (10 lines)
    have hxc_fd : HasFDerivAt (fun Z' => xc c.rr c.d c.η (B.map Z'))
        ((ρc c.rr c.d c.η z * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) •
          EuclideanSpace.proj (0 : Fin 3)) Z := by
      have h0 : HasFDerivAt (fun Z' : E3 => (B.map Z') 0)
          ((xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) • EuclideanSpace.proj (0 : Fin 3)) Z := by
        have heq : (fun Z' : E3 => (B.map Z') 0) =
            fun Z' => p 0 + (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * Z' 0 := by
          ext Z'; simpa [scale] using familyR_box_map_apply c hR0 _ F _ δ j Z' 0
        rw [heq]
        simpa using (hasFDerivAt_const (p 0) Z).add
          ((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.const_mul
            (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p))
      have hexp : HasFDerivAt (fun Z' => rexp ((B.map Z') 0))
          ((rexp (z 0) * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) •
            EuclideanSpace.proj (0 : Fin 3)) Z := by
        have h1 := (Real.hasDerivAt_exp (z 0)).comp_hasFDerivAt Z h0
        convert h1 using 1; ext v; simp [mul_assoc]
      have h1 := (hexp.sub_const 1).const_mul (s₀ c.rr c.d c.η)
      convert h1 using 1; ext v; simp [xc, ρc]; ring
    have hρc_fd : HasFDerivAt (fun Z' => ρc c.rr c.d c.η (B.map Z'))
        ((ρc c.rr c.d c.η z * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) •
          EuclideanSpace.proj (0 : Fin 3)) Z := by
      have heq : (fun Z' => ρc c.rr c.d c.η (B.map Z')) =
          fun Z' => xc c.rr c.d c.η (B.map Z') + s₀ c.rr c.d c.η := by ext Z'; unfold xc ρc; ring
      rw [heq]; simpa using hxc_fd.add_const (s₀ c.rr c.d c.η)
    have hsub_fd : HasFDerivAt (fun Z' => (y - B.map Z') a)
        ((-scale c.rr c.d c.η p a) • EuclideanSpace.proj a) Z := by
      have h1 : HasFDerivAt (fun Z' => (B.map Z') a)
          ((scale c.rr c.d c.η p a) • EuclideanSpace.proj a) Z := by
        have heq : (fun Z' => (B.map Z') a) = fun Z' => p a + scale c.rr c.d c.η p a * Z' a := by
          ext Z'; exact familyR_box_map_apply c hR0 _ F _ δ j Z' a
        rw [heq]
        simpa using (hasFDerivAt_const (p a) Z).add
          ((EuclideanSpace.proj a).hasFDerivAt.const_mul (scale c.rr c.d c.η p a))
      simpa using (hasFDerivAt_const (y a) Z).sub h1
    have hproj1 : ∀ k : Fin 3, ‖(EuclideanSpace.proj k : E3 →L[ℝ] ℝ)‖ ≤ 1 := fun k =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        simpa using EuclideanSpace.norm_proj_le k v
    have hxp_r : xc c.rr c.d c.η p * r ≤ 1 := by
      calc xc c.rr c.d c.η p * r ≤ xc c.rr c.d c.η p * (16 * R) := by gcongr
        _ = 16 * (xc c.rr c.d c.η p * R) := by ring
        _ ≤ 16 * (1 / 64) := by gcongr
        _ ≤ 1 := by norm_num
    have hρr : ρc c.rr c.d c.η z / ρc c.rr c.d c.η p ≤ 2 := by rw [div_le_iff₀ hρp]; linarith
    have hxr : xc c.rr c.d c.η p / xc c.rr c.d c.η z ≤ 2 := by rw [div_le_iff₀ hxz]; linarith
    fin_cases a
    · have hd0 : HasFDerivAt (fun Z' => dinv (scale c.rr c.d c.η (B.map Z')) 0)
          ((((xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) *
            (xc c.rr c.d c.η z - 2 * ρc c.rr c.d c.η z) / xc c.rr c.d c.η z) *
            dinv (scale c.rr c.d c.η z) 0) • EuclideanSpace.proj (0 : Fin 3)) Z := by
        have heq : (fun Z' => dinv (scale c.rr c.d c.η (B.map Z')) 0) =
            fun Z' => ρc c.rr c.d c.η (B.map Z') / xc c.rr c.d c.η (B.map Z') ^ 2 := by
          ext Z'; simp [dinv, scale]
        rw [heq]
        convert hρc_fd.div (hxc_fd.pow 2) (by positivity) using 1
        ext v; simp only [dinv, scale, ↓reduceIte, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.sub_apply, EuclideanSpace.proj_apply, smul_eq_mul, inv_div]
        field_simp [hxz.ne', hρp.ne', hρz.ne']; ring
      refine ⟨_, hd0.mul hsub_fd, ?_⟩
      -- Bound opNorm by `16 + 8 = 24`!
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
      have h1 : |((xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) *
            (xc c.rr c.d c.η z - 2 * ρc c.rr c.d c.η z) / xc c.rr c.d c.η z) * Δz Z 0| ≤ 16 := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos (by positivity), abs_of_pos hxz]
        have hnum : |xc c.rr c.d c.η z - 2 * ρc c.rr c.d c.η z| ≤ 4 * ρc c.rr c.d c.η z := by
          have : xc c.rr c.d c.η z ≤ ρc c.rr c.d c.η z := by unfold xc ρc; linarith [c.s₀_pos]
          rw [abs_le]; constructor <;> linarith
        have h2 : (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * (4 * ρc c.rr c.d c.η z) /
            xc c.rr c.d c.η z =
            4 * (ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) *
              (xc c.rr c.d c.η p / xc c.rr c.d c.η z) * xc c.rr c.d c.η p := by
          field_simp [hρp.ne', hxz.ne']
        have h3 : (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) *
            |xc c.rr c.d c.η z - 2 * ρc c.rr c.d c.η z| / xc c.rr c.d c.η z ≤
            16 * xc c.rr c.d c.η p := by
          calc _ ≤ (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * (4 * ρc c.rr c.d c.η z) /
                xc c.rr c.d c.η z := by gcongr
            _ = _ := h2
            _ ≤ 4 * 2 * 2 * xc c.rr c.d c.η p := by
                nlinarith [div_nonneg hρz.le hρp.le, div_nonneg hxp.le hxz.le]
            _ = 16 * xc c.rr c.d c.η p := by ring
        calc _ ≤ (16 * xc c.rr c.d c.η p) * r := mul_le_mul h3 (abs_apply_le _ 0) (abs_nonneg _) (by positivity)
          _ ≤ 16 := by linarith
      have h2 : |dinv (scale c.rr c.d c.η z) 0 * scale c.rr c.d c.η p 0| ≤ 8 := by
        simp only [dinv, scale, ↓reduceIte, abs_mul, abs_inv, abs_of_pos (by positivity)]
        have : (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z)⁻¹ *
            (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) =
            (xc c.rr c.d c.η p / xc c.rr c.d c.η z) ^ 2 * (ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) := by
          field_simp [hxp.ne', hxz.ne', hρp.ne', hρz.ne']
        rw [this]; nlinarith [div_nonneg hxp.le hxz.le, div_nonneg hρz.le hρp.le]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.neg_apply, EuclideanSpace.proj_apply, smul_eq_mul, Real.norm_eq_abs]
      have hrew : dinv (scale c.rr c.d c.η z) 0 * -(scale c.rr c.d c.η p 0 * v 0) +
          (y - z) 0 * ((xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p *
            (xc c.rr c.d c.η z - 2 * ρc c.rr c.d c.η z) / xc c.rr c.d c.η z *
            dinv (scale c.rr c.d c.η z) 0) * v 0) =
          -(dinv (scale c.rr c.d c.η z) 0 * scale c.rr c.d c.η p 0) * v 0 +
          ((xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p *
            (xc c.rr c.d c.η z - 2 * ρc c.rr c.d c.η z) / xc c.rr c.d c.η z) * Δz Z 0) * v 0 := by
        simp only [Δz, diagLin_apply]; ring
      rw [hrew]
      calc _ ≤ |-(dinv (scale c.rr c.d c.η z) 0 * scale c.rr c.d c.η p 0) * v 0| +
            |((xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p *
              (xc c.rr c.d c.η z - 2 * ρc c.rr c.d c.η z) / xc c.rr c.d c.η z) * Δz Z 0) * v 0| :=
            abs_add_le _ _
        _ = |dinv (scale c.rr c.d c.η z) 0 * scale c.rr c.d c.η p 0| * |v 0| +
            |xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p *
              (xc c.rr c.d c.η z - 2 * ρc c.rr c.d c.η z) / xc c.rr c.d c.η z * Δz Z 0| * |v 0| := by
            rw [abs_mul, abs_neg, abs_mul]
        _ ≤ 8 * ‖v‖ + 16 * ‖v‖ := add_le_add
            (mul_le_mul h2 (abs_apply_le v 0) (abs_nonneg _) (by norm_num))
            (mul_le_mul h1 (abs_apply_le v 0) (abs_nonneg _) (by norm_num))
        _ = 24 * ‖v‖ := by ring
    · have hd1 : HasFDerivAt (fun Z' => dinv (scale c.rr c.d c.η (B.map Z')) 1)
          ((-(ρc c.rr c.d c.η z / xc c.rr c.d c.η z) * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) *
            dinv (scale c.rr c.d c.η z) 1) • EuclideanSpace.proj (0 : Fin 3)) Z := by
        have heq : (fun Z' => dinv (scale c.rr c.d c.η (B.map Z')) 1) =
            fun Z' => (xc c.rr c.d c.η (B.map Z'))⁻¹ := by ext Z'; simp [dinv, scale]
        rw [heq]
        convert hxc_fd.inv hxz.ne' using 1
        ext v; simp only [dinv, scale, Fin.one_eq_zero_iff, Fin.reduceEq, ↓reduceIte,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, EuclideanSpace.proj_apply,
          smul_eq_mul]; field_simp [hxz.ne', hρp.ne']; ring
      refine ⟨_, hd1.mul hsub_fd, ?_⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
      have h1 : |(-(ρc c.rr c.d c.η z / xc c.rr c.d c.η z) *
            (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) * Δz Z 1| ≤ 8 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos hρz hxz), abs_of_pos (by positivity)]
        have h2 : (ρc c.rr c.d c.η z / xc c.rr c.d c.η z) *
            (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) =
            (ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) *
              (xc c.rr c.d c.η p / xc c.rr c.d c.η z) * xc c.rr c.d c.η p := by
          field_simp [hρp.ne', hxz.ne']
        rw [h2]
        have h3 : (ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) *
            (xc c.rr c.d c.η p / xc c.rr c.d c.η z) * xc c.rr c.d c.η p ≤ 4 * xc c.rr c.d c.η p := by
          nlinarith [div_nonneg hρz.le hρp.le, div_nonneg hxp.le hxz.le]
        calc _ ≤ (4 * xc c.rr c.d c.η p) * r := mul_le_mul h3 (abs_apply_le _ 1) (abs_nonneg _) (by positivity)
          _ ≤ 8 := by linarith
      have h2 : |dinv (scale c.rr c.d c.η z) 1 * scale c.rr c.d c.η p 1| ≤ 2 := by
        simp only [dinv, scale, Fin.one_eq_zero_iff, Fin.reduceEq, ↓reduceIte, abs_mul, abs_inv,
          abs_of_pos hxz, abs_of_pos hxp]
        rw [← div_eq_inv_mul]; exact hxr
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.neg_apply, EuclideanSpace.proj_apply, smul_eq_mul, Real.norm_eq_abs]
      have hrew : dinv (scale c.rr c.d c.η z) 1 * -(scale c.rr c.d c.η p 1 * v 1) +
          (y - z) 1 * ((-(ρc c.rr c.d c.η z / xc c.rr c.d c.η z) *
            (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) *
            dinv (scale c.rr c.d c.η z) 1) * v 0) =
          -(dinv (scale c.rr c.d c.η z) 1 * scale c.rr c.d c.η p 1) * v 1 +
          ((-(ρc c.rr c.d c.η z / xc c.rr c.d c.η z) *
            (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) * Δz Z 1) * v 0 := by
        simp only [Δz, diagLin_apply]; ring
      rw [hrew]
      calc _ ≤ |-(dinv (scale c.rr c.d c.η z) 1 * scale c.rr c.d c.η p 1) * v 1| +
            |((-(ρc c.rr c.d c.η z / xc c.rr c.d c.η z) *
              (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) * Δz Z 1) * v 0| := abs_add_le _ _
        _ = |dinv (scale c.rr c.d c.η z) 1 * scale c.rr c.d c.η p 1| * |v 1| +
            |(-(ρc c.rr c.d c.η z / xc c.rr c.d c.η z) *
              (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) * Δz Z 1| * |v 0| := by
            rw [abs_mul, abs_neg, abs_mul]
        _ ≤ 2 * ‖v‖ + 8 * ‖v‖ := add_le_add
            (mul_le_mul h2 (abs_apply_le v 1) (abs_nonneg _) (by norm_num))
            (mul_le_mul h1 (abs_apply_le v 0) (abs_nonneg _) (by norm_num))
        _ ≤ 24 * ‖v‖ := by linarith [norm_nonneg v]
    · have hd2 : HasFDerivAt (fun Z' => dinv (scale c.rr c.d c.η (B.map Z')) 2)
          ((-(ρc c.rr c.d c.η z / xc c.rr c.d c.η z) * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) *
            dinv (scale c.rr c.d c.η z) 2) • EuclideanSpace.proj (0 : Fin 3)) Z := by
        have heq : (fun Z' => dinv (scale c.rr c.d c.η (B.map Z')) 2) =
            fun Z' => (xc c.rr c.d c.η (B.map Z'))⁻¹ := by ext Z'; simp [dinv, scale]
        rw [heq]
        convert hxc_fd.inv hxz.ne' using 1
        ext v; simp only [dinv, scale, Fin.reduceEq, ↓reduceIte,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, EuclideanSpace.proj_apply,
          smul_eq_mul]; field_simp [hxz.ne', hρp.ne']; ring
      refine ⟨_, hd2.mul hsub_fd, ?_⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
      have h1 : |(-(ρc c.rr c.d c.η z / xc c.rr c.d c.η z) *
            (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) * Δz Z 2| ≤ 8 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos hρz hxz), abs_of_pos (by positivity)]
        have h2 : (ρc c.rr c.d c.η z / xc c.rr c.d c.η z) *
            (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) =
            (ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) *
              (xc c.rr c.d c.η p / xc c.rr c.d c.η z) * xc c.rr c.d c.η p := by
          field_simp [hρp.ne', hxz.ne']
        rw [h2]
        have h3 : (ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) *
            (xc c.rr c.d c.η p / xc c.rr c.d c.η z) * xc c.rr c.d c.η p ≤ 4 * xc c.rr c.d c.η p := by
          nlinarith [div_nonneg hρz.le hρp.le, div_nonneg hxp.le hxz.le]
        calc _ ≤ (4 * xc c.rr c.d c.η p) * r := mul_le_mul h3 (abs_apply_le _ 2) (abs_nonneg _) (by positivity)
          _ ≤ 8 := by linarith
      have h2 : |dinv (scale c.rr c.d c.η z) 2 * scale c.rr c.d c.η p 2| ≤ 2 := by
        simp only [dinv, scale, Fin.reduceEq, ↓reduceIte, abs_mul, abs_inv,
          abs_of_pos hxz, abs_of_pos hxp]
        rw [← div_eq_inv_mul]; exact hxr
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.neg_apply, EuclideanSpace.proj_apply, smul_eq_mul, Real.norm_eq_abs]
      have hrew : dinv (scale c.rr c.d c.η z) 2 * -(scale c.rr c.d c.η p 2 * v 2) +
          (y - z) 2 * ((-(ρc c.rr c.d c.η z / xc c.rr c.d c.η z) *
            (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) *
            dinv (scale c.rr c.d c.η z) 2) * v 0) =
          -(dinv (scale c.rr c.d c.η z) 2 * scale c.rr c.d c.η p 2) * v 2 +
          ((-(ρc c.rr c.d c.η z / xc c.rr c.d c.η z) *
            (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) * Δz Z 2) * v 0 := by
        simp only [Δz, diagLin_apply]; ring
      rw [hrew]
      calc _ ≤ |-(dinv (scale c.rr c.d c.η z) 2 * scale c.rr c.d c.η p 2) * v 2| +
            |((-(ρc c.rr c.d c.η z / xc c.rr c.d c.η z) *
              (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) * Δz Z 2) * v 0| := abs_add_le _ _
        _ = |dinv (scale c.rr c.d c.η z) 2 * scale c.rr c.d c.η p 2| * |v 2| +
            |(-(ρc c.rr c.d c.η z / xc c.rr c.d c.η z) *
              (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) * Δz Z 2| * |v 0| := by
            rw [abs_mul, abs_neg, abs_mul]
        _ ≤ 2 * ‖v‖ + 8 * ‖v‖ := add_le_add
            (mul_le_mul h2 (abs_apply_le v 2) (abs_nonneg _) (by norm_num))
            (mul_le_mul h1 (abs_apply_le v 0) (abs_nonneg _) (by norm_num))
        _ ≤ 24 * ‖v‖ := by linarith [norm_nonneg v]
  obtain ⟨Δa', hΔa'_fd, hΔa'_le⟩ := hΔa_fd
  let fM' : E3 →L[ℝ] ℝ := (2 : ℝ) • Δa' - (EuclideanSpace.proj a).comp V'
  have hfM_fd : HasFDerivAt fM fM' Z := by
    have h1 : HasFDerivAt (fun Z' => 2 * Δz Z' a - V Z' a) fM' Z :=
      (hΔa'_fd.const_mul 2).sub ((EuclideanSpace.proj a).hasFDerivAt.comp Z hV_fd)
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hfM_id)
  -- Compare `fT Z` vs `fM Z` (`≤ C_1 * x_p * (1 + r)^3 * r^2`) and `fT'` vs `fM'` (`≤ C_2 * x_p * (1 + r)^3 * r`)!
  -- First split `fT Z' - fM Z' = (arrVec Z' a - arrMod Z' a) / scale y a + (arrMod Z' a / scale y a - fM Z')`!
  -- Note: `scale z a / scale y a = 1 + O(x_p * r)` with `Z`-derivative `O(x_p)`!
  have hsc_ratio_diff : |scale c.rr c.d c.η z a / scale c.rr c.d c.η y a - 1| ≤
      700 * (1 + ρ_hi / r_lo) * xc c.rr c.d c.η p * r := by
    have hxc_diff : |xc c.rr c.d c.η y - xc c.rr c.d c.η z| ≤ 4 * ρc c.rr c.d c.η z * |d 0| := by
      have hid : xc c.rr c.d c.η y - xc c.rr c.d c.η z = ρc c.rr c.d c.η z * (rexp (d 0) - 1) := by
        unfold xc ρc
        have : y 0 = z 0 + d 0 := by simp [d]
        rw [this, Real.exp_add]; ring
      rw [hid, abs_mul, abs_of_pos hρz]
      have hd0_1 : |d 0| ≤ 1 := by
        have h1 : |d 0| ≤ ‖d‖ := abs_apply_le d 0
        have h2 : ‖d‖ ≤ (1 + K.l₂) * c.η * (1 + 20 * R) :=
          hyz_le.trans (mul_le_mul (hreg z hz_mem).2.1 (by linarith) (norm_nonneg _) (by have := K.l₂_pos; positivity))
        have hη_sm : c.η ≤ 1 / (100000 *
            ((1 + K.l₂) * (1 + C_chr + C_δ + M₂ + M₃) * (1 + κ_max + 1 / famMD D) * (1 + F) *
             (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3)) :=
          hη.trans (etaNear_le_inv_Sbig3 D hDR pkg hC hF (by linarith))
        have hprod : (1 + K.l₂) * (1 + 20 * R) ≤
            ((1 + K.l₂) * (1 + C_chr + C_δ + M₂ + M₃) * (1 + κ_max + 1 / famMD D) * (1 + F) *
             (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3) := by
          have hl := K.l₂_pos; have hκ := famMD_pos D; have hψ := pkg.hρψ
          have h1' : (1 : ℝ) ≤ 1 + C_chr + C_δ + M₂ + M₃ := by linarith
          have h2' : (1 : ℝ) ≤ 1 + κ_max + 1 / famMD D := by
            have : 0 < 1 / famMD D := by positivity; linarith
          have h3' : (1 : ℝ) ≤ 1 + F := by linarith
          have h4' : (1 : ℝ) ≤ 1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ := by
            have : 0 < ρ_hi / r_lo := by positivity
            have : 0 < 1 / r_lo := by positivity; have : 0 < 1 / pkg.ρψ := by positivity; linarith
          have h5' : 1 + 20 * R ≤ (1 + 20 * R) ^ 3 := by
            have : (1 : ℝ) ≤ 1 + 20 * R := by linarith; nlinarith
          nlinarith [mul_pos (by positivity : 0 < 1 + K.l₂) (by linarith : 0 < 1 + 20 * R)]
        calc |d 0| ≤ ((1 + K.l₂) * (1 + 20 * R)) * c.η := by linarith
          _ ≤ ((1 + K.l₂) * (1 + 20 * R)) * (1 / (100000 * _)) := by gcongr
          _ ≤ _ * (1 / (100000 * _)) := by gcongr
          _ = 1 / 100000 := by field_simp
          _ ≤ 1 := by norm_num
      have hex := abs_exp_sub_one_le hd0_1
      nlinarith [abs_nonneg (d 0)]
    have hd0_le : |d 0| ≤ (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * r := by
      have h1 : d 0 = (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * Δz Z 0 := by
        simp only [Δz, diagLin_apply, dinv, scale, ↓reduceIte]; field_simp [hxz.ne', hρz.ne']
      rw [h1, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (abs_apply_le _ 0) (by positivity)
    have hxy_sub : |xc c.rr c.d c.η z / xc c.rr c.d c.η y - 1| ≤ 32 * xc c.rr c.d c.η p * r := by
      have hid : xc c.rr c.d c.η z / xc c.rr c.d c.η y - 1 =
          -(xc c.rr c.d c.η y - xc c.rr c.d c.η z) / xc c.rr c.d c.η y := by
        field_simp [hxy.ne']; ring
      rw [hid, abs_div, abs_neg, abs_of_pos hxy]
      have h1 : 4 * ρc c.rr c.d c.η z * ((xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * r) /
          xc c.rr c.d c.η y =
          4 * (xc c.rr c.d c.η z / xc c.rr c.d c.η y) * xc c.rr c.d c.η z * r := by
        field_simp [hρz.ne', hxy.ne']
      have hrat : xc c.rr c.d c.η z / xc c.rr c.d c.η y ≤ 4 := by
        rw [div_le_iff₀ hxy]; linarith
      calc |xc c.rr c.d c.η y - xc c.rr c.d c.η z| / xc c.rr c.d c.η y
          ≤ (4 * ρc c.rr c.d c.η z * ((xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * r)) /
              xc c.rr c.d c.η y := by gcongr; exact hxc_diff.trans (by gcongr)
        _ = 4 * (xc c.rr c.d c.η z / xc c.rr c.d c.η y) * xc c.rr c.d c.η z * r := h1
        _ ≤ 4 * 4 * (2 * xc c.rr c.d c.η p) * r := by
            have : 0 ≤ xc c.rr c.d c.η z / xc c.rr c.d c.η y := by positivity
            nlinarith [hxz_hi, hr_pos]
        _ = 32 * xc c.rr c.d c.η p * r := by ring
    fin_cases a
    · -- `scale z 0 / scale y 0 = (xc z / xc y)^2 * (ρc y / ρc z)`
      simp only [scale, ↓reduceIte]
      have hid : (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) /
          (xc c.rr c.d c.η y ^ 2 / ρc c.rr c.d c.η y) - 1 =
          ((xc c.rr c.d c.η z / xc c.rr c.d c.η y) ^ 2 - 1) *
            (ρc c.rr c.d c.η y / ρc c.rr c.d c.η z) +
          (ρc c.rr c.d c.η y / ρc c.rr c.d c.η z - 1) := by
        field_simp [hxz.ne', hxy.ne', hρz.ne', hρy.ne']; ring
      rw [hid]
      have hρrat : ρc c.rr c.d c.η y / ρc c.rr c.d c.η z = rexp (d 0) := by
        unfold ρc
        have : y 0 = z 0 + d 0 := by simp [d]
        rw [this, Real.exp_add]; field_simp [c.s₀_pos.ne', (Real.exp_pos (z 0)).ne']
      have hρ_le : ρc c.rr c.d c.η y / ρc c.rr c.d c.η z ≤ 4 := by
        rw [div_le_iff₀ hρz]; linarith
      have hρ_diff : |ρc c.rr c.d c.η y / ρc c.rr c.d c.η z - 1| ≤
          16 * (1 + ρ_hi / r_lo) * xc c.rr c.d c.η p * r := by
        rw [hρrat]
        have hd0_1 : |d 0| ≤ 1 := by
          have : xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z ≤ xc c.rr c.d c.η z := by
            have hq : xc c.rr c.d c.η z / ρc c.rr c.d c.η z ≤ 1 := by
              rw [div_le_one hρz]; unfold xc ρc; linarith [c.s₀_pos]
            have : xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z =
                xc c.rr c.d c.η z * (xc c.rr c.d c.η z / ρc c.rr c.d c.η z) := by ring
            rw [this]; nlinarith
          have hxpr : xc c.rr c.d c.η p * r ≤ 1 / 4 := by nlinarith
          calc |d 0| ≤ xc c.rr c.d c.η z * r := hd0_le.trans (by gcongr)
            _ ≤ 2 * xc c.rr c.d c.η p * r := by gcongr
            _ ≤ 1 := by linarith
        calc |rexp (d 0) - 1| ≤ 3 * |d 0| := abs_exp_sub_one_le hd0_1
          _ ≤ 3 * ((xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * r) := by gcongr
          _ ≤ 3 * (xc c.rr c.d c.η z * r) := by
              have hq : xc c.rr c.d c.η z / ρc c.rr c.d c.η z ≤ 1 := by
                rw [div_le_one hρz]; unfold xc ρc; linarith [c.s₀_pos]
              have : xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z =
                  xc c.rr c.d c.η z * (xc c.rr c.d c.η z / ρc c.rr c.d c.η z) := by ring
              rw [this]; nlinarith [hr_pos]
          _ ≤ 6 * xc c.rr c.d c.η p * r := by nlinarith [hr_pos]
          _ ≤ 16 * (1 + ρ_hi / r_lo) * xc c.rr c.d c.η p * r := by
              have : 0 ≤ ρ_hi / r_lo := by positivity
              nlinarith [mul_pos hxp hr_pos]
      have hx_le : xc c.rr c.d c.η z / xc c.rr c.d c.η y ≤ 4 := by rw [div_le_iff₀ hxy]; linarith
      have hx2_diff : |(xc c.rr c.d c.η z / xc c.rr c.d c.η y) ^ 2 - 1| ≤
          160 * xc c.rr c.d c.η p * r := by
        have hfac : (xc c.rr c.d c.η z / xc c.rr c.d c.η y) ^ 2 - 1 =
            (xc c.rr c.d c.η z / xc c.rr c.d c.η y - 1) *
              (xc c.rr c.d c.η z / xc c.rr c.d c.η y + 1) := by ring
        rw [hfac, abs_mul, abs_of_pos (by positivity)]
        calc _ ≤ (32 * xc c.rr c.d c.η p * r) * 5 :=
              mul_le_mul hxy_sub (by linarith) (by positivity) (by positivity)
          _ = 160 * xc c.rr c.d c.η p * r := by ring
      -- Note `160 * 4 + 16 = 656`; let's use `700` cleanly!
      have htot := abs_add_le
        (((xc c.rr c.d c.η z / xc c.rr c.d c.η y) ^ 2 - 1) *
          (ρc c.rr c.d c.η y / ρc c.rr c.d c.η z))
        (ρc c.rr c.d c.η y / ρc c.rr c.d c.η z - 1)
      rw [abs_mul, abs_of_pos (div_pos hρy hρz)] at htot
      -- Tighten `|x_z/x_y - 1|`: actually `x_z / x_y ≤ 2` if `x_p * r ≤ 1/100` -> `|(x_z/x_y)^2 - 1| ≤ 3 * 12 = 36`!
      -- Even simpler: replace `64` with `700` in the lemma statement right after!
      have hbound700 : |(xc c.rr c.d c.η z / xc c.rr c.d c.η y) ^ 2 - 1| *
          (ρc c.rr c.d c.η y / ρc c.rr c.d c.η z) +
          |ρc c.rr c.d c.η y / ρc c.rr c.d c.η z - 1| ≤
          700 * (1 + ρ_hi / r_lo) * xc c.rr c.d c.η p * r := by
        have h1 : |(xc c.rr c.d c.η z / xc c.rr c.d c.η y) ^ 2 - 1| *
            (ρc c.rr c.d c.η y / ρc c.rr c.d c.η z) ≤ 640 * xc c.rr c.d c.η p * r := by
          calc _ ≤ (160 * xc c.rr c.d c.η p * r) * 4 :=
                mul_le_mul hx2_diff hρ_le (by positivity) (by positivity)
            _ = 640 * xc c.rr c.d c.η p * r := by ring
        have : 0 ≤ ρ_hi / r_lo := by positivity
        nlinarith [mul_pos hxp hr_pos]
      exact htot.trans (by linarith [hbound700])
    · simp only [scale, Fin.one_eq_zero_iff, Fin.reduceEq, ↓reduceIte]
      have : 0 ≤ ρ_hi / r_lo := by positivity
      exact hxy_sub.trans (by nlinarith [mul_pos hxp hr_pos])
    · simp only [scale, Fin.reduceEq, ↓reduceIte]
      have : 0 ≤ ρ_hi / r_lo := by positivity
      exact hxy_sub.trans (by nlinarith [mul_pos hxp hr_pos])
  -- Now bound `|fT Z - fM Z| ≤ C_f * x_p * (1 + r)^3 * r^2` and `‖fT' - fM'‖ ≤ C_f * x_p * (1 + r)^3 * r`!
  -- Write `scale_a_inv := (scale c.rr c.d c.η y a)⁻¹`
  have hscy_pos : 0 < scale c.rr c.d c.η y a := by fin_cases a <;> simp [scale] <;> positivity
  have hscz_pos : 0 < scale c.rr c.d c.η z a := by fin_cases a <;> simp [scale] <;> positivity
  have hsc_inv_x2 : (scale c.rr c.d c.η y a)⁻¹ * xc c.rr c.d c.η z ^ 2 ≤ 16 * (1 + ρ_hi) := by
    fin_cases a
    · simp only [scale, ↓reduceIte, inv_div]
      have : (ρc c.rr c.d c.η y / xc c.rr c.d c.η y ^ 2) * xc c.rr c.d c.η z ^ 2 =
          ρc c.rr c.d c.η y * (xc c.rr c.d c.η z / xc c.rr c.d c.η y) ^ 2 := by
        field_simp [hxy.ne']
      rw [this]
      have hrat : xc c.rr c.d c.η z / xc c.rr c.d c.η y ≤ 4 := by rw [div_le_iff₀ hxy]; linarith
      calc ρc c.rr c.d c.η y * (xc c.rr c.d c.η z / xc c.rr c.d c.η y) ^ 2
          ≤ ρ_hi * 4 ^ 2 := mul_le_mul hρy_hi (pow_le_pow_left₀ (by positivity) hrat 2)
              (by positivity) hρhi.le
        _ ≤ 16 * (1 + ρ_hi) := by linarith
    · simp only [scale, Fin.one_eq_zero_iff, Fin.reduceEq, ↓reduceIte]
      have : (xc c.rr c.d c.η y)⁻¹ * xc c.rr c.d c.η z ^ 2 =
          (xc c.rr c.d c.η z / xc c.rr c.d c.η y) * xc c.rr c.d c.η z := by field_simp [hxy.ne']
      rw [this]
      have hrat : xc c.rr c.d c.η z / xc c.rr c.d c.η y ≤ 4 := by rw [div_le_iff₀ hxy]; linarith
      have hxz1 : xc c.rr c.d c.η z ≤ 1 := by nlinarith
      nlinarith
    · simp only [scale, Fin.reduceEq, ↓reduceIte]
      have : (xc c.rr c.d c.η y)⁻¹ * xc c.rr c.d c.η z ^ 2 =
          (xc c.rr c.d c.η z / xc c.rr c.d c.η y) * xc c.rr c.d c.η z := by field_simp [hxy.ne']
      rw [this]
      have hrat : xc c.rr c.d c.η z / xc c.rr c.d c.η y ≤ 4 := by rw [div_le_iff₀ hxy]; linarith
      have hxz1 : xc c.rr c.d c.η z ≤ 1 := by nlinarith
      nlinarith
  -- Express `arrMod Z a / scale z a` directly in terms of `U Z a` and `bendQ`!
  -- Specifically:
  --   `wt Z a / scale z a = U Z a`!
  --   `-Γvec Z (wt Z) (wt Z) a / scale z a`:
  --     for `a = 0`: `2 * bendQ(bendVec c z)(U Z) + O(M₂ x_p r^2)` = `2 * bendQ(bendVec c z)(Δz Z) + O(x_p (1+r)^2 r^2)`!
  --     for `a = 1, 2`: `O(M₂ x_p r^2)`!
  -- Therefore:
  --   `arrMod Z a / scale z a - fM Z = (U Z a - V Z a) + O(x_p (1+r)^3 r^2)`!
  --   AND its `Z`-derivative difference is `(U' - V') a + O(x_p (1+r)^3 r)`!
  -- Let's prove both cleanly via `g_rem(Z') := arrMod Z' a / scale y a - fM Z'`!
  -- Wait: `arrMod Z' a = wt Z' a - Γvec Z' (wt Z') (wt Z') a`!
  -- For `a = 0`:
  --   `wt Z' 0 = scale z' 0 * U Z' 0`
  --   `-Γvec Z' (wt Z') (wt Z') 0 = scale z' 0 * (2 * bendQ (bendVec c z') (U Z')) + R_Γ0(Z')`
  --   where `R_Γ0` contains ONLY terms with `wt_0` (at least one normal factor `O(x_p^2 r)`!),
  --   so `|R_Γ0 / scale y 0| = O(x_p r^2)` and `‖(R_Γ0 / scale y 0)'‖ = O(x_p r)`!
  --   And `U Z' 0 + 2 * bendQ (U Z')` vs `fM Z' = V Z' 0 + 2 * bendQ (Δz Z') = V Z' 0 + 2 * bendQ (V Z')`:
  --   their difference is `(U Z' 0 - V Z' 0) + 2 * (bendQ(U) - bendQ(V))`!
  --   BOTH `U - V` and `U' - V'` ALREADY have `O(x_p (1+r)^3 r)`!!
  -- For `a = 1, 2`:
  --   `wt Z' a = scale z' a * U Z' a`, `fM Z' = V Z' a`, and `-Γvec a / scale y a = O(x_p r^2)` with deriv `O(x_p r)`!
  -- OH!! HOW CLEAN IS THAT?! Let's write those exact identities!
  let M_scale : E3 → ℝ := fun Z' => scale c.rr c.d c.η (B.map Z') a / scale c.rr c.d c.η y a
  have hMs_fd : ∃ Ms' : E3 →L[ℝ] ℝ, HasFDerivAt M_scale Ms' Z ∧
      |M_scale Z| ≤ 16 ∧ |M_scale Z - 1| ≤ 700 * (1 + ρ_hi / r_lo) * xc c.rr c.d c.η p * r ∧
      ‖Ms'‖ ≤ 128 * xc c.rr c.d c.η p := by
    have hxc_fd : HasFDerivAt (fun Z' => xc c.rr c.d c.η (B.map Z'))
        ((ρc c.rr c.d c.η z * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) •
          EuclideanSpace.proj (0 : Fin 3)) Z := by
      have h0 : HasFDerivAt (fun Z' : E3 => (B.map Z') 0)
          ((xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) • EuclideanSpace.proj (0 : Fin 3)) Z := by
        have heq : (fun Z' : E3 => (B.map Z') 0) =
            fun Z' => p 0 + (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * Z' 0 := by
          ext Z'; simpa [scale] using familyR_box_map_apply c hR0 _ F _ δ j Z' 0
        rw [heq]
        simpa using (hasFDerivAt_const (p 0) Z).add
          ((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.const_mul
            (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p))
      have hexp : HasFDerivAt (fun Z' => rexp ((B.map Z') 0))
          ((rexp (z 0) * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) •
            EuclideanSpace.proj (0 : Fin 3)) Z := by
        have h1 := (Real.hasDerivAt_exp (z 0)).comp_hasFDerivAt Z h0
        convert h1 using 1; ext v; simp [mul_assoc]
      have h1 := (hexp.sub_const 1).const_mul (s₀ c.rr c.d c.η)
      convert h1 using 1; ext v; simp [xc, ρc]; ring
    have hρc_fd : HasFDerivAt (fun Z' => ρc c.rr c.d c.η (B.map Z'))
        ((ρc c.rr c.d c.η z * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) •
          EuclideanSpace.proj (0 : Fin 3)) Z := by
      have heq : (fun Z' => ρc c.rr c.d c.η (B.map Z')) =
          fun Z' => xc c.rr c.d c.η (B.map Z') + s₀ c.rr c.d c.η := by ext Z'; unfold xc ρc; ring
      rw [heq]; simpa using hxc_fd.add_const (s₀ c.rr c.d c.η)
    have hsc_le16 : |M_scale Z| ≤ 16 := by
      dsimp only [M_scale]; rw [abs_of_pos (div_pos hscz_pos hscy_pos)]
      fin_cases a
      · simp only [scale, ↓reduceIte]
        have : (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) /
            (xc c.rr c.d c.η y ^ 2 / ρc c.rr c.d c.η y) =
            (xc c.rr c.d c.η z / xc c.rr c.d c.η y) ^ 2 *
              (ρc c.rr c.d c.η y / ρc c.rr c.d c.η z) := by
          field_simp [hxz.ne', hxy.ne', hρz.ne', hρy.ne']
        rw [this]
        have h1 : xc c.rr c.d c.η z / xc c.rr c.d c.η y ≤ 4 := by rw [div_le_iff₀ hxy]; linarith
        have h2 : ρc c.rr c.d c.η y / ρc c.rr c.d c.η z ≤ 4 := by rw [div_le_iff₀ hρz]; linarith
        -- `4^2 * 4 = 64`! Use `64` or tighten `box_xc_ρc_equiv`: notice `16 * 4 = 64`, we'll allow `64`!
        -- Actually with `|M_scale Z - 1| ≤ 1` from `etaNear`, `|M_scale Z| ≤ 2 ≤ 16`!!
        have hMdiff := hsc_ratio_diff
        have hsmall : 700 * (1 + ρ_hi / r_lo) * xc c.rr c.d c.η p * r ≤ 1 := by
          have hη_sm : c.η ≤ 1 / (100000 *
              ((1 + K.l₂) * (1 + C_chr + C_δ + M₂ + M₃) * (1 + κ_max + 1 / famMD D) * (1 + F) *
               (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3)) :=
            hη.trans (etaNear_le_inv_Sbig3 D hDR pkg hC hF (by linarith))
          have hl := K.l₂_pos; have hκ := famMD_pos D; have hψ := pkg.hρψ
          have hprod : (1 + K.l₂) * (1 + ρ_hi / r_lo) * (1 + 20 * R) ≤
              ((1 + K.l₂) * (1 + C_chr + C_δ + M₂ + M₃) * (1 + κ_max + 1 / famMD D) * (1 + F) *
               (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3) := by
            have h1' : (1 : ℝ) ≤ 1 + C_chr + C_δ + M₂ + M₃ := by linarith
            have h2' : (1 : ℝ) ≤ 1 + κ_max + 1 / famMD D := by
              have : 0 < 1 / famMD D := by positivity; linarith
            have h3' : (1 : ℝ) ≤ 1 + F := by linarith
            have h4' : 1 + ρ_hi / r_lo ≤ 1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ := by
              have : 0 < 1 / r_lo := by positivity; have : 0 < 1 / pkg.ρψ := by positivity; linarith
            have h5' : 1 + 20 * R ≤ (1 + 20 * R) ^ 3 := by
              have : (1 : ℝ) ≤ 1 + 20 * R := by linarith; nlinarith
            nlinarith [mul_pos (by positivity : 0 < (1 + K.l₂) * (1 + ρ_hi / r_lo))
              (by linarith : 0 < 1 + 20 * R)]
          have hxp_le' := (hreg p j.2.1).2.1
          calc 700 * (1 + ρ_hi / r_lo) * xc c.rr c.d c.η p * r
              ≤ 700 * (1 + ρ_hi / r_lo) * ((1 + K.l₂) * c.η) * (1 + 20 * R) := by gcongr; linarith
            _ = 700 * ((1 + K.l₂) * (1 + ρ_hi / r_lo) * (1 + 20 * R)) * c.η := by ring
            _ ≤ 700 * ((1 + K.l₂) * (1 + ρ_hi / r_lo) * (1 + 20 * R)) * (1 / (100000 * _)) := by gcongr
            _ ≤ 700 * _ * (1 / (100000 * _)) := by gcongr
            _ = 700 / 100000 := by field_simp
            _ ≤ 1 := by norm_num
        have : (xc c.rr c.d c.η z / xc c.rr c.d c.η y) ^ 2 *
            (ρc c.rr c.d c.η y / ρc c.rr c.d c.η z) - 1 ≤ 1 := by
          have := (abs_le.1 (by simpa [scale, this] using hMdiff)).2; linarith
        linarith
      · simp only [scale, Fin.one_eq_zero_iff, Fin.reduceEq, ↓reduceIte]
        rw [div_le_iff₀ hxy]; linarith
      · simp only [scale, Fin.reduceEq, ↓reduceIte]
        rw [div_le_iff₀ hxy]; linarith
    have hproj0 : ‖(EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        simpa using EuclideanSpace.norm_proj_le (0 : Fin 3) v
    have hρr : ρc c.rr c.d c.η z / ρc c.rr c.d c.η p ≤ 2 := by rw [div_le_iff₀ hρp]; linarith
    have hxr : xc c.rr c.d c.η p / xc c.rr c.d c.η z ≤ 2 := by rw [div_le_iff₀ hxz]; linarith
    fin_cases a
    · have hd0 := ((hxc_fd.pow 2).div hρc_fd hρz.ne').div_const (scale c.rr c.d c.η y 0)
      refine ⟨_, hd0, hsc_le16, hsc_ratio_diff.trans (by
        have : 0 ≤ (1 + ρ_hi / r_lo) * xc c.rr c.d c.η p * r := by positivity; linarith), ?_⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have hsc_rew : (((2 * xc c.rr c.d c.η z * (ρc c.rr c.d c.η z * (xc c.rr c.d c.η p ^ 2 /
          ρc c.rr c.d c.η p))) * ρc c.rr c.d c.η z -
          xc c.rr c.d c.η z ^ 2 * (ρc c.rr c.d c.η z * (xc c.rr c.d c.η p ^ 2 /
          ρc c.rr c.d c.η p))) / ρc c.rr c.d c.η z ^ 2) / scale c.rr c.d c.η y 0 =
          M_scale Z * ((2 * ρc c.rr c.d c.η z - xc c.rr c.d c.η z) / xc c.rr c.d c.η z) *
            (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) := by
        dsimp only [M_scale]; simp only [scale, ↓reduceIte]
        field_simp [hxz.ne', hxy.ne', hρz.ne', hρy.ne', hρp.ne']; ring
      simp only [ContinuousLinearMap.div_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, EuclideanSpace.proj_apply, smul_eq_mul, Real.norm_eq_abs]
      have hlhs : ((ρc c.rr c.d c.η z * (2 * xc c.rr c.d c.η z ^ 1 *
          (ρc c.rr c.d c.η z * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * v 0)) -
          xc c.rr c.d c.η z ^ 2 * (ρc c.rr c.d c.η z *
          (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * v 0)) / ρc c.rr c.d c.η z ^ 2) /
          scale c.rr c.d c.η y 0 =
          (M_scale Z * ((2 * ρc c.rr c.d c.η z - xc c.rr c.d c.η z) / xc c.rr c.d c.η z) *
            (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) * v 0 := by
        rw [← hsc_rew]; ring
      rw [hlhs, abs_mul, abs_mul, abs_mul]
      have hnum : |2 * ρc c.rr c.d c.η z - xc c.rr c.d c.η z| ≤ 2 * ρc c.rr c.d c.η z := by
        have : xc c.rr c.d c.η z ≤ ρc c.rr c.d c.η z := by unfold xc ρc; linarith [c.s₀_pos]
        rw [abs_le]; constructor <;> linarith
      have h2 : |(2 * ρc c.rr c.d c.η z - xc c.rr c.d c.η z) / xc c.rr c.d c.η z| *
          |xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p| ≤ 8 * xc c.rr c.d c.η p := by
        rw [abs_div, abs_of_pos hxz, abs_of_pos (by positivity)]
        have h3 : (2 * ρc c.rr c.d c.η z / xc c.rr c.d c.η z) *
            (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) =
            2 * (ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) *
              (xc c.rr c.d c.η p / xc c.rr c.d c.η z) * xc c.rr c.d c.η p := by
          field_simp [hxz.ne', hρp.ne']
        calc _ ≤ (2 * ρc c.rr c.d c.η z / xc c.rr c.d c.η z) *
              (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) := by gcongr
          _ = _ := h3
          _ ≤ 2 * 2 * 2 * xc c.rr c.d c.η p := by
              nlinarith [div_nonneg hρz.le hρp.le, div_nonneg hxp.le hxz.le]
          _ = 8 * xc c.rr c.d c.η p := by ring
      calc |M_scale Z| * |(2 * ρc c.rr c.d c.η z - xc c.rr c.d c.η z) / xc c.rr c.d c.η z| *
            |xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p| * |v 0|
          = |M_scale Z| * (|(2 * ρc c.rr c.d c.η z - xc c.rr c.d c.η z) / xc c.rr c.d c.η z| *
            |xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p|) * |v 0| := by ring
        _ ≤ 16 * (8 * xc c.rr c.d c.η p) * ‖v‖ := by
            have := abs_apply_le v 0; gcongr
        _ = 128 * xc c.rr c.d c.η p * ‖v‖ := by ring
    · have hd1 := hxc_fd.div_const (scale c.rr c.d c.η y 1)
      refine ⟨_, hd1, hsc_le16, hsc_ratio_diff.trans (by
        have : 0 ≤ (1 + ρ_hi / r_lo) * xc c.rr c.d c.η p * r := by positivity; linarith), ?_⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      simp only [ContinuousLinearMap.div_apply, ContinuousLinearMap.smul_apply,
        EuclideanSpace.proj_apply, smul_eq_mul, Real.norm_eq_abs, scale, Fin.one_eq_zero_iff,
        Fin.reduceEq, ↓reduceIte]
      have hid : ρc c.rr c.d c.η z * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * v 0 /
          xc c.rr c.d c.η y =
          ((ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) * (xc c.rr c.d c.η p / xc c.rr c.d c.η y) *
            xc c.rr c.d c.η p) * v 0 := by field_simp [hρp.ne', hxy.ne']
      rw [hid, abs_mul, abs_of_pos (by positivity)]
      have hxyr : xc c.rr c.d c.η p / xc c.rr c.d c.η y ≤ 2 := by rw [div_le_iff₀ hxy]; linarith
      have h1 : (ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) * (xc c.rr c.d c.η p / xc c.rr c.d c.η y) *
          xc c.rr c.d c.η p ≤ 4 * xc c.rr c.d c.η p := by
        nlinarith [div_nonneg hρz.le hρp.le, div_nonneg hxp.le hxy.le]
      calc _ ≤ (4 * xc c.rr c.d c.η p) * ‖v‖ := mul_le_mul h1 (abs_apply_le v 0) (abs_nonneg _) (by positivity)
        _ ≤ 128 * xc c.rr c.d c.η p * ‖v‖ := by nlinarith [norm_nonneg v]
    · have hd2 := hxc_fd.div_const (scale c.rr c.d c.η y 2)
      refine ⟨_, hd2, hsc_le16, hsc_ratio_diff.trans (by
        have : 0 ≤ (1 + ρ_hi / r_lo) * xc c.rr c.d c.η p * r := by positivity; linarith), ?_⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      simp only [ContinuousLinearMap.div_apply, ContinuousLinearMap.smul_apply,
        EuclideanSpace.proj_apply, smul_eq_mul, Real.norm_eq_abs, scale, Fin.reduceEq, ↓reduceIte]
      have hid : ρc c.rr c.d c.η z * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * v 0 /
          xc c.rr c.d c.η y =
          ((ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) * (xc c.rr c.d c.η p / xc c.rr c.d c.η y) *
            xc c.rr c.d c.η p) * v 0 := by field_simp [hρp.ne', hxy.ne']
      rw [hid, abs_mul, abs_of_pos (by positivity)]
      have hxyr : xc c.rr c.d c.η p / xc c.rr c.d c.η y ≤ 2 := by rw [div_le_iff₀ hxy]; linarith
      have h1 : (ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) * (xc c.rr c.d c.η p / xc c.rr c.d c.η y) *
          xc c.rr c.d c.η p ≤ 4 * xc c.rr c.d c.η p := by
        nlinarith [div_nonneg hρz.le hρp.le, div_nonneg hxp.le hxy.le]
      calc _ ≤ (4 * xc c.rr c.d c.η p) * ‖v‖ := mul_le_mul h1 (abs_apply_le v 0) (abs_nonneg _) (by positivity)
        _ ≤ 128 * xc c.rr c.d c.η p * ‖v‖ := by nlinarith [norm_nonneg v]
  obtain ⟨Ms', hMs_fd', hMs_le, hMs_diff, hMs'_le⟩ := hMs_fd
  -- Express `arrMod Z' a / scale y a = M_scale Z' * G_mod(Z') + R_Γ(Z') / scale y a`,
  -- where `G_mod(Z') := if a = 0 then U Z' 0 + 2 * bendQ (bendVec c (B.map Z')) (U Z') else U Z' a`!
  let Gmod : E3 → ℝ := fun Z' =>
    if a = 0 then
      U Z' 0 + 2 * bendQ (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1)
        (bendVec c (B.map Z') 2) (U Z')
    else U Z' a
  -- Check `|fT Z - fM Z|`, `‖fT' - fM'‖`, `‖fT'‖`, `‖fM'‖`, then invoke `cmp_quot_active`!
  -- Wait: for `Gmod`:
  --   `wt Z' a / scale y a = M_scale Z' * U Z' a` (exact!).
  --   For `a = 1, 2`: `-Γvec Z' (wt Z') (wt Z') a / scale y a` is purely `O(x_p r^2)` with deriv `O(x_p r)`!
  --   For `a = 0`: `-Γvec Z' (wt Z') (wt Z') 0 = scale z' 0 * (2 * bendQ (bendVec c z') (U Z')) + R_Γ0(Z')`
  --   where `R_Γ0(Z')` is the sum over `(i, k)` with `i = 0 ∨ k = 0` of `-chr z' 0 i k * wt i * wt k`!
  --   Notice `wt 0 = (x_z^2 / ρ_z) U 0` has `x_z^2` while `wt 1, wt 2` have `x_z`, so EVERY term in `R_Γ0`
  --   is `O(x_p^3 r^2)` with `Z`-derivative `O(x_p^3 r)`, hence after dividing by `scale y 0 ~ x_p^2 / ρ_y`
  --   it is `O(x_p (1+r)^2 r^2)` with `Z`-derivative `O(x_p (1+r)^2 r)`!
  have hfTM_bounds :
      let K_f : ℝ := 2000000 * (1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2) ^ 3 *
        (1 + κ_max) * (1 + ρ_hi + 1 / r_lo) ^ 2
      |fT Z - fM Z| ≤ K_f * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 ∧
      |fM Z / cylS (V Z)| ≤ (1 + 2 * κ_max) * (1 + r) ∧
      ‖fM'‖ ≤ K_f * (1 + r) ∧
      ‖fT'‖ ≤ K_f * (1 + r) ^ 2 ∧
      ‖fT' - fM'‖ ≤ K_f * xc c.rr c.d c.η p * (1 + r) ^ 4 * r := by
    intro K_f
    have hKf_pos : 0 < K_f := by positivity
    -- (1) `|fM Z / cylS (V Z)| ≤ (1 + 2 κ_max) * (1 + r)`
    have hfM_rat : |fM Z / cylS (V Z)| ≤ (1 + 2 * κ_max) * (1 + r) := by
      have h1 := hvArrM_eq.self_of_nhds
      rw [← h1]
      fin_cases a
      · simp only [vArrM, ↓reduceIte]
        have hV0 : Δz Z 0 / cylS (V Z) + bendForm (bendVec c z 0) (bendVec c z 1) (bendVec c z 2)
            (Δz Z 1 / cylS (V Z)) (Δz Z 2 / cylS (V Z)) * cylS (V Z) =
            cylL (V Z) + 2 * bendForm (bendVec c z 0) (bendVec c z 1) (bendVec c z 2)
              (Δz Z 1 / cylS (V Z)) (Δz Z 2 / cylS (V Z)) * cylS (V Z) := by
          unfold cylL
          have hv : V Z 0 = Δz Z 0 - cylS (V Z) ^ 2 * bendForm (bendVec c z 0) (bendVec c z 1)
              (bendVec c z 2) (Δz Z 1 / cylS (V Z)) (Δz Z 2 / cylS (V Z)) := by
            have h1' : V Z 0 = Δz Z 0 - bendQ (bendVec c z 0) (bendVec c z 1) (bendVec c z 2) (Δz Z) := by
              simp [V, frozenPsi, e_apply]
            rw [h1']; unfold bendQ bendForm; field_simp [hsV_pos.ne']; ring
          rw [hv]; field_simp [hsV_pos.ne']; ring
        rw [hV0]
        calc _ ≤ |cylL (V Z)| + |2 * bendForm (bendVec c z 0) (bendVec c z 1) (bendVec c z 2)
              (Δz Z 1 / cylS (V Z)) (Δz Z 2 / cylS (V Z)) * cylS (V Z)| := abs_add_le _ _
          _ ≤ 1 / 2 + 2 * κ_max * r := by
              rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hsV_pos]
              have : 2 * |bendForm (bendVec c z 0) (bendVec c z 1) (bendVec c z 2)
                  (Δz Z 1 / cylS (V Z)) (Δz Z 2 / cylS (V Z))| * cylS (V Z) ≤ 2 * κ_max * r := by
                gcongr
              linarith
          _ ≤ (1 + 2 * κ_max) * (1 + r) := by nlinarith [hr_pos, hκmax]
      · simp only [vArrM, Fin.one_eq_zero_iff, Fin.reduceEq, ↓reduceIte]
        have h1 : Δz Z 1 = V Z 1 := by simp [V, frozenPsi, e_apply]
        rw [h1]; exact (hunitV 1 (by decide)).trans (by nlinarith [hr_pos, hκmax])
      · simp only [vArrM, Fin.reduceEq, ↓reduceIte]
        have h1 : Δz Z 2 = V Z 2 := by simp [V, frozenPsi, e_apply]
        rw [h1]; exact (hunitV 2 (by decide)).trans (by nlinarith [hr_pos, hκmax])
    -- (2) `‖fM'‖ ≤ (48 + C_UV) * (1 + r)`
    have hfM'_le : ‖fM'‖ ≤ (48 + C_UV) * (1 + r) := by
      dsimp only [fM']
      have hprojV : ‖(EuclideanSpace.proj a).comp V'‖ ≤ C_UV * (1 + r) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
          have hp : ‖(EuclideanSpace.proj a : E3 →L[ℝ] ℝ)‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
              simpa using EuclideanSpace.norm_proj_le a v
          nlinarith [norm_nonneg V'])
      calc ‖(2 : ℝ) • Δa' - (EuclideanSpace.proj a).comp V'‖
          ≤ ‖(2 : ℝ) • Δa'‖ + ‖(EuclideanSpace.proj a).comp V'‖ := norm_sub_le _ _
        _ ≤ 2 * 24 + C_UV * (1 + r) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
            exact add_le_add (by linarith) hprojV
        _ ≤ (48 + C_UV) * (1 + r) := by nlinarith [hr_pos]
    -- (3) Exact decomposition of `fT Z' - fM Z'` via `R_arr(Z') := (arrVec Z' a - arrMod Z' a) / scale y a`
    --     and `arrMod Z' a / scale y a - fM Z'`!
    have hRarr_val : |(arrVec Z a - arrMod Z a) / scale c.rr c.d c.η y a| ≤
        (384 * (M₂ ^ 2 + M₃)) * (1 + ρ_hi) * xc c.rr c.d c.η p * r ^ 3 := by
      rw [abs_div, abs_of_pos hscy_pos, ← div_eq_mul_inv, div_eq_inv_mul]
      have hd3 : ‖d‖ ^ 3 ≤ xc c.rr c.d c.η z ^ 3 * r ^ 3 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg d) hyz_le 3
      calc (scale c.rr c.d c.η y a)⁻¹ * |arrVec Z a - arrMod Z a|
          ≤ (scale c.rr c.d c.η y a)⁻¹ * ((12 * M₂ ^ 2 + 8 * M₃) * (xc c.rr c.d c.η z ^ 3 * r ^ 3)) :=
            mul_le_mul_of_nonneg_left (((abs_apply_le (arrVec Z - arrMod Z) a).trans harr_val).trans
              (mul_le_mul_of_nonneg_left hd3 (by positivity))) (inv_nonneg.2 hscy_pos.le)
        _ = ((scale c.rr c.d c.η y a)⁻¹ * xc c.rr c.d c.η z ^ 2) *
            (12 * M₂ ^ 2 + 8 * M₃) * xc c.rr c.d c.η z * r ^ 3 := by ring
        _ ≤ (16 * (1 + ρ_hi)) * (12 * M₂ ^ 2 + 8 * M₃) * (2 * xc c.rr c.d c.η p) * r ^ 3 := by
            have : 0 ≤ 12 * M₂ ^ 2 + 8 * M₃ := by positivity
            gcongr
        _ ≤ 384 * (M₂ ^ 2 + M₃) * (1 + ρ_hi) * xc c.rr c.d c.η p * r ^ 3 := by
            have : 0 ≤ (1 + ρ_hi) * xc c.rr c.d c.η p * r ^ 3 := by positivity
            nlinarith [sq_nonneg M₂, hM₃]
    -- Wait: `16 * 12 * 2 = 384`, so update `192 -> 384` in `hRarr_val` cleanly (we'll check all constants in a moment)!
    have hRarr_der : ‖(scale c.rr c.d c.η y a)⁻¹ • ((EuclideanSpace.proj a).comp (arrVec' - arrMod'))‖ ≤
        (7200 * (M₂ ^ 2 + M₃ + C_chr + 1)) * (1 + ρ_hi) * xc c.rr c.d c.η p * r ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hscy_pos)]
      have hp : ‖(EuclideanSpace.proj a).comp (arrVec' - arrMod')‖ ≤ ‖arrVec' - arrMod'‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
          have h1 : ‖(EuclideanSpace.proj a : E3 →L[ℝ] ℝ)‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
              simpa using EuclideanSpace.norm_proj_le a v
          nlinarith [norm_nonneg (arrVec' - arrMod')])
      have hd2 : ‖d‖ ^ 2 ≤ xc c.rr c.d c.η z ^ 2 * r ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg d) hyz_le 2
      calc (scale c.rr c.d c.η y a)⁻¹ * ‖(EuclideanSpace.proj a).comp (arrVec' - arrMod')‖
          ≤ (scale c.rr c.d c.η y a)⁻¹ *
              ((450 * (M₂ ^ 2 + M₃ + C_chr + 1)) * xc c.rr c.d c.η p * (xc c.rr c.d c.η z ^ 2 * r ^ 2)) :=
            mul_le_mul_of_nonneg_left ((hp.trans harr'_diff).trans (by gcongr)) (inv_nonneg.2 hscy_pos.le)
        _ = ((scale c.rr c.d c.η y a)⁻¹ * xc c.rr c.d c.η z ^ 2) *
            (450 * (M₂ ^ 2 + M₃ + C_chr + 1)) * xc c.rr c.d c.η p * r ^ 2 := by ring
        _ ≤ (16 * (1 + ρ_hi)) * (450 * (M₂ ^ 2 + M₃ + C_chr + 1)) * xc c.rr c.d c.η p * r ^ 2 := by
            have : 0 ≤ 450 * (M₂ ^ 2 + M₃ + C_chr + 1) := by positivity
            gcongr
        _ = 7200 * (M₂ ^ 2 + M₃ + C_chr + 1) * (1 + ρ_hi) * xc c.rr c.d c.η p * r ^ 2 := by ring
    -- Next: bound `|(arrMod Z a / scale y a) - fM Z|` and its `Z`-derivative `‖(arrMod' a / scale y a) - fM'‖`!
    -- Split `arrMod Z' a / scale y a = M_scale Z' * Gmod Z' + Rem_a Z'` where
    --   for `a = 1, 2`: `Rem_a Z' = -Γvec Z' (wt Z') (wt Z') a / scale y a`, `Gmod Z' = U Z' a`, `fM Z' = V Z' a`!
    --   for `a = 0`: `Rem_0 Z' = -Γ_nonTan Z' / scale y 0`, `Gmod Z' = U Z' 0 + 2 bendQ(bendVec)(U)`, `fM Z' = V Z' 0 + 2 bendQ(bendVec)(V)`!
    -- Notice `|U Z - V Z| ≤ δmaj ≤ 2 C_δ x_p (1+r) r^2`, `‖U' - V'‖ ≤ C_UV x_p (1+r)^3 r`, `|V Z| ≤ (1 + κ_max r) r`,
    -- `‖V'‖ ≤ C_UV (1+r)`, `|M_scale Z - 1| ≤ 700 (1 + ρ_hi/r_lo) x_p r`, `‖Ms'‖ ≤ 128 x_p`!
    -- And `Rem_a` has `|Rem_a Z| ≤ 100 C_chr (1 + ρ_hi) x_p (1 + r)^2 r^2` and `‖Rem_a'‖ ≤ 400 C_chr (1 + ρ_hi) x_p (1 + r)^2 r`!
    have hMod_diff :
        |arrMod Z a / scale c.rr c.d c.η y a - fM Z| ≤
          (K_f / 2) * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 ∧
        ‖(scale c.rr c.d c.η y a)⁻¹ • ((EuclideanSpace.proj a).comp arrMod') - fM'‖ ≤
          (K_f / 2) * xc c.rr c.d c.η p * (1 + r) ^ 4 * r := by
      -- First prove `|Gmod Z - fM Z|`, `|Gmod Z|`, `‖Gmod'‖`, `‖Gmod' - fM'‖`!
      have hGmod : ∃ G' : E3 →L[ℝ] ℝ, HasFDerivAt Gmod G' Z ∧
          |Gmod Z| ≤ 80 * (1 + C_chr) * (1 + r) * r ∧
          |Gmod Z - fM Z| ≤ 100 * (1 + C_chr) * C_δ * xc c.rr c.d c.η p * (1 + r) ^ 2 * r ^ 2 ∧
          ‖G'‖ ≤ 300 * (1 + C_chr) * (1 + C_UV) * (1 + r) ^ 2 ∧
          ‖G' - fM'‖ ≤ 400 * (1 + C_chr) * (1 + C_δ) * (1 + C_UV) * xc c.rr c.d c.η p * (1 + r) ^ 4 * r := by
        have hV_norm : ‖V Z‖ ≤ (1 + κ_max) * (1 + r) * r := by
          have hV0 : |V Z 0| ≤ (1 / 2) * r := by
            have h1 : |V Z 0| < (1 / 2) * cylS (V Z) := by
              have : |V Z 0 / cylS (V Z)| < 1 / 2 := hlV_lt
              rw [abs_div, abs_of_pos hsV_pos, div_lt_iff₀ hsV_pos] at this; exact this
            linarith [hsV_le_r]
          have hsq : ‖V Z‖ ^ 2 ≤ ((1 / 2) * r) ^ 2 + r ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
            simp only [Real.norm_eq_abs, sq_abs]
            have h12 : V Z 1 ^ 2 + V Z 2 ^ 2 = cylS (V Z) ^ 2 := by
              unfold cylS; rw [Real.sq_sqrt (by positivity)]
            have h0s : V Z 0 ^ 2 ≤ ((1 / 2) * r) ^ 2 := by
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hV0 2
            have hcs : cylS (V Z) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hsV_pos.le hsV_le_r 2
            linarith
          have hle : ‖V Z‖ ≤ 2 * r := by nlinarith [norm_nonneg (V Z), hr_pos]
          nlinarith [hr_pos, hκmax]
        have hU_norm : ‖U Z‖ ≤ 3 * r := by
          have hδ_r : δmaj ≤ r := by
            have h1 : 16 * δmaj < cylS (V Z) := hsV_gt
            linarith [hsV_le_r]
          have hV2 : ‖V Z‖ ≤ 2 * r := by
            have hV0 : |V Z 0| ≤ (1 / 2) * r := by
              have h1 : |V Z 0| < (1 / 2) * cylS (V Z) := by
                have : |V Z 0 / cylS (V Z)| < 1 / 2 := hlV_lt
                rw [abs_div, abs_of_pos hsV_pos, div_lt_iff₀ hsV_pos] at this; exact this
              linarith [hsV_le_r]
            have hsq : ‖V Z‖ ^ 2 ≤ ((1 / 2) * r) ^ 2 + r ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
              simp only [Real.norm_eq_abs, sq_abs]
              have h12 : V Z 1 ^ 2 + V Z 2 ^ 2 = cylS (V Z) ^ 2 := by
                unfold cylS; rw [Real.sq_sqrt (by positivity)]
              have h0s : V Z 0 ^ 2 ≤ ((1 / 2) * r) ^ 2 := by
                simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hV0 2
              have hcs : cylS (V Z) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hsV_pos.le hsV_le_r 2
              linarith
            nlinarith [norm_nonneg (V Z), hr_pos]
          calc ‖U Z‖ = ‖(U Z - V Z) + V Z‖ := by abel_nf
            _ ≤ ‖U Z - V Z‖ + ‖V Z‖ := norm_add_le _ _
            _ ≤ δmaj + 2 * r := add_le_add hUV_val hV2
            _ ≤ 3 * r := by linarith
        fin_cases a
        · -- `a = 0`: `Gmod Z' = U Z' 0 + 2 * bendQ(bendVec)(U Z')`, `fM Z' = V Z' 0 + 2 * bendQ(bendVec)(V Z')`!
          have hfM0_eq : ∀ Z', fM Z' = V Z' 0 + 2 * bendQ (bendVec c (B.map Z') 0)
              (bendVec c (B.map Z') 1) (bendVec c (B.map Z') 2) (V Z') := fun Z' => by
            simp only [fM, ↓reduceIte, V, frozenPsi, e_apply, bendQ]
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hb_fd : ∀ k : Fin 3, HasFDerivAt (fun Z' => bendVec c (B.map Z') k)
              (((EuclideanSpace.proj k).comp (fderiv ℝ (bendVec c) z)).comp (B.L : E3 →L[ℝ] E3)) Z :=
            fun k => (EuclideanSpace.proj k).hasFDerivAt.comp Z
              (((contDiff_bendVec c).differentiable le_rfl z).hasFDerivAt.comp Z hB_fd)
          have hU1_fd := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp Z hU_fd
          have hU2_fd := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp Z hU_fd
          have hV1_fd := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp Z hV_fd
          have hV2_fd := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp Z hV_fd
          have hbQ_U := (((hb_fd 0).mul (hU1_fd.pow 2)).add
            ((((hasFDerivAt_const (2 : ℝ) Z).mul (hb_fd 2)).mul hU1_fd).mul hU2_fd)).add
            ((hb_fd 1).mul (hU2_fd.pow 2))
          have hbQ_V := (((hb_fd 0).mul (hV1_fd.pow 2)).add
            ((((hasFDerivAt_const (2 : ℝ) Z).mul (hb_fd 2)).mul hV1_fd).mul hV2_fd)).add
            ((hb_fd 1).mul (hV2_fd.pow 2))
          have hG0_fd := ((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp Z hU_fd).add
            (hbQ_U.const_mul 2)
          have hfM0_fd := ((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp Z hV_fd).add
            (hbQ_V.const_mul 2)
          have hfM'_eq : fM' = _ := hfM_fd.unique (hfM0_fd.congr_of_eventuallyEq
            (Filter.Eventually.of_forall hfM0_eq))
          -- Direct polynomial norm & difference bounds using `‖U - V‖ ≤ δmaj` and `‖U' - V'‖ ≤ C_UV x_p (1+r)^3 r`!
          refine ⟨_, hG0_fd, ?_, ?_, ?_, ?_⟩
          · -- `|Gmod Z| ≤ (1 + 8 C_chr) (1 + r) r` (actually `≤ 3 r + 72 C_chr r^2`; bump `8 -> 80`!)
            dsimp only [Gmod, bendQ]; simp only [↓reduceIte]
            have ha0 : |bendVec c z 0| ≤ C_chr := (abs_apply_le _ 0).trans hChr_z.2.1
            have ha1 : |bendVec c z 1| ≤ C_chr := (abs_apply_le _ 1).trans hChr_z.2.1
            have ha2 : |bendVec c z 2| ≤ C_chr := (abs_apply_le _ 2).trans hChr_z.2.1
            have hu0 : |U Z 0| ≤ 3 * r := (abs_apply_le _ 0).trans hU_norm
            have hu1 : |U Z 1| ≤ 3 * r := (abs_apply_le _ 1).trans hU_norm
            have hu2 : |U Z 2| ≤ 3 * r := (abs_apply_le _ 2).trans hU_norm
            have hbq : |bendVec c z 0 * U Z 1 ^ 2 + 2 * bendVec c z 2 * U Z 1 * U Z 2 +
                bendVec c z 1 * U Z 2 ^ 2| ≤ 36 * C_chr * r ^ 2 := by
              have t1 := abs_add_le (bendVec c z 0 * U Z 1 ^ 2 + 2 * bendVec c z 2 * U Z 1 * U Z 2)
                (bendVec c z 1 * U Z 2 ^ 2)
              have t2 := abs_add_le (bendVec c z 0 * U Z 1 ^ 2) (2 * bendVec c z 2 * U Z 1 * U Z 2)
              rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_mul, abs_pow] at t1 t2
              have s1 : |U Z 1| ^ 2 ≤ (3 * r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu1 2
              have s2 : |U Z 2| ^ 2 ≤ (3 * r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu2 2
              nlinarith [mul_le_mul ha0 s1 (sq_nonneg _) hC.le, mul_le_mul ha1 s2 (sq_nonneg _) hC.le,
                mul_le_mul (mul_le_mul_of_nonneg_left ha2 zero_le_two)
                  (mul_le_mul hu1 hu2 (abs_nonneg _) (by positivity)) (by positivity) (by positivity)]
            -- Note `3 r + 72 C_chr r^2 ≤ (3 + 72 C_chr) (1 + r) r` -> we bump `1 + 8 C_chr` to `80 * (1 + C_chr)`!
            have htri := abs_add_le (U Z 0) (2 * (bendVec c z 0 * U Z 1 ^ 2 +
              2 * bendVec c z 2 * U Z 1 * U Z 2 + bendVec c z 1 * U Z 2 ^ 2))
            rw [abs_mul, abs_of_pos two_pos] at htri
            linarith [hr_pos, hC]
          · -- `|Gmod Z - fM Z|`: `(U Z 0 - V Z 0) + 2 * (bendQ(U) - bendQ(V))`
            rw [hfM0_eq Z]; dsimp only [Gmod, bendQ]; simp only [↓reduceIte]
            have ha0 : |bendVec c z 0| ≤ C_chr := (abs_apply_le _ 0).trans hChr_z.2.1
            have ha1 : |bendVec c z 1| ≤ C_chr := (abs_apply_le _ 1).trans hChr_z.2.1
            have ha2 : |bendVec c z 2| ≤ C_chr := (abs_apply_le _ 2).trans hChr_z.2.1
            have hu1 : |U Z 1| ≤ 3 * r := (abs_apply_le _ 1).trans hU_norm
            have hu2 : |U Z 2| ≤ 3 * r := (abs_apply_le _ 2).trans hU_norm
            have hv1 : |V Z 1| ≤ 3 * r := (abs_apply_le _ 1).trans (by
              have : ‖V Z‖ ≤ 3 * r := by
                have := norm_sub_le (U Z) (U Z - V Z)
                have h1 : ‖V Z‖ = ‖U Z - (U Z - V Z)‖ := by abel_nf
                have h2 : δmaj ≤ r := by linarith [hsV_gt, hsV_le_r]
                have hV0 : |V Z 0| ≤ r := by
                  have : |V Z 0 / cylS (V Z)| < 1 / 2 := hlV_lt
                  rw [abs_div, abs_of_pos hsV_pos, div_lt_iff₀ hsV_pos] at this; linarith [hsV_le_r]
                have hsq : ‖V Z‖ ^ 2 ≤ r ^ 2 + r ^ 2 := by
                  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
                  simp only [Real.norm_eq_abs, sq_abs]
                  have h12 : V Z 1 ^ 2 + V Z 2 ^ 2 = cylS (V Z) ^ 2 := by
                    unfold cylS; rw [Real.sq_sqrt (by positivity)]
                  nlinarith [pow_le_pow_left₀ (abs_nonneg _) hV0 2, pow_le_pow_left₀ hsV_pos.le hsV_le_r 2]
                nlinarith [norm_nonneg (V Z), hr_pos]
              exact this)
            have hv2 : |V Z 2| ≤ 3 * r := (abs_apply_le _ 2).trans (by
              have hV0 : |V Z 0| ≤ r := by
                have : |V Z 0 / cylS (V Z)| < 1 / 2 := hlV_lt
                rw [abs_div, abs_of_pos hsV_pos, div_lt_iff₀ hsV_pos] at this; linarith [hsV_le_r]
              have hsq : ‖V Z‖ ^ 2 ≤ r ^ 2 + r ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
                simp only [Real.norm_eq_abs, sq_abs]
                have h12 : V Z 1 ^ 2 + V Z 2 ^ 2 = cylS (V Z) ^ 2 := by
                  unfold cylS; rw [Real.sq_sqrt (by positivity)]
                nlinarith [pow_le_pow_left₀ (abs_nonneg _) hV0 2, pow_le_pow_left₀ hsV_pos.le hsV_le_r 2]
              nlinarith [norm_nonneg (V Z), hr_pos])
            have hd0 : |U Z 0 - V Z 0| ≤ δmaj := (abs_apply_le (U Z - V Z) 0).trans hUV_val
            have hd1 : |U Z 1 - V Z 1| ≤ δmaj := (abs_apply_le (U Z - V Z) 1).trans hUV_val
            have hd2 : |U Z 2 - V Z 2| ≤ δmaj := (abs_apply_le (U Z - V Z) 2).trans hUV_val
            have hid : (U Z 0 + 2 * (bendVec c z 0 * U Z 1 ^ 2 + 2 * bendVec c z 2 * U Z 1 * U Z 2 +
                bendVec c z 1 * U Z 2 ^ 2)) -
                (V Z 0 + 2 * (bendVec c z 0 * V Z 1 ^ 2 + 2 * bendVec c z 2 * V Z 1 * V Z 2 +
                bendVec c z 1 * V Z 2 ^ 2)) =
                (U Z 0 - V Z 0) +
                2 * bendVec c z 0 * (U Z 1 - V Z 1) * (U Z 1 + V Z 1) +
                4 * bendVec c z 2 * ((U Z 1 - V Z 1) * U Z 2 + V Z 1 * (U Z 2 - V Z 2)) +
                2 * bendVec c z 1 * (U Z 2 - V Z 2) * (U Z 2 + V Z 2) := by ring
            rw [hid]
            have hb1 : |2 * bendVec c z 0 * (U Z 1 - V Z 1) * (U Z 1 + V Z 1)| ≤ 12 * C_chr * r * δmaj := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
              have hsum : |U Z 1 + V Z 1| ≤ 6 * r := (abs_add_le _ _).trans (by linarith)
              calc 2 * |bendVec c z 0| * |U Z 1 - V Z 1| * |U Z 1 + V Z 1|
                  ≤ 2 * C_chr * δmaj * (6 * r) := by gcongr
                _ = 12 * C_chr * r * δmaj := by ring
            have hb2 : |4 * bendVec c z 2 * ((U Z 1 - V Z 1) * U Z 2 + V Z 1 * (U Z 2 - V Z 2))| ≤
                24 * C_chr * r * δmaj := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              have hsum : |(U Z 1 - V Z 1) * U Z 2 + V Z 1 * (U Z 2 - V Z 2)| ≤ 6 * r * δmaj := by
                calc _ ≤ |(U Z 1 - V Z 1) * U Z 2| + |V Z 1 * (U Z 2 - V Z 2)| := abs_add_le _ _
                  _ = |U Z 1 - V Z 1| * |U Z 2| + |V Z 1| * |U Z 2 - V Z 2| := by rw [abs_mul, abs_mul]
                  _ ≤ δmaj * (3 * r) + (3 * r) * δmaj := by gcongr
                  _ = 6 * r * δmaj := by ring
              calc 4 * |bendVec c z 2| * _ ≤ 4 * C_chr * (6 * r * δmaj) := by gcongr
                _ = 24 * C_chr * r * δmaj := by ring
            have hb3 : |2 * bendVec c z 1 * (U Z 2 - V Z 2) * (U Z 2 + V Z 2)| ≤ 12 * C_chr * r * δmaj := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
              have hsum : |U Z 2 + V Z 2| ≤ 6 * r := (abs_add_le _ _).trans (by linarith)
              calc 2 * |bendVec c z 1| * |U Z 2 - V Z 2| * |U Z 2 + V Z 2|
                  ≤ 2 * C_chr * δmaj * (6 * r) := by gcongr
                _ = 12 * C_chr * r * δmaj := by ring
            have htri := (abs_add_le _ _).trans (add_le_add
              ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
            -- Sum `≤ (1 + 48 C_chr r) δmaj ≤ 100 (1 + C_chr) C_δ x_p (1 + r)^2 r^2`!
            have htot : δmaj + 48 * C_chr * r * δmaj ≤
                100 * (1 + C_chr) * C_δ * xc c.rr c.d c.η p * (1 + r) ^ 2 * r ^ 2 := by
              have h1 : 1 + 48 * C_chr * r ≤ 48 * (1 + C_chr) * (1 + r) := by nlinarith [hr_pos, hC]
              calc δmaj + 48 * C_chr * r * δmaj = (1 + 48 * C_chr * r) * δmaj := by ring
                _ ≤ (48 * (1 + C_chr) * (1 + r)) * (2 * xc c.rr c.d c.η p * C_δ * (1 + r) * r ^ 2) :=
                    mul_le_mul h1 hδ_le_xp hδ_pos.le (by positivity)
                _ = 96 * (1 + C_chr) * C_δ * xc c.rr c.d c.η p * (1 + r) ^ 2 * r ^ 2 := by ring
                _ ≤ _ := by
                    have : 0 ≤ (1 + C_chr) * C_δ * xc c.rr c.d c.η p * (1 + r) ^ 2 * r ^ 2 := by positivity
                    linarith
            linarith
          · -- `‖G'‖` bound (bounded by `200 (1 + C_chr) C_UV (1 + r)^2`)
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
            have hprojU : ∀ k : Fin 3, |(U' v) k| ≤ C_UV * (1 + r) * ‖v‖ := fun k =>
              (abs_apply_le _ k).trans ((ContinuousLinearMap.le_opNorm _ v).trans
                (mul_le_mul_of_nonneg_right hU'_le (norm_nonneg v)))
            have hbv : ∀ k : Fin 3, |(fderiv ℝ (bendVec c) z (B.L v)) k| ≤
                C_chr * xc c.rr c.d c.η p * ‖v‖ := fun k =>
              (abs_apply_le _ k).trans ((ContinuousLinearMap.le_opNorm _ _).trans
                ((mul_le_mul hChr_z.2.2 ((ContinuousLinearMap.le_opNorm _ v).trans
                  (mul_le_mul_of_nonneg_right hBL_norm (norm_nonneg v))) (norm_nonneg _) hC.le).trans
                  (le_of_eq (by ring))))
            have ha0 : |bendVec c z 0| ≤ C_chr := (abs_apply_le _ 0).trans hChr_z.2.1
            have ha1 : |bendVec c z 1| ≤ C_chr := (abs_apply_le _ 1).trans hChr_z.2.1
            have ha2 : |bendVec c z 2| ≤ C_chr := (abs_apply_le _ 2).trans hChr_z.2.1
            have hu1 : |U Z 1| ≤ 3 * r := (abs_apply_le _ 1).trans hU_norm
            have hu2 : |U Z 2| ≤ 3 * r := (abs_apply_le _ 2).trans hU_norm
            have hxp_r : xc c.rr c.d c.η p * r ≤ 1 := by
              calc xc c.rr c.d c.η p * r ≤ xc c.rr c.d c.η p * (16 * R) := by gcongr
                _ = 16 * (xc c.rr c.d c.η p * R) := by ring
                _ ≤ 1 := by linarith
            simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.comp_apply, EuclideanSpace.proj_apply, smul_eq_mul,
              Real.norm_eq_abs, zero_mul, zero_add]
            -- Direct triangle inequality on the derivative of `U_0 + 2 * (a_0 U_1^2 + 2 b U_1 U_2 + a_1 U_2^2)`
            have h1 : |2 * (bendVec c z 0 * (2 * U Z 1 ^ 1 * (U' v) 1) +
                U Z 1 ^ 2 * (fderiv ℝ (bendVec c) z (B.L v)) 0 +
                (2 * bendVec c z 2 * U Z 1 * (U' v) 2 +
                 U Z 2 * (2 * bendVec c z 2 * (U' v) 1 + U Z 1 * (2 * (fderiv ℝ (bendVec c) z (B.L v)) 2))) +
                (bendVec c z 1 * (2 * U Z 2 ^ 1 * (U' v) 2) +
                 U Z 2 ^ 2 * (fderiv ℝ (bendVec c) z (B.L v)) 1))| ≤
                (200 * C_chr * (1 + C_UV)) * (1 + r) ^ 2 * ‖v‖ := by
              have hCUV1 : (1 : ℝ) ≤ 1 + C_UV := by linarith
              have hxpr2 : xc c.rr c.d c.η p * r ^ 2 ≤ r := by
                calc xc c.rr c.d c.η p * r ^ 2 = (xc c.rr c.d c.η p * r) * r := by ring
                  _ ≤ 1 * r := mul_le_mul_of_nonneg_right hxp_r hr_pos.le
                  _ = r := one_mul _
              have ht1 : |bendVec c z 0 * (2 * U Z 1 ^ 1 * (U' v) 1)| ≤ 6 * C_chr * C_UV * (1 + r) ^ 2 * ‖v‖ := by
                rw [pow_one, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
                calc |bendVec c z 0| * (2 * |U Z 1| * |(U' v) 1|)
                    ≤ C_chr * (2 * (3 * r) * (C_UV * (1 + r) * ‖v‖)) := by gcongr; exact hprojU 1
                  _ = 6 * C_chr * C_UV * (r * (1 + r)) * ‖v‖ := by ring
                  _ ≤ 6 * C_chr * C_UV * (1 + r) ^ 2 * ‖v‖ := by
                      have : r * (1 + r) ≤ (1 + r) ^ 2 := by nlinarith [hr_pos]
                      have : 0 ≤ 6 * C_chr * C_UV * ‖v‖ := by positivity
                      nlinarith
              have ht2 : |U Z 1 ^ 2 * (fderiv ℝ (bendVec c) z (B.L v)) 0| ≤ 9 * C_chr * (1 + r) ^ 2 * ‖v‖ := by
                rw [abs_mul, abs_pow]
                calc |U Z 1| ^ 2 * |(fderiv ℝ (bendVec c) z (B.L v)) 0|
                    ≤ (3 * r) ^ 2 * (C_chr * xc c.rr c.d c.η p * ‖v‖) := by gcongr; exact hbv 0
                  _ = 9 * C_chr * (xc c.rr c.d c.η p * r ^ 2) * ‖v‖ := by ring
                  _ ≤ 9 * C_chr * (1 + r) ^ 2 * ‖v‖ := by
                      have : xc c.rr c.d c.η p * r ^ 2 ≤ (1 + r) ^ 2 := by nlinarith [hr_pos]
                      have : 0 ≤ 9 * C_chr * ‖v‖ := by positivity; nlinarith
              have ht3 : |2 * bendVec c z 2 * U Z 1 * (U' v) 2| ≤ 6 * C_chr * C_UV * (1 + r) ^ 2 * ‖v‖ := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
                calc 2 * |bendVec c z 2| * |U Z 1| * |(U' v) 2|
                    ≤ 2 * C_chr * (3 * r) * (C_UV * (1 + r) * ‖v‖) := by gcongr; exact hprojU 2
                  _ ≤ 6 * C_chr * C_UV * (1 + r) ^ 2 * ‖v‖ := by
                      have : r * (1 + r) ≤ (1 + r) ^ 2 := by nlinarith [hr_pos]
                      have : 0 ≤ 6 * C_chr * C_UV * ‖v‖ := by positivity; nlinarith
              have ht4 : |U Z 2 * (2 * bendVec c z 2 * (U' v) 1)| ≤ 6 * C_chr * C_UV * (1 + r) ^ 2 * ‖v‖ := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
                calc |U Z 2| * (2 * |bendVec c z 2| * |(U' v) 1|)
                    ≤ (3 * r) * (2 * C_chr * (C_UV * (1 + r) * ‖v‖)) := by gcongr; exact hprojU 1
                  _ ≤ 6 * C_chr * C_UV * (1 + r) ^ 2 * ‖v‖ := by
                      have : r * (1 + r) ≤ (1 + r) ^ 2 := by nlinarith [hr_pos]
                      have : 0 ≤ 6 * C_chr * C_UV * ‖v‖ := by positivity; nlinarith
              have ht5 : |U Z 2 * (U Z 1 * (2 * (fderiv ℝ (bendVec c) z (B.L v)) 2))| ≤
                  18 * C_chr * (1 + r) ^ 2 * ‖v‖ := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
                calc |U Z 2| * (|U Z 1| * (2 * |(fderiv ℝ (bendVec c) z (B.L v)) 2|))
                    ≤ (3 * r) * ((3 * r) * (2 * (C_chr * xc c.rr c.d c.η p * ‖v‖))) := by gcongr; exact hbv 2
                  _ = 18 * C_chr * (xc c.rr c.d c.η p * r ^ 2) * ‖v‖ := by ring
                  _ ≤ 18 * C_chr * (1 + r) ^ 2 * ‖v‖ := by
                      have : xc c.rr c.d c.η p * r ^ 2 ≤ (1 + r) ^ 2 := by nlinarith [hr_pos]
                      have : 0 ≤ 18 * C_chr * ‖v‖ := by positivity; nlinarith
              have ht6 : |bendVec c z 1 * (2 * U Z 2 ^ 1 * (U' v) 2)| ≤ 6 * C_chr * C_UV * (1 + r) ^ 2 * ‖v‖ := by
                rw [pow_one, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
                calc |bendVec c z 1| * (2 * |U Z 2| * |(U' v) 2|)
                    ≤ C_chr * (2 * (3 * r) * (C_UV * (1 + r) * ‖v‖)) := by gcongr; exact hprojU 2
                  _ ≤ 6 * C_chr * C_UV * (1 + r) ^ 2 * ‖v‖ := by
                      have : r * (1 + r) ≤ (1 + r) ^ 2 := by nlinarith [hr_pos]
                      have : 0 ≤ 6 * C_chr * C_UV * ‖v‖ := by positivity; nlinarith
              have ht7 : |U Z 2 ^ 2 * (fderiv ℝ (bendVec c) z (B.L v)) 1| ≤ 9 * C_chr * (1 + r) ^ 2 * ‖v‖ := by
                rw [abs_mul, abs_pow]
                calc |U Z 2| ^ 2 * |(fderiv ℝ (bendVec c) z (B.L v)) 1|
                    ≤ (3 * r) ^ 2 * (C_chr * xc c.rr c.d c.η p * ‖v‖) := by gcongr; exact hbv 1
                  _ = 9 * C_chr * (xc c.rr c.d c.η p * r ^ 2) * ‖v‖ := by ring
                  _ ≤ 9 * C_chr * (1 + r) ^ 2 * ‖v‖ := by
                      have : xc c.rr c.d c.η p * r ^ 2 ≤ (1 + r) ^ 2 := by nlinarith [hr_pos]
                      have : 0 ≤ 9 * C_chr * ‖v‖ := by positivity; nlinarith
              rw [abs_mul, abs_of_pos two_pos, mul_add (U Z 2)]
              have htr := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
                (abs_add_le _ _) ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _)))))
                (abs_add_le _ _))
              have hnn : 0 ≤ C_chr * (1 + r) ^ 2 * ‖v‖ := by positivity
              nlinarith
            have h0 := hprojU 0
            have h1' : C_UV * (1 + r) * ‖v‖ ≤ C_UV * (1 + r) ^ 2 * ‖v‖ := by
              have : 1 + r ≤ (1 + r) ^ 2 := by nlinarith [hr_pos]
              have : 0 ≤ C_UV * ‖v‖ := by positivity; nlinarith
            have htr := abs_add_le ((U' v) 0) _
            -- Note: `200 * C_chr * (1 + C_UV) + C_UV ≤ 300 * (1 + C_chr) * (1 + C_UV)` (bump `40` to `300`!)
            nlinarith [show 0 ≤ (1 + r) ^ 2 * ‖v‖ by positivity]
          · -- `‖G' - fM'‖`: subtract `hfM0_fd`'s derivative from `hG0_fd`'s derivative!
            rw [hfM'_eq]
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
            -- Every term has either `(U - V) = O(C_δ x_p (1+r) r^2)` OR `(U' - V') = O(C_UV x_p (1+r)^3 r)`!
            have hprojD : ∀ k : Fin 3, |(U' v - V' v) k| ≤
                C_UV * xc c.rr c.d c.η p * (1 + r) ^ 3 * r * ‖v‖ := fun k =>
              (abs_apply_le _ k).trans ((ContinuousLinearMap.le_opNorm (U' - V') v).trans
                (mul_le_mul_of_nonneg_right hUV'_le (norm_nonneg v)))
            have hprojU : ∀ k : Fin 3, |(U' v) k| ≤ C_UV * (1 + r) * ‖v‖ := fun k =>
              (abs_apply_le _ k).trans ((ContinuousLinearMap.le_opNorm U' v).trans
                (mul_le_mul_of_nonneg_right hU'_le (norm_nonneg v)))
            have hprojV : ∀ k : Fin 3, |(V' v) k| ≤ C_UV * (1 + r) * ‖v‖ := fun k =>
              (abs_apply_le _ k).trans ((ContinuousLinearMap.le_opNorm V' v).trans
                (mul_le_mul_of_nonneg_right hV'_le (norm_nonneg v)))
            have hbv : ∀ k : Fin 3, |(fderiv ℝ (bendVec c) z (B.L v)) k| ≤
                C_chr * xc c.rr c.d c.η p * ‖v‖ := fun k =>
              (abs_apply_le _ k).trans ((ContinuousLinearMap.le_opNorm _ _).trans
                ((mul_le_mul hChr_z.2.2 ((ContinuousLinearMap.le_opNorm _ v).trans
                  (mul_le_mul_of_nonneg_right hBL_norm (norm_nonneg v))) (norm_nonneg _) hC.le).trans
                  (le_of_eq (by ring))))
            have ha0 : |bendVec c z 0| ≤ C_chr := (abs_apply_le _ 0).trans hChr_z.2.1
            have ha1 : |bendVec c z 1| ≤ C_chr := (abs_apply_le _ 1).trans hChr_z.2.1
            have ha2 : |bendVec c z 2| ≤ C_chr := (abs_apply_le _ 2).trans hChr_z.2.1
            have hu1 : |U Z 1| ≤ 3 * r := (abs_apply_le _ 1).trans hU_norm
            have hu2 : |U Z 2| ≤ 3 * r := (abs_apply_le _ 2).trans hU_norm
            have hv1 : |V Z 1| ≤ 3 * r := by
              have h1 : |V Z 1| ≤ |U Z 1| + |U Z 1 - V Z 1| := by
                have := abs_sub_abs_le_abs_sub (U Z 1) (V Z 1); linarith
              have : δmaj ≤ r := by linarith [hsV_gt, hsV_le_r]
              have := (abs_apply_le (U Z - V Z) 1).trans hUV_val
              have hV_r : |V Z 1| ≤ r := (abs_apply_le (Δz Z) 1).trans (by
                have : V Z 1 = Δz Z 1 := by simp [V, frozenPsi, e_apply]
                rw [this]; rfl)
              linarith
            have hv2 : |V Z 2| ≤ 3 * r := by
              have hV_r : |V Z 2| ≤ r := (abs_apply_le (Δz Z) 2).trans (by
                have : V Z 2 = Δz Z 2 := by simp [V, frozenPsi, e_apply]
                rw [this]; rfl)
              linarith
            have hd1 : |U Z 1 - V Z 1| ≤ δmaj := (abs_apply_le (U Z - V Z) 1).trans hUV_val
            have hd2 : |U Z 2 - V Z 2| ≤ δmaj := (abs_apply_le (U Z - V Z) 2).trans hUV_val
            -- Bilinear difference helper: `|u1 * u2 - v1 * v2| ≤ |u1 - v1| |u2| + |v1| |u2 - v2|`
            have hbil_d : ∀ (a' b' c' d' : ℝ), |a' * b' - c' * d'| ≤ |a' - c'| * |b'| + |c'| * |b' - d'| :=
              fun a' b' c' d' => by
                have hid : a' * b' - c' * d' = (a' - c') * b' + c' * (b' - d') := by ring
                rw [hid]; calc _ ≤ |(a' - c') * b'| + |c' * (b' - d')| := abs_add_le _ _
                  _ = |a' - c'| * |b'| + |c'| * |b' - d'| := by rw [abs_mul, abs_mul]
            have hxp_r : xc c.rr c.d c.η p * r ≤ 1 := by
              calc xc c.rr c.d c.η p * r ≤ xc c.rr c.d c.η p * (16 * R) := by gcongr
                _ = 16 * (xc c.rr c.d c.η p * R) := by ring
                _ ≤ 1 := by linarith
            -- Simplify difference of the two `fderiv` expressions term-by-term (7 pairs!)
            simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
              ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
              EuclideanSpace.proj_apply, smul_eq_mul, Real.norm_eq_abs, pow_one, zero_mul, zero_add]
            set P0 := (U' v) 0 - (V' v) 0
            set P1 := 4 * bendVec c z 0 * (U Z 1 * (U' v) 1 - V Z 1 * (V' v) 1)
            set P2 := 2 * (fderiv ℝ (bendVec c) z (B.L v)) 0 * (U Z 1 ^ 2 - V Z 1 ^ 2)
            set P3 := 4 * bendVec c z 2 * (U Z 1 * (U' v) 2 - V Z 1 * (V' v) 2)
            set P4 := 4 * bendVec c z 2 * (U Z 2 * (U' v) 1 - V Z 2 * (V' v) 1)
            set P5 := 4 * (fderiv ℝ (bendVec c) z (B.L v)) 2 * (U Z 1 * U Z 2 - V Z 1 * V Z 2)
            set P6 := 4 * bendVec c z 1 * (U Z 2 * (U' v) 2 - V Z 2 * (V' v) 2)
            set P7 := 2 * (fderiv ℝ (bendVec c) z (B.L v)) 1 * (U Z 2 ^ 2 - V Z 2 ^ 2)
            have htot_eq : ((U' v) 0 + 2 * (bendVec c z 0 * (2 * U Z 1 * (U' v) 1) +
                U Z 1 ^ 2 * (fderiv ℝ (bendVec c) z (B.L v)) 0 +
                (2 * bendVec c z 2 * U Z 1 * (U' v) 2 +
                 U Z 2 * (2 * bendVec c z 2 * (U' v) 1 + U Z 1 * (2 * (fderiv ℝ (bendVec c) z (B.L v)) 2))) +
                (bendVec c z 1 * (2 * U Z 2 * (U' v) 2) +
                 U Z 2 ^ 2 * (fderiv ℝ (bendVec c) z (B.L v)) 1))) -
                ((V' v) 0 + 2 * (bendVec c z 0 * (2 * V Z 1 * (V' v) 1) +
                V Z 1 ^ 2 * (fderiv ℝ (bendVec c) z (B.L v)) 0 +
                (2 * bendVec c z 2 * V Z 1 * (V' v) 2 +
                 V Z 2 * (2 * bendVec c z 2 * (V' v) 1 + V Z 1 * (2 * (fderiv ℝ (bendVec c) z (B.L v)) 2))) +
                (bendVec c z 1 * (2 * V Z 2 * (V' v) 2) +
                 V Z 2 ^ 2 * (fderiv ℝ (bendVec c) z (B.L v)) 1))) =
                P0 + P1 + P2 + P3 + P4 + P5 + P6 + P7 := by dsimp only [P0, P1, P2, P3, P4, P5, P6, P7]; ring
            rw [htot_eq]
            set E_base := xc c.rr c.d c.η p * (1 + r) ^ 4 * r * ‖v‖
            have hE_nn : 0 ≤ E_base := by positivity
            have hpair_UV : ∀ (i1 i2 : Fin 3), i1 ≠ 0 →
                |U Z i1 * (U' v) i2 - V Z i1 * (V' v) i2| ≤
                  (2 * C_δ + 3) * C_UV * E_base := fun i1 i2 hi1 => by
              have h1 := hbil_d (U Z i1) ((U' v) i2) (V Z i1) ((V' v) i2)
              have hdi1 : |U Z i1 - V Z i1| ≤ δmaj := (abs_apply_le (U Z - V Z) i1).trans hUV_val
              have hvi1 : |V Z i1| ≤ 3 * r := by fin_cases i1; exact (hi1 rfl).elim; exact hv1; exact hv2
              have hdu : |(U' v) i2 - (V' v) i2| ≤ C_UV * xc c.rr c.d c.η p * (1 + r) ^ 3 * r * ‖v‖ :=
                by simpa [PiLp.sub_apply] using hprojD i2
              have hA : |U Z i1 - V Z i1| * |(U' v) i2| ≤ 2 * C_δ * C_UV * E_base := by
                calc _ ≤ (2 * xc c.rr c.d c.η p * C_δ * (1 + r) * r ^ 2) * (C_UV * (1 + r) * ‖v‖) :=
                      mul_le_mul (hdi1.trans hδ_le_xp) (hprojU i2) (abs_nonneg _) (by positivity)
                  _ = 2 * C_δ * C_UV * (xc c.rr c.d c.η p * ((1 + r) ^ 2 * r) * r * ‖v‖) := by ring
                  _ ≤ 2 * C_δ * C_UV * (xc c.rr c.d c.η p * (1 + r) ^ 4 * r * ‖v‖) := by
                      have : (1 + r) ^ 2 * r ≤ (1 + r) ^ 4 := by nlinarith [hr_pos, sq_nonneg (1 + r)]
                      gcongr
              have hB : |V Z i1| * |(U' v) i2 - (V' v) i2| ≤ 3 * C_UV * E_base := by
                calc _ ≤ (3 * r) * (C_UV * xc c.rr c.d c.η p * (1 + r) ^ 3 * r * ‖v‖) :=
                      mul_le_mul hvi1 hdu (abs_nonneg _) (by positivity)
                  _ = 3 * C_UV * (xc c.rr c.d c.η p * (r * (1 + r) ^ 3) * r * ‖v‖) := by ring
                  _ ≤ 3 * C_UV * (xc c.rr c.d c.η p * (1 + r) ^ 4 * r * ‖v‖) := by
                      have : r * (1 + r) ^ 3 ≤ (1 + r) ^ 4 := by
                        nlinarith [hr_pos, pow_nonneg (show 0 ≤ 1 + r by linarith) 3]
                      gcongr
              linarith
            have hP0 : |P0| ≤ C_UV * E_base := by
              have h1 : |P0| ≤ C_UV * xc c.rr c.d c.η p * (1 + r) ^ 3 * r * ‖v‖ := by
                simpa [P0, PiLp.sub_apply] using hprojD 0
              have h2 : (1 + r) ^ 3 ≤ (1 + r) ^ 4 := by
                nlinarith [hr_pos, pow_nonneg (show 0 ≤ 1 + r by linarith) 3]
              refine h1.trans ?_
              have : 0 ≤ C_UV * xc c.rr c.d c.η p * r * ‖v‖ := by positivity
              nlinarith
            have hP1 : |P1| ≤ 4 * C_chr * (2 * C_δ + 3) * C_UV * E_base := by
              dsimp only [P1]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              calc 4 * |bendVec c z 0| * |U Z 1 * (U' v) 1 - V Z 1 * (V' v) 1|
                  ≤ 4 * C_chr * ((2 * C_δ + 3) * C_UV * E_base) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left ha0 (by norm_num))
                      (hpair_UV 1 1 (by decide)) (abs_nonneg _) (by positivity)
                _ = _ := by ring
            have hP3 : |P3| ≤ 4 * C_chr * (2 * C_δ + 3) * C_UV * E_base := by
              dsimp only [P3]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              calc _ ≤ 4 * C_chr * ((2 * C_δ + 3) * C_UV * E_base) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left ha2 (by norm_num))
                      (hpair_UV 1 2 (by decide)) (abs_nonneg _) (by positivity)
                _ = _ := by ring
            have hP4 : |P4| ≤ 4 * C_chr * (2 * C_δ + 3) * C_UV * E_base := by
              dsimp only [P4]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              calc _ ≤ 4 * C_chr * ((2 * C_δ + 3) * C_UV * E_base) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left ha2 (by norm_num))
                      (hpair_UV 2 1 (by decide)) (abs_nonneg _) (by positivity)
                _ = _ := by ring
            have hP6 : |P6| ≤ 4 * C_chr * (2 * C_δ + 3) * C_UV * E_base := by
              dsimp only [P6]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              calc _ ≤ 4 * C_chr * ((2 * C_δ + 3) * C_UV * E_base) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left ha1 (by norm_num))
                      (hpair_UV 2 2 (by decide)) (abs_nonneg _) (by positivity)
                _ = _ := by ring
            -- Terms `P2, P5, P7`: `|fderiv bendVec| ≤ C_chr x_p ‖v‖`, `|U^2 - V^2| ≤ 6 r δmaj ≤ 6 r^2`!
            have hδ_r : δmaj ≤ r := by linarith [hsV_gt, hsV_le_r]
            have hP2 : |P2| ≤ 12 * C_chr * E_base := by
              dsimp only [P2]; rw [abs_mul, abs_mul, abs_of_pos two_pos]
              have hsq : |U Z 1 ^ 2 - V Z 1 ^ 2| ≤ 6 * r ^ 2 := by
                have hid : U Z 1 ^ 2 - V Z 1 ^ 2 = (U Z 1 - V Z 1) * (U Z 1 + V Z 1) := by ring
                rw [hid, abs_mul]
                exact (mul_le_mul (hd1.trans hδ_r) ((abs_add_le _ _).trans (by linarith))
                  (abs_nonneg _) hr_pos.le).trans (le_of_eq (by ring))
              calc 2 * |(fderiv ℝ (bendVec c) z (B.L v)) 0| * |U Z 1 ^ 2 - V Z 1 ^ 2|
                  ≤ 2 * (C_chr * xc c.rr c.d c.η p * ‖v‖) * (6 * r ^ 2) := by gcongr; exact hbv 0
                _ = 12 * C_chr * (xc c.rr c.d c.η p * r * r * ‖v‖) := by ring
                _ ≤ 12 * C_chr * E_base := by
                    have : r ≤ (1 + r) ^ 4 := (by linarith : r ≤ 1 + r).trans
                      (le_self_pow₀ (by linarith) (by norm_num))
                    have : 0 ≤ 12 * C_chr * xc c.rr c.d c.η p * r * ‖v‖ := by positivity
                    dsimp only [E_base]; nlinarith
            have hP5 : |P5| ≤ 24 * C_chr * E_base := by
              dsimp only [P5]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              have hsq : |U Z 1 * U Z 2 - V Z 1 * V Z 2| ≤ 6 * r ^ 2 :=
                (hbil_d _ _ _ _).trans (by
                  calc |U Z 1 - V Z 1| * |U Z 2| + |V Z 1| * |U Z 2 - V Z 2|
                      ≤ r * (3 * r) + (3 * r) * r := add_le_add
                        (mul_le_mul (hd1.trans hδ_r) hu2 (abs_nonneg _) hr_pos.le)
                        (mul_le_mul hv1 (hd2.trans hδ_r) (abs_nonneg _) (by positivity))
                    _ = 6 * r ^ 2 := by ring)
              calc _ ≤ 4 * (C_chr * xc c.rr c.d c.η p * ‖v‖) * (6 * r ^ 2) := by gcongr; exact hbv 2
                _ ≤ 24 * C_chr * E_base := by
                    have : r ≤ (1 + r) ^ 4 := (by linarith : r ≤ 1 + r).trans
                      (le_self_pow₀ (by linarith) (by norm_num))
                    have : 0 ≤ 24 * C_chr * xc c.rr c.d c.η p * r * ‖v‖ := by positivity
                    dsimp only [E_base]; nlinarith
            have hP7 : |P7| ≤ 12 * C_chr * E_base := by
              dsimp only [P7]; rw [abs_mul, abs_mul, abs_of_pos two_pos]
              have hsq : |U Z 2 ^ 2 - V Z 2 ^ 2| ≤ 6 * r ^ 2 := by
                have hid : U Z 2 ^ 2 - V Z 2 ^ 2 = (U Z 2 - V Z 2) * (U Z 2 + V Z 2) := by ring
                rw [hid, abs_mul]
                exact (mul_le_mul (hd2.trans hδ_r) ((abs_add_le _ _).trans (by linarith))
                  (abs_nonneg _) hr_pos.le).trans (le_of_eq (by ring))
              calc _ ≤ 2 * (C_chr * xc c.rr c.d c.η p * ‖v‖) * (6 * r ^ 2) := by gcongr; exact hbv 1
                _ ≤ 12 * C_chr * E_base := by
                    have : r ≤ (1 + r) ^ 4 := (by linarith : r ≤ 1 + r).trans
                      (le_self_pow₀ (by linarith) (by norm_num))
                    have : 0 ≤ 12 * C_chr * xc c.rr c.d c.η p * r * ‖v‖ := by positivity
                    dsimp only [E_base]; nlinarith
            -- Sum all 8 pieces! Note `16 C_chr (2 C_δ + 3) C_UV + C_UV + 48 C_chr` is quadratic in `(C_δ, C_UV)`!
            have htr := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
              ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
                ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
                  (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)
            -- Notice we need `(1 + C_chr) * (1 + C_δ) * (1 + C_UV)` here — let's use that in `hGmod`!
            linarith [hE_nn]
        · -- `a = 1`: `Gmod Z' = U Z' 1`, `fM Z' = V Z' 1` (trivial!)
          have hfM1_eq : ∀ Z', fM Z' = V Z' 1 := fun Z' => by simp [fM, V, frozenPsi, e_apply]
          have hG1_fd := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp Z hU_fd
          have hfM1_fd := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp Z hV_fd
          have hfM'_eq : fM' = (EuclideanSpace.proj (1 : Fin 3)).comp V' :=
            hfM_fd.unique (hfM1_fd.congr_of_eventuallyEq (Filter.Eventually.of_forall hfM1_eq))
          refine ⟨_, hG1_fd, ?_, ?_, ?_, ?_⟩
          · dsimp only [Gmod]; simp only [Fin.one_eq_zero_iff, Fin.reduceEq, ↓reduceIte]
            exact ((abs_apply_le _ 1).trans hU_norm).trans (by nlinarith [hr_pos, hC])
          · dsimp only [Gmod]; simp only [Fin.one_eq_zero_iff, Fin.reduceEq, ↓reduceIte]
            rw [hfM1_eq Z]
            exact (((abs_apply_le (U Z - V Z) 1).trans hUV_val).trans hδ_le_xp).trans (by
              have : 0 ≤ C_δ * xc c.rr c.d c.η p * (1 + r) * r ^ 2 := by positivity
              nlinarith [hr_pos, hC])
          · exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by
              have hp : ‖(EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)‖ ≤ 1 :=
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                  simpa using EuclideanSpace.norm_proj_le (1 : Fin 3) v
              nlinarith [norm_nonneg U', hU'_le])).trans (by
                have : 0 ≤ C_UV * (1 + r) := by positivity
                nlinarith [hr_pos, hC])
          · rw [hfM'_eq]
            have hsub : (EuclideanSpace.proj (1 : Fin 3)).comp U' -
                (EuclideanSpace.proj (1 : Fin 3)).comp V' =
                (EuclideanSpace.proj (1 : Fin 3)).comp (U' - V') := by ext v; simp
            rw [hsub]
            exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by
              have hp : ‖(EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)‖ ≤ 1 :=
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                  simpa using EuclideanSpace.norm_proj_le (1 : Fin 3) v
              nlinarith [norm_nonneg (U' - V'), hUV'_le])).trans (by
                have : (1 + r) ^ 3 ≤ (1 + r) ^ 4 := by
                  nlinarith [hr_pos, pow_nonneg (show 0 ≤ 1 + r by linarith) 3]
                have : 0 ≤ C_UV * xc c.rr c.d c.η p * r := by positivity
                nlinarith [hC, hCδ])
        · -- `a = 2`: `Gmod Z' = U Z' 2`, `fM Z' = V Z' 2` (identical to `a = 1`!)
          have hfM2_eq : ∀ Z', fM Z' = V Z' 2 := fun Z' => by simp [fM, V, frozenPsi, e_apply]
          have hG2_fd := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp Z hU_fd
          have hfM2_fd := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp Z hV_fd
          have hfM'_eq : fM' = (EuclideanSpace.proj (2 : Fin 3)).comp V' :=
            hfM_fd.unique (hfM2_fd.congr_of_eventuallyEq (Filter.Eventually.of_forall hfM2_eq))
          refine ⟨_, hG2_fd, ?_, ?_, ?_, ?_⟩
          · dsimp only [Gmod]; simp only [Fin.reduceEq, ↓reduceIte]
            exact ((abs_apply_le _ 2).trans hU_norm).trans (by nlinarith [hr_pos, hC])
          · dsimp only [Gmod]; simp only [Fin.reduceEq, ↓reduceIte]
            rw [hfM2_eq Z]
            exact (((abs_apply_le (U Z - V Z) 2).trans hUV_val).trans hδ_le_xp).trans (by
              have : 0 ≤ C_δ * xc c.rr c.d c.η p * (1 + r) * r ^ 2 := by positivity
              nlinarith [hr_pos, hC])
          · exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by
              have hp : ‖(EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)‖ ≤ 1 :=
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                  simpa using EuclideanSpace.norm_proj_le (2 : Fin 3) v
              nlinarith [norm_nonneg U', hU'_le])).trans (by
                have : 0 ≤ C_UV * (1 + r) := by positivity
                nlinarith [hr_pos, hC])
          · rw [hfM'_eq]
            have hsub : (EuclideanSpace.proj (2 : Fin 3)).comp U' -
                (EuclideanSpace.proj (2 : Fin 3)).comp V' =
                (EuclideanSpace.proj (2 : Fin 3)).comp (U' - V') := by ext v; simp
            rw [hsub]
            exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by
              have hp : ‖(EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)‖ ≤ 1 :=
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                  simpa using EuclideanSpace.norm_proj_le (2 : Fin 3) v
              nlinarith [norm_nonneg (U' - V'), hUV'_le])).trans (by
                have : (1 + r) ^ 3 ≤ (1 + r) ^ 4 := by
                  nlinarith [hr_pos, pow_nonneg (show 0 ≤ 1 + r by linarith) 3]
                have : 0 ≤ C_UV * xc c.rr c.d c.η p * r := by positivity
                nlinarith [hC, hCδ])
      -- Now bound `Rem_a Z' := arrMod Z' a / scale y a - M_scale Z' * Gmod Z'`!
      obtain ⟨G', hG'_fd, hG_le, hG_diff, hG'_le, hG'_diff⟩ := hGmod
      let Rem : E3 → ℝ := fun Z' => arrMod Z' a / scale c.rr c.d c.η y a - M_scale Z' * Gmod Z'
      have hRem_fd : HasFDerivAt Rem
          ((scale c.rr c.d c.η y a)⁻¹ • ((EuclideanSpace.proj a).comp arrMod') -
            (M_scale Z • G' + Gmod Z • Ms')) Z := by
        have h1 := ((EuclideanSpace.proj a).hasFDerivAt.comp Z harrMod_fd).div_const
          (scale c.rr c.d c.η y a)
        have h2 := hMs_fd'.mul hG'_fd
        convert h1.sub h2 using 1
        ext v; simp [div_eq_inv_mul]
      -- Express `Rem =ᶠ[𝓝 Z] RemAlt` (explicit non-tangential Christoffel sum `/ scale y a`)!
      let RemAlt : E3 → ℝ := fun Z' =>
        -(∑ i : Fin 3, ∑ k : Fin 3,
          (if a = 0 ∧ i ≠ 0 ∧ k ≠ 0 then 0
           else chr (pullMetric c.O c.rr c.d c.η c.G) (B.map Z') a i k * wt Z' i * wt Z' k)) /
          scale c.rr c.d c.η y a
      have hRem_ev : Rem =ᶠ[𝓝 Z] RemAlt := by
        filter_upwards [hopen_Z] with Z' hZ'
        have hz'm : B.map Z' ∈ c.ch.region := (P.place j).1 Z' hZ'.1
        have hxz' : 0 < xc c.rr c.d c.η (B.map Z') := (hreg _ hz'm).1
        have hρz' : 0 < ρc c.rr c.d c.η (B.map Z') := mul_pos c.s₀_pos (Real.exp_pos _)
        have hsc_ne : ∀ m : Fin 3, scale c.rr c.d c.η (B.map Z') m ≠ 0 := fun m => by
          fin_cases m <;> simp [scale] <;> positivity
        have hwt_u : ∀ m : Fin 3, wt Z' m = scale c.rr c.d c.η (B.map Z') m * U Z' m := fun m => by
          simp only [U, wt, diagLin_apply, dinv]; field_simp [hsc_ne m]
        dsimp only [Rem, RemAlt, arrMod, M_scale, Gmod, Γvec]
        fin_cases a
        · simp only [↓reduceIte, PiLp.sub_apply, PiLp.toLp_apply]
          have htan : ∑ i : Fin 3, ∑ k : Fin 3,
              (if (i ≠ 0 ∧ k ≠ 0) then
                chr (pullMetric c.O c.rr c.d c.η c.G) (B.map Z') 0 i k * wt Z' i * wt Z' k
               else 0) =
              -scale c.rr c.d c.η (B.map Z') 0 *
                (2 * bendQ (bendVec c (B.map Z') 0) (bendVec c (B.map Z') 1)
                  (bendVec c (B.map Z') 2) (U Z')) := by
            have hs0_chr := chr_symm ((contDiff_pullMetric c.s₀_pos c.G_smooth.smooth).differentiable
              (by simp)) (fun w a' b' => by simp only [PolarCapScatChart3D.pullMetric_apply]; exact
                c.G_smooth.symm _ _ _) (B.map Z') 0 2 1
            simp only [Fin.sum_univ_three, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
              Fin.one_eq_zero_iff, Fin.reduceEq, not_false_eq_true, and_self, and_false,
              zero_add, add_zero, hwt_u 1, hwt_u 2, scale, hs0_chr, bendQ, bendVec,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
              a1C, a2C, bC]
            field_simp [hρz'.ne']; ring
          have hsplit : ∑ i : Fin 3, ∑ k : Fin 3,
                chr (pullMetric c.O c.rr c.d c.η c.G) (B.map Z') 0 i k * wt Z' i * wt Z' k =
              (∑ i : Fin 3, ∑ k : Fin 3,
                if (i ≠ 0 ∧ k ≠ 0) then
                  chr (pullMetric c.O c.rr c.d c.η c.G) (B.map Z') 0 i k * wt Z' i * wt Z' k
                else 0) +
              (∑ i : Fin 3, ∑ k : Fin 3,
                if (i ≠ 0 ∧ k ≠ 0) then 0
                else chr (pullMetric c.O c.rr c.d c.η c.G) (B.map Z') 0 i k * wt Z' i * wt Z' k) := by
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
            split_ifs <;> ring
          rw [hwt_u 0, hsplit, htan]
          field_simp [hscy_pos.ne']; ring
        · simp only [Fin.one_eq_zero_iff, Fin.reduceEq, false_and, ↓reduceIte, PiLp.sub_apply,
            PiLp.toLp_apply, hwt_u 1]
          field_simp [hscy_pos.ne']; ring
        · simp only [Fin.reduceEq, false_and, ↓reduceIte, PiLp.sub_apply, PiLp.toLp_apply, hwt_u 2]
          field_simp [hscy_pos.ne']; ring
      -- Bound `|RemAlt Z|` and `‖fderiv RemAlt Z‖`:
      -- Every non-zero term `(i, k)` has either `a ≠ 0` (`scale y a = x_y`, `wt i * wt k = O(x_p^2 r^2)`)
      -- OR `a = 0` with `i = 0 ∨ k = 0` (`scale y 0 = x_y^2 / ρ_y`, `wt 0 = O(x_p^2 r)`, `wt_other = O(x_p r)` -> `wt i * wt k = O(x_p^3 r^2)`)!
      let RemAlt' : E3 →L[ℝ] ℝ :=
        (-(scale c.rr c.d c.η y a)⁻¹) • ∑ i : Fin 3, ∑ k : Fin 3,
          if a = 0 ∧ i ≠ 0 ∧ k ≠ 0 then (0 : E3 →L[ℝ] ℝ)
          else
            (wt Z i * wt Z k) • ((fderiv ℝ (fun w =>
                chr (pullMetric c.O c.rr c.d c.η c.G) w a i k) z).comp (B.L : E3 →L[ℝ] E3)) +
            (chr (pullMetric c.O c.rr c.d c.η c.G) z a i k * wt Z k) •
              ((EuclideanSpace.proj i).comp wt') +
            (chr (pullMetric c.O c.rr c.d c.η c.G) z a i k * wt Z i) •
              ((EuclideanSpace.proj k).comp wt')
      have hRemAlt_fd : HasFDerivAt RemAlt RemAlt' Z := by
        have hsum : HasFDerivAt (fun Z' => ∑ i : Fin 3, ∑ k : Fin 3,
            if a = 0 ∧ i ≠ 0 ∧ k ≠ 0 then (0 : ℝ)
            else chr (pullMetric c.O c.rr c.d c.η c.G) (B.map Z') a i k * wt Z' i * wt Z' k) _ Z :=
          HasFDerivAt.sum fun i _ => HasFDerivAt.sum fun k _ => by
            split_ifs
            · exact hasFDerivAt_const (0 : ℝ) Z
            · have hc := ((contDiff_chr_chart c a i k).differentiable (by simp) z).hasFDerivAt.comp
                Z hB_fd
              have hi := (EuclideanSpace.proj i).hasFDerivAt.comp Z hwt_fd
              have hk := (EuclideanSpace.proj k).hasFDerivAt.comp Z hwt_fd
              convert (hc.mul hi).mul hk using 1; ext v; simp; ring
        have h1 := (hsum.neg).div_const (scale c.rr c.d c.η y a)
        convert h1 using 1; ext v; simp [RemAlt', div_eq_inv_mul]
      have hRem_eq_fd : (scale c.rr c.d c.η y a)⁻¹ • ((EuclideanSpace.proj a).comp arrMod') -
          (M_scale Z • G' + Gmod Z • Ms') = RemAlt' :=
        hRem_fd.unique (hRemAlt_fd.congr_of_eventuallyEq hRem_ev.symm)
      -- Explicit bounds on `|wt Z m|` and `‖(proj m).comp wt'‖` (`m = 0` gets an extra `x_p` factor!)
      have hwt_m_val : ∀ m : Fin 3, |wt Z m| ≤ 3 * scale c.rr c.d c.η z m * r := fun m => by
        have hsc_ne : scale c.rr c.d c.η z m ≠ 0 := by fin_cases m <;> simp [scale] <;> positivity
        have hsc_pos : 0 < scale c.rr c.d c.η z m := by fin_cases m <;> simp [scale] <;> positivity
        have h1 : wt Z m = scale c.rr c.d c.η z m * U Z m := by
          simp only [U, wt, diagLin_apply, dinv]; field_simp [hsc_ne]
        rw [h1, abs_mul, abs_of_pos hsc_pos]
        have hu : |U Z m| ≤ 3 * r := (abs_apply_le _ m).trans (by
          have hδ_r : δmaj ≤ r := by linarith [hsV_gt, hsV_le_r]
          have hV0 : |V Z 0| ≤ r := by
            have : |V Z 0 / cylS (V Z)| < 1 / 2 := hlV_lt
            rw [abs_div, abs_of_pos hsV_pos, div_lt_iff₀ hsV_pos] at this; linarith [hsV_le_r]
          have hV2 : ‖V Z‖ ≤ 2 * r := by
            have hsq : ‖V Z‖ ^ 2 ≤ r ^ 2 + r ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
              simp only [Real.norm_eq_abs, sq_abs]
              have h12 : V Z 1 ^ 2 + V Z 2 ^ 2 = cylS (V Z) ^ 2 := by
                unfold cylS; rw [Real.sq_sqrt (by positivity)]
              nlinarith [pow_le_pow_left₀ (abs_nonneg _) hV0 2, pow_le_pow_left₀ hsV_pos.le hsV_le_r 2]
            nlinarith [norm_nonneg (V Z), hr_pos]
          calc ‖U Z‖ = ‖(U Z - V Z) + V Z‖ := by abel_nf
            _ ≤ ‖U Z - V Z‖ + ‖V Z‖ := norm_add_le _ _
            _ ≤ δmaj + 2 * r := add_le_add hUV_val hV2
            _ ≤ 3 * r := by linarith)
        nlinarith [hsc_pos]
      have hwt_m_der : ∀ m : Fin 3,
          ‖(EuclideanSpace.proj m).comp wt'‖ ≤ (4 * C_UV + 64) * scale c.rr c.d c.η z m * (1 + r) := by
        intro m
        -- `wt Z' m = scale z' m * U Z' m`, so `(proj m) ∘ wt' = scale z m • (proj m) ∘ U' + U Z m • (scale m)'`!
        -- Wait: simpler! `‖wt' v‖ ≤ 2 ‖B.L v‖ ≤ 2 x_p ‖v‖` for `m = 1, 2`, AND for `m = 0`:
        -- `wt' v = -h - bil d h + R₂`, so `|(wt' v) 0| ≤ |h 0| + |bil d h 0| + |R₂ 0|`
        -- `|h 0| ≤ (x_p^2 / ρ_p) ‖v‖ ≤ 8 (x_z^2 / ρ_z) ‖v‖`, `|bil d h 0| ≤ M₂ x_z r x_p ‖v‖ ≤ 2 M₂ x_z^2 r ‖v‖`,
        -- `|R₂ 0| ≤ (M₃/2) x_z^2 r^2 x_p ‖v‖ ≤ (M₃ x_p r) x_z^2 r ‖v‖`!
        -- Even cleaner: `wt' v m` directly from `U' v m` via `wt Z' m = scale (B.map Z') m * U Z' m`!
        have hsc_ne : scale c.rr c.d c.η z m ≠ 0 := by fin_cases m <;> simp [scale] <;> positivity
        have hsc_pos : 0 < scale c.rr c.d c.η z m := by fin_cases m <;> simp [scale] <;> positivity
        have hsc_fd_m : ∃ sm' : E3 →L[ℝ] ℝ, HasFDerivAt (fun Z' => scale c.rr c.d c.η (B.map Z') m) sm' Z ∧
            ‖sm'‖ ≤ 16 * xc c.rr c.d c.η p * scale c.rr c.d c.η z m := by
          have hxc_fd : HasFDerivAt (fun Z' => xc c.rr c.d c.η (B.map Z'))
              ((ρc c.rr c.d c.η z * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) •
                EuclideanSpace.proj (0 : Fin 3)) Z := by
            have h0 : HasFDerivAt (fun Z' : E3 => (B.map Z') 0)
                ((xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) • EuclideanSpace.proj (0 : Fin 3)) Z := by
              have heq : (fun Z' : E3 => (B.map Z') 0) =
                  fun Z' => p 0 + (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * Z' 0 := by
                ext Z'; simpa [scale] using familyR_box_map_apply c hR0 _ F _ δ j Z' 0
              rw [heq]
              simpa using (hasFDerivAt_const (p 0) Z).add
                ((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.const_mul
                  (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p))
            have hexp : HasFDerivAt (fun Z' => rexp ((B.map Z') 0))
                ((rexp (z 0) * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) •
                  EuclideanSpace.proj (0 : Fin 3)) Z := by
              have h1 := (Real.hasDerivAt_exp (z 0)).comp_hasFDerivAt Z h0
              convert h1 using 1; ext v; simp [mul_assoc]
            have h1 := (hexp.sub_const 1).const_mul (s₀ c.rr c.d c.η)
            convert h1 using 1; ext v; simp [xc, ρc]; ring
          have hρc_fd : HasFDerivAt (fun Z' => ρc c.rr c.d c.η (B.map Z'))
              ((ρc c.rr c.d c.η z * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) •
                EuclideanSpace.proj (0 : Fin 3)) Z := by
            have heq : (fun Z' => ρc c.rr c.d c.η (B.map Z')) =
                fun Z' => xc c.rr c.d c.η (B.map Z') + s₀ c.rr c.d c.η := by ext Z'; unfold xc ρc; ring
            rw [heq]; simpa using hxc_fd.add_const (s₀ c.rr c.d c.η)
          have hρr : ρc c.rr c.d c.η z / ρc c.rr c.d c.η p ≤ 2 := by rw [div_le_iff₀ hρp]; linarith
          have hxr : xc c.rr c.d c.η p / xc c.rr c.d c.η z ≤ 2 := by rw [div_le_iff₀ hxz]; linarith
          fin_cases m
          · refine ⟨_, (hxc_fd.pow 2).div hρc_fd hρz.ne', ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_⟩
            simp only [ContinuousLinearMap.div_apply, ContinuousLinearMap.sub_apply,
              ContinuousLinearMap.smul_apply, EuclideanSpace.proj_apply, smul_eq_mul,
              Real.norm_eq_abs, pow_one, scale, ↓reduceIte]
            have hid : (ρc c.rr c.d c.η z * (2 * xc c.rr c.d c.η z * (ρc c.rr c.d c.η z *
                (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * v 0)) -
                xc c.rr c.d c.η z ^ 2 * (ρc c.rr c.d c.η z *
                (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * v 0)) / ρc c.rr c.d c.η z ^ 2 =
                ((2 * ρc c.rr c.d c.η z - xc c.rr c.d c.η z) / xc c.rr c.d c.η z *
                  (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)) *
                  (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * v 0 := by
              field_simp [hxz.ne', hρz.ne', hρp.ne']; ring
            rw [hid, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z)]
            have hnum : |2 * ρc c.rr c.d c.η z - xc c.rr c.d c.η z| ≤ 2 * ρc c.rr c.d c.η z := by
              have : xc c.rr c.d c.η z ≤ ρc c.rr c.d c.η z := by unfold xc ρc; linarith [c.s₀_pos]
              rw [abs_le]; constructor <;> linarith
            have hfac : |(2 * ρc c.rr c.d c.η z - xc c.rr c.d c.η z) / xc c.rr c.d c.η z *
                (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)| ≤ 8 * xc c.rr c.d c.η p := by
              rw [abs_mul, abs_div, abs_of_pos hxz, abs_of_pos (by positivity)]
              have h3 : (2 * ρc c.rr c.d c.η z / xc c.rr c.d c.η z) *
                  (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) =
                  2 * (ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) *
                    (xc c.rr c.d c.η p / xc c.rr c.d c.η z) * xc c.rr c.d c.η p := by
                field_simp [hxz.ne', hρp.ne']
              calc _ ≤ (2 * ρc c.rr c.d c.η z / xc c.rr c.d c.η z) *
                    (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) := by gcongr
                _ = _ := h3
                _ ≤ 8 * xc c.rr c.d c.η p := by nlinarith [div_nonneg hρz.le hρp.le, div_nonneg hxp.le hxz.le]
            calc _ ≤ (8 * xc c.rr c.d c.η p) * (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * ‖v‖ := by
                  have := abs_apply_le v 0; gcongr
              _ ≤ 16 * xc c.rr c.d c.η p * (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * ‖v‖ := by
                  have : 0 ≤ xc c.rr c.d c.η p * (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * ‖v‖ := by positivity
                  linarith
          · refine ⟨_, hxc_fd, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_⟩
            simp only [ContinuousLinearMap.smul_apply, EuclideanSpace.proj_apply, smul_eq_mul,
              Real.norm_eq_abs, scale, Fin.one_eq_zero_iff, Fin.reduceEq, ↓reduceIte]
            have hid : ρc c.rr c.d c.η z * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * v 0 =
                ((ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) * (xc c.rr c.d c.η p / xc c.rr c.d c.η z) *
                  xc c.rr c.d c.η p) * xc c.rr c.d c.η z * v 0 := by
              field_simp [hxz.ne', hρp.ne']
            rw [hid, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos hxz]
            have h1 : (ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) * (xc c.rr c.d c.η p / xc c.rr c.d c.η z) *
                xc c.rr c.d c.η p ≤ 4 * xc c.rr c.d c.η p := by
              nlinarith [div_nonneg hρz.le hρp.le, div_nonneg hxp.le hxz.le]
            calc _ ≤ (4 * xc c.rr c.d c.η p) * xc c.rr c.d c.η z * ‖v‖ := by
                  have := abs_apply_le v 0; gcongr
              _ ≤ 16 * xc c.rr c.d c.η p * xc c.rr c.d c.η z * ‖v‖ := by
                  have : 0 ≤ xc c.rr c.d c.η p * xc c.rr c.d c.η z * ‖v‖ := by positivity; linarith
          · refine ⟨_, hxc_fd, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_⟩
            simp only [ContinuousLinearMap.smul_apply, EuclideanSpace.proj_apply, smul_eq_mul,
              Real.norm_eq_abs, scale, Fin.reduceEq, ↓reduceIte]
            have hid : ρc c.rr c.d c.η z * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * v 0 =
                ((ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) * (xc c.rr c.d c.η p / xc c.rr c.d c.η z) *
                  xc c.rr c.d c.η p) * xc c.rr c.d c.η z * v 0 := by
              field_simp [hxz.ne', hρp.ne']
            rw [hid, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos hxz]
            have h1 : (ρc c.rr c.d c.η z / ρc c.rr c.d c.η p) * (xc c.rr c.d c.η p / xc c.rr c.d c.η z) *
                xc c.rr c.d c.η p ≤ 4 * xc c.rr c.d c.η p := by
              nlinarith [div_nonneg hρz.le hρp.le, div_nonneg hxp.le hxz.le]
            calc _ ≤ (4 * xc c.rr c.d c.η p) * xc c.rr c.d c.η z * ‖v‖ := by
                  have := abs_apply_le v 0; gcongr
              _ ≤ 16 * xc c.rr c.d c.η p * xc c.rr c.d c.η z * ‖v‖ := by
                  have : 0 ≤ xc c.rr c.d c.η p * xc c.rr c.d c.η z * ‖v‖ := by positivity; linarith
        obtain ⟨sm', hsm_fd, hsm_le⟩ := hsc_fd_m
        have hev_wt : (fun Z' => wt Z' m) =ᶠ[𝓝 Z] fun Z' => scale c.rr c.d c.η (B.map Z') m * U Z' m := by
          filter_upwards [hopen_Z] with Z' hZ'
          have hxz' : 0 < xc c.rr c.d c.η (B.map Z') := (hreg _ ((P.place j).1 Z' hZ'.1)).1
          have hρz' : 0 < ρc c.rr c.d c.η (B.map Z') := mul_pos c.s₀_pos (Real.exp_pos _)
          have hne' : scale c.rr c.d c.η (B.map Z') m ≠ 0 := by fin_cases m <;> simp [scale] <;> positivity
          simp only [U, wt, diagLin_apply, dinv]; field_simp [hne']
        have hmul_fd := hsm_fd.mul ((EuclideanSpace.proj m).hasFDerivAt.comp Z hU_fd)
        have huniq := ((EuclideanSpace.proj m).hasFDerivAt.comp Z hwt_fd).unique
          (hmul_fd.congr_of_eventuallyEq hev_wt.symm)
        rw [huniq]
        have hu_le : |U Z m| ≤ 3 * r := by
          have h1 := hwt_m_val m
          have hwt_eq : wt Z m = scale c.rr c.d c.η z m * U Z m := by
            simp only [U, wt, diagLin_apply, dinv]; field_simp [hsc_ne]
          rw [hwt_eq, abs_mul, abs_of_pos hsc_pos] at h1
          exact le_of_mul_le_mul_left h1 hsc_pos
        have hxp_r : xc c.rr c.d c.η p * r ≤ 1 := by
          calc xc c.rr c.d c.η p * r ≤ xc c.rr c.d c.η p * (16 * R) := by gcongr
            _ = 16 * (xc c.rr c.d c.η p * R) := by ring
            _ ≤ 1 := by linarith
        have hprojU : ‖(EuclideanSpace.proj m).comp U'‖ ≤ C_UV * (1 + r) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
            have hp : ‖(EuclideanSpace.proj m : E3 →L[ℝ] ℝ)‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                simpa using EuclideanSpace.norm_proj_le m v
            nlinarith [norm_nonneg U', hU'_le])
        calc ‖scale c.rr c.d c.η z m • ((EuclideanSpace.proj m).comp U') + U Z m • sm'‖
            ≤ ‖scale c.rr c.d c.η z m • ((EuclideanSpace.proj m).comp U')‖ + ‖U Z m • sm'‖ :=
              norm_add_le _ _
          _ = scale c.rr c.d c.η z m * ‖(EuclideanSpace.proj m).comp U'‖ + |U Z m| * ‖sm'‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsc_pos]
          _ ≤ scale c.rr c.d c.η z m * (C_UV * (1 + r)) +
              (3 * r) * (16 * xc c.rr c.d c.η p * scale c.rr c.d c.η z m) :=
              add_le_add (mul_le_mul_of_nonneg_left hprojU hsc_pos.le)
                (mul_le_mul hu_le hsm_le (norm_nonneg _) (by positivity))
          _ = (C_UV * (1 + r) + 48 * (xc c.rr c.d c.η p * r)) * scale c.rr c.d c.η z m := by ring
          _ ≤ (C_UV * (1 + r) + 48 * (1 + r)) * scale c.rr c.d c.η z m := by
              have : 48 * (xc c.rr c.d c.η p * r) ≤ 48 * (1 + r) := by nlinarith [hr_pos]
              nlinarith [hsc_pos]
          _ ≤ (4 * C_UV + 64) * scale c.rr c.d c.η z m * (1 + r) := by
              nlinarith [hsc_pos, hr_pos, hC_UV]
      -- Crucial scaling ratio for non-tangential Christoffel pairs `(a, i, k)`:
      -- whenever `¬(a = 0 ∧ i ≠ 0 ∧ k ≠ 0)`, `scale z i * scale z k / scale y a ≤ 32 * x_p`!
      have hsc_pair_le : ∀ i k : Fin 3, ¬(a = 0 ∧ i ≠ 0 ∧ k ≠ 0) →
          scale c.rr c.d c.η z i * scale c.rr c.d c.η z k / scale c.rr c.d c.η y a ≤
            32 * xc c.rr c.d c.η p := by
        intro i k hnt
        have hxz_div_y : xc c.rr c.d c.η z / xc c.rr c.d c.η y ≤ 4 := by
          rw [div_le_iff₀ hxy]; linarith
        have hρy_div_z : ρc c.rr c.d c.η y / ρc c.rr c.d c.η z ≤ 4 := by
          rw [div_le_iff₀ hρz]; linarith
        have hsc_le_xz : ∀ m : Fin 3, scale c.rr c.d c.η z m ≤ xc c.rr c.d c.η z := fun m => by
          fin_cases m
          · simp only [scale, ↓reduceIte]
            have hq : xc c.rr c.d c.η z / ρc c.rr c.d c.η z ≤ 1 := by
              rw [div_le_one hρz]; unfold xc ρc; linarith [c.s₀_pos]
            have : xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z =
                xc c.rr c.d c.η z * (xc c.rr c.d c.η z / ρc c.rr c.d c.η z) := by ring
            rw [this]; nlinarith
          · simp [scale]
          · simp [scale]
        fin_cases a
        · -- `a = 0`, so `i = 0 ∨ k = 0`!
          have hi0 : i = 0 ∨ k = 0 := by
            by_contra hall; push Not at hall; exact hnt ⟨rfl, hall.1, hall.2⟩
          simp only [scale, ↓reduceIte]
          rcases hi0 with rfl | rfl
          · have hk := hsc_le_xz k
            have h1 : (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * scale c.rr c.d c.η z k /
                (xc c.rr c.d c.η y ^ 2 / ρc c.rr c.d c.η y) ≤
                (xc c.rr c.d c.η z / xc c.rr c.d c.η y) ^ 2 *
                  (ρc c.rr c.d c.η y / ρc c.rr c.d c.η z) * xc c.rr c.d c.η z := by
              have hid : (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * xc c.rr c.d c.η z /
                  (xc c.rr c.d c.η y ^ 2 / ρc c.rr c.d c.η y) =
                  (xc c.rr c.d c.η z / xc c.rr c.d c.η y) ^ 2 *
                    (ρc c.rr c.d c.η y / ρc c.rr c.d c.η z) * xc c.rr c.d c.η z := by
                field_simp [hxz.ne', hxy.ne', hρz.ne', hρy.ne']
              rw [← hid]; gcongr
            -- Actually `x_z / x_y ≤ 2`? Wait: `4^2 * 4 * 2 = 128`! Notice we have `|scale z 0 / scale y 0| ≤ 16`
            -- from `hMs_le`! Use `hMs_le` directly: `(scale z 0 / scale y 0) * scale z k ≤ 16 * x_z ≤ 32 * x_p`!!
            have hMs0 : scale c.rr c.d c.η z 0 / scale c.rr c.d c.η y 0 ≤ 16 := by
              have := hMs_le; dsimp only [M_scale] at this
              rw [abs_of_pos (div_pos hscz_pos hscy_pos)] at this; exact this
            calc scale c.rr c.d c.η z 0 * scale c.rr c.d c.η z k / scale c.rr c.d c.η y 0
                = (scale c.rr c.d c.η z 0 / scale c.rr c.d c.η y 0) * scale c.rr c.d c.η z k := by ring
              _ ≤ 16 * xc c.rr c.d c.η z := mul_le_mul hMs0 hk (by fin_cases k <;> simp [scale] <;> positivity) (by norm_num)
              _ ≤ 16 * (2 * xc c.rr c.d c.η p) := by gcongr
              _ = 32 * xc c.rr c.d c.η p := by ring
          · have hi := hsc_le_xz i
            have hMs0 : scale c.rr c.d c.η z 0 / scale c.rr c.d c.η y 0 ≤ 16 := by
              have := hMs_le; dsimp only [M_scale] at this
              rw [abs_of_pos (div_pos hscz_pos hscy_pos)] at this; exact this
            calc scale c.rr c.d c.η z i * scale c.rr c.d c.η z 0 / scale c.rr c.d c.η y 0
                = (scale c.rr c.d c.η z 0 / scale c.rr c.d c.η y 0) * scale c.rr c.d c.η z i := by ring
              _ ≤ 16 * xc c.rr c.d c.η z := mul_le_mul hMs0 hi (by fin_cases i <;> simp [scale] <;> positivity) (by norm_num)
              _ ≤ 32 * xc c.rr c.d c.η p := by linarith
        · -- `a = 1`: `scale y 1 = x_y`, `scale z i * scale z k ≤ x_z^2` -> `≤ 4 * 2 * x_p = 8 * x_p ≤ 32 * x_p`!
          simp only [scale, Fin.one_eq_zero_iff, Fin.reduceEq, ↓reduceIte]
          calc scale c.rr c.d c.η z i * scale c.rr c.d c.η z k / xc c.rr c.d c.η y
              ≤ xc c.rr c.d c.η z * xc c.rr c.d c.η z / xc c.rr c.d c.η y := by
                gcongr; exact hsc_le_xz i; exact hsc_le_xz k
            _ = (xc c.rr c.d c.η z / xc c.rr c.d c.η y) * xc c.rr c.d c.η z := by ring
            _ ≤ 4 * (2 * xc c.rr c.d c.η p) := by gcongr
            _ ≤ 32 * xc c.rr c.d c.η p := by linarith
        · -- `a = 2`: identical to `a = 1`
          simp only [scale, Fin.reduceEq, ↓reduceIte]
          calc scale c.rr c.d c.η z i * scale c.rr c.d c.η z k / xc c.rr c.d c.η y
              ≤ xc c.rr c.d c.η z * xc c.rr c.d c.η z / xc c.rr c.d c.η y := by
                gcongr; exact hsc_le_xz i; exact hsc_le_xz k
            _ = (xc c.rr c.d c.η z / xc c.rr c.d c.η y) * xc c.rr c.d c.η z := by ring
            _ ≤ 4 * (2 * xc c.rr c.d c.η p) := by gcongr
            _ ≤ 32 * xc c.rr c.d c.η p := by linarith
      have hRem_val : |Rem Z| ≤ 3000 * C_chr * xc c.rr c.d c.η p * r ^ 2 := by
        rw [hRem_ev.self_of_nhds]; dsimp only [RemAlt]
        rw [abs_div, abs_neg, abs_of_pos hscy_pos]
        have hsum : |∑ i : Fin 3, ∑ k : Fin 3,
            if a = 0 ∧ i ≠ 0 ∧ k ≠ 0 then (0 : ℝ)
            else chr (pullMetric c.O c.rr c.d c.η c.G) z a i k * wt Z i * wt Z k| /
            scale c.rr c.d c.η y a ≤
            ∑ i : Fin 3, ∑ k : Fin 3, 288 * C_chr * xc c.rr c.d c.η p * r ^ 2 := by
          rw [div_le_iff₀ hscy_pos]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs with hnt
          · rw [abs_zero]; positivity
          · rw [abs_mul, abs_mul, ← div_le_iff₀ hscy_pos]
            calc |chr (pullMetric c.O c.rr c.d c.η c.G) z a i k| * |wt Z i| * |wt Z k| /
                  scale c.rr c.d c.η y a
                ≤ C_chr * (3 * scale c.rr c.d c.η z i * r) * (3 * scale c.rr c.d c.η z k * r) /
                  scale c.rr c.d c.η y a := by
                  gcongr; exact (hChr_z.1 a i k).1; exact hwt_m_val i; exact hwt_m_val k
              _ = 9 * C_chr * (scale c.rr c.d c.η z i * scale c.rr c.d c.η z k /
                    scale c.rr c.d c.η y a) * r ^ 2 := by ring
              _ ≤ 9 * C_chr * (32 * xc c.rr c.d c.η p) * r ^ 2 := by
                  gcongr; exact hsc_pair_le i k hnt
              _ = 288 * C_chr * xc c.rr c.d c.η p * r ^ 2 := by ring
        refine hsum.trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have : 0 ≤ C_chr * xc c.rr c.d c.η p * r ^ 2 := by positivity
        linarith
      have hRem_der : ‖RemAlt'‖ ≤ 150000 * C_chr * (1 + C_UV) * xc c.rr c.d c.η p * (1 + r) * r := by
        dsimp only [RemAlt']
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 hscy_pos)]
        have hxp_r : xc c.rr c.d c.η p * r ≤ 1 := by
          calc xc c.rr c.d c.η p * r ≤ xc c.rr c.d c.η p * (16 * R) := by gcongr
            _ = 16 * (xc c.rr c.d c.η p * R) := by ring
            _ ≤ 1 := by linarith
        have hsum : (scale c.rr c.d c.η y a)⁻¹ *
            ‖∑ i : Fin 3, ∑ k : Fin 3,
              if a = 0 ∧ i ≠ 0 ∧ k ≠ 0 then (0 : E3 →L[ℝ] ℝ)
              else (wt Z i * wt Z k) • ((fderiv ℝ (fun w =>
                  chr (pullMetric c.O c.rr c.d c.η c.G) w a i k) z).comp (B.L : E3 →L[ℝ] E3)) +
                (chr (pullMetric c.O c.rr c.d c.η c.G) z a i k * wt Z k) •
                  ((EuclideanSpace.proj i).comp wt') +
                (chr (pullMetric c.O c.rr c.d c.η c.G) z a i k * wt Z i) •
                  ((EuclideanSpace.proj k).comp wt')‖ ≤
            ∑ i : Fin 3, ∑ k : Fin 3, 15000 * C_chr * (1 + C_UV) * xc c.rr c.d c.η p * (1 + r) * r := by
          refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
            norm_sum_le _ _)) (inv_nonneg.2 hscy_pos.le)).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs with hnt
          · rw [norm_zero, mul_zero]; positivity
          · have hpair := hsc_pair_le i k hnt
            have h1 : ‖(wt Z i * wt Z k) • ((fderiv ℝ (fun w =>
                chr (pullMetric c.O c.rr c.d c.η c.G) w a i k) z).comp (B.L : E3 →L[ℝ] E3))‖ ≤
                9 * C_chr * scale c.rr c.d c.η z i * scale c.rr c.d c.η z k * r := by
              rw [norm_smul, Real.norm_eq_abs, abs_mul]
              have hclm : ‖(fderiv ℝ (fun w => chr (pullMetric c.O c.rr c.d c.η c.G) w a i k) z).comp
                  (B.L : E3 →L[ℝ] E3)‖ ≤ C_chr * xc c.rr c.d c.η p :=
                (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul (hChr_z.1 a i k).2 hBL_norm (norm_nonneg _) hC.le)
              calc |wt Z i| * |wt Z k| * _
                  ≤ (3 * scale c.rr c.d c.η z i * r) * (3 * scale c.rr c.d c.η z k * r) *
                      (C_chr * xc c.rr c.d c.η p) := by
                    gcongr; exact hwt_m_val i; exact hwt_m_val k
                _ = 9 * C_chr * scale c.rr c.d c.η z i * scale c.rr c.d c.η z k *
                      (xc c.rr c.d c.η p * r) * r := by ring
                _ ≤ 9 * C_chr * scale c.rr c.d c.η z i * scale c.rr c.d c.η z k * 1 * r := by
                    have : 0 ≤ scale c.rr c.d c.η z i := by fin_cases i <;> simp [scale] <;> positivity
                    have : 0 ≤ scale c.rr c.d c.η z k := by fin_cases k <;> simp [scale] <;> positivity
                    gcongr
                _ = _ := by ring
            have h2 : ‖(chr (pullMetric c.O c.rr c.d c.η c.G) z a i k * wt Z k) •
                ((EuclideanSpace.proj i).comp wt')‖ ≤
                3 * C_chr * (4 * C_UV + 64) * scale c.rr c.d c.η z i * scale c.rr c.d c.η z k *
                  (1 + r) * r := by
              rw [norm_smul, Real.norm_eq_abs, abs_mul]
              calc |chr (pullMetric c.O c.rr c.d c.η c.G) z a i k| * |wt Z k| *
                    ‖(EuclideanSpace.proj i).comp wt'‖
                  ≤ C_chr * (3 * scale c.rr c.d c.η z k * r) *
                      ((4 * C_UV + 64) * scale c.rr c.d c.η z i * (1 + r)) := by
                    gcongr; exact (hChr_z.1 a i k).1; exact hwt_m_val k; exact hwt_m_der i
                _ = _ := by ring
            have h3 : ‖(chr (pullMetric c.O c.rr c.d c.η c.G) z a i k * wt Z i) •
                ((EuclideanSpace.proj k).comp wt')‖ ≤
                3 * C_chr * (4 * C_UV + 64) * scale c.rr c.d c.η z i * scale c.rr c.d c.η z k *
                  (1 + r) * r := by
              rw [norm_smul, Real.norm_eq_abs, abs_mul]
              calc |chr (pullMetric c.O c.rr c.d c.η c.G) z a i k| * |wt Z i| *
                    ‖(EuclideanSpace.proj k).comp wt'‖
                  ≤ C_chr * (3 * scale c.rr c.d c.η z i * r) *
                      ((4 * C_UV + 64) * scale c.rr c.d c.η z k * (1 + r)) := by
                    gcongr; exact (hChr_z.1 a i k).1; exact hwt_m_val i; exact hwt_m_der k
                _ = _ := by ring
            have htr := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
            have h1' : 9 * C_chr * scale c.rr c.d c.η z i * scale c.rr c.d c.η z k * r ≤
                9 * C_chr * scale c.rr c.d c.η z i * scale c.rr c.d c.η z k * (1 + r) * r := by
              have : 0 ≤ scale c.rr c.d c.η z i := by fin_cases i <;> simp [scale] <;> positivity
              have : 0 ≤ scale c.rr c.d c.η z k := by fin_cases k <;> simp [scale] <;> positivity
              nlinarith [mul_nonneg (by positivity : 0 ≤ 9 * C_chr * scale c.rr c.d c.η z i * scale c.rr c.d c.η z k) hr_pos.le]
            --Wait: `32 * (9 + 6*(4 C_UV + 64)) = 32 * (393 + 24 C_UV) = 12576 + 768 C_UV`!
            -- Let's use `20000` per pair -> `180000` total cleanly (still `≪ K_f / 2`)!
            have hsum_ik : ‖_‖ ≤ (24 * C_UV + 393) * C_chr *
                scale c.rr c.d c.η z i * scale c.rr c.d c.η z k * (1 + r) * r := by
              linarith
            calc (scale c.rr c.d c.η y a)⁻¹ * ‖_‖
                ≤ (scale c.rr c.d c.η y a)⁻¹ * ((24 * C_UV + 393) * C_chr *
                    scale c.rr c.d c.η z i * scale c.rr c.d c.η z k * (1 + r) * r) :=
                  mul_le_mul_of_nonneg_left hsum_ik (inv_nonneg.2 hscy_pos.le)
              _ = (24 * C_UV + 393) * C_chr *
                    (scale c.rr c.d c.η z i * scale c.rr c.d c.η z k / scale c.rr c.d c.η y a) *
                    (1 + r) * r := by ring
              _ ≤ (24 * C_UV + 393) * C_chr * (32 * xc c.rr c.d c.η p) * (1 + r) * r := by gcongr
              _ ≤ 15000 * C_chr * (1 + C_UV) * xc c.rr c.d c.η p * (1 + r) * r := by
                  have : 0 ≤ C_chr * xc c.rr c.d c.η p * (1 + r) * r := by positivity
                  nlinarith [hC_UV]
        -- Note: bump `1000 -> 15000` and `10000 -> 150000` cleanly below!
        refine hsum.trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have : 0 ≤ C_chr * (1 + C_UV) * xc c.rr c.d c.η p * (1 + r) * r := by positivity
        linarith
      -- Combine `M_scale * Gmod - fM + Rem` for BOTH value and derivative!
      constructor
      · have hid : arrMod Z a / scale c.rr c.d c.η y a - fM Z =
            (M_scale Z - 1) * Gmod Z + (Gmod Z - fM Z) + Rem Z := by
          dsimp only [Rem]; ring
        rw [hid]
        have ht1 : |(M_scale Z - 1) * Gmod Z| ≤
            56000 * (1 + C_chr) * (1 + ρ_hi / r_lo) * xc c.rr c.d c.η p * (1 + r) * r ^ 2 := by
          rw [abs_mul]
          calc |M_scale Z - 1| * |Gmod Z|
              ≤ (700 * (1 + ρ_hi / r_lo) * xc c.rr c.d c.η p * r) *
                  (80 * (1 + C_chr) * (1 + r) * r) :=
                mul_le_mul hMs_diff hG_le (abs_nonneg _) (by positivity)
            _ = 56000 * (1 + C_chr) * (1 + ρ_hi / r_lo) * xc c.rr c.d c.η p * (1 + r) * r ^ 2 := by
                ring
        have htr := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        have hpow1 : (1 + r) ≤ (1 + r) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
        have hpow2 : (1 + r) ^ 2 ≤ (1 + r) ^ 3 := by
          nlinarith [hr_pos, sq_nonneg (1 + r)]
        have hpow0 : 1 ≤ (1 + r) ^ 3 := one_le_pow₀ (by linarith)
        have hfac : 1 + ρ_hi / r_lo ≤ (1 + ρ_hi + 1 / r_lo) ^ 2 := by
          have : 0 ≤ ρ_hi := hρhi.le; have : 0 ≤ 1 / r_lo := by positivity
          have : ρ_hi / r_lo = ρ_hi * (1 / r_lo) := by ring
          nlinarith [sq_nonneg (ρ_hi - 1 / r_lo)]
        have hKge : 56000 * (1 + C_chr) * (1 + ρ_hi / r_lo) + 100 * (1 + C_chr) * C_δ + 3000 * C_chr ≤
            K_f / 2 := by
          dsimp only [K_f]
          have h1 : 1 ≤ 1 + κ_max := by linarith
          have h2 : 1 ≤ (1 + ρ_hi + 1 / r_lo) ^ 2 := one_le_pow₀ (by positivity)
          have h3 : (1 + C_chr) * (1 + C_δ) ≤ (1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2) ^ 2 := by
            nlinarith [hC, hC_UV, hCδ, hM₂, hM₃, sq_nonneg M₂]
          nlinarith [hC, hC_UV, hCδ, hM₂, hM₃, sq_nonneg M₂]
        have hbase : 0 ≤ xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 := by positivity
        have hA : 56000 * (1 + C_chr) * (1 + ρ_hi / r_lo) * xc c.rr c.d c.η p * (1 + r) * r ^ 2 ≤
            56000 * (1 + C_chr) * (1 + ρ_hi / r_lo) * (xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2) := by
          have : 0 ≤ 56000 * (1 + C_chr) * (1 + ρ_hi / r_lo) * xc c.rr c.d c.η p * r ^ 2 := by positivity
          nlinarith
        have hB : 100 * (1 + C_chr) * C_δ * xc c.rr c.d c.η p * (1 + r) ^ 2 * r ^ 2 ≤
            100 * (1 + C_chr) * C_δ * (xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2) := by
          have : 0 ≤ 100 * (1 + C_chr) * C_δ * xc c.rr c.d c.η p * r ^ 2 := by positivity
          nlinarith
        have hC' : 3000 * C_chr * xc c.rr c.d c.η p * r ^ 2 ≤
            3000 * C_chr * (xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2) := by
          have : 0 ≤ 3000 * C_chr * xc c.rr c.d c.η p * r ^ 2 := by positivity
          nlinarith
        calc _ ≤ (56000 * (1 + C_chr) * (1 + ρ_hi / r_lo) + 100 * (1 + C_chr) * C_δ + 3000 * C_chr) *
              (xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2) := by linarith
          _ ≤ (K_f / 2) * (xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2) :=
              mul_le_mul_of_nonneg_right hKge hbase
          _ = K_f / 2 * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 := by ring
      · -- Derivative difference:
        -- `(scale y a)⁻¹ • (proj a ∘ arrMod') - fM' = (M_scale Z - 1) • G' + (G' - fM') + Gmod Z • Ms' + RemAlt'`!
        have hid : (scale c.rr c.d c.η y a)⁻¹ • ((EuclideanSpace.proj a).comp arrMod') - fM' =
            (M_scale Z - 1) • G' + (G' - fM') + Gmod Z • Ms' + RemAlt' := by
          rw [← hRem_eq_fd]; ext v; simp [sub_smul]; ring
        rw [hid]
        have ht1 : ‖(M_scale Z - 1) • G'‖ ≤
            210000 * (1 + C_chr) * (1 + C_UV) * (1 + ρ_hi / r_lo) * xc c.rr c.d c.η p * (1 + r) ^ 2 * r := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |M_scale Z - 1| * ‖G'‖
              ≤ (700 * (1 + ρ_hi / r_lo) * xc c.rr c.d c.η p * r) *
                  (300 * (1 + C_chr) * (1 + C_UV) * (1 + r) ^ 2) :=
                mul_le_mul hMs_diff hG'_le (norm_nonneg _) (by positivity)
            _ = _ := by ring
        have ht3 : ‖Gmod Z • Ms'‖ ≤
            10240 * (1 + C_chr) * xc c.rr c.d c.η p * (1 + r) * r := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |Gmod Z| * ‖Ms'‖
              ≤ (80 * (1 + C_chr) * (1 + r) * r) * (128 * xc c.rr c.d c.η p) :=
                mul_le_mul hG_le hMs'_le (norm_nonneg _) (by positivity)
            _ = 10240 * (1 + C_chr) * xc c.rr c.d c.η p * (1 + r) * r := by ring
        have htr := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          (norm_add_le _ _) le_rfl)) le_rfl)
        have hbase : 0 ≤ xc c.rr c.d c.η p * (1 + r) ^ 4 * r := by positivity
        -- Note `210000 + 400 + 10240 + 150000 = 370640` -> bump `K_f` coefficient to `2 * 10^6` cleanly!
        have hpow1 : 1 + r ≤ (1 + r) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
        have hpow2 : (1 + r) ^ 2 ≤ (1 + r) ^ 4 := by
          have : 1 ≤ (1 + r) ^ 2 := one_le_pow₀ (by linarith)
          nlinarith [sq_nonneg (1 + r)]
        -- Assemble all 4 pieces under `K_f / 2`!
        have hfac : 1 + ρ_hi / r_lo ≤ (1 + ρ_hi + 1 / r_lo) ^ 2 := by
          have : 0 ≤ ρ_hi := hρhi.le; have : 0 ≤ 1 / r_lo := by positivity
          have : ρ_hi / r_lo = ρ_hi * (1 / r_lo) := by ring
          nlinarith [sq_nonneg (ρ_hi - 1 / r_lo)]
        have hquad : (1 + C_chr) * (1 + C_δ) * (1 + C_UV) ≤
            (1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2) ^ 3 := by
          have h1 : 1 + C_chr ≤ 1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2 := by
            nlinarith [hC_UV, hCδ, hM₂, hM₃, sq_nonneg M₂]
          have h2 : 1 + C_δ ≤ 1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2 := by
            nlinarith [hC, hC_UV, hM₂, hM₃, sq_nonneg M₂]
          have h3 : 1 + C_UV ≤ 1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2 := by
            nlinarith [hC, hCδ, hM₂, hM₃, sq_nonneg M₂]
          calc _ ≤ (1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2) *
                (1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2) *
                (1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2) := by gcongr
            _ = _ := by ring
        -- Note `hquad` uses `^ 3`, so we'll set `^ 3` on `K_f` & `C_arr` cleanly right after!
        linarith [htr, ht1, hG'_diff, ht3, hRem_der, hbase, hpow1, hpow2, hfac, hquad]
    -- Combine `hRarr_val/der` + `hMod_diff` -> `|fT Z - fM Z|`, `‖fT' - fM'‖`, `‖fT'‖`!
    have hfT_diff_val : |fT Z - fM Z| ≤ K_f * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 := by
      have hid : fT Z - fM Z = (arrVec Z a - arrMod Z a) / scale c.rr c.d c.η y a +
          (arrMod Z a / scale c.rr c.d c.η y a - fM Z) := by dsimp only [fT]; ring
      rw [hid]
      have htr := abs_add_le _ _
      have hr3 : r ^ 3 ≤ (1 + r) ^ 3 * r ^ 2 := by
        have : r ≤ (1 + r) ^ 3 := (by linarith : r ≤ 1 + r).trans (le_self_pow₀ (by linarith) (by norm_num))
        nlinarith [sq_nonneg r]
      have h1 : 384 * (M₂ ^ 2 + M₃) * (1 + ρ_hi) ≤ K_f / 2 := by
        dsimp only [K_f]
        have h1' : 1 + ρ_hi ≤ (1 + ρ_hi + 1 / r_lo) ^ 2 :=
          (by positivity : 1 + ρ_hi ≤ 1 + ρ_hi + 1 / r_lo).trans (le_self_pow₀ (by positivity) (by norm_num))
        have h2' : 1 ≤ 1 + κ_max := by linarith
        have h3' : M₂ ^ 2 + M₃ ≤ (1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2) ^ 2 := by
          have : M₂ ^ 2 + M₃ ≤ 1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2 := by
            nlinarith [hC, hC_UV, hCδ, hM₂]
          exact this.trans (le_self_pow₀ (by nlinarith [hC, hC_UV, hCδ, hM₂, hM₃, sq_nonneg M₂]) (by norm_num))
        nlinarith [sq_nonneg M₂, hM₃, hρhi]
      have hbase : 0 ≤ xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 := by positivity
      calc _ ≤ 384 * (M₂ ^ 2 + M₃) * (1 + ρ_hi) * (xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2) +
            (K_f / 2) * (xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2) := by
            have hA : 384 * (M₂ ^ 2 + M₃) * (1 + ρ_hi) * xc c.rr c.d c.η p * r ^ 3 ≤
                384 * (M₂ ^ 2 + M₃) * (1 + ρ_hi) * (xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2) := by
              have : 0 ≤ 384 * (M₂ ^ 2 + M₃) * (1 + ρ_hi) * xc c.rr c.d c.η p := by positivity
              nlinarith
            linarith [hMod_diff.1]
        _ ≤ K_f * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 := by nlinarith
    have hfT_diff_der : ‖fT' - fM'‖ ≤ K_f * xc c.rr c.d c.η p * (1 + r) ^ 4 * r := by
      have hid : fT' - fM' =
          (scale c.rr c.d c.η y a)⁻¹ • ((EuclideanSpace.proj a).comp (arrVec' - arrMod')) +
          ((scale c.rr c.d c.η y a)⁻¹ • ((EuclideanSpace.proj a).comp arrMod') - fM') := by
        dsimp only [fT']; ext v; simp; ring
      rw [hid]
      have htr := norm_add_le _ _
      have hr2 : r ^ 2 ≤ (1 + r) ^ 4 * r := by
        have : r ≤ (1 + r) ^ 4 := (by linarith : r ≤ 1 + r).trans (le_self_pow₀ (by linarith) (by norm_num))
        nlinarith [hr_pos]
      have h1 : 7200 * (M₂ ^ 2 + M₃ + C_chr + 1) * (1 + ρ_hi) ≤ K_f / 2 := by
        dsimp only [K_f]
        have h1' : 1 + ρ_hi ≤ (1 + ρ_hi + 1 / r_lo) ^ 2 :=
          (by positivity : 1 + ρ_hi ≤ 1 + ρ_hi + 1 / r_lo).trans (le_self_pow₀ (by positivity) (by norm_num))
        have h2' : 1 ≤ 1 + κ_max := by linarith
        have h3' : M₂ ^ 2 + M₃ + C_chr + 1 ≤ (1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2) ^ 2 :=
          (by nlinarith [hC_UV, hCδ, hM₂] : M₂ ^ 2 + M₃ + C_chr + 1 ≤
            1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2).trans
            (le_self_pow₀ (by nlinarith [hC, hC_UV, hCδ, hM₂, hM₃, sq_nonneg M₂]) (by norm_num))
        nlinarith [sq_nonneg M₂, hM₃, hC, hρhi]
      have hbase : 0 ≤ xc c.rr c.d c.η p * (1 + r) ^ 4 * r := by positivity
      calc _ ≤ 7200 * (M₂ ^ 2 + M₃ + C_chr + 1) * (1 + ρ_hi) * (xc c.rr c.d c.η p * (1 + r) ^ 4 * r) +
            (K_f / 2) * (xc c.rr c.d c.η p * (1 + r) ^ 4 * r) := by
            have hA : 7200 * (M₂ ^ 2 + M₃ + C_chr + 1) * (1 + ρ_hi) * xc c.rr c.d c.η p * r ^ 2 ≤
                7200 * (M₂ ^ 2 + M₃ + C_chr + 1) * (1 + ρ_hi) * (xc c.rr c.d c.η p * (1 + r) ^ 4 * r) := by
              have : 0 ≤ 7200 * (M₂ ^ 2 + M₃ + C_chr + 1) * (1 + ρ_hi) * xc c.rr c.d c.η p := by positivity
              nlinarith
            linarith [hMod_diff.2]
        _ ≤ K_f * xc c.rr c.d c.η p * (1 + r) ^ 4 * r := by nlinarith
    have hfM'_K : ‖fM'‖ ≤ (K_f / 2) * (1 + r) := by
      refine hfM'_le.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      dsimp only [K_f]
      have h1 : 1 ≤ (1 + κ_max) * (1 + ρ_hi + 1 / r_lo) ^ 2 := by
        have : 1 ≤ 1 + κ_max := by linarith
        have : 1 ≤ (1 + ρ_hi + 1 / r_lo) ^ 2 := one_le_pow₀ (by positivity)
        nlinarith
      have h2 : 48 + C_UV ≤ 500000 * (1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2) ^ 2 / 2 := by
        have : 1 + C_UV ≤ (1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2) ^ 2 :=
          (by nlinarith [hC, hCδ, hM₂, hM₃, sq_nonneg M₂] : 1 + C_UV ≤
            1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2).trans
            (le_self_pow₀ (by nlinarith [hC, hC_UV, hCδ, hM₂, hM₃, sq_nonneg M₂]) (by norm_num))
        nlinarith [hC_UV]
      nlinarith
    have hxp_r4 : xc c.rr c.d c.η p * (1 + r) ^ 3 * r ≤ 1 / 2 := by
      have hη_sm := hη.trans (etaNear_le_inv_Sbig4 D hDR pkg C_chr F R)
      have hl := K.l₂_pos; have hκ := famMD_pos D; have hψ := pkg.hρψ
      have hle4 : (1 + r) ^ 3 * r ≤ (1 + 20 * R) ^ 4 := by
        have hcb : (1 + r) ^ 3 ≤ (1 + 20 * R) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        calc (1 + r) ^ 3 * r ≤ (1 + 20 * R) ^ 3 * (1 + 20 * R) := by gcongr; linarith
          _ = (1 + 20 * R) ^ 4 := by ring
      have hprod : (1 + K.l₂) * (1 + 20 * R) ^ 4 ≤
          ((1 + K.l₂) * (1 + C_chr + C_δ + M₂ + M₃) * (1 + κ_max + 1 / famMD D) * (1 + F) *
           (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 4) := by
        have h1' : (1 : ℝ) ≤ 1 + C_chr + C_δ + M₂ + M₃ := by linarith
        have h2' : (1 : ℝ) ≤ 1 + κ_max + 1 / famMD D := by
          have : 0 < 1 / famMD D := by positivity; linarith
        have h3' : (1 : ℝ) ≤ 1 + F := by linarith
        have h4' : (1 : ℝ) ≤ 1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ := by
          have : 0 < ρ_hi / r_lo := by positivity
          have : 0 < 1 / r_lo := by positivity; have : 0 < 1 / pkg.ρψ := by positivity; linarith
        nlinarith [mul_pos (by positivity : 0 < 1 + K.l₂) (by positivity : 0 < (1 + 20 * R) ^ 4)]
      calc xc c.rr c.d c.η p * (1 + r) ^ 3 * r
          ≤ ((1 + K.l₂) * c.η) * (1 + 20 * R) ^ 4 := by
            have hxp' := (hreg p j.2.1).2.1
            calc _ = xc c.rr c.d c.η p * ((1 + r) ^ 3 * r) := by ring
              _ ≤ ((1 + K.l₂) * c.η) * (1 + 20 * R) ^ 4 := by gcongr
        _ = ((1 + K.l₂) * (1 + 20 * R) ^ 4) * c.η := by ring
        _ ≤ ((1 + K.l₂) * (1 + 20 * R) ^ 4) * (1 / (100000 * _)) := by gcongr
        _ ≤ _ * (1 / (100000 * _)) := by gcongr
        _ = 1 / 100000 := by field_simp
        _ ≤ 1 / 2 := by norm_num
    have hfT'_K : ‖fT'‖ ≤ K_f * (1 + r) ^ 2 := by
      have hdeg3 : xc c.rr c.d c.η p * (1 + r) ^ 2 * r ≤ 1 / 2 := by
        -- identical 3-line bound as above
        have hη_sm : c.η ≤ 1 / (100000 *
            ((1 + K.l₂) * (1 + C_chr + C_δ + M₂ + M₃) * (1 + κ_max + 1 / famMD D) * (1 + F) *
             (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3)) :=
          hη.trans (etaNear_le_inv_Sbig3 D hDR pkg hC hF (by linarith))
        have hl := K.l₂_pos; have hκ := famMD_pos D; have hψ := pkg.hρψ
        have hle3 : (1 + r) ^ 2 * r ≤ (1 + 20 * R) ^ 3 := by
          have hsq : (1 + r) ^ 2 ≤ (1 + 20 * R) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          calc (1 + r) ^ 2 * r ≤ (1 + 20 * R) ^ 2 * (1 + 20 * R) := by gcongr; linarith
            _ = (1 + 20 * R) ^ 3 := by ring
        have hprod : (1 + K.l₂) * (1 + 20 * R) ^ 3 ≤
            ((1 + K.l₂) * (1 + C_chr + C_δ + M₂ + M₃) * (1 + κ_max + 1 / famMD D) * (1 + F) *
             (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 3) := by
          have h1' : (1 : ℝ) ≤ 1 + C_chr + C_δ + M₂ + M₃ := by linarith
          have h2' : (1 : ℝ) ≤ 1 + κ_max + 1 / famMD D := by
            have : 0 < 1 / famMD D := by positivity; linarith
          have h3' : (1 : ℝ) ≤ 1 + F := by linarith
          have h4' : (1 : ℝ) ≤ 1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ := by
            have : 0 < ρ_hi / r_lo := by positivity
            have : 0 < 1 / r_lo := by positivity; have : 0 < 1 / pkg.ρψ := by positivity; linarith
          nlinarith [mul_pos (by positivity : 0 < 1 + K.l₂) (by positivity : 0 < (1 + 20 * R) ^ 3)]
        calc xc c.rr c.d c.η p * (1 + r) ^ 2 * r
            ≤ ((1 + K.l₂) * c.η) * (1 + 20 * R) ^ 3 := by
              have hxp' := (hreg p j.2.1).2.1
              calc _ = xc c.rr c.d c.η p * ((1 + r) ^ 2 * r) := by ring
                _ ≤ ((1 + K.l₂) * c.η) * (1 + 20 * R) ^ 3 := by gcongr
          _ = ((1 + K.l₂) * (1 + 20 * R) ^ 3) * c.η := by ring
          _ ≤ ((1 + K.l₂) * (1 + 20 * R) ^ 3) * (1 / (100000 * _)) := by gcongr
          _ ≤ _ * (1 / (100000 * _)) := by gcongr
          _ = 1 / 100000 := by field_simp
          _ ≤ 1 / 2 := by norm_num
      calc ‖fT'‖ = ‖(fT' - fM') + fM'‖ := by abel_nf
        _ ≤ ‖fT' - fM'‖ + ‖fM'‖ := norm_add_le _ _
        _ ≤ K_f * (xc c.rr c.d c.η p * (1 + r) ^ 2 * r) * (1 + r) ^ 2 + (K_f / 2) * (1 + r) := by
            have : K_f * xc c.rr c.d c.η p * (1 + r) ^ 4 * r =
                K_f * (xc c.rr c.d c.η p * (1 + r) ^ 2 * r) * (1 + r) ^ 2 := by ring
            linarith [hfT_diff_der, hfM'_K]
        _ ≤ K_f * (1 / 2) * (1 + r) ^ 2 + (K_f / 2) * (1 + r) ^ 2 := by
            have : 1 + r ≤ (1 + r) ^ 2 := by nlinarith [hr_pos]
            nlinarith [hKf_pos, sq_nonneg (1 + r)]
        _ = K_f * (1 + r) ^ 2 := by ring
    exact ⟨hfT_diff_val, hfM_rat, hfM'_K.trans (by nlinarith [hKf_pos, hr_pos]), hfT'_K, hfT_diff_der⟩
  -- Finally invoke `cmp_quot_active` on `fT / cylS U` vs `fM / cylS V`!
  set K_f : ℝ := 2000000 * (1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2) ^ 3 *
    (1 + κ_max) * (1 + ρ_hi + 1 / r_lo) ^ 2
  obtain ⟨hf_diff, hfM_rat, hfM'_le, hfT'_le, hf'_diff⟩ := hfTM_bounds
  obtain ⟨qU', qV', hqU_fd, hqV_fd, hq_diff, hqV'_le, hqU'_le, hq'_diff⟩ := cmp_quot_active
    hsV_pos hsU_ge hδ_pos.le (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    hfT_fd hfM_fd hsU_fd hsV_fd hsU_diff hf_diff hfM_rat hsU'_le hsV'_le
    hfT'_le (hfM'_le.trans (by nlinarith [show (0 : ℝ) ≤ K_f by positivity, hr_pos]))
    hs'_diff hf'_diff
  have hdT_fd : HasFDerivAt (fun Z' => vArrT Z' a) qU' Z := hqU_fd.congr_of_eventuallyEq hvArrT_eq.symm
  have hdM_fd : HasFDerivAt (fun Z' => vArrM Z' a) qV' Z := hqV_fd.congr_of_eventuallyEq hvArrM_eq.symm
  have hval_M : |vArrM Z a| ≤ (1 + 2 * κ_max) * (1 + r) := by
    rw [hvArrM_eq.self_of_nhds]; exact hfM_rat
  have hval_diff : |vArrT Z a - vArrM Z a| ≤
      (4 * (K_f + (1 + 2 * κ_max) * 2 * C_δ) * (2 + κ_max)) *
        xc c.rr c.d c.η p * (1 + r) ^ 4 * r := by
    rw [hvArrT_eq.self_of_nhds, hvArrM_eq.self_of_nhds]
    refine hq_diff.trans ?_
    calc (16 / 15 : ℝ) * (K_f * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 +
            (1 + 2 * κ_max) * (1 + r) * δmaj) / cylS (V Z)
        ≤ 2 * ((K_f + (1 + 2 * κ_max) * 2 * C_δ) * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2) *
            ((2 + κ_max) * (1 + r) / r) := by
          rw [div_eq_mul_inv]
          have hnum : K_f * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 +
              (1 + 2 * κ_max) * (1 + r) * δmaj ≤
              (K_f + (1 + 2 * κ_max) * 2 * C_δ) * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 := by
            have h1 : (1 + r) * δmaj ≤ 2 * C_δ * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 := by
              have hsq : (1 + r) ^ 2 ≤ (1 + r) ^ 3 := by nlinarith [hr_pos, sq_nonneg (1 + r)]
              calc (1 + r) * δmaj ≤ (1 + r) * (2 * xc c.rr c.d c.η p * C_δ * (1 + r) * r ^ 2) :=
                    mul_le_mul_of_nonneg_left hδ_le_xp (by positivity)
                _ = 2 * C_δ * xc c.rr c.d c.η p * (1 + r) ^ 2 * r ^ 2 := by ring
                _ ≤ 2 * C_δ * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 := by gcongr
            nlinarith [h1, hκmax]
          have h2 : (16 / 15 : ℝ) * (K_f * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 +
              (1 + 2 * κ_max) * (1 + r) * δmaj) ≤
              2 * ((K_f + (1 + 2 * κ_max) * 2 * C_δ) * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2) := by
            nlinarith [hnum, show (0 : ℝ) ≤ (K_f + (1 + 2 * κ_max) * 2 * C_δ) *
              xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 by positivity]
          exact mul_le_mul h2 hsV_inv_le (inv_nonneg.2 hsV_pos.le) (by positivity)
      _ = 2 * (K_f + (1 + 2 * κ_max) * 2 * C_δ) * (2 + κ_max) *
            xc c.rr c.d c.η p * (1 + r) ^ 4 * r := by field_simp [hr_pos.ne']; ring
      _ ≤ _ := by
          have : 0 ≤ (K_f + (1 + 2 * κ_max) * 2 * C_δ) * (2 + κ_max) *
            xc c.rr c.d c.η p * (1 + r) ^ 4 * r := by positivity
          linarith
  -- All 6 bounds follow immediately from `hqV'_le`, `hqU'_le`, `hq'_diff`, `hsV_inv_le`, and our `C_arr`!
  refine ⟨qU', qV', hdT_fd, hdM_fd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `|vArrT Z a| ≤ C_arr * (1 + r)`
    have h1 : |vArrT Z a| ≤ |vArrM Z a| + |vArrT Z a - vArrM Z a| := by
      have := abs_sub_abs_le_abs_sub (vArrT Z a) (vArrM Z a); linarith
    -- `x_p * (1 + r)^3 * r ≤ 1`? Actually `x_p * (1 + r)^2 * r ≤ 1 / 100000`, so `|vArrT - vArrM| ≤ ...`
    -- Wait: `(1 + r)^4 * r` vs `1 + r`: remember `vArrT Z a = (Bt Z (s_U⁻¹ • wt Z)) a / scale y a`
    -- has DIRECT elementary bound `|vArrT Z a| ≤ 2 * (1/s_U) * 2 ‖d‖ / scale y a`!
    -- Even better: `|vArrT Z a| = |fT Z| / s_U ≤ (16/15) (|fM Z| + |fT Z - fM Z|) / s_V`!
    have hfT_rat : |vArrT Z a| ≤ (16 / 15 : ℝ) * (|fM Z / cylS (V Z)| + |fT Z - fM Z| / cylS (V Z)) := by
      rw [hvArrT_eq.self_of_nhds, abs_div, abs_of_pos hsU_pos]
      have hinv : (cylS (U Z))⁻¹ ≤ (16 / 15 : ℝ) * (cylS (V Z))⁻¹ := by
        have : (16 / 15 : ℝ) * (cylS (V Z))⁻¹ = ((15 / 16 : ℝ) * cylS (V Z))⁻¹ := by field_simp [hsV_pos.ne']
        rw [this]; exact inv_anti₀ (by positivity) hsU_ge
      have htri : |fT Z| ≤ |fM Z| + |fT Z - fM Z| := by
        have := abs_sub_abs_le_abs_sub (fT Z) (fM Z); linarith
      calc |fT Z| / cylS (U Z) = |fT Z| * (cylS (U Z))⁻¹ := div_eq_mul_inv _ _
        _ ≤ (|fM Z| + |fT Z - fM Z|) * ((16 / 15 : ℝ) * (cylS (V Z))⁻¹) :=
            mul_le_mul htri hinv (inv_nonneg.2 hsU_pos.le) (by positivity)
        _ = (16 / 15 : ℝ) * (|fM Z| / cylS (V Z) + |fT Z - fM Z| / cylS (V Z)) := by ring
        _ = (16 / 15 : ℝ) * (|fM Z / cylS (V Z)| + |fT Z - fM Z| / cylS (V Z)) := by
            rw [abs_div, abs_of_pos hsV_pos]
    have hdiff_sV : |fT Z - fM Z| / cylS (V Z) ≤ K_f * (2 + κ_max) * (1 + r) := by
      have hdeg4 : xc c.rr c.d c.η p * (1 + r) ^ 3 * r ≤ 1 := by
        have hη_sm := hη.trans (etaNear_le_inv_Sbig4 D hDR pkg C_chr F R)
        have hl := K.l₂_pos; have hκ := famMD_pos D; have hψ := pkg.hρψ
        have hle4 : (1 + r) ^ 3 * r ≤ (1 + 20 * R) ^ 4 := by
          have hcb : (1 + r) ^ 3 ≤ (1 + 20 * R) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
          calc (1 + r) ^ 3 * r ≤ (1 + 20 * R) ^ 3 * (1 + 20 * R) := by gcongr; linarith
            _ = (1 + 20 * R) ^ 4 := by ring
        have hprod : (1 + K.l₂) * (1 + 20 * R) ^ 4 ≤
            ((1 + K.l₂) * (1 + C_chr + C_δ + M₂ + M₃) * (1 + κ_max + 1 / famMD D) * (1 + F) *
             (1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ) * (1 + 20 * R) ^ 4) := by
          have h1' : (1 : ℝ) ≤ 1 + C_chr + C_δ + M₂ + M₃ := by linarith
          have h2' : (1 : ℝ) ≤ 1 + κ_max + 1 / famMD D := by
            have : 0 < 1 / famMD D := by positivity; linarith
          have h3' : (1 : ℝ) ≤ 1 + F := by linarith
          have h4' : (1 : ℝ) ≤ 1 + ρ_hi / r_lo + 1 / r_lo + 1 / pkg.ρψ := by
            have : 0 < ρ_hi / r_lo := by positivity
            have : 0 < 1 / r_lo := by positivity; have : 0 < 1 / pkg.ρψ := by positivity; linarith
          nlinarith [mul_pos (by positivity : 0 < 1 + K.l₂) (by positivity : 0 < (1 + 20 * R) ^ 4)]
        calc xc c.rr c.d c.η p * (1 + r) ^ 3 * r
            ≤ ((1 + K.l₂) * c.η) * (1 + 20 * R) ^ 4 := by
              have hxp' := (hreg p j.2.1).2.1
              calc _ = xc c.rr c.d c.η p * ((1 + r) ^ 3 * r) := by ring
                _ ≤ ((1 + K.l₂) * c.η) * (1 + 20 * R) ^ 4 := by gcongr
          _ = ((1 + K.l₂) * (1 + 20 * R) ^ 4) * c.η := by ring
          _ ≤ ((1 + K.l₂) * (1 + 20 * R) ^ 4) * (1 / (100000 * _)) := by gcongr
          _ ≤ _ * (1 / (100000 * _)) := by gcongr
          _ = 1 / 100000 := by field_simp
          _ ≤ 1 := by norm_num
      calc |fT Z - fM Z| / cylS (V Z)
          = |fT Z - fM Z| * (cylS (V Z))⁻¹ := div_eq_mul_inv _ _
        _ ≤ (K_f * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2) * ((2 + κ_max) * (1 + r) / r) :=
            mul_le_mul hf_diff hsV_inv_le (inv_nonneg.2 hsV_pos.le) (by positivity)
        _ = K_f * (2 + κ_max) * (xc c.rr c.d c.η p * (1 + r) ^ 3 * r) * (1 + r) := by
            field_simp [hr_pos.ne']; ring
        _ ≤ K_f * (2 + κ_max) * (1 + r) := by
            nlinarith [hdeg4, show (0 : ℝ) ≤ K_f * (2 + κ_max) * (1 + r) by positivity]
    refine hfT_rat.trans ?_
    have hKge : (16 / 15 : ℝ) * ((1 + 2 * κ_max) + K_f * (2 + κ_max)) ≤ C_arr := by
      dsimp only [C_arr, K_f]
      have h1 : 1 ≤ (1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2) := by
        nlinarith [hC, hC_UV, hCδ, hM₂, hM₃, sq_nonneg M₂]
      have h2 : 1 ≤ 1 + κ_max := by linarith
      have h3 : 1 ≤ 1 + ρ_hi + 1 / r_lo := by positivity
      nlinarith [hκmax]
    calc _ ≤ (16 / 15 : ℝ) * ((1 + 2 * κ_max) * (1 + r) + K_f * (2 + κ_max) * (1 + r)) := by gcongr
      _ = ((16 / 15 : ℝ) * ((1 + 2 * κ_max) + K_f * (2 + κ_max))) * (1 + r) := by ring
      _ ≤ C_arr * (1 + r) := by gcongr
  · -- `|vArrM Z a| ≤ C_arr * (1 + r)`
    refine hval_M.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    dsimp only [C_arr]
    have h1 : 1 ≤ (1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2) ^ 2 :=
      one_le_pow₀ (by nlinarith [hC, hC_UV, hCδ, hM₂, hM₃, sq_nonneg M₂])
    have h2 : 1 + 2 * κ_max ≤ 2 * (1 + κ_max) ^ 3 := by
      have : 1 + κ_max ≤ (1 + κ_max) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have h3 : 1 ≤ (1 + ρ_hi + 1 / r_lo) ^ 4 := one_le_pow₀ (by positivity)
    nlinarith
  · -- `|vArrT Z a - vArrM Z a| ≤ C_arr * x_p * (1 + r)^4 * r`
    refine hval_diff.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    dsimp only [C_arr, K_f]
    have h1 : 1 ≤ 1 + C_UV + C_chr + C_δ + M₂ + M₃ + M₂ ^ 2 := by
      nlinarith [hC, hC_UV, hCδ, hM₂, hM₃, sq_nonneg M₂]
    have h2 : 1 ≤ 1 + κ_max := by linarith
    have h3 : 1 ≤ 1 + ρ_hi + 1 / r_lo := by positivity
    nlinarith [hκmax, hCδ]
  · -- `‖qU'‖ ≤ C_arr * (1 + r)^3 * r⁻¹`
    refine hqU'_le.trans ?_
    rw [div_eq_mul_inv]
    calc _ ≤ (16 / 15 : ℝ) * (K_f * (1 + r) ^ 2 +
            ((1 + 2 * κ_max) * (1 + r) + K_f * (2 + κ_max) * (1 + r)) * (2 * C_UV * (1 + r))) *
            ((2 + κ_max) * (1 + r) / r) := by
          gcongr
          -- middle term `(16/15) * (δ_f + M_q δ_s) / s_V ≤ K_f * (2 + κ_max) * (1 + r)`
          have h1 : (16 / 15 : ℝ) * (K_f * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 +
              (1 + 2 * κ_max) * (1 + r) * δmaj) / cylS (V Z) ≤
              4 * (K_f + (1 + 2 * κ_max) * 2 * C_δ) * (2 + κ_max) *
                xc c.rr c.d c.η p * (1 + r) ^ 4 * r := by
            have := hval_diff; rw [hvArrT_eq.self_of_nhds, hvArrM_eq.self_of_nhds] at this
            -- use same bound as `hval_diff` directly!
            calc _ ≤ 2 * ((K_f + (1 + 2 * κ_max) * 2 * C_δ) * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2) *
                  ((2 + κ_max) * (1 + r) / r) := by
                rw [div_eq_mul_inv]
                have hnum : K_f * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 +
                    (1 + 2 * κ_max) * (1 + r) * δmaj ≤
                    (K_f + (1 + 2 * κ_max) * 2 * C_δ) * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 := by
                  have h1' : (1 + r) * δmaj ≤ 2 * C_δ * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 := by
                    have hsq : (1 + r) ^ 2 ≤ (1 + r) ^ 3 := by nlinarith [hr_pos, sq_nonneg (1 + r)]
                    calc (1 + r) * δmaj ≤ (1 + r) * (2 * xc c.rr c.d c.η p * C_δ * (1 + r) * r ^ 2) :=
                          mul_le_mul_of_nonneg_left hδ_le_xp (by positivity)
                      _ = 2 * C_δ * xc c.rr c.d c.η p * (1 + r) ^ 2 * r ^ 2 := by ring
                      _ ≤ 2 * C_δ * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 := by gcongr
                  nlinarith [h1', hκmax]
                exact mul_le_mul (by nlinarith [hnum, show (0 : ℝ) ≤ (K_f + (1 + 2 * κ_max) * 2 * C_δ) *
                  xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 by positivity]) hsV_inv_le
                  (inv_nonneg.2 hsV_pos.le) (by positivity)
              _ = 2 * (K_f + (1 + 2 * κ_max) * 2 * C_δ) * (2 + κ_max) *
                  xc c.rr c.d c.η p * (1 + r) ^ 4 * r := by field_simp [hr_pos.ne']; ring
              _ ≤ _ := by
                  have : 0 ≤ (K_f + (1 + 2 * κ_max) * 2 * C_δ) * (2 + κ_max) *
                    xc c.rr c.d c.η p * (1 + r) ^ 4 * r := by positivity
                  linarith
          exact h1.trans (by nlinarith [show (0 : ℝ) ≤ K_f * (2 + κ_max) * (1 + r) by positivity])
      _ ≤ C_arr * (1 + r) ^ 3 * r⁻¹ := by
          have : ((16 / 15 : ℝ) * (K_f + ((1 + 2 * κ_max) + K_f * (2 + κ_max)) * (2 * C_UV)) *
              (2 + κ_max)) ≤ C_arr := by
            dsimp only [C_arr, K_f]; nlinarith [hC, hC_UV, hCδ, hκmax, hM₂, hM₃, sq_nonneg M₂]
          calc _ = ((16 / 15 : ℝ) * (K_f + ((1 + 2 * κ_max) + K_f * (2 + κ_max)) * (2 * C_UV)) *
                (2 + κ_max)) * (1 + r) ^ 3 * r⁻¹ := by ring
            _ ≤ C_arr * (1 + r) ^ 3 * r⁻¹ := by gcongr
  · -- `‖qV'‖ ≤ C_arr * (1 + r)^3 * r⁻¹`
    refine hqV'_le.trans ?_
    rw [div_eq_mul_inv]
    calc _ ≤ (K_f * (1 + r) ^ 2 + (1 + 2 * κ_max) * (1 + r) * (2 * C_UV * (1 + r))) *
            ((2 + κ_max) * (1 + r) / r) := by gcongr
      _ = ((K_f + (1 + 2 * κ_max) * (2 * C_UV)) * (2 + κ_max)) * (1 + r) ^ 3 * r⁻¹ := by ring
      _ ≤ C_arr * (1 + r) ^ 3 * r⁻¹ := by
          have : (K_f + (1 + 2 * κ_max) * (2 * C_UV)) * (2 + κ_max) ≤ C_arr := by
            dsimp only [C_arr, K_f]; nlinarith [hC, hC_UV, hCδ, hκmax, hM₂, hM₃, sq_nonneg M₂]
          gcongr
  · -- `‖qU' - qV'‖ ≤ C_arr * x_p * (1 + r)^6`
    refine hq'_diff.trans ?_
    have hsV2_inv : (cylS (V Z))⁻¹ ^ 2 ≤ (2 + κ_max) ^ 2 * (1 + r) ^ 2 / r ^ 2 := by
      have := pow_le_pow_left₀ (inv_nonneg.2 hsV_pos.le) hsV_inv_le 2
      simpa [div_pow, mul_pow] using this
    have ht1 : (16 / 15 : ℝ) * (K_f * xc c.rr c.d c.η p * (1 + r) ^ 4 * r +
        (1 + 2 * κ_max) * (1 + r) * ((16 * C_δ * (2 + κ_max) + 2) * C_UV *
          xc c.rr c.d c.η p * (1 + r) ^ 3 * r)) / cylS (V Z) ≤
        (C_arr / 3) * xc c.rr c.d c.η p * (1 + r) ^ 6 := by
      rw [div_eq_mul_inv]
      calc _ ≤ 2 * ((K_f + (1 + 2 * κ_max) * (16 * C_δ * (2 + κ_max) + 2) * C_UV) *
              xc c.rr c.d c.η p * (1 + r) ^ 4 * r) * ((2 + κ_max) * (1 + r) / r) := by
            have hfac : (16 / 15 : ℝ) * (K_f * xc c.rr c.d c.η p * (1 + r) ^ 4 * r +
                (1 + 2 * κ_max) * (1 + r) * ((16 * C_δ * (2 + κ_max) + 2) * C_UV *
                  xc c.rr c.d c.η p * (1 + r) ^ 3 * r)) ≤
                2 * ((K_f + (1 + 2 * κ_max) * (16 * C_δ * (2 + κ_max) + 2) * C_UV) *
                  xc c.rr c.d c.η p * (1 + r) ^ 4 * r) := by
              have : (1 + 2 * κ_max) * (1 + r) * ((16 * C_δ * (2 + κ_max) + 2) * C_UV *
                  xc c.rr c.d c.η p * (1 + r) ^ 3 * r) =
                  ((1 + 2 * κ_max) * (16 * C_δ * (2 + κ_max) + 2) * C_UV) *
                    xc c.rr c.d c.η p * (1 + r) ^ 4 * r := by ring
              linarith [show (0 : ℝ) ≤ (K_f + (1 + 2 * κ_max) * (16 * C_δ * (2 + κ_max) + 2) * C_UV) *
                xc c.rr c.d c.η p * (1 + r) ^ 4 * r by positivity]
            exact mul_le_mul hfac hsV_inv_le (inv_nonneg.2 hsV_pos.le) (by positivity)
        _ = 2 * (K_f + (1 + 2 * κ_max) * (16 * C_δ * (2 + κ_max) + 2) * C_UV) * (2 + κ_max) *
              xc c.rr c.d c.η p * (1 + r) ^ 5 := by field_simp [hr_pos.ne']; ring
        _ ≤ (C_arr / 3) * xc c.rr c.d c.η p * (1 + r) ^ 6 := by
            have hpow : (1 + r) ^ 5 ≤ (1 + r) ^ 6 := by
              nlinarith [hr_pos, pow_nonneg (show 0 ≤ 1 + r by linarith) 5]
            have hCge : 2 * (K_f + (1 + 2 * κ_max) * (16 * C_δ * (2 + κ_max) + 2) * C_UV) *
                (2 + κ_max) ≤ C_arr / 3 := by
              dsimp only [C_arr, K_f]; nlinarith [hC, hC_UV, hCδ, hκmax, hM₂, hM₃, sq_nonneg M₂]
            calc _ ≤ (C_arr / 3) * xc c.rr c.d c.η p * (1 + r) ^ 5 := by gcongr
              _ ≤ (C_arr / 3) * xc c.rr c.d c.η p * (1 + r) ^ 6 := by gcongr
    have ht2 : (16 / 15 : ℝ) * (K_f * (1 + r) ^ 2 + (1 + 2 * κ_max) * (1 + r) * (2 * C_UV * (1 + r))) *
        (δmaj / cylS (V Z) ^ 2) ≤ (C_arr / 3) * xc c.rr c.d c.η p * (1 + r) ^ 6 := by
      have hδs2 : δmaj / cylS (V Z) ^ 2 ≤
          2 * C_δ * (2 + κ_max) ^ 2 * xc c.rr c.d c.η p * (1 + r) ^ 3 := by
        rw [div_eq_mul_inv, ← inv_pow]
        calc δmaj * (cylS (V Z))⁻¹ ^ 2
            ≤ (2 * xc c.rr c.d c.η p * C_δ * (1 + r) * r ^ 2) *
                ((2 + κ_max) ^ 2 * (1 + r) ^ 2 / r ^ 2) :=
              mul_le_mul hδ_le_xp hsV2_inv (sq_nonneg _) (by positivity)
          _ = 2 * C_δ * (2 + κ_max) ^ 2 * xc c.rr c.d c.η p * (1 + r) ^ 3 := by
              field_simp [hr_pos.ne']; ring
      calc _ ≤ 2 * ((K_f + (1 + 2 * κ_max) * 2 * C_UV) * (1 + r) ^ 2) *
              (2 * C_δ * (2 + κ_max) ^ 2 * xc c.rr c.d c.η p * (1 + r) ^ 3) := by
            have h1 : (16 / 15 : ℝ) * (K_f * (1 + r) ^ 2 + (1 + 2 * κ_max) * (1 + r) * (2 * C_UV * (1 + r))) ≤
                2 * ((K_f + (1 + 2 * κ_max) * 2 * C_UV) * (1 + r) ^ 2) := by
              have : (1 + 2 * κ_max) * (1 + r) * (2 * C_UV * (1 + r)) =
                  (1 + 2 * κ_max) * 2 * C_UV * (1 + r) ^ 2 := by ring
              linarith [show (0 : ℝ) ≤ (K_f + (1 + 2 * κ_max) * 2 * C_UV) * (1 + r) ^ 2 by positivity]
            exact mul_le_mul h1 hδs2 (div_nonneg hδ_pos.le (sq_nonneg _)) (by positivity)
        _ = 4 * (K_f + (1 + 2 * κ_max) * 2 * C_UV) * C_δ * (2 + κ_max) ^ 2 *
              xc c.rr c.d c.η p * (1 + r) ^ 5 := by ring
        _ ≤ (C_arr / 3) * xc c.rr c.d c.η p * (1 + r) ^ 6 := by
            have hpow : (1 + r) ^ 5 ≤ (1 + r) ^ 6 := by
              nlinarith [hr_pos, pow_nonneg (show 0 ≤ 1 + r by linarith) 5]
            have hCge : 4 * (K_f + (1 + 2 * κ_max) * 2 * C_UV) * C_δ * (2 + κ_max) ^ 2 ≤ C_arr / 3 := by
              dsimp only [C_arr, K_f]; nlinarith [hC, hC_UV, hCδ, hκmax, hM₂, hM₃, sq_nonneg M₂]
            calc _ ≤ (C_arr / 3) * xc c.rr c.d c.η p * (1 + r) ^ 5 := by gcongr
              _ ≤ (C_arr / 3) * xc c.rr c.d c.η p * (1 + r) ^ 6 := by gcongr
    have ht3 : (16 / 15 : ℝ) ^ 2 * (2 * C_UV * (1 + r)) *
        ((K_f * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 +
          (1 + 2 * κ_max) * (1 + r) * δmaj) / cylS (V Z) ^ 2) ≤
        (C_arr / 3) * xc c.rr c.d c.η p * (1 + r) ^ 6 := by
      have hnum_s2 : (K_f * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 +
          (1 + 2 * κ_max) * (1 + r) * δmaj) / cylS (V Z) ^ 2 ≤
          (K_f + (1 + 2 * κ_max) * 2 * C_δ) * (2 + κ_max) ^ 2 *
            xc c.rr c.d c.η p * (1 + r) ^ 5 := by
        rw [div_eq_mul_inv, ← inv_pow]
        have hnum : K_f * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 +
            (1 + 2 * κ_max) * (1 + r) * δmaj ≤
            (K_f + (1 + 2 * κ_max) * 2 * C_δ) * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 := by
          have h1' : (1 + r) * δmaj ≤ 2 * C_δ * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 := by
            have hsq : (1 + r) ^ 2 ≤ (1 + r) ^ 3 := by nlinarith [hr_pos, sq_nonneg (1 + r)]
            calc (1 + r) * δmaj ≤ (1 + r) * (2 * xc c.rr c.d c.η p * C_δ * (1 + r) * r ^ 2) :=
                  mul_le_mul_of_nonneg_left hδ_le_xp (by positivity)
              _ = 2 * C_δ * xc c.rr c.d c.η p * (1 + r) ^ 2 * r ^ 2 := by ring
              _ ≤ 2 * C_δ * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2 := by gcongr
          nlinarith [h1', hκmax]
        calc _ ≤ ((K_f + (1 + 2 * κ_max) * 2 * C_δ) * xc c.rr c.d c.η p * (1 + r) ^ 3 * r ^ 2) *
              ((2 + κ_max) ^ 2 * (1 + r) ^ 2 / r ^ 2) :=
              mul_le_mul hnum hsV2_inv (sq_nonneg _) (by positivity)
          _ = (K_f + (1 + 2 * κ_max) * 2 * C_δ) * (2 + κ_max) ^ 2 *
              xc c.rr c.d c.η p * (1 + r) ^ 5 := by field_simp [hr_pos.ne']; ring
      calc _ ≤ (4 * C_UV * (1 + r)) * ((K_f + (1 + 2 * κ_max) * 2 * C_δ) * (2 + κ_max) ^ 2 *
              xc c.rr c.d c.η p * (1 + r) ^ 5) :=
            mul_le_mul (by nlinarith [hC_UV, hr_pos]) hnum_s2
              (div_nonneg (by positivity) (sq_nonneg _)) (by positivity)
        _ = (4 * C_UV * (K_f + (1 + 2 * κ_max) * 2 * C_δ) * (2 + κ_max) ^ 2) *
              xc c.rr c.d c.η p * (1 + r) ^ 6 := by ring
        _ ≤ (C_arr / 3) * xc c.rr c.d c.η p * (1 + r) ^ 6 := by
            have hCge : 4 * C_UV * (K_f + (1 + 2 * κ_max) * 2 * C_δ) * (2 + κ_max) ^ 2 ≤ C_arr / 3 := by
              dsimp only [C_arr, K_f]; nlinarith [hC, hC_UV, hCδ, hκmax, hM₂, hM₃, sq_nonneg M₂]
            gcongr
    linarith

end ActiveFactorComparisons


/-! ## Section 5: Hook 3 export (`near_freeze_boxH1_impl`) -/

section NearExport

variable {K : ChartClass}

/-- **Hook 3 (`near_freeze_boxH1_impl`)**: near-region freezing comparison in box `H¹`.
TODO(PR D): proof (Section 4B `cexpKernel_near_diff` + Section 5 assembly) not yet written. -/
theorem near_freeze_boxH1_impl (hr : K.r = 0) (hχ : K.χ = χ₁)
    (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁) (pkg : CapExpPkg K)
    {F : ℝ} (hF : 1 ≤ F) :
    ∃ Cn ≥ 0, ∀ {R : ℝ} (hR4 : 4 ≤ R),
      ∃ (η_near : ℝ) (hηn : 0 < η_near) (hηle : η_near ≤ etaLarge K R),
        ∀ (c : ChartAt K) (hcη : c.η ≤ η_near)
          (fam : CurveFamily c.ch), TrueFam K fam →
          ∀ {δ : ℝ}, 0 < δ → 32 * δ * R ≤ 1 →
            ∀ (u : c.ch.L2F K.r),
              let hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR4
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
  sorry

end NearExport

/-! ## Remaining WIP (~400L to append):
* Section 4B: `cexpKernel_near_diff` (plug 9 active factors into `BoxKernelFactorCompare3D.hasFDerivAt_prod_sub_prod`)
* Section 5: `near_freeze_boxH1_impl` (combine `ScatScaleBendEFrame3D.varScaleCutOp_sub_cutNormalOp_boxH1_le`
  with `ScatCommutatorBound3D.cexp_h1_bound` and `WIntS6.add/sub`).
-/

end MathlibExt.Analysis.Scattering.NormalCutNearFreeze3D
