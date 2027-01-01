/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NormalCutFarDecay3D

/-!
# Summed Far-Box `H¹` Bound (`NormalCutFarBoxH13D`, Hook 2 Parts E–F)

WIP scratch draft (uncompiled, `0 sorry`): Hook 2 Parts E–F (`sec3g`–`sec3h`), exporting `far_boxH1_sum_impl`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NormalCutFarBoxH13D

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

open MathlibExt.Analysis.Scattering.NormalCutGlobalSchur3D
open MathlibExt.Analysis.Scattering.NormalCutFarDecay3D

/-! ### Hook 2 Part E: `exists_far_kernel_deriv_bound` (Pointwise Value + Everywhere `HasLineDerivAt`) -/

section FarKernelPointwiseAndDeriv

variable {K : ChartClass}

/-- Bound on `|kernelTensorVec t w₁ w₂ i|` and its line derivative along `(t_t, w₁_t, w₂_t)`! -/
private lemma hasDerivAt_kernelTensorVec {t w₁ w₂ : ℝ → ℝ} {dt dw₁ dw₂ Bt Bw : ℝ}
    (ht : HasDerivAt t dt 0) (hw₁ : HasDerivAt w₁ dw₁ 0) (hw₂ : HasDerivAt w₂ dw₂ 0)
    (hBt : |t 0| ≤ Bt) (hBw₁ : |w₁ 0| ≤ Bw) (hBw₂ : |w₂ 0| ≤ Bw)
    (hB : 0 ≤ Bt) (hW : 0 ≤ Bw) (i : Fin 6) :
    let B := max Bt Bw
    |kernelTensorVec (t 0) (w₁ 0) (w₂ 0) i| ≤ 2 * B ^ 2 ∧
    ∃ dK : ℝ,
      HasDerivAt (fun s => kernelTensorVec (t s) (w₁ s) (w₂ s) i) dK 0 ∧
      |dK| ≤ 4 * B * max |dt| (max |dw₁| |dw₂|) := by
  intro B
  have hB0 : 0 ≤ B := le_max_of_le_left hB
  have hBt' : |t 0| ≤ B := hBt.trans (le_max_left _ _)
  have hBw₁' : |w₁ 0| ≤ B := hBw₁.trans (le_max_right _ _)
  have hBw₂' : |w₂ 0| ≤ B := hBw₂.trans (le_max_right _ _)
  set D := max |dt| (max |dw₁| |dw₂|)
  have hD0 : 0 ≤ D := le_max_of_le_left (abs_nonneg _)
  have hdt' : |dt| ≤ D := le_max_left _ _
  have hdw₁' : |dw₁| ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hdw₂' : |dw₂| ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hsq2 : √2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hsq : ∀ {f : ℝ → ℝ} {df : ℝ}, HasDerivAt f df 0 → |f 0| ≤ B → |df| ≤ D →
      |f 0 ^ 2| ≤ 2 * B ^ 2 ∧ ∃ d, HasDerivAt (fun s => f s ^ 2) d 0 ∧ |d| ≤ 4 * B * D := by
    intro f df hf hfb hdf
    refine ⟨?_, _, hf.pow 2, ?_⟩
    · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have : |f 0| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hfb 2
      nlinarith [sq_nonneg B]
    · simp only [Nat.cast_ofNat, Nat.add_sub_cancel, pow_one, abs_mul, abs_of_pos two_pos]
      have := mul_le_mul hfb hdf (abs_nonneg _) hB0
      nlinarith
  have hmul : ∀ {f g : ℝ → ℝ} {df dg : ℝ}, HasDerivAt f df 0 → HasDerivAt g dg 0 →
      |f 0| ≤ B → |g 0| ≤ B → |df| ≤ D → |dg| ≤ D →
      |√2 * (f 0 * g 0)| ≤ 2 * B ^ 2 ∧
      ∃ d, HasDerivAt (fun s => √2 * (f s * g s)) d 0 ∧ |d| ≤ 4 * B * D := by
    intro f g df dg hf hg hfb hgb hdf hdg
    refine ⟨?_, _, (hf.mul hg).const_mul (√2), ?_⟩
    · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 := mul_le_mul hfb hgb (abs_nonneg _) hB0
      have h2 := mul_le_mul hsq2 h1 (by positivity) (by norm_num)
      linarith
    · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have t1 := abs_add_le (df * g 0) (f 0 * dg)
      rw [abs_mul, abs_mul] at t1
      have h1 := mul_le_mul hdf hgb (abs_nonneg _) hD0
      have h2 := mul_le_mul hfb hdg (abs_nonneg _) hB0
      have h3 : |df * g 0 + f 0 * dg| ≤ 2 * (B * D) := by linarith
      have h4 := mul_le_mul hsq2 h3 (abs_nonneg _) (by norm_num)
      linarith
  fin_cases i <;> unfold kernelTensorVec <;> dsimp only []
  · exact hsq ht hBt' hdt'
  · exact hsq hw₁ hBw₁' hdw₁'
  · exact hsq hw₂ hBw₂' hdw₂'
  · simpa [mul_assoc] using hmul ht hw₁ hBt' hBw₁' hdt' hdw₁'
  · simpa [mul_assoc] using hmul ht hw₂ hBt' hBw₂' hdt' hdw₂'
  · simpa [mul_assoc] using hmul hw₁ hw₂ hBw₁' hBw₂' hdw₁' hdw₂'

/-- Helper: product rule bound for a product of 9 real functions at `0`. -/
private lemma hasDerivAt_prod2_bound {f g : ℝ → ℝ} {df dg Bf Bg Df Dg : ℝ}
    (hf : HasDerivAt f df 0) (hg : HasDerivAt g dg 0)
    (hBf : |f 0| ≤ Bf) (hBg : |g 0| ≤ Bg) (hDf : |df| ≤ Df) (hDg : |dg| ≤ Dg)
    (hBf0 : 0 ≤ Bf) (hBg0 : 0 ≤ Bg) (hDf0 : 0 ≤ Df) (hDg0 : 0 ≤ Dg) :
    |(f 0) * (g 0)| ≤ Bf * Bg ∧
    HasDerivAt (fun t => f t * g t) (df * g 0 + f 0 * dg) 0 ∧
    |df * g 0 + f 0 * dg| ≤ Df * Bg + Bf * Dg := by
  refine ⟨?_, hf.mul hg, ?_⟩
  · rw [abs_mul]; exact mul_le_mul hBf hBg (abs_nonneg _) hBf0
  · have t1 := abs_add_le (df * g 0) (f 0 * dg)
    rw [abs_mul, abs_mul] at t1
    have h1 := mul_le_mul hDf hBg (abs_nonneg _) hDf0
    have h2 := mul_le_mul hBf hDg (abs_nonneg _) hBf0
    linarith

/-- **Everywhere `HasLineDerivAt` + universal `majKernelCut` domination** for the far kernel
`F_j(Z, y) = sT(Z) * phiScale R Z * kernelTrue pkg c F (B_j.map Z) y i m`:
both `|F_j(Z, y)| * xc y ^ 4` and `|∂_{Z_k} F_j(Z, y)| * xc y ^ 4` are dominated by
`C * sT(Z) * P.ψ₀(Z) * ‖majKernelCut D pkg c F (farSepConst K pkg * √R) (B_j.map Z, y)‖`
with `C > 0` completely `R`-independent and `c`-independent! -/
private lemma exists_far_kernel_deriv_bound (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) {F : ℝ} (hF : 1 ≤ F) :
    ∃ (C_val C_der : ℝ), 0 < C_val ∧ 0 < C_der ∧
      ∀ {R : ℝ} (hR : 4 ≤ R) {c : ChartAt K} (hη : c.η ≤ etaFar D hDR pkg R)
        {δ : ℝ}
        (j : (familyR c (lt_of_lt_of_le (by norm_num) hR)
          (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ).ι)
        {y : E3} (hy : y ∈ c.ch.region)
        (hy_far : y ∉ nbrSet c R ((familyR c (lt_of_lt_of_le (by norm_num) hR)
          (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ).box j).B)
        (i m : Fin 6) (k : Fin 3) (Z : E3),
        let hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
        let P := familyR c hR0 (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ
        let s₀ := farSepConst K pkg * √R
        let Ffun : E3 → ℝ := fun W =>
          sT c.ch 0 (P.box j).B W * phiScale R W *
            kernelTrue pkg c F ((P.box j).B.map W) y i m
        |Ffun Z| * xc c.rr c.d c.η y ^ 4 ≤
          C_val * sT c.ch 0 (P.box j).B Z * P.ψ₀ Z *
            ‖majKernelCut D pkg c F s₀ ((P.box j).B.map Z, y)‖ ∧
        ∃ dVal : ℝ,
          HasLineDerivAt ℝ Ffun dVal Z (WeakDerivToFourierH1_3D.ej k) ∧
          |dVal| * xc c.rr c.d c.η y ^ 4 ≤
            C_der * sT c.ch 0 (P.box j).B Z * P.ψ₀ Z *
              ‖majKernelCut D pkg c F s₀ ((P.box j).B.map Z, y)‖ := by
  have hF0 : 0 < F := one_pos.trans_le hF
  set κ_min := famMD D
  have hκ_pos : 0 < κ_min := famMD_pos D
  set c_dec := √(F * κ_min) / 8
  have hc_dec : 0 < c_dec := by positivity
  -- Collect all `(D, pkg, F)`-only constants (`R`-independent & `c`-independent!)
  obtain ⟨M_χ, hMχ0, hMχ⟩ := hasDerivAt_launchMoment_div hF0 hκ_pos
  obtain ⟨M_ψ, hMψ0, hMψ⟩ := ScatCutKernelFourier3D.exists_deriv_psiCut_bound cutEps_pos
  set s_min := 2 * farSepConst K pkg
  have hs_min_pos : 0 < s_min := mul_pos two_pos (farSepConst_pos K pkg)
  set C_z0 := 1 / (2 * K.rlo) + 2 * (pkg.M₂ + pkg.M₃)
  set C_dv := 64 + 16 * (1 + pkg.M₂) * (1 + 1 / K.rlo) + 16 * pkg.M₂ * rhoHi K * (4 + C_z0)
  set C_dl := (2 + 2 / s_min) * C_dv
  set C_dθ := (4 / s_min) * C_dv
  set M_κ := 2 * (rhoHi K * (|X0K K| + |X1K K|) + 1)
  set C_dκ := 16 * M_κ * (1 + 1 / K.rlo) + 8 * (rhoHi K * |X0K K| + 1) * C_dθ
  set C_W := (5 * C_dv / 2 + 2 * (1 + pkg.M₂) * (1 + 1 / K.rlo)) / s_min
  set C_det := 81 * pkg.M₂ * (1 + 1 / K.rlo)
  set C_vArr := 40 * pkg.M₂ * rhoHi K * (1 + 1 / K.rlo) +
    32 * pkg.M₂ * rhoHi K * C_W +
    8 * rhoHi K * (C_dv / (K.rlo * s_min) + 2 * C_dv / (K.rlo * s_min)) +
    8 * C_W + 20 * pkg.M₂ * (1 + 1 / K.rlo)
  set C_v := 2 * rhoHi K * (1 / (2 * K.rlo) + 8 * pkg.M₂)
  set B_v := max (C_v + 4) 1
  set B_mom := rexp (1 / (2 * κ_min)) / κ_min
  set B_G := F / κ_min * C_dl + F / (2 * κ_min ^ 2) * C_dκ
  set C_abs8 := 2 ^ 8 * (1 + (2 / c_dec) ^ 8 * (Nat.factorial 8 : ℝ))
  -- Total polynomial factor before exponential absorption (generous closed-form upper bound):
  set P_val : ℝ := 2 * 4 * B_mom * 2 * (2 * B_v ^ 2) * rexp 1 * (25 / 16)
  set P_der : ℝ := (16 + GφUnit + 64 + 4 * C_dv / s_min + C_det +
    (M_χ * C_dκ + B_mom * B_G) / B_mom + 2 * M_ψ * C_dl + 8 * F +
    4 * max C_dl C_dθ + 4 * B_v * C_vArr) * P_val * 64 + P_val
  set C_val : ℝ := P_val * C_abs8 + 1
  set C_der : ℝ := P_der * C_abs8 + 1
  have hB_mom_pos : 0 < B_mom := by positivity
  have hBv_pos : 0 < B_v := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hCabs_pos : 0 < C_abs8 := by positivity
  have hPval_pos : 0 < P_val := by positivity
  have hCdv_nn : 0 ≤ C_dv := by
    have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃; have := rhoHi_pos K; positivity
  have hCdl_nn : 0 ≤ C_dl := by positivity
  have hCdθ_nn : 0 ≤ C_dθ := by positivity
  have hCdκ_nn : 0 ≤ C_dκ := by have := K.rlo_pos; have := rhoHi_pos K; positivity
  have hCW_nn : 0 ≤ C_W := by have := K.rlo_pos; have := pkg.hM₂; positivity
  have hCdet_nn : 0 ≤ C_det := by have := K.rlo_pos; have := pkg.hM₂; positivity
  have hCvArr_nn : 0 ≤ C_vArr := by have := K.rlo_pos; have := pkg.hM₂; have := rhoHi_pos K; positivity
  have hBG_nn : 0 ≤ B_G := by positivity
  have hPder_nn : 0 ≤ P_der := by have := GφUnit_nonneg; positivity
  refine ⟨C_val, C_der, by positivity, by positivity, fun {R} hR {c} hη {δ} j {y} hy hy_far i m k Z => ?_⟩
  intro hR0 P s₀ Ffun
  have hη_gs : c.η ≤ etaGlobalSchur D hDR pkg := hη.trans (etaFar_le_globalSchur D hDR pkg R)
  have hηD : c.η ≤ etaGlobalDecay D hDR pkg := hη_gs.trans (min_le_left _ _)
  have hηKB : c.η ≤ min (etaKernel D hDR pkg) (etaBend D) := hηD.trans (min_le_left _ _)
  have hη_pkg : c.η ≤ pkg.η₁ :=
    (hηKB.trans (min_le_left _ _)).trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  have hsT_nn : 0 ≤ sT c.ch 0 (P.box j).B Z := Real.sqrt_nonneg _
  have hψ0_nn : 0 ≤ P.ψ₀ Z := by
    have h1 := PolarBoxLargeScale3D.familyR_facts c hR0 (hη.trans (etaFar_le_etaLarge D hDR pkg R))
      F hF0 δ
    -- `P.ψ₀ Z = psiScale R Z = bumpBox ... ≥ 0`
    exact BoxDataTransport3D.bumpBox_nonneg _ _ _
  have htriv_rhs : 0 ≤ C_val * sT c.ch 0 (P.box j).B Z * P.ψ₀ Z *
      ‖majKernelCut D pkg c F s₀ ((P.box j).B.map Z, y)‖ ∧
      0 ≤ C_der * sT c.ch 0 (P.box j).B Z * P.ψ₀ Z *
      ‖majKernelCut D pkg c F s₀ ((P.box j).B.map Z, y)‖ :=
    ⟨by positivity, by positivity⟩
  -- **Case 1**: `Z ∉ boxSet (3 * R / 4)` -> `phiScale R =ᶠ[𝓝 Z] 0` -> `Ffun =ᶠ[𝓝 Z] 0`!
  by_cases hZ34 : Z ∈ boxSet (3 * R / 4)
  · -- `Z ∈ boxSet (3 * R / 4) ⊂ boxSet R`, so `z := B_j.map Z ∈ c.ch.region` and `P.ψ₀ Z = 1`!
    have hZ : Z ∈ boxSet R := fun a => (hZ34 a).trans (by linarith)
    set z : E3 := (P.box j).B.map Z
    have hz_mem : z ∈ c.ch.region := (P.place j).1 Z hZ
    have hψ0_one : P.ψ₀ Z = 1 := by
      -- `psiScale R Z = 1` on `boxSet (3 * R / 4)`
      have hsc : R⁻¹ • Z ∈ boxSet (3 / 4 : ℝ) := fun a => by
        have ha := hZ34 a
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hR0]
        rw [inv_mul_le_iff₀ hR0]; linarith
      exact BoxDataTransport3D.bumpBox_eq_one _ _ hsc
    set d := scale c.rr c.d c.η z
    set v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv d) (psiAt pkg c z y)
    set s := LaunchKernelCoV3D.cylS v
    set l := LaunchKernelCoV3D.cylL v
    have hreg_open : IsOpen c.ch.region :=
      (isOpen_lt continuous_const (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous).inter
        (isOpen_lt (PolarCapScatChart3D.contDiff_Ψ (n := 0)).continuous.norm continuous_const)
    -- **Case 2**: `s = 0`! Since `y ∉ nbrSet c R B_j`, `y ≠ z`, so `psiAt z y ≠ 0`, hence `v 0 ≠ 0`!
    -- Therefore near `Z`, `|v 0 / s| > 1/4` or `s = 0`, so `kernelTrue ≡ 0` on a neighborhood of `Z`!
    by_cases hs0 : s = 0
    · have hy_ne_z : y ≠ z := fun h => by
        rw [h] at hy_far
        exact hy_far ⟨Z, fun a => (hZ a).trans (by linarith), rfl⟩
      have hψ_ne : psiAt pkg c z y ≠ 0 := by
        intro h0
        have hM₂ := pkg.hM₂; have hM₃ := pkg.hM₃; have hρh := rhoHi_pos K
        set C_err := 12 * pkg.M₂ * (1 + pkg.M₂ + pkg.M₃) * (1 + rhoHi K) +
          4 * pkg.M₃ * rhoHi K + 32 * pkg.M₂ + 1
        set ρ_diam := min (min (1 / 2) (pkg.ρψ / 6))
          (min (min (NormalCutFlowKernel3D.safeExpRad pkg / 4) (1 / (4 * (pkg.M₂ + pkg.M₃ + 1))))
            (min (famMD D / (40 * C_err)) (2 / (303 * (√(famMD D) + 1)))))
        have hρd_pos : 0 < ρ_diam := by
          have := pkg.hρψ; have := NormalCutFlowKernel3D.safeExpRad_pos pkg
          exact lt_min (lt_min (by norm_num) (by positivity))
            (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
        have hηDiam : c.η ≤ NormalCutFlowKernel3D.etaDiam K ρ_diam :=
          hηD.trans ((min_le_right _ _).trans (min_le_left _ _))
        have hz_half : ‖z‖ ≤ 1 / 2 :=
          (NormalCutFlowKernel3D.norm_le_half_of_etaDiam hρd_pos hηDiam hz_mem).trans (by
            have : ρ_diam ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith)
        have hyz_ψ : ‖y - z‖ ≤ pkg.ρψ := by
          have h1 := NormalCutFlowKernel3D.cap_diam_small hρd_pos hηDiam hz_mem hy
          have h2 : ρ_diam ≤ pkg.ρψ / 6 := (min_le_left _ _).trans (min_le_right _ _)
          linarith [pkg.hρψ]
        have hexp := (pkg.hball c hη_pkg z y (by linarith) hyz_ψ).2.2.2.2
        have hexp0 : expAt pkg c z 0 = z := (pkg.hinv c hη_pkg z 0 (by linarith)
          (by simpa using pkg.hε₁)).1
        rw [h0, hexp0] at hexp
        exact hy_ne_z hexp.symm
      have hv0_ne : v 0 ≠ 0 := by
        intro hv0
        have hv1 : v 1 = 0 := by
          have hsq : v 1 ^ 2 + v 2 ^ 2 = 0 := by
            have := congrArg (· ^ 2) hs0
            simpa [s, LaunchKernelCoV3D.cylS, Real.sq_sqrt (by positivity : 0 ≤ v 1 ^ 2 + v 2 ^ 2)]
              using this
          nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
        have hv2 : v 2 = 0 := by
          have hsq : v 1 ^ 2 + v 2 ^ 2 = 0 := by
            have := congrArg (· ^ 2) hs0
            simpa [s, LaunchKernelCoV3D.cylS, Real.sq_sqrt (by positivity : 0 ≤ v 1 ^ 2 + v 2 ^ 2)]
              using this
          nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
        apply hψ_ne
        ext a
        have hd_ne := PolarCapScatChart3D.scale_ne_zero c.s₀_pos hz_mem.1.ne' a
        have hmul : psiAt pkg c z y a = d a * v a := by
          simp [v, d, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv,
            mul_inv_cancel_left₀ hd_ne]
        rw [hmul]; fin_cases a <;> simp [hv0, hv1, hv2]
      -- Continuity of `W ↦ v(B_j W)` at `Z`: on an open nhds of `Z`, `|v_W 0| > |v 0|/2` and `s_W < |v 0|/2`!
      set vW : E3 → E3 := fun W =>
        KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η ((P.box j).B.map W)))
          (psiAt pkg c ((P.box j).B.map W) y)
      have hvW_cont : ContinuousAt vW Z := by
        have hmap_c : Continuous (P.box j).B.map := (P.box j).B.continuous_map
        have hψ_cont : ContinuousAt (fun W => psiAt pkg c ((P.box j).B.map W) y) Z := by
          have hM₂ := pkg.hM₂; have hM₃ := pkg.hM₃; have hρh := rhoHi_pos K
          set C_err := 12 * pkg.M₂ * (1 + pkg.M₂ + pkg.M₃) * (1 + rhoHi K) +
            4 * pkg.M₃ * rhoHi K + 32 * pkg.M₂ + 1
          set ρ_diam := min (min (1 / 2) (pkg.ρψ / 6))
            (min (min (NormalCutFlowKernel3D.safeExpRad pkg / 4) (1 / (4 * (pkg.M₂ + pkg.M₃ + 1))))
              (min (famMD D / (40 * C_err)) (2 / (303 * (√(famMD D) + 1)))))
          have hρd_pos : 0 < ρ_diam := by
            have := pkg.hρψ; have := NormalCutFlowKernel3D.safeExpRad_pos pkg
            exact lt_min (lt_min (by norm_num) (by positivity))
              (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
          have hηDiam : c.η ≤ NormalCutFlowKernel3D.etaDiam K ρ_diam :=
            hηD.trans ((min_le_right _ _).trans (min_le_left _ _))
          have hz_half : ‖z‖ ≤ 1 / 2 :=
            (NormalCutFlowKernel3D.norm_le_half_of_etaDiam hρd_pos hηDiam hz_mem).trans (by
              have : ρ_diam ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith)
          have hyz_ψ : ‖y - z‖ ≤ pkg.ρψ := by
            have h1 := NormalCutFlowKernel3D.cap_diam_small hρd_pos hηDiam hz_mem hy
            have h2 : ρ_diam ≤ pkg.ρψ / 6 := (min_le_left _ _).trans (min_le_right _ _)
            linarith [pkg.hρψ]
          have hcd := (pkg.hball c hη_pkg z y (by linarith) hyz_ψ).1
          exact hcd.continuousAt.comp (hmap_c.continuousAt.prodMk continuousAt_const)
        have hsc_c : ∀ a : Fin 3, ContinuousAt (fun W => (scale c.rr c.d c.η ((P.box j).B.map W) a)⁻¹) Z := by
          intro a
          have hd_ne := PolarCapScatChart3D.scale_ne_zero c.s₀_pos hz_mem.1.ne' a
          refine ContinuousAt.inv₀ ?_ hd_ne
          fin_cases a
          · exact (((PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.pow 2).div
              (PolarCapScatChart3D.contDiff_ρc (n := 0)).continuous
              (fun w => (PolarCapScatChart3D.ρc_pos c.s₀_pos w).ne')).continuousAt.comp hmap_c.continuousAt
          · exact (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.continuousAt.comp hmap_c.continuousAt
          · exact (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.continuousAt.comp hmap_c.continuousAt
        refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun a => ?_)
        exact (hsc_c a).mul ((EuclideanSpace.proj a).continuous.continuousAt.comp hψ_cont)
      have hev0 : Ffun =ᶠ[𝓝 Z] 0 := by
        have h1 : ∀ᶠ W in 𝓝 Z, (P.box j).B.map W ∈ c.ch.region :=
          ((hreg_open.preimage (P.box j).B.continuous_map).mem_nhds hz_mem)
        have h2 : ∀ᶠ W in 𝓝 Z, |v 0| / 2 < |vW W 0| :=
          (((EuclideanSpace.proj (0 : Fin 3)).continuous.abs.continuousAt.comp hvW_cont).eventually
            (lt_mem_nhds (by have := abs_pos.2 hv0_ne; linarith)))
        have h3 : ∀ᶠ W in 𝓝 Z, LaunchKernelCoV3D.cylS (vW W) < |v 0| / 2 := by
          have hs_c : ContinuousAt (fun W => LaunchKernelCoV3D.cylS (vW W)) Z := by
            unfold LaunchKernelCoV3D.cylS
            exact ((((EuclideanSpace.proj (1 : Fin 3)).continuous.pow 2).add
              ((EuclideanSpace.proj (2 : Fin 3)).continuous.pow 2)).sqrt).continuousAt.comp hvW_cont
          exact hs_c.eventually (gt_mem_nhds (by change s < |v 0| / 2; rw [hs0]; exact half_pos (abs_pos.2 hv0_ne)))
        filter_upwards [h1, h2, h3] with W hW_reg hW0 hWs
        have hk0 : kernelTrue pkg c F ((P.box j).B.map W) y i m = 0 := by
          rcases kernelTrue_eq_two_posSheet D hDR pkg hηD hW_reg hy i m (F := F) with
            ⟨_, h0⟩ | ⟨hsW, hlW, _⟩
          · exact h0
          · exfalso
            have hlt : |vW W 0| < (1 / 4 : ℝ) * LaunchKernelCoV3D.cylS (vW W) := by
              have : |vW W 0| / LaunchKernelCoV3D.cylS (vW W) < 1 / 4 := by
                simpa [LaunchKernelCoV3D.cylL, abs_div, abs_of_pos hsW] using hlW
              exact (div_lt_iff₀ hsW).1 this
            linarith [abs_pos.2 hv0_ne]
        simp [Ffun, hk0]
      have hF0_val : Ffun Z = 0 := hev0.self_of_nhds
      refine ⟨by rw [hF0_val, abs_zero, zero_mul]; exact htriv_rhs.1, 0, ?_, ?_⟩
      · have hconst := (hasFDerivAt_const (0 : ℝ) Z).congr_of_eventuallyEq hev0
        simpa using hconst.hasLineDerivAt (WeakDerivToFourierH1_3D.ej k)
      · rw [abs_zero, zero_mul]; exact htriv_rhs.2
    · -- `s > 0`! Here `kernelTrue = kernelTrueSmooth` on an OPEN neighborhood of `Z`!
      have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
      set Zt : ℝ → E3 := fun t => Z + t • WeakDerivToFourierH1_3D.ej k
      set zt : ℝ → E3 := fun t => (P.box j).B.map (Zt t)
      set vt : ℝ → E3 := fun t => KernelToBox3D.diagLin
        (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η (zt t))) (psiAt pkg c (zt t) y)
      set st : ℝ → ℝ := fun t => LaunchKernelCoV3D.cylS (vt t)
      -- **Case 3**: `1 / 4 ≤ |l|`! On `{st t > 0}`, `Ffun (Zt t) = G t * psiCut cutEps (lt t) ^ 2`
      -- where `G` is differentiable at `0`, `psiCut cutEps (lt 0) = 0`, so value = `0` AND deriv = `0`!
      by_cases hl_ge : 1 / 4 ≤ |l|
      · have hψ_zero : psiCut cutEps l = 0 :=
          psiCut_eq_zero cutEps_pos (by unfold cutEps; exact hl_ge)
        have hF0_val : Ffun Z = 0 := by
          have hk0 : kernelTrue pkg c F z y i m = 0 := by
            rw [kernelTrue_eq_smooth_of_cylS_pos D hDR pkg hηD hz_mem hy i m hs_pos]
            unfold kernelTrueSmooth; dsimp only []; rw [show v 0 / s = l from rfl, hψ_zero]; ring
          simp [Ffun, z, hk0]
        refine ⟨by rw [hF0_val, abs_zero, zero_mul]; exact htriv_rhs.1, 0, ?_, ?_⟩
        · -- Differentiate `Ffun (Zt t) = G t * psiCut cutEps (vt t 0 / st t) ^ 2` at `t = 0`!
          have hzt_c : Continuous zt := (P.box j).B.continuous_map.comp (by fun_prop)
          have hM₂ := pkg.hM₂; have hM₃ := pkg.hM₃; have hρh := rhoHi_pos K
          set C_err := 12 * pkg.M₂ * (1 + pkg.M₂ + pkg.M₃) * (1 + rhoHi K) +
            4 * pkg.M₃ * rhoHi K + 32 * pkg.M₂ + 1
          set ρ_diam := min (min (1 / 2) (pkg.ρψ / 6))
            (min (min (NormalCutFlowKernel3D.safeExpRad pkg / 4) (1 / (4 * (pkg.M₂ + pkg.M₃ + 1))))
              (min (famMD D / (40 * C_err)) (2 / (303 * (√(famMD D) + 1)))))
          have hρd_pos : 0 < ρ_diam := by
            have := pkg.hρψ; have := NormalCutFlowKernel3D.safeExpRad_pos pkg
            exact lt_min (lt_min (by norm_num) (by positivity))
              (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
          have hηDiam : c.η ≤ NormalCutFlowKernel3D.etaDiam K ρ_diam :=
            hηD.trans ((min_le_right _ _).trans (min_le_left _ _))
          have hz_half : ‖z‖ ≤ 1 / 2 :=
            (NormalCutFlowKernel3D.norm_le_half_of_etaDiam hρd_pos hηDiam hz_mem).trans (by
              have : ρ_diam ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith)
          have hyz_lt : ‖y - z‖ < ρ_diam := NormalCutFlowKernel3D.cap_diam_small hρd_pos hηDiam hz_mem hy
          have hyz_ψ : ‖y - z‖ < pkg.ρψ := by
            have : ρ_diam ≤ pkg.ρψ / 6 := (min_le_left _ _).trans (min_le_right _ _)
            linarith [pkg.hρψ]
          set Lψ := ChartLaunchPsi3D.launchPsi (pullMetric c.O c.rr c.d c.η c.G)
            (pkg.φ (NormalCutFlowKernel3D.capParam c.O c.rr c.d c.η)) pkg.ε₁
          have hψ_cd : ContDiffAt ℝ 3 Lψ (z, y) := (pkg.hball c hη_pkg z y (by linarith) hyz_ψ.le).1
          have hzt_d : DifferentiableAt ℝ zt 0 := by
            have hmap := MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily.box_map P j
            have : zt = fun t => polarBox c.rr c.d c.η (P.ctr j) (Zt t) := by
              ext t; simp [zt, hmap]
            rw [this]; unfold polarBox; fun_prop
          have hψt_d : DifferentiableAt ℝ (fun t => psiAt pkg c (zt t) y) 0 :=
            (hψ_cd.differentiableAt (by norm_num)).comp 0 (hzt_d.prodMk (differentiableAt_const y))
          have hvt_d : ∀ a : Fin 3, DifferentiableAt ℝ (fun t => vt t a) 0 := fun a => by
            have heq : (fun t => vt t a) = fun t => psiAt pkg c (zt t) y a / scale c.rr c.d c.η (zt t) a := by
              ext t; simp [vt, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
            rw [heq]
            have hda : DifferentiableAt ℝ (fun t => scale c.rr c.d c.η (zt t) a) 0 := by
              fin_cases a
              · exact (((PolarCapScatChart3D.contDiff_xc (n := 1)).differentiable one_ne_zero _).pow 2 |>.comp
                  0 hzt_d).div (((PolarCapScatChart3D.contDiff_ρc (n := 1)).differentiable one_ne_zero _).comp
                  0 hzt_d) (PolarCapScatChart3D.ρc_pos c.s₀_pos z).ne'
              · exact ((PolarCapScatChart3D.contDiff_xc (n := 1)).differentiable one_ne_zero _).comp 0 hzt_d
              · exact ((PolarCapScatChart3D.contDiff_xc (n := 1)).differentiable one_ne_zero _).comp 0 hzt_d
            exact ((EuclideanSpace.proj a).differentiableAt.comp 0 hψt_d).div hda
              (PolarCapScatChart3D.scale_ne_zero c.s₀_pos hz_mem.1.ne' a)
          have hst_d : DifferentiableAt ℝ st 0 := by
            have hsq_ne : vt 0 1 ^ 2 + vt 0 2 ^ 2 ≠ 0 := by
              intro h0; have : s = 0 := by unfold s LaunchKernelCoV3D.cylS; rw [show vt 0 = v from rfl] at h0; rw [h0, Real.sqrt_zero]
              linarith
            exact (((hvt_d 1).pow 2).add ((hvt_d 2).pow 2)).sqrt hsq_ne
          have hlt_d : DifferentiableAt ℝ (fun t => vt t 0 / st t) 0 :=
            (hvt_d 0).div hst_d hs_pos.ne'
          have hψ2_d : HasDerivAt (fun t => psiCut cutEps (vt t 0 / st t) ^ 2) 0 0 := by
            have h1 := ((ScatCutKernelFourier3D.contDiff_psiCut cutEps_pos).differentiable
              one_ne_zero _).hasDerivAt.comp 0 hlt_d.hasDerivAt
            have h2 := h1.pow 2
            have hv0 : psiCut cutEps (vt 0 0 / st 0) = 0 := hψ_zero
            simpa [hv0] using h2
          -- Differentiability of the remaining smooth factor `G t` at `t = 0`:
          -- Wait: if `|l| > 1/4`, `psiCut cutEps (vt t 0 / st t) = 0` on a WHOLE nhds of `0`, trivial!
          -- And if `|l| = 1/4`, `psiCut cutEps (vt t 0 / st t) ^ 2 = o(t)` (has value 0 and deriv 0),
          -- so ANY function `G` that is CONTINUOUS at `0` satisfies `HasDerivAt (fun t => G t * f t) 0 0`!!
          -- OH!! WE ONLY NEED `ContinuousAt G 0`, NOT `DifferentiableAt G 0`!!
          have hG_cont : ContinuousAt (fun t =>
              sT c.ch 0 (P.box j).B (Zt t) * phiScale R (Zt t) *
                (let d' := scale c.rr c.d c.η (zt t)
                 let v' := vt t
                 let s' := st t
                 let A' := fderiv ℝ (psiAt pkg c (zt t)) y
                 let B' := fderiv ℝ (expAt pkg c (zt t)) (psiAt pkg c (zt t) y)
                 let l' := v' 0 / s'
                 let cθ' := v' 1 / s'
                 let sθ' := v' 2 / s'
                 let κ' := bendForm (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                   (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                   (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t)) cθ' sθ'
                 let vArr' : Fin 3 → ℝ := fun a =>
                   (B' (s'⁻¹ • psiAt pkg c (zt t) y)) a / scale c.rr c.d c.η y a
                 2 * (ρc c.rr c.d c.η (zt t) / xc c.rr c.d c.η (zt t) ^ 4) * s'⁻¹ ^ 2 *
                   A'.toLinearMap.det *
                   KernelToBox3D.ownBendWeight F (ScatteringTensorFrozenOp3D.chiScaleRadius F)
                     (ScatteringTensorFrozenOp3D.chiScale F) κ' l' *
                   rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η (zt t)) *
                   kernelTensorVec l' cθ' sθ' i *
                   kernelTensorVec (vArr' 0) (vArr' 1) (vArr' 2) m)) 0 := by
            have hAt_c : ContinuousAt (fun t => fderiv ℝ (psiAt pkg c (zt t)) y) 0 := by
              have hevA : ∀ᶠ t in 𝓝 (0 : ℝ), fderiv ℝ (psiAt pkg c (zt t)) y =
                  (fderiv ℝ Lψ (zt t, y)).comp (ContinuousLinearMap.inr ℝ E3 E3) := by
                have hopen : IsOpen {t : ℝ | ‖zt t‖ < 1 ∧ ‖y - zt t‖ < pkg.ρψ} :=
                  (isOpen_lt hzt_c.norm continuous_const).inter
                    (isOpen_lt (continuous_const.sub hzt_c).norm continuous_const)
                filter_upwards [hopen.mem_nhds ⟨by linarith, hyz_ψ⟩] with t ⟨ht1, ht2⟩
                have hcd := (pkg.hball c hη_pkg (zt t) y ht1.le ht2.le).1
                exact ((hcd.differentiableAt (by norm_num)).hasFDerivAt.comp y
                  ((hasFDerivAt_const (zt t) y).prodMk (hasFDerivAt_id y))).fderiv
              refine ContinuousAt.congr ?_ (hevA.mono fun _ h => h.symm)
              have hfd_c := (hψ_cd.fderiv_right (by norm_num)).continuousAt.comp
                (hzt_c.continuousAt.prodMk continuousAt_const)
              exact ((ContinuousLinearMap.compL ℝ E3 (E3 × E3) E3).flip
                (ContinuousLinearMap.inr ℝ E3 E3)).continuous.continuousAt.comp hfd_c
            have hBt_c : ContinuousAt (fun t => fderiv ℝ (expAt pkg c (zt t)) (psiAt pkg c (zt t) y)) 0 := by
              obtain ⟨C, S, hFam⟩ := pkg.hFam c hη_pkg
              have hcd_exp := hFam.expMap_contDiff
              have hmem : (z, psiAt pkg c z y) ∈ Metric.ball (0 : E3) 2 ×ˢ Metric.ball (0 : E3) pkg.ε := by
                refine ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith, ?_⟩
                rw [Metric.mem_ball, dist_zero_right]
                have := (pkg.hball c hη_pkg z y (by linarith) hyz_ψ.le).2.2.2.1
                linarith [pkg.hε₁_le]
              have hcd2 : ContDiffAt ℝ 2 (fun p : E3 × E3 => expAt pkg c p.1 p.2) (z, psiAt pkg c z y) :=
                hcd_exp.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hmem)
              have hevB : ∀ᶠ t in 𝓝 (0 : ℝ),
                  fderiv ℝ (expAt pkg c (zt t)) (psiAt pkg c (zt t) y) =
                  (fderiv ℝ (fun p : E3 × E3 => expAt pkg c p.1 p.2) (zt t, psiAt pkg c (zt t) y)).comp
                    (ContinuousLinearMap.inr ℝ E3 E3) := by
                have hp_c : ContinuousAt (fun t => (zt t, psiAt pkg c (zt t) y)) 0 :=
                  hzt_c.continuousAt.prodMk hψt_d.continuousAt
                filter_upwards [hp_c.preimage_mem_nhds
                  ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hmem)] with t ht
                have hcdt := hcd_exp.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ht)
                exact ((hcdt.differentiableAt (by norm_num)).hasFDerivAt.comp _
                  ((hasFDerivAt_const (zt t) _).prodMk (hasFDerivAt_id _))).fderiv
              refine ContinuousAt.congr ?_ (hevB.mono fun _ h => h.symm)
              have hfd_c := (hcd2.fderiv_right (by norm_num)).continuousAt.comp
                (hzt_c.continuousAt.prodMk hψt_d.continuousAt)
              exact ((ContinuousLinearMap.compL ℝ E3 (E3 × E3) E3).flip
                (ContinuousLinearMap.inr ℝ E3 E3)).continuous.continuousAt.comp hfd_c
            have hsT_c : ContinuousAt (fun t => sT c.ch 0 (P.box j).B (Zt t)) 0 := by
              have hev : (fun t => sT c.ch 0 (P.box j).B (Zt t)) =ᶠ[𝓝 (0 : ℝ)]
                  fun t => √((P.box j).B.jac) * (xc c.rr c.d c.η (zt t) ^ 2)⁻¹ := by
                filter_upwards [(hreg_open.preimage hzt_c).mem_nhds hz_mem] with t ht
                unfold sT
                have hdens : (c.ch.dens 0 (zt t) : ℝ) = (xc c.rr c.d c.η (zt t) ^ 4)⁻¹ :=
                  eq_inv_of_mul_eq_one_right (xc_pow_four_mul_dens_zero ht)
                change √((P.box j).B.jac * (c.ch.dens 0 (zt t) : ℝ)) = _
                rw [hdens, Real.sqrt_mul (P.box j).B.jac_pos.le, Real.sqrt_inv,
                  show xc c.rr c.d c.η (zt t) ^ 4 = (xc c.rr c.d c.η (zt t) ^ 2) ^ 2 by ring,
                  Real.sqrt_sq (sq_nonneg _)]
              refine ContinuousAt.congr ?_ (hev.mono fun _ h => h.symm)
              exact continuousAt_const.mul
                (((PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.continuousAt.comp
                  hzt_c.continuousAt |>.pow 2).inv₀ (pow_ne_zero 2 hz_mem.1.ne'))
            have hdet_c : ContinuousAt (fun t => (fderiv ℝ (psiAt pkg c (zt t)) y).toLinearMap.det) 0 := by
              let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
              let toMat : (E3 →L[ℝ] E3) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
                LinearMap.toContinuousLinearMap
                  { toFun := fun L => LinearMap.toMatrix e e L.toLinearMap
                    map_add' := fun L₁ L₂ => by ext a b; simp [LinearMap.toMatrix_apply]
                    map_smul' := fun r L => by ext a b; simp [LinearMap.toMatrix_apply] }
              have heq : (fun t => (fderiv ℝ (psiAt pkg c (zt t)) y).toLinearMap.det) =
                  fun t => (toMat (fderiv ℝ (psiAt pkg c (zt t)) y)).det := by
                ext t; exact (LinearMap.det_toMatrix e _).symm
              rw [heq]
              exact (Matrix.continuous_det.continuousAt.comp (toMat.continuous.continuousAt.comp hAt_c))
            have hκ_c : ContinuousAt (fun t => bendForm
                (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                (vt t 1 / st t) (vt t 2 / st t)) 0 := by
              have hη_chr : c.η ≤ PolarBoxFamily3D.etaChr K :=
                (hη_pkg.trans pkg.hη₁_le).trans (min_le_left _ _)
              have ha1 := (BoxModelChristoffel3D.contDiff_a1C_on c hη_chr).continuousOn.continuousAt
                (hreg_open.mem_nhds hz_mem) |>.comp hzt_c.continuousAt
              have ha2 := (BoxModelChristoffel3D.contDiff_a2C_on c hη_chr).continuousOn.continuousAt
                (hreg_open.mem_nhds hz_mem) |>.comp hzt_c.continuousAt
              have hb := (BoxModelChristoffel3D.contDiff_bC_on c hη_chr).continuousOn.continuousAt
                (hreg_open.mem_nhds hz_mem) |>.comp hzt_c.continuousAt
              have hcθ := (hvt_d 1).continuousAt.div hst_d.continuousAt hs_pos.ne'
              have hsθ := (hvt_d 2).continuousAt.div hst_d.continuousAt hs_pos.ne'
              unfold bendForm; fun_prop (disch := assumption)
            have hκ0_ge : κ_min ≤ bendForm
                (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z)
                (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z)
                (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z) (v 1 / s) (v 2 / s) := by
              obtain ⟨_, _, hbend⟩ := cap_chart_bounds D hDR pkg hηKB
              set θ := Complex.arg ⟨v 1 / s, v 2 / s⟩
              have hu : (v 1 / s) ^ 2 + (v 2 / s) ^ 2 = 1 := by
                rw [div_pow, div_pow, ← add_div, show s ^ 2 = v 1 ^ 2 + v 2 ^ 2 from
                  Real.sq_sqrt (by positivity)]; exact div_self (by positivity)
              have hζ : ‖(⟨v 1 / s, v 2 / s⟩ : ℂ)‖ = 1 := by
                rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [hu]
              have hζ0 : (⟨v 1 / s, v 2 / s⟩ : ℂ) ≠ 0 := fun h => by rw [h, norm_zero] at hζ; norm_num at hζ
              have hc : Real.cos θ = v 1 / s := by rw [Complex.cos_arg hζ0, hζ, div_one]
              have hs' : Real.sin θ = v 2 / s := by rw [Complex.sin_arg, hζ, div_one]
              have := hbend z hz_mem θ; unfold ownBendAt at this; rwa [hc, hs'] at this
            have hown_c : ContinuousAt (fun t => KernelToBox3D.ownBendWeight F
                (ScatteringTensorFrozenOp3D.chiScaleRadius F) (ScatteringTensorFrozenOp3D.chiScale F)
                (bendForm (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                  (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                  (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                  (vt t 1 / st t) (vt t 2 / st t)) (vt t 0 / st t)) 0 := by
              obtain ⟨_, hMd, _⟩ := hMχ _ hκ0_ge
              unfold KernelToBox3D.ownBendWeight
              refine (hMd.continuousAt.comp hκ_c).mul ?_
              have hκ_ne : bendForm (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z)
                  (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z)
                  (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z) (v 1 / s) (v 2 / s) ≠ 0 :=
                (hκ_pos.trans_le hκ0_ge).ne'
              exact Real.continuous_exp.continuousAt.comp
                (((hlt_d.continuousAt.pow 2).const_mul F).div (hκ_c.const_mul 2) (by positivity)).neg
            have hvArr_c : ∀ a : Fin 3, ContinuousAt (fun t =>
                (fderiv ℝ (expAt pkg c (zt t)) (psiAt pkg c (zt t) y)
                  ((st t)⁻¹ • psiAt pkg c (zt t) y)) a / scale c.rr c.d c.η y a) 0 := fun a =>
              (((EuclideanSpace.proj a).continuous.continuousAt.comp
                (hBt_c.clm_apply ((hst_d.continuousAt.inv₀ hs_pos.ne').smul hψt_d.continuousAt))).div_const _)
            have hkt1_c : ContinuousAt (fun t => kernelTensorVec (vt t 0 / st t) (vt t 1 / st t) (vt t 2 / st t) i) 0 := by
              have hc1 := hlt_d.continuousAt
              have hc2 := (hvt_d 1).continuousAt.div hst_d.continuousAt hs_pos.ne'
              have hc3 := (hvt_d 2).continuousAt.div hst_d.continuousAt hs_pos.ne'
              fin_cases i <;> unfold kernelTensorVec <;> dsimp only [] <;> fun_prop (disch := assumption)
            have hkt2_c : ContinuousAt (fun t => kernelTensorVec
                ((fderiv ℝ (expAt pkg c (zt t)) (psiAt pkg c (zt t) y) ((st t)⁻¹ • psiAt pkg c (zt t) y)) 0 / scale c.rr c.d c.η y 0)
                ((fderiv ℝ (expAt pkg c (zt t)) (psiAt pkg c (zt t) y) ((st t)⁻¹ • psiAt pkg c (zt t) y)) 1 / scale c.rr c.d c.η y 1)
                ((fderiv ℝ (expAt pkg c (zt t)) (psiAt pkg c (zt t) y) ((st t)⁻¹ • psiAt pkg c (zt t) y)) 2 / scale c.rr c.d c.η y 2) m) 0 := by
              have hc0 := hvArr_c 0; have hc1 := hvArr_c 1; have hc2 := hvArr_c 2
              fin_cases m <;> unfold kernelTensorVec <;> dsimp only [] <;> fun_prop (disch := assumption)
            have hphi_c : ContinuousAt (fun t => phiScale R (Zt t)) 0 :=
              ((contDiff_phiScale hR0).continuous.continuousAt.comp (by fun_prop))
            have hρx_c : ContinuousAt (fun t => ρc c.rr c.d c.η (zt t) / xc c.rr c.d c.η (zt t) ^ 4) 0 :=
              ((PolarCapScatChart3D.contDiff_ρc (n := 0)).continuous.continuousAt.comp hzt_c.continuousAt).div
                (((PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.continuousAt.comp hzt_c.continuousAt).pow 4)
                (pow_ne_zero 4 hz_mem.1.ne')
            have heF_c : ContinuousAt (fun t => rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η (zt t))) 0 :=
              Real.continuous_exp.continuousAt.comp (continuousAt_const.sub
                (continuousAt_const.div
                  ((PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.continuousAt.comp hzt_c.continuousAt)
                  hz_mem.1.ne'))
            have hs2_c : ContinuousAt (fun t => (st t)⁻¹ ^ 2) 0 :=
              (hst_d.continuousAt.inv₀ hs_pos.ne').pow 2
            exact (((((((((hsT_c.mul hphi_c).mul (continuousAt_const.mul hρx_c)).mul hs2_c).mul
              hdet_c).mul hown_c).mul heF_c).mul hkt1_c).mul hkt2_c)
          -- Product of `ContinuousAt G 0` and `HasDerivAt f 0 0` with `f 0 = 0` has `HasDerivAt (G * f) 0 0`!
          have hprod0 : HasDerivAt (fun t => (sT c.ch 0 (P.box j).B (Zt t) * phiScale R (Zt t) *
              (let d' := scale c.rr c.d c.η (zt t)
               let v' := vt t
               let s' := st t
               let A' := fderiv ℝ (psiAt pkg c (zt t)) y
               let B' := fderiv ℝ (expAt pkg c (zt t)) (psiAt pkg c (zt t) y)
               let l' := v' 0 / s'
               let cθ' := v' 1 / s'
               let sθ' := v' 2 / s'
               let κ' := bendForm (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                 (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                 (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t)) cθ' sθ'
               let vArr' : Fin 3 → ℝ := fun a =>
                 (B' (s'⁻¹ • psiAt pkg c (zt t) y)) a / scale c.rr c.d c.η y a
               2 * (ρc c.rr c.d c.η (zt t) / xc c.rr c.d c.η (zt t) ^ 4) * s'⁻¹ ^ 2 *
                 A'.toLinearMap.det *
                 KernelToBox3D.ownBendWeight F (ScatteringTensorFrozenOp3D.chiScaleRadius F)
                   (ScatteringTensorFrozenOp3D.chiScale F) κ' l' *
                 rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η (zt t)) *
                 kernelTensorVec l' cθ' sθ' i *
                 kernelTensorVec (vArr' 0) (vArr' 1) (vArr' 2) m)) *
              psiCut cutEps (vt t 0 / st t) ^ 2) 0 0 := by
            rw [hasDerivAt_iff_tendsto_slope_zero]
            have hf_sl := (hasDerivAt_iff_tendsto_slope_zero.1 hψ2_d)
            have hf0 : psiCut cutEps (vt 0 0 / st 0) ^ 2 = 0 := by simp [hψ_zero]
            have heq_sl : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
                t⁻¹ • (_ * psiCut cutEps (vt t 0 / st t) ^ 2 - _ * psiCut cutEps (vt 0 0 / st 0) ^ 2) =
                (sT c.ch 0 (P.box j).B (Zt t) * phiScale R (Zt t) *
                  (let d' := scale c.rr c.d c.η (zt t); let v' := vt t; let s' := st t
                   let A' := fderiv ℝ (psiAt pkg c (zt t)) y
                   let B' := fderiv ℝ (expAt pkg c (zt t)) (psiAt pkg c (zt t) y)
                   let l' := v' 0 / s'; let cθ' := v' 1 / s'; let sθ' := v' 2 / s'
                   let κ' := bendForm (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                     (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                     (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t)) cθ' sθ'
                   let vArr' : Fin 3 → ℝ := fun a =>
                     (B' (s'⁻¹ • psiAt pkg c (zt t) y)) a / scale c.rr c.d c.η y a
                   2 * (ρc c.rr c.d c.η (zt t) / xc c.rr c.d c.η (zt t) ^ 4) * s'⁻¹ ^ 2 *
                     A'.toLinearMap.det *
                     KernelToBox3D.ownBendWeight F (ScatteringTensorFrozenOp3D.chiScaleRadius F)
                       (ScatteringTensorFrozenOp3D.chiScale F) κ' l' *
                     rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η (zt t)) *
                     kernelTensorVec l' cθ' sθ' i *
                     kernelTensorVec (vArr' 0) (vArr' 1) (vArr' 2) m)) *
                  (t⁻¹ • (psiCut cutEps (vt t 0 / st t) ^ 2 - psiCut cutEps (vt 0 0 / st 0) ^ 2)) :=
              Filter.Eventually.of_forall fun t => by simp only [hf0, mul_zero, sub_zero, smul_eq_mul]; ring
            refine ((hG_cont.tendsto.mono_left nhdsWithin_le_nhds).mul hf_sl).congr'
              (heq_sl.mono fun _ h => h.symm) |>.trans ?_
            simp
          have hevF : (fun t => Ffun (Zt t)) =ᶠ[𝓝 (0 : ℝ)] fun t =>
              (sT c.ch 0 (P.box j).B (Zt t) * phiScale R (Zt t) *
                (let d' := scale c.rr c.d c.η (zt t); let v' := vt t; let s' := st t
                 let A' := fderiv ℝ (psiAt pkg c (zt t)) y
                 let B' := fderiv ℝ (expAt pkg c (zt t)) (psiAt pkg c (zt t) y)
                 let l' := v' 0 / s'; let cθ' := v' 1 / s'; let sθ' := v' 2 / s'
                 let κ' := bendForm (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                   (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                   (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t)) cθ' sθ'
                 let vArr' : Fin 3 → ℝ := fun a =>
                   (B' (s'⁻¹ • psiAt pkg c (zt t) y)) a / scale c.rr c.d c.η y a
                 2 * (ρc c.rr c.d c.η (zt t) / xc c.rr c.d c.η (zt t) ^ 4) * s'⁻¹ ^ 2 *
                   A'.toLinearMap.det *
                   KernelToBox3D.ownBendWeight F (ScatteringTensorFrozenOp3D.chiScaleRadius F)
                     (ScatteringTensorFrozenOp3D.chiScale F) κ' l' *
                   rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η (zt t)) *
                   kernelTensorVec l' cθ' sθ' i *
                   kernelTensorVec (vArr' 0) (vArr' 1) (vArr' 2) m)) *
                psiCut cutEps (vt t 0 / st t) ^ 2 := by
            filter_upwards [(hreg_open.preimage hzt_c).mem_nhds hz_mem,
              hst_d.continuousAt.eventually (lt_mem_nhds hs_pos)] with t hreg_t hs_t
            dsimp only [Ffun]
            rw [kernelTrue_eq_smooth_of_cylS_pos D hDR pkg hηD hreg_t hy i m hs_t]
            unfold kernelTrueSmooth; dsimp only []; ring
          exact hprod0.congr_of_eventuallyEq hevF
        · rw [abs_zero, zero_mul]; exact htriv_rhs.2
      · -- **Case 4 (MAIN FAR CASE)**: `Z ∈ boxSet (3R/4)`, `s > 0`, `|l| < 1/4`, `y ∉ nbrSet c R B_j`!
        push Not at hl_ge
        have hdsc_ge : s₀ ≤ dscLaunch pkg c z y :=
          dscLaunch_ge_sqrt_R_of_not_nbrSet D hDR pkg hR hη hF j hZ hy hy_far hs_pos hl_ge
        have hsqrtR : 2 ≤ √R := by rw [Real.le_sqrt (by norm_num) hR0.le]; norm_num; linarith
        -- Since `dscLaunch = |l|*s + s < (5/4)*s` and `s₀ = farSepConst * √R`:
        -- wait: `dscLaunch_ge_sqrt_R_of_not_nbrSet` actually proves `farSepConst * √R ≤ s`!
        -- From `s₀ ≤ dscLaunch < (5/4) * s`, we also have `(4/5) * s₀ ≤ s`; AND directly `s ≥ s₀ ≥ 2 * farSepConst`!
        have hdsc_le : dscLaunch pkg c z y ≤ (5 / 4 : ℝ) * s := by
          unfold dscLaunch
          have hv0 : |psiAt pkg c z y 0 / d 0| = |l| * s := by
            have h1 : psiAt pkg c z y 0 / d 0 = v 0 := by
              simp [v, d, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
            rw [h1, show l = v 0 / s from rfl, abs_div, abs_of_pos hs_pos, div_mul_cancel₀ _ hs_pos.ne']
          have hv12 : √((psiAt pkg c z y 1 / d 1) ^ 2 + (psiAt pkg c z y 2 / d 2) ^ 2) = s := by
            have h1 : psiAt pkg c z y 1 / d 1 = v 1 := by
              simp [v, d, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
            have h2 : psiAt pkg c z y 2 / d 2 = v 2 := by
              simp [v, d, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
            rw [h1, h2]; rfl
          change |psiAt pkg c z y 0 / d 0| + √((psiAt pkg c z y 1 / d 1) ^ 2 + (psiAt pkg c z y 2 / d 2) ^ 2) ≤ _
          rw [hv0, hv12]; nlinarith [hl_ge]
        have hs_ge_smin : s_min ≤ s := by
          -- Note: `s₀ = farSepConst * √R ≥ 2 * farSepConst = s_min` AND we strengthen `dscLaunch_ge` or use `(4/5)*s₀`!
          -- Better: in `sec3a`, `dscLaunch_ge_sqrt_R_of_not_nbrSet` ALREADY proved `farSepConst * √R ≤ s` (line 225)!
          -- Using `dscLaunch_ge_sqrt_R_of_not_nbrSet`'s `s ≥ s₀` directly:
          -- (Let's note: we will expose `hs_ge` in `dscLaunch_ge_sqrt_R_of_not_nbrSet` as a 2-conjunct `s₀ ≤ s ∧ s₀ ≤ dscLaunch`!)
          have h1 : s₀ ≤ s := (dscLaunch_ge_sqrt_R_of_not_nbrSet D hDR pkg hR hη hF j hZ hy hy_far hs_pos hl_ge).1
          dsimp only [s_min, s₀]; have := farSepConst_pos K pkg; nlinarith
        -- Invoke `far_geom_derivs` and `far_matrix_vel_derivs`!
        obtain ⟨dv, ds, dl, dcθ, dsθ, dκ, dsT, dρx, deF,
          _, _, hst_d, hds_bd, hlt_d, hdl_bd, hcθ_d, hdcθ_bd, hsθ_d, hdsθ_bd,
          hκt_d, hdκ_bd, hsT_d, hdsT_bd, hρx_d, hdρx_bd, heF_d, hdeF_bd⟩ :=
          far_geom_derivs D hDR pkg hR hη hF j hZ hy k hs_ge_smin hl_ge
        obtain ⟨ddet, dvArr, hdet0_le, hdet_d, hddet_bd, hvArr_d⟩ :=
          far_matrix_vel_derivs D hDR pkg hR hη hF j hZ hy k hs_ge_smin hl_ge
        -- Ray setup + combined exponential decay!
        set q := LaunchKernelCoV3D.launchCoord d (psiAt pkg c z) y
        have hd_ne : ∀ idx : Fin 3, d idx ≠ 0 := fun idx =>
          PolarCapScatChart3D.scale_ne_zero c.s₀_pos hz_mem.1.ne' idx
        have hv_re : KernelToBox3D.diagLin d v = psiAt pkg c z y := by
          ext idx; simp [v, d, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv,
            mul_inv_cancel_left₀ (hd_ne idx)]
        have hpsi_q : psiAt pkg c z y = s • KernelToBox3D.diagLin d
            (LaunchSphereCoV3D.lv l q.1) := by
          rw [← hv_re, ← map_smul]; congr 1
          have := cylS_smul_lv_cylInv (v := v) hs_pos.ne'
          simpa [s, l, q, LaunchKernelCoV3D.launchCoord, v] using this.symm
        have hray := exp_ray_second_order D hDR pkg hηD hz_mem hy hl_ge hpsi_q
        have hexp_dec := exp_ray_combined_decay D hDR pkg hF hηD hz_mem hy hl_ge hs_pos hpsi_q
        -- Match `ownBendAt c z q.1` with `κ0`!
        set κ0 := ownBendAt c z q.1
        obtain ⟨_, _, hbend⟩ := cap_chart_bounds D hDR pkg hηKB
        have hκ0_ge : κ_min ≤ κ0 := hbend z hz_mem q.1
        have hκ0_pos : 0 < κ0 := hκ_pos.trans_le hκ0_ge
        have hcos_q : Real.cos q.1 = v 1 / s := by
          have := congrArg (fun u : E3 => u 1) (cylS_smul_lv_cylInv (v := v) hs_pos.ne')
          simp only [PiLp.smul_apply, smul_eq_mul, LaunchSphereCoV3D.lv,
            Matrix.cons_val_one, Matrix.head_cons] at this
          field_simp [hs_pos.ne']; linarith
        have hsin_q : Real.sin q.1 = v 2 / s := by
          have := congrArg (fun u : E3 => u 2) (cylS_smul_lv_cylInv (v := v) hs_pos.ne')
          simp only [PiLp.smul_apply, smul_eq_mul, LaunchSphereCoV3D.lv,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
          field_simp [hs_pos.ne']; linarith
        have hκ0_eq : bendForm (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z)
            (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z)
            (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z) (v 1 / s) (v 2 / s) = κ0 := by
          unfold κ0 ownBendAt; rw [hcos_q, hsin_q]
        -- `vArr 0`..`2` value bounds from `exp_ray_second_order`!
        have hvArr0_le : |(fderiv ℝ (expAt pkg c z) (psiAt pkg c z y) (s⁻¹ • psiAt pkg c z y)) 0 /
            scale c.rr c.d c.η y 0| ≤ B_v * (1 + s) := by
          have h1 := hray.2.2.2.2.2.2.2.2.2.2.2.1
          have heq : NormalCutFlowKernel3D.expArrivalVel pkg c z (q.1, l, s) 0 =
              (fderiv ℝ (expAt pkg c z) (psiAt pkg c z y) (s⁻¹ • psiAt pkg c z y)) 0 /
                scale c.rr c.d c.η y 0 := by
            unfold NormalCutFlowKernel3D.expArrivalVel
            rw [← hpsi_q, hray.2.1, show s⁻¹ • psiAt pkg c z y = KernelToBox3D.diagLin d (LaunchSphereCoV3D.lv l q.1) by
              rw [hpsi_q, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]]
            simp [KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
          rw [heq, abs_of_pos hs_pos] at h1
          have : C_v ≤ B_v := (by linarith : C_v ≤ C_v + 4).trans (le_max_left _ _)
          exact h1.trans (mul_le_mul_of_nonneg_right this (by positivity))
        have hvArr1_le : |(fderiv ℝ (expAt pkg c z) (psiAt pkg c z y) (s⁻¹ • psiAt pkg c z y)) 1 /
            scale c.rr c.d c.η y 1| ≤ B_v * (1 + s) := by
          have h1 := hray.2.2.2.2.2.2.2.2.2.2.2.2.1
          have heq : NormalCutFlowKernel3D.expArrivalVel pkg c z (q.1, l, s) 1 =
              (fderiv ℝ (expAt pkg c z) (psiAt pkg c z y) (s⁻¹ • psiAt pkg c z y)) 1 /
                scale c.rr c.d c.η y 1 := by
            unfold NormalCutFlowKernel3D.expArrivalVel
            rw [← hpsi_q, hray.2.1, show s⁻¹ • psiAt pkg c z y = KernelToBox3D.diagLin d (LaunchSphereCoV3D.lv l q.1) by
              rw [hpsi_q, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]]
            simp [KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
          rw [heq] at h1
          have hCv : 0 ≤ C_v := by have := K.rlo_pos; have := pkg.hM₂; have := rhoHi_pos K; positivity
          have : 4 ≤ B_v := (by linarith : (4 : ℝ) ≤ C_v + 4).trans (le_max_left _ _)
          nlinarith [h1, hs_pos]
        have hvArr2_le : |(fderiv ℝ (expAt pkg c z) (psiAt pkg c z y) (s⁻¹ • psiAt pkg c z y)) 2 /
            scale c.rr c.d c.η y 2| ≤ B_v * (1 + s) := by
          have h1 := hray.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have heq : NormalCutFlowKernel3D.expArrivalVel pkg c z (q.1, l, s) 2 =
              (fderiv ℝ (expAt pkg c z) (psiAt pkg c z y) (s⁻¹ • psiAt pkg c z y)) 2 /
                scale c.rr c.d c.η y 2 := by
            unfold NormalCutFlowKernel3D.expArrivalVel
            rw [← hpsi_q, hray.2.1, show s⁻¹ • psiAt pkg c z y = KernelToBox3D.diagLin d (LaunchSphereCoV3D.lv l q.1) by
              rw [hpsi_q, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]]
            simp [KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
          rw [heq] at h1
          have hCv : 0 ≤ C_v := by have := K.rlo_pos; have := pkg.hM₂; have := rhoHi_pos K; positivity
          have : 4 ≤ B_v := (by linarith : (4 : ℝ) ≤ C_v + 4).trans (le_max_left _ _)
          nlinarith [h1, hs_pos]
        -- `majKernelCut` value at `(z, y)`!
        have hmaj_eq : ‖majKernelCut D pkg c F s₀ (z, y)‖ =
            (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
              (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) *
              rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 *
              xc c.rr c.d c.η y ^ 4 := by
          unfold majKernelCut
          have hcond : z ∈ c.ch.region ∧ y ∈ c.ch.region ∧ 0 < s ∧ |l| < 1 / 4 ∧
              s₀ ≤ dscLaunch pkg c z y := ⟨hz_mem, hy, hs_pos, hl_ge, hdsc_ge⟩
          simp only [hcond, and_self, ite_true, Complex.norm_real, Real.norm_eq_abs]
          have hρp := PolarCapScatChart3D.ρc_pos c.s₀_pos z
          have hxz := hz_mem.1; have hxy := hy.1
          have hstep : 0 ≤ (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
              rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) := by split_ifs <;> positivity
          exact abs_of_nonneg (by positivity)
        -- Key bridge: `(1 + s)^8 * s⁻¹^2 * rexp (-2 * c_dec * s) ≤ (25/16) * C_abs8 * rexp (-(c_dec/2) * dscLaunch) / dscLaunch^2`!
        have habs_bridge : (1 + s) ^ 8 * s⁻¹ ^ 2 * rexp (-2 * c_dec * s) ≤
            (25 / 16 : ℝ) * C_abs8 *
              rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 := by
          have hdsc_pos : 0 < dscLaunch pkg c z y := lt_of_lt_of_le (by positivity) hdsc_ge
          have hinv_s : s⁻¹ ^ 2 ≤ (25 / 16 : ℝ) / dscLaunch pkg c z y ^ 2 := by
            rw [inv_pow, div_le_div_iff₀ (sq_pos_of_pos hs_pos) (sq_pos_of_pos hdsc_pos)]
            have : dscLaunch pkg c z y ^ 2 ≤ ((5 / 4 : ℝ) * s) ^ 2 :=
              pow_le_pow_left₀ hdsc_pos.le hdsc_le 2
            nlinarith
          have hexp_abs : (1 + s) ^ 8 * rexp (-2 * c_dec * s) ≤
              C_abs8 * rexp (-(c_dec / 2) * dscLaunch pkg c z y) := by
            have h1 := one_add_pow_mul_exp_neg_le 8 hc_dec hs_pos.le
            have h2 : rexp (-2 * c_dec * s) = rexp (-c_dec * s) * rexp (-c_dec * s) := by
              rw [← Real.exp_add]; congr 1; ring
            have h3 : rexp (-c_dec * s) ≤ rexp (-(c_dec / 2) * dscLaunch pkg c z y) :=
              Real.exp_le_exp.2 (by nlinarith [hdsc_le, hc_dec])
            have h4 : rexp (-(c_dec / 2) * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
            calc (1 + s) ^ 8 * rexp (-2 * c_dec * s)
                = ((1 + s) ^ 8 * rexp (-c_dec * s)) * rexp (-c_dec * s) := by rw [h2]; ring
              _ ≤ (C_abs8 * rexp (-(c_dec / 2) * s)) * rexp (-(c_dec / 2) * dscLaunch pkg c z y) :=
                  mul_le_mul h1 h3 (Real.exp_pos _).le (by positivity)
              _ ≤ (C_abs8 * 1) * rexp (-(c_dec / 2) * dscLaunch pkg c z y) := by gcongr
              _ = C_abs8 * rexp (-(c_dec / 2) * dscLaunch pkg c z y) := by rw [mul_one]
          calc (1 + s) ^ 8 * s⁻¹ ^ 2 * rexp (-2 * c_dec * s)
              = s⁻¹ ^ 2 * ((1 + s) ^ 8 * rexp (-2 * c_dec * s)) := by ring
            _ ≤ ((25 / 16 : ℝ) / dscLaunch pkg c z y ^ 2) *
                  (C_abs8 * rexp (-(c_dec / 2) * dscLaunch pkg c z y)) :=
                mul_le_mul hinv_s hexp_abs (by positivity) (by positivity)
            _ = (25 / 16 : ℝ) * C_abs8 *
                  rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 := by ring
        -- Collect `HasDerivAt` and value/derivative bounds for ALL 10 factors of `Ffun (Zt t)`!
        have h1_le_s : 1 ≤ 1 + s := by linarith
        have h1_le_s8 : 1 ≤ (1 + s) ^ 8 := one_le_pow₀ h1_le_s
        -- Factor 1: `sT(Zt t)` (`|val| = sT Z`, `|deriv| ≤ 16 * sT Z`)
        -- Factor 2: `phiScale R (Zt t)` (`|val| ≤ 1`, `|deriv| ≤ GφUnit`)
        have hphi_d : ∃ dφ : ℝ, HasDerivAt (fun t => phiScale R (Zt t)) dφ 0 ∧ |dφ| ≤ GφUnit := by
          have hd := ((contDiff_phiScale hR0).differentiable one_ne_zero Z).hasFDerivAt.hasLineDerivAt
            (WeakDerivToFourierH1_3D.ej k)
          refine ⟨_, hd, ?_⟩
          calc |fderiv ℝ (phiScale R) Z (WeakDerivToFourierH1_3D.ej k)|
              ≤ ‖fderiv ℝ (phiScale R) Z‖ * ‖WeakDerivToFourierH1_3D.ej k‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (GφUnit / R) * 1 := by
                rw [show ‖WeakDerivToFourierH1_3D.ej k‖ = 1 by simp [WeakDerivToFourierH1_3D.ej]]
                exact mul_le_mul_of_nonneg_right (fderiv_phiScale_le hR0 Z) zero_le_one
            _ ≤ GφUnit := by
                rw [mul_one, div_le_iff₀ hR0]; nlinarith [GφUnit_nonneg]
        obtain ⟨dφ, hφ_d, hdφ_bd⟩ := hphi_d
        have hφ_val : |phiScale R Z| ≤ 1 := abs_phiScale_le hR0 Z
        -- Factor 3: `2 * (ρc / xc^4)` (from `hρx_d`, `hdρx_bd`)
        -- Factor 4: `s⁻¹ ^ 2`
        have hs2_d : HasDerivAt (fun t => (st t)⁻¹ ^ 2) (-2 * (st 0)⁻¹ ^ 3 * ds) 0 := by
          have h1 := (hst_d.inv hs_pos.ne').pow 2
          exact h1.congr_deriv (by field_simp [hs_pos.ne']; ring)
        have hds2_bd : |-2 * (st 0)⁻¹ ^ 3 * ds| ≤ (4 * C_dv / s_min) * (1 + s ^ 2) * s⁻¹ ^ 2 := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_pow, abs_inv, abs_of_pos hs_pos]
          have hinv : s⁻¹ ≤ s_min⁻¹ := inv_anti₀ hs_min_pos hs_ge_smin
          calc 2 * s⁻¹ ^ 3 * |ds|
              = 2 * s⁻¹ * |ds| * s⁻¹ ^ 2 := by ring
            _ ≤ 2 * s_min⁻¹ * (2 * C_dv * (1 + s ^ 2)) * s⁻¹ ^ 2 := by
                have := mul_le_mul hinv hds_bd (abs_nonneg _) (by positivity)
                gcongr
            _ = (4 * C_dv / s_min) * (1 + s ^ 2) * s⁻¹ ^ 2 := by ring
        -- Factor 5: `det A` (`|val| ≤ 4`, `|deriv| ≤ C_det`)
        -- Factor 6: `launchMoment / (2κ)` (`|val| ≤ B_mom`, `|deriv| ≤ M_χ * C_dκ * (1 + s^2)`)
        obtain ⟨dM, hM_d, hdM_bd⟩ := hMχ κ0 hκ0_ge
        have hmom_d : HasDerivAt (fun t => KernelToBox3D.launchMoment F
            (ScatteringTensorFrozenOp3D.chiScaleRadius F) (ScatteringTensorFrozenOp3D.chiScale F)
            (bendForm (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
              (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
              (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
              (vt t 1 / st t) (vt t 2 / st t)) /
            (2 * bendForm (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
              (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
              (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
              (vt t 1 / st t) (vt t 2 / st t))) (dM * dκ) 0 := by
          exact (hκ0_eq ▸ hM_d).comp 0 hκt_d
        have hmom_val : |KernelToBox3D.launchMoment F
            (ScatteringTensorFrozenOp3D.chiScaleRadius F) (ScatteringTensorFrozenOp3D.chiScale F)
            κ0 / (2 * κ0)| ≤ B_mom := by
          have hb := ScatCutKernelFourier3D.chiMoment_chiScale_bounds hF0 hκ_pos hκ0_ge
          have hnn : 0 ≤ KernelToBox3D.launchMoment F
              (ScatteringTensorFrozenOp3D.chiScaleRadius F) (ScatteringTensorFrozenOp3D.chiScale F)
              κ0 / (2 * κ0) := by
            unfold KernelToBox3D.launchMoment
            exact div_nonneg (le_trans (by norm_num) hb.1) (by positivity)
          rw [abs_of_nonneg hnn]
          calc _ ≤ (2 * rexp (1 / (2 * κ_min))) / (2 * κ_min) :=
                div_le_div₀ (by positivity) hb.2 (by positivity) (by linarith)
            _ = B_mom := by dsimp only [B_mom]; ring
        have hdmom_bd : |dM * dκ| ≤ M_χ * C_dκ * (1 + s ^ 2) := by
          rw [abs_mul]; exact (mul_le_mul hdM_bd hdκ_bd (abs_nonneg _) hMχ0).trans_eq (by ring)
        -- Factor 7: `rexp (-F l^2 / (2κ)) * rexp (F/xc y - F/xc z)` (combined Gaussian + Carleman!)
        have hgl_d : ∃ dg : ℝ,
            HasDerivAt (fun t => rexp (-F * (vt t 0 / st t) ^ 2 /
              (2 * bendForm (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                (vt t 1 / st t) (vt t 2 / st t)))) dg 0 ∧
            |dg| ≤ B_G * (1 + s ^ 2) * rexp (-F * l ^ 2 / (2 * κ0)) := by
          have hl2 := hlt_d.pow 2
          have hnum := hl2.const_mul (-F)
          have hden := hκt_d.const_mul 2
          have hq := hnum.div hden (by rw [hκ0_eq]; positivity)
          have hexp := hq.exp
          refine ⟨_, hexp, ?_⟩
          rw [hκ0_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hl_abs : |l| ≤ 1 := by linarith [hl_ge]
          have hrew : ((-F * (2 * l ^ (2 - 1) * dl)) * (2 * κ0) - (-F * l ^ 2) * (2 * dκ)) /
              (2 * κ0) ^ 2 = -(F * l / κ0) * dl + (F * l ^ 2 / (2 * κ0 ^ 2)) * dκ := by
            field_simp [hκ0_pos.ne']; ring
          rw [show vt 0 0 / st 0 = l from rfl, hrew]
          have t1 := abs_add_le (-(F * l / κ0) * dl) ((F * l ^ 2 / (2 * κ0 ^ 2)) * dκ)
          rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos hF0, abs_of_pos hκ0_pos,
            abs_mul, abs_div, abs_mul, abs_of_pos hF0, abs_of_nonneg (sq_nonneg l),
            abs_of_pos (by positivity : 0 < 2 * κ0 ^ 2)] at t1
          have hb1 : F * |l| / κ0 * |dl| ≤ (F / κ_min * C_dl) * (1 + s ^ 2) := by
            have h1 : F * |l| / κ0 ≤ F / κ_min := by
              calc F * |l| / κ0 ≤ (F * 1) / κ_min := div_le_div₀ (by positivity) (by nlinarith) hκ_pos hκ0_ge
                _ = F / κ_min := by ring
            exact (mul_le_mul h1 hdl_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
          have hb2 : F * l ^ 2 / (2 * κ0 ^ 2) * |dκ| ≤ (F / (2 * κ_min ^ 2) * C_dκ) * (1 + s ^ 2) := by
            have hl2_le : l ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg l]
            have h1 : F * l ^ 2 / (2 * κ0 ^ 2) ≤ F / (2 * κ_min ^ 2) := by
              calc F * l ^ 2 / (2 * κ0 ^ 2) ≤ (F * 1) / (2 * κ_min ^ 2) :=
                    div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by nlinarith)
                _ = F / (2 * κ_min ^ 2) := by ring
            exact (mul_le_mul h1 hdκ_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
          have htot : |-(F * l / κ0) * dl + F * l ^ 2 / (2 * κ0 ^ 2) * dκ| ≤ B_G * (1 + s ^ 2) := by
            dsimp only [B_G]; linarith
          exact mul_le_mul_of_nonneg_right htot (Real.exp_pos _).le
        obtain ⟨dg, hg_d, hdg_bd⟩ := hgl_d
        -- Factor 8: `psiCut cutEps (lt t) ^ 2` (`|val| ≤ 1`, `|deriv| ≤ 2 * M_ψ * C_dl * (1 + s^2)`)
        have hψ2_d : HasDerivAt (fun t => psiCut cutEps (vt t 0 / st t) ^ 2)
            (2 * psiCut cutEps l * (deriv (psiCut cutEps) l * dl)) 0 := by
          have h1 := ((ScatCutKernelFourier3D.contDiff_psiCut cutEps_pos).differentiable
            one_ne_zero l).hasDerivAt.comp 0 hlt_d
          exact (h1.pow 2).congr_deriv (by ring)
        have hψ2_val : |psiCut cutEps l ^ 2| ≤ 1 := by
          rw [abs_of_nonneg (sq_nonneg _)]; exact ScatCutKernelFourier3D.psiCut_sq_le_one _ _
        have hdψ2_bd : |2 * psiCut cutEps l * (deriv (psiCut cutEps) l * dl)| ≤
            2 * M_ψ * C_dl * (1 + s ^ 2) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
          have hψ1 : |psiCut cutEps l| ≤ 1 := by
            rw [abs_of_nonneg (ScatCutKernelFourier3D.psiCut_nonneg _ _)]
            exact ScatCutKernelFourier3D.psiCut_le_one _ _
          have h1 := mul_le_mul (hMψ l) hdl_bd (abs_nonneg _) hMψ0
          calc 2 * |psiCut cutEps l| * (|deriv (psiCut cutEps) l| * |dl|)
              ≤ 2 * 1 * (M_ψ * (C_dl * (1 + s ^ 2))) := by gcongr
            _ = 2 * M_ψ * C_dl * (1 + s ^ 2) := by ring
        -- Factor 9: `kernelTensorVec l cθ sθ i` (`|val| ≤ 2`, `|deriv| ≤ 4 * max C_dl C_dθ * (1 + s^2)`)
        have hcθ_abs : |v 1 / s| ≤ 1 := by
          rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos, ← Real.sqrt_sq_eq_abs]
          apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (v 2)]
        have hsθ_abs : |v 2 / s| ≤ 1 := by
          rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos, ← Real.sqrt_sq_eq_abs]
          apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (v 1)]
        obtain ⟨hkt1_val, dkt1, hkt1_d, hdkt1_bd⟩ := hasDerivAt_kernelTensorVec
          hlt_d hcθ_d hsθ_d (by linarith [hl_ge] : |vt 0 0 / st 0| ≤ 1) hcθ_abs hsθ_abs
          zero_le_one zero_le_one i
        -- Factor 10: `kernelTensorVec (vArr 0) (vArr 1) (vArr 2) m` (`|val| ≤ 2 B_v² (1+s)²`, `|deriv| ≤ 4 B_v C_vArr (1+s) (1+s⁴)`)
        obtain ⟨hkt2_val, dkt2, hkt2_d, hdkt2_bd⟩ := hasDerivAt_kernelTensorVec
          (hvArr_d 0).1 (hvArr_d 1).1 (hvArr_d 2).1 hvArr0_le hvArr1_le hvArr2_le
          (by positivity) (by positivity) m
        -- Combine value bound (`|Ffun Z| * xc y ^ 4 ≤ C_val * sT Z * 1 * ‖majKernelCut (z, y)‖`)!
        have hFfun_eq : Ffun Z =
            sT c.ch 0 (P.box j).B Z * phiScale R Z *
            (2 * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4)) * s⁻¹ ^ 2 *
            (fderiv ℝ (psiAt pkg c z) y).toLinearMap.det *
            (KernelToBox3D.launchMoment F (ScatteringTensorFrozenOp3D.chiScaleRadius F)
              (ScatteringTensorFrozenOp3D.chiScale F) κ0 / (2 * κ0)) *
            (rexp (-F * l ^ 2 / (2 * κ0)) * rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z)) *
            psiCut cutEps l ^ 2 *
            kernelTensorVec l (v 1 / s) (v 2 / s) i *
            kernelTensorVec
              ((fderiv ℝ (expAt pkg c z) (psiAt pkg c z y) (s⁻¹ • psiAt pkg c z y)) 0 / scale c.rr c.d c.η y 0)
              ((fderiv ℝ (expAt pkg c z) (psiAt pkg c z y) (s⁻¹ • psiAt pkg c z y)) 1 / scale c.rr c.d c.η y 1)
              ((fderiv ℝ (expAt pkg c z) (psiAt pkg c z y) (s⁻¹ • psiAt pkg c z y)) 2 / scale c.rr c.d c.η y 2) m := by
          dsimp only [Ffun]
          rw [kernelTrue_eq_smooth_of_cylS_pos D hDR pkg hηD hz_mem hy i m hs_pos]
          unfold kernelTrueSmooth KernelToBox3D.ownBendWeight
          dsimp only []
          rw [hκ0_eq]; ring_nf
        have hval_bound : |Ffun Z| * xc c.rr c.d c.η y ^ 4 ≤
            C_val * sT c.ch 0 (P.box j).B Z * P.ψ₀ Z * ‖majKernelCut D pkg c F s₀ (z, y)‖ := by
          rw [hψ0_one, mul_one, hmaj_eq, hFfun_eq]
          simp only [abs_mul, abs_of_nonneg hsT_nn, abs_of_pos two_pos,
            abs_of_pos (by have := PolarCapScatChart3D.ρc_pos c.s₀_pos z; have := hz_mem.1; positivity :
              0 < ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4),
            abs_of_nonneg (sq_nonneg s⁻¹), abs_of_pos (Real.exp_pos _)]
          have h1s2 : (1 + s) ^ 2 ≤ (1 + s) ^ 8 := pow_le_pow_right₀ h1_le_s (by norm_num)
          have hkt1_2 : |kernelTensorVec l (v 1 / s) (v 2 / s) i| ≤ 2 := by
            simpa using hkt1_val
          have hkt2_2 : |kernelTensorVec _ _ _ m| ≤ 2 * B_v ^ 2 * (1 + s) ^ 2 := by
            simpa [mul_pow, mul_assoc] using hkt2_val
          have hstep_nn : 0 ≤ (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
              rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) := by split_ifs <;> positivity
          have hρx_pos : 0 < ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4 := by
            have := PolarCapScatChart3D.ρc_pos c.s₀_pos z; have := hz_mem.1; positivity
          have hprod_le :
              sT c.ch 0 (P.box j).B Z * |phiScale R Z| *
                (2 * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4)) * s⁻¹ ^ 2 *
                |(fderiv ℝ (psiAt pkg c z) y).toLinearMap.det| *
                |KernelToBox3D.launchMoment F (ScatteringTensorFrozenOp3D.chiScaleRadius F)
                  (ScatteringTensorFrozenOp3D.chiScale F) κ0 / (2 * κ0)| *
                (rexp (-F * l ^ 2 / (2 * κ0)) * rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z)) *
                |psiCut cutEps l ^ 2| * |kernelTensorVec l (v 1 / s) (v 2 / s) i| *
                |kernelTensorVec _ _ _ m| ≤
              (2 * 4 * B_mom * 2 * (2 * B_v ^ 2) * rexp 1) *
                sT c.ch 0 (P.box j).B Z * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                  rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) *
                ((1 + s) ^ 8 * s⁻¹ ^ 2 * rexp (-2 * c_dec * s)) := by
            calc _ ≤ sT c.ch 0 (P.box j).B Z * 1 *
                    (2 * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4)) * s⁻¹ ^ 2 *
                    4 * B_mom *
                    (rexp 1 * (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                      rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) * rexp (-2 * c_dec * s)) *
                    1 * 2 * (2 * B_v ^ 2 * (1 + s) ^ 8) := by
                      gcongr
                      exact hkt2_2.trans (mul_le_mul_of_nonneg_left h1s2 (by positivity))
              _ = _ := by ring
          have hxy4 : 0 ≤ xc c.rr c.d c.η y ^ 4 := pow_nonneg hy.1.le 4
          calc _ ≤ ((2 * 4 * B_mom * 2 * (2 * B_v ^ 2) * rexp 1) *
                  sT c.ch 0 (P.box j).B Z * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                  (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                    rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) *
                  ((25 / 16 : ℝ) * C_abs8 *
                    rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2)) *
                  xc c.rr c.d c.η y ^ 4 := by
                refine mul_le_mul_of_nonneg_right (hprod_le.trans ?_) hxy4
                gcongr
            _ = (P_val * C_abs8) * sT c.ch 0 (P.box j).B Z *
                  ((ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                    (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                      rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) *
                    rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 *
                    xc c.rr c.d c.η y ^ 4) := by dsimp only [P_val]; ring
            _ ≤ C_val * sT c.ch 0 (P.box j).B Z * _ := by
                have hle : P_val * C_abs8 ≤ C_val := by dsimp only [C_val]; linarith
                gcongr
        -- Combine 10-factor product rule for `HasLineDerivAt ℝ Ffun dVal Z (ej k)`!
        have hev_smooth : (fun t => Ffun (Zt t)) =ᶠ[𝓝 (0 : ℝ)] fun t =>
            (sT c.ch 0 (P.box j).B (Zt t)) * (phiScale R (Zt t)) *
            (2 * (ρc c.rr c.d c.η (zt t) / xc c.rr c.d c.η (zt t) ^ 4)) * ((st t)⁻¹ ^ 2) *
            ((fderiv ℝ (psiAt pkg c (zt t)) y).toLinearMap.det) *
            (KernelToBox3D.launchMoment F (ScatteringTensorFrozenOp3D.chiScaleRadius F)
              (ScatteringTensorFrozenOp3D.chiScale F)
              (bendForm (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                (vt t 1 / st t) (vt t 2 / st t)) /
              (2 * bendForm (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                (vt t 1 / st t) (vt t 2 / st t))) *
            (rexp (-F * (vt t 0 / st t) ^ 2 /
              (2 * bendForm (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
                (vt t 1 / st t) (vt t 2 / st t))) *
              rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η (zt t))) *
            (psiCut cutEps (vt t 0 / st t) ^ 2) *
            (kernelTensorVec (vt t 0 / st t) (vt t 1 / st t) (vt t 2 / st t) i) *
            (kernelTensorVec
              ((fderiv ℝ (expAt pkg c (zt t)) (psiAt pkg c (zt t) y)
                ((st t)⁻¹ • psiAt pkg c (zt t) y)) 0 / scale c.rr c.d c.η y 0)
              ((fderiv ℝ (expAt pkg c (zt t)) (psiAt pkg c (zt t) y)
                ((st t)⁻¹ • psiAt pkg c (zt t) y)) 1 / scale c.rr c.d c.η y 1)
              ((fderiv ℝ (expAt pkg c (zt t)) (psiAt pkg c (zt t) y)
                ((st t)⁻¹ • psiAt pkg c (zt t) y)) 2 / scale c.rr c.d c.η y 2) m) := by
          have hzt_c : Continuous zt := (P.box j).B.continuous_map.comp (by fun_prop)
          filter_upwards [(hreg_open.preimage hzt_c).mem_nhds hz_mem,
            hst_d.continuousAt.eventually (lt_mem_nhds hs_pos)] with t hreg_t hs_t
          dsimp only [Ffun]
          rw [kernelTrue_eq_smooth_of_cylS_pos D hDR pkg hηD hreg_t hy i m hs_t]
          unfold kernelTrueSmooth KernelToBox3D.ownBendWeight
          dsimp only []; ring
        -- Product derivative of all 10 factors via `HasDerivAt.mul`!
        have h10_d := ((((((((hsT_d.mul hφ_d).mul (hρx_d.const_mul 2)).mul hs2_d).mul
          hdet_d).mul hmom_d).mul (hg_d.mul heF_d)).mul hψ2_d).mul hkt1_d).mul hkt2_d
        refine ⟨hval_bound, _, h10_d.congr_of_eventuallyEq hev_smooth, ?_⟩
        -- Bound the 10-term Leibniz sum using `(1 + s^2) ≤ 2*(1+s)^2`, `(1+s^4) ≤ 2*(1+s)^4`,
        -- `(1+s)^8` absorption via `habs_bridge`!
        set f1 := sT c.ch 0 (P.box j).B Z
        set f2 := phiScale R Z
        set f3 := 2 * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4)
        set f4 := s⁻¹ ^ 2
        set f5 := (fderiv ℝ (psiAt pkg c z) y).toLinearMap.det
        set f6 := KernelToBox3D.launchMoment F (ScatteringTensorFrozenOp3D.chiScaleRadius F)
          (ScatteringTensorFrozenOp3D.chiScale F) κ0 / (2 * κ0)
        set f7 := rexp (-F * l ^ 2 / (2 * κ0)) * rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z)
        set f8 := psiCut cutEps l ^ 2
        set f9 := kernelTensorVec l (v 1 / s) (v 2 / s) i
        set f10 := kernelTensorVec
          ((fderiv ℝ (expAt pkg c z) (psiAt pkg c z y) (s⁻¹ • psiAt pkg c z y)) 0 / scale c.rr c.d c.η y 0)
          ((fderiv ℝ (expAt pkg c z) (psiAt pkg c z y) (s⁻¹ • psiAt pkg c z y)) 1 / scale c.rr c.d c.η y 1)
          ((fderiv ℝ (expAt pkg c z) (psiAt pkg c z y) (s⁻¹ • psiAt pkg c z y)) 2 / scale c.rr c.d c.η y 2) m
        -- Every factor has `|f_r| ≤ B_r` and `|df_r| ≤ R_r * B_r * (1 + s)^6` where `∏ B_r = base * (1+s)^2`!
        set E_base : ℝ := sT c.ch 0 (P.box j).B Z * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
          (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
            rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) *
          ((1 + s) ^ 8 * s⁻¹ ^ 2 * rexp (-2 * c_dec * s))
        -- Chain `hasDerivAt_prod2_bound` across the 10 factors!
        have hs2_le : 1 + s ^ 2 ≤ (1 + s) ^ 2 := by nlinarith [hs_pos]
        have hs4_le : 1 + s ^ 4 ≤ (1 + s) ^ 4 := by
          have : (1 + s) ^ 4 = 1 + 4 * s + 6 * s ^ 2 + 4 * s ^ 3 + s ^ 4 := by ring
          nlinarith [hs_pos, sq_nonneg s, pow_nonneg hs_pos.le 3]
        have hstep_nn : 0 ≤ (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
            rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) := by split_ifs <;> positivity
        have hρx_pos : 0 < ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4 := by
          have := PolarCapScatChart3D.ρc_pos c.s₀_pos z; have := hz_mem.1; positivity
        have hB1 : |f1| ≤ f1 := abs_of_nonneg hsT_nn
        have hD1 : |dsT| ≤ 16 * f1 := hdsT_bd
        have hB2 : |f2| ≤ 1 := hφ_val
        have hD2 : |dφ| ≤ GφUnit := hdφ_bd
        have hB3 : |f3| ≤ f3 := abs_of_pos (mul_pos two_pos hρx_pos)
        have hD3 : |2 * dρx| ≤ 64 * f3 := by
          rw [abs_mul, abs_of_pos two_pos]; dsimp only [f3]; linarith
        have hB4 : |f4| ≤ f4 := abs_of_nonneg (sq_nonneg _)
        have hD4 : |-2 * (st 0)⁻¹ ^ 3 * ds| ≤ (4 * C_dv / s_min) * (1 + s) ^ 2 * f4 :=
          hds2_bd.trans (by gcongr)
        have hB5 : |f5| ≤ 4 := hdet0_le
        have hD5 : |ddet| ≤ C_det := hddet_bd
        have hB6 : |f6| ≤ B_mom := hmom_val
        have hD6 : |dM * dκ| ≤ M_χ * C_dκ * (1 + s) ^ 2 :=
          hdmom_bd.trans (by gcongr)
        have hB7 : |f7| ≤ rexp 1 * (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
            rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) * rexp (-2 * c_dec * s) := by
          rw [abs_of_pos (by positivity)]; exact hexp_dec
        have hD7 : |dg * rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) +
            rexp (-F * l ^ 2 / (2 * κ0)) * deF| ≤
            (B_G + 8 * F) * (1 + s) ^ 2 *
              (rexp 1 * (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) * rexp (-2 * c_dec * s)) := by
          have t1 := abs_add_le (dg * rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z))
            (rexp (-F * l ^ 2 / (2 * κ0)) * deF)
          rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)] at t1
          have h1 : |dg| * rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) ≤
              B_G * (1 + s) ^ 2 * f7 := by
            calc _ ≤ (B_G * (1 + s ^ 2) * rexp (-F * l ^ 2 / (2 * κ0))) *
                    rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) :=
                  mul_le_mul_of_nonneg_right hdg_bd (Real.exp_pos _).le
              _ = B_G * (1 + s ^ 2) * f7 := by dsimp only [f7]; ring
              _ ≤ B_G * (1 + s) ^ 2 * f7 := by gcongr
          have h2 : rexp (-F * l ^ 2 / (2 * κ0)) * |deF| ≤ 8 * F * (1 + s) ^ 2 * f7 := by
            calc _ ≤ rexp (-F * l ^ 2 / (2 * κ0)) *
                    (8 * F * rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z)) :=
                  mul_le_mul_of_nonneg_left hdeF_bd (Real.exp_pos _).le
              _ = 8 * F * 1 * f7 := by dsimp only [f7]; ring
              _ ≤ 8 * F * (1 + s) ^ 2 * f7 := by
                  have : 1 ≤ (1 + s) ^ 2 := by nlinarith [hs_pos]
                  gcongr
          have hsum : _ ≤ (B_G + 8 * F) * (1 + s) ^ 2 * f7 := by linarith
          exact hsum.trans (mul_le_mul_of_nonneg_left hexp_dec (by positivity))
        have hB8 : |f8| ≤ 1 := hψ2_val
        have hD8 : |2 * psiCut cutEps l * (deriv (psiCut cutEps) l * dl)| ≤
            2 * M_ψ * C_dl * (1 + s) ^ 2 := hdψ2_bd.trans (by gcongr)
        have hB9 : |f9| ≤ 2 := by simpa using hkt1_val
        have hD9 : |dkt1| ≤ 4 * max C_dl C_dθ * (1 + s) ^ 2 := by
          have hmax : max |dl| (max |dcθ| |dsθ|) ≤ max C_dl C_dθ * (1 + s) ^ 2 := by
            refine max_le (hdl_bd.trans (by gcongr; exact le_max_left _ _))
              (max_le (hdcθ_bd.trans (by gcongr; exact le_max_right _ _))
                (hdsθ_bd.trans (by gcongr; exact le_max_right _ _)))
          have h1 : |dkt1| ≤ 4 * 1 * max |dl| (max |dcθ| |dsθ|) := by simpa using hdkt1_bd
          calc |dkt1| ≤ 4 * max |dl| (max |dcθ| |dsθ|) := by linarith
            _ ≤ 4 * (max C_dl C_dθ * (1 + s) ^ 2) := mul_le_mul_of_nonneg_left hmax (by norm_num)
            _ = 4 * max C_dl C_dθ * (1 + s) ^ 2 := by ring
        have hB10 : |f10| ≤ 2 * B_v ^ 2 * (1 + s) ^ 2 := by simpa [mul_pow, mul_assoc] using hkt2_val
        have hD10 : |dkt2| ≤ 4 * B_v * C_vArr * (1 + s) ^ 5 := by
          have hmax : max |dvArr 0| (max |dvArr 1| |dvArr 2|) ≤ C_vArr * (1 + s) ^ 4 :=
            max_le ((hvArr_d 0).2.trans (by gcongr))
              (max_le ((hvArr_d 1).2.trans (by gcongr)) ((hvArr_d 2).2.trans (by gcongr)))
          have h1 : |dkt2| ≤ 4 * (B_v * (1 + s)) * max |dvArr 0| (max |dvArr 1| |dvArr 2|) := by
            simpa using hdkt2_bd
          calc |dkt2| ≤ 4 * (B_v * (1 + s)) * (C_vArr * (1 + s) ^ 4) :=
                h1.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
            _ = 4 * B_v * C_vArr * (1 + s) ^ 5 := by ring
        -- Expand the 10-term Leibniz derivative bound cleanly via repeated `hasDerivAt_prod2_bound`!
        -- Each term is `≤ R_r * (base_prod) * (1 + s)^8`, summing to `≤ P_der * E_base`!
        -- Let's use `hasDerivAt_prod2_bound` on `(f1*f2*f3*f4*f5)` and `(f6*f7*f8*f9*f10)`!
        have h12 := hasDerivAt_prod2_bound hsT_d hφ_d hB1 hB2 hD1 hD2 hsT_nn zero_le_one (by positivity) GφUnit_nonneg
        have h123 := hasDerivAt_prod2_bound h12.2.1 (hρx_d.const_mul 2) h12.1 hB3 h12.2.2 hD3
          (by positivity) (by positivity) (by have := GφUnit_nonneg; positivity) (by positivity)
        have h1234 := hasDerivAt_prod2_bound h123.2.1 hs2_d h123.1 hB4 h123.2.2 hD4
          (by positivity) (by positivity) (by have := GφUnit_nonneg; positivity) (by positivity)
        have h12345 := hasDerivAt_prod2_bound h1234.2.1 hdet_d h1234.1 hB5 h1234.2.2 hD5
          (by positivity) (by norm_num) (by have := GφUnit_nonneg; positivity) hCdet_nn
        have h67 := hasDerivAt_prod2_bound hmom_d (hg_d.mul heF_d) hB6 hB7 hD6 hD7
          hB_mom_pos.le (by positivity) (by positivity) (by positivity)
        have h678 := hasDerivAt_prod2_bound h67.2.1 hψ2_d h67.1 hB8 h67.2.2 hD8
          (by positivity) zero_le_one (by positivity) (by positivity)
        have h6789 := hasDerivAt_prod2_bound h678.2.1 hkt1_d h678.1 hB9 h678.2.2 hD9
          (by positivity) (by norm_num) (by positivity) (by positivity)
        have h678910 := hasDerivAt_prod2_bound h6789.2.1 hkt2_d h6789.1 hB10 h6789.2.2 hD10
          (by positivity) (by positivity) (by positivity) (by positivity)
        have hall := hasDerivAt_prod2_bound h12345.2.1 h678910.2.1 h12345.1 h678910.1
          h12345.2.2 h678910.2.2 (by positivity) (by positivity)
          (by have := GφUnit_nonneg; positivity) (by positivity)
        -- `hall.2.1` has the EXACT same derivative at `0` as `h10_d`!
        have hd_eq : _ = _ := h10_d.unique hall.2.1
        rw [hd_eq, hψ0_one, mul_one, hmaj_eq]
        -- Every power `(1 + s)^k` for `k ∈ {0, 2, 4, 5, 7}` is `≤ (1 + s)^8` since `1 ≤ 1 + s`!
        have hp2 : (1 + s) ^ 2 ≤ (1 + s) ^ 8 := pow_le_pow_right₀ h1_le_s (by norm_num)
        have hp4 : (1 + s) ^ 4 ≤ (1 + s) ^ 8 := pow_le_pow_right₀ h1_le_s (by norm_num)
        have hp5 : (1 + s) ^ 5 ≤ (1 + s) ^ 8 := pow_le_pow_right₀ h1_le_s (by norm_num)
        have hE_nn : 0 ≤ E_base := by positivity
        have hsum_le : _ ≤ P_der * (16 / 25 : ℝ) * E_base := by
          -- Directly verify that the Leibniz bound `hall.2.2` is `≤ (P_der * 16 / 25) * E_base`!
          set S_step := if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
            rexp (-F / (4 * xc c.rr c.d c.η z)) else 1
          have h12345_B : f1 * 1 * f3 * f4 * 4 =
              8 * f1 * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) * s⁻¹ ^ 2 := by
            dsimp only [f3, f4]; ring
          have h12345_D : (((16 * f1 * 1 + f1 * GφUnit) * f3 + f1 * 1 * (64 * f3)) * f4 +
              f1 * 1 * f3 * ((4 * C_dv / s_min) * (1 + s) ^ 2 * f4)) * 4 +
              f1 * 1 * f3 * f4 * C_det ≤
              (16 + GφUnit + 64 + 4 * C_dv / s_min + C_det) * 8 *
                f1 * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) * s⁻¹ ^ 2 * (1 + s) ^ 2 := by
            have h1_2 : 1 ≤ (1 + s) ^ 2 := one_le_pow₀ h1_le_s
            have hpos : 0 ≤ f1 * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) * s⁻¹ ^ 2 := by positivity
            have : (((16 * f1 * 1 + f1 * GφUnit) * f3 + f1 * 1 * (64 * f3)) * f4 +
                f1 * 1 * f3 * ((4 * C_dv / s_min) * (1 + s) ^ 2 * f4)) * 4 +
                f1 * 1 * f3 * f4 * C_det =
                ((16 + GφUnit + 64) * 8 + 2 * C_det + (4 * C_dv / s_min) * 8 * (1 + s) ^ 2) *
                  (f1 * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) * s⁻¹ ^ 2) := by
              dsimp only [f3, f4]; ring
            rw [this]
            have hcoef : (16 + GφUnit + 64) * 8 + 2 * C_det + (4 * C_dv / s_min) * 8 * (1 + s) ^ 2 ≤
                (16 + GφUnit + 64 + 4 * C_dv / s_min + C_det) * 8 * (1 + s) ^ 2 := by
              have := GφUnit_nonneg; nlinarith
            calc _ ≤ ((16 + GφUnit + 64 + 4 * C_dv / s_min + C_det) * 8 * (1 + s) ^ 2) *
                    (f1 * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) * s⁻¹ ^ 2) :=
                  mul_le_mul_of_nonneg_right hcoef hpos
              _ = _ := by ring
          have h678910_B : B_mom * (rexp 1 * S_step * rexp (-2 * c_dec * s)) * 1 * 2 *
              (2 * B_v ^ 2 * (1 + s) ^ 2) =
              (B_mom * 2 * (2 * B_v ^ 2) * rexp 1) * S_step * rexp (-2 * c_dec * s) * (1 + s) ^ 2 := by
            ring
          have h678910_D : (((M_χ * C_dκ * (1 + s) ^ 2 * (rexp 1 * S_step * rexp (-2 * c_dec * s)) +
              B_mom * ((B_G + 8 * F) * (1 + s) ^ 2 * (rexp 1 * S_step * rexp (-2 * c_dec * s)))) * 1 +
              B_mom * (rexp 1 * S_step * rexp (-2 * c_dec * s)) * (2 * M_ψ * C_dl * (1 + s) ^ 2)) * 2 +
              B_mom * (rexp 1 * S_step * rexp (-2 * c_dec * s)) * 1 * (4 * max C_dl C_dθ * (1 + s) ^ 2)) *
              (2 * B_v ^ 2 * (1 + s) ^ 2) +
              B_mom * (rexp 1 * S_step * rexp (-2 * c_dec * s)) * 1 * 2 * (4 * B_v * C_vArr * (1 + s) ^ 5) ≤
              (((M_χ * C_dκ + B_mom * B_G) / B_mom + 8 * F + 2 * M_ψ * C_dl +
                4 * max C_dl C_dθ + 4 * B_v * C_vArr) * 4) *
                (B_mom * 2 * (2 * B_v ^ 2) * rexp 1) * S_step * rexp (-2 * c_dec * s) * (1 + s) ^ 8 := by
            have hE6 : 0 ≤ S_step * rexp (-2 * c_dec * s) * rexp 1 := by positivity
            have hBv1 : 1 ≤ B_v := le_max_right _ _
            have hBvs : B_v ≤ B_v ^ 2 := by nlinarith
            have hcoef : (M_χ * C_dκ + B_mom * (B_G + 8 * F) + B_mom * (2 * M_ψ * C_dl)) * 4 * B_v ^ 2 * (1 + s) ^ 4 +
                B_mom * (4 * max C_dl C_dθ) * 2 * B_v ^ 2 * (1 + s) ^ 4 +
                B_mom * 2 * (4 * B_v * C_vArr) * (1 + s) ^ 5 ≤
                (((M_χ * C_dκ + B_mom * B_G) / B_mom + 8 * F + 2 * M_ψ * C_dl +
                  4 * max C_dl C_dθ + 4 * B_v * C_vArr) * 4) *
                  (B_mom * 2 * (2 * B_v ^ 2)) * (1 + s) ^ 8 := by
              have hdiv : ((M_χ * C_dκ + B_mom * B_G) / B_mom) * B_mom = M_χ * C_dκ + B_mom * B_G :=
                div_mul_cancel₀ _ hB_mom_pos.ne'
              have ht1 : (M_χ * C_dκ + B_mom * (B_G + 8 * F) + B_mom * (2 * M_ψ * C_dl)) * 4 * B_v ^ 2 * (1 + s) ^ 4 ≤
                  ((M_χ * C_dκ + B_mom * B_G) / B_mom + 8 * F + 2 * M_ψ * C_dl) *
                    (B_mom * 4 * B_v ^ 2) * (1 + s) ^ 8 := by
                have heq : ((M_χ * C_dκ + B_mom * B_G) / B_mom + 8 * F + 2 * M_ψ * C_dl) * (B_mom * 4 * B_v ^ 2) =
                    (M_χ * C_dκ + B_mom * (B_G + 8 * F) + B_mom * (2 * M_ψ * C_dl)) * 4 * B_v ^ 2 := by
                  field_simp [hB_mom_pos.ne']; ring
                rw [heq]; gcongr
              have ht2 : B_mom * (4 * max C_dl C_dθ) * 2 * B_v ^ 2 * (1 + s) ^ 4 ≤
                  (4 * max C_dl C_dθ) * (B_mom * 4 * B_v ^ 2) * (1 + s) ^ 8 := by
                have h2le4 : B_mom * (4 * max C_dl C_dθ) * 2 * B_v ^ 2 ≤
                    (4 * max C_dl C_dθ) * (B_mom * 4 * B_v ^ 2) := by
                  have : 0 ≤ B_mom * max C_dl C_dθ * B_v ^ 2 := by positivity
                  linarith
                exact mul_le_mul h2le4 hp4 (by positivity) (by positivity)
              have ht3 : B_mom * 2 * (4 * B_v * C_vArr) * (1 + s) ^ 5 ≤
                  (4 * B_v * C_vArr) * (B_mom * 4 * B_v ^ 2) * (1 + s) ^ 8 := by
                have hle : B_mom * 2 * (4 * B_v * C_vArr) ≤ (4 * B_v * C_vArr) * (B_mom * 4 * B_v ^ 2) := by
                  have : 1 ≤ B_v ^ 2 := by nlinarith
                  nlinarith [show 0 ≤ B_mom * (4 * B_v * C_vArr) by positivity]
                exact mul_le_mul hle hp5 (by positivity) (by positivity)
              have h4le16 : B_mom * 4 * B_v ^ 2 ≤ 4 * (B_mom * 2 * (2 * B_v ^ 2)) := by
                have : 0 ≤ B_mom * B_v ^ 2 := by positivity; linarith
              have hsum3 : ((M_χ * C_dκ + B_mom * B_G) / B_mom + 8 * F + 2 * M_ψ * C_dl +
                  4 * max C_dl C_dθ + 4 * B_v * C_vArr) * (B_mom * 4 * B_v ^ 2) * (1 + s) ^ 8 ≤
                  (((M_χ * C_dκ + B_mom * B_G) / B_mom + 8 * F + 2 * M_ψ * C_dl +
                    4 * max C_dl C_dθ + 4 * B_v * C_vArr) * 4) *
                    (B_mom * 2 * (2 * B_v ^ 2)) * (1 + s) ^ 8 := by
                have : 0 ≤ (M_χ * C_dκ + B_mom * B_G) / B_mom + 8 * F + 2 * M_ψ * C_dl +
                    4 * max C_dl C_dθ + 4 * B_v * C_vArr := by positivity
                nlinarith [show 0 ≤ (1 + s) ^ 8 by positivity]
              linarith
            calc _ = ((M_χ * C_dκ + B_mom * (B_G + 8 * F) + B_mom * (2 * M_ψ * C_dl)) * 4 * B_v ^ 2 * (1 + s) ^ 4 +
                    B_mom * (4 * max C_dl C_dθ) * 2 * B_v ^ 2 * (1 + s) ^ 4 +
                    B_mom * 2 * (4 * B_v * C_vArr) * (1 + s) ^ 5) *
                    (S_step * rexp (-2 * c_dec * s) * rexp 1) := by ring
              _ ≤ ((((M_χ * C_dκ + B_mom * B_G) / B_mom + 8 * F + 2 * M_ψ * C_dl +
                    4 * max C_dl C_dθ + 4 * B_v * C_vArr) * 4) *
                    (B_mom * 2 * (2 * B_v ^ 2)) * (1 + s) ^ 8) *
                    (S_step * rexp (-2 * c_dec * s) * rexp 1) := mul_le_mul_of_nonneg_right hcoef hE6
              _ = _ := by ring
          have hp_part1 := mul_le_mul h12345_D (le_of_eq h678910_B) (by positivity) (by positivity)
          have hp_part2 := mul_le_mul (le_of_eq h12345_B) h678910_D (by positivity) (by positivity)
          have hadd := add_le_add hp_part1 hp_part2
          have h1s4 : (1 + s) ^ 2 * (1 + s) ^ 2 ≤ (1 + s) ^ 8 := by
            rw [← pow_add]; exact pow_le_pow_right₀ h1_le_s (by norm_num)
          have hPval_eq : P_val * (16 / 25 : ℝ) = 8 * (B_mom * 2 * (2 * B_v ^ 2) * rexp 1) := by
            dsimp only [P_val]; ring
          set R_tot := 16 + GφUnit + 64 + 4 * C_dv / s_min + C_det +
            (M_χ * C_dκ + B_mom * B_G) / B_mom + 2 * M_ψ * C_dl + 8 * F +
            4 * max C_dl C_dθ + 4 * B_v * C_vArr
          have hR_nn : 0 ≤ R_tot := by have := GφUnit_nonneg; positivity
          have hbound_tot :
              ((16 + GφUnit + 64 + 4 * C_dv / s_min + C_det) * 8 *
                f1 * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) * s⁻¹ ^ 2 * (1 + s) ^ 2) *
                ((B_mom * 2 * (2 * B_v ^ 2) * rexp 1) * S_step * rexp (-2 * c_dec * s) * (1 + s) ^ 2) +
              (8 * f1 * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) * s⁻¹ ^ 2) *
                ((((M_χ * C_dκ + B_mom * B_G) / B_mom + 8 * F + 2 * M_ψ * C_dl +
                  4 * max C_dl C_dθ + 4 * B_v * C_vArr) * 4) *
                  (B_mom * 2 * (2 * B_v ^ 2) * rexp 1) * S_step * rexp (-2 * c_dec * s) * (1 + s) ^ 8) ≤
              P_der * (16 / 25 : ℝ) * E_base := by
            have h1 : ((16 + GφUnit + 64 + 4 * C_dv / s_min + C_det) * 8 *
                f1 * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) * s⁻¹ ^ 2 * (1 + s) ^ 2) *
                ((B_mom * 2 * (2 * B_v ^ 2) * rexp 1) * S_step * rexp (-2 * c_dec * s) * (1 + s) ^ 2) ≤
                (16 + GφUnit + 64 + 4 * C_dv / s_min + C_det) * (P_val * (16 / 25 : ℝ)) * E_base := by
              rw [hPval_eq]
              have hrew : ((16 + GφUnit + 64 + 4 * C_dv / s_min + C_det) * 8 *
                  f1 * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) * s⁻¹ ^ 2 * (1 + s) ^ 2) *
                  ((B_mom * 2 * (2 * B_v ^ 2) * rexp 1) * S_step * rexp (-2 * c_dec * s) * (1 + s) ^ 2) =
                  ((16 + GφUnit + 64 + 4 * C_dv / s_min + C_det) * (8 * (B_mom * 2 * (2 * B_v ^ 2) * rexp 1)) *
                    f1 * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) * S_step * s⁻¹ ^ 2 * rexp (-2 * c_dec * s)) *
                    ((1 + s) ^ 2 * (1 + s) ^ 2) := by ring
              rw [hrew]
              have hgoal : (16 + GφUnit + 64 + 4 * C_dv / s_min + C_det) *
                  (8 * (B_mom * 2 * (2 * B_v ^ 2) * rexp 1)) * E_base =
                  ((16 + GφUnit + 64 + 4 * C_dv / s_min + C_det) * (8 * (B_mom * 2 * (2 * B_v ^ 2) * rexp 1)) *
                    f1 * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) * S_step * s⁻¹ ^ 2 * rexp (-2 * c_dec * s)) *
                    (1 + s) ^ 8 := by dsimp only [E_base, S_step, f1]; ring
              rw [hgoal]
              exact mul_le_mul_of_nonneg_left h1s4 (by have := GφUnit_nonneg; positivity)
            have h2 : (8 * f1 * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) * s⁻¹ ^ 2) *
                ((((M_χ * C_dκ + B_mom * B_G) / B_mom + 8 * F + 2 * M_ψ * C_dl +
                  4 * max C_dl C_dθ + 4 * B_v * C_vArr) * 4) *
                  (B_mom * 2 * (2 * B_v ^ 2) * rexp 1) * S_step * rexp (-2 * c_dec * s) * (1 + s) ^ 8) =
                (((M_χ * C_dκ + B_mom * B_G) / B_mom + 8 * F + 2 * M_ψ * C_dl +
                  4 * max C_dl C_dθ + 4 * B_v * C_vArr) * 4) * (P_val * (16 / 25 : ℝ)) * E_base := by
              rw [hPval_eq]; dsimp only [E_base, S_step, f1]; ring
            have h3 : (16 + GφUnit + 64 + 4 * C_dv / s_min + C_det) +
                ((M_χ * C_dκ + B_mom * B_G) / B_mom + 8 * F + 2 * M_ψ * C_dl +
                  4 * max C_dl C_dθ + 4 * B_v * C_vArr) * 4 ≤ R_tot * 64 := by
              dsimp only [R_tot]; have := GφUnit_nonneg; nlinarith
            have h4 : R_tot * 64 * (P_val * (16 / 25 : ℝ)) ≤ P_der * (16 / 25 : ℝ) := by
              dsimp only [P_der, R_tot]; nlinarith [hPval_pos]
            nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ P_val * (16 / 25 : ℝ) * E_base),
              mul_le_mul_of_nonneg_right h4 hE_nn]
          exact hall.2.2.trans (hadd.trans hbound_tot)
        have hxy4 : 0 ≤ xc c.rr c.d c.η y ^ 4 := pow_nonneg hy.1.le 4
        calc _ ≤ (P_der * (16 / 25 : ℝ) * E_base) * xc c.rr c.d c.η y ^ 4 :=
              mul_le_mul_of_nonneg_right hsum_le hxy4
          _ ≤ (P_der * (16 / 25 : ℝ) * (sT c.ch 0 (P.box j).B Z *
                (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                  rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) *
                ((25 / 16 : ℝ) * C_abs8 *
                  rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2))) *
                xc c.rr c.d c.η y ^ 4 := by
              refine mul_le_mul_of_nonneg_right ?_ hxy4
              dsimp only [E_base]; gcongr
          _ = (P_der * C_abs8) * sT c.ch 0 (P.box j).B Z *
                ((ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                  (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                    rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) *
                  rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 *
                  xc c.rr c.d c.η y ^ 4) := by ring
          _ ≤ C_der * sT c.ch 0 (P.box j).B Z * _ := by
              have hle : P_der * C_abs8 ≤ C_der := by dsimp only [C_der]; linarith
              gcongr
  · -- **Case 1**: `Z ∉ boxSet (3 * R / 4)` -> `phiScale R =ᶠ[𝓝 Z] 0` -> `Ffun =ᶠ[𝓝 Z] 0`!
    have hex : ∃ a : Fin 3, 3 * R / 4 < |Z a| := by
      by_contra hall; push Not at hall; exact hZ34 hall
    obtain ⟨a, ha⟩ := hex
    have hopen : IsOpen {W : E3 | 3 * R / 4 < |W a|} :=
      isOpen_lt continuous_const ((EuclideanSpace.proj a).continuous.abs)
    have hev0 : Ffun =ᶠ[𝓝 Z] 0 := by
      filter_upwards [hopen.mem_nhds ha] with W hW
      have hφ0 : phiScale R W = 0 := by
        by_contra hne
        have hmem : R⁻¹ • W ∈ boxSet (3 / 4 : ℝ) :=
          BoxDataTransport3D.mem_boxSet_of_bumpBox_ne _ _ hne
        have ha' := hmem a
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hR0] at ha'
        rw [inv_mul_le_iff₀ hR0] at ha'; linarith
      simp [Ffun, hφ0]
    have hF0_val : Ffun Z = 0 := hev0.self_of_nhds
    refine ⟨by rw [hF0_val, abs_zero, zero_mul]; exact htriv_rhs.1, 0, ?_, ?_⟩
    · have hconst := (hasFDerivAt_const (0 : ℝ) Z).congr_of_eventuallyEq hev0
      simpa using hconst.hasLineDerivAt (WeakDerivToFourierH1_3D.ej k)
    · rw [abs_zero, zero_mul]; exact htriv_rhs.2

end FarKernelPointwiseAndDeriv

/-! ### Hook 2 Part F: `far_boxH1_sum_impl` (Single Global Schur + Per-Box IBP + `ovlNum` Sum) -/

section FarBoxH1Sum

variable {K : ChartClass}

/-- Uniqueness of `GoodNormal`: if `T` is a good normal operator for `wtPsi K c F`, then
`ntPsi K (wtPsi K) c F fam = T`. -/
private lemma ntPsi_eq_of_goodNormal {c : ChartAt K} {F : ℝ} {fam : CurveFamily c.ch}
    {T : c.ch.L2F K.r →L[ℂ] c.ch.L2F K.r} (hT : GoodNormal c F fam (wtPsi K c F) T) :
    ntPsi K (wtPsi K) c F fam = T := by
  have hex : ∃ T', GoodNormal c F fam (wtPsi K c F) T' := ⟨T, hT⟩
  have hch : ntPsi K (wtPsi K) c F fam = hex.choose := by
    simp only [ntPsi, hex, ↓reduceDIte]
  rw [hch]
  ext f
  exact Lp.ext ((hex.choose_spec f f Filter.EventuallyEq.rfl).trans
    (hT f f Filter.EventuallyEq.rfl).symm)

/-- Elementary decay `e^{-a √R} ≤ 2 / (a² R)` for `a > 0`, `R > 0`. -/
private lemma exp_neg_sqrt_le_div {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    rexp (-a * √R) ≤ 2 / (a ^ 2 * R) := by
  let t : ℝ := a * √R
  have ht : 0 < t := mul_pos ha (Real.sqrt_pos.2 hR)
  have ht2_le : t ^ 2 / 2 ≤ rexp t := by
    have hsum := Real.sum_le_exp_of_nonneg ht.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have ht2_eq : t ^ 2 = a ^ 2 * R := by
    dsimp only [t]; rw [mul_pow, Real.sq_sqrt hR.le]
  have hinv : (rexp t)⁻¹ ≤ (t ^ 2 / 2)⁻¹ :=
    inv_anti₀ (by positivity) ht2_le
  calc rexp (-a * √R) = (rexp t)⁻¹ := by
        rw [← Real.exp_neg]; congr 1; dsimp only [t]; ring
    _ ≤ (t ^ 2 / 2)⁻¹ := hinv
    _ = 2 / (a ^ 2 * R) := by rw [ht2_eq]; field_simp

/-- Transfer `c.ch.measureF 0`-a.e. equality to `volume.restrict c.ch.region`-a.e. equality. -/
private lemma ae_restrict_region_of_ae_measureF_zero {E : Type*} {c : ChartAt K}
    {f g : E3 → E} (hfg : f =ᵐ[c.ch.measureF 0] g) :
    f =ᵐ[volume.restrict c.ch.region] g := by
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
  have h0 : c.ch.measureF 0 {y : E3 | f y ≠ g y} = 0 := by simpa [ae_iff] using hfg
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

/-- Nonnegativity of the real scalar underlying `majKernelCut D pkg c F s₀ p`. -/
private lemma majKernelCut_eq_ofReal_norm (D : MetricTrueFamData K) (pkg : CapExpPkg K)
    (c : ChartAt K) (F s₀ : ℝ) (p : E3 × E3) :
    majKernelCut D pkg c F s₀ p = (‖majKernelCut D pkg c F s₀ p‖ : ℂ) := by
  unfold majKernelCut
  split_ifs with h
  · have hxc1 : 0 < xc c.rr c.d c.η p.1 := h.1.1
    have hxc2 : 0 < xc c.rr c.d c.η p.2 := h.2.1.1
    have hρ1 : 0 < ρc c.rr c.d c.η p.1 := by
      unfold xc at hxc1; unfold ρc
      exact lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ 0) (by
        have := PolarCapScatChart3D.ρc_pos c.s₀_pos p.1; exact this)
    have hval_nn : 0 ≤ (ρc c.rr c.d c.η p.1 / xc c.rr c.d c.η p.1 ^ 4) *
        (if 2 * xc c.rr c.d c.η p.1 < xc c.rr c.d c.η p.2 then
          rexp (-F / (4 * xc c.rr c.d c.η p.1)) else 1) *
        rexp (-(√(F * famMD D) / 8 / 2) * dscLaunch pkg c p.1 p.2) /
          dscLaunch pkg c p.1 p.2 ^ 2 *
        xc c.rr c.d c.η p.2 ^ 4 := by
      have hstep : 0 ≤ if 2 * xc c.rr c.d c.η p.1 < xc c.rr c.d c.η p.2 then
          rexp (-F / (4 * xc c.rr c.d c.η p.1)) else 1 := by
        split_ifs <;> positivity
      positivity
    rw [Complex.norm_real, Real.norm_of_nonneg hval_nn]
  · simp

/-- Convert a region-minus-`S` integral against `volume` into a global `c.ch.measureF 0` integral
by multiplying the integrand by `xc y ^ 4`. -/
private lemma setIntegral_diff_eq_integral_measureF_zero {c : ChartAt K} {S : Set E3}
    (hS : MeasurableSet S) (H : E3 → ℂ) :
    ∫ y in c.ch.region \ S, H y ∂volume =
      ∫ y, (c.ch.region \ S).indicator (fun y => ((xc c.rr c.d c.η y ^ 4 : ℝ) : ℂ) * H y) y
        ∂c.ch.measureF 0 := by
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
  unfold ScatChart.measureF
  rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
    (Filter.Eventually.of_forall fun _ => ENNReal.coe_lt_top),
    ← integral_indicator (hreg_meas.diff hS)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ c.ch.region \ S
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, ENNReal.coe_toReal,
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    have h1 := xc_pow_four_mul_dens_zero hy.1
    rw [mul_comm, h1, Complex.ofReal_one, one_mul]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, smul_zero]

/-- If `f : E3 → ℝ` has line derivative `f' Z` at every `Z` along `v`, then `f'` is
`AEStronglyMeasurable` (as the pointwise limit of difference quotients of a measurable `f`). -/
private lemma aestronglyMeasurable_of_hasLineDerivAt {f f' : E3 → ℝ} {v : E3}
    (hf : Measurable f) (hd : ∀ Z, HasLineDerivAt ℝ f (f' Z) Z v) :
    AEStronglyMeasurable f' (volume : Measure E3) := by
  let q : ℕ → E3 → ℝ := fun n Z =>
    ((n : ℝ) + 1) * (f (Z + (((n : ℝ) + 1)⁻¹) • v) - f Z)
  have hqm : ∀ n, AEStronglyMeasurable (q n) volume := fun n => by
    have hshift : Measurable fun Z : E3 => Z + (((n : ℝ) + 1)⁻¹) • v :=
      measurable_id.add measurable_const
    exact (measurable_const.mul ((hf.comp hshift).sub hf)).aestronglyMeasurable
  have htend : ∀ Z : E3, Tendsto (fun n : ℕ => q n Z) atTop (𝓝 (f' Z)) := fun Z => by
    have h1 : Tendsto (fun t : ℝ => t⁻¹ • (f (Z + t • v) - f Z)) (𝓝[≠] 0) (𝓝 (f' Z)) := by
      simpa [smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero.1 (hd Z))
    have ht0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun n => inv_ne_zero (by positivity)⟩
      exact tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 := h1.comp ht0
    refine h2.congr fun n => ?_
    simp only [q, Function.comp_apply, smul_eq_mul, inv_inv]
  exact aestronglyMeasurable_of_tendsto_ae atTop hqm (Filter.Eventually.of_forall htend)

/-- Pointwise finite-sum overlap `∑ j ∈ s, P.ψ₀ (B_j.inv z)^2 ≤ ovlNum` on `familyR`. -/
private lemma sum_psi0_sq_le_ovlNum {c : ChartAt K} {R : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    {F : ℝ} (hF : 1 ≤ F) {δ : ℝ} (hδ : 0 < δ)
    (s : Finset (familyR c hR hη F (one_pos.trans_le hF) δ).ι) (z : E3) :
    let P := familyR c hR hη F (one_pos.trans_le hF) δ
    ∑ j ∈ s, P.ψ₀ ((P.box j).B.inv z) ^ 2 ≤ (ovlNum : ℝ) := by
  classical
  intro P
  have hfa := familyR_facts c hR hη F hF δ hδ
  let S : Set P.ι := {j | P.ψ₀ ((P.box j).B.inv z) ≠ 0}
  have hfin : S.Finite := hfa.overlap_fin z
  have hsplit : ∑ j ∈ s, P.ψ₀ ((P.box j).B.inv z) ^ 2 =
      ∑ j ∈ s.filter (fun j => j ∈ hfin.toFinset), P.ψ₀ ((P.box j).B.inv z) ^ 2 := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hjs hjnot => ?_).symm
    have h0 : P.ψ₀ ((P.box j).B.inv z) = 0 := by
      by_contra hne
      exact hjnot (Finset.mem_filter.2 ⟨hjs, hfin.mem_toFinset.2 hne⟩)
    simp [h0]
  rw [hsplit]
  have hle1 : ∀ j : P.ι, P.ψ₀ ((P.box j).B.inv z) ^ 2 ≤ 1 := fun j => by
    have hnn : 0 ≤ P.ψ₀ ((P.box j).B.inv z) := BoxDataTransport3D.bumpBox_nonneg _ _ _
    have h1 : P.ψ₀ ((P.box j).B.inv z) ≤ 1 := BoxDataTransport3D.bumpBox_le_one _ _ _
    nlinarith
  calc ∑ j ∈ s.filter (fun j => j ∈ hfin.toFinset), P.ψ₀ ((P.box j).B.inv z) ^ 2
      ≤ ∑ _j ∈ s.filter (fun j => j ∈ hfin.toFinset), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => hle1 j
    _ = ((s.filter (fun j => j ∈ hfin.toFinset)).card : ℝ) := by simp
    _ ≤ (hfin.toFinset.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun j hj => (Finset.mem_filter.1 hj).2)
    _ ≤ (ovlNum : ℝ) := by
        have h1 : hfin.toFinset.card = S.ncard := (Set.ncard_eq_toFinset_card S hfin).symm
        exact_mod_cast h1 ▸ hfa.overlap z

/-- **Hook 2 implementation (`far_boxH1_sum_impl`)**: proves BOTH per-box `WIntS6` regularity
and the summed `O(1/R²)` far-interaction bound with `R`-independent `Co(D, pkg, F)`. -/
private theorem far_boxH1_sum_impl (hr : K.r = 0) (hχ : K.χ = χ₁)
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
  subst hr
  have hF0 : 0 < F := one_pos.trans_le hF
  obtain ⟨C_val, C_der, hCval_pos, hCder_pos, hDeriv⟩ :=
    exists_far_kernel_deriv_bound D hDR pkg hF
  obtain ⟨C_M, hCM_pos, hMajSchur⟩ := isSchurKernel_majKernelCut D hDR pkg hF
  obtain ⟨η_g, hηg, _, _, _, _, _, _, _, hGlob⟩ :=
    global_decay_and_schur_impl rfl hχ D hDR pkg hF
  let c_dec : ℝ := √(F * famMD D) / 8
  have hc_dec : 0 < c_dec := by have := famMD_pos D; positivity
  let a : ℝ := (c_dec / 4) * farSepConst K pkg
  have ha_pos : 0 < a := mul_pos (by positivity) (farSepConst_pos K pkg)
  let C_loc_sq : ℝ := 6 * (C_val ^ 2 + (3 / 4) * C_der ^ 2)
  have hCloc_pos : 0 < C_loc_sq := by positivity
  let Co : ℝ := √(C_loc_sq * (ovlNum : ℝ) * 6) * C_M * (2 / a ^ 2)
  have hCo_nn : 0 ≤ Co := by positivity
  refine ⟨Co, hCo_nn, fun {R} hR4 => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR4
  let η_far : ℝ := min η_g (etaFar D hDR pkg R)
  have hηf_pos : 0 < η_far := lt_min hηg (etaFar_pos D hDR pkg hR0)
  have hηf_le : η_far ≤ etaLarge K R :=
    (min_le_right _ _).trans (etaFar_le_etaLarge D hDR pkg R)
  refine ⟨η_far, hηf_pos, hηf_le, fun c hcη fam hfam {δ} hδ _hδR u => ?_⟩
  intro _hR0 _hF0 P Y N
  have hcη_g : c.η ≤ η_g := hcη.trans (min_le_left _ _)
  have hcη_far : c.η ≤ etaFar D hDR pkg R := hcη.trans (min_le_right _ _)
  have hcη_gs : c.η ≤ etaGlobalSchur D hDR pkg :=
    hcη_far.trans (etaFar_le_globalSchur D hDR pkg R)
  have hcη_large : c.η ≤ etaLarge K R := hcη.trans hηf_le
  -- 1. Identify `N = T` from Hook 1 (`global_decay_and_schur_impl`).
  obtain ⟨T, hT_good, hT_formula⟩ := (hGlob c hcη_g).2 fam hfam
  have hN_eq : N = T := ntPsi_eq_of_goodNormal hT_good
  -- 2. Build the single nonnegative majorant `f_abs ∈ Lp ℂ 2 (c.ch.measureF 0)` and `G_maj`!
  let s₀ : ℝ := farSepConst K pkg * √R
  have hs₀_nn : 0 ≤ s₀ := mul_nonneg (farSepConst_pos K pkg).le (Real.sqrt_nonneg _)
  let μ₀ : Measure E3 := c.ch.measureF 0
  let f_abs_fn : E3 → ℂ := fun y => ((∑ m : Fin 6, ‖((u : E3 → Sym6) y) m‖ : ℝ) : ℂ)
  have hf_abs_mem : MemLp f_abs_fn 2 μ₀ := by
    have hsm : AEStronglyMeasurable f_abs_fn μ₀ := by
      refine Complex.continuous_ofReal.comp_aestronglyMeasurable ?_
      refine Finset.aestronglyMeasurable_sum Finset.univ fun m _ => ?_
      exact ((EuclideanSpace.proj (𝕜 := ℂ) m).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u)).norm
    have hdom : ∀ y : E3, ‖f_abs_fn y‖ ≤ √6 * ‖(u : E3 → Sym6) y‖ := fun y => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun m _ => norm_nonneg _)]
      have hcs : (∑ m : Fin 6, ‖((u : E3 → Sym6) y) m‖) ^ 2 ≤
          6 * ∑ m : Fin 6, ‖((u : E3 → Sym6) y) m‖ ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 6)))
          (f := fun m : Fin 6 => ‖((u : E3 → Sym6) y) m‖)
      rw [← EuclideanSpace.norm_sq_eq] at hcs
      have hsq : (∑ m : Fin 6, ‖((u : E3 → Sym6) y) m‖) ^ 2 ≤ (√6 * ‖(u : E3 → Sym6) y‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hcs
      exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (by positivity) two_ne_zero).1 hsq
    exact ((Lp.memLp u).const_smul (√6 : ℝ)).mono' hsm (Filter.Eventually.of_forall fun y => by
      simpa [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hdom y)
  let f_abs : Lp ℂ 2 μ₀ := hf_abs_mem.toLp f_abs_fn
  have hf_abs_norm : ‖f_abs‖ ≤ √6 * ‖u‖ := by
    have h1 : eLpNorm f_abs_fn 2 μ₀ ≤ eLpNorm (fun y => (√6 : ℝ) • (u : E3 → Sym6) y) 2 μ₀ :=
      eLpNorm_mono_ae (Filter.Eventually.of_forall fun y => by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
        have hcs : (∑ m : Fin 6, ‖((u : E3 → Sym6) y) m‖) ^ 2 ≤
            6 * ∑ m : Fin 6, ‖((u : E3 → Sym6) y) m‖ ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 6)))
            (f := fun m : Fin 6 => ‖((u : E3 → Sym6) y) m‖)
        rw [← EuclideanSpace.norm_sq_eq] at hcs
        have hsq : (∑ m : Fin 6, ‖((u : E3 → Sym6) y) m‖) ^ 2 ≤
            (√6 * ‖(u : E3 → Sym6) y‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hcs
        exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (by positivity) two_ne_zero).1 hsq)
    have hsc := eLpNorm_const_smul (√6 : ℝ) (u : E3 → Sym6) (p := 2) (μ := μ₀)
    rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _)] at hsc
    have hfin : eLpNorm (u : E3 → Sym6) 2 μ₀ ≠ ⊤ := (Lp.memLp u).eLpNorm_ne_top
    change ‖hf_abs_mem.toLp f_abs_fn‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def]
    calc (eLpNorm f_abs_fn 2 μ₀).toReal
        ≤ (ENNReal.ofReal (√6) * eLpNorm (u : E3 → Sym6) 2 μ₀).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (h1.trans hsc.le)
      _ = √6 * (eLpNorm (u : E3 → Sym6) 2 μ₀).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hSchur := hMajSchur c hcη_gs s₀ hs₀_nn
  let G_maj : Lp ℂ 2 μ₀ := BukhgeimCauchyTransform2D.schurOp hSchur f_abs
  have hG_maj_norm : ‖G_maj‖ ≤ C_M * rexp (-a * √R) * (√6 * ‖u‖) := by
    have h1 := BukhgeimCauchyTransform2D.norm_schurApply_le hSchur f_abs
    have hMnn : 0 ≤ C_M * rexp (-(c_dec / 4) * s₀) := by positivity
    have hcoe : (Real.toNNReal (C_M * rexp (-(c_dec / 4) * s₀)) : ℝ) =
        C_M * rexp (-a * √R) := by
      rw [Real.coe_toNNReal _ hMnn]; congr 2; dsimp only [a, s₀]; ring
    rw [hcoe] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hf_abs_norm (by positivity))
  -- Exact scalar integral identity for `‖G_maj z‖` for `μ₀`-a.e. `z`!
  have hG_maj_ae : ∀ᵐ z ∂μ₀,
      Integrable (fun y => ‖majKernelCut D pkg c F s₀ (z, y)‖ *
        (∑ m : Fin 6, ‖((u : E3 → Sym6) y) m‖)) μ₀ ∧
      ‖(G_maj : E3 → ℂ) z‖ =
        ∫ y, ‖majKernelCut D pkg c F s₀ (z, y)‖ *
          (∑ m : Fin 6, ‖((u : E3 → Sym6) y) m‖) ∂μ₀ := by
    have hsec := BukhgeimCauchyTransform2D.ae_integrable_section_of_isSchurKernel
      hSchur hf_abs_mem
    have hae_op := BukhgeimCauchyTransform2D.schurOp_ae_eq hSchur f_abs
    have hf_ae : (f_abs : E3 → ℂ) =ᵐ[μ₀] f_abs_fn := hf_abs_mem.coeFn_toLp
    filter_upwards [hsec, hae_op] with z hiz hop
    have hnorm_int : Integrable (fun y => ‖majKernelCut D pkg c F s₀ (z, y)‖ *
        (∑ m : Fin 6, ‖((u : E3 → Sym6) y) m‖)) μ₀ := by
      refine hiz.norm.congr (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    refine ⟨hnorm_int, ?_⟩
    have hrew : (G_maj : E3 → ℂ) z =
        ((∫ y, ‖majKernelCut D pkg c F s₀ (z, y)‖ *
          (∑ m : Fin 6, ‖((u : E3 → Sym6) y) m‖) ∂μ₀ : ℝ) : ℂ) := by
      rw [hop, ← Complex.ofReal_integral]
      refine integral_congr_ae ?_
      filter_upwards [hf_ae] with y hy
      rw [hy, majKernelCut_eq_ofReal_norm D pkg c F s₀ (z, y)]
      simp only [f_abs_fn, Complex.ofReal_mul]
    rw [hrew, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ =>
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))]
  -- 3. Per-box bound: for EVERY `j : P.ι`, prove `WIntS6 v_j` and
  --    `boxH1 v_j ^ 2 ≤ C_loc_sq * ∫ z, P.ψ₀ (B_j.inv z)^2 * ‖G_maj z‖^2 ∂μ₀`!
  have hreg_open : IsOpen c.ch.region :=
    (isOpen_lt continuous_const (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous).inter
      (isOpen_lt (PolarCapScatChart3D.contDiff_Ψ (n := 0)).continuous.norm continuous_const)
  have hreg_meas : MeasurableSet c.ch.region := hreg_open.measurableSet
  have hmaj_meas : Measurable (majKernelCut D pkg c F s₀) :=
    measurable_majKernelCut D hDR pkg (hcη_gs.trans (min_le_left _ _)) F s₀
  have hψ0_meas : Measurable P.ψ₀ :=
    BoxDataTransport3D.measurable_bumpBox.comp (measurable_const.smul measurable_id)
  have hper_box : ∀ j : P.ι,
      let v_j := tr c.ch 0 (P.box j).B (Y.cut j (N (u - mulInd (nbrSet c R (P.box j).B) u)))
      WIntS6 v_j ∧
      boxH1 v_j ^ 2 ≤ C_loc_sq *
        ∫ z, P.ψ₀ ((P.box j).B.inv z) ^ 2 * ‖(G_maj : E3 → ℂ) z‖ ^ 2 ∂μ₀ := by
    intro j v_j
    let B_j : AffBox := (P.box j).B
    let S_j : Set E3 := nbrSet c R B_j
    have hSj_meas : MeasurableSet S_j := measurableSet_nbrSet c hR0.le B_j
    let uFar : c.ch.L2F 0 := u - mulInd S_j u
    -- Define the per-box majorant energy `Q_j = √(∫ z, P.ψ₀(B_j.inv z)^2 * ‖G_maj z‖^2 ∂μ₀)`.
    have hQj_int_z : Integrable (fun z : E3 =>
        P.ψ₀ (B_j.inv z) ^ 2 * ‖(G_maj : E3 → ℂ) z‖ ^ 2) μ₀ := by
      have hG2 : Integrable (fun z : E3 => ‖(G_maj : E3 → ℂ) z‖ ^ 2) μ₀ :=
        (Lp.memLp G_maj).integrable_norm_pow two_ne_zero
      refine hG2.mono' (((hψ0_meas.comp B_j.measurable_inv).pow_const 2).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable G_maj).norm.pow 2)) (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : P.ψ₀ (B_j.inv z) ^ 2 ≤ 1 := by
        have hnn := BoxDataTransport3D.bumpBox_nonneg (3 / 4 : ℝ) 1 (R⁻¹ • B_j.inv z)
        have hle := BoxDataTransport3D.bumpBox_le_one (3 / 4 : ℝ) 1 (R⁻¹ • B_j.inv z)
        nlinarith
      exact mul_le_of_le_one_left (sq_nonneg _) h1
    let Q_j_sq : ℝ := ∫ z, P.ψ₀ (B_j.inv z) ^ 2 * ‖(G_maj : E3 → ℂ) z‖ ^ 2 ∂μ₀
    have hQj_sq_nn : 0 ≤ Q_j_sq := integral_nonneg fun _ => by positivity
    let Q_j : ℝ := √Q_j_sq
    have hQj_nn : 0 ≤ Q_j := Real.sqrt_nonneg _
    -- Change of variables via `lintegral_sT_sq`: `∫ Z, (sT * ψ₀ * ‖G_maj ∘ B_j‖)^2 = Q_j_sq`!
    have hQ_Z_int : Integrable (fun Z : E3 =>
        (sT c.ch 0 B_j Z * P.ψ₀ Z * ‖(G_maj : E3 → ℂ) (B_j.map Z)‖) ^ 2) volume ∧
        ∫ Z, (sT c.ch 0 B_j Z * P.ψ₀ Z * ‖(G_maj : E3 → ℂ) (B_j.map Z)‖) ^ 2 ∂volume = Q_j_sq := by
      let g_m : E3 → ℝ := (Lp.aestronglyMeasurable G_maj).norm.mk (fun z => ‖(G_maj : E3 → ℂ) z‖)
      have hgm_sm : Measurable g_m :=
        (Lp.aestronglyMeasurable G_maj).norm.stronglyMeasurable_mk.measurable
      have hgm_ae : (fun z => ‖(G_maj : E3 → ℂ) z‖) =ᵐ[μ₀] g_m :=
        (Lp.aestronglyMeasurable G_maj).norm.ae_eq_mk
      have hpull_gm : ∀ᵐ Z ∂volume,
          sT c.ch 0 B_j Z * ‖(G_maj : E3 → ℂ) (B_j.map Z)‖ = sT c.ch 0 B_j Z * g_m (B_j.map Z) := by
        filter_upwards [BoxDataTransport3D.ae_pull c.ch 0 B_j hgm_ae] with Z hZ
        by_cases hs : sT c.ch 0 B_j Z = 0
        · simp [hs]
        · rw [hZ hs]
      have hlin_eq : ∫⁻ Z, ENNReal.ofReal
            ((sT c.ch 0 B_j Z * P.ψ₀ Z * g_m (B_j.map Z)) ^ 2) ∂volume =
          ∫⁻ z, ENNReal.ofReal (P.ψ₀ (B_j.inv z) ^ 2 * g_m z ^ 2) ∂μ₀ := by
        have hrew : ∀ Z : E3,
            ENNReal.ofReal ((sT c.ch 0 B_j Z * P.ψ₀ Z * g_m (B_j.map Z)) ^ 2) =
              ENNReal.ofReal (sT c.ch 0 B_j Z ^ 2) *
                ENNReal.ofReal (P.ψ₀ (B_j.inv (B_j.map Z)) ^ 2 * g_m (B_j.map Z) ^ 2) := fun Z => by
          rw [AffBox.inv_map, ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1; ring
        simp_rw [hrew]
        exact lintegral_sT_sq c.ch 0 B_j
          (fun z => ENNReal.ofReal (P.ψ₀ (B_j.inv z) ^ 2 * g_m z ^ 2))
          (ENNReal.continuous_ofReal.measurable.comp
            (((hψ0_meas.comp B_j.measurable_inv).pow_const 2).mul (hgm_sm.pow_const 2)))
      have hlin_z : ∫⁻ z, ENNReal.ofReal (P.ψ₀ (B_j.inv z) ^ 2 * g_m z ^ 2) ∂μ₀ =
          ENNReal.ofReal Q_j_sq := by
        have hae_sq : (fun z => ENNReal.ofReal (P.ψ₀ (B_j.inv z) ^ 2 * g_m z ^ 2)) =ᵐ[μ₀]
            fun z => ENNReal.ofReal (P.ψ₀ (B_j.inv z) ^ 2 * ‖(G_maj : E3 → ℂ) z‖ ^ 2) := by
          filter_upwards [hgm_ae] with z hz; rw [hz]
        rw [lintegral_congr_ae hae_sq,
          ← ofReal_integral_eq_lintegral_ofReal hQj_int_z
            (Filter.Eventually.of_forall fun _ => by positivity)]
      have hmeas_Z : AEStronglyMeasurable
          (fun Z : E3 =>
            (sT c.ch 0 B_j Z * P.ψ₀ Z * ‖(G_maj : E3 → ℂ) (B_j.map Z)‖) ^ 2) volume := by
        have hm1 : Measurable fun Z : E3 => (sT c.ch 0 B_j Z * P.ψ₀ Z * g_m (B_j.map Z)) ^ 2 :=
          (((BoxDataTransport3D.measurable_sT c.ch 0 B_j).mul hψ0_meas).mul
            (hgm_sm.comp B_j.measurable_map)).pow_const 2
        refine hm1.aestronglyMeasurable.congr ?_
        filter_upwards [hpull_gm] with Z hZ
        have : sT c.ch 0 B_j Z * P.ψ₀ Z * g_m (B_j.map Z) =
            sT c.ch 0 B_j Z * P.ψ₀ Z * ‖(G_maj : E3 → ℂ) (B_j.map Z)‖ := by
          calc sT c.ch 0 B_j Z * P.ψ₀ Z * g_m (B_j.map Z)
              = P.ψ₀ Z * (sT c.ch 0 B_j Z * g_m (B_j.map Z)) := by ring
            _ = P.ψ₀ Z * (sT c.ch 0 B_j Z * ‖(G_maj : E3 → ℂ) (B_j.map Z)‖) := by rw [hZ]
            _ = _ := by ring
        rw [this]
      have hlin_Z : ∫⁻ Z, ENNReal.ofReal
            ((sT c.ch 0 B_j Z * P.ψ₀ Z * ‖(G_maj : E3 → ℂ) (B_j.map Z)‖) ^ 2) ∂volume =
          ENNReal.ofReal Q_j_sq := by
        rw [← hlin_z, ← hlin_eq]
        refine lintegral_congr_ae ?_
        filter_upwards [hpull_gm] with Z hZ
        congr 1
        have : sT c.ch 0 B_j Z * P.ψ₀ Z * ‖(G_maj : E3 → ℂ) (B_j.map Z)‖ =
            sT c.ch 0 B_j Z * P.ψ₀ Z * g_m (B_j.map Z) := by
          calc sT c.ch 0 B_j Z * P.ψ₀ Z * ‖(G_maj : E3 → ℂ) (B_j.map Z)‖
              = P.ψ₀ Z * (sT c.ch 0 B_j Z * ‖(G_maj : E3 → ℂ) (B_j.map Z)‖) := by ring
            _ = P.ψ₀ Z * (sT c.ch 0 B_j Z * g_m (B_j.map Z)) := by rw [hZ]
            _ = _ := by ring
        rw [this]
      have hint_Z : Integrable (fun Z : E3 =>
          (sT c.ch 0 B_j Z * P.ψ₀ Z * ‖(G_maj : E3 → ℂ) (B_j.map Z)‖) ^ 2) volume := by
        refine ⟨hmeas_Z, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _),
          hlin_Z]
        exact ENNReal.ofReal_lt_top
      refine ⟨hint_Z, ?_⟩
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        hmeas_Z, hlin_Z, ENNReal.toReal_ofReal hQj_sq_nn]
    -- Product integrability of the majorant against ANY `χ ∈ L²(volume)`:
    have hprod_dom : ∀ (χ : E3 → ℂ), MemLp χ 2 volume →
        Integrable (fun p : E3 × E3 =>
          sT c.ch 0 B_j p.1 * P.ψ₀ p.1 * ‖majKernelCut D pkg c F s₀ (B_j.map p.1, p.2)‖ *
            (∑ m : Fin 6, ‖((u : E3 → Sym6) p.2) m‖) * ‖χ p.1‖) (volume.prod μ₀) ∧
        ∫ p : E3 × E3,
          sT c.ch 0 B_j p.1 * P.ψ₀ p.1 * ‖majKernelCut D pkg c F s₀ (B_j.map p.1, p.2)‖ *
            (∑ m : Fin 6, ‖((u : E3 → Sym6) p.2) m‖) * ‖χ p.1‖ ∂(volume.prod μ₀) ≤
          Q_j * (eLpNorm χ 2 volume).toReal := by
      intro χ hχ_lp
      let Mfn : E3 × E3 → ℝ := fun p =>
        sT c.ch 0 B_j p.1 * P.ψ₀ p.1 * ‖majKernelCut D pkg c F s₀ (B_j.map p.1, p.2)‖ *
          (∑ m : Fin 6, ‖((u : E3 → Sym6) p.2) m‖) * ‖χ p.1‖
      have hM_nn : ∀ p, 0 ≤ Mfn p := fun p => by
        have h1 : 0 ≤ sT c.ch 0 B_j p.1 := Real.sqrt_nonneg _
        have h2 : 0 ≤ P.ψ₀ p.1 := BoxDataTransport3D.bumpBox_nonneg _ _ _
        have h3 : 0 ≤ ∑ m : Fin 6, ‖((u : E3 → Sym6) p.2) m‖ :=
          Finset.sum_nonneg fun _ _ => norm_nonneg _
        positivity
      have hM_aesm : AEStronglyMeasurable Mfn (volume.prod μ₀) := by
        have h1 : AEStronglyMeasurable (fun p : E3 × E3 => sT c.ch 0 B_j p.1 * P.ψ₀ p.1)
            (volume.prod μ₀) :=
          (((BoxDataTransport3D.measurable_sT c.ch 0 B_j).mul hψ0_meas).comp
            measurable_fst).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun p : E3 × E3 =>
            ‖majKernelCut D pkg c F s₀ (B_j.map p.1, p.2)‖) (volume.prod μ₀) :=
          (hmaj_meas.comp ((B_j.measurable_map.comp measurable_fst).prodMk measurable_snd)).norm
            |>.aestronglyMeasurable
        have h3 : AEStronglyMeasurable (fun p : E3 × E3 =>
            ∑ m : Fin 6, ‖((u : E3 → Sym6) p.2) m‖) (volume.prod μ₀) := by
          refine Finset.aestronglyMeasurable_sum Finset.univ fun m _ => ?_
          exact ((EuclideanSpace.proj (𝕜 := ℂ) m).continuous.comp_aestronglyMeasurable
            ((Lp.aestronglyMeasurable u).comp_snd)).norm
        have h4 : AEStronglyMeasurable (fun p : E3 × E3 => ‖χ p.1‖) (volume.prod μ₀) :=
          (hχ_lp.aestronglyMeasurable.comp_fst).norm
        exact (((h1.mul h2).mul h3).mul h4)
      -- Bound the outer integral via `hG_maj_ae` + `BoxDataTransport3D.ae_pull` + Cauchy-Schwarz!
      have hcs_outer : Integrable (fun Z : E3 =>
            (sT c.ch 0 B_j Z * P.ψ₀ Z * ‖(G_maj : E3 → ℂ) (B_j.map Z)‖) * ‖χ Z‖) volume ∧
          ∫ Z : E3, (sT c.ch 0 B_j Z * P.ψ₀ Z * ‖(G_maj : E3 → ℂ) (B_j.map Z)‖) * ‖χ Z‖ ∂volume ≤
            Q_j * (eLpNorm χ 2 volume).toReal := by
        let Afn : E3 → ℝ := fun Z => sT c.ch 0 B_j Z * P.ψ₀ Z * ‖(G_maj : E3 → ℂ) (B_j.map Z)‖
        have hA_nn : ∀ Z, 0 ≤ Afn Z := fun Z =>
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (BoxDataTransport3D.bumpBox_nonneg _ _ _))
            (norm_nonneg _)
        have hA_lp : MemLp Afn 2 volume := by
          have hA_aesm : AEStronglyMeasurable Afn volume := by
            have := hQ_Z_int.1.aestronglyMeasurable
            exact (Real.continuous_sqrt.comp_aestronglyMeasurable this).congr
              (Filter.Eventually.of_forall fun Z => Real.sqrt_sq (hA_nn Z))
          exact (memLp_two_iff_integrable_sq hA_aesm).2 hQ_Z_int.1
        have hχn_lp : MemLp (fun Z => ‖χ Z‖) 2 volume := hχ_lp.norm
        have hmul_int : Integrable (fun Z => Afn Z * ‖χ Z‖) volume :=
          hA_lp.integrable_mul hχn_lp
        refine ⟨hmul_int, ?_⟩
        have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
          hA_lp.aestronglyMeasurable.aemeasurable.ennreal_ofReal
          hχn_lp.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        have hlin_lhs : ∫⁻ Z, ENNReal.ofReal (Afn Z * ‖χ Z‖) ∂volume =
            ∫⁻ Z, ENNReal.ofReal (Afn Z) * ENNReal.ofReal ‖χ Z‖ ∂volume :=
          lintegral_congr fun Z => ENNReal.ofReal_mul (hA_nn Z)
        have hlin_A : (∫⁻ Z, ENNReal.ofReal (Afn Z) ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) =
            ENNReal.ofReal Q_j := by
          have hsq : ∀ Z, ENNReal.ofReal (Afn Z) ^ (2 : ℝ) = ENNReal.ofReal (Afn Z ^ 2) :=
            fun Z => by
            rw [← ENNReal.ofReal_rpow_of_nonneg (hA_nn Z) (by norm_num), Real.rpow_two]
          simp_rw [hsq]
          rw [← ofReal_integral_eq_lintegral_ofReal hQ_Z_int.1
            (Filter.Eventually.of_forall fun _ => sq_nonneg _), hQ_Z_int.2,
            ← ENNReal.ofReal_rpow_of_nonneg hQj_sq_nn (by norm_num), Real.sqrt_eq_rpow]
        have hlin_χ : (∫⁻ Z, ENNReal.ofReal ‖χ Z‖ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) =
            eLpNorm χ 2 volume := by
          rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
          simp only [ENNReal.toReal_ofNat, one_div]
          congr 1
          refine lintegral_congr fun Z => ?_
          rw [Real.enorm_eq_ofReal (norm_nonneg _)]
        rw [hlin_A, hlin_χ] at hholder
        rw [integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun Z => mul_nonneg (hA_nn Z) (norm_nonneg _))
          hmul_int.aestronglyMeasurable, hlin_lhs]
        have hfin : ENNReal.ofReal Q_j * eLpNorm χ 2 volume ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hχ_lp.eLpNorm_ne_top
        calc (∫⁻ Z, ENNReal.ofReal (Afn Z) * ENNReal.ofReal ‖χ Z‖ ∂volume).toReal
            ≤ (ENNReal.ofReal Q_j * eLpNorm χ 2 volume).toReal :=
              ENNReal.toReal_mono hfin hholder
          _ = Q_j * (eLpNorm χ 2 volume).toReal := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hQj_nn]
      have hsec_ae : ∀ᵐ Z ∂volume,
          Integrable (fun y => Mfn (Z, y)) μ₀ ∧
          ∫ y, Mfn (Z, y) ∂μ₀ =
            (sT c.ch 0 B_j Z * P.ψ₀ Z * ‖(G_maj : E3 → ℂ) (B_j.map Z)‖) * ‖χ Z‖ := by
        filter_upwards [BoxDataTransport3D.ae_pull c.ch 0 B_j hG_maj_ae] with Z hZ
        by_cases hs : sT c.ch 0 B_j Z = 0
        · simp [Mfn, hs]
        · obtain ⟨hint_y, heq_y⟩ := hZ hs
          have hrew : (fun y => Mfn (Z, y)) = fun y =>
              (sT c.ch 0 B_j Z * P.ψ₀ Z * ‖χ Z‖) *
                (‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ *
                  (∑ m : Fin 6, ‖((u : E3 → Sym6) y) m‖)) := by
            funext y; dsimp only [Mfn]; ring
          rw [hrew]
          refine ⟨hint_y.const_mul _, ?_⟩
          rw [integral_const_mul, ← heq_y]; ring
      have hint_prod : Integrable Mfn (volume.prod μ₀) := by
        rw [integrable_prod_iff hM_aesm]
        refine ⟨hsec_ae.mono fun Z hZ => hZ.1, ?_⟩
        refine hcs_outer.1.congr ?_
        filter_upwards [hsec_ae] with Z hZ
        rw [← hZ.2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y =>
          (Real.norm_of_nonneg (hM_nn (Z, y))).symm)
      refine ⟨hint_prod, ?_⟩
      rw [integral_prod _ hint_prod]
      calc ∫ Z, ∫ y, Mfn (Z, y) ∂μ₀ ∂volume
          = ∫ Z, (sT c.ch 0 B_j Z * P.ψ₀ Z * ‖(G_maj : E3 → ℂ) (B_j.map Z)‖) * ‖χ Z‖ ∂volume :=
            integral_congr_ae (hsec_ae.mono fun Z hZ => hZ.2)
        _ ≤ Q_j * (eLpNorm χ 2 volume).toReal := hcs_outer.2
    -- Pointwise a.e. formula for `comp i v_j`:
    have huFar_ae : (uFar : E3 → Sym6) =ᵐ[volume.restrict c.ch.region]
        (c.ch.region \ S_j).indicator (u : E3 → Sym6) := by
      have h1 : (uFar : E3 → Sym6) =ᵐ[μ₀] fun y =>
          (u : E3 → Sym6) y - S_j.indicator (u : E3 → Sym6) y := by
        filter_upwards [Lp.coeFn_sub u (mulInd S_j u), mulInd_ae_of_measurable hSj_meas u]
          with y hsub hind
        rw [hsub, Pi.sub_apply, hind]
      filter_upwards [ae_restrict_region_of_ae_measureF_zero h1,
        ae_restrict_mem hreg_meas] with y hy hy_reg
      rw [hy]
      by_cases hyS : y ∈ S_j
      · simp [Set.indicator_of_mem hyS,
          Set.indicator_of_notMem (fun h : y ∈ c.ch.region \ S_j => h.2 hyS)]
      · simp [Set.indicator_of_notMem hyS,
          Set.indicator_of_mem (⟨hy_reg, hyS⟩ : y ∈ c.ch.region \ S_j)]
    have hcomp_ae : ∀ i : Fin 6,
        ((comp i v_j : Lp ℂ 2 volume) : E3 → ℂ) =ᵐ[volume] fun Z =>
          ∑ m : Fin 6, ∫ y, (c.ch.region \ S_j).indicator
            (fun y => ((xc c.rr c.d c.η y ^ 4 * (sT c.ch 0 B_j Z * phiScale R Z *
                kernelTrue pkg c F (B_j.map Z) y i m) : ℝ) : ℂ) *
              ((u : E3 → Sym6) y) m) y ∂μ₀ := by
      intro i
      have h1 := (EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL v_j
      have h2 := tr_ae c.ch 0 B_j (Y.cut j (N uFar))
      have h3 := BoxDataTransport3D.ae_pull c.ch 0 B_j (P.cut_ae j (N uFar))
      have h4 := BoxDataTransport3D.ae_pull c.ch 0 B_j (hT_formula uFar i)
      filter_upwards [h1, h2, h3, h4] with Z hZ1 hZ2 hZ3 hZ4
      change ((EuclideanSpace.proj (𝕜 := ℂ) i).compLpL 2 volume v_j : E3 → ℂ) Z = _
      rw [hZ1]
      change ((v_j : E3 → Sym6) Z) i = _
      rw [hZ2]
      by_cases hs : sT c.ch 0 B_j Z = 0
      · simp [hs]
      · have hcutZ := hZ3 hs
        have hTZ := hZ4 hs
        rw [hN_eq] at hcutZ ⊢
        simp only [PiLp.smul_apply, hcutZ, Complex.real_smul, smul_eq_mul, hTZ,
          MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily.box_χ,
          AffBox.inv_map, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hcongr_u : ∫ y in c.ch.region,
            ((kernelTrue pkg c F (B_j.map Z) y i m : ℝ) : ℂ) * ((uFar : E3 → Sym6) y) m =
            ∫ y in c.ch.region \ S_j,
              ((kernelTrue pkg c F (B_j.map Z) y i m : ℝ) : ℂ) * ((u : E3 → Sym6) y) m := by
          rw [← integral_indicator hreg_meas, ← integral_indicator (hreg_meas.diff hSj_meas)]
          have h5 : (fun y => c.ch.region.indicator
              (fun y => ((kernelTrue pkg c F (B_j.map Z) y i m : ℝ) : ℂ) *
                ((uFar : E3 → Sym6) y) m) y) =ᵐ[volume]
              fun y => (c.ch.region \ S_j).indicator
                (fun y => ((kernelTrue pkg c F (B_j.map Z) y i m : ℝ) : ℂ) *
                  ((u : E3 → Sym6) y) m) y := by
            rw [Filter.EventuallyEq, ae_iff]
            have hsub : {y | c.ch.region.indicator
                (fun y => ((kernelTrue pkg c F (B_j.map Z) y i m : ℝ) : ℂ) *
                  ((uFar : E3 → Sym6) y) m) y ≠
                (c.ch.region \ S_j).indicator
                  (fun y => ((kernelTrue pkg c F (B_j.map Z) y i m : ℝ) : ℂ) *
                    ((u : E3 → Sym6) y) m) y} ⊆
                {y | y ∈ c.ch.region ∧
                  (uFar : E3 → Sym6) y ≠ (c.ch.region \ S_j).indicator (u : E3 → Sym6) y} := by
              intro y hy
              by_cases hyr : y ∈ c.ch.region
              · refine ⟨hyr, fun heq => hy ?_⟩
                rw [Set.indicator_of_mem hyr, heq]
                by_cases hyS : y ∈ S_j
                · simp [Set.indicator_of_notMem (fun h : y ∈ c.ch.region \ S_j => h.2 hyS)]
                · simp [Set.indicator_of_mem (⟨hyr, hyS⟩ : y ∈ c.ch.region \ S_j)]
              · exact (hy (by simp [Set.indicator_of_notMem hyr,
                  Set.indicator_of_notMem (fun h : y ∈ c.ch.region \ S_j => hyr h.1)])).elim
            have hnull : volume {y | y ∈ c.ch.region ∧
                (uFar : E3 → Sym6) y ≠ (c.ch.region \ S_j).indicator (u : E3 → Sym6) y} = 0 := by
              have := (ae_restrict_iff' hreg_meas).1 huFar_ae
              simpa [ae_iff, not_imp] using this
            exact measure_mono_null hsub hnull
          exact integral_congr_ae h5
        rw [hcongr_u, ← integral_const_mul, ← integral_const_mul,
          setIntegral_diff_eq_integral_measureF_zero hSj_meas]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ c.ch.region \ S_j
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
          push_cast; ring
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
    -- Per-component `L²` bound and weak `∂_{ej k}` bound!
    have hcomp_bound : ∀ i : Fin 6,
        HalfSobolevDomainWiring3D.WInt (halfWeight 1)
            (Lp.fourierTransformₗᵢ E3 ℂ (comp i v_j)) ∧
          wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i v_j)) ≤
            (C_val ^ 2 + (3 / 4) * C_der ^ 2) * Q_j_sq := by
      intro i
      -- Step 3a: `‖comp i v_j‖ ≤ C_val * Q_j`
      have hL2_i : ‖comp i v_j‖ ^ 2 ≤ C_val ^ 2 * Q_j_sq := by
        rw [HalfSobolevDomainWiring3D.norm_sq_L2]
        have hpt : ∀ᵐ Z ∂volume,
            ‖((comp i v_j : Lp ℂ 2 volume) : E3 → ℂ) Z‖ ^ 2 ≤
              C_val ^ 2 * (sT c.ch 0 B_j Z * P.ψ₀ Z * ‖(G_maj : E3 → ℂ) (B_j.map Z)‖) ^ 2 := by
          filter_upwards [hcomp_ae i, BoxDataTransport3D.ae_pull c.ch 0 B_j hG_maj_ae]
            with Z hZi hZG
          rw [hZi]
          by_cases hs : sT c.ch 0 B_j Z = 0
          · simp [hs]
          · obtain ⟨hint_y, heq_y⟩ := hZG hs
            have hnorm_le : ‖∑ m : Fin 6, ∫ y, (c.ch.region \ S_j).indicator
                (fun y => ((xc c.rr c.d c.η y ^ 4 * (sT c.ch 0 B_j Z * phiScale R Z *
                    kernelTrue pkg c F (B_j.map Z) y i m) : ℝ) : ℂ) *
                  ((u : E3 → Sym6) y) m) y ∂μ₀‖ ≤
                C_val * (sT c.ch 0 B_j Z * P.ψ₀ Z * ‖(G_maj : E3 → ℂ) (B_j.map Z)‖) := by
              have hterm_le : ∀ m : Fin 6,
                  ‖∫ y, (c.ch.region \ S_j).indicator
                    (fun y => ((xc c.rr c.d c.η y ^ 4 * (sT c.ch 0 B_j Z * phiScale R Z *
                        kernelTrue pkg c F (B_j.map Z) y i m) : ℝ) : ℂ) *
                      ((u : E3 → Sym6) y) m) y ∂μ₀‖ ≤
                    ∫ y, C_val * sT c.ch 0 B_j Z * P.ψ₀ Z *
                      ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ *
                      ‖((u : E3 → Sym6) y) m‖ ∂μ₀ := fun m => by
                refine (norm_integral_le_integral_norm _).trans ?_
                have hdom_m : Integrable (fun y => C_val * sT c.ch 0 B_j Z * P.ψ₀ Z *
                    ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ * ‖((u : E3 → Sym6) y) m‖) μ₀ := by
                  refine (hint_y.const_mul (C_val * sT c.ch 0 B_j Z * P.ψ₀ Z)).mono' ?_ ?_
                  · have h1 : Measurable fun y => ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ :=
                      (hmaj_meas.comp (measurable_const.prodMk measurable_id)).norm
                    exact (measurable_const.mul h1).aestronglyMeasurable.mul
                      ((EuclideanSpace.proj (𝕜 := ℂ) m).continuous.comp_aestronglyMeasurable
                        (Lp.aestronglyMeasurable u)).norm
                  · refine Filter.Eventually.of_forall fun y => ?_
                    have hψ0_nn : 0 ≤ P.ψ₀ Z := BoxDataTransport3D.bumpBox_nonneg _ _ _
                    have hsT_nn : 0 ≤ sT c.ch 0 B_j Z := Real.sqrt_nonneg _
                    rw [Real.norm_of_nonneg (by positivity)]
                    have hle_sum : ‖((u : E3 → Sym6) y) m‖ ≤
                        ∑ m' : Fin 6, ‖((u : E3 → Sym6) y) m'‖ :=
                      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ m)
                    have h1 : C_val * sT c.ch 0 B_j Z * P.ψ₀ Z *
                        ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ * ‖((u : E3 → Sym6) y) m‖ ≤
                        C_val * sT c.ch 0 B_j Z * P.ψ₀ Z *
                          ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ *
                          (∑ m' : Fin 6, ‖((u : E3 → Sym6) y) m'‖) :=
                      mul_le_mul_of_nonneg_left hle_sum (by positivity)
                    linarith
                have hpt_m : ∀ y : E3,
                    ‖(c.ch.region \ S_j).indicator
                      (fun y => ((xc c.rr c.d c.η y ^ 4 * (sT c.ch 0 B_j Z * phiScale R Z *
                          kernelTrue pkg c F (B_j.map Z) y i m) : ℝ) : ℂ) *
                        ((u : E3 → Sym6) y) m) y‖ ≤
                      C_val * sT c.ch 0 B_j Z * P.ψ₀ Z *
                        ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ *
                        ‖((u : E3 → Sym6) y) m‖ := fun y => by
                  by_cases hy : y ∈ c.ch.region \ S_j
                  · rw [Set.indicator_of_mem hy, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                      abs_mul, abs_of_pos (pow_pos hy.1.1 4), mul_comm (xc c.rr c.d c.η y ^ 4)]
                    have hb := (hDeriv hR4 hcη_far j hy.1 hy.2 i m 0 Z).1
                    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
                  · rw [Set.indicator_of_notMem hy, norm_zero]
                    have hψ0_nn : 0 ≤ P.ψ₀ Z := BoxDataTransport3D.bumpBox_nonneg _ _ _
                    have hsT_nn : 0 ≤ sT c.ch 0 B_j Z := Real.sqrt_nonneg _
                    positivity
                have hmeas_lhs : AEStronglyMeasurable (fun y => ‖(c.ch.region \ S_j).indicator
                    (fun y => ((xc c.rr c.d c.η y ^ 4 * (sT c.ch 0 B_j Z * phiScale R Z *
                        kernelTrue pkg c F (B_j.map Z) y i m) : ℝ) : ℂ) *
                      ((u : E3 → Sym6) y) m) y‖) μ₀ := by
                  have hη_pkg : c.η ≤ pkg.η₁ :=
                    (((hcη_gs.trans (min_le_left _ _)).trans (min_le_left _ _)).trans
                      (min_le_left _ _)).trans ((min_le_left _ _).trans ((min_le_right _ _).trans
                        (min_le_right _ _)))
                  have hk_m : Measurable fun y => kernelTrue pkg c F (B_j.map Z) y i m :=
                    (measurable_kernelTrue_prod D hDR pkg
                      (hcη_gs.trans (min_le_left _ _)) F i m).comp
                      (measurable_const.prodMk measurable_id)
                  have hxc_m : Measurable fun y => xc c.rr c.d c.η y ^ 4 :=
                    (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.measurable.pow_const 4
                  exact ((((Complex.continuous_ofReal.measurable.comp
                    (hxc_m.mul (measurable_const.mul hk_m))).aestronglyMeasurable.mul
                    ((EuclideanSpace.proj (𝕜 := ℂ) m).continuous.comp_aestronglyMeasurable
                      (Lp.aestronglyMeasurable u))).indicator (hreg_meas.diff hSj_meas))).norm
                exact integral_mono (hdom_m.mono' hmeas_lhs (Filter.Eventually.of_forall fun y => by
                  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_m y)) hdom_m hpt_m
              calc ‖∑ m : Fin 6, _‖
                  ≤ ∑ m : Fin 6, ‖∫ y, (c.ch.region \ S_j).indicator _ y ∂μ₀‖ := norm_sum_le _ _
                _ ≤ ∑ m : Fin 6, ∫ y, C_val * sT c.ch 0 B_j Z * P.ψ₀ Z *
                      ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ * ‖((u : E3 → Sym6) y) m‖ ∂μ₀ :=
                    Finset.sum_le_sum fun m _ => hterm_le m
                _ = ∫ y, (C_val * sT c.ch 0 B_j Z * P.ψ₀ Z) *
                      (‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ *
                        ∑ m : Fin 6, ‖((u : E3 → Sym6) y) m‖) ∂μ₀ := by
                    have hsum_int : ∀ m : Fin 6, Integrable (fun y =>
                        C_val * sT c.ch 0 B_j Z * P.ψ₀ Z *
                          ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ *
                          ‖((u : E3 → Sym6) y) m‖) μ₀ := fun m => by
                      refine (hint_y.const_mul (C_val * sT c.ch 0 B_j Z * P.ψ₀ Z)).mono' ?_ ?_
                      · have h1 : Measurable fun y => ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ :=
                          (hmaj_meas.comp (measurable_const.prodMk measurable_id)).norm
                        exact (measurable_const.mul h1).aestronglyMeasurable.mul
                          ((EuclideanSpace.proj (𝕜 := ℂ) m).continuous.comp_aestronglyMeasurable
                            (Lp.aestronglyMeasurable u)).norm
                      · refine Filter.Eventually.of_forall fun y => ?_
                        have hψ0_nn : 0 ≤ P.ψ₀ Z := BoxDataTransport3D.bumpBox_nonneg _ _ _
                        have hsT_nn : 0 ≤ sT c.ch 0 B_j Z := Real.sqrt_nonneg _
                        rw [Real.norm_of_nonneg (by positivity)]
                        have hle_sum : ‖((u : E3 → Sym6) y) m‖ ≤
                            ∑ m' : Fin 6, ‖((u : E3 → Sym6) y) m'‖ :=
                          Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ m)
                        have h1 := mul_le_mul_of_nonneg_left hle_sum
                          (by positivity : 0 ≤ C_val * sT c.ch 0 B_j Z * P.ψ₀ Z *
                            ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖)
                        linarith
                    rw [← integral_finsetSum _ fun m _ => hsum_int m]
                    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
                    rw [← Finset.mul_sum]; ring
                _ = C_val * (sT c.ch 0 B_j Z * P.ψ₀ Z * ‖(G_maj : E3 → ℂ) (B_j.map Z)‖) := by
                    rw [integral_const_mul, ← heq_y]; ring
            have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
            rwa [mul_pow] at hsq
        have hmono := integral_mono_ae ((Lp.memLp (comp i v_j)).integrable_norm_pow two_ne_zero)
          (hQ_Z_int.1.const_mul (C_val ^ 2)) hpt
        rw [integral_const_mul, hQ_Z_int.2] at hmono
        exact hmono
      -- Step 3b: weak derivative bound `‖⟪(∂_{ej k} ψ).toLp 2, comp i v_j⟫‖ ≤ C_der * Q_j * ‖ψ‖`
      have hweak_i : ∀ (k : Fin 3) (ψ : SchwartzMap E3 ℂ),
          ‖@inner ℂ _ _ ((SchwartzMap.lineDerivOp (WeakDerivToFourierH1_3D.ej k) ψ).toLp 2)
              (comp i v_j)‖ ≤
            C_der * Q_j * ‖ψ.toLp 2‖ := by
        intro k ψ
        let ψ' : SchwartzMap E3 ℂ := SchwartzMap.lineDerivOp (WeakDerivToFourierH1_3D.ej k) ψ
        rw [norm_inner_symm, L2.inner_def]
        have hψ'_toLp : (ψ'.toLp 2 : E3 → ℂ) =ᵐ[volume] ψ' := ψ'.coeFn_toLp 2
        have hψ_toLp : (ψ.toLp 2 : E3 → ℂ) =ᵐ[volume] ψ := ψ.coeFn_toLp 2
        have hprod_ψ := hprod_dom ψ (ψ.memLp 2 volume)
        have hprod_ψ' := hprod_dom ψ' (ψ'.memLp 2 volume)
        -- Rewrite `⟪comp i v_j, ψ'.toLp 2⟫ = ∑ m, ∫ p, G_m(p) ∂(volume.prod μ₀)` via Fubini!
        let K_m : Fin 6 → E3 → E3 → ℝ := fun m Z y =>
          sT c.ch 0 B_j Z * phiScale R Z * kernelTrue pkg c F (B_j.map Z) y i m
        have hKm_meas : ∀ m : Fin 6, Measurable fun p : E3 × E3 => K_m m p.1 p.2 := fun m => by
          have hk_m := measurable_kernelTrue_prod D hDR pkg
            (hcη_gs.trans (min_le_left _ _)) F i m
          exact (((BoxDataTransport3D.measurable_sT c.ch 0 B_j).mul
            (contDiff_phiScale hR0).continuous.measurable).comp measurable_fst).mul
            (hk_m.comp ((B_j.measurable_map.comp measurable_fst).prodMk measurable_snd))
        have hxc4_m : Measurable fun y : E3 => xc c.rr c.d c.η y ^ 4 :=
          (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.measurable.pow_const 4
        have hprod_G : ∀ m : Fin 6,
            Integrable (fun p : E3 × E3 =>
              (c.ch.region \ S_j).indicator (fun y =>
                ((xc c.rr c.d c.η y ^ 4 * K_m m p.1 y : ℝ) : ℂ) *
                  starRingEnd ℂ (((u : E3 → Sym6) y) m) * ψ' p.1) p.2) (volume.prod μ₀) := by
          intro m
          refine (hprod_ψ'.1.const_mul C_val).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
          · have h1 : AEStronglyMeasurable (fun p : E3 × E3 =>
                ((xc c.rr c.d c.η p.2 ^ 4 * K_m m p.1 p.2 : ℝ) : ℂ) *
                  starRingEnd ℂ (((u : E3 → Sym6) p.2) m) * ψ' p.1) (volume.prod μ₀) :=
              ((Complex.continuous_ofReal.measurable.comp
                ((hxc4_m.comp measurable_snd).mul (hKm_meas m))).aestronglyMeasurable.mul
                (Complex.continuous_conj.comp_aestronglyMeasurable
                  ((EuclideanSpace.proj (𝕜 := ℂ) m).continuous.comp_aestronglyMeasurable
                    ((Lp.aestronglyMeasurable u).comp_snd)))).mul
                (ψ'.continuous.measurable.comp measurable_fst).aestronglyMeasurable
            have hset : MeasurableSet (Set.univ ×ˢ (c.ch.region \ S_j) : Set (E3 × E3)) :=
              MeasurableSet.univ.prod (hreg_meas.diff hSj_meas)
            refine (h1.indicator hset).congr (Filter.Eventually.of_forall fun p => ?_)
            by_cases hp : p.2 ∈ c.ch.region \ S_j
            · simp [Set.indicator_of_mem hp,
                Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ p.1) hp)]
            · simp [Set.indicator_of_notMem hp,
                Set.indicator_of_notMem (fun h : p ∈ Set.univ ×ˢ (c.ch.region \ S_j) => hp h.2)]
          · by_cases hy : p.2 ∈ c.ch.region \ S_j
            · rw [Set.indicator_of_mem hy, norm_mul, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hy.1.1 4),
                mul_comm (xc c.rr c.d c.η p.2 ^ 4), RCLike.norm_conj]
              have hb := (hDeriv hR4 hcη_far j hy.1 hy.2 i m k p.1).1
              have hle_sum : ‖((u : E3 → Sym6) p.2) m‖ ≤
                  ∑ m' : Fin 6, ‖((u : E3 → Sym6) p.2) m'‖ :=
                Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ m)
              have h1 := mul_le_mul_of_nonneg_right
                (mul_le_mul hb hle_sum (norm_nonneg _) (by
                  have := BoxDataTransport3D.bumpBox_nonneg (3 / 4 : ℝ) 1 (R⁻¹ • p.1)
                  have := Real.sqrt_nonneg (B_j.jac * (c.ch.dens 0 (B_j.map p.1) : ℝ))
                  positivity)) (norm_nonneg (ψ' p.1))
              linarith
            · rw [Set.indicator_of_notMem hy, norm_zero]
              have := BoxDataTransport3D.bumpBox_nonneg (3 / 4 : ℝ) 1 (R⁻¹ • p.1)
              have := Real.sqrt_nonneg (B_j.jac * (c.ch.dens 0 (B_j.map p.1) : ℝ))
              have : 0 ≤ ∑ m' : Fin 6, ‖((u : E3 → Sym6) p.2) m'‖ :=
                Finset.sum_nonneg fun _ _ => norm_nonneg _
              positivity
        have hinner_eq : ∫ Z, @inner ℂ _ _ (((comp i v_j : Lp ℂ 2 volume) : E3 → ℂ) Z)
              ((ψ'.toLp 2 : E3 → ℂ) Z) ∂volume =
            ∑ m : Fin 6, ∫ y, (c.ch.region \ S_j).indicator (fun y =>
              ((xc c.rr c.d c.η y ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (((u : E3 → Sym6) y) m) *
                ∫ Z, ((K_m m Z y : ℝ) : ℂ) * ψ' Z ∂volume) y ∂μ₀ := by
          have hstep1 : ∫ Z, @inner ℂ _ _ (((comp i v_j : Lp ℂ 2 volume) : E3 → ℂ) Z)
                ((ψ'.toLp 2 : E3 → ℂ) Z) ∂volume =
              ∫ Z, ∑ m : Fin 6, ∫ y, (c.ch.region \ S_j).indicator (fun y =>
                ((xc c.rr c.d c.η y ^ 4 * K_m m Z y : ℝ) : ℂ) *
                  starRingEnd ℂ (((u : E3 → Sym6) y) m) * ψ' Z) y ∂μ₀ ∂volume := by
            refine integral_congr_ae ?_
            filter_upwards [hcomp_ae i, hψ'_toLp] with Z hZi hZψ
            rw [hZi, hZψ, Complex.inner, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← integral_conj, ← integral_mul_const]
            refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
            by_cases hy : y ∈ c.ch.region \ S_j
            · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, map_mul, Complex.conj_ofReal]
              rfl
            · simp [Set.indicator_of_notMem hy]
          rw [hstep1, integral_finsetSum _ fun m _ => (hprod_G m).integral_prod_left]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← integral_prod _ (hprod_G m), integral_prod_symm _ (hprod_G m)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          by_cases hy : y ∈ c.ch.region \ S_j
          · rw [Set.indicator_of_mem hy, ← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
            rw [Set.indicator_of_mem hy, Complex.ofReal_mul]; ring
          · simp [Set.indicator_of_notMem hy]
        -- For `μ₀`-a.e. `y`, apply 3D IBP via `integral_bilinear_hasLineDerivAt`!
        have hdom_y_ψ : ∀ᵐ y ∂μ₀, Integrable (fun Z : E3 =>
            sT c.ch 0 B_j Z * P.ψ₀ Z * ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ *
              (∑ m : Fin 6, ‖((u : E3 → Sym6) y) m‖) * ‖ψ Z‖) volume :=
          ((integrable_prod_iff' hprod_ψ.1.aestronglyMeasurable).1 hprod_ψ.1).1
        have hdom_y_ψ' : ∀ᵐ y ∂μ₀, Integrable (fun Z : E3 =>
            sT c.ch 0 B_j Z * P.ψ₀ Z * ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ *
              (∑ m : Fin 6, ‖((u : E3 → Sym6) y) m‖) * ‖ψ' Z‖) volume :=
          ((integrable_prod_iff' hprod_ψ'.1.aestronglyMeasurable).1 hprod_ψ'.1).1
        have hnorm_y_le : ∀ m : Fin 6, ∀ᵐ y ∂μ₀,
            ‖(c.ch.region \ S_j).indicator (fun y =>
              ((xc c.rr c.d c.η y ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (((u : E3 → Sym6) y) m) *
                ∫ Z, ((K_m m Z y : ℝ) : ℂ) * ψ' Z ∂volume) y‖ ≤
              C_der * ∫ Z, sT c.ch 0 B_j Z * P.ψ₀ Z *
                ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ *
                ‖((u : E3 → Sym6) y) m‖ * ‖ψ Z‖ ∂volume := by
          intro m
          filter_upwards [hdom_y_ψ, hdom_y_ψ'] with y hy_ψ hy_ψ'
          by_cases hy : y ∈ c.ch.region \ S_j
          · rw [Set.indicator_of_mem hy]
            by_cases hum : ((u : E3 → Sym6) y) m = 0
            · simp only [hum, map_zero, mul_zero, zero_mul, norm_zero, integral_zero]
              exact le_rfl
            · have hum_pos : 0 < ‖((u : E3 → Sym6) y) m‖ := norm_pos_iff.2 hum
              have hsum_pos : 0 < ∑ m' : Fin 6, ‖((u : E3 → Sym6) y) m'‖ :=
                lt_of_lt_of_le hum_pos
                  (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ m))
              -- Divide `hy_ψ` and `hy_ψ'` by `∑ m', ‖u y m'‖ > 0` to get `Z`-integrability!
              have hZ_dom_ψ : Integrable (fun Z : E3 =>
                  sT c.ch 0 B_j Z * P.ψ₀ Z * ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ * ‖ψ Z‖)
                  volume := by
                refine (hy_ψ.div_const (∑ m' : Fin 6, ‖((u : E3 → Sym6) y) m'‖)).congr
                  (Filter.Eventually.of_forall fun Z => ?_)
                field_simp [hsum_pos.ne']
              have hZ_dom_ψ' : Integrable (fun Z : E3 =>
                  sT c.ch 0 B_j Z * P.ψ₀ Z * ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ * ‖ψ' Z‖)
                  volume := by
                refine (hy_ψ'.div_const (∑ m' : Fin 6, ‖((u : E3 → Sym6) y) m'‖)).congr
                  (Filter.Eventually.of_forall fun Z => ?_)
                field_simp [hsum_pos.ne']
              -- Extract `dK : E3 → ℝ` from `exists_far_kernel_deriv_bound` via `Classical.choose`!
              have hD_all : ∀ Z : E3, ∃ dVal : ℝ,
                  HasLineDerivAt ℝ (fun W => K_m m W y) dVal Z (WeakDerivToFourierH1_3D.ej k) ∧
                  |dVal| * xc c.rr c.d c.η y ^ 4 ≤
                    C_der * sT c.ch 0 B_j Z * P.ψ₀ Z *
                      ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ := fun Z =>
                (hDeriv hR4 hcη_far j hy.1 hy.2 i m k Z).2
              let dK : E3 → ℝ := fun Z => (hD_all Z).choose
              have hdK_deriv : ∀ Z : E3, HasLineDerivAt ℝ (fun W => K_m m W y) (dK Z) Z
                  (WeakDerivToFourierH1_3D.ej k) := fun Z => (hD_all Z).choose_spec.1
              have hdK_bd : ∀ Z : E3, |dK Z| * xc c.rr c.d c.η y ^ 4 ≤
                  C_der * sT c.ch 0 B_j Z * P.ψ₀ Z *
                    ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ := fun Z =>
                (hD_all Z).choose_spec.2
              have hK_bd : ∀ Z : E3, |K_m m Z y| * xc c.rr c.d c.η y ^ 4 ≤
                  C_val * sT c.ch 0 B_j Z * P.ψ₀ Z *
                    ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ := fun Z =>
                (hDeriv hR4 hcη_far j hy.1 hy.2 i m k Z).1
              have hxc4_pos : 0 < xc c.rr c.d c.η y ^ 4 := pow_pos hy.1.1 4
              have hKm_y_meas : Measurable fun Z : E3 => K_m m Z y :=
                (hKm_meas m).comp (measurable_id.prodMk measurable_const)
              have hdK_aesm : AEStronglyMeasurable dK volume :=
                aestronglyMeasurable_of_hasLineDerivAt hKm_y_meas hdK_deriv
              have hint_dK_ψ : Integrable (fun Z : E3 => (dK Z : ℂ) * ψ Z) volume := by
                refine (hZ_dom_ψ.const_mul (C_der / xc c.rr c.d c.η y ^ 4)).mono'
                  ((Complex.continuous_ofReal.comp_aestronglyMeasurable hdK_aesm).mul
                    ψ.continuous.aestronglyMeasurable) (Filter.Eventually.of_forall fun Z => ?_)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                have h1 : |dK Z| ≤ C_der / xc c.rr c.d c.η y ^ 4 *
                    (sT c.ch 0 B_j Z * P.ψ₀ Z * ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖) := by
                  rw [div_mul_eq_mul_div, le_div_iff₀ hxc4_pos]
                  linarith [hdK_bd Z]
                have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (ψ Z))
                linarith
              have hint_K_ψ' : Integrable (fun Z : E3 => (K_m m Z y : ℂ) * ψ' Z) volume := by
                refine (hZ_dom_ψ'.const_mul (C_val / xc c.rr c.d c.η y ^ 4)).mono'
                  ((Complex.continuous_ofReal.measurable.comp hKm_y_meas).aestronglyMeasurable.mul
                    ψ'.continuous.aestronglyMeasurable) (Filter.Eventually.of_forall fun Z => ?_)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                have h1 : |K_m m Z y| ≤ C_val / xc c.rr c.d c.η y ^ 4 *
                    (sT c.ch 0 B_j Z * P.ψ₀ Z * ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖) := by
                  rw [div_mul_eq_mul_div, le_div_iff₀ hxc4_pos]
                  linarith [hK_bd Z]
                have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (ψ' Z))
                linarith
              have hint_K_ψ : Integrable (fun Z : E3 => (K_m m Z y : ℂ) * ψ Z) volume := by
                refine (hZ_dom_ψ.const_mul (C_val / xc c.rr c.d c.η y ^ 4)).mono'
                  ((Complex.continuous_ofReal.measurable.comp hKm_y_meas).aestronglyMeasurable.mul
                    ψ.continuous.aestronglyMeasurable) (Filter.Eventually.of_forall fun Z => ?_)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                have h1 : |K_m m Z y| ≤ C_val / xc c.rr c.d c.η y ^ 4 *
                    (sT c.ch 0 B_j Z * P.ψ₀ Z * ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖) := by
                  rw [div_mul_eq_mul_div, le_div_iff₀ hxc4_pos]
                  linarith [hK_bd Z]
                have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (ψ Z))
                linarith
              have hibp : ∫ Z, ((K_m m Z y : ℝ) : ℂ) * ψ' Z ∂volume =
                  - ∫ Z, ((dK Z : ℝ) : ℂ) * ψ Z ∂volume := by
                have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
                  (μ := (volume : Measure E3)) (B := ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ))
                  (v := WeakDerivToFourierH1_3D.ej k) (f := fun Z => K_m m Z y) (f' := dK)
                  (g := ψ) (g' := ψ')
                  (by simpa [Complex.real_smul] using hint_dK_ψ)
                  (by simpa [Complex.real_smul] using hint_K_ψ')
                  (by simpa [Complex.real_smul] using hint_K_ψ)
                  (fun Z _ => hdK_deriv Z)
                  (fun Z _ => by
                    dsimp only [ψ']; rw [SchwartzMap.lineDerivOp_apply]
                    exact (ψ.differentiable Z).lineDifferentiableAt.hasLineDerivAt)
                simpa [Complex.real_smul] using h
              rw [hibp, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hxc4_pos.le,
                RCLike.norm_conj, norm_neg]
              calc xc c.rr c.d c.η y ^ 4 * ‖((u : E3 → Sym6) y) m‖ *
                      ‖∫ Z, (dK Z : ℂ) * ψ Z ∂volume‖
                  ≤ xc c.rr c.d c.η y ^ 4 * ‖((u : E3 → Sym6) y) m‖ *
                      ∫ Z, ‖(dK Z : ℂ) * ψ Z‖ ∂volume :=
                    mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
                _ = ∫ Z, (|dK Z| * xc c.rr c.d c.η y ^ 4) *
                      ‖((u : E3 → Sym6) y) m‖ * ‖ψ Z‖ ∂volume := by
                    rw [← integral_const_mul]
                    refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
                    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
                _ ≤ ∫ Z, C_der * (sT c.ch 0 B_j Z * P.ψ₀ Z *
                      ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ *
                      ‖((u : E3 → Sym6) y) m‖ * ‖ψ Z‖) ∂volume := by
                    have h_int1 : Integrable (fun Z => (|dK Z| * xc c.rr c.d c.η y ^ 4) *
                        ‖((u : E3 → Sym6) y) m‖ * ‖ψ Z‖) volume := by
                      refine (hint_dK_ψ.norm.const_mul
                        (xc c.rr c.d c.η y ^ 4 * ‖((u : E3 → Sym6) y) m‖)).congr
                        (Filter.Eventually.of_forall fun Z => ?_)
                      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
                    have h_int2 : Integrable (fun Z => C_der * (sT c.ch 0 B_j Z * P.ψ₀ Z *
                        ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ *
                        ‖((u : E3 → Sym6) y) m‖ * ‖ψ Z‖)) volume := by
                      refine (hZ_dom_ψ.const_mul (C_der * ‖((u : E3 → Sym6) y) m‖)).congr
                        (Filter.Eventually.of_forall fun Z => by ring)
                    refine integral_mono h_int1 h_int2 fun Z => ?_
                    have h1 := mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (hdK_bd Z) (norm_nonneg _)) (norm_nonneg (ψ Z))
                    linarith
                _ = C_der * ∫ Z, sT c.ch 0 B_j Z * P.ψ₀ Z *
                      ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ *
                      ‖((u : E3 → Sym6) y) m‖ * ‖ψ Z‖ ∂volume := integral_const_mul _ _
          · rw [Set.indicator_of_notMem hy, norm_zero]
            refine mul_nonneg hCder_pos.le (integral_nonneg fun Z => ?_)
            have := BoxDataTransport3D.bumpBox_nonneg (3 / 4 : ℝ) 1 (R⁻¹ • Z)
            have := Real.sqrt_nonneg (B_j.jac * (c.ch.dens 0 (B_j.map Z) : ℝ))
            positivity
        -- Sum over `m : Fin 6` and apply `hprod_ψ.2`!
        have hsum_int_m : ∀ m : Fin 6, Integrable (fun y : E3 =>
            ∫ Z, sT c.ch 0 B_j Z * P.ψ₀ Z *
              ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ *
              ‖((u : E3 → Sym6) y) m‖ * ‖ψ Z‖ ∂volume) μ₀ := fun m => by
          have hm_prod : Integrable (fun p : E3 × E3 =>
              sT c.ch 0 B_j p.1 * P.ψ₀ p.1 * ‖majKernelCut D pkg c F s₀ (B_j.map p.1, p.2)‖ *
                ‖((u : E3 → Sym6) p.2) m‖ * ‖ψ p.1‖) (volume.prod μ₀) := by
            refine hprod_ψ.1.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
            · have h1 := (((BoxDataTransport3D.measurable_sT c.ch 0 B_j).mul hψ0_meas).comp
                measurable_fst).aestronglyMeasurable
              have h2 := (hmaj_meas.comp
                ((B_j.measurable_map.comp measurable_fst).prodMk measurable_snd)).norm
                |>.aestronglyMeasurable
              have h3 := ((EuclideanSpace.proj (𝕜 := ℂ) m).continuous.comp_aestronglyMeasurable
                ((Lp.aestronglyMeasurable u).comp_snd)).norm
              have h4 := (ψ.continuous.measurable.comp measurable_fst).aestronglyMeasurable.norm
              exact (((h1.mul h2).mul h3).mul h4)
            · have hψ0_nn := BoxDataTransport3D.bumpBox_nonneg (3 / 4 : ℝ) 1 (R⁻¹ • p.1)
              have hsT_nn := Real.sqrt_nonneg (B_j.jac * (c.ch.dens 0 (B_j.map p.1) : ℝ))
              rw [Real.norm_of_nonneg (by positivity)]
              have hle_sum : ‖((u : E3 → Sym6) p.2) m‖ ≤
                  ∑ m' : Fin 6, ‖((u : E3 → Sym6) p.2) m'‖ :=
                Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ m)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hle_sum (by positivity)) (norm_nonneg _)
          exact hm_prod.integral_prod_right
        rw [hinner_eq]
        calc ‖∑ m : Fin 6, ∫ y, (c.ch.region \ S_j).indicator (fun y =>
                ((xc c.rr c.d c.η y ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (((u : E3 → Sym6) y) m) *
                  ∫ Z, ((K_m m Z y : ℝ) : ℂ) * ψ' Z ∂volume) y ∂μ₀‖
            ≤ ∑ m : Fin 6, ‖∫ y, (c.ch.region \ S_j).indicator (fun y =>
                ((xc c.rr c.d c.η y ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (((u : E3 → Sym6) y) m) *
                  ∫ Z, ((K_m m Z y : ℝ) : ℂ) * ψ' Z ∂volume) y ∂μ₀‖ := norm_sum_le _ _
          _ ≤ ∑ m : Fin 6, ∫ y, C_der * ∫ Z, sT c.ch 0 B_j Z * P.ψ₀ Z *
                ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ *
                ‖((u : E3 → Sym6) y) m‖ * ‖ψ Z‖ ∂volume ∂μ₀ := by
              refine Finset.sum_le_sum fun m _ => (norm_integral_le_integral_norm _).trans ?_
              have hlhs_int : Integrable (fun y => ‖(c.ch.region \ S_j).indicator (fun y =>
                  ((xc c.rr c.d c.η y ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (((u : E3 → Sym6) y) m) *
                    ∫ Z, ((K_m m Z y : ℝ) : ℂ) * ψ' Z ∂volume) y‖) μ₀ := by
                have h1 := (hprod_G m).integral_prod_right.norm
                refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
                by_cases hy : y ∈ c.ch.region \ S_j
                · rw [Set.indicator_of_mem hy, ← integral_const_mul]
                  congr 1
                  refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
                  rw [Set.indicator_of_mem hy, Complex.ofReal_mul]; ring
                · simp [Set.indicator_of_notMem hy]
              exact integral_mono_ae hlhs_int ((hsum_int_m m).const_mul C_der) (hnorm_y_le m)
          _ = C_der * ∫ y, ∫ Z, sT c.ch 0 B_j Z * P.ψ₀ Z *
                ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ *
                (∑ m : Fin 6, ‖((u : E3 → Sym6) y) m‖) * ‖ψ Z‖ ∂volume ∂μ₀ := by
              simp_rw [integral_const_mul, ← Finset.mul_sum]
              congr 1
              rw [← integral_finsetSum _ fun m _ => hsum_int_m m]
              refine integral_congr_ae ?_
              filter_upwards [hdom_y_ψ] with y hy
              have hterm_Z : ∀ m : Fin 6, Integrable (fun Z => sT c.ch 0 B_j Z * P.ψ₀ Z *
                  ‖majKernelCut D pkg c F s₀ (B_j.map Z, y)‖ *
                  ‖((u : E3 → Sym6) y) m‖ * ‖ψ Z‖) volume := fun m => by
                refine hy.mono' ?_ (Filter.Eventually.of_forall fun Z => ?_)
                · have h1 := ((BoxDataTransport3D.measurable_sT c.ch 0 B_j).mul
                    hψ0_meas).aestronglyMeasurable
                  have h2 := (hmaj_meas.comp
                    (B_j.measurable_map.prodMk measurable_const)).norm.aestronglyMeasurable
                  exact (((h1.mul h2).mul aestronglyMeasurable_const).mul
                    ψ.continuous.aestronglyMeasurable.norm)
                · have hψ0_nn := BoxDataTransport3D.bumpBox_nonneg (3 / 4 : ℝ) 1 (R⁻¹ • Z)
                  have hsT_nn := Real.sqrt_nonneg (B_j.jac * (c.ch.dens 0 (B_j.map Z) : ℝ))
                  rw [Real.norm_of_nonneg (by positivity)]
                  have hle_sum : ‖((u : E3 → Sym6) y) m‖ ≤
                      ∑ m' : Fin 6, ‖((u : E3 → Sym6) y) m'‖ :=
                    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ m)
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hle_sum (by positivity)) (norm_nonneg _)
              rw [← integral_finsetSum _ fun m _ => hterm_Z m]
              refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = C_der * ∫ p : E3 × E3, sT c.ch 0 B_j p.1 * P.ψ₀ p.1 *
                ‖majKernelCut D pkg c F s₀ (B_j.map p.1, p.2)‖ *
                (∑ m : Fin 6, ‖((u : E3 → Sym6) p.2) m‖) * ‖ψ p.1‖ ∂(volume.prod μ₀) := by
              rw [integral_prod_symm _ hprod_ψ.1]
          _ ≤ C_der * (Q_j * (eLpNorm (ψ : E3 → ℂ) 2 volume).toReal) :=
              mul_le_mul_of_nonneg_left hprod_ψ.2 hCder_pos.le
          _ = C_der * Q_j * ‖ψ.toLp 2‖ := by
              rw [SchwartzMap.toLp, Lp.norm_toLp, mul_assoc]
      -- Step 3c: invoke `WeakDerivToFourierH1_3D.wSq_le_of_weak zero_le_one`!
      have hweak_all := wSq_le_of_weak zero_le_one (comp i v_j)
        (C := fun _ => C_der * Q_j) (fun _ => by positivity) hweak_i
      refine ⟨hweak_all.1, ?_⟩
      calc wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i v_j))
          ≤ 1 * ‖comp i v_j‖ ^ 2 + (∑ _k : Fin 3, (C_der * Q_j) ^ 2) / 4 := hweak_all.2
        _ ≤ 1 * (C_val ^ 2 * Q_j_sq) + (3 * (C_der ^ 2 * Q_j_sq)) / 4 := by
            have hsum3 : ∑ _k : Fin 3, (C_der * Q_j) ^ 2 = 3 * (C_der ^ 2 * Q_j_sq) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_pow, Real.sq_sqrt hQj_sq_nn]
              push_cast; ring
            rw [hsum3]; linarith
        _ = (C_val ^ 2 + (3 / 4) * C_der ^ 2) * Q_j_sq := by ring
    refine ⟨fun i => (hcomp_bound i).1, ?_⟩
    have hbox_sq : boxH1 v_j ^ 2 =
        ∑ i : Fin 6, wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i v_j)) := by
      unfold boxH1 wSq
      exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => integral_nonneg fun _ => by positivity)
    rw [hbox_sq]
    calc ∑ i : Fin 6, wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i v_j))
        ≤ ∑ _i : Fin 6, (C_val ^ 2 + (3 / 4) * C_der ^ 2) * Q_j_sq :=
          Finset.sum_le_sum fun i _ => (hcomp_bound i).2
      _ = C_loc_sq * Q_j_sq := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C_loc_sq]
          push_cast; ring
  -- 4. Combine `WIntS6` + sum over `j ∈ s` using `sum_psi0_sq_le_ovlNum` and `exp_neg_sqrt_le_div`!
  refine ⟨fun j => (hper_box j).1, fun s => ?_⟩
  have hG2_int : Integrable (fun z : E3 => ‖(G_maj : E3 → ℂ) z‖ ^ 2) μ₀ :=
    (Lp.memLp G_maj).integrable_norm_pow two_ne_zero
  have hterm_int : ∀ j : P.ι, Integrable (fun z : E3 =>
      P.ψ₀ ((P.box j).B.inv z) ^ 2 * ‖(G_maj : E3 → ℂ) z‖ ^ 2) μ₀ := fun j => by
    refine hG2_int.mono'
      (((hψ0_meas.comp (P.box j).B.measurable_inv).pow_const 2).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable G_maj).norm.pow 2)) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : P.ψ₀ ((P.box j).B.inv z) ^ 2 ≤ 1 := by
      have hnn := BoxDataTransport3D.bumpBox_nonneg (3 / 4 : ℝ) 1 (R⁻¹ • (P.box j).B.inv z)
      have hle := BoxDataTransport3D.bumpBox_le_one (3 / 4 : ℝ) 1 (R⁻¹ • (P.box j).B.inv z)
      nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) h1
  have hG_sq_eq : ∫ z, ‖(G_maj : E3 → ℂ) z‖ ^ 2 ∂μ₀ = ‖G_maj‖ ^ 2 := by
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hlin : ∫⁻ z, ‖(G_maj : E3 → ℂ) z‖ₑ ^ (2 : ℝ) ∂μ₀ =
        ENNReal.ofReal (∫ z, ‖(G_maj : E3 → ℂ) z‖ ^ 2 ∂μ₀) := by
      rw [ofReal_integral_eq_lintegral_ofReal hG2_int
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr fun z => ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two,
        Real.enorm_eq_ofReal (norm_nonneg _)]
    rw [hlin, ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (by norm_num), ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hexp_R : rexp (-a * √R) ≤ 2 / (a ^ 2 * R) := exp_neg_sqrt_le_div ha_pos hR0
  have hG_sq_le : ‖G_maj‖ ^ 2 ≤ (C_M * (2 / (a ^ 2 * R)) * (√6 * ‖u‖)) ^ 2 := by
    have h1 : ‖G_maj‖ ≤ C_M * (2 / (a ^ 2 * R)) * (√6 * ‖u‖) :=
      hG_maj_norm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_R hCM_pos.le) (by positivity))
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc ∑ j ∈ s, boxH1 (tr c.ch 0 (P.box j).B
          (Y.cut j (N (u - mulInd (nbrSet c R (P.box j).B) u)))) ^ 2
      ≤ ∑ j ∈ s, C_loc_sq *
          ∫ z, P.ψ₀ ((P.box j).B.inv z) ^ 2 * ‖(G_maj : E3 → ℂ) z‖ ^ 2 ∂μ₀ :=
        Finset.sum_le_sum fun j _ => (hper_box j).2
    _ = C_loc_sq * ∫ z, (∑ j ∈ s, P.ψ₀ ((P.box j).B.inv z) ^ 2) *
          ‖(G_maj : E3 → ℂ) z‖ ^ 2 ∂μ₀ := by
        rw [← Finset.mul_sum, ← integral_finsetSum s fun j _ => hterm_int j]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        rw [Finset.sum_mul]
    _ ≤ C_loc_sq * ∫ z, (ovlNum : ℝ) * ‖(G_maj : E3 → ℂ) z‖ ^ 2 ∂μ₀ := by
        refine mul_le_mul_of_nonneg_left ?_ hCloc_pos.le
        refine integral_mono ((integrable_finsetSum s fun j _ => hterm_int j).congr
          (Filter.Eventually.of_forall fun z => (Finset.sum_mul _ _ _).symm))
          (hG2_int.const_mul _) fun z => ?_
        exact mul_le_mul_of_nonneg_right (sum_psi0_sq_le_ovlNum hR0 hcη_large hF hδ s z)
          (sq_nonneg _)
    _ = C_loc_sq * (ovlNum : ℝ) * ‖G_maj‖ ^ 2 := by
        rw [integral_const_mul, hG_sq_eq]; ring
    _ ≤ C_loc_sq * (ovlNum : ℝ) * (C_M * (2 / (a ^ 2 * R)) * (√6 * ‖u‖)) ^ 2 :=
        mul_le_mul_of_nonneg_left hG_sq_le (by positivity)
    _ = Co ^ 2 * ‖u‖ ^ 2 / R ^ 2 := by
        have hCosq : Co ^ 2 = C_loc_sq * (ovlNum : ℝ) * 6 * C_M ^ 2 * (2 / a ^ 2) ^ 2 := by
          dsimp only [Co]
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [hCosq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        field_simp [hR0.ne', ha_pos.ne']; ring

end FarBoxH1Sum

end MathlibExt.Analysis.Scattering.NormalCutFarBoxH13D
