/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NormalCutGlobalSchur3D

/-!
# Far-Box Kernel Decay and Derivative Bounds (`NormalCutFarDecay3D`, Hook 2 Parts A–D)

WIP scratch draft (uncompiled, `0 sorry`): Hook 2 Parts A–D (`sec3a`–`sec3f`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NormalCutFarDecay3D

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

/-! ### Hook 2 Part A: `ntPsi_eq_of_goodNormal`, Box Scale Separation, and `majKernelCut` Schur Engine -/

section FarSchurSetup

variable {K : ChartClass}

/-- Uniqueness of `GoodNormal`: any two `GoodNormal` operators for the same `(c, F, fam, W)` are
equal, so `ntPsi K (wtPsi K) c F fam = T` whenever `GoodNormal c F fam (wtPsi K c F) T`. -/
private lemma ntPsi_eq_of_goodNormal {c : ChartAt K} {F : ℝ} {fam : CurveFamily c.ch}
    {T : c.ch.L2F K.r →L[ℂ] c.ch.L2F K.r} (hT : GoodNormal c F fam (wtPsi K c F) T) :
    ntPsi K (wtPsi K) c F fam = T := by
  have hex : ∃ T₀, GoodNormal c F fam (wtPsi K c F) T₀ := ⟨T, hT⟩
  have hdef : ntPsi K (wtPsi K) c F fam = hex.choose := by
    unfold ntPsi; exact dif_pos hex
  rw [hdef]
  ext1 f
  refine Lp.ext ?_
  have h1 := hex.choose_spec f (f : E3 → Sym6) Filter.EventuallyEq.rfl
  have h2 := hT f (f : E3 → Sym6) Filter.EventuallyEq.rfl
  exact h1.trans h2.symm

/-- Height threshold `etaFar D hDR pkg R` for Hook 2 at scale `R ≥ 4`: ensures
`c.η ≤ min (etaGlobalSchur D hDR pkg) (etaLarge K R)` plus `x_j * R` small enough that
`xc` and `ρc` vary by at most a factor of `2` across `boxSet (4 * R)`. -/
private def etaFar (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁) (pkg : CapExpPkg K)
    (R : ℝ) : ℝ :=
  min (min (etaGlobalSchur D hDR pkg) (etaLarge K R))
    (min (NormalCutFlowKernel3D.etaZeta D)
      (1 / (64 * (1 + K.l₂) * (1 + rhoHi K / K.rlo) * (R + 1))))

private lemma etaFar_pos (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁) (pkg : CapExpPkg K)
    {R : ℝ} (hR : 0 < R) : 0 < etaFar D hDR pkg R := by
  unfold etaFar
  have h1 := etaGlobalSchur_pos D hDR pkg
  have h2 := etaLarge_pos (K := K) hR
  have h3 := NormalCutFlowKernel3D.etaZeta_pos D
  have hl := K.l₂_pos; have hr := K.rlo_pos; have hρ := rhoHi_pos K
  exact lt_min (lt_min h1 h2) (lt_min h3 (by positivity))

private lemma etaFar_le_etaLarge (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) (R : ℝ) : etaFar D hDR pkg R ≤ etaLarge K R :=
  (min_le_left _ _).trans (min_le_right _ _)

private lemma etaFar_le_globalSchur (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) (R : ℝ) : etaFar D hDR pkg R ≤ etaGlobalSchur D hDR pkg :=
  (min_le_left _ _).trans (min_le_left _ _)

/-- On `Z ∈ boxSet (4 * R)` with `c.η ≤ etaFar D hDR pkg R`, `xc (B_j.map Z)` and `ρc (B_j.map Z)`
stay within a factor of `2` of `xc (P.ctr j)` and `ρc (P.ctr j)`. -/
private lemma box_xc_ρc_equiv (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) {R : ℝ} (hR : 4 ≤ R) {c : ChartAt K} (hη : c.η ≤ etaFar D hDR pkg R)
    {F : ℝ} (hF : 1 ≤ F) {δ : ℝ}
    (j : (familyR c (lt_of_lt_of_le (by norm_num) hR)
      (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ).ι)
    {Z : E3} (hZ : Z ∈ boxSet (4 * R)) :
    let hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
    let P := familyR c hR0 (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ
    let p := P.ctr j
    let z := (P.box j).B.map Z
    (1 / 2 : ℝ) * xc c.rr c.d c.η p ≤ xc c.rr c.d c.η z ∧
    xc c.rr c.d c.η z ≤ 2 * xc c.rr c.d c.η p ∧
    (1 / 2 : ℝ) * ρc c.rr c.d c.η p ≤ ρc c.rr c.d c.η z ∧
    ρc c.rr c.d c.η z ≤ 2 * ρc c.rr c.d c.η p ∧
    xc c.rr c.d c.η p * R ≤ 1 / 64 := by
  intro hR0 P p z
  have hη_gs : c.η ≤ etaGlobalSchur D hDR pkg := hη.trans (etaFar_le_globalSchur D hDR pkg R)
  have hηKB : c.η ≤ min (etaKernel D hDR pkg) (etaBend D) :=
    (hη_gs.trans (min_le_left _ _)).trans (min_le_left _ _)
  obtain ⟨_, hreg, _⟩ := cap_chart_bounds D hDR pkg hηKB
  have hp_mem : p ∈ c.ch.region := j.2.1
  obtain ⟨hxp, hxp_le, hρp_lo, hρp_hi⟩ := hreg p hp_mem
  have hρp_pos : 0 < ρc c.rr c.d c.η p := by have := K.rlo_pos; linarith
  have hη_small : c.η ≤ 1 / (64 * (1 + K.l₂) * (1 + rhoHi K / K.rlo) * (R + 1)) :=
    hη.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hl := K.l₂_pos; have hr := K.rlo_pos; have hρ := rhoHi_pos K
  have hxpR : xc c.rr c.d c.η p * R ≤ 1 / 64 := by
    have h1 := (le_div_iff₀ (by positivity :
      (0 : ℝ) < 64 * (1 + K.l₂) * (1 + rhoHi K / K.rlo) * (R + 1))).1 hη_small
    have h2 : 1 ≤ 1 + rhoHi K / K.rlo := by have : 0 ≤ rhoHi K / K.rlo := by positivity; linarith
    have h3 : (1 + K.l₂) * c.η * R ≤ 1 / 64 := by nlinarith [c.η_pos]
    nlinarith
  have hz0_eq : z 0 - p 0 = (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) * Z 0 := by
    have hmap := MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily.box_map P j
    have hz' : z = polarBox c.rr c.d c.η p Z := by dsimp only [z, p]; rw [hmap]
    rw [hz']; unfold polarBox scale; simp
  have hZ0 : |Z 0| ≤ 4 * R := hZ 0
  have hdz_le : |z 0 - p 0| ≤ (1 / 16 : ℝ) * (xc c.rr c.d c.η p / ρc c.rr c.d c.η p) := by
    rw [hz0_eq, abs_mul, abs_of_pos (by positivity : 0 < xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)]
    calc xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p * |Z 0|
        ≤ xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p * (4 * R) :=
          mul_le_mul_of_nonneg_left hZ0 (by positivity)
      _ = 4 * (xc c.rr c.d c.η p * R) * (xc c.rr c.d c.η p / ρc c.rr c.d c.η p) := by ring
      _ ≤ 4 * (1 / 64) * (xc c.rr c.d c.η p / ρc c.rr c.d c.η p) := by gcongr
      _ = (1 / 16 : ℝ) * (xc c.rr c.d c.η p / ρc c.rr c.d c.η p) := by ring
  have hxp_ρ : xc c.rr c.d c.η p / ρc c.rr c.d c.η p ≤ 1 := by
    rw [div_le_one hρp_pos]
    unfold xc ρc
    have hs0 := c.s₀_pos
    nlinarith [Real.exp_pos (p 0)]
  have hdz_half : |z 0 - p 0| ≤ 1 / 16 := hdz_le.trans (by nlinarith)
  have hexp_diff : |rexp (z 0 - p 0) - 1| ≤ 2 * |z 0 - p 0| := by
    have h1 := Real.abs_exp_sub_one_le (x := z 0 - p 0) (by linarith)
    linarith
  have hxc_diff : |xc c.rr c.d c.η z - xc c.rr c.d c.η p| ≤ (1 / 8 : ℝ) * xc c.rr c.d c.η p := by
    have heq : xc c.rr c.d c.η z - xc c.rr c.d c.η p =
        ρc c.rr c.d c.η p * (rexp (z 0 - p 0) - 1) := by
      unfold xc ρc; rw [Real.exp_sub, mul_sub, mul_one]
      field_simp [(Real.exp_pos (p 0)).ne']; ring
    rw [heq, abs_mul, abs_of_pos hρp_pos]
    calc ρc c.rr c.d c.η p * |rexp (z 0 - p 0) - 1|
        ≤ ρc c.rr c.d c.η p * (2 * |z 0 - p 0|) := mul_le_mul_of_nonneg_left hexp_diff hρp_pos.le
      _ ≤ ρc c.rr c.d c.η p * (2 * ((1 / 16 : ℝ) * (xc c.rr c.d c.η p / ρc c.rr c.d c.η p))) := by
          gcongr
      _ = (1 / 8 : ℝ) * xc c.rr c.d c.η p := by field_simp [hρp_pos.ne']; ring
  have hρ_diff : |ρc c.rr c.d c.η z - ρc c.rr c.d c.η p| ≤ (1 / 8 : ℝ) * ρc c.rr c.d c.η p := by
    have heq : ρc c.rr c.d c.η z - ρc c.rr c.d c.η p =
        ρc c.rr c.d c.η p * (rexp (z 0 - p 0) - 1) := by
      unfold ρc; rw [Real.exp_sub, mul_sub, mul_one]
      field_simp [(Real.exp_pos (p 0)).ne']; ring
    rw [heq, abs_mul, abs_of_pos hρp_pos]
    calc ρc c.rr c.d c.η p * |rexp (z 0 - p 0) - 1|
        ≤ ρc c.rr c.d c.η p * (2 * |z 0 - p 0|) := mul_le_mul_of_nonneg_left hexp_diff hρp_pos.le
      _ ≤ ρc c.rr c.d c.η p * (2 * (1 / 16)) := by gcongr
      _ = (1 / 8 : ℝ) * ρc c.rr c.d c.η p := by ring
  obtain ⟨hxc_lo, hxc_hi⟩ := abs_le.1 hxc_diff
  obtain ⟨hρ_lo, hρ_hi⟩ := abs_le.1 hρ_diff
  exact ⟨by linarith, by linarith, by linarith, by linarith, hxpR⟩

/-- Uniform constant `farSepConst K pkg > 0` such that `Z ∈ boxSet R`, `y ∉ nbrSet c R B_j`, and
`|cylL v| < 1 / 4` imply `dscLaunch pkg c (B_j.map Z) y ≥ farSepConst K pkg * √R`. -/
private def farSepConst (K : ChartClass) (pkg : CapExpPkg K) : ℝ :=
  let C_z0 := 1 / (2 * K.rlo) + 2 * (pkg.M₂ + pkg.M₃)
  let a := 3 / (4 * C_z0 * rhoHi K)
  min (3 / 4) (min (a / 2) (√(a / 2)))

private lemma farSepConst_pos (K : ChartClass) (pkg : CapExpPkg K) : 0 < farSepConst K pkg := by
  unfold farSepConst
  have := K.rlo_pos; have := rhoHi_pos K; have := pkg.hM₂; have := pkg.hM₃
  refine lt_min (by norm_num) (lt_min (by positivity) (by positivity))

/-- **Far box separation**: for `R ≥ 4`, `c.η ≤ etaFar D hDR pkg R`, `Z ∈ boxSet R`,
`y ∈ c.ch.region \ nbrSet c R B_j`, if `cylS v > 0` and `|cylL v| < 1 / 4` then
`farSepConst K pkg * √R ≤ dscLaunch pkg c (B_j.map Z) y`. -/
private lemma dscLaunch_ge_sqrt_R_of_not_nbrSet (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) {R : ℝ} (hR : 4 ≤ R) {c : ChartAt K} (hη : c.η ≤ etaFar D hDR pkg R)
    {F : ℝ} (hF : 1 ≤ F) {δ : ℝ}
    (j : (familyR c (lt_of_lt_of_le (by norm_num) hR)
      (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ).ι)
    {Z y : E3} (hZ : Z ∈ boxSet R) (hy : y ∈ c.ch.region)
    (hy_far : y ∉ nbrSet c R ((familyR c (lt_of_lt_of_le (by norm_num) hR)
      (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ).box j).B) :
    let hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
    let P := familyR c hR0 (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ
    let z := (P.box j).B.map Z
    let v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η z)) (psiAt pkg c z y)
    0 < LaunchKernelCoV3D.cylS v → |LaunchKernelCoV3D.cylL v| < 1 / 4 →
      farSepConst K pkg * √R ≤ LaunchKernelCoV3D.cylS v ∧
        farSepConst K pkg * √R ≤ dscLaunch pkg c z y := by
  intro hR0 P z v hs_pos hl_lt
  have hZ4 : Z ∈ boxSet (4 * R) := fun k => (hZ k).trans (by linarith)
  have heq_box := box_xc_ρc_equiv D hDR pkg hR hη hF j hZ4
  have hη_gs : c.η ≤ etaGlobalSchur D hDR pkg := hη.trans (etaFar_le_globalSchur D hDR pkg R)
  have hηD : c.η ≤ etaGlobalDecay D hDR pkg := hη_gs.trans (min_le_left _ _)
  have hηKB : c.η ≤ min (etaKernel D hDR pkg) (etaBend D) := hηD.trans (min_le_left _ _)
  obtain ⟨_, hreg, _⟩ := cap_chart_bounds D hDR pkg hηKB
  have hz_mem : z ∈ c.ch.region := (P.place j).1 Z hZ
  obtain ⟨hxz_pos, _, _, _⟩ := hreg z hz_mem
  obtain ⟨hxp_pos, _, _, hρp_hi⟩ := hreg (P.ctr j) j.2.1
  have hρp_pos : 0 < ρc c.rr c.d c.η (P.ctr j) := by
    have := (hreg (P.ctr j) j.2.1).2.2.1; have := K.rlo_pos; linarith
  -- Recover ray geometry from `exp_ray_second_order` (depends ONLY on `|cylL v| < 1 / 4`!)
  set d := scale c.rr c.d c.η z
  set s := LaunchKernelCoV3D.cylS v
  set q := LaunchKernelCoV3D.launchCoord d (psiAt pkg c z) y
  have hd_ne : ∀ idx : Fin 3, d idx ≠ 0 := fun idx =>
    PolarCapScatChart3D.scale_ne_zero c.s₀_pos hxz_pos.ne' idx
  have hv_re : KernelToBox3D.diagLin d v = psiAt pkg c z y := by
    ext idx; simp [v, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv,
      mul_inv_cancel_left₀ (hd_ne idx)]
  have hpsi_q : psiAt pkg c z y = q.2.2 • KernelToBox3D.diagLin d
      (LaunchSphereCoV3D.lv q.2.1 q.1) := by
    rw [← hv_re, ← map_smul]; congr 1
    exact (cylS_smul_lv_cylInv hs_pos.ne').symm
  have hray := exp_ray_second_order D hDR pkg hηD hz_mem hy hl_lt hpsi_q
  have hs_le_dsc : s ≤ dscLaunch pkg c z y := by
    unfold dscLaunch
    have hv1 : (psiAt pkg c z y 1 / d 1) = v 1 := by
      simp [v, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
    have hv2 : (psiAt pkg c z y 2 / d 2) = v 2 := by
      simp [v, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
    change s ≤ |psiAt pkg c z y 0 / d 0| + √((psiAt pkg c z y 1 / d 1) ^ 2 +
      (psiAt pkg c z y 2 / d 2) ^ 2)
    rw [hv1, hv2]
    have : √(v 1 ^ 2 + v 2 ^ 2) = s := rfl
    rw [this]; linarith [abs_nonneg (psiAt pkg c z y 0 / d 0)]
  -- Since `y ∉ nbrSet c R (P.box j).B`, `Y := (P.box j).B.inv y ∉ boxSet (4 * R)`!
  set Y : E3 := (P.box j).B.inv y
  have hY_not : Y ∉ boxSet (4 * R) := fun hmem =>
    hy_far ⟨Y, hmem, AffBox.map_inv' (P.box j).B y⟩
  have hex_k : ∃ k : Fin 3, 4 * R < |Y k| := by
    by_contra hall; push Not at hall; exact hY_not hall
  obtain ⟨k, hk⟩ := hex_k
  have hdiff_k : 3 * R < |Y k - Z k| := by
    have h1 := abs_sub_abs_le_abs_sub (Y k) (Z k)
    have h2 : |Z k| ≤ R := hZ k
    linarith
  have hmap_j := MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily.box_map P j
  have hy_eq : y = polarBox c.rr c.d c.η (P.ctr j) Y := by
    rw [← hmap_j]; exact (AffBox.map_inv' (P.box j).B y).symm
  have hz_eq : z = polarBox c.rr c.d c.η (P.ctr j) Z := by
    dsimp only [z]; rw [hmap_j]
  have hyz_lat : √((z 1 - y 1) ^ 2 + (z 2 - y 2) ^ 2) ≤ 2 * xc c.rr c.d c.η z * s := by
    have h1 := hray.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    simpa [q, abs_of_pos hs_pos] using h1
  have hyz_0 : |y 0 - z 0| ≤
      (1 / (2 * K.rlo) + 2 * (pkg.M₂ + pkg.M₃)) * xc c.rr c.d c.η z ^ 2 * (s + s ^ 2) := by
    have h1 := hray.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simpa [q, abs_of_pos hs_pos] using h1
  set C_z0 := 1 / (2 * K.rlo) + 2 * (pkg.M₂ + pkg.M₃)
  have hCz0 : 0 < C_z0 := by have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃; positivity
  have hsqrtR : 2 ≤ √R := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hR_ge_sqrt : √R ≤ R := by
    have : √R * 1 ≤ √R * √R := by nlinarith
    rwa [Real.mul_self_sqrt (by linarith), mul_one] at this
  have hs_ge : farSepConst K pkg * √R ≤ s := by
    fin_cases k
    · -- `k = 0`: `|y 0 - z 0| = (x_p² / ρ_p) * |Y 0 - Z 0| > 3 * R * (x_p² / ρ_p)`
      have h0_eq : y 0 - z 0 = (xc c.rr c.d c.η (P.ctr j) ^ 2 / ρc c.rr c.d c.η (P.ctr j)) *
          (Y 0 - Z 0) := by
        rw [hy_eq, hz_eq]; unfold polarBox scale; simp; ring
      have h0_gt : 3 * R * (xc c.rr c.d c.η (P.ctr j) ^ 2 / ρc c.rr c.d c.η (P.ctr j)) <
          |y 0 - z 0| := by
        rw [h0_eq, abs_mul, abs_of_pos (by positivity :
          0 < xc c.rr c.d c.η (P.ctr j) ^ 2 / ρc c.rr c.d c.η (P.ctr j))]
        have := mul_lt_mul_of_pos_left hdiff_k
          (by positivity : 0 < xc c.rr c.d c.η (P.ctr j) ^ 2 / ρc c.rr c.d c.η (P.ctr j))
        linarith
      have hxz2 : xc c.rr c.d c.η z ^ 2 ≤ 4 * xc c.rr c.d c.η (P.ctr j) ^ 2 := by
        nlinarith [heq_box.2.1, hxz_pos, hxp_pos]
      have hss_gt : 3 / (4 * C_z0 * rhoHi K) * R ≤ s + s ^ 2 := by
        have h1 : 3 * R / ρc c.rr c.d c.η (P.ctr j) ≤ 4 * C_z0 * (s + s ^ 2) := by
          have h2 : 3 * R * (xc c.rr c.d c.η (P.ctr j) ^ 2 / ρc c.rr c.d c.η (P.ctr j)) ≤
              C_z0 * (4 * xc c.rr c.d c.η (P.ctr j) ^ 2) * (s + s ^ 2) :=
            h0_gt.le.trans (hyz_0.trans (by gcongr))
          have hx2p : 0 < xc c.rr c.d c.η (P.ctr j) ^ 2 := sq_pos_of_pos hxp_pos
          have h3 : xc c.rr c.d c.η (P.ctr j) ^ 2 * (3 * R / ρc c.rr c.d c.η (P.ctr j)) ≤
              xc c.rr c.d c.η (P.ctr j) ^ 2 * (4 * C_z0 * (s + s ^ 2)) := by linarith
          exact le_of_mul_le_mul_left h3 hx2p
        have h2 : 3 * R / rhoHi K ≤ 3 * R / ρc c.rr c.d c.η (P.ctr j) :=
          div_le_div_of_nonneg_left (by positivity) hρp_pos hρp_hi
        have h3 : 3 * R / rhoHi K ≤ 4 * C_z0 * (s + s ^ 2) := h2.trans h1
        rw [mul_div_assoc', div_le_iff₀ (by have := rhoHi_pos K; positivity)]
        have := (div_le_iff₀ (rhoHi_pos K)).1 h3
        linarith
      set a := 3 / (4 * C_z0 * rhoHi K)
      have ha_pos : 0 < a := by have := rhoHi_pos K; positivity
      by_cases hs1 : s ≤ 1
      · have h1 : a * R ≤ 2 * s := by nlinarith [hs_pos]
        have h2 : farSepConst K pkg ≤ a / 2 :=
          (min_le_right _ _).trans (min_le_left _ _)
        calc farSepConst K pkg * √R ≤ (a / 2) * √R := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
          _ ≤ (a / 2) * R := mul_le_mul_of_nonneg_left hR_ge_sqrt (by positivity)
          _ ≤ s := by linarith
      · push Not at hs1
        have h1 : a * R ≤ 2 * s ^ 2 := by nlinarith
        have h2 : √(a / 2) * √R ≤ s := by
          rw [← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_iff.2 ⟨hs_pos.le, by linarith⟩
        have h3 : farSepConst K pkg ≤ √(a / 2) :=
          (min_le_right _ _).trans (min_le_right _ _)
        exact (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)).trans h2
    · -- `k = 1`: `|y 1 - z 1| = x_p * |Y 1 - Z 1| > 3 * R * x_p`
      have h1_eq : y 1 - z 1 = xc c.rr c.d c.η (P.ctr j) * (Y 1 - Z 1) := by
        rw [hy_eq, hz_eq]; unfold polarBox scale; simp; ring
      have h1_gt : 3 * R * xc c.rr c.d c.η (P.ctr j) < |y 1 - z 1| := by
        rw [h1_eq, abs_mul, abs_of_pos hxp_pos]; nlinarith
      have hle_lat : |y 1 - z 1| ≤ √((z 1 - y 1) ^ 2 + (z 2 - y 2) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (z 2 - y 2)]
      have hs_gt : (3 / 4 : ℝ) * R ≤ s := by
        have h2 : 3 * R * xc c.rr c.d c.η (P.ctr j) ≤ 4 * xc c.rr c.d c.η (P.ctr j) * s := by
          have := heq_box.2.1; nlinarith [h1_gt.le, hle_lat, hyz_lat, hs_pos]
        nlinarith [hxp_pos]
      calc farSepConst K pkg * √R ≤ (3 / 4 : ℝ) * √R :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
        _ ≤ (3 / 4 : ℝ) * R := mul_le_mul_of_nonneg_left hR_ge_sqrt (by norm_num)
        _ ≤ s := hs_gt
    · -- `k = 2`: `|y 2 - z 2| = x_p * |Y 2 - Z 2| > 3 * R * x_p`
      have h2_eq : y 2 - z 2 = xc c.rr c.d c.η (P.ctr j) * (Y 2 - Z 2) := by
        rw [hy_eq, hz_eq]; unfold polarBox scale; simp; ring
      have h2_gt : 3 * R * xc c.rr c.d c.η (P.ctr j) < |y 2 - z 2| := by
        rw [h2_eq, abs_mul, abs_of_pos hxp_pos]; nlinarith
      have hle_lat : |y 2 - z 2| ≤ √((z 1 - y 1) ^ 2 + (z 2 - y 2) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (z 1 - y 1)]
      have hs_gt : (3 / 4 : ℝ) * R ≤ s := by
        have h2 : 3 * R * xc c.rr c.d c.η (P.ctr j) ≤ 4 * xc c.rr c.d c.η (P.ctr j) * s := by
          have := heq_box.2.1; nlinarith [h2_gt.le, hle_lat, hyz_lat, hs_pos]
        nlinarith [hxp_pos]
      calc farSepConst K pkg * √R ≤ (3 / 4 : ℝ) * √R :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
        _ ≤ (3 / 4 : ℝ) * R := mul_le_mul_of_nonneg_left hR_ge_sqrt (by norm_num)
        _ ≤ s := hs_gt
  exact ⟨hs_ge, hs_ge.trans hs_le_dsc⟩

/-- Universal far majorant kernel on `c.ch.measureF 0` with decay rate `c_dec / 2` and threshold
`s₀ ≥ 0`: dominates BOTH `kernelTrue` and ALL THREE `Z_k`-derivatives `∂_{Z_k} (sT · φ · kernelTrue)`. -/
private def majKernelCut (D : MetricTrueFamData K) (pkg : CapExpPkg K) (c : ChartAt K)
    (F s₀ : ℝ) (p : E3 × E3) : ℂ :=
  let c_dec := √(F * famMD D) / 8
  let v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
    (psiAt pkg c p.1 p.2)
  if p.1 ∈ c.ch.region ∧ p.2 ∈ c.ch.region ∧ 0 < LaunchKernelCoV3D.cylS v ∧
      |LaunchKernelCoV3D.cylL v| < 1 / 4 ∧ s₀ ≤ dscLaunch pkg c p.1 p.2 then
    (((ρc c.rr c.d c.η p.1 / xc c.rr c.d c.η p.1 ^ 4) *
      (if 2 * xc c.rr c.d c.η p.1 < xc c.rr c.d c.η p.2 then
        rexp (-F / (4 * xc c.rr c.d c.η p.1)) else 1) *
      rexp (-(c_dec / 2) * dscLaunch pkg c p.1 p.2) / dscLaunch pkg c p.1 p.2 ^ 2 *
      xc c.rr c.d c.η p.2 ^ 4 : ℝ) : ℂ)
  else 0

end FarSchurSetup

/-! ### Hook 2 Part B: `isSchurKernel_majKernelCut` (100% Zero-`sorry`) -/

section FarSchurMaj

variable {K : ChartClass}

/-- Measurability of `majKernelCut D pkg c F s₀`. -/
private lemma measurable_majKernelCut (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) {c : ChartAt K} (hη : c.η ≤ etaGlobalDecay D hDR pkg) (F s₀ : ℝ) :
    Measurable (majKernelCut D pkg c F s₀) := by
  have hreg_open : IsOpen c.ch.region :=
    (isOpen_lt continuous_const (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous).inter
      (isOpen_lt (PolarCapScatChart3D.contDiff_Ψ (n := 0)).continuous.norm continuous_const)
  have hreg_m : MeasurableSet c.ch.region := hreg_open.measurableSet
  have hηKB : c.η ≤ min (etaKernel D hDR pkg) (etaBend D) := hη.trans (min_le_left _ _)
  have hη_pkg : c.η ≤ pkg.η₁ :=
    (hηKB.trans (min_le_left _ _)).trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  have hpsi_m : Measurable fun p : E3 × E3 => psiAt pkg c p.1 p.2 :=
    measurable_psiAt_prod pkg c hη_pkg
  have hsc_m : ∀ idx : Fin 3, Measurable fun z : E3 => scale c.rr c.d c.η z idx := fun idx => by
    fin_cases idx
    · exact ((PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.pow 2).measurable.div
        (PolarCapScatChart3D.contDiff_ρc (n := 0)).continuous.measurable
    · exact (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.measurable
    · exact (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.measurable
  have hv_m : Measurable fun p : E3 × E3 =>
      KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
        (psiAt pkg c p.1 p.2) := by
    have hcont : Continuous (WithLp.toLp (p := (2 : ℝ≥0∞)) : (Fin 3 → ℝ) → E3) :=
      PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)
    refine hcont.measurable.comp (measurable_pi_lambda _ fun idx => ?_)
    have heq : (fun p : E3 × E3 => (KernelToBox3D.diagLin
        (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1)) (psiAt pkg c p.1 p.2)) idx) =
        fun p : E3 × E3 => (scale c.rr c.d c.η p.1 idx)⁻¹ * psiAt pkg c p.1 p.2 idx := by
      ext p; simp [KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv]
    rw [heq]
    exact ((hsc_m idx).comp measurable_fst).inv.mul
      ((EuclideanSpace.proj idx).continuous.measurable.comp hpsi_m)
  have hs_m : Measurable fun p : E3 × E3 => LaunchKernelCoV3D.cylS
      (KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
        (psiAt pkg c p.1 p.2)) := by
    unfold LaunchKernelCoV3D.cylS
    exact (((EuclideanSpace.proj (1 : Fin 3)).continuous.measurable.comp hv_m).pow_const 2 |>.add
      (((EuclideanSpace.proj (2 : Fin 3)).continuous.measurable.comp hv_m).pow_const 2)).sqrt
  have hl_m : Measurable fun p : E3 × E3 => LaunchKernelCoV3D.cylL
      (KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1))
        (psiAt pkg c p.1 p.2)) := by
    unfold LaunchKernelCoV3D.cylL
    exact ((EuclideanSpace.proj (0 : Fin 3)).continuous.measurable.comp hv_m).div hs_m
  have hdsc_m : Measurable fun p : E3 × E3 => dscLaunch pkg c p.1 p.2 :=
    measurable_dscLaunch_prod pkg c hη_pkg
  have hcond : MeasurableSet {p : E3 × E3 | p.1 ∈ c.ch.region ∧ p.2 ∈ c.ch.region ∧
      0 < LaunchKernelCoV3D.cylS (KernelToBox3D.diagLin
        (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1)) (psiAt pkg c p.1 p.2)) ∧
      |LaunchKernelCoV3D.cylL (KernelToBox3D.diagLin
        (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η p.1)) (psiAt pkg c p.1 p.2))| < 1 / 4 ∧
      s₀ ≤ dscLaunch pkg c p.1 p.2} :=
    (measurable_fst hreg_m).inter ((measurable_snd hreg_m).inter
      ((measurableSet_lt measurable_const hs_m).inter
        ((measurableSet_lt hl_m.abs measurable_const).inter
          (measurableSet_le measurable_const hdsc_m))))
  have hxc1 : Measurable fun p : E3 × E3 => xc c.rr c.d c.η p.1 :=
    (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.measurable.comp measurable_fst
  have hxc2 : Measurable fun p : E3 × E3 => xc c.rr c.d c.η p.2 :=
    (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.measurable.comp measurable_snd
  have hρ1 : Measurable fun p : E3 × E3 => ρc c.rr c.d c.η p.1 :=
    (PolarCapScatChart3D.contDiff_ρc (n := 0)).continuous.measurable.comp measurable_fst
  have hstep : Measurable fun p : E3 × E3 =>
      if 2 * xc c.rr c.d c.η p.1 < xc c.rr c.d c.η p.2 then
        rexp (-F / (4 * xc c.rr c.d c.η p.1)) else 1 :=
    Measurable.ite (measurableSet_lt (hxc1.const_mul 2) hxc2)
      (Real.continuous_exp.measurable.comp (measurable_const.div (hxc1.const_mul 4)))
      measurable_const
  have hbody : Measurable fun p : E3 × E3 =>
      (((ρc c.rr c.d c.η p.1 / xc c.rr c.d c.η p.1 ^ 4) *
        (if 2 * xc c.rr c.d c.η p.1 < xc c.rr c.d c.η p.2 then
          rexp (-F / (4 * xc c.rr c.d c.η p.1)) else 1) *
        rexp (-(√(F * famMD D) / 8 / 2) * dscLaunch pkg c p.1 p.2) /
          dscLaunch pkg c p.1 p.2 ^ 2 *
        xc c.rr c.d c.η p.2 ^ 4 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      ((((hρ1.div (hxc1.pow_const 4)).mul hstep).mul
        (Real.continuous_exp.measurable.comp (hdsc_m.const_mul _))).div (hdsc_m.pow_const 2) |>.mul
        (hxc2.pow_const 4))
  exact Measurable.ite hcond hbody measurable_const

/-- **Row & column `IsSchurKernel` bound for `majKernelCut D pkg c F s₀`** on `c.ch.measureF 0`:
with decay rate `c_dec / 4 = √(F · famMD D) / 32` and `s₀`-independent prefactor `C_M(D, pkg, F)`. -/
private lemma isSchurKernel_majKernelCut (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) {F : ℝ} (hF : 1 ≤ F) :
    let c_dec := √(F * famMD D) / 8
    ∃ C_M : ℝ, 0 < C_M ∧
      ∀ (c : ChartAt K), c.η ≤ etaGlobalSchur D hDR pkg →
        ∀ (s₀ : ℝ), 0 ≤ s₀ →
          BukhgeimCauchyTransform2D.IsSchurKernel (c.ch.measureF 0)
            (majKernelCut D pkg c F s₀)
            (Real.toNNReal (C_M * rexp (-(c_dec / 4) * s₀))) := by
  intro c_dec
  have hF0 : 0 < F := one_pos.trans_le hF
  have hκ_pos : 0 < famMD D := famMD_pos D
  have hc_dec : 0 < c_dec := by positivity
  set C_z0 := 1 / (2 * K.rlo) + 2 * (pkg.M₂ + pkg.M₃)
  set C_row := 80 * π / c_dec
  set a_col := c_dec / 16
  have ha_col : 0 < a_col := by positivity
  set C_col1 := 256 * rhoHi K * (32 * C_z0) * 64 *
    ((4 + 4 / a_col) ^ 2 + (4 / a_col) ^ 2)
  set C_col2 := 8 * rhoHi K * (4 ^ 8 * (Nat.factorial 8 : ℝ))
  set C_M := max C_row (C_col1 + C_col2) + 1
  have hCM_pos : 0 < C_M := by
    have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃; positivity
  refine ⟨C_M, hCM_pos, fun c hη s₀ hs₀ => ?_⟩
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
      (min (famMD D / (40 * C_err)) (2 / (303 * (√(famMD D) + 1)))))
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
  have hmeas_k : Measurable (majKernelCut D pkg c F s₀) :=
    measurable_majKernelCut D hDR pkg hηD F s₀
  have hdens_meas : Measurable fun w : E3 => (c.ch.dens 0 w : ℝ≥0∞) := by
    have hw : Measurable fun w : E3 => c.ch.weight 0 w := by
      unfold ScatChart.weight
      exact ((PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.measurable).pow_const _
    exact ENNReal.continuous_coe.measurable.comp
      (Real.continuous_toNNReal.measurable.comp (hw.indicator hreg_meas))
  refine ⟨hmeas_k.aestronglyMeasurable, ?_, ?_⟩
  · -- **ROW BOUND**: via `LaunchKernelCoV3D.integral_twoSheet_eq_launchKernel` + `|det D exp| ≤ 5`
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
      have hlhs_eq : ∫⁻ y, ‖majKernelCut D pkg c F s₀ (z, y)‖ₑ ∂c.ch.measureF 0 =
          ∫⁻ y in c.ch.region, ENNReal.ofReal
            (let v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv d) (psiAt pkg c z y)
             if 0 < LaunchKernelCoV3D.cylS v ∧ |LaunchKernelCoV3D.cylL v| < 1 / 4 ∧
                s₀ ≤ dscLaunch pkg c z y then
               (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                 (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                   rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) *
                 rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2
             else 0) := by
        unfold ScatChart.measureF
        rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas
          (hmeas_k.comp (measurable_const.prodMk measurable_id)).enorm]
        rw [← lintegral_indicator hreg_meas]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ c.ch.region
        · rw [Set.indicator_of_mem hy]
          set v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv d) (psiAt pkg c z y)
          by_cases hcond : 0 < LaunchKernelCoV3D.cylS v ∧ |LaunchKernelCoV3D.cylL v| < 1 / 4 ∧
              s₀ ≤ dscLaunch pkg c z y
          · simp only [majKernelCut, hz, hy, hcond, and_self, ite_true]
            have hval_nn : 0 ≤ (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                  rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) *
                rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 := by
              have hρp := PolarCapScatChart3D.ρc_pos c.s₀_pos z
              have hxz := hz.1
              have hstep_nn : 0 ≤ (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                  rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) := by split_ifs <;> positivity
              positivity
            rw [Complex.enorm_real, Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hval_nn,
              abs_of_pos (pow_pos hy.1 4), ← ENNReal.coe_ofNNReal, ← ENNReal.ofReal_eq_coe_nnreal,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h1 := xc_pow_four_mul_dens_zero hy
            calc (c.ch.dens 0 y : ℝ) * (_ * xc c.rr c.d c.η y ^ 4)
                = _ * (xc c.rr c.d c.η y ^ 4 * (c.ch.dens 0 y : ℝ)) := by ring
              _ = _ := by rw [h1, mul_one]
          · simp [majKernelCut, hz, hy, hcond]
        · rw [Set.indicator_of_notMem hy]
          have h0 : c.ch.dens 0 y = 0 := by simp [ScatChart.dens, Set.indicator_of_notMem hy]
          simp [h0]
      rw [hlhs_eq]
      let A : ℝ × ℝ × ℝ → ℝ := fun q =>
        if |q.2.1| < 1 / 4 ∧ (4 / 5 : ℝ) * s₀ ≤ |q.2.2| then
          5 * rexp (-(c_dec / 2) * |q.2.2|)
        else 0
      have hA_meas : Measurable A :=
        Measurable.ite
          ((measurableSet_lt measurable_snd.fst.abs measurable_const).inter
            (measurableSet_le measurable_const measurable_snd.snd.abs))
          ((Real.continuous_exp.measurable.comp
            (measurable_snd.snd.abs.const_mul (-(c_dec / 2)))).const_mul 5)
          measurable_const
      have hbox_dom : IntegrableOn (fun q : ℝ × ℝ × ℝ =>
            5 * rexp (-(c_dec / 4) * s₀) * rexp (-(c_dec / 8) * |q.2.2|))
          (Ioo (-π) π ×ˢ (Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ univ)) volume := by
        have hs_int : Integrable (fun s : ℝ =>
            5 * rexp (-(c_dec / 4) * s₀) * rexp (-(c_dec / 8) * |s|)) volume :=
          (integrable_exp_neg_mul_abs (by positivity : 0 < c_dec / 8)).const_mul _
        have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-π) π) volume :=
          integrableOn_const (by simp [Real.volume_Ioo])
        have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-1 / 4 : ℝ) (1 / 4)) volume :=
          integrableOn_const (by simp [Real.volume_Ioo])
        simpa only [one_mul] using h1.prod_mul (h2.prod_mul hs_int.integrableOn)
      have hA_le_dom : ∀ q : ℝ × ℝ × ℝ,
          A q ≤ (Ioo (-π) π ×ˢ (Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ univ)).indicator
            (fun q => 5 * rexp (-(c_dec / 4) * s₀) * rexp (-(c_dec / 8) * |q.2.2|)) q ∨
          q ∉ LaunchKernelCoV3D.nearDom d ρ₂ := by
        intro q
        by_cases hq : q ∈ LaunchKernelCoV3D.nearDom d ρ₂
        · left
          dsimp only [A]
          split_ifs with hcond
          · have hmem : q ∈ Ioo (-π) π ×ˢ (Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ univ) :=
              ⟨hq.1, abs_lt.1 hcond.1, Set.mem_univ _⟩
            rw [Set.indicator_of_mem hmem]
            have hexp : rexp (-(c_dec / 2) * |q.2.2|) ≤
                rexp (-(c_dec / 4) * s₀) * rexp (-(c_dec / 8) * |q.2.2|) := by
              rw [← Real.exp_add]
              exact Real.exp_le_exp.2 (by nlinarith [hcond.2, abs_nonneg q.2.2, hc_dec])
            nlinarith
          · exact Set.indicator_nonneg (fun _ _ => by positivity) q
        · exact Or.inr hq
      have hA_int : IntegrableOn A (LaunchKernelCoV3D.nearDom d ρ₂) volume := by
        have hdom_all : Integrable ((Ioo (-π) π ×ˢ (Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ univ)).indicator
            (fun q : ℝ × ℝ × ℝ => 5 * rexp (-(c_dec / 4) * s₀) * rexp (-(c_dec / 8) * |q.2.2|))) :=
          hbox_dom.integrable_indicator
            (measurableSet_Ioo.prod (measurableSet_Ioo.prod MeasurableSet.univ))
        refine hdom_all.integrableOn.mono' hA_meas.aestronglyMeasurable
          (ae_restrict_of_forall_mem (LaunchKernelCoV3D.measurableSet_nearDom d ρ₂) fun q hq => ?_)
        have hAnn : 0 ≤ A q := by dsimp only [A]; split_ifs <;> positivity
        rw [Real.norm_of_nonneg hAnn]
        exact (hA_le_dom q).resolve_right (not_not.2 hq)
      have hcov := NormalCutFlowKernel3D.integral_launchAmp_eq_launchKernel D hDR pkg hηKB hz hA_int
      have hpt_le : ∀ y ∈ c.ch.region,
          (let v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv d) (psiAt pkg c z y)
           if 0 < LaunchKernelCoV3D.cylS v ∧ |LaunchKernelCoV3D.cylL v| < 1 / 4 ∧
              s₀ ≤ dscLaunch pkg c z y then
             (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
               (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                 rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) *
               rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2
           else 0) ≤
          LaunchKernelCoV3D.launchKernel d (NormalCutFlowKernel3D.expAt pkg c z)
            (psiAt pkg c z) A y := by
        intro y hy
        set v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv d) (psiAt pkg c z y)
        split_ifs with hcond
        · rcases hcond with ⟨hs_pos, hl_lt, hs0_le⟩
          set s := LaunchKernelCoV3D.cylS v
          have hs_le_dsc : s ≤ dscLaunch pkg c z y := by
            unfold dscLaunch
            have hv1 : psiAt pkg c z y 1 / d 1 = v 1 := by
              simp [v, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
            have hv2 : psiAt pkg c z y 2 / d 2 = v 2 := by
              simp [v, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
            change s ≤ |psiAt pkg c z y 0 / d 0| + √((psiAt pkg c z y 1 / d 1) ^ 2 +
              (psiAt pkg c z y 2 / d 2) ^ 2)
            rw [hv1, hv2]; exact le_add_of_nonneg_left (abs_nonneg _)
          have hdsc_le : dscLaunch pkg c z y ≤ (5 / 4 : ℝ) * s := by
            unfold dscLaunch
            have hv0 : psiAt pkg c z y 0 / d 0 = v 0 := by
              simp [v, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
            have hv1 : psiAt pkg c z y 1 / d 1 = v 1 := by
              simp [v, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
            have hv2 : psiAt pkg c z y 2 / d 2 = v 2 := by
              simp [v, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
            change |psiAt pkg c z y 0 / d 0| + √((psiAt pkg c z y 1 / d 1) ^ 2 +
              (psiAt pkg c z y 2 / d 2) ^ 2) ≤ (5 / 4 : ℝ) * s
            rw [hv0, hv1, hv2]
            have hl_eq : |v 0| / s < 1 / 4 := by
              simpa [LaunchKernelCoV3D.cylL, abs_div, abs_of_pos hs_pos] using hl_lt
            have hv0_le : |v 0| < s / 4 := by rwa [div_lt_iff₀ hs_pos] at hl_eq
            have hs_eq : √(v 1 ^ 2 + v 2 ^ 2) = s := rfl
            rw [hs_eq]; linarith
          have hs_s0 : (4 / 5 : ℝ) * s₀ ≤ s := by linarith
          have hball_psi : psiAt pkg c z y ∈ Metric.ball 0 (NormalCutFlowKernel3D.safeExpRad pkg) := by
            have hyz : ‖y - z‖ < ρ_diam := NormalCutFlowKernel3D.cap_diam_small hρd_pos hηDiam hz hy
            have hρ_le : ρ_diam ≤ pkg.ρψ / 6 := (min_le_left _ _).trans (min_le_right _ _)
            have hyz_ψ : dist y z < pkg.ρψ := by rw [dist_eq_norm]; linarith [pkg.hρψ]
            have hpsi_le : ‖psiAt pkg c z y‖ ≤ 2 * ‖y - z‖ :=
              psiAt_norm_le_two_dist pkg c hη_pkg hz_half hyz_ψ
            rw [Metric.mem_ball, dist_zero_right]
            have hρ_exp : ρ_diam ≤ NormalCutFlowKernel3D.safeExpRad pkg / 4 :=
              (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
            linarith
          have hdet_le5 : |(fderiv ℝ (NormalCutFlowKernel3D.expAt pkg c z)
              (psiAt pkg c z y)).toLinearMap.det| ≤ 5 := by
            have hsub := NormalCutFlowKernel3D.expAt_fderiv_sub_id_le pkg c hη_pkg hz_half hball_psi
            set L := (fderiv ℝ (NormalCutFlowKernel3D.expAt pkg c z) (psiAt pkg c z y)).toLinearMap
            set M := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L
            set E := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
              (fderiv ℝ (NormalCutFlowKernel3D.expAt pkg c z) (psiAt pkg c z y) -
                ContinuousLinearMap.id ℝ E3).toLinearMap
            have hdet_eq : L.det = M.det := (LinearMap.det_toMatrix _ L).symm
            have hE : ∀ a b : Fin 3, |E a b| ≤ 1 / 2 := fun a b => by
              have hEab : E a b = ((fderiv ℝ (NormalCutFlowKernel3D.expAt pkg c z)
                  (psiAt pkg c z y) - ContinuousLinearMap.id ℝ E3)
                  (EuclideanSpace.single b (1 : ℝ))) a := by
                simp [E, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
              rw [hEab]
              refine (BoxModelOwnBend3D.abs_apply_le _ a).trans ?_
              calc _ ≤ ‖fderiv ℝ (NormalCutFlowKernel3D.expAt pkg c z) (psiAt pkg c z y) -
                        ContinuousLinearMap.id ℝ E3‖ * ‖(EuclideanSpace.single b (1 : ℝ) : E3)‖ :=
                      ContinuousLinearMap.le_opNorm _ _
                _ ≤ (1 / 2) * 1 := by simp [EuclideanSpace.norm_single, hsub]
                _ = 1 / 2 := mul_one _
            have hM_eq : ∀ a b : Fin 3, M a b = (if a = b then 1 else 0) + E a b := fun a b => by
              have h1 : M a b = (L (EuclideanSpace.single b (1 : ℝ))) a := by
                simp [M, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
              have h2 : E a b = ((fderiv ℝ (NormalCutFlowKernel3D.expAt pkg c z)
                  (psiAt pkg c z y) - ContinuousLinearMap.id ℝ E3)
                  (EuclideanSpace.single b (1 : ℝ))) a := by
                simp [E, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
              rw [h1, h2]
              simp only [L, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
                ContinuousLinearMap.id_apply, PiLp.sub_apply, EuclideanSpace.single_apply]
              by_cases hab : a = b <;> simp [hab]
            rw [hdet_eq, Matrix.det_fin_three]
            have hm00 : |M 0 0| ≤ 3 / 2 := by
              rw [hM_eq 0 0]; simp only [ite_true]; linarith [abs_add_le (1 : ℝ) (E 0 0), hE 0 0]
            have hm11 : |M 1 1| ≤ 3 / 2 := by
              rw [hM_eq 1 1]; simp only [ite_true]; linarith [abs_add_le (1 : ℝ) (E 1 1), hE 1 1]
            have hm22 : |M 2 2| ≤ 3 / 2 := by
              rw [hM_eq 2 2]; simp only [ite_true]; linarith [abs_add_le (1 : ℝ) (E 2 2), hE 2 2]
            have hm01 : |M 0 1| ≤ 1 / 2 := by rw [hM_eq 0 1]; simpa using hE 0 1
            have hm02 : |M 0 2| ≤ 1 / 2 := by rw [hM_eq 0 2]; simpa using hE 0 2
            have hm10 : |M 1 0| ≤ 1 / 2 := by rw [hM_eq 1 0]; simpa using hE 1 0
            have hm12 : |M 1 2| ≤ 1 / 2 := by rw [hM_eq 1 2]; simpa using hE 1 2
            have hm20 : |M 2 0| ≤ 1 / 2 := by rw [hM_eq 2 0]; simpa using hE 2 0
            have hm21 : |M 2 1| ≤ 1 / 2 := by rw [hM_eq 2 1]; simpa using hE 2 1
            have h6 : |M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
                M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0| ≤
                |M 0 0| * |M 1 1| * |M 2 2| + |M 0 0| * |M 1 2| * |M 2 1| +
                |M 0 1| * |M 1 0| * |M 2 2| + |M 0 1| * |M 1 2| * |M 2 0| +
                |M 0 2| * |M 1 0| * |M 2 1| + |M 0 2| * |M 1 1| * |M 2 0| := by
              have t1 := abs_sub (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 -
                M 0 1 * M 1 0 * M 2 2 + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1)
                (M 0 2 * M 1 1 * M 2 0)
              have t2 := abs_add_le (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 -
                M 0 1 * M 1 0 * M 2 2 + M 0 1 * M 1 2 * M 2 0) (M 0 2 * M 1 0 * M 2 1)
              have t3 := abs_add_le (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 -
                M 0 1 * M 1 0 * M 2 2) (M 0 1 * M 1 2 * M 2 0)
              have t4 := abs_sub (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1)
                (M 0 1 * M 1 0 * M 2 2)
              have t5 := abs_sub (M 0 0 * M 1 1 * M 2 2) (M 0 0 * M 1 2 * M 2 1)
              simp only [abs_mul] at t1 t2 t3 t4 t5
              linarith
            have hbound : |M 0 0| * |M 1 1| * |M 2 2| + |M 0 0| * |M 1 2| * |M 2 1| +
                |M 0 1| * |M 1 0| * |M 2 2| + |M 0 1| * |M 1 2| * |M 2 0| +
                |M 0 2| * |M 1 0| * |M 2 1| + |M 0 2| * |M 1 1| * |M 2 0| ≤ 5 := by
              have h1 : |M 0 0| * |M 1 1| * |M 2 2| ≤ (3 / 2) * (3 / 2) * (3 / 2) := by gcongr
              have h2 : |M 0 0| * |M 1 2| * |M 2 1| ≤ (3 / 2) * (1 / 2) * (1 / 2) := by gcongr
              have h3 : |M 0 1| * |M 1 0| * |M 2 2| ≤ (1 / 2) * (1 / 2) * (3 / 2) := by gcongr
              have h4 : |M 0 1| * |M 1 2| * |M 2 0| ≤ (1 / 2) * (1 / 2) * (1 / 2) := by gcongr
              have h5 : |M 0 2| * |M 1 0| * |M 2 1| ≤ (1 / 2) * (1 / 2) * (1 / 2) := by gcongr
              have h6' : |M 0 2| * |M 1 1| * |M 2 0| ≤ (1 / 2) * (3 / 2) * (1 / 2) := by gcongr
              linarith
            exact h6.trans hbound
          have hstep_le1 : (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
              rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) ≤ 1 := by
            split_ifs
            · exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith)
                (by have := hz.1; positivity))
            · exact le_rfl
          have hd_prod : |d 0 * d 1 * d 2|⁻¹ = ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4 := by
            have hxz := hz.1; have hρz := PolarCapScatChart3D.ρc_pos c.s₀_pos z
            dsimp only [d, scale]
            rw [abs_of_pos (by positivity)]
            field_simp [hxz.ne', hρz.ne']; ring
          unfold LaunchKernelCoV3D.launchKernel LaunchKernelCoV3D.launchDens
          have hA_neg_nn : 0 ≤ A (LaunchSphereCoV3D.flipS
              (LaunchKernelCoV3D.launchCoord d (fun y' => -psiAt pkg c z y') y)) := by
            dsimp only [A]; split_ifs <;> positivity
          have hA_pos : A (LaunchKernelCoV3D.launchCoord d (psiAt pkg c z) y) =
              5 * rexp (-(c_dec / 2) * s) := by
            dsimp only [A, LaunchKernelCoV3D.launchCoord]
            have hs_eq : (4 / 5 : ℝ) * s₀ ≤ |s| := by rwa [abs_of_pos hs_pos]
            simp [v, s, hl_lt, hs_eq, abs_of_pos hs_pos]
          have hdet_pos : 0 < |(fderiv ℝ (NormalCutFlowKernel3D.expAt pkg c z)
              (psiAt pkg c z y)).toLinearMap.det| :=
            abs_pos.2 (NormalCutFlowKernel3D.expAt_fderiv_det_ne_zero pkg c hη_pkg hz_half hball_psi)
          have hdet_inv : (1 / 5 : ℝ) ≤ |(fderiv ℝ (NormalCutFlowKernel3D.expAt pkg c z)
              (psiAt pkg c z y)).toLinearMap.det|⁻¹ := by
            rw [one_div]; exact inv_anti₀ hdet_pos hdet_le5
          have hexp_le : rexp (-(c_dec / 2) * dscLaunch pkg c z y) ≤ rexp (-(c_dec / 2) * s) :=
            Real.exp_le_exp.2 (by nlinarith [hs_le_dsc, hc_dec])
          have hinv_sq : (dscLaunch pkg c z y ^ 2)⁻¹ ≤ (s ^ 2)⁻¹ :=
            inv_anti₀ (pow_pos hs_pos 2) (pow_le_pow_left₀ hs_pos.le hs_le_dsc 2)
          have hdens_ge : (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
              (rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2) ≤
              ((|d 0 * d 1 * d 2| * s ^ 2 *
                |(fderiv ℝ (NormalCutFlowKernel3D.expAt pkg c z) (psiAt pkg c z y)).toLinearMap.det|)⁻¹) *
                (5 * rexp (-(c_dec / 2) * s)) := by
            rw [mul_inv, mul_inv, hd_prod]
            calc (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                  (rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2)
                = (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) * (dscLaunch pkg c z y ^ 2)⁻¹ *
                    (1 / 5) * (5 * rexp (-(c_dec / 2) * dscLaunch pkg c z y)) := by ring
              _ ≤ (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) * (s ^ 2)⁻¹ *
                    |(fderiv ℝ (NormalCutFlowKernel3D.expAt pkg c z) (psiAt pkg c z y)).toLinearMap.det|⁻¹ *
                    (5 * rexp (-(c_dec / 2) * s)) := by
                  have hρp := PolarCapScatChart3D.ρc_pos c.s₀_pos z
                  have hxz := hz.1
                  gcongr
          have hdens_nn : 0 ≤ (|d 0 * d 1 * d 2| * s ^ 2 *
              |(fderiv ℝ (NormalCutFlowKernel3D.expAt pkg c z) (psiAt pkg c z y)).toLinearMap.det|)⁻¹ := by
            positivity
          calc (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                  rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) *
                rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2
              ≤ (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) * 1 *
                rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 := by
                have hρp := PolarCapScatChart3D.ρc_pos c.s₀_pos z; have hxz := hz.1; gcongr
            _ = (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                (rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2) := by ring
            _ ≤ _ := hdens_ge
            _ ≤ ((|d 0 * d 1 * d 2| * s ^ 2 *
                |(fderiv ℝ (NormalCutFlowKernel3D.expAt pkg c z) (psiAt pkg c z y)).toLinearMap.det|)⁻¹) *
                (A (LaunchKernelCoV3D.launchCoord d (psiAt pkg c z) y) +
                  A (LaunchSphereCoV3D.flipS
                    (LaunchKernelCoV3D.launchCoord d (fun y' => -psiAt pkg c z y') y))) := by
                rw [hA_pos]; nlinarith [hdens_nn, hA_neg_nn]
        · exact LaunchKernelCoV3D.launchKernel_nonneg
            (fun q => by dsimp only [A]; split_ifs <;> positivity) y
      have hlint_le : ∫⁻ y in c.ch.region, ENNReal.ofReal
            (let v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv d) (psiAt pkg c z y)
             if 0 < LaunchKernelCoV3D.cylS v ∧ |LaunchKernelCoV3D.cylL v| < 1 / 4 ∧
                s₀ ≤ dscLaunch pkg c z y then
               (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                 (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                   rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) *
                 rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2
             else 0) ≤
          ENNReal.ofReal (∫ q in LaunchKernelCoV3D.nearDom d ρ₂, A q) := by
        have h1 : ∫⁻ y in c.ch.region, ENNReal.ofReal _ ≤
            ∫⁻ y in c.ch.region, ENNReal.ofReal
              (LaunchKernelCoV3D.launchKernel d (NormalCutFlowKernel3D.expAt pkg c z)
                (psiAt pkg c z) A y) :=
          setLIntegral_mono' hreg_meas fun y hy => ENNReal.ofReal_le_ofReal (hpt_le y hy)
        have hlk_nn : ∀ y, 0 ≤ LaunchKernelCoV3D.launchKernel d
            (NormalCutFlowKernel3D.expAt pkg c z) (psiAt pkg c z) A y :=
          LaunchKernelCoV3D.launchKernel_nonneg
            (fun q => by dsimp only [A]; split_ifs <;> positivity)
        have h2 : ∫⁻ y in c.ch.region, ENNReal.ofReal
              (LaunchKernelCoV3D.launchKernel d (NormalCutFlowKernel3D.expAt pkg c z)
                (psiAt pkg c z) A y) ≤
            ENNReal.ofReal (∫ y in (NormalCutFlowKernel3D.expAt pkg c z) ''
              Metric.ball 0 ρ₂,
              LaunchKernelCoV3D.launchKernel d (NormalCutFlowKernel3D.expAt pkg c z)
                (psiAt pkg c z) A y) := by
          have hsub_reg : c.ch.region ⊆ (NormalCutFlowKernel3D.expAt pkg c z) '' Metric.ball 0 ρ₂ :=
            NormalCutFlowKernel3D.region_subset_expAt_ball D hDR pkg hηKB hz
          calc _ ≤ ∫⁻ y in (NormalCutFlowKernel3D.expAt pkg c z) '' Metric.ball 0 ρ₂,
                ENNReal.ofReal (LaunchKernelCoV3D.launchKernel d
                  (NormalCutFlowKernel3D.expAt pkg c z) (psiAt pkg c z) A y) :=
                lintegral_mono_set hsub_reg
            _ = ENNReal.ofReal (∫ y in (NormalCutFlowKernel3D.expAt pkg c z) '' Metric.ball 0 ρ₂,
                  LaunchKernelCoV3D.launchKernel d (NormalCutFlowKernel3D.expAt pkg c z)
                    (psiAt pkg c z) A y) := by
                rw [← ofReal_integral_eq_lintegral_ofReal hcov.1
                  (Filter.Eventually.of_forall hlk_nn)]
        exact h1.trans (h2.trans_eq (by rw [hcov.2]))
      have hA_dom_le : ∫ q in LaunchKernelCoV3D.nearDom d ρ₂, A q ≤
          C_M * rexp (-(c_dec / 4) * s₀) := by
        have hbox_meas : MeasurableSet (Ioo (-π) π ×ˢ (Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ univ)) :=
          measurableSet_Ioo.prod (measurableSet_Ioo.prod MeasurableSet.univ)
        have h1 : ∫ q in LaunchKernelCoV3D.nearDom d ρ₂, A q ≤
            ∫ q in Ioo (-π) π ×ˢ (Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ univ),
              5 * rexp (-(c_dec / 4) * s₀) * rexp (-(c_dec / 8) * |q.2.2|) := by
          rw [← integral_indicator (LaunchKernelCoV3D.measurableSet_nearDom d ρ₂),
            ← integral_indicator hbox_meas]
          refine integral_mono (hA_int.integrable_indicator
              (LaunchKernelCoV3D.measurableSet_nearDom d ρ₂))
            (hbox_dom.integrable_indicator hbox_meas) fun q => ?_
          by_cases hq : q ∈ LaunchKernelCoV3D.nearDom d ρ₂
          · rw [Set.indicator_of_mem hq]
            exact (hA_le_dom q).resolve_right (not_not.2 hq)
          · rw [Set.indicator_of_notMem hq]
            exact Set.indicator_nonneg (fun _ _ => by positivity) q
        have h2 : ∫ q in Ioo (-π) π ×ˢ (Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ univ),
              5 * rexp (-(c_dec / 4) * s₀) * rexp (-(c_dec / 8) * |q.2.2|) =
            C_row * rexp (-(c_dec / 4) * s₀) := by
          rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_restrict,
            Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_restrict, Measure.restrict_univ]
          rw [integral_prod_mul (f := fun _ : ℝ => (1 : ℝ))
            (g := fun p : ℝ × ℝ => 5 * rexp (-(c_dec / 4) * s₀) * rexp (-(c_dec / 8) * |p.2|))]
          rw [integral_prod_mul (f := fun _ : ℝ => (1 : ℝ))
            (g := fun s : ℝ => 5 * rexp (-(c_dec / 4) * s₀) * rexp (-(c_dec / 8) * |s|))]
          simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ π - -π),
            ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4 - -(1 / 4))]
          rw [integral_const_mul, integral_exp_neg_mul_abs (by positivity : 0 < c_dec / 8)]
          dsimp only [C_row]; field_simp [hc_dec.ne']; ring
        have hCM_ge : C_row ≤ C_M := le_trans (le_max_left _ _) (by linarith)
        exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right hCM_ge (Real.exp_pos _).le))
      exact hlint_le.trans ((ENNReal.ofReal_le_ofReal hA_dom_le).trans_eq
        (ENNReal.ofReal_eq_coe_nnreal (by positivity)))
    · have h0 : ∀ y, ‖majKernelCut D pkg c F s₀ (z, y)‖ₑ = 0 := fun y => by
        simp [majKernelCut, hz]
      simp [h0]
  · -- **COLUMN BOUND**: Set 1 (`xc y ≤ 2 xc z`) + Set 2 (`2 xc z < xc y`), exact mirror of `sec2f`
    refine Filter.Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ c.ch.region
    · obtain ⟨hxy_pos, hxy_le, _, _⟩ := hreg y hy
      have hlhs_eq : ∫⁻ z, ‖majKernelCut D pkg c F s₀ (z, y)‖ₑ ∂c.ch.measureF 0 =
          ∫⁻ z in c.ch.region, ENNReal.ofReal
            (let v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η z))
               (psiAt pkg c z y)
             if 0 < LaunchKernelCoV3D.cylS v ∧ |LaunchKernelCoV3D.cylL v| < 1 / 4 ∧
                s₀ ≤ dscLaunch pkg c z y then
               (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                 (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                   rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) *
                 rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 *
                 (xc c.rr c.d c.η y / xc c.rr c.d c.η z) ^ 4
             else 0) := by
        unfold ScatChart.measureF
        rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas
          (hmeas_k.comp (measurable_id.prodMk measurable_const)).enorm]
        rw [← lintegral_indicator hreg_meas]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ c.ch.region
        · rw [Set.indicator_of_mem hz]
          set v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η z))
            (psiAt pkg c z y)
          by_cases hcond : 0 < LaunchKernelCoV3D.cylS v ∧ |LaunchKernelCoV3D.cylL v| < 1 / 4 ∧
              s₀ ≤ dscLaunch pkg c z y
          · simp only [majKernelCut, hz, hy, hcond, and_self, ite_true]
            have hρp := PolarCapScatChart3D.ρc_pos c.s₀_pos z
            have hxz := hz.1
            have hstep_nn : 0 ≤ (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) := by split_ifs <;> positivity
            have hval_nn : 0 ≤ (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                  rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) *
                rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 := by positivity
            rw [Complex.enorm_real, Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hval_nn,
              abs_of_pos (pow_pos hy.1 4), ← ENNReal.coe_ofNNReal, ← ENNReal.ofReal_eq_coe_nnreal,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hdens_z : (c.ch.dens 0 z : ℝ) = (xc c.rr c.d c.η z ^ 4)⁻¹ := by
              have h1 := xc_pow_four_mul_dens_zero hz
              have hne : xc c.rr c.d c.η z ^ 4 ≠ 0 := (pow_pos hxz 4).ne'
              exact eq_inv_of_mul_eq_one_right h1
            rw [hdens_z, div_pow]; ring
          · simp [majKernelCut, hz, hy, hcond]
        · rw [Set.indicator_of_notMem hz]
          have h0 : c.ch.dens 0 z = 0 := by simp [ScatChart.dens, Set.indicator_of_notMem hz]
          simp [h0]
      rw [hlhs_eq]
      let S1 : Set E3 := c.ch.region ∩ {z | xc c.rr c.d c.η y ≤ 2 * xc c.rr c.d c.η z}
      let S2 : Set E3 := c.ch.region ∩ {z | 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y}
      have hS1_m : MeasurableSet S1 := hreg_meas.inter
        (measurableSet_le measurable_const
          ((PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.measurable.const_mul 2))
      have hS2_m : MeasurableSet S2 := hreg_meas.inter
        (measurableSet_lt
          ((PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.measurable.const_mul 2)
          measurable_const)
      have hunion : c.ch.region = S1 ∪ S2 := by
        ext z; simp only [S1, S2, mem_union, mem_inter_iff, mem_setOf_eq]
        constructor
        · intro hz; rcases le_or_gt (xc c.rr c.d c.η y) (2 * xc c.rr c.d c.η z) with h | h
          · exact Or.inl ⟨hz, h⟩
          · exact Or.inr ⟨hz, h⟩
        · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      have hdisj : Disjoint S1 S2 := disjoint_left.2 fun z h1 h2 => not_lt.2 h1.2 h2.2
      rw [hunion, lintegral_union hS2_m hdisj]
      -- Helper extracting `exp_ray_second_order` from `0 < cylS v ∧ |cylL v| < 1/4`
      have hray_of : ∀ z ∈ c.ch.region,
          let v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η z))
            (psiAt pkg c z y)
          0 < LaunchKernelCoV3D.cylS v → |LaunchKernelCoV3D.cylL v| < 1 / 4 →
            let s := LaunchKernelCoV3D.cylS v
            xc c.rr c.d c.η z ≤ 2 * xc c.rr c.d c.η y ∧
            s ≤ dscLaunch pkg c z y ∧
            |y 0 - z 0| ≤ C_z0 * xc c.rr c.d c.η z ^ 2 * (s + s ^ 2) ∧
            (1 / 2 : ℝ) * xc c.rr c.d c.η z * s ≤ √((z 1 - y 1) ^ 2 + (z 2 - y 2) ^ 2) ∧
            √((z 1 - y 1) ^ 2 + (z 2 - y 2) ^ 2) ≤ 2 * xc c.rr c.d c.η z * s := by
        intro z hz v hs_pos hl_lt s
        set d := scale c.rr c.d c.η z
        set q := LaunchKernelCoV3D.launchCoord d (psiAt pkg c z) y
        have hd_ne : ∀ idx : Fin 3, d idx ≠ 0 := fun idx =>
          PolarCapScatChart3D.scale_ne_zero c.s₀_pos hz.1.ne' idx
        have hv_re : KernelToBox3D.diagLin d v = psiAt pkg c z y := by
          ext idx; simp [v, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv,
            mul_inv_cancel_left₀ (hd_ne idx)]
        have hpsi_q : psiAt pkg c z y = q.2.2 • KernelToBox3D.diagLin d
            (LaunchSphereCoV3D.lv q.2.1 q.1) := by
          rw [← hv_re, ← map_smul]; congr 1
          exact (cylS_smul_lv_cylInv hs_pos.ne').symm
        have hray := exp_ray_second_order D hDR pkg hηD hz hy hl_lt hpsi_q
        have hs_le : s ≤ dscLaunch pkg c z y := by
          unfold dscLaunch
          have hv1 : psiAt pkg c z y 1 / d 1 = v 1 := by
            simp [v, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
          have hv2 : psiAt pkg c z y 2 / d 2 = v 2 := by
            simp [v, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
          change s ≤ |psiAt pkg c z y 0 / d 0| + √((psiAt pkg c z y 1 / d 1) ^ 2 +
            (psiAt pkg c z y 2 / d 2) ^ 2)
          rw [hv1, hv2]; exact le_add_of_nonneg_left (abs_nonneg _)
        have hxz_2y : xc c.rr c.d c.η z ≤ 2 * xc c.rr c.d c.η y := by
          have := hray.2.2.2.2.2.2.2.2.2.1; linarith [hz.1]
        have hy0_le : |y 0 - z 0| ≤ C_z0 * xc c.rr c.d c.η z ^ 2 * (s + s ^ 2) := by
          simpa [q, abs_of_pos hs_pos] using hray.2.2.2.2.2.2.2.1
        have hlat_lo : (1 / 2 : ℝ) * xc c.rr c.d c.η z * s ≤ √((z 1 - y 1) ^ 2 + (z 2 - y 2) ^ 2) := by
          simpa [q, abs_of_pos hs_pos] using hray.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hlat_hi : √((z 1 - y 1) ^ 2 + (z 2 - y 2) ^ 2) ≤ 2 * xc c.rr c.d c.η z * s := by
          simpa [q, abs_of_pos hs_pos] using hray.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        exact ⟨hxz_2y, hs_le, hy0_le, hlat_lo, hlat_hi⟩
      -- **Set 1 (`xc y ≤ 2 xc z`)**: bounded by `C_col1 * rexp (-(c_dec / 4) * s₀)`
      have hS1_le : ∫⁻ z in S1, ENNReal.ofReal
            (let v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η z))
               (psiAt pkg c z y)
             if 0 < LaunchKernelCoV3D.cylS v ∧ |LaunchKernelCoV3D.cylL v| < 1 / 4 ∧
                s₀ ≤ dscLaunch pkg c z y then
               (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                 (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                   rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) *
                 rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 *
                 (xc c.rr c.d c.η y / xc c.rr c.d c.η z) ^ 4
             else 0) ≤ ENNReal.ofReal (C_col1 * rexp (-(c_dec / 4) * s₀)) := by
        let uOf : E3 → ℝ := fun z => √((z 1 - y 1) ^ 2 + (z 2 - y 2) ^ 2) / xc c.rr c.d c.η y
        let H1 : E3 → ℝ := fun z =>
          if z 1 = y 1 ∧ z 2 = y 2 then 0
          else if |z 0 - y 0| ≤ 16 * C_z0 * xc c.rr c.d c.η y ^ 2 * (uOf z + 4 * uOf z ^ 2) then
            256 * ρ_hi / xc c.rr c.d c.η y ^ 4 * rexp (-(c_dec / 4) * s₀) *
              (16 * rexp (-a_col * uOf z) / uOf z ^ 2)
          else 0
        have hH1_m : Measurable H1 := by
          have hu_m : Measurable uOf :=
            (((((EuclideanSpace.proj (1 : Fin 3)).continuous.measurable.sub measurable_const).pow_const 2).add
              (((EuclideanSpace.proj (2 : Fin 3)).continuous.measurable.sub measurable_const).pow_const 2)).sqrt).div
              measurable_const
          have h12_m : MeasurableSet {z : E3 | z 1 = y 1 ∧ z 2 = y 2} :=
            (measurableSet_eq_fun (EuclideanSpace.proj (1 : Fin 3)).continuous.measurable
              measurable_const).inter
              (measurableSet_eq_fun (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable
                measurable_const)
          have hz0_m : MeasurableSet {z : E3 | |z 0 - y 0| ≤
              16 * C_z0 * xc c.rr c.d c.η y ^ 2 * (uOf z + 4 * uOf z ^ 2)} :=
            measurableSet_le
              ((EuclideanSpace.proj (0 : Fin 3)).continuous.measurable.sub measurable_const).abs
              ((hu_m.add ((hu_m.pow_const 2).const_mul 4)).const_mul _)
          exact Measurable.ite h12_m measurable_const
            (Measurable.ite hz0_m
              ((((Real.continuous_exp.measurable.comp (hu_m.const_mul (-a_col))).const_mul 16).div
                (hu_m.pow_const 2)).const_mul _)
              measurable_const)
        have hpt1 : ∀ z ∈ S1,
            (let v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η z))
               (psiAt pkg c z y)
             if 0 < LaunchKernelCoV3D.cylS v ∧ |LaunchKernelCoV3D.cylL v| < 1 / 4 ∧
                s₀ ≤ dscLaunch pkg c z y then
               (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                 (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                   rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) *
                 rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 *
                 (xc c.rr c.d c.η y / xc c.rr c.d c.η z) ^ 4
             else 0) ≤ H1 z := by
          intro z hzS1
          set v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η z))
            (psiAt pkg c z y)
          split_ifs with hcond
          · rcases hcond with ⟨hs_pos, hl_lt, hs⟩
            obtain ⟨hxz_2y, hs_le, hy0_le, hlat_lo, hlat_hi⟩ := hray_of z hzS1.1 hs_pos hl_lt
            obtain ⟨hxz_pos, _, _, hρz_hi⟩ := hreg z hzS1.1
            have hxy_2z : xc c.rr c.d c.η y ≤ 2 * xc c.rr c.d c.η z := hzS1.2
            have hnot2 : ¬ 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y := not_lt.2 hxy_2z
            set s := LaunchKernelCoV3D.cylS v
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
                _ ≤ C_z0 * (4 * xc c.rr c.d c.η y ^ 2) * (4 * uOf z + 16 * uOf z ^ 2) := by gcongr
                _ = 16 * C_z0 * xc c.rr c.d c.η y ^ 2 * (uOf z + 4 * uOf z ^ 2) := by ring
            dsimp only [H1]
            rw [if_neg hne12, if_pos hz0_in, if_neg hnot2, mul_one]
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
            have hexp_split : rexp (-(c_dec / 2) * dscLaunch pkg c z y) ≤
                rexp (-(c_dec / 4) * s₀) * rexp (-a_col * uOf z) := by
              rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
              dsimp only [a_col]; nlinarith [hs, hdsc_u, hc_dec]
            have hρp := PolarCapScatChart3D.ρc_pos c.s₀_pos z
            calc (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                  rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 *
                  (xc c.rr c.d c.η y / xc c.rr c.d c.η z) ^ 4
                ≤ (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                  rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 * 16 := by
                  gcongr
              _ = 16 * ρc c.rr c.d c.η z * (xc c.rr c.d c.η z ^ 4)⁻¹ *
                    rexp (-(c_dec / 2) * dscLaunch pkg c z y) * (dscLaunch pkg c z y ^ 2)⁻¹ := by
                  ring
              _ ≤ 16 * ρ_hi * (16 / xc c.rr c.d c.η y ^ 4) *
                    (rexp (-(c_dec / 4) * s₀) * rexp (-a_col * uOf z)) * (16 / uOf z ^ 2) := by
                  gcongr
              _ = 256 * ρ_hi / xc c.rr c.d c.η y ^ 4 * rexp (-(c_dec / 4) * s₀) *
                    (16 * rexp (-a_col * uOf z) / uOf z ^ 2) := by ring
          · dsimp only [H1]; split_ifs <;>
              (have := rhoHi_pos K; positivity)
        have hH1_le : ∫⁻ z, ENNReal.ofReal (H1 z) ≤ ENNReal.ofReal (C_col1 * rexp (-(c_dec / 4) * s₀)) := by
          have hmp := ScatteringTensorFrozenKernel3D.volume_preserving_e3ToProd
          rw [← hmp.symm.lintegral_comp_emb
            ScatteringTensorFrozenKernel3D.e3ToProd.symm.toHomeomorph.measurableEmbedding]
          rw [Measure.volume_eq_prod, lintegral_prod_symm']
          · have hinner : ∀ p : ℝ × ℝ,
                ∫⁻ t : ℝ, ENNReal.ofReal (H1 (ScatteringTensorFrozenKernel3D.e3ToProd.symm (t, p))) ≤
                ENNReal.ofReal (256 * ρ_hi / xc c.rr c.d c.η y ^ 2 *
                  rexp (-(c_dec / 4) * s₀) * (32 * C_z0 * 64) *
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
                set val := 256 * ρ_hi / xc c.rr c.d c.η y ^ 4 *
                  rexp (-(c_dec / 4) * s₀) * (16 * rexp (-a_col * u) / u ^ 2)
                have hval_nn : 0 ≤ val := by have := rhoHi_pos K; positivity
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
                  show y 0 + L - (y 0 - L) = 2 * L by ring, ← ENNReal.ofReal_mul hval_nn]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [if_neg hp]
                have hrew : val * (2 * L) =
                    256 * ρ_hi / xc c.rr c.d c.η y ^ 2 * rexp (-(c_dec / 4) * s₀) *
                      (32 * C_z0 * 16) * ((u⁻¹ + 4) * rexp (-a_col * u)) := by
                  dsimp only [val, L]; field_simp [hxy_pos.ne', hu_pos.ne']; ring
                rw [hrew]
                have h4 : u⁻¹ + 4 ≤ 4 * (u⁻¹ + 1) := by nlinarith [inv_pos.2 hu_pos]
                have hnn : 0 ≤ 256 * ρ_hi / xc c.rr c.d c.η y ^ 2 *
                    rexp (-(c_dec / 4) * s₀) * (32 * C_z0 * 16) := by
                  have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃; positivity
                calc _ ≤ 256 * ρ_hi / xc c.rr c.d c.η y ^ 2 * rexp (-(c_dec / 4) * s₀) *
                      (32 * C_z0 * 16) * (4 * (u⁻¹ + 1) * rexp (-a_col * u)) := by gcongr
                  _ = _ := by ring
            calc ∫⁻ p : ℝ × ℝ, ∫⁻ t : ℝ, ENNReal.ofReal
                  (H1 (ScatteringTensorFrozenKernel3D.e3ToProd.symm (t, p)))
                ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (256 * ρ_hi / xc c.rr c.d c.η y ^ 2 *
                    rexp (-(c_dec / 4) * s₀) * (32 * C_z0 * 64) *
                    ((if p.1 = y 1 ∧ p.2 = y 2 then 0 else
                      (√((p.1 - y 1) ^ 2 + (p.2 - y 2) ^ 2) / xc c.rr c.d c.η y)⁻¹ + 1) *
                      rexp (-a_col * (√((p.1 - y 1) ^ 2 + (p.2 - y 2) ^ 2) / xc c.rr c.d c.η y)))) :=
                  lintegral_mono hinner
              _ = ENNReal.ofReal (256 * ρ_hi / xc c.rr c.d c.η y ^ 2 *
                    rexp (-(c_dec / 4) * s₀) * (32 * C_z0 * 64)) *
                  ∫⁻ p : ℝ × ℝ, ENNReal.ofReal
                    ((if p.1 = y 1 ∧ p.2 = y 2 then 0 else
                      (√((p.1 - y 1) ^ 2 + (p.2 - y 2) ^ 2) / xc c.rr c.d c.η y)⁻¹ + 1) *
                      rexp (-a_col * (√((p.1 - y 1) ^ 2 + (p.2 - y 2) ^ 2) / xc c.rr c.d c.η y))) := by
                  simp_rw [ENNReal.ofReal_mul (show 0 ≤ 256 * ρ_hi / xc c.rr c.d c.η y ^ 2 *
                    rexp (-(c_dec / 4) * s₀) * (32 * C_z0 * 64) by
                    have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃; positivity)]
                  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              _ ≤ ENNReal.ofReal (C_col1 * rexp (-(c_dec / 4) * s₀)) := by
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
                    have heq_fn : (fun p : ℝ × ℝ =>
                        (if p.1 = 0 ∧ p.2 = 0 then 0 else
                          (√(p.1 ^ 2 + p.2 ^ 2) / xc c.rr c.d c.η y)⁻¹ + 1) *
                          rexp (-a_col * (√(p.1 ^ 2 + p.2 ^ 2) / xc c.rr c.d c.η y))) =
                        fun p => g2 (xc c.rr c.d c.η y⁻¹ * p.1, xc c.rr c.d c.η y⁻¹ * p.2) := by
                      ext p
                      have hnorm_sc : √((xc c.rr c.d c.η y⁻¹ * p.1) ^ 2 +
                          (xc c.rr c.d c.η y⁻¹ * p.2) ^ 2) =
                          √(p.1 ^ 2 + p.2 ^ 2) / xc c.rr c.d c.η y := by
                        rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (by positivity),
                          Real.sqrt_sq (inv_pos.2 hxy_pos).le, inv_mul_eq_div]
                      dsimp only [g2]; rw [hnorm_sc]
                      have h0_iff : (xc c.rr c.d c.η y⁻¹ * p.1 = 0 ∧ xc c.rr c.d c.η y⁻¹ * p.2 = 0) ↔
                          (p.1 = 0 ∧ p.2 = 0) := by
                        simp [inv_ne_zero hxy_pos.ne']
                      simp [h0_iff]
                    rw [heq_fn, ← ofReal_integral_eq_lintegral_ofReal hg2_scale_int
                      (Filter.Eventually.of_forall fun p => hg2_nn _), hg2_scale_val]
                  rw [hcov2, ← ENNReal.ofReal_mul (by
                    have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃; positivity)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hcancel : (256 * ρ_hi / xc c.rr c.d c.η y ^ 2 * rexp (-(c_dec / 4) * s₀) *
                      (32 * C_z0 * 64)) * (xc c.rr c.d c.η y ^ 2 * ∫ q : ℝ × ℝ, g2 q) =
                      256 * ρ_hi * (32 * C_z0) * 64 * (∫ q : ℝ × ℝ, g2 q) *
                        rexp (-(c_dec / 4) * s₀) := by
                    field_simp [hxy_pos.ne']; ring
                  rw [hcancel]
                  have hC_nn : 0 ≤ 256 * ρ_hi * (32 * C_z0) * 64 := by
                    have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃; positivity
                  dsimp only [C_col1]
                  gcongr
          · exact ENNReal.measurable_ofReal.comp
              (hH1_m.comp ScatteringTensorFrozenKernel3D.e3ToProd.symm.continuous.measurable)
        calc _ ≤ ∫⁻ z in S1, ENNReal.ofReal (H1 z) :=
              setLIntegral_mono' hS1_m fun z hz => ENNReal.ofReal_le_ofReal (hpt1 z hz)
          _ ≤ ∫⁻ z, ENNReal.ofReal (H1 z) := setLIntegral_le_lintegral S1 _
          _ ≤ ENNReal.ofReal (C_col1 * rexp (-(c_dec / 4) * s₀)) := hH1_le
      -- **Set 2 (`2 xc z < xc y`)**: `s > 1`, `dscLaunch > 1`, `x_z^{-8} e^{-1/(4 x_z)} ≤ 4^8 · 8!`
      have hS2_le : ∫⁻ z in S2, ENNReal.ofReal
            (let v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η z))
               (psiAt pkg c z y)
             if 0 < LaunchKernelCoV3D.cylS v ∧ |LaunchKernelCoV3D.cylL v| < 1 / 4 ∧
                s₀ ≤ dscLaunch pkg c z y then
               (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                 (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                   rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) *
                 rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 *
                 (xc c.rr c.d c.η y / xc c.rr c.d c.η z) ^ 4
             else 0) ≤ ENNReal.ofReal (C_col2 * rexp (-(c_dec / 4) * s₀)) := by
        have hvol_S2 : volume S2 ≤ ENNReal.ofReal 8 := by
          have hsub_cube : S2 ⊆ {z : E3 | z 0 ∈ Icc (-1) 1 ∧ z 1 ∈ Icc (-1) 1 ∧ z 2 ∈ Icc (-1) 1} := by
            intro z hz
            have hzn : ‖z‖ ≤ 1 / 2 :=
              (NormalCutFlowKernel3D.norm_le_half_of_etaDiam hρd_pos hηDiam hz.1).trans (by
                have : ρ_diam ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith)
            refine ⟨abs_le.1 ((BoxModelOwnBend3D.abs_apply_le z 0).trans (by linarith)),
              abs_le.1 ((BoxModelOwnBend3D.abs_apply_le z 1).trans (by linarith)),
              abs_le.1 ((BoxModelOwnBend3D.abs_apply_le z 2).trans (by linarith))⟩
          have hcube_vol : volume {z : E3 | z 0 ∈ Icc (-1) 1 ∧ z 1 ∈ Icc (-1) 1 ∧
              z 2 ∈ Icc (-1) 1} = ENNReal.ofReal 8 := by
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
            (let v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η z))
               (psiAt pkg c z y)
             if 0 < LaunchKernelCoV3D.cylS v ∧ |LaunchKernelCoV3D.cylL v| < 1 / 4 ∧
                s₀ ≤ dscLaunch pkg c z y then
               (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                 (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
                   rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) *
                 rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 *
                 (xc c.rr c.d c.η y / xc c.rr c.d c.η z) ^ 4
             else 0) ≤ ρ_hi * (4 ^ 8 * (Nat.factorial 8 : ℝ)) * rexp (-(c_dec / 4) * s₀) := by
          intro z hzS2
          set v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η z))
            (psiAt pkg c z y)
          split_ifs with hcond
          · rcases hcond with ⟨hs_pos, hl_lt, hs⟩
            obtain ⟨_, hs_le, hy0_le, _, _⟩ := hray_of z hzS2.1 hs_pos hl_lt
            obtain ⟨hxz_pos, hxz_le, _, hρz_hi⟩ := hreg z hzS2.1
            set s := LaunchKernelCoV3D.cylS v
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
                have h2 := Real.exp_le_exp.2 (le_abs_self (y 0 - z 0))
                have hneg := Real.add_one_le_exp (-|y 0 - z 0|)
                have hpos : 0 < 1 - |y 0 - z 0| := by linarith
                have hinv : rexp |y 0 - z 0| ≤ (1 - |y 0 - z 0|)⁻¹ := by
                  rw [← inv_inv (rexp |y 0 - z 0|), ← Real.exp_neg]
                  exact inv_anti₀ hpos (by linarith)
                have hrat : (1 - |y 0 - z 0|)⁻¹ ≤ 1 + 2 * |y 0 - z 0| := by
                  rw [inv_le_iff_one_le_mul₀' hpos]; nlinarith [abs_nonneg (y 0 - z 0)]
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
              have : s ^ 2 ≤ 1 := by nlinarith [hs_pos]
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
            have hexp_s0 : rexp (-(c_dec / 2) * dscLaunch pkg c z y) ≤ rexp (-(c_dec / 4) * s₀) :=
              Real.exp_le_exp.2 (by nlinarith [hs, hc_dec, hs₀])
            rw [if_pos hzS2.2]
            calc (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
                  rexp (-F / (4 * xc c.rr c.d c.η z)) *
                  rexp (-(c_dec / 2) * dscLaunch pkg c z y) / dscLaunch pkg c z y ^ 2 *
                  (xc c.rr c.d c.η y / xc c.rr c.d c.η z) ^ 4
                = ρc c.rr c.d c.η z * xc c.rr c.d c.η y ^ 4 *
                    ((xc c.rr c.d c.η z ^ 4)⁻¹ * (xc c.rr c.d c.η z ^ 4)⁻¹ *
                      rexp (-F / (4 * xc c.rr c.d c.η z))) *
                    rexp (-(c_dec / 2) * dscLaunch pkg c z y) * (dscLaunch pkg c z y ^ 2)⁻¹ := by
                  rw [div_pow]; ring
              _ ≤ ρ_hi * 1 * (xc c.rr c.d c.η z ^ (-8 : ℤ) *
                    rexp (-1 / (4 * xc c.rr c.d c.η z))) *
                    rexp (-(c_dec / 4) * s₀) * 1 := by
                  rw [hx8_eq]; gcongr
              _ ≤ ρ_hi * 1 * (4 ^ 8 * (Nat.factorial 8 : ℝ)) *
                    rexp (-(c_dec / 4) * s₀) * 1 := by gcongr
              _ = ρ_hi * (4 ^ 8 * (Nat.factorial 8 : ℝ)) * rexp (-(c_dec / 4) * s₀) := by ring
          · have := rhoHi_pos K; positivity
        calc _ ≤ ∫⁻ _ in S2, ENNReal.ofReal
              (ρ_hi * (4 ^ 8 * (Nat.factorial 8 : ℝ)) * rexp (-(c_dec / 4) * s₀)) :=
              setLIntegral_mono' hS2_m fun z hz => ENNReal.ofReal_le_ofReal (hpt2 z hz)
          _ = ENNReal.ofReal (ρ_hi * (4 ^ 8 * (Nat.factorial 8 : ℝ)) *
                rexp (-(c_dec / 4) * s₀)) * volume S2 := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal (ρ_hi * (4 ^ 8 * (Nat.factorial 8 : ℝ)) *
                rexp (-(c_dec / 4) * s₀)) * ENNReal.ofReal 8 := by gcongr
          _ = ENNReal.ofReal (C_col2 * rexp (-(c_dec / 4) * s₀)) := by
              rw [← ENNReal.ofReal_mul (by have := rhoHi_pos K; positivity)]
              congr 1; dsimp only [C_col2]; ring
      have htot : _ ≤ ENNReal.ofReal (C_M * rexp (-(c_dec / 4) * s₀)) := by
        calc _ ≤ ENNReal.ofReal (C_col1 * rexp (-(c_dec / 4) * s₀)) +
              ENNReal.ofReal (C_col2 * rexp (-(c_dec / 4) * s₀)) := add_le_add hS1_le hS2_le
          _ = ENNReal.ofReal ((C_col1 + C_col2) * rexp (-(c_dec / 4) * s₀)) := by
              rw [← ENNReal.ofReal_add (by have := rhoHi_pos K; have := K.rlo_pos; have := pkg.hM₂
                have := pkg.hM₃; positivity)
                (by have := rhoHi_pos K; positivity)]
              congr 1; ring
          _ ≤ ENNReal.ofReal (C_M * rexp (-(c_dec / 4) * s₀)) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                (le_trans (le_max_right _ _) (by linarith)) (Real.exp_pos _).le)
      simpa [ENNReal.ofReal_eq_coe_nnreal (by positivity : 0 ≤ C_M * rexp (-(c_dec / 4) * s₀))]
        using htot
    · have h0 : ∀ z, ‖majKernelCut D pkg c F s₀ (z, y)‖ₑ = 0 := fun z => by
        simp [majKernelCut, hy]
      simp [h0]

end FarSchurMaj

/-! ### Hook 2 Part C: Branch-Cut-Free Two-Sheet Formula & `x`-Uniform `Z_k`-Derivative -/

section FarKernelDeriv

variable {K : ChartClass}

/-- Parity of `kernelTensorVec`: invariant under negating all three coordinates `(t, w₁, w₂)`. -/
private lemma kernelTensorVec_neg (t w₁ w₂ : ℝ) (i : Fin 6) :
    kernelTensorVec (-t) (-w₁) (-w₂) i = kernelTensorVec t w₁ w₂ i := by
  fin_cases i <;> unfold kernelTensorVec <;> dsimp only <;> ring

/-- Parity of `ownBendAt`: `ownBendAt c z (θ + π) = ownBendAt c z θ`. -/
private lemma ownBendAt_add_pi (c : ChartAt K) (z : E3) (θ : ℝ) :
    ownBendAt c z (θ + π) = ownBendAt c z θ := by
  unfold ownBendAt bendForm
  rw [Real.cos_add_pi, Real.sin_add_pi]; ring

/-- Parity of `wtPsi`: `wtPsi K c F z (-l) (θ + π) = wtPsi K c F z l θ`. -/
private lemma wtPsi_neg_add_pi (c : ChartAt K) (F : ℝ) (z : E3) (l θ : ℝ) :
    wtPsi K c F z (-l) (θ + π) = wtPsi K c F z l θ := by
  unfold wtPsi NormalOpPsiCut3D.psiCutWeight KernelToBox3D.ownBendWeight
  rw [ownBendAt_add_pi, ScatCutKernelFourier3D.psiCut_even, neg_sq]

/-- `D_1 launchPsi (x, x) h = -h` from `CapExpPkg.hdiag`. -/
private lemma fderiv_launchPsi_diag_fst (pkg : CapExpPkg K) {c : ChartAt K} (hη : c.η ≤ pkg.η₁)
    {x : E3} (hx : ‖x‖ < 2) (h : E3) :
    fderiv ℝ (ChartLaunchPsi3D.launchPsi (pullMetric c.O c.rr c.d c.η c.G)
        (pkg.φ (NormalCutFlowKernel3D.capParam c.O c.rr c.d c.η)) pkg.ε₁)
      (x, x) (h, 0) = -h := by
  have hd := pkg.hdiag c hη x hx
  have h1 := hd.2.1 h
  have h2 := hd.2.2.1 h
  have hadd : (h, (0 : E3)) + ((0 : E3), h) = (h, h) := by ext <;> simp
  have hlin := map_add (fderiv ℝ (ChartLaunchPsi3D.launchPsi (pullMetric c.O c.rr c.d c.η c.G)
      (pkg.φ (NormalCutFlowKernel3D.capParam c.O c.rr c.d c.η)) pkg.ε₁) (x, x)) (h, 0) (0, h)
  rw [hadd, h2, h1] at hlin
  exact eq_neg_of_add_eq_zero_left hlin.symm

/-- Inverse derivative identity: for `‖z‖ ≤ 1`, `‖y - z‖ ≤ pkg.ρψ`, the `y`-derivative
`A := D_2 (launchPsi (z, ·)) y` and `B := D (expAt z) (psiAt z y)` are mutual inverses! -/
private lemma fderiv_expAt_comp_fderiv_psiAt (pkg : CapExpPkg K) {c : ChartAt K}
    (hη : c.η ≤ pkg.η₁) {z y : E3} (hz : ‖z‖ ≤ 1) (hyz : ‖y - z‖ ≤ pkg.ρψ) :
    let B := fderiv ℝ (expAt pkg c z) (psiAt pkg c z y)
    let A := fderiv ℝ (psiAt pkg c z) y
    B.comp A = ContinuousLinearMap.id ℝ E3 ∧ A.comp B = ContinuousLinearMap.id ℝ E3 := by
  intro B A
  set g := pullMetric c.O c.rr c.d c.η c.G
  set φ := pkg.φ (NormalCutFlowKernel3D.capParam c.O c.rr c.d c.η)
  have hb := pkg.hball c hη z y hz hyz
  have hψ_lt : ‖psiAt pkg c z y‖ < pkg.ε₁ := hb.2.2.2.1
  have hexp_eq : expAt pkg c z (psiAt pkg c z y) = y := hb.2.2.2.2
  -- Differentiate `y' ↦ expAt z (psiAt z y') = y'` on an open ball around `y`
  have hψ_cd : ContDiffAt ℝ 3 (psiAt pkg c z) y :=
    hb.1.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hψ_diff : HasFDerivAt (psiAt pkg c z) A y :=
    (hψ_cd.differentiableAt (by norm_num)).hasFDerivAt
  have hexp_diff : HasFDerivAt (expAt pkg c z) B (psiAt pkg c z y) := by
    obtain ⟨C, S, hF⟩ := pkg.hFam c hη
    have hsm := hF.expMap_contDiff
    have hcd : ContDiffAt ℝ 2 (expAt pkg c z) (psiAt pkg c z y) := by
      have hw_mem : (z, psiAt pkg c z y) ∈ Metric.ball (0 : E3) 2 ×ˢ Metric.ball (0 : E3) pkg.ε := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]; linarith
        · rw [Metric.mem_ball, dist_zero_right]; linarith [pkg.hε₁_le, pkg.hε₁]
      exact ((hsm.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hw_mem)).comp
        (psiAt pkg c z y) (contDiffAt_const.prodMk contDiffAt_id))
    exact (hcd.differentiableAt (by norm_num)).hasFDerivAt
  -- Prove `A.comp B = id` FIRST from the open ball `‖w‖ < pkg.ε₁`, then deduce `B.comp A = id`
  -- by `LinearMap.mul_eq_one_comm` in finite dimension `E3` — ZERO strict-inequality hypothesis needed!
  have hAB : A.comp B = ContinuousLinearMap.id ℝ E3 := by
    have hev : (fun w => psiAt pkg c z (expAt pkg c z w)) =ᶠ[nhds (psiAt pkg c z y)] id := by
      have hopen : IsOpen (Metric.ball (0 : E3) pkg.ε₁) := Metric.isOpen_ball
      have hmem : psiAt pkg c z y ∈ Metric.ball (0 : E3) pkg.ε₁ := by
        rwa [Metric.mem_ball, dist_zero_right]
      filter_upwards [hopen.mem_nhds hmem] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact (pkg.hinv c hη z w (by linarith) hw).2
    have hcomp : HasFDerivAt (fun w => psiAt pkg c z (expAt pkg c z w)) (A.comp B) (psiAt pkg c z y) :=
      (hexp_eq ▸ hψ_diff).comp (psiAt pkg c z y) hexp_diff
    have hid : HasFDerivAt (fun w => psiAt pkg c z (expAt pkg c z w))
        (ContinuousLinearMap.id ℝ E3) (psiAt pkg c z y) :=
      (hasFDerivAt_id (psiAt pkg c z y)).congr_of_eventuallyEq hev
    exact hcomp.unique hid
  have hBA : B.comp A = ContinuousLinearMap.id ℝ E3 := by
    have hAB_lm : A.toLinearMap * B.toLinearMap = 1 := by
      ext v; exact ContinuousLinearMap.ext_iff.1 hAB v
    have hBA_lm : B.toLinearMap * A.toLinearMap = 1 :=
      LinearMap.mul_eq_one_comm.1 hAB_lm
    ext v; exact LinearMap.ext_iff.1 hBA_lm v
  exact ⟨hBA, hAB⟩

/-- **Branch-cut-free smooth formula for `kernelTrue`**:
on `{z, y ∈ c.ch.region | z ≠ y}` with `c.η ≤ etaGlobalDecay`, if `cylS v > 0` and `|cylL v| < 1 / 4`,
then the positive and negative sheets coincide identically and `kernelTrue` equals `2` times the
branch-cut-free positive-sheet expression using `A(z) = D_2 (psiAt z) y` and its inverse `A(z)⁻¹`. -/
private lemma kernelTrue_eq_two_posSheet (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) {c : ChartAt K} (hη : c.η ≤ etaGlobalDecay D hDR pkg)
    {F : ℝ} {z y : E3} (hz : z ∈ c.ch.region) (hy : y ∈ c.ch.region) (i m : Fin 6) :
    let d := scale c.rr c.d c.η z
    let v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv d) (psiAt pkg c z y)
    let s := LaunchKernelCoV3D.cylS v
    (s = 0 ∨ 1 / 4 ≤ |LaunchKernelCoV3D.cylL v|) ∧ kernelTrue pkg c F z y i m = 0 ∨
    (0 < s ∧ |LaunchKernelCoV3D.cylL v| < 1 / 4 ∧
      let A := fderiv ℝ (psiAt pkg c z) y
      let B := fderiv ℝ (expAt pkg c z) (psiAt pkg c z y)
      let l := v 0 / s
      let cθ := v 1 / s
      let sθ := v 2 / s
      let κ := bendForm (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z)
        (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z)
        (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z) cθ sθ
      let vArr : Fin 3 → ℝ := fun a => (B (s⁻¹ • psiAt pkg c z y)) a / scale c.rr c.d c.η y a
      0 < A.toLinearMap.det ∧
      B.comp A = ContinuousLinearMap.id ℝ E3 ∧ A.comp B = ContinuousLinearMap.id ℝ E3 ∧
      kernelTrue pkg c F z y i m =
        2 * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) * s⁻¹ ^ 2 * A.toLinearMap.det *
          KernelToBox3D.ownBendWeight F (ScatteringTensorFrozenOp3D.chiScaleRadius F)
            (ScatteringTensorFrozenOp3D.chiScale F) κ l *
          psiCut cutEps l ^ 2 *
          rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) *
          kernelTensorVec l cθ sθ i *
          kernelTensorVec (vArr 0) (vArr 1) (vArr 2) m) := by
  intro d v s
  have hηKB : c.η ≤ min (etaKernel D hDR pkg) (etaBend D) := hη.trans (min_le_left _ _)
  have hηZeta : c.η ≤ NormalCutFlowKernel3D.etaZeta D :=
    (hηKB.trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη_pkg : c.η ≤ pkg.η₁ :=
    (hηKB.trans (min_le_left _ _)).trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  set M₂ := pkg.M₂; set M₃ := pkg.M₃; set ρ_hi := rhoHi K
  set C_err := 12 * M₂ * (1 + M₂ + M₃) * (1 + ρ_hi) + 4 * M₃ * ρ_hi + 32 * M₂ + 1
  set ρ_diam := min (min (1 / 2) (pkg.ρψ / 6))
    (min (min (NormalCutFlowKernel3D.safeExpRad pkg / 4) (1 / (4 * (M₂ + M₃ + 1))))
      (min (famMD D / (40 * C_err)) (2 / (303 * (√(famMD D) + 1)))))
  have hρd_pos : 0 < ρ_diam := by
    have := pkg.hρψ; have := NormalCutFlowKernel3D.safeExpRad_pos pkg
    have := pkg.hM₂; have := pkg.hM₃; have := rhoHi_pos K
    exact lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  have hηDiam : c.η ≤ NormalCutFlowKernel3D.etaDiam K ρ_diam :=
    hη.trans ((min_le_right _ _).trans (min_le_left _ _))
  by_cases hs0 : s = 0
  · left
    refine ⟨Or.inl hs0, ?_⟩
    unfold kernelTrue LaunchKernelCoV3D.launchKernel LaunchKernelCoV3D.launchDens
    change c.ch.region.indicator (fun _ => (1 : ℝ)) y *
      ((|d 0 * d 1 * d 2| * s ^ 2 * _)⁻¹ * _) = 0
    rw [hs0]; simp
  · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
    by_cases hl : 1 / 4 ≤ |LaunchKernelCoV3D.cylL v|
    · left
      refine ⟨Or.inr hl, ?_⟩
      unfold kernelTrue LaunchKernelCoV3D.launchKernel
      have hψ0 : psiCut cutEps (LaunchKernelCoV3D.cylL v) = 0 :=
        psiCut_eq_zero cutEps_pos (by unfold cutEps; linarith)
      have hv_neg : KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv d) (-psiAt pkg c z y) = -v := by
        simp [v, map_neg]
      have hl_neg : LaunchKernelCoV3D.cylL (-v) = -LaunchKernelCoV3D.cylL v := by
        unfold LaunchKernelCoV3D.cylL LaunchKernelCoV3D.cylS
        simp [neg_div]
      have hqpos0 : NormalCutFlowKernel3D.launchAmp pkg c F z i m
          (LaunchKernelCoV3D.launchCoord d (psiAt pkg c z) y) = 0 := by
        unfold NormalCutFlowKernel3D.launchAmp wtPsi NormalOpPsiCut3D.psiCutWeight
        simp [LaunchKernelCoV3D.launchCoord, v, hψ0]
      have hqneg0 : NormalCutFlowKernel3D.launchAmp pkg c F z i m
          (LaunchSphereCoV3D.flipS
            (LaunchKernelCoV3D.launchCoord d (fun y' => -psiAt pkg c z y') y)) = 0 := by
        unfold NormalCutFlowKernel3D.launchAmp wtPsi NormalOpPsiCut3D.psiCutWeight
        simp only [LaunchSphereCoV3D.flipS, LaunchKernelCoV3D.launchCoord]
        rw [hv_neg, hl_neg, neg_neg, hψ0]; ring
      rw [hqpos0, hqneg0]; ring
    · right
      push Not at hl
      refine ⟨hs_pos, hl, ?_⟩
      intro A B l cθ sθ κ vArr
      have hz_half : ‖z‖ ≤ 1 / 2 :=
        (NormalCutFlowKernel3D.norm_le_half_of_etaDiam hρd_pos hηDiam hz).trans (by
          have : ρ_diam ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith)
      have hyz : ‖y - z‖ ≤ pkg.ρψ := by
        have h1 := NormalCutFlowKernel3D.cap_diam_small hρd_pos hηDiam hz hy
        have h2 : ρ_diam ≤ pkg.ρψ / 6 := (min_le_left _ _).trans (min_le_right _ _)
        linarith [pkg.hρψ]
      obtain ⟨hBA, hAB⟩ := fderiv_expAt_comp_fderiv_psiAt pkg hη_pkg (by linarith) hyz
      -- `det A > 0` because `‖A - id‖ ≤ M₂ ‖y - z‖ ≤ 1 / 4` (so `B.det` and `A.det` are positive!)
      have hball_psi : psiAt pkg c z y ∈ Metric.ball 0 (NormalCutFlowKernel3D.safeExpRad pkg) := by
        have h1 := NormalCutFlowKernel3D.cap_diam_small hρd_pos hηDiam hz hy
        have h2 : ρ_diam ≤ pkg.ρψ / 6 := (min_le_left _ _).trans (min_le_right _ _)
        have hpsi_le : ‖psiAt pkg c z y‖ ≤ 2 * ‖y - z‖ :=
          psiAt_norm_le_two_dist pkg c hη_pkg hz_half (by rw [dist_eq_norm]; linarith [pkg.hρψ])
        rw [Metric.mem_ball, dist_zero_right]
        have h3 : ρ_diam ≤ NormalCutFlowKernel3D.safeExpRad pkg / 4 :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
        linarith
      -- Connect `B.toLinearMap.det > 0` by `det_pos_of_norm_sub_id_lt_half` on `t ↦ (1 - t) I + t B`
      -- (elementary 3×3 diagonally dominant determinant: for `‖B - I‖ ≤ 1/2`, `|E_ab| ≤ 1/2`, WAIT:
      -- `‖B - I‖ ≤ 1/2` gives `det B > 0` directly via `t ∈ [0, 1] ↦ det (I + t (B - I)) ≠ 0` by IVT!)
      have hB_det_pos : 0 < B.toLinearMap.det := by
        have hsub := NormalCutFlowKernel3D.expAt_fderiv_sub_id_le pkg c hη_pkg hz_half hball_psi
        set E := B - ContinuousLinearMap.id ℝ E3
        let p : ℝ → ℝ := fun t => (ContinuousLinearMap.id ℝ E3 + t • E).toLinearMap.det
        have hp_cont : Continuous p := by
          have hlin : Continuous fun t : ℝ =>
              LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
                (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
                (ContinuousLinearMap.id ℝ E3 + t • E).toLinearMap := by
            refine continuous_matrix fun a b => ?_
            simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
              ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
              ContinuousLinearMap.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            fun_prop
          have heq : p = fun t => Matrix.det (LinearMap.toMatrix
              (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
              (ContinuousLinearMap.id ℝ E3 + t • E).toLinearMap) := by
            ext t; exact (LinearMap.det_toMatrix _ _).symm
          rw [heq]; exact Continuous.matrix_det hlin
        have hp_ne : ∀ t ∈ Icc (0 : ℝ) 1, p t ≠ 0 := by
          intro t ht h0
          have hker : ∃ x : E3, x ≠ 0 ∧ (ContinuousLinearMap.id ℝ E3 + t • E) x = 0 := by
            by_contra hall; push Not at hall
            have hinj : Function.Injective (ContinuousLinearMap.id ℝ E3 + t • E).toLinearMap := by
              rw [injective_iff_map_eq_zero]
              intro x hx; by_contra hne; exact hall x hne hx
            have hbi := (LinearMap.injective_iff_surjective.1 hinj)
            have hunit : IsUnit (ContinuousLinearMap.id ℝ E3 + t • E).toLinearMap :=
              Module.End.isUnit_iff.2 ⟨hinj, hbi⟩
            exact (LinearMap.isUnit_det_of_left_inverse _ _ hunit.exists_left_inv.choose_spec).ne_zero h0
          obtain ⟨x, hx0, hxeq⟩ := hker
          have hx_eq : x = -(t • E x) := eq_neg_of_add_eq_zero_left hxeq
          have hnorm : ‖x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
            calc ‖x‖ = ‖-(t • E x)‖ := by rw [hx_eq]
              _ = |t| * ‖E x‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
              _ ≤ 1 * (‖E‖ * ‖x‖) := mul_le_mul (by rw [abs_of_nonneg ht.1]; exact ht.2)
                  (ContinuousLinearMap.le_opNorm E x) (norm_nonneg _) zero_le_one
              _ ≤ 1 * ((1 / 2 : ℝ) * ‖x‖) := by gcongr
              _ = (1 / 2 : ℝ) * ‖x‖ := one_mul _
          linarith [norm_pos_iff.2 hx0]
        by_contra hle; push Not at hle
        have hlt : p 1 < 0 := lt_of_le_of_ne (by simpa [p, E] using hle)
          (hp_ne 1 ⟨zero_le_one, le_rfl⟩)
        have hp0 : p 0 = 1 := by simp [p]
        have hmem : (0 : ℝ) ∈ Icc (p 1) (p 0) := ⟨hlt.le, by linarith⟩
        obtain ⟨t, ht, hpt⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
          hp_cont.continuousOn hmem
        exact hp_ne t ht hpt
      have hdet_mul : B.toLinearMap.det * A.toLinearMap.det = 1 := by
        rw [← LinearMap.det_comp]; change (B.comp A).toLinearMap.det = 1
        rw [hBA]; simp
      have hA_det_pos : 0 < A.toLinearMap.det := by
        by_contra hle; push Not at hle
        have : B.toLinearMap.det * A.toLinearMap.det ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hB_det_pos.le hle
        linarith
      have hdet_inv : |B.toLinearMap.det|⁻¹ = A.toLinearMap.det := by
        rw [abs_of_pos hB_det_pos]
        exact eq_of_mul_eq_mul_left hB_det_pos.ne' (by rw [mul_inv_cancel₀ hB_det_pos.ne', hdet_mul])
      refine ⟨hA_det_pos, hBA, hAB, ?_⟩
      -- Now evaluate `kernelTrue` explicitly on `qpos` and `qneg`, showing `qneg = qpos`!
      set qpos := LaunchKernelCoV3D.launchCoord d (psiAt pkg c z) y
      set qneg := LaunchSphereCoV3D.flipS
        (LaunchKernelCoV3D.launchCoord d (fun y' => -psiAt pkg c z y') y)
      have hcos : Real.cos qpos.1 = cθ := by
        have h1 : Complex.cos_arg := Complex.cos_arg
        unfold qpos LaunchKernelCoV3D.launchCoord LaunchKernelCoV3D.cylθ
        set ζ : ℂ := ⟨v 1, v 2⟩
        have hζ_norm : ‖ζ‖ = s := by
          rw [Complex.norm_def, Complex.normSq_apply]; dsimp only [ζ, s, LaunchKernelCoV3D.cylS]
          congr 1; ring
        have hζ_ne : ζ ≠ 0 := by intro h; rw [h, norm_zero] at hζ_norm; linarith
        simpa [ζ, hζ_norm, cθ, v] using Complex.cos_arg hζ_ne
      have hsin : Real.sin qpos.1 = sθ := by
        unfold qpos LaunchKernelCoV3D.launchCoord LaunchKernelCoV3D.cylθ
        set ζ : ℂ := ⟨v 1, v 2⟩
        have hζ_norm : ‖ζ‖ = s := by
          rw [Complex.norm_def, Complex.normSq_apply]; dsimp only [ζ, s, LaunchKernelCoV3D.cylS]
          congr 1; ring
        simpa [ζ, hζ_norm, sθ, v] using Complex.sin_arg ζ
      have hd_ne : ∀ idx : Fin 3, d idx ≠ 0 := fun idx =>
        PolarCapScatChart3D.scale_ne_zero c.s₀_pos hz.1.ne' idx
      have hv_re : KernelToBox3D.diagLin d v = psiAt pkg c z y := by
        ext idx; simp [v, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv,
          mul_inv_cancel_left₀ (hd_ne idx)]
      have hW_pos : KernelToBox3D.diagLin d (LaunchSphereCoV3D.lv qpos.2.1 qpos.1) =
          s⁻¹ • psiAt pkg c z y := by
        rw [← hv_re]
        ext idx; fin_cases idx
        · simp [KernelToBox3D.diagLin_apply, LaunchSphereCoV3D.lv, qpos, LaunchKernelCoV3D.launchCoord,
            LaunchKernelCoV3D.cylL, v, s]; ring
        · simp [KernelToBox3D.diagLin_apply, LaunchSphereCoV3D.lv, hcos, cθ]; ring
        · simp [KernelToBox3D.diagLin_apply, LaunchSphereCoV3D.lv, hsin, sθ]; ring
      have hsW_pos : qpos.2.2 • KernelToBox3D.diagLin d (LaunchSphereCoV3D.lv qpos.2.1 qpos.1) =
          psiAt pkg c z y := by
        rw [hW_pos, show qpos.2.2 = s from rfl, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      have hqpos_amp : NormalCutFlowKernel3D.launchAmp pkg c F z i m qpos =
          KernelToBox3D.ownBendWeight F (ScatteringTensorFrozenOp3D.chiScaleRadius F)
            (ScatteringTensorFrozenOp3D.chiScale F) κ l *
          psiCut cutEps l ^ 2 *
          rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) *
          kernelTensorVec l cθ sθ i *
          kernelTensorVec (vArr 0) (vArr 1) (vArr 2) m := by
        unfold NormalCutFlowKernel3D.launchAmp
        have hexp_y : expAt pkg c z (qpos.2.2 • KernelToBox3D.diagLin d
            (LaunchSphereCoV3D.lv qpos.2.1 qpos.1)) = y := by
          rw [hsW_pos]; exact (pkg.hball c hη_pkg z y (by linarith) hyz).2.2.2.2
        have hvel : NormalCutFlowKernel3D.expArrivalVel pkg c z qpos = WithLp.toLp 2 vArr := by
          ext a
          unfold NormalCutFlowKernel3D.expArrivalVel
          change (fderiv ℝ (expAt pkg c z) (qpos.2.2 • KernelToBox3D.diagLin d
            (LaunchSphereCoV3D.lv qpos.2.1 qpos.1)) (KernelToBox3D.diagLin d
            (LaunchSphereCoV3D.lv qpos.2.1 qpos.1))) a /
            scale c.rr c.d c.η (expAt pkg c z (qpos.2.2 • KernelToBox3D.diagLin d
              (LaunchSphereCoV3D.lv qpos.2.1 qpos.1))) a = vArr a
          rw [hsW_pos, hW_pos, hexp_y]; rfl
        have hwt : wtPsi K c F z qpos.2.1 qpos.1 =
            KernelToBox3D.ownBendWeight F (ScatteringTensorFrozenOp3D.chiScaleRadius F)
              (ScatteringTensorFrozenOp3D.chiScale F) κ l * psiCut cutEps l ^ 2 := by
          rw [NormalCutFlowKernel3D.wtPsi_eq_uncut D c hηZeta hz]
          have hκ_eq : ownBendAt c z qpos.1 = κ := by
            unfold ownBendAt; rw [hcos, hsin]
          rw [hκ_eq]; rfl
        have hx_y : c.ch.x y = xc c.rr c.d c.η y := rfl
        have hx_z : c.ch.x z = xc c.rr c.d c.η z := rfl
        dsimp only []
        rw [hexp_y, Set.indicator_of_mem hy, one_mul, hwt, hvel, hcos, hsin, hx_y, hx_z]
        rfl
      have hqneg_amp : NormalCutFlowKernel3D.launchAmp pkg c F z i m qneg =
          NormalCutFlowKernel3D.launchAmp pkg c F z i m qpos := by
        have hv_neg : KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv d) (-psiAt pkg c z y) = -v := by
          simp [v, map_neg]
        have hs_neg : LaunchKernelCoV3D.cylS (-v) = s := by
          unfold LaunchKernelCoV3D.cylS; simp [s]
        have hl_neg : LaunchKernelCoV3D.cylL (-v) = -l := by
          unfold LaunchKernelCoV3D.cylL; rw [hs_neg]; simp [l, neg_div]
        have hcos_neg : Real.cos qneg.1 = -cθ := by
          unfold qneg LaunchSphereCoV3D.flipS LaunchKernelCoV3D.launchCoord LaunchKernelCoV3D.cylθ
          rw [hv_neg]
          set ζ : ℂ := ⟨-v 1, -v 2⟩
          have hζ_norm : ‖ζ‖ = s := by
            rw [Complex.norm_def, Complex.normSq_apply]; dsimp only [ζ, s, LaunchKernelCoV3D.cylS]
            congr 1; ring
          have hζ_ne : ζ ≠ 0 := by intro h; rw [h, norm_zero] at hζ_norm; linarith
          simpa [ζ, hζ_norm, cθ, neg_div] using Complex.cos_arg hζ_ne
        have hsin_neg : Real.sin qneg.1 = -sθ := by
          unfold qneg LaunchSphereCoV3D.flipS LaunchKernelCoV3D.launchCoord LaunchKernelCoV3D.cylθ
          rw [hv_neg]
          set ζ : ℂ := ⟨-v 1, -v 2⟩
          have hζ_norm : ‖ζ‖ = s := by
            rw [Complex.norm_def, Complex.normSq_apply]; dsimp only [ζ, s, LaunchKernelCoV3D.cylS]
            congr 1; ring
          simpa [ζ, hζ_norm, sθ, neg_div] using Complex.sin_arg ζ
        have hqneg_l : qneg.2.1 = -l := by
          simp only [qneg, LaunchSphereCoV3D.flipS, LaunchKernelCoV3D.launchCoord]
          rw [hv_neg, hl_neg]
        have hqneg_s : qneg.2.2 = -s := by
          simp only [qneg, LaunchSphereCoV3D.flipS, LaunchKernelCoV3D.launchCoord]
          rw [hv_neg, hs_neg]
        have hW_neg : KernelToBox3D.diagLin d (LaunchSphereCoV3D.lv qneg.2.1 qneg.1) =
            -(s⁻¹ • psiAt pkg c z y) := by
          rw [← hv_re]
          ext idx; fin_cases idx
          · simp [KernelToBox3D.diagLin_apply, LaunchSphereCoV3D.lv, hqneg_l, l]; ring
          · simp [KernelToBox3D.diagLin_apply, LaunchSphereCoV3D.lv, hcos_neg, cθ]; ring
          · simp [KernelToBox3D.diagLin_apply, LaunchSphereCoV3D.lv, hsin_neg, sθ]; ring
        have hsW_neg : qneg.2.2 • KernelToBox3D.diagLin d (LaunchSphereCoV3D.lv qneg.2.1 qneg.1) =
            psiAt pkg c z y := by
          rw [hW_neg, hqneg_s, smul_neg, neg_smul, neg_neg, smul_smul,
            mul_inv_cancel₀ hs_pos.ne', one_smul]
        have hexp_y : expAt pkg c z (qneg.2.2 • KernelToBox3D.diagLin d
            (LaunchSphereCoV3D.lv qneg.2.1 qneg.1)) = y := by
          rw [hsW_neg]; exact (pkg.hball c hη_pkg z y (by linarith) hyz).2.2.2.2
        have hvel_neg : NormalCutFlowKernel3D.expArrivalVel pkg c z qneg = WithLp.toLp 2 (-vArr) := by
          ext a
          unfold NormalCutFlowKernel3D.expArrivalVel
          change (fderiv ℝ (expAt pkg c z) (qneg.2.2 • KernelToBox3D.diagLin d
            (LaunchSphereCoV3D.lv qneg.2.1 qneg.1)) (KernelToBox3D.diagLin d
            (LaunchSphereCoV3D.lv qneg.2.1 qneg.1))) a /
            scale c.rr c.d c.η (expAt pkg c z (qneg.2.2 • KernelToBox3D.diagLin d
              (LaunchSphereCoV3D.lv qneg.2.1 qneg.1))) a = -vArr a
          rw [hsW_neg, hW_neg, hexp_y, map_neg, PiLp.neg_apply, neg_div]; rfl
        have hwt_neg : wtPsi K c F z qneg.2.1 qneg.1 =
            KernelToBox3D.ownBendWeight F (ScatteringTensorFrozenOp3D.chiScaleRadius F)
              (ScatteringTensorFrozenOp3D.chiScale F) κ l * psiCut cutEps l ^ 2 := by
          rw [NormalCutFlowKernel3D.wtPsi_eq_uncut D c hηZeta hz, hqneg_l]
          have hκ_eq : ownBendAt c z qneg.1 = κ := by
            unfold ownBendAt bendForm; rw [hcos_neg, hsin_neg]; dsimp only [κ, bendForm]; ring
          rw [hκ_eq, ScatCutKernelFourier3D.psiCut_even]
          unfold KernelToBox3D.ownBendWeight; rw [neg_sq]
        rw [hqpos_amp]
        unfold NormalCutFlowKernel3D.launchAmp
        dsimp only []
        rw [hexp_y, Set.indicator_of_mem hy, one_mul, hwt_neg, hvel_neg, hqneg_l, hcos_neg, hsin_neg]
        change _ * kernelTensorVec (-l) (-cθ) (-sθ) i *
            kernelTensorVec (-vArr 0) (-vArr 1) (-vArr 2) m = _
        rw [kernelTensorVec_neg, kernelTensorVec_neg]; rfl
      have hd_prod : |d 0 * d 1 * d 2|⁻¹ = ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4 := by
        have hxz := hz.1; have hρz := PolarCapScatChart3D.ρc_pos c.s₀_pos z
        dsimp only [d, scale]; rw [abs_of_pos (by positivity)]
        field_simp [hxz.ne', hρz.ne']; ring
      unfold kernelTrue LaunchKernelCoV3D.launchKernel LaunchKernelCoV3D.launchDens
      rw [Set.indicator_of_mem hy, one_mul, hqneg_amp, hqpos_amp]
      change (|d 0 * d 1 * d 2| * s ^ 2 * |B.toLinearMap.det|)⁻¹ * _ = _
      rw [mul_inv, mul_inv, hd_prod, hdet_inv, inv_pow]
      ring

end FarKernelDeriv

/-! ### Hook 2 Part D: `hasDerivAt_sT_phi_kernelTrue_far` (Zero-`sorry` `x`-Uniform `Z_k`-Derivative) -/

section FarKernelZDeriv

variable {K : ChartClass}

/-- First derivative of `κ ↦ launchMoment F (chiScaleRadius F) (chiScale F) κ / (2 * κ)` for
`κ > 0`, with explicit uniform bound on `κ ≥ κ_min`. -/
private lemma hasDerivAt_launchMoment_div {F κ_min : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) :
    ∃ M_χ : ℝ, 0 ≤ M_χ ∧
      ∀ κ : ℝ, κ_min ≤ κ →
        ∃ dM : ℝ, HasDerivAt (fun k => KernelToBox3D.launchMoment F
            (ScatteringTensorFrozenOp3D.chiScaleRadius F)
            (ScatteringTensorFrozenOp3D.chiScale F) k / (2 * k)) dM κ ∧
          |dM| ≤ M_χ := by
  set S := ScatteringTensorFrozenOp3D.chiScaleRadius F
  have hS : 0 < S := ScatteringTensorFrozenOp3D.chiScaleRadius_pos hF
  have hFS2 : F * S ^ 2 = 1 := by
    dsimp only [S, ScatteringTensorFrozenOp3D.chiScaleRadius]
    rw [div_pow, one_pow, Real.sq_sqrt hF.le]; field_simp [hF.ne']
  set B₀ : ℝ := 2 * S * rexp (1 / (2 * κ_min))
  set B₁ : ℝ := 2 * S * rexp (1 / (2 * κ_min)) / (2 * κ_min ^ 2)
  set M_χ : ℝ := (B₁ * (2 * κ_min) + B₀ * 2) / (2 * κ_min) ^ 2 + B₁ / (2 * κ_min)
  refine ⟨M_χ, by positivity, fun κ hκ => ?_⟩
  have hκ0 : 0 < κ := hκmin.trans_le hκ
  -- Differentiate `k ↦ ∫ s in (-S)..S, (chiScale F s)^2 * rexp (F * s^2 / (2 * k))` at `κ`
  let φ : ℝ → ℝ → ℝ := fun k s =>
    ScatteringTensorFrozenOp3D.chiScale F s ^ 2 * rexp (F * s ^ 2 / (2 * k))
  let φ' : ℝ → ℝ → ℝ := fun k s =>
    ScatteringTensorFrozenOp3D.chiScale F s ^ 2 * rexp (F * s ^ 2 / (2 * k)) *
      (-(F * s ^ 2 / (2 * k ^ 2)))
  have hφ_deriv : ∀ k ∈ Ioo (κ / 2) (2 * κ), ∀ s ∈ Ioc (-S) S, HasDerivAt (fun x => φ x s) (φ' k s) k := by
    intro k hk s _
    have hk0 : 0 < k := lt_trans (by positivity) hk.1
    have hinv : HasDerivAt (fun x : ℝ => F * s ^ 2 / (2 * x)) (-(F * s ^ 2 / (2 * k ^ 2))) k := by
      have h1 : HasDerivAt (fun x : ℝ => (F * s ^ 2 / 2) * x⁻¹) ((F * s ^ 2 / 2) * (-(k ^ 2)⁻¹)) k :=
        (hasDerivAt_inv hk0.ne').const_mul (F * s ^ 2 / 2)
      have hfun : (fun x : ℝ => (F * s ^ 2 / 2) * x⁻¹) = fun x : ℝ => F * s ^ 2 / (2 * x) := by
        ext x; ring
      rw [hfun] at h1
      exact h1.congr_deriv (by ring)
    exact (hinv.exp.const_mul (ScatteringTensorFrozenOp3D.chiScale F s ^ 2)).congr_deriv (by ring)
  have hbound : ∀ k ∈ Ioo (κ / 2) (2 * κ), ∀ s ∈ Ioc (-S) S,
      ‖φ' k s‖ ≤ rexp (1 / κ_min) * (2 / κ_min ^ 2) := by
    intro k hk s hs
    have hk0 : 0 < k := lt_trans (by positivity) hk.1
    have hk_ge : κ_min / 2 ≤ k := by linarith [hk.1]
    have hs2 : s ^ 2 ≤ S ^ 2 := by
      have habs : |s| ≤ S := abs_le.2 ⟨hs.1.le, hs.2⟩
      rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) habs 2
    have hFs2 : F * s ^ 2 ≤ 1 := by nlinarith [hFS2, hF]
    have hchi1 : ScatteringTensorFrozenOp3D.chiScale F s ^ 2 ≤ 1 := by
      have h0 := ScatteringTensorFrozenOp3D.chiScale_nonneg F s
      have h1 := ScatteringTensorFrozenOp3D.chiScale_le_one F s
      nlinarith
    rw [Real.norm_eq_abs]; dsimp only [φ']
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _), abs_neg,
      abs_of_nonneg (by positivity)]
    have hexp : rexp (F * s ^ 2 / (2 * k)) ≤ rexp (1 / κ_min) := by
      refine Real.exp_le_exp.2 ?_
      calc F * s ^ 2 / (2 * k) ≤ 1 / (2 * (κ_min / 2)) :=
            div_le_div₀ zero_le_one hFs2 (by positivity) (by linarith)
        _ = 1 / κ_min := by ring
    have hfrac : F * s ^ 2 / (2 * k ^ 2) ≤ 2 / κ_min ^ 2 := by
      calc F * s ^ 2 / (2 * k ^ 2) ≤ 1 / (2 * (κ_min / 2) ^ 2) :=
            div_le_div₀ zero_le_one hFs2 (by positivity) (by nlinarith)
        _ = 2 / κ_min ^ 2 := by field_simp [hκmin.ne']; ring
    calc _ ≤ 1 * rexp (1 / κ_min) * (2 / κ_min ^ 2) := by gcongr
      _ = rexp (1 / κ_min) * (2 / κ_min ^ 2) := one_mul _
  have hmem_nhds : Ioo (κ / 2) (2 * κ) ∈ 𝓝 κ :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hmeas_φ : ∀ᶠ k in 𝓝 κ, AEStronglyMeasurable (φ k) (volume.restrict (Ioc (-S) S)) := by
    filter_upwards [hmem_nhds] with k hk
    have hk0 : 0 < k := lt_trans (by positivity) hk.1
    exact (((ScatteringTensorFrozenOp3D.continuous_chiScale F).pow 2).mul
      (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
  have hint_φ : IntegrableOn (φ κ) (Ioc (-S) S) volume :=
    (((ScatteringTensorFrozenOp3D.continuous_chiScale F).pow 2).mul
      (Real.continuous_exp.comp (by fun_prop))).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hmeas_φ' : AEStronglyMeasurable (φ' κ) (volume.restrict (Ioc (-S) S)) :=
    ((((ScatteringTensorFrozenOp3D.continuous_chiScale F).pow 2).mul
      (Real.continuous_exp.comp (by fun_prop))).mul (by fun_prop)).aestronglyMeasurable
  have hdom_int : IntegrableOn (fun _ : ℝ => rexp (1 / κ_min) * (2 / κ_min ^ 2)) (Ioc (-S) S) volume :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hdiff_set := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (-S) S))
    hmem_nhds hmeas_φ hint_φ hmeas_φ'
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs k hk => hbound k hk s hs)
    hdom_int
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs k hk => hφ_deriv k hk s hs)).2
  have hfun_eq : (fun k => ∫ s in Ioc (-S) S, φ k s) =
      fun k => KernelToBox3D.launchMoment F S (ScatteringTensorFrozenOp3D.chiScale F) k := by
    ext k; unfold KernelToBox3D.launchMoment
    rw [intervalIntegral.integral_of_le (by linarith : -S ≤ S)]
  rw [hfun_eq] at hdiff_set
  have hden : HasDerivAt (fun k : ℝ => 2 * k) 2 κ := by
    simpa using (hasDerivAt_id κ).const_mul 2
  have hq := hdiff_set.div hden (by positivity)
  refine ⟨_, hq, ?_⟩
  -- Bound `|∫ s in Ioc (-S) S, φ' κ s| ≤ B₁` and `|launchMoment κ| ≤ B₀`
  have hI0 : |KernelToBox3D.launchMoment F S (ScatteringTensorFrozenOp3D.chiScale F) κ| ≤ B₀ := by
    unfold KernelToBox3D.launchMoment
    rw [intervalIntegral.integral_of_le (by linarith : -S ≤ S)]
    calc |∫ s in Ioc (-S) S, φ κ s| ≤ ∫ s in Ioc (-S) S, |φ κ s| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioc (-S) S, rexp (1 / (2 * κ_min)) := by
          refine setIntegral_mono_on hint_φ.abs (integrableOn_const (by simp [Real.volume_Ioc]))
            measurableSet_Ioc fun s hs => ?_
          have hs2 : s ^ 2 ≤ S ^ 2 := by
            rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) (abs_le.2 ⟨hs.1.le, hs.2⟩) 2
          have hFs2 : F * s ^ 2 ≤ 1 := by nlinarith [hFS2, hF]
          have hchi1 : ScatteringTensorFrozenOp3D.chiScale F s ^ 2 ≤ 1 := by
            have h0 := ScatteringTensorFrozenOp3D.chiScale_nonneg F s
            have h1 := ScatteringTensorFrozenOp3D.chiScale_le_one F s; nlinarith
          dsimp only [φ]
          rw [abs_of_nonneg (by positivity)]
          have hexp : rexp (F * s ^ 2 / (2 * κ)) ≤ rexp (1 / (2 * κ_min)) :=
            Real.exp_le_exp.2 (div_le_div₀ zero_le_one hFs2 (by positivity) (by linarith))
          nlinarith
      _ = B₀ := by
          simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith : 0 ≤ S - -S)]
          dsimp only [B₀]; ring
  have hI1 : |∫ s in Ioc (-S) S, φ' κ s| ≤ B₁ := by
    have hint_φ' : IntegrableOn (φ' κ) (Ioc (-S) S) volume :=
      hdom_int.mono' hmeas_φ' (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
        hbound κ ⟨by linarith, by linarith⟩ s hs)
    calc |∫ s in Ioc (-S) S, φ' κ s| ≤ ∫ s in Ioc (-S) S, |φ' κ s| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioc (-S) S, rexp (1 / (2 * κ_min)) / (2 * κ_min ^ 2) := by
          refine setIntegral_mono_on hint_φ'.abs (integrableOn_const (by simp [Real.volume_Ioc]))
            measurableSet_Ioc fun s hs => ?_
          have hs2 : s ^ 2 ≤ S ^ 2 := by
            rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) (abs_le.2 ⟨hs.1.le, hs.2⟩) 2
          have hFs2 : F * s ^ 2 ≤ 1 := by nlinarith [hFS2, hF]
          have hchi1 : ScatteringTensorFrozenOp3D.chiScale F s ^ 2 ≤ 1 := by
            have h0 := ScatteringTensorFrozenOp3D.chiScale_nonneg F s
            have h1 := ScatteringTensorFrozenOp3D.chiScale_le_one F s; nlinarith
          dsimp only [φ']
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _), abs_neg,
            abs_of_nonneg (by positivity)]
          have hexp : rexp (F * s ^ 2 / (2 * κ)) ≤ rexp (1 / (2 * κ_min)) :=
            Real.exp_le_exp.2 (div_le_div₀ zero_le_one hFs2 (by positivity) (by linarith))
          have hfrac : F * s ^ 2 / (2 * κ ^ 2) ≤ 1 / (2 * κ_min ^ 2) :=
            div_le_div₀ zero_le_one hFs2 (by positivity) (by nlinarith)
          calc _ ≤ 1 * rexp (1 / (2 * κ_min)) * (1 / (2 * κ_min ^ 2)) := by gcongr
            _ = rexp (1 / (2 * κ_min)) / (2 * κ_min ^ 2) := by ring
      _ = B₁ := by
          simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith : 0 ≤ S - -S)]
          dsimp only [B₁]; ring
  rw [abs_div, abs_of_pos (pow_pos (mul_pos two_pos hκ0) 2)]
  have hnum : |(∫ s in Ioc (-S) S, φ' κ s) * (2 * κ) -
      KernelToBox3D.launchMoment F S (ScatteringTensorFrozenOp3D.chiScale F) κ * 2| ≤
      B₁ * (2 * κ) + B₀ * 2 := by
    have h1 := abs_sub ((∫ s in Ioc (-S) S, φ' κ s) * (2 * κ))
      (KernelToBox3D.launchMoment F S (ScatteringTensorFrozenOp3D.chiScale F) κ * 2)
    rw [abs_mul, abs_mul, abs_of_pos (mul_pos two_pos hκ0), abs_of_pos two_pos] at h1
    nlinarith [hI0, hI1]
  calc _ ≤ (B₁ * (2 * κ) + B₀ * 2) / (2 * κ) ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = B₁ / (2 * κ) + B₀ * 2 / (2 * κ) ^ 2 := by field_simp [hκ0.ne']; ring
    _ ≤ B₁ / (2 * κ_min) + B₀ * 2 / (2 * κ_min) ^ 2 := by gcongr
    _ ≤ M_χ := by
        dsimp only [M_χ]
        have : 0 ≤ B₁ * (2 * κ_min) / (2 * κ_min) ^ 2 := by positivity
        have hrew : (B₁ * (2 * κ_min) + B₀ * 2) / (2 * κ_min) ^ 2 =
            B₁ * (2 * κ_min) / (2 * κ_min) ^ 2 + B₀ * 2 / (2 * κ_min) ^ 2 := add_div _ _ _
        linarith

/-- Derivative of a `3 × 3` invertible CLM inverse: if `A : ℝ → (E3 →L[ℝ] E3)` has derivative
`A'` at `0`, `B : ℝ → (E3 →L[ℝ] E3)` satisfies `A t ∘ B t = id` and `B t ∘ A t = id` near `0`,
and `A 0` has positive determinant, then `HasDerivAt B (-((B 0).comp (A'.comp (B 0)))) 0`! -/
private lemma hasDerivAt_clm_inv_zero {A B : ℝ → E3 →L[ℝ] E3} {A' : E3 →L[ℝ] E3}
    (hA : HasDerivAt A A' 0) (hBA : ∀ᶠ t in 𝓝 (0 : ℝ), (B t).comp (A t) = ContinuousLinearMap.id ℝ E3)
    (hAB : ∀ᶠ t in 𝓝 (0 : ℝ), (A t).comp (B t) = ContinuousLinearMap.id ℝ E3)
    (hdet0 : (A 0).toLinearMap.det ≠ 0) :
    HasDerivAt B (-((B 0).comp (A'.comp (B 0)))) 0 := by
  -- Express `B t` via `Matrix.adjugate` on a neighborhood of `0` to get `DifferentiableAt ℝ B 0`!
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t => LinearMap.toMatrix e e (A t).toLinearMap
  have hM_diff : DifferentiableAt ℝ M 0 := by
    -- `A ↦ LinearMap.toMatrix e e A.toLinearMap` is a continuous linear map!
    let toMat : (E3 →L[ℝ] E3) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun L => LinearMap.toMatrix e e L.toLinearMap
          map_add' := fun L₁ L₂ => by ext a b; simp [LinearMap.toMatrix_apply]
          map_smul' := fun r L => by ext a b; simp [LinearMap.toMatrix_apply] }
    exact (toMat.differentiableAt.comp 0 hA.differentiableAt)
  have hdet_eq : ∀ t, (M t).det = (A t).toLinearMap.det := fun t => LinearMap.det_toMatrix e _
  have hdet_ne : (M 0).det ≠ 0 := by rwa [hdet_eq]
  have hdet_diff : DifferentiableAt ℝ (fun t => (M t).det) 0 := by
    have hfin : (fun t => (M t).det) = fun t =>
        M t 0 0 * M t 1 1 * M t 2 2 - M t 0 0 * M t 1 2 * M t 2 1 -
        M t 0 1 * M t 1 0 * M t 2 2 + M t 0 1 * M t 1 2 * M t 2 0 +
        M t 0 2 * M t 1 0 * M t 2 1 - M t 0 2 * M t 1 1 * M t 2 0 := by
      ext t; exact Matrix.det_fin_three (M t)
    rw [hfin]
    have hent : ∀ a b : Fin 3, DifferentiableAt ℝ (fun t => M t a b) 0 := fun a b => by
      have hproj : ContinuousLinearMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X => X a b
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      exact hproj.differentiableAt.comp 0 hM_diff
    fun_prop (disch := assumption)
  have hadj_diff : DifferentiableAt ℝ (fun t => (M t).adjugate) 0 := by
    -- Each entry of `adjugate` is a polynomial in the entries of `M` (`Matrix.adjugate_fin_three`)
    have hent : ∀ a b : Fin 3, DifferentiableAt ℝ (fun t => M t a b) 0 := fun a b => by
      have hproj : ContinuousLinearMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X => X a b
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      exact hproj.differentiableAt.comp 0 hM_diff
    refine differentiableAt_pi.2 fun a => differentiableAt_pi.2 fun b => ?_
    have hfun : (fun t => (M t).adjugate a b) = fun t => (M t).adjugate a b := rfl
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.head_fin_const] <;>
      fun_prop (disch := assumption)
  let fromMat : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (E3 →L[ℝ] E3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => (Matrix.toLin e e X).toContinuousLinearMap
        map_add' := fun X Y => by ext v; simp [Matrix.toLin_add]
        map_smul' := fun r X => by ext v; simp [Matrix.toLin_smul] }
  have hB_ev : B =ᶠ[𝓝 (0 : ℝ)] fun t => fromMat (((M t).det)⁻¹ • (M t).adjugate) := by
    have hne_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (M t).det ≠ 0 :=
      hdet_diff.continuousAt.eventually_ne hdet_ne
    filter_upwards [hBA, hAB, hne_ev] with t hBAt hABt hdet_t
    have hM_mul : LinearMap.toMatrix e e (B t).toLinearMap * M t = 1 := by
      rw [← LinearMap.toMatrix_mul, show (B t).toLinearMap * (A t).toLinearMap =
        ((B t).comp (A t)).toLinearMap from rfl, hBAt, ContinuousLinearMap.id_coe,
        LinearMap.toMatrix_id]
    have hM_inv : LinearMap.toMatrix e e (B t).toLinearMap = ((M t).det)⁻¹ • (M t).adjugate := by
      have hadj := Matrix.mul_adjugate (M t)
      have h1 : LinearMap.toMatrix e e (B t).toLinearMap * (M t * (M t).adjugate) =
          LinearMap.toMatrix e e (B t).toLinearMap * ((M t).det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
        rw [hadj]
      rw [← Matrix.mul_assoc, hM_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h1
      have h2 := congrArg (fun X => ((M t).det)⁻¹ • X) h1
      simpa [smul_smul, inv_mul_cancel₀ hdet_t] using h2.symm
    ext v
    have hlin := congrArg (fun X => Matrix.toLin e e X v) hM_inv
    simpa [fromMat, Matrix.toLin_toMatrix] using hlin
  have hB_diff : DifferentiableAt ℝ B 0 := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hB_ev
    exact fromMat.differentiableAt.comp 0 ((hdet_diff.inv hdet_ne).smul hadj_diff)
  -- Differentiate `B t ∘ A t = id` at `0`!
  have hprod : HasDerivAt (fun t => (B t).comp (A t))
      ((deriv B 0).comp (A 0) + (B 0).comp A') 0 :=
    hB_diff.hasDerivAt.clm_comp hA
  have hzero : HasDerivAt (fun t => (B t).comp (A t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.id ℝ E3)).congr_of_eventuallyEq hBA
  have hsum0 : (deriv B 0).comp (A 0) + (B 0).comp A' = 0 := hprod.unique hzero
  have hAB0 : (A 0).comp (B 0) = ContinuousLinearMap.id ℝ E3 := hAB.self_of_nhds
  have hderiv_eq : deriv B 0 = -((B 0).comp (A'.comp (B 0))) := by
    have h1 := congrArg (fun L : E3 →L[ℝ] E3 => L.comp (B 0)) hsum0
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_assoc, hAB0, ContinuousLinearMap.comp_id] at h1
    exact eq_neg_of_add_eq_zero_left h1
  rw [← hderiv_eq]
  exact hB_diff.hasDerivAt

end FarKernelZDeriv

/-! ### Hook 2 Part D2: Modular `x`-Uniform `Z_k`-Derivatives (`far_geom_derivs` & `far_matrix_vel_derivs`) -/

section FarKernelZDerivParts

variable {K : ChartClass}

/-- `psiScale R Z = 0` implies `phiScale R = 0` on an open neighborhood of `Z`! -/
private lemma phiScale_eventually_zero_of_psiScale_eq_zero {R : ℝ} (hR : 0 < R) {Z : E3}
    (hψ : psiScale R Z = 0) :
    phiScale R =ᶠ[𝓝 Z] 0 := by
  have hnot : Z ∉ boxSet (3 * R / 4) := by
    intro hmem
    have h1 : R⁻¹ • Z ∈ boxSet (3 / 4 : ℝ) := fun k => by
      have hk := hmem k
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hR]
      rw [inv_mul_le_iff₀ hR]; linarith
    have hψ1 : psiScale R Z = 1 := by
      unfold psiScale PolarBoxLargeScale3D.psiUnit BoxDataTransport3D.psi0
      exact BoxDataTransport3D.bumpBox_eq_one _ _ h1
    rw [hψ1] at hψ; norm_num at hψ
  have hex : ∃ a : Fin 3, 3 * R / 4 < |Z a| := by
    by_contra hall; push Not at hall; exact hnot hall
  obtain ⟨a, ha⟩ := hex
  have hopen : IsOpen {W : E3 | 3 * R / 4 < |W a|} :=
    isOpen_lt continuous_const ((EuclideanSpace.proj a).continuous.abs)
  filter_upwards [hopen.mem_nhds ha] with W hW
  by_contra hne
  have hmem : R⁻¹ • W ∈ boxSet (3 / 4 : ℝ) :=
    BoxDataTransport3D.mem_boxSet_of_bumpBox_ne _ _ hne
  have ha' := hmem a
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hR] at ha'
  rw [inv_mul_le_iff₀ hR] at ha'
  linarith

/-- Smooth branch-cut-free formula `kernelTrueSmooth` agreeing identically with `kernelTrue` on
`{z ∈ c.ch.region | cylS v > 0}` (for `c.η ≤ etaGlobalDecay`). -/
private def kernelTrueSmooth (pkg : CapExpPkg K) (c : ChartAt K) (F : ℝ) (z y : E3)
    (i m : Fin 6) : ℝ :=
  let d := scale c.rr c.d c.η z
  let v := KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv d) (psiAt pkg c z y)
  let s := LaunchKernelCoV3D.cylS v
  let A := fderiv ℝ (psiAt pkg c z) y
  let B := fderiv ℝ (expAt pkg c z) (psiAt pkg c z y)
  let l := v 0 / s
  let cθ := v 1 / s
  let sθ := v 2 / s
  let κ := bendForm (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z)
    (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z)
    (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z) cθ sθ
  let vArr : Fin 3 → ℝ := fun a => (B (s⁻¹ • psiAt pkg c z y)) a / scale c.rr c.d c.η y a
  2 * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) * s⁻¹ ^ 2 * A.toLinearMap.det *
    KernelToBox3D.ownBendWeight F (ScatteringTensorFrozenOp3D.chiScaleRadius F)
      (ScatteringTensorFrozenOp3D.chiScale F) κ l *
    psiCut cutEps l ^ 2 *
    rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) *
    kernelTensorVec l cθ sθ i *
    kernelTensorVec (vArr 0) (vArr 1) (vArr 2) m

private lemma kernelTrue_eq_smooth_of_cylS_pos (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) {c : ChartAt K} (hη : c.η ≤ etaGlobalDecay D hDR pkg)
    {F : ℝ} {z y : E3} (hz : z ∈ c.ch.region) (hy : y ∈ c.ch.region) (i m : Fin 6)
    (hs : 0 < LaunchKernelCoV3D.cylS (KernelToBox3D.diagLin
      (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η z)) (psiAt pkg c z y))) :
    kernelTrue pkg c F z y i m = kernelTrueSmooth pkg c F z y i m := by
  rcases kernelTrue_eq_two_posSheet D hDR pkg hη hz hy i m (F := F) with
    ⟨hbad, h0⟩ | ⟨_, _, _, _, _, heq⟩
  · rw [h0]
    rcases hbad with hs0 | hl
    · exact (hs.ne' hs0).elim
    · unfold kernelTrueSmooth
      have hψ0 : psiCut cutEps
          ((KernelToBox3D.diagLin (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η z))
            (psiAt pkg c z y)) 0 /
          LaunchKernelCoV3D.cylS (KernelToBox3D.diagLin
            (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η z)) (psiAt pkg c z y))) = 0 :=
        psiCut_eq_zero cutEps_pos (by unfold cutEps; exact hl)
      dsimp only []
      rw [hψ0]; ring
  · exact heq

/-- Polynomial absorption into `rexp (-(c / 2) * r)`: `(1 + r)^n * rexp (-c * r) ≤ C * rexp (-(c/2) r)`. -/
private lemma one_add_pow_mul_exp_neg_le (n : ℕ) {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    (1 + r) ^ n * rexp (-c * r) ≤ (2 ^ n * (1 + (2 / c) ^ n * (n.factorial : ℝ))) *
      rexp (-(c / 2) * r) := by
  have hr_pow : r ^ n * rexp (-(c / 2) * r) ≤ (2 / c) ^ n * (n.factorial : ℝ) := by
    have ht : 0 ≤ (c / 2) * r := by positivity
    have hexp := Real.sum_le_exp_of_nonneg ht (n + 1)
    have hterm : ((c / 2) * r) ^ n / (n.factorial : ℝ) ≤ rexp ((c / 2) * r) :=
      (Finset.single_le_sum (f := fun k => ((c / 2) * r) ^ k / (k.factorial : ℝ))
        (fun k _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_self n))).trans hexp
    have hmul : ((c / 2) * r) ^ n ≤ (n.factorial : ℝ) * rexp ((c / 2) * r) :=
      (div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos n))).1 hterm
    have hinv : rexp ((c / 2) * r) * rexp (-(c / 2) * r) = 1 := by
      rw [← Real.exp_add]; simp
    have hrew : r ^ n = (2 / c) ^ n * ((c / 2) * r) ^ n := by
      rw [← mul_pow]; congr 1; field_simp [hc.ne']
    calc r ^ n * rexp (-(c / 2) * r)
        = (2 / c) ^ n * (((c / 2) * r) ^ n * rexp (-(c / 2) * r)) := by rw [hrew]; ring
      _ ≤ (2 / c) ^ n * (((n.factorial : ℝ) * rexp ((c / 2) * r)) * rexp (-(c / 2) * r)) := by
          gcongr
      _ = (2 / c) ^ n * (n.factorial : ℝ) := by rw [mul_assoc, hinv, mul_one]
  have h1r : (1 + r) ^ n ≤ 2 ^ n * (1 + r ^ n) := by
    rcases le_total r 1 with h | h
    · calc (1 + r) ^ n ≤ (1 + 1) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
        _ = 2 ^ n * 1 := by ring
        _ ≤ 2 ^ n * (1 + r ^ n) := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hr n]) (by positivity)
    · calc (1 + r) ^ n ≤ (r + r) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
        _ = 2 ^ n * r ^ n := by rw [← two_mul, mul_pow]
        _ ≤ 2 ^ n * (1 + r ^ n) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsplit : rexp (-c * r) = rexp (-(c / 2) * r) * rexp (-(c / 2) * r) := by
    rw [← Real.exp_add]; congr 1; ring
  have he1 : rexp (-(c / 2) * r) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  calc (1 + r) ^ n * rexp (-c * r)
      ≤ (2 ^ n * (1 + r ^ n)) * (rexp (-(c / 2) * r) * rexp (-(c / 2) * r)) := by
        rw [hsplit]; gcongr
    _ = 2 ^ n * (rexp (-(c / 2) * r) + r ^ n * rexp (-(c / 2) * r)) * rexp (-(c / 2) * r) := by ring
    _ ≤ 2 ^ n * (1 + (2 / c) ^ n * (n.factorial : ℝ)) * rexp (-(c / 2) * r) := by gcongr

/-- Line derivative of `xc` and `ρc` along `t ↦ z + t • h`: both equal `ρc z * h 0`! -/
private lemma hasDerivAt_xc_line (c : ChartAt K) (z h : E3) :
    HasDerivAt (fun t : ℝ => xc c.rr c.d c.η (z + t • h)) (ρc c.rr c.d c.η z * h 0) 0 ∧
    HasDerivAt (fun t : ℝ => ρc c.rr c.d c.η (z + t • h)) (ρc c.rr c.d c.η z * h 0) 0 := by
  have h0 : HasDerivAt (fun t : ℝ => (z + t • h) 0) (h 0) 0 := by
    have heq : (fun t : ℝ => (z + t • h) 0) = fun t => z 0 + t * h 0 := by ext t; simp
    rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h 0)).const_add (z 0)
  have hexp : HasDerivAt (fun t : ℝ => rexp ((z + t • h) 0)) (rexp (z 0) * h 0) 0 := by
    simpa using h0.exp
  have hρ : HasDerivAt (fun t : ℝ => ρc c.rr c.d c.η (z + t • h)) (ρc c.rr c.d c.η z * h 0) 0 := by
    unfold ρc
    exact (hexp.const_mul (s₀ c.rr c.d c.η)).congr_deriv (by ring)
  have hxc : HasDerivAt (fun t : ℝ => xc c.rr c.d c.η (z + t • h)) (ρc c.rr c.d c.η z * h 0) 0 := by
    unfold xc ρc
    have h1 := ((hexp.sub_const 1).const_mul (s₀ c.rr c.d c.η))
    exact h1.congr_deriv (by ring)
  exact ⟨hxc, hρ⟩

/-- **Part 1 of `Z_k`-derivative (`far_geom_derivs`)**:
along `Z_t = Z + t • ej k`, `z_t = B_j.map Z_t = z + t • h_k`, proves `HasDerivAt` at `t = 0` AND
explicit `x`-independent bounds `≤ C * (1 + s^2)` on `v_t`, `s_t`, `l_t`, `cθ_t`, `sθ_t`, `κ_t`,
`sT_t`, `ρc_t / xc_t^4`, `rexp(F/xc y - F/xc z_t)` on `{0 < s ∧ |l| < 1/4 ∧ s_min ≤ s}`! -/
private lemma far_geom_derivs (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) {R : ℝ} (hR : 4 ≤ R) {c : ChartAt K} (hη : c.η ≤ etaFar D hDR pkg R)
    {F : ℝ} (hF : 1 ≤ F) {δ : ℝ}
    (j : (familyR c (lt_of_lt_of_le (by norm_num) hR)
      (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ).ι)
    {Z y : E3} (hZ : Z ∈ boxSet R) (hy : y ∈ c.ch.region) (k : Fin 3)
    (hs_ge : 2 * farSepConst K pkg ≤ LaunchKernelCoV3D.cylS (KernelToBox3D.diagLin
      (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η
        ((familyR c (lt_of_lt_of_le (by norm_num) hR)
          (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ).box j).B.map Z))
      (psiAt pkg c ((familyR c (lt_of_lt_of_le (by norm_num) hR)
        (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ).box j).B.map Z y)))
    (hl_lt : |LaunchKernelCoV3D.cylL (KernelToBox3D.diagLin
      (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η
        ((familyR c (lt_of_lt_of_le (by norm_num) hR)
          (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ).box j).B.map Z))
      (psiAt pkg c ((familyR c (lt_of_lt_of_le (by norm_num) hR)
        (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ).box j).B.map Z y))| <
      1 / 4) :
    let hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
    let P := familyR c hR0 (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ
    let Zt : ℝ → E3 := fun t => Z + t • WeakDerivToFourierH1_3D.ej k
    let zt : ℝ → E3 := fun t => (P.box j).B.map (Zt t)
    let vt : ℝ → E3 := fun t => KernelToBox3D.diagLin
      (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η (zt t))) (psiAt pkg c (zt t) y)
    let st : ℝ → ℝ := fun t => LaunchKernelCoV3D.cylS (vt t)
    let lt : ℝ → ℝ := fun t => vt t 0 / st t
    let cθt : ℝ → ℝ := fun t => vt t 1 / st t
    let sθt : ℝ → ℝ := fun t => vt t 2 / st t
    let κt : ℝ → ℝ := fun t => bendForm
      (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
      (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t))
      (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (zt t)) (cθt t) (sθt t)
    let s_min := 2 * farSepConst K pkg
    let C_z0 := 1 / (2 * K.rlo) + 2 * (pkg.M₂ + pkg.M₃)
    let C_dv := 64 + 16 * (1 + pkg.M₂) * (1 + 1 / K.rlo) + 16 * pkg.M₂ * rhoHi K * (4 + C_z0)
    let C_dl := (2 + 2 / s_min) * C_dv
    let C_dθ := (4 / s_min) * C_dv
    let M_κ := 2 * (rhoHi K * (|X0K K| + |X1K K|) + 1)
    let C_dκ := 16 * M_κ * (1 + 1 / K.rlo) + 8 * (rhoHi K * |X0K K| + 1) * C_dθ
    ∃ (dv : E3) (ds dl dcθ dsθ dκ dsT dρx deF : ℝ),
      HasDerivAt vt dv 0 ∧ (∀ a : Fin 3, |dv a| ≤ C_dv * (1 + st 0 ^ 2)) ∧
      HasDerivAt st ds 0 ∧ |ds| ≤ 2 * C_dv * (1 + st 0 ^ 2) ∧
      HasDerivAt lt dl 0 ∧ |dl| ≤ C_dl * (1 + st 0 ^ 2) ∧
      HasDerivAt cθt dcθ 0 ∧ |dcθ| ≤ C_dθ * (1 + st 0 ^ 2) ∧
      HasDerivAt sθt dsθ 0 ∧ |dsθ| ≤ C_dθ * (1 + st 0 ^ 2) ∧
      HasDerivAt κt dκ 0 ∧ |dκ| ≤ C_dκ * (1 + st 0 ^ 2) ∧
      HasDerivAt (fun t => sT c.ch 0 (P.box j).B (Zt t)) dsT 0 ∧
        |dsT| ≤ 16 * sT c.ch 0 (P.box j).B Z ∧
      HasDerivAt (fun t => ρc c.rr c.d c.η (zt t) / xc c.rr c.d c.η (zt t) ^ 4) dρx 0 ∧
        |dρx| ≤ 64 * (ρc c.rr c.d c.η (zt 0) / xc c.rr c.d c.η (zt 0) ^ 4) ∧
      HasDerivAt (fun t => rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η (zt t))) deF 0 ∧
        |deF| ≤ 8 * F * rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η (zt 0)) := by
  intro hR0 P Zt zt vt st lt cθt sθt κt s_min C_z0 C_dv C_dl C_dθ M_κ C_dκ
  have hZ4 : Z ∈ boxSet (4 * R) := fun a => (hZ a).trans (by linarith)
  have heq_box := box_xc_ρc_equiv D hDR pkg hR hη hF j hZ4
  have hη_gs : c.η ≤ etaGlobalSchur D hDR pkg := hη.trans (etaFar_le_globalSchur D hDR pkg R)
  have hηD : c.η ≤ etaGlobalDecay D hDR pkg := hη_gs.trans (min_le_left _ _)
  have hηKB : c.η ≤ min (etaKernel D hDR pkg) (etaBend D) := hηD.trans (min_le_left _ _)
  have hη_pkg : c.η ≤ pkg.η₁ :=
    (hηKB.trans (min_le_left _ _)).trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  have hη_chr : c.η ≤ PolarBoxFamily3D.etaChr K :=
    (hη_pkg.trans pkg.hη₁_le).trans (min_le_left _ _)
  obtain ⟨_, hreg, _⟩ := cap_chart_bounds D hDR pkg hηKB
  set z := zt 0
  set p := P.ctr j
  have hz_eq0 : z = (P.box j).B.map Z := by simp [z, zt, Zt]
  have hz_mem : z ∈ c.ch.region := by rw [hz_eq0]; exact (P.place j).1 Z hZ
  have hp_mem : p ∈ c.ch.region := j.2.1
  obtain ⟨hxz_pos, hxz_le, hρz_lo, hρz_hi⟩ := hreg z hz_mem
  obtain ⟨hxp_pos, _, hρp_lo, hρp_hi⟩ := hreg p hp_mem
  have hρz_pos : 0 < ρc c.rr c.d c.η z := lt_of_lt_of_le (by have := K.rlo_pos; positivity) hρz_lo
  have hρp_pos : 0 < ρc c.rr c.d c.η p := lt_of_lt_of_le (by have := K.rlo_pos; positivity) hρp_lo
  have hs_min_pos : 0 < s_min := mul_pos two_pos (farSepConst_pos K pkg)
  have hs_pos : 0 < st 0 := lt_of_lt_of_le hs_min_pos hs_ge
  -- Tangent vector `h := scale p k • ej k`, so `zt t = z + t • h`!
  set h : E3 := scale c.rr c.d c.η p k • WeakDerivToFourierH1_3D.ej k
  have hzt_eq : ∀ t : ℝ, zt t = z + t • h := fun t => by
    have hmap := MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily.box_map P j
    change (P.box j).B.map (Z + t • WeakDerivToFourierH1_3D.ej k) =
      (P.box j).B.map Z + t • (scale c.rr c.d c.η p k • WeakDerivToFourierH1_3D.ej k)
    rw [hmap]
    ext a
    simp only [polarBox, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      WeakDerivToFourierH1_3D.ej, EuclideanSpace.single_apply]
    by_cases hak : a = k <;> simp [hak] <;> ring
  have hh0_le : |h 0| ≤ xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p := by
    dsimp only [h, WeakDerivToFourierH1_3D.ej]
    simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply]
    by_cases hk0 : (0 : Fin 3) = k
    · subst hk0; simp [scale, abs_of_pos (by positivity : 0 < xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)]
    · simp [hk0]; positivity
  have hh_norm : ‖h‖ ≤ 2 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z := by
    dsimp only [h]
    rw [norm_smul, Real.norm_eq_abs, show ‖WeakDerivToFourierH1_3D.ej k‖ = 1 by
      simp [WeakDerivToFourierH1_3D.ej], mul_one]
    fin_cases k
    · simp only [scale, ite_true, abs_of_pos (by positivity : 0 < xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)]
      have hxp_le1 : xc c.rr c.d c.η p ≤ 1 := by
        have h1 := heq_box.2.2.2.2; linarith
      have hxp_le2z : xc c.rr c.d c.η p ≤ 2 * xc c.rr c.d c.η z := by linarith [heq_box.1]
      have hdiv : xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p ≤ xc c.rr c.d c.η p / (K.rlo / 2) := by
        calc xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p
            = (xc c.rr c.d c.η p * xc c.rr c.d c.η p) / ρc c.rr c.d c.η p := by ring
          _ ≤ (1 * xc c.rr c.d c.η p) / (K.rlo / 2) :=
              div_le_div₀ (by positivity) (by nlinarith) (by have := K.rlo_pos; positivity) hρp_lo
          _ = xc c.rr c.d c.η p / (K.rlo / 2) := by ring
      have : xc c.rr c.d c.η p / (K.rlo / 2) = 2 * (1 / K.rlo) * xc c.rr c.d c.η p := by ring
      have hkr := K.rlo_pos
      nlinarith [div_nonneg one_pos.le hkr.le]
    · simp only [scale, show (1 : Fin 3) ≠ 0 by decide, ite_false, abs_of_pos hxp_pos]
      have hkr := K.rlo_pos
      have : 0 ≤ 1 / K.rlo := by positivity
      nlinarith [heq_box.1, hxz_pos]
    · simp only [scale, show (2 : Fin 3) ≠ 0 by decide, ite_false, abs_of_pos hxp_pos]
      have hkr := K.rlo_pos
      have : 0 ≤ 1 / K.rlo := by positivity
      nlinarith [heq_box.1, hxz_pos]
  -- `xc` & `ρc` derivatives along `zt`
  have hxcρ := hasDerivAt_xc_line c z h
  have hxc_t : HasDerivAt (fun t => xc c.rr c.d c.η (zt t)) (ρc c.rr c.d c.η z * h 0) 0 := by
    simpa [hzt_eq] using hxcρ.1
  have hρc_t : HasDerivAt (fun t => ρc c.rr c.d c.η (zt t)) (ρc c.rr c.d c.η z * h 0) 0 := by
    simpa [hzt_eq] using hxcρ.2
  have hratio_h0 : |ρc c.rr c.d c.η z * h 0| / xc c.rr c.d c.η z ≤ 8 * xc c.rr c.d c.η z := by
    rw [abs_mul, abs_of_pos hρz_pos, div_le_iff₀ hxz_pos]
    have h1 : ρc c.rr c.d c.η z ≤ 2 * ρc c.rr c.d c.η p := heq_box.2.2.2.1
    have h2 : xc c.rr c.d c.η p ≤ 2 * xc c.rr c.d c.η z := by linarith [heq_box.1]
    have h3 : xc c.rr c.d c.η p ^ 2 ≤ 4 * xc c.rr c.d c.η z ^ 2 := by nlinarith
    calc ρc c.rr c.d c.η z * |h 0|
        ≤ (2 * ρc c.rr c.d c.η p) * (xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p) :=
          mul_le_mul h1 hh0_le (abs_nonneg _) (by positivity)
      _ = 2 * xc c.rr c.d c.η p ^ 2 := by field_simp [hρp_pos.ne']
      _ ≤ 2 * (4 * xc c.rr c.d c.η z ^ 2) := by linarith
      _ = 8 * xc c.rr c.d c.η z * xc c.rr c.d c.η z := by ring
  have hxz_le1 : xc c.rr c.d c.η z ≤ 1 := by
    have h1 := heq_box.2.1; have h2 := heq_box.2.2.2.2; linarith
  have hρ_h0_le : |ρc c.rr c.d c.η z * h 0| / ρc c.rr c.d c.η z ≤ 8 * xc c.rr c.d c.η z := by
    rw [abs_mul, abs_of_pos hρz_pos, mul_div_cancel_left₀ _ hρz_pos.ne']
    have hxp_ρ : xc c.rr c.d c.η p / ρc c.rr c.d c.η p ≤ 1 := by
      rw [div_le_one hρp_pos]; unfold xc ρc; have := c.s₀_pos; nlinarith [Real.exp_pos (p 0)]
    have hxp_le2z : xc c.rr c.d c.η p ≤ 2 * xc c.rr c.d c.η z := by linarith [heq_box.1]
    calc |h 0| ≤ xc c.rr c.d c.η p * (xc c.rr c.d c.η p / ρc c.rr c.d c.η p) := by
          linarith [hh0_le, show xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p =
            xc c.rr c.d c.η p * (xc c.rr c.d c.η p / ρc c.rr c.d c.η p) by ring]
      _ ≤ xc c.rr c.d c.η p * 1 := mul_le_mul_of_nonneg_left hxp_ρ hxp_pos.le
      _ ≤ 8 * xc c.rr c.d c.η z := by linarith
  -- `sT(Zt t) = √(B.jac) * xc(zt t) ^ (-2)` near `t = 0`!
  have hsT_deriv : ∃ dsT : ℝ, HasDerivAt (fun t => sT c.ch 0 (P.box j).B (Zt t)) dsT 0 ∧
      |dsT| ≤ 16 * sT c.ch 0 (P.box j).B Z := by
    have hreg_open : IsOpen c.ch.region :=
      (isOpen_lt continuous_const (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous).inter
        (isOpen_lt (PolarCapScatChart3D.contDiff_Ψ (n := 0)).continuous.norm continuous_const)
    have hzt_cont : Continuous zt := by
      have : zt = fun t => z + t • h := funext hzt_eq
      rw [this]; fun_prop
    have hev : (fun t => sT c.ch 0 (P.box j).B (Zt t)) =ᶠ[𝓝 (0 : ℝ)]
        fun t => √((P.box j).B.jac) * (xc c.rr c.d c.η (zt t) ^ 2)⁻¹ := by
      filter_upwards [(hreg_open.preimage hzt_cont).mem_nhds hz_mem] with t ht
      unfold sT
      have hdens : (c.ch.dens 0 (zt t) : ℝ) = (xc c.rr c.d c.η (zt t) ^ 4)⁻¹ :=
        eq_inv_of_mul_eq_one_right (xc_pow_four_mul_dens_zero ht)
      change √((P.box j).B.jac * (c.ch.dens 0 (zt t) : ℝ)) = _
      rw [hdens, Real.sqrt_mul (P.box j).B.jac_pos.le, Real.sqrt_inv,
        show xc c.rr c.d c.η (zt t) ^ 4 = (xc c.rr c.d c.η (zt t) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg _)]
    have hsq_d : HasDerivAt (fun t => xc c.rr c.d c.η (zt t) ^ 2)
        (2 * xc c.rr c.d c.η z * (ρc c.rr c.d c.η z * h 0)) 0 := by
      have := hxc_t.pow 2; exact this.congr_deriv (by ring)
    have hinv_d : HasDerivAt (fun t => (xc c.rr c.d c.η (zt t) ^ 2)⁻¹)
        (-(2 * xc c.rr c.d c.η z * (ρc c.rr c.d c.η z * h 0)) / (xc c.rr c.d c.η z ^ 2) ^ 2) 0 :=
      hsq_d.inv (pow_ne_zero 2 hxz_pos.ne')
    have htot := (hinv_d.const_mul (√((P.box j).B.jac))).congr_of_eventuallyEq hev
    refine ⟨_, htot, ?_⟩
    have hsT0 : sT c.ch 0 (P.box j).B Z = √((P.box j).B.jac) * (xc c.rr c.d c.η z ^ 2)⁻¹ := by
      simpa [Zt] using hev.self_of_nhds
    rw [hsT0, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_div, abs_neg,
      abs_of_pos (pow_pos (pow_pos hxz_pos 2) 2)]
    have hrew : |2 * xc c.rr c.d c.η z * (ρc c.rr c.d c.η z * h 0)| / (xc c.rr c.d c.η z ^ 2) ^ 2 =
        2 * (|ρc c.rr c.d c.η z * h 0| / xc c.rr c.d c.η z) * (xc c.rr c.d c.η z ^ 2)⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hxz_pos]
      field_simp [hxz_pos.ne']; ring
    rw [hrew]
    have h1 : 2 * (|ρc c.rr c.d c.η z * h 0| / xc c.rr c.d c.η z) ≤ 16 := by nlinarith [hratio_h0, hxz_le1]
    calc √((P.box j).B.jac) * (2 * (|ρc c.rr c.d c.η z * h 0| / xc c.rr c.d c.η z) *
            (xc c.rr c.d c.η z ^ 2)⁻¹)
        ≤ √((P.box j).B.jac) * (16 * (xc c.rr c.d c.η z ^ 2)⁻¹) := by gcongr
      _ = 16 * (√((P.box j).B.jac) * (xc c.rr c.d c.η z ^ 2)⁻¹) := by ring
  -- `ρc / xc^4` derivative
  have hρx_deriv : ∃ dρx : ℝ,
      HasDerivAt (fun t => ρc c.rr c.d c.η (zt t) / xc c.rr c.d c.η (zt t) ^ 4) dρx 0 ∧
      |dρx| ≤ 64 * (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) := by
    have hx4_d : HasDerivAt (fun t => xc c.rr c.d c.η (zt t) ^ 4)
        (4 * xc c.rr c.d c.η z ^ 3 * (ρc c.rr c.d c.η z * h 0)) 0 := by
      have := hxc_t.pow 4; exact this.congr_deriv (by ring)
    have hq := hρc_t.div hx4_d (pow_ne_zero 4 hxz_pos.ne')
    refine ⟨_, hq, ?_⟩
    have hrew : ((ρc c.rr c.d c.η z * h 0) * xc c.rr c.d c.η z ^ 4 -
        ρc c.rr c.d c.η z * (4 * xc c.rr c.d c.η z ^ 3 * (ρc c.rr c.d c.η z * h 0))) /
        (xc c.rr c.d c.η z ^ 4) ^ 2 =
        (ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4) *
          ((ρc c.rr c.d c.η z * h 0) / ρc c.rr c.d c.η z -
            4 * ((ρc c.rr c.d c.η z * h 0) / xc c.rr c.d c.η z)) := by
      field_simp [hxz_pos.ne', hρz_pos.ne']; ring
    rw [hrew, abs_mul, abs_of_pos (by positivity)]
    have hsub : |(ρc c.rr c.d c.η z * h 0) / ρc c.rr c.d c.η z -
        4 * ((ρc c.rr c.d c.η z * h 0) / xc c.rr c.d c.η z)| ≤ 64 := by
      have t1 := abs_sub ((ρc c.rr c.d c.η z * h 0) / ρc c.rr c.d c.η z)
        (4 * ((ρc c.rr c.d c.η z * h 0) / xc c.rr c.d c.η z))
      rw [abs_div, abs_of_pos hρz_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_div, abs_of_pos hxz_pos] at t1
      nlinarith [hρ_h0_le, hratio_h0, hxz_le1]
    nlinarith [show (0 : ℝ) < ρc c.rr c.d c.η z / xc c.rr c.d c.η z ^ 4 by positivity]
  -- `rexp(F / xc y - F / xc z_t)` derivative
  have heF_deriv : ∃ deF : ℝ,
      HasDerivAt (fun t => rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η (zt t))) deF 0 ∧
      |deF| ≤ 8 * F * rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) := by
    have hinv : HasDerivAt (fun t => F / xc c.rr c.d c.η (zt t))
        (-(F * (ρc c.rr c.d c.η z * h 0) / xc c.rr c.d c.η z ^ 2)) 0 := by
      have h1 := (hxc_t.inv hxz_pos.ne').const_mul F
      have hfun : (fun t => F * (xc c.rr c.d c.η (zt t))⁻¹) = fun t => F / xc c.rr c.d c.η (zt t) := by
        ext t; rw [div_eq_mul_inv]
      rw [hfun] at h1
      exact h1.congr_deriv (by ring)
    have hsub := (hasDerivAt_const (0 : ℝ) (F / xc c.rr c.d c.η y)).sub hinv
    have hexp := hsub.exp
    refine ⟨_, hexp, ?_⟩
    rw [abs_mul, abs_of_pos (Real.exp_pos _), zero_sub, neg_neg, abs_div, abs_mul,
      abs_of_pos (one_pos.trans_le hF), abs_of_pos (pow_pos hxz_pos 2)]
    have hbd : |ρc c.rr c.d c.η z * h 0| / xc c.rr c.d c.η z ^ 2 ≤ 8 := by
      rw [div_le_iff₀ (pow_pos hxz_pos 2)]
      have h1 := (div_le_iff₀ hxz_pos).1 hratio_h0
      nlinarith
    have hrew : F * |ρc c.rr c.d c.η z * h 0| / xc c.rr c.d c.η z ^ 2 =
        F * (|ρc c.rr c.d c.η z * h 0| / xc c.rr c.d c.η z ^ 2) := by ring
    rw [hrew]
    nlinarith [Real.exp_pos (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z), one_pos.trans_le hF]
  -- `psiAt (zt t) y` derivative with `x² / x²` cancellation on `a = 0`!
  set M₂ := pkg.M₂; set M₃ := pkg.M₃; set ρ_hi := rhoHi K
  set C_err := 12 * M₂ * (1 + M₂ + M₃) * (1 + ρ_hi) + 4 * M₃ * ρ_hi + 32 * M₂ + 1
  set ρ_diam := min (min (1 / 2) (pkg.ρψ / 6))
    (min (min (NormalCutFlowKernel3D.safeExpRad pkg / 4) (1 / (4 * (M₂ + M₃ + 1))))
      (min (famMD D / (40 * C_err)) (2 / (303 * (√(famMD D) + 1)))))
  have hρd_pos : 0 < ρ_diam := by
    have := pkg.hρψ; have := NormalCutFlowKernel3D.safeExpRad_pos pkg
    have := pkg.hM₂; have := pkg.hM₃; have := rhoHi_pos K
    exact lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  have hηDiam : c.η ≤ NormalCutFlowKernel3D.etaDiam K ρ_diam :=
    hηD.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hz_half : ‖z‖ ≤ 1 / 2 :=
    (NormalCutFlowKernel3D.norm_le_half_of_etaDiam hρd_pos hηDiam hz_mem).trans (by
      have : ρ_diam ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith)
  have hyz_lt : ‖y - z‖ < ρ_diam := NormalCutFlowKernel3D.cap_diam_small hρd_pos hηDiam hz_mem hy
  have hyz_ψ : ‖y - z‖ ≤ pkg.ρψ := by
    have : ρ_diam ≤ pkg.ρψ / 6 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [pkg.hρψ]
  set Lψ := ChartLaunchPsi3D.launchPsi (pullMetric c.O c.rr c.d c.η c.G)
    (pkg.φ (NormalCutFlowKernel3D.capParam c.O c.rr c.d c.η)) pkg.ε₁
  have hψ_cd : ContDiffAt ℝ 3 Lψ (z, y) := (pkg.hball c hη_pkg z y (by linarith) hyz_ψ).1
  have hline : HasDerivAt (fun t : ℝ => (zt t, y)) (h, (0 : E3)) 0 := by
    have h1 : HasDerivAt zt h 0 := by
      have : zt = fun t => z + t • h := funext hzt_eq
      rw [this]; simpa using (hasDerivAt_id (0 : ℝ)).smul_const h |>.const_add z
    exact h1.prodMk (hasDerivAt_const (0 : ℝ) y)
  have hψ_deriv : HasDerivAt (fun t => psiAt pkg c (zt t) y) (fderiv ℝ Lψ (z, y) (h, 0)) 0 :=
    ((hψ_cd.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt 0 hline
  -- MVT on `t ∈ [0, 1] ↦ fderiv Lψ (z, z + t(y - z)) (h, 0)` gives
  -- `‖fderiv Lψ (z, y) (h, 0) - (-h)‖ ≤ M₂ * ‖y - z‖ * ‖h‖`!
  have hψ_mvt : ‖fderiv ℝ Lψ (z, y) (h, 0) - (-h)‖ ≤ pkg.M₂ * ‖y - z‖ * ‖h‖ := by
    have hdiag_eq : fderiv ℝ Lψ (z, z) (h, 0) = -h :=
      fderiv_launchPsi_diag_fst pkg hη_pkg (by linarith) h
    rw [← hdiag_eq]
    have hseg_diff : ∀ t ∈ Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (fun u : ℝ => fderiv ℝ Lψ (z, z + u • (y - z)) (h, 0)) t ∧
        ‖deriv (fun u : ℝ => fderiv ℝ Lψ (z, z + u • (y - z)) (h, 0)) t‖ ≤
          pkg.M₂ * ‖y - z‖ * ‖h‖ := by
      intro t ht
      have hdist : ‖(z + t • (y - z)) - z‖ ≤ pkg.ρψ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hyz_ψ
      have hbt := pkg.hball c hη_pkg z (z + t • (y - z)) (by linarith) hdist
      have hfd_cd : ContDiffAt ℝ 2 (fderiv ℝ Lψ) (z, z + t • (y - z)) :=
        hbt.1.fderiv_right (by norm_num)
      have hγ : HasDerivAt (fun u : ℝ => (z, z + u • (y - z))) ((0 : E3), y - z) t := by
        refine (hasDerivAt_const t z).prodMk ?_
        simpa using ((hasDerivAt_id t).smul_const (y - z)).const_add z
      have hcomp : HasDerivAt (fun u : ℝ => fderiv ℝ Lψ (z, z + u • (y - z)))
          (fderiv ℝ (fderiv ℝ Lψ) (z, z + t • (y - z)) ((0 : E3), y - z)) t :=
        (hfd_cd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hγ
      have happ : HasDerivAt (fun u : ℝ => fderiv ℝ Lψ (z, z + u • (y - z)) (h, 0))
          (fderiv ℝ (fderiv ℝ Lψ) (z, z + t • (y - z)) ((0 : E3), y - z) (h, 0)) t :=
        hcomp.clm_apply (hasDerivAt_const t (h, (0 : E3)))
      refine ⟨happ.differentiableAt, ?_⟩
      rw [happ.deriv]
      have h2 := hbt.2.1
      have hit : fderiv ℝ (fderiv ℝ Lψ) (z, z + t • (y - z)) ((0 : E3), y - z) (h, 0) =
          iteratedFDeriv ℝ 2 Lψ (z, z + t • (y - z)) ![((0 : E3), y - z), (h, (0 : E3))] := by
        rw [iteratedFDeriv_two_apply]; rfl
      rw [hit]
      calc ‖iteratedFDeriv ℝ 2 Lψ (z, z + t • (y - z)) ![((0 : E3), y - z), (h, (0 : E3))]‖
          ≤ ‖iteratedFDeriv ℝ 2 Lψ (z, z + t • (y - z))‖ *
              (∏ a : Fin 2, ‖(![((0 : E3), y - z), (h, (0 : E3))] : Fin 2 → E3 × E3) a‖) :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ pkg.M₂ * (‖y - z‖ * ‖h‖) := by
            simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _),
              max_eq_left (norm_nonneg _)]
            gcongr
        _ = pkg.M₂ * ‖y - z‖ * ‖h‖ := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun u : ℝ => fderiv ℝ Lψ (z, z + u • (y - z)) (h, 0))
      (fun t ht => (hseg_diff t ht).1) (fun t ht => (hseg_diff t ht).2)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simpa using hmvt
  -- Ray geometry from `exp_ray_second_order` gives `‖y - z‖ ≤ 2 * xc z * (st 0 + st 0 ^ 2)`
  have hyz_ray : ‖y - z‖ ≤ 2 * xc c.rr c.d c.η z * (st 0 + st 0 ^ 2) := by
    set d := scale c.rr c.d c.η z
    set q := LaunchKernelCoV3D.launchCoord d (psiAt pkg c z) y
    have hd_ne : ∀ idx : Fin 3, d idx ≠ 0 := fun idx =>
      PolarCapScatChart3D.scale_ne_zero c.s₀_pos hxz_pos.ne' idx
    have hv_re : KernelToBox3D.diagLin d (vt 0) = psiAt pkg c z y := by
      ext idx; simp [vt, z, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv,
        mul_inv_cancel_left₀ (hd_ne idx)]
    have hpsi_q : psiAt pkg c z y = q.2.2 • KernelToBox3D.diagLin d
        (LaunchSphereCoV3D.lv q.2.1 q.1) := by
      rw [← hv_re, ← map_smul]; congr 1
      exact (cylS_smul_lv_cylInv hs_pos.ne').symm
    have hray := exp_ray_second_order D hDR pkg hηD hz_mem hy hl_lt hpsi_q
    have h1 := hray.2.2.2.1
    have h2 := hray.2.2.2.2.2.1
    have hq_s : |q.2.2| = st 0 := by
      change |st 0| = st 0; exact abs_of_pos hs_pos
    rw [hq_s] at h2
    calc ‖y - z‖ ≤ (3 / 2 : ℝ) * ‖q.2.2 • KernelToBox3D.diagLin d (LaunchSphereCoV3D.lv q.2.1 q.1)‖ := h1
      _ ≤ (3 / 2 : ℝ) * ((5 / 4 : ℝ) * xc c.rr c.d c.η z * st 0) := by gcongr
      _ ≤ 2 * xc c.rr c.d c.η z * (st 0 + st 0 ^ 2) := by
          nlinarith [hxz_pos, hs_pos, sq_nonneg (st 0)]
  -- Derivative of `vt t a = psiAt (zt t) y a / scale (zt t) a`, bounded by `C_dv * (1 + st 0 ^ 2)`!
  have hv_comp : ∀ a : Fin 3, ∃ dva : ℝ,
      HasDerivAt (fun t => vt t a) dva 0 ∧ |dva| ≤ C_dv * (1 + st 0 ^ 2) := by
    intro a
    have hψa : HasDerivAt (fun t => psiAt pkg c (zt t) y a) ((fderiv ℝ Lψ (z, y) (h, 0)) a) 0 :=
      (EuclideanSpace.proj a).hasFDerivAt.comp_hasDerivAt 0 hψ_deriv
    have hda : ∃ dda : ℝ, HasDerivAt (fun t => scale c.rr c.d c.η (zt t) a) dda 0 ∧
        |dda| / scale c.rr c.d c.η z a ≤ 24 * xc c.rr c.d c.η z := by
      fin_cases a
      · simp only [scale, ite_true]
        have hx2_d : HasDerivAt (fun t => xc c.rr c.d c.η (zt t) ^ 2)
            (2 * xc c.rr c.d c.η z * (ρc c.rr c.d c.η z * h 0)) 0 := by
          exact (hxc_t.pow 2).congr_deriv (by ring)
        refine ⟨_, hx2_d.div hρc_t hρz_pos.ne', ?_⟩
        have hrew : (2 * xc c.rr c.d c.η z * (ρc c.rr c.d c.η z * h 0) * ρc c.rr c.d c.η z -
            xc c.rr c.d c.η z ^ 2 * (ρc c.rr c.d c.η z * h 0)) / ρc c.rr c.d c.η z ^ 2 /
            (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) =
            2 * ((ρc c.rr c.d c.η z * h 0) / xc c.rr c.d c.η z) -
              ((ρc c.rr c.d c.η z * h 0) / ρc c.rr c.d c.η z) := by
          field_simp [hxz_pos.ne', hρz_pos.ne']; ring
        rw [← abs_of_pos (by positivity : 0 < xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z),
          ← abs_div, hrew]
        have t1 := abs_sub (2 * ((ρc c.rr c.d c.η z * h 0) / xc c.rr c.d c.η z))
          ((ρc c.rr c.d c.η z * h 0) / ρc c.rr c.d c.η z)
        rw [abs_mul, abs_of_pos two_pos, abs_div, abs_of_pos hxz_pos,
          abs_div, abs_of_pos hρz_pos] at t1
        linarith [hratio_h0, hρ_h0_le]
      · simp only [scale, show (1 : Fin 3) ≠ 0 by decide, ite_false]
        exact ⟨_, hxc_t, hratio_h0.trans (by linarith)⟩
      · simp only [scale, show (2 : Fin 3) ≠ 0 by decide, ite_false]
        exact ⟨_, hxc_t, hratio_h0.trans (by linarith)⟩
    obtain ⟨dda, hda_d, hda_bd⟩ := hda
    have hd_pos : 0 < scale c.rr c.d c.η z a :=
      PolarCapScatChart3D.scale_pos c.s₀_pos hxz_pos a
    have heq_vt : (fun t => vt t a) = fun t => psiAt pkg c (zt t) y a / scale c.rr c.d c.η (zt t) a := by
      ext t; simp [vt, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
    rw [heq_vt]
    have hq := hψa.div hda_d hd_pos.ne'
    refine ⟨_, hq, ?_⟩
    have hrew : ((fderiv ℝ Lψ (z, y) (h, 0)) a * scale c.rr c.d c.η z a -
        psiAt pkg c z y a * dda) / scale c.rr c.d c.η z a ^ 2 =
        (fderiv ℝ Lψ (z, y) (h, 0)) a / scale c.rr c.d c.η z a -
          vt 0 a * (dda / scale c.rr c.d c.η z a) := by
      have hv0a : vt 0 a = psiAt pkg c z y a / scale c.rr c.d c.η z a := by
        simp [vt, z, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv, div_eq_inv_mul]
      rw [hv0a]; field_simp [hd_pos.ne']
    rw [hrew]
    have hvt_le : |vt 0 a| ≤ st 0 := by
      fin_cases a
      · have hl_eq : |vt 0 0| / st 0 < 1 / 4 := by
          simpa [LaunchKernelCoV3D.cylL, abs_div, abs_of_pos hs_pos] using hl_lt
        linarith [(div_lt_iff₀ hs_pos).1 hl_eq]
      · rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (vt 0 2)]
      · rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (vt 0 1)]
    have hterm2 : |vt 0 a * (dda / scale c.rr c.d c.η z a)| ≤ 24 * (1 + st 0 ^ 2) := by
      rw [abs_mul, abs_div, abs_of_pos hd_pos]
      have hs1 : st 0 ≤ 1 + st 0 ^ 2 := by nlinarith [sq_nonneg (st 0 - 1)]
      calc |vt 0 a| * (|dda| / scale c.rr c.d c.η z a)
          ≤ st 0 * (24 * xc c.rr c.d c.η z) := mul_le_mul hvt_le hda_bd (by positivity) hs_pos.le
        _ ≤ (1 + st 0 ^ 2) * (24 * 1) := by gcongr
        _ = 24 * (1 + st 0 ^ 2) := by ring
    have hterm1 : |(fderiv ℝ Lψ (z, y) (h, 0)) a / scale c.rr c.d c.η z a| ≤
        (16 * (1 + pkg.M₂) * (1 + 1 / K.rlo) + 16 * pkg.M₂ * rhoHi K * (4 + C_z0) + 16) *
          (1 + st 0 ^ 2) := by
      rw [abs_div, abs_of_pos hd_pos]
      have hdiff_a : |(fderiv ℝ Lψ (z, y) (h, 0)) a - (-h a)| ≤ pkg.M₂ * ‖y - z‖ * ‖h‖ := by
        have h1 := BoxModelOwnBend3D.abs_apply_le (fderiv ℝ Lψ (z, y) (h, 0) - (-h)) a
        simpa using h1.trans hψ_mvt
      have htri : |(fderiv ℝ Lψ (z, y) (h, 0)) a| ≤ |h a| + pkg.M₂ * ‖y - z‖ * ‖h‖ := by
        have h1 := abs_add_le ((fderiv ℝ Lψ (z, y) (h, 0)) a - (-h a)) (-h a)
        rw [sub_add_cancel, abs_neg] at h1; linarith
      fin_cases a
      · -- `a = 0`: `|h 0| / d_z 0 ≤ 8`, AND `M₂ * ‖y - z‖ * ‖h‖ / (x_z² / ρ_z)` cancels `x_z²`!!
        have hd0 : scale c.rr c.d c.η z 0 = xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z := rfl
        rw [hd0]
        have hh0_d : |h 0| / (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) ≤ 8 := by
          have h1 := (div_le_iff₀ hxz_pos).1 hratio_h0
          rw [div_le_iff₀ (by positivity)]
          calc |h 0| = (ρc c.rr c.d c.η z * |h 0|) / ρc c.rr c.d c.η z := by
                field_simp [hρz_pos.ne']
            _ ≤ (8 * xc c.rr c.d c.η z ^ 2) / ρc c.rr c.d c.η z := by
                refine div_le_div_of_nonneg_right ?_ hρz_pos.le
                rw [abs_mul, abs_of_pos hρz_pos] at h1; nlinarith
            _ = 8 * (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) := by ring
        have hmvt_d : pkg.M₂ * ‖y - z‖ * ‖h‖ / (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) ≤
            16 * pkg.M₂ * rhoHi K * (1 + 1 / K.rlo) * (1 + st 0 ^ 2) := by
          have hst2 : st 0 + st 0 ^ 2 ≤ 2 * (1 + st 0 ^ 2) := by nlinarith [sq_nonneg (st 0 - 1)]
          have hprod : ‖y - z‖ * ‖h‖ ≤ 8 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z ^ 2 * (1 + st 0 ^ 2) := by
            calc ‖y - z‖ * ‖h‖
                ≤ (2 * xc c.rr c.d c.η z * (st 0 + st 0 ^ 2)) *
                    (2 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z) :=
                  mul_le_mul hyz_ray hh_norm (norm_nonneg _) (by positivity)
              _ = 4 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z ^ 2 * (st 0 + st 0 ^ 2) := by ring
              _ ≤ 4 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z ^ 2 * (2 * (1 + st 0 ^ 2)) := by
                  have := K.rlo_pos; gcongr
              _ = 8 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z ^ 2 * (1 + st 0 ^ 2) := by ring
          rw [div_le_iff₀ (by positivity)]
          calc pkg.M₂ * ‖y - z‖ * ‖h‖ = pkg.M₂ * (‖y - z‖ * ‖h‖) := by ring
            _ ≤ pkg.M₂ * (8 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z ^ 2 * (1 + st 0 ^ 2)) :=
                mul_le_mul_of_nonneg_left hprod pkg.hM₂
            _ = 8 * pkg.M₂ * ρc c.rr c.d c.η z * (1 + 1 / K.rlo) * (1 + st 0 ^ 2) *
                  (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) := by
                field_simp [hρz_pos.ne']; ring
            _ ≤ 16 * pkg.M₂ * rhoHi K * (1 + 1 / K.rlo) * (1 + st 0 ^ 2) *
                  (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) := by
                have := K.rlo_pos; have := pkg.hM₂; have := rhoHi_pos K
                have : 8 * pkg.M₂ * ρc c.rr c.d c.η z ≤ 16 * pkg.M₂ * rhoHi K := by nlinarith
                gcongr
        have hkr_le : 1 + 1 / K.rlo ≤ 4 + C_z0 := by
          dsimp only [C_z0]; have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃; nlinarith
        have : pkg.M₂ * rhoHi K * (1 + 1 / K.rlo) ≤ pkg.M₂ * rhoHi K * (4 + C_z0) := by
          have := pkg.hM₂; have := rhoHi_pos K; gcongr
        have hdiv_sum := div_le_div_of_nonneg_right htri (by positivity :
          0 ≤ xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z)
        rw [add_div] at hdiv_sum
        have hnonneg : 0 ≤ (16 * (1 + pkg.M₂) * (1 + 1 / K.rlo)) * (1 + st 0 ^ 2) := by
          have := K.rlo_pos; have := pkg.hM₂; positivity
        nlinarith [sq_nonneg (st 0)]
      · -- `a = 1`: `d_z 1 = xc z`, `‖y - z‖ ≤ 1`, `‖h‖ ≤ 2 (1 + 1/rlo) xc z`
        have hd1 : scale c.rr c.d c.η z 1 = xc c.rr c.d c.η z := rfl
        rw [hd1]
        have hyz1 : ‖y - z‖ ≤ 1 := hyz_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _) |>.trans (by norm_num))
        have h1 : |h 1| + pkg.M₂ * ‖y - z‖ * ‖h‖ ≤ (1 + pkg.M₂) * ‖h‖ := by
          have hha := BoxModelOwnBend3D.abs_apply_le h 1
          have : pkg.M₂ * ‖y - z‖ * ‖h‖ ≤ pkg.M₂ * 1 * ‖h‖ := by
            have := pkg.hM₂; gcongr
          linarith
        calc |(fderiv ℝ Lψ (z, y) (h, 0)) 1| / xc c.rr c.d c.η z
            ≤ ((1 + pkg.M₂) * (2 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z)) / xc c.rr c.d c.η z := by
              refine div_le_div_of_nonneg_right (htri.trans (h1.trans ?_)) hxz_pos.le
              exact mul_le_mul_of_nonneg_left hh_norm (by have := pkg.hM₂; positivity)
          _ = 2 * (1 + pkg.M₂) * (1 + 1 / K.rlo) := by field_simp [hxz_pos.ne']; ring
          _ ≤ _ := by
              have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃; have := rhoHi_pos K
              have hC0 : 0 ≤ C_z0 := by positivity
              have hS : 1 ≤ 1 + st 0 ^ 2 := by nlinarith [sq_nonneg (st 0)]
              nlinarith [mul_nonneg (show 0 ≤ 16 * pkg.M₂ * rhoHi K * (4 + C_z0) by positivity)
                (show 0 ≤ 1 + st 0 ^ 2 by positivity)]
      · -- `a = 2`: identical to `a = 1`
        have hd2 : scale c.rr c.d c.η z 2 = xc c.rr c.d c.η z := rfl
        rw [hd2]
        have hyz1 : ‖y - z‖ ≤ 1 := hyz_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _) |>.trans (by norm_num))
        have h1 : |h 2| + pkg.M₂ * ‖y - z‖ * ‖h‖ ≤ (1 + pkg.M₂) * ‖h‖ := by
          have hha := BoxModelOwnBend3D.abs_apply_le h 2
          have : pkg.M₂ * ‖y - z‖ * ‖h‖ ≤ pkg.M₂ * 1 * ‖h‖ := by
            have := pkg.hM₂; gcongr
          linarith
        calc |(fderiv ℝ Lψ (z, y) (h, 0)) 2| / xc c.rr c.d c.η z
            ≤ ((1 + pkg.M₂) * (2 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z)) / xc c.rr c.d c.η z := by
              refine div_le_div_of_nonneg_right (htri.trans (h1.trans ?_)) hxz_pos.le
              exact mul_le_mul_of_nonneg_left hh_norm (by have := pkg.hM₂; positivity)
          _ = 2 * (1 + pkg.M₂) * (1 + 1 / K.rlo) := by field_simp [hxz_pos.ne']; ring
          _ ≤ _ := by
              have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃; have := rhoHi_pos K
              have hC0 : 0 ≤ C_z0 := by positivity
              have hS : 1 ≤ 1 + st 0 ^ 2 := by nlinarith [sq_nonneg (st 0)]
              nlinarith [mul_nonneg (show 0 ≤ 16 * pkg.M₂ * rhoHi K * (4 + C_z0) by positivity)
                (show 0 ≤ 1 + st 0 ^ 2 by positivity)]
    have htr := abs_sub ((fderiv ℝ Lψ (z, y) (h, 0)) a / scale c.rr c.d c.η z a)
      (vt 0 a * (dda / scale c.rr c.d c.η z a))
    dsimp only [C_dv]; linarith
  -- Package `dv : E3`, `ds`, `dl`, `dcθ`, `dsθ`, `dκ`!
  choose dvf hdv_d hdv_bd using hv_comp
  set dv : E3 := WithLp.toLp 2 dvf
  have hvt_d : HasDerivAt vt dv 0 := by
    have htoLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt
    have hpi : HasDerivAt (fun t => fun a : Fin 3 => vt t a) dvf 0 :=
      hasDerivAt_pi.2 hdv_d
    exact htoLp.comp_hasDerivAt 0 hpi
  have hst_d : HasDerivAt st ((vt 0 1 * dv 1 + vt 0 2 * dv 2) / st 0) 0 := by
    have h12 : HasDerivAt (fun t => vt t 1 ^ 2 + vt t 2 ^ 2)
        (2 * vt 0 1 * dv 1 + 2 * vt 0 2 * dv 2) 0 := by
      have h1 := ((hdv_d 1).pow 2).congr_deriv (by ring : 2 * vt 0 1 ^ (2 - 1) * dvf 1 = 2 * vt 0 1 * dv 1)
      have h2 := ((hdv_d 2).pow 2).congr_deriv (by ring : 2 * vt 0 2 ^ (2 - 1) * dvf 2 = 2 * vt 0 2 * dv 2)
      exact h1.add h2
    have hsq_pos : vt 0 1 ^ 2 + vt 0 2 ^ 2 ≠ 0 := by
      intro h0; have : st 0 = 0 := by unfold st LaunchKernelCoV3D.cylS; rw [h0, Real.sqrt_zero]
      linarith
    exact (h12.sqrt hsq_pos).congr_deriv (by change _ = (vt 0 1 * dv 1 + vt 0 2 * dv 2) / st 0; ring)
  set ds : ℝ := (vt 0 1 * dv 1 + vt 0 2 * dv 2) / st 0
  have hds_bd : |ds| ≤ 2 * C_dv * (1 + st 0 ^ 2) := by
    have hv1 : |vt 0 1| ≤ st 0 := by
      rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (vt 0 2)]
    have hv2 : |vt 0 2| ≤ st 0 := by
      rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (vt 0 1)]
    dsimp only [ds]
    rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
    have t1 := abs_add_le (vt 0 1 * dv 1) (vt 0 2 * dv 2)
    rw [abs_mul, abs_mul] at t1
    have h1 := mul_le_mul hv1 (hdv_bd 1) (abs_nonneg _) hs_pos.le
    have h2 := mul_le_mul hv2 (hdv_bd 2) (abs_nonneg _) hs_pos.le
    linarith
  have hlt_d := (hdv_d 0).div hst_d hs_pos.ne'
  have hcθ_d := (hdv_d 1).div hst_d hs_pos.ne'
  have hsθ_d := (hdv_d 2).div hst_d hs_pos.ne'
  set dl := (dvf 0 * st 0 - vt 0 0 * ds) / st 0 ^ 2
  set dcθ := (dvf 1 * st 0 - vt 0 1 * ds) / st 0 ^ 2
  set dsθ := (dvf 2 * st 0 - vt 0 2 * ds) / st 0 ^ 2
  have hCdv_nn : 0 ≤ C_dv := by
    have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃; have := rhoHi_pos K; positivity
  have hinv_s : 1 / st 0 ≤ 1 / s_min := div_le_div_of_nonneg_left zero_le_one hs_min_pos hs_ge
  have hdl_bd : |dl| ≤ C_dl * (1 + st 0 ^ 2) := by
    have hrew : dl = dvf 0 / st 0 - (vt 0 0 / st 0) * (ds / st 0) := by
      dsimp only [dl]; field_simp [hs_pos.ne']
    rw [hrew]
    have hl1 : |vt 0 0 / st 0| ≤ 1 := by
      have : |vt 0 0 / st 0| < 1 / 4 := hl_lt
      linarith
    have t1 := abs_sub (dvf 0 / st 0) ((vt 0 0 / st 0) * (ds / st 0))
    rw [abs_div, abs_of_pos hs_pos, abs_mul, abs_div, abs_of_pos hs_pos] at t1
    have h1 : |dvf 0| / st 0 ≤ (1 / s_min) * (C_dv * (1 + st 0 ^ 2)) := by
      rw [div_eq_inv_mul, one_div]; exact mul_le_mul (by rwa [← one_div, ← one_div]) (hdv_bd 0)
        (abs_nonneg _) (by positivity)
    have h2 : |vt 0 0 / st 0| * (|ds| / st 0) ≤ (2 / s_min) * (C_dv * (1 + st 0 ^ 2)) := by
      have hds_s : |ds| / st 0 ≤ (1 / s_min) * (2 * C_dv * (1 + st 0 ^ 2)) := by
        rw [div_eq_inv_mul, one_div]; exact mul_le_mul (by rwa [← one_div, ← one_div]) hds_bd
          (abs_nonneg _) (by positivity)
      calc _ ≤ 1 * ((1 / s_min) * (2 * C_dv * (1 + st 0 ^ 2))) :=
            mul_le_mul hl1 hds_s (by positivity) zero_le_one
        _ = (2 / s_min) * (C_dv * (1 + st 0 ^ 2)) := by ring
    dsimp only [C_dl]
    nlinarith [show 0 ≤ C_dv * (1 + st 0 ^ 2) by positivity,
      show 0 ≤ (1 / s_min) * (C_dv * (1 + st 0 ^ 2)) by positivity]
  have hdcθ_bd : |dcθ| ≤ C_dθ * (1 + st 0 ^ 2) := by
    have hrew : dcθ = dvf 1 / st 0 - (vt 0 1 / st 0) * (ds / st 0) := by
      dsimp only [dcθ]; field_simp [hs_pos.ne']
    rw [hrew]
    have hc1 : |vt 0 1 / st 0| ≤ 1 := by
      rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos, ← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (vt 0 2)]
    have t1 := abs_sub (dvf 1 / st 0) ((vt 0 1 / st 0) * (ds / st 0))
    rw [abs_div, abs_of_pos hs_pos, abs_mul, abs_div, abs_of_pos hs_pos] at t1
    have h1 : |dvf 1| / st 0 ≤ (1 / s_min) * (C_dv * (1 + st 0 ^ 2)) := by
      rw [div_eq_inv_mul, one_div]; exact mul_le_mul (by rwa [← one_div, ← one_div]) (hdv_bd 1)
        (abs_nonneg _) (by positivity)
    have h2 : |vt 0 1 / st 0| * (|ds| / st 0) ≤ (2 / s_min) * (C_dv * (1 + st 0 ^ 2)) := by
      have hds_s : |ds| / st 0 ≤ (1 / s_min) * (2 * C_dv * (1 + st 0 ^ 2)) := by
        rw [div_eq_inv_mul, one_div]; exact mul_le_mul (by rwa [← one_div, ← one_div]) hds_bd
          (abs_nonneg _) (by positivity)
      calc _ ≤ 1 * ((1 / s_min) * (2 * C_dv * (1 + st 0 ^ 2))) :=
            mul_le_mul hc1 hds_s (by positivity) zero_le_one
        _ = (2 / s_min) * (C_dv * (1 + st 0 ^ 2)) := by ring
    dsimp only [C_dθ]
    nlinarith [show 0 ≤ (1 / s_min) * (C_dv * (1 + st 0 ^ 2)) by positivity]
  have hdsθ_bd : |dsθ| ≤ C_dθ * (1 + st 0 ^ 2) := by
    have hrew : dsθ = dvf 2 / st 0 - (vt 0 2 / st 0) * (ds / st 0) := by
      dsimp only [dsθ]; field_simp [hs_pos.ne']
    rw [hrew]
    have hs1 : |vt 0 2 / st 0| ≤ 1 := by
      rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos, ← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (vt 0 1)]
    have t1 := abs_sub (dvf 2 / st 0) ((vt 0 2 / st 0) * (ds / st 0))
    rw [abs_div, abs_of_pos hs_pos, abs_mul, abs_div, abs_of_pos hs_pos] at t1
    have h1 : |dvf 2| / st 0 ≤ (1 / s_min) * (C_dv * (1 + st 0 ^ 2)) := by
      rw [div_eq_inv_mul, one_div]; exact mul_le_mul (by rwa [← one_div, ← one_div]) (hdv_bd 2)
        (abs_nonneg _) (by positivity)
    have h2 : |vt 0 2 / st 0| * (|ds| / st 0) ≤ (2 / s_min) * (C_dv * (1 + st 0 ^ 2)) := by
      have hds_s : |ds| / st 0 ≤ (1 / s_min) * (2 * C_dv * (1 + st 0 ^ 2)) := by
        rw [div_eq_inv_mul, one_div]; exact mul_le_mul (by rwa [← one_div, ← one_div]) hds_bd
          (abs_nonneg _) (by positivity)
      calc _ ≤ 1 * ((1 / s_min) * (2 * C_dv * (1 + st 0 ^ 2))) :=
            mul_le_mul hs1 hds_s (by positivity) zero_le_one
        _ = (2 / s_min) * (C_dv * (1 + st 0 ^ 2)) := by ring
    dsimp only [C_dθ]
    nlinarith [show 0 ≤ (1 / s_min) * (C_dv * (1 + st 0 ^ 2)) by positivity]
  -- `κt` derivative via `PolarBoxDeviation3D.contDiff_chr_pull` & `PolarBoxFamily3D.chr_pt_class`!
  have hκ_deriv : ∃ dκ : ℝ, HasDerivAt κt dκ 0 ∧ |dκ| ≤ C_dκ * (1 + st 0 ^ 2) := by
    have hzt_d : HasDerivAt zt h 0 := by
      have : zt = fun t => z + t • h := funext hzt_eq
      rw [this]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z
    have hchr_z := PolarBoxFamily3D.chr_pt_class c hη_chr z hxz_pos.le
      (by have := (PolarBoxFamily3D.famEta_facts c.η_pos.le
            (hη_pkg.trans pkg.hη₁_le)); exact hxz_le.trans (by
              have h1 := PolarCapScatChart3D.xc_le_of_mem_region (K := K) hz_mem
              exact (PolarBoxFamily3D.region_in_chrRef c (hη_pkg.trans pkg.hη₁_le) hz_mem).1))
      (PolarBoxFamily3D.region_in_chrRef c (hη_pkg.trans pkg.hη₁_le) hz_mem).2
    have hcoef : ∀ (a b : Fin 3), ∃ dc : ℝ,
        HasDerivAt (fun t => -(ρc c.rr c.d c.η (zt t) *
          PolarCapScatChart3D.chr (pullMetric c.O c.rr c.d c.η c.G) (zt t) 0 a b) / 2) dc 0 ∧
        |-(ρc c.rr c.d c.η z *
          PolarCapScatChart3D.chr (pullMetric c.O c.rr c.d c.η c.G) z 0 a b) / 2| ≤
          rhoHi K * |X0K K| + 1 ∧
        |dc| ≤ M_κ * (1 + 1 / K.rlo) := fun a b => by
      have hcd := PolarBoxDeviation3D.contDiff_chr_pull c.rr c.d c.η c.O c.G c.s₀_pos c.mem.G_sm 0 a b
      have hΓd : HasDerivAt (fun t => PolarCapScatChart3D.chr (pullMetric c.O c.rr c.d c.η c.G)
          (zt t) 0 a b)
          (fderiv ℝ (fun w => PolarCapScatChart3D.chr (pullMetric c.O c.rr c.d c.η c.G) w 0 a b) z h) 0 :=
        ((hcd.differentiable one_ne_zero z).hasFDerivAt).comp_hasDerivAt 0 hzt_d
      have hprod := ((hρc_t.mul hΓd).neg).div_const 2
      refine ⟨_, hprod, ?_, ?_⟩
      · have h0 := (hchr_z 0 a b).1
        rw [abs_div, abs_neg, abs_mul, abs_of_pos hρz_pos, abs_of_pos two_pos]
        have hX0 : |PolarCapScatChart3D.chr (pullMetric c.O c.rr c.d c.η c.G) z 0 a b| ≤ |X0K K| :=
          h0.trans (le_abs_self _)
        have : ρc c.rr c.d c.η z * |PolarCapScatChart3D.chr (pullMetric c.O c.rr c.d c.η c.G) z 0 a b| ≤
            rhoHi K * |X0K K| := mul_le_mul hρz_hi hX0 (abs_nonneg _) (rhoHi_pos K).le
        linarith [rhoHi_pos K, abs_nonneg (X0K K)]
      · have h0 := (hchr_z 0 a b).1
        have h1 := (hchr_z 0 a b).2
        have hX0 : |PolarCapScatChart3D.chr (pullMetric c.O c.rr c.d c.η c.G) z 0 a b| ≤ |X0K K| :=
          h0.trans (le_abs_self _)
        have hX1 : ‖fderiv ℝ (fun w => PolarCapScatChart3D.chr (pullMetric c.O c.rr c.d c.η c.G) w 0 a b) z h‖ ≤
            |X1K K| * ‖h‖ :=
          (ContinuousLinearMap.le_opNorm _ h).trans (mul_le_mul_of_nonneg_right
            (h1.trans (le_abs_self _)) (norm_nonneg _))
        rw [abs_div, abs_neg, abs_of_pos two_pos]
        have t1 := abs_add_le ((ρc c.rr c.d c.η z * h 0) *
            PolarCapScatChart3D.chr (pullMetric c.O c.rr c.d c.η c.G) z 0 a b)
          (ρc c.rr c.d c.η z *
            fderiv ℝ (fun w => PolarCapScatChart3D.chr (pullMetric c.O c.rr c.d c.η c.G) w 0 a b) z h)
        rw [abs_mul, abs_mul, abs_of_pos hρz_pos] at t1
        have ha1 : |ρc c.rr c.d c.η z * h 0| *
            |PolarCapScatChart3D.chr (pullMetric c.O c.rr c.d c.η c.G) z 0 a b| ≤
            8 * rhoHi K * |X0K K| := by
          have hh1 : |ρc c.rr c.d c.η z * h 0| ≤ 8 * rhoHi K := by
            have := (div_le_iff₀ hρz_pos).1 hρ_h0_le; nlinarith [hxz_le1, hρz_hi]
          exact mul_le_mul hh1 hX0 (abs_nonneg _) (by have := rhoHi_pos K; positivity)
        have ha2 : ρc c.rr c.d c.η z *
            |fderiv ℝ (fun w => PolarCapScatChart3D.chr (pullMetric c.O c.rr c.d c.η c.G) w 0 a b) z h| ≤
            2 * rhoHi K * |X1K K| * (1 + 1 / K.rlo) := by
          have hh2 : ‖h‖ ≤ 2 * (1 + 1 / K.rlo) := by
            have := K.rlo_pos; nlinarith [hh_norm, hxz_le1]
          have hnorm_abs : |fderiv ℝ (fun w => PolarCapScatChart3D.chr (pullMetric c.O c.rr c.d c.η c.G) w 0 a b) z h| ≤
              |X1K K| * (2 * (1 + 1 / K.rlo)) := by
            rw [← Real.norm_eq_abs]; exact hX1.trans (mul_le_mul_of_nonneg_left hh2 (abs_nonneg _))
          calc _ ≤ rhoHi K * (|X1K K| * (2 * (1 + 1 / K.rlo))) :=
                mul_le_mul hρz_hi hnorm_abs (abs_nonneg _) (rhoHi_pos K).le
            _ = 2 * rhoHi K * |X1K K| * (1 + 1 / K.rlo) := by ring
        have hkr1 : 1 ≤ 1 + 1 / K.rlo := by have := K.rlo_pos; linarith [div_nonneg one_pos.le (K.rlo_pos).le]
        dsimp only [M_κ]; have := rhoHi_pos K
        nlinarith [abs_nonneg (X0K K), abs_nonneg (X1K K)]
    obtain ⟨da1, ha1_d, ha1_0, ha1_1⟩ := hcoef 1 1
    obtain ⟨da2, ha2_d, ha2_0, ha2_1⟩ := hcoef 2 2
    obtain ⟨db, hb_d, hb_0, hb_1⟩ := hcoef 1 2
    have hcθ_le1 : |cθt 0| ≤ 1 := by
      dsimp only [cθt]; rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos, ← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (vt 0 2)]
    have hsθ_le1 : |sθt 0| ≤ 1 := by
      dsimp only [sθt]; rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos, ← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (vt 0 1)]
    have hκ_d : HasDerivAt κt _ 0 :=
      (((ha1_d.mul (hcθ_d.pow 2)).add (((hb_d.const_mul 2).mul hcθ_d).mul hsθ_d)).add
        (ha2_d.mul (hsθ_d.pow 2)))
    refine ⟨_, hκ_d, ?_⟩
    -- Triangle inequality over the 3 quadratic bend terms (each `≤ C * (1 + st 0 ^ 2)`)
    have hS : 1 ≤ 1 + st 0 ^ 2 := by nlinarith [sq_nonneg (st 0)]
    have hkr : 0 ≤ 1 + 1 / K.rlo := by have := K.rlo_pos; positivity
    have hMκ_nn : 0 ≤ M_κ := by have := rhoHi_pos K; positivity
    have hCdθ_nn : 0 ≤ C_dθ := by positivity
    have hX_nn : 0 ≤ rhoHi K * |X0K K| + 1 := by have := rhoHi_pos K; positivity
    have hB1 : |da1 * cθt 0 ^ 2 + a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z *
        (2 * cθt 0 ^ (2 - 1) * dcθ)| ≤
        (M_κ * (1 + 1 / K.rlo) + 2 * (rhoHi K * |X0K K| + 1) * C_dθ) * (1 + st 0 ^ 2) := by
      have t1 := abs_add_le (da1 * cθt 0 ^ 2) (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z *
        (2 * cθt 0 ^ (2 - 1) * dcθ))
      simp only [Nat.reduceSub, pow_one, abs_mul, abs_pow, abs_of_pos two_pos] at t1
      have hc2 : |cθt 0| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hcθ_le1
      have h1 : |da1| * |cθt 0| ^ 2 ≤ M_κ * (1 + 1 / K.rlo) * (1 + st 0 ^ 2) := by
        calc _ ≤ (M_κ * (1 + 1 / K.rlo)) * 1 := mul_le_mul ha1_1 hc2 (sq_nonneg _) (by positivity)
          _ ≤ M_κ * (1 + 1 / K.rlo) * (1 + st 0 ^ 2) := by nlinarith
      have h2 : |a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z| * (2 * |cθt 0| * |dcθ|) ≤
          2 * (rhoHi K * |X0K K| + 1) * C_dθ * (1 + st 0 ^ 2) := by
        have h2a : 2 * |cθt 0| * |dcθ| ≤ 2 * (C_dθ * (1 + st 0 ^ 2)) := by
          calc _ ≤ 2 * 1 * (C_dθ * (1 + st 0 ^ 2)) := by gcongr
            _ = 2 * (C_dθ * (1 + st 0 ^ 2)) := by ring
        calc _ ≤ (rhoHi K * |X0K K| + 1) * (2 * (C_dθ * (1 + st 0 ^ 2))) :=
              mul_le_mul ha1_0 h2a (by positivity) hX_nn
          _ = 2 * (rhoHi K * |X0K K| + 1) * C_dθ * (1 + st 0 ^ 2) := by ring
      linarith
    have hB2 : |da2 * sθt 0 ^ 2 + a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z *
        (2 * sθt 0 ^ (2 - 1) * dsθ)| ≤
        (M_κ * (1 + 1 / K.rlo) + 2 * (rhoHi K * |X0K K| + 1) * C_dθ) * (1 + st 0 ^ 2) := by
      have t1 := abs_add_le (da2 * sθt 0 ^ 2) (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z *
        (2 * sθt 0 ^ (2 - 1) * dsθ))
      simp only [Nat.reduceSub, pow_one, abs_mul, abs_pow, abs_of_pos two_pos] at t1
      have hs2 : |sθt 0| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hsθ_le1
      have h1 : |da2| * |sθt 0| ^ 2 ≤ M_κ * (1 + 1 / K.rlo) * (1 + st 0 ^ 2) := by
        calc _ ≤ (M_κ * (1 + 1 / K.rlo)) * 1 := mul_le_mul ha2_1 hs2 (sq_nonneg _) (by positivity)
          _ ≤ M_κ * (1 + 1 / K.rlo) * (1 + st 0 ^ 2) := by nlinarith
      have h2 : |a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z| * (2 * |sθt 0| * |dsθ|) ≤
          2 * (rhoHi K * |X0K K| + 1) * C_dθ * (1 + st 0 ^ 2) := by
        have h2a : 2 * |sθt 0| * |dsθ| ≤ 2 * (C_dθ * (1 + st 0 ^ 2)) := by
          calc _ ≤ 2 * 1 * (C_dθ * (1 + st 0 ^ 2)) := by gcongr
            _ = 2 * (C_dθ * (1 + st 0 ^ 2)) := by ring
        calc _ ≤ (rhoHi K * |X0K K| + 1) * (2 * (C_dθ * (1 + st 0 ^ 2))) :=
              mul_le_mul ha2_0 h2a (by positivity) hX_nn
          _ = 2 * (rhoHi K * |X0K K| + 1) * C_dθ * (1 + st 0 ^ 2) := by ring
      linarith
    have hB3 : |(2 * db * cθt 0 + 2 * bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z * dcθ) *
        sθt 0 + 2 * bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z * cθt 0 * dsθ| ≤
        (2 * M_κ * (1 + 1 / K.rlo) + 4 * (rhoHi K * |X0K K| + 1) * C_dθ) * (1 + st 0 ^ 2) := by
      have t1 := abs_add_le
        ((2 * db * cθt 0 + 2 * bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z * dcθ) * sθt 0)
        (2 * bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z * cθt 0 * dsθ)
      have t2 := abs_add_le (2 * db * cθt 0)
        (2 * bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z * dcθ)
      simp only [abs_mul, abs_of_pos two_pos] at t1 t2
      have h1 : 2 * |db| * |cθt 0| ≤ 2 * M_κ * (1 + 1 / K.rlo) * (1 + st 0 ^ 2) := by
        calc _ ≤ 2 * (M_κ * (1 + 1 / K.rlo)) * 1 := by gcongr
          _ ≤ 2 * M_κ * (1 + 1 / K.rlo) * (1 + st 0 ^ 2) := by nlinarith
      have h2 : 2 * |bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z| * |dcθ| ≤
          2 * (rhoHi K * |X0K K| + 1) * C_dθ * (1 + st 0 ^ 2) := by
        calc _ ≤ 2 * (rhoHi K * |X0K K| + 1) * (C_dθ * (1 + st 0 ^ 2)) := by gcongr
          _ = 2 * (rhoHi K * |X0K K| + 1) * C_dθ * (1 + st 0 ^ 2) := by ring
      have h3 : 2 * |bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z| * |cθt 0| * |dsθ| ≤
          2 * (rhoHi K * |X0K K| + 1) * C_dθ * (1 + st 0 ^ 2) := by
        calc _ ≤ 2 * (rhoHi K * |X0K K| + 1) * 1 * (C_dθ * (1 + st 0 ^ 2)) := by gcongr
          _ = 2 * (rhoHi K * |X0K K| + 1) * C_dθ * (1 + st 0 ^ 2) := by ring
      have hprod : |2 * db * cθt 0 + 2 * bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z * dcθ| *
          |sθt 0| ≤ |2 * db * cθt 0 + 2 * bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z * dcθ| :=
        mul_le_of_le_one_right (abs_nonneg _) hsθ_le1
      linarith
    have htr := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    dsimp only [C_dκ]; nlinarith
  obtain ⟨dκ, hκ_d, hκ_bd⟩ := hκ_deriv
  obtain ⟨dsT, hsT_d, hsT_bd⟩ := hsT_deriv
  obtain ⟨dρx, hρx_d, hρx_bd⟩ := hρx_deriv
  obtain ⟨deF, heF_d, heF_bd⟩ := heF_deriv
  exact ⟨dv, ds, dl, dcθ, dsθ, dκ, dsT, dρx, deF, hvt_d, hdv_bd, hst_d, hds_bd, hlt_d, hdl_bd,
    hcθ_d, hdcθ_bd, hsθ_d, hdsθ_bd, hκ_d, hκ_bd, hsT_d, hsT_bd, hρx_d, hρx_bd, heF_d, heF_bd⟩

end FarKernelZDerivParts

/-! ### Hook 2 Part D3: `exp_ray_combined_decay`, `far_matrix_vel_derivs`, `exists_far_kernel_deriv_bound` -/

section FarKernelFullDeriv

variable {K : ChartClass}

/-- Combined exponential decay on a ray `(z, y)` with `|l| < 1/4` and `s > 0`:
`rexp (-F * l^2 / (2 * κ)) * rexp (F / xc y - F / xc z)` is bounded by
`rexp 1 * (if 2 * xc z < xc y then rexp (-F / (4 * xc z)) else 1) * rexp (-2 * c_dec * s)`
where `c_dec = √(F * famMD D) / 8`. -/
private lemma exp_ray_combined_decay (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) {F : ℝ} (hF : 1 ≤ F) {c : ChartAt K}
    (hη : c.η ≤ etaGlobalDecay D hDR pkg) {z y : E3} (hz : z ∈ c.ch.region) (hy : y ∈ c.ch.region)
    {l θ s : ℝ} (hl : |l| < 1 / 4) (hs : 0 < s)
    (hpsi : psiAt pkg c z y =
      s • KernelToBox3D.diagLin (scale c.rr c.d c.η z) (LaunchSphereCoV3D.lv l θ)) :
    let κ := ownBendAt c z θ
    let c_dec := √(F * famMD D) / 8
    rexp (-F * l ^ 2 / (2 * κ)) * rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) ≤
      rexp 1 *
        (if 2 * xc c.rr c.d c.η z < xc c.rr c.d c.η y then
          rexp (-F / (4 * xc c.rr c.d c.η z)) else 1) *
        rexp (-2 * c_dec * s) := by
  intro κ c_dec
  have hF0 : 0 < F := one_pos.trans_le hF
  set κ_min := famMD D
  have hκ_pos : 0 < κ_min := famMD_pos D
  have hηKB : c.η ≤ min (etaKernel D hDR pkg) (etaBend D) := hη.trans (min_le_left _ _)
  obtain ⟨_, hreg, hbend⟩ := cap_chart_bounds D hDR pkg hηKB
  obtain ⟨hxz_pos, _, _, _⟩ := hreg z hz
  obtain ⟨hxy_pos, _, _, _⟩ := hreg y hy
  have hκ_ge : κ_min ≤ κ := hbend z hz θ
  have hκ_pos' : 0 < κ := hκ_pos.trans_le hκ_ge
  have hray := exp_ray_second_order D hDR pkg hη hz hy hl hpsi
  have hxc_diff := hray.2.2.2.2.2.2.2.2.1
  have hxy_99 := hray.2.2.2.2.2.2.2.2.2.1
  have hΔ_eq : F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z =
      -F * (1 / xc c.rr c.d c.η z - 1 / xc c.rr c.d c.η y) := by ring
  have hΔ_frac : 1 / xc c.rr c.d c.η z - 1 / xc c.rr c.d c.η y =
      (xc c.rr c.d c.η y - xc c.rr c.d c.η z) / (xc c.rr c.d c.η z * xc c.rr c.d c.η y) := by
    field_simp [hxz_pos.ne', hxy_pos.ne']
  set c_raw := √(F * κ_min) / 2
  have hc_raw_eq : c_raw = 4 * c_dec := by dsimp only [c_raw, c_dec]; ring
  have hexp_main : rexp (-F * l ^ 2 / (2 * κ)) *
      rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) ≤
      rexp 1 * rexp (-c_raw * s) := by
    rw [hΔ_eq, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    by_cases hsub : xc c.rr c.d c.η y ≤ (101 / 100 : ℝ) * xc c.rr c.d c.η z
    · have hlower : (2 / 5 : ℝ) * κ * s ^ 2 ≤
          l ^ 2 / (2 * κ) + (1 / xc c.rr c.d c.η z - 1 / xc c.rr c.d c.η y) := by
        rw [hΔ_frac]
        have hrat_lo : (100 / 101 : ℝ) ≤ xc c.rr c.d c.η z / xc c.rr c.d c.η y := by
          rw [le_div_iff₀ hxy_pos]; linarith
        have hrat_hi : xc c.rr c.d c.η z / xc c.rr c.d c.η y ≤ 100 / 99 := by
          rw [div_le_iff₀ hxy_pos]; linarith
        have hfrac_ge : (xc c.rr c.d c.η z / xc c.rr c.d c.η y) *
            (l * s + (19 / 20) * κ * s ^ 2) ≤
            (xc c.rr c.d c.η y - xc c.rr c.d c.η z) /
              (xc c.rr c.d c.η z * xc c.rr c.d c.η y) := by
          have h1 : (xc c.rr c.d c.η z / xc c.rr c.d c.η y) *
              (l * s + (19 / 20) * κ * s ^ 2) =
              (xc c.rr c.d c.η z ^ 2 * (l * s + (19 / 20) * κ * s ^ 2)) /
                (xc c.rr c.d c.η z * xc c.rr c.d c.η y) := by
            field_simp [hxz_pos.ne', hxy_pos.ne']
          rw [h1]
          exact div_le_div_of_nonneg_right hxc_diff (by positivity)
        have hκs : √κ ^ 2 = κ := Real.sq_sqrt hκ_pos'.le
        have hκne : √κ ≠ 0 := (Real.sqrt_pos.2 hκ_pos').ne'
        rcases le_total 0 (l * s + (19 / 20) * κ * s ^ 2) with hnn | hnp
        · have h2 := mul_le_mul_of_nonneg_right hrat_lo hnn
          have hsq : 0 ≤ (l / √κ + (100 / 101) * √κ * s) ^ 2 := sq_nonneg _
          have hid : l ^ 2 / (2 * κ) + (100 / 101) * (l * s + (19 / 20) * κ * s ^ 2) -
              (2 / 5) * κ * s ^ 2 =
              (1 / 2) * (l / √κ + (100 / 101) * √κ * s) ^ 2 + (5146 / 102010) * κ * s ^ 2 := by
            field_simp [hκne]; rw [hκs]; ring
          have : 0 ≤ (5146 / 102010 : ℝ) * κ * s ^ 2 := by positivity
          linarith
        · have h2 := mul_le_mul_of_nonpos_right hrat_hi hnp
          have hsq : 0 ≤ (l / √κ + (100 / 99) * √κ * s) ^ 2 := sq_nonneg _
          have hid : l ^ 2 / (2 * κ) + (100 / 99) * (l * s + (19 / 20) * κ * s ^ 2) -
              (2 / 5) * κ * s ^ 2 =
              (1 / 2) * (l / √κ + (100 / 99) * √κ * s) ^ 2 + (4846 / 98010) * κ * s ^ 2 := by
            field_simp [hκne]; rw [hκs]; ring
          have : 0 ≤ (4846 / 98010 : ℝ) * κ * s ^ 2 := by positivity
          linarith
      have hlin : c_raw * s - 1 ≤ F * ((2 / 5 : ℝ) * κ * s ^ 2) := by
        have hsq : 0 ≤ (√(F * κ_min) * s / 2 - 1) ^ 2 := sq_nonneg _
        have hFk : √(F * κ_min) ^ 2 = F * κ_min := Real.sq_sqrt (by positivity)
        have hexp1 : (√(F * κ_min) * s / 2 - 1) ^ 2 =
            (1 / 4) * (F * κ_min) * s ^ 2 - √(F * κ_min) * s + 1 := by
          calc _ = √(F * κ_min) ^ 2 * s ^ 2 / 4 - √(F * κ_min) * s + 1 := by ring
            _ = (1 / 4) * (F * κ_min) * s ^ 2 - √(F * κ_min) * s + 1 := by rw [hFk]; ring
        have hge : (1 / 4) * (F * κ_min) * s ^ 2 ≤ F * ((2 / 5) * κ * s ^ 2) := by
          nlinarith [sq_nonneg s]
        dsimp only [c_raw]; nlinarith
      have hmul := mul_le_mul_of_nonneg_left hlower hF0.le
      have hrew : -F * l ^ 2 / (2 * κ) + -F * (1 / xc c.rr c.d c.η z - 1 / xc c.rr c.d c.η y) =
          -(F * (l ^ 2 / (2 * κ) + (1 / xc c.rr c.d c.η z - 1 / xc c.rr c.d c.η y))) := by ring
      linarith
    · push Not at hsub
      have h101 : 1 / (101 * xc c.rr c.d c.η z) ≤
          1 / xc c.rr c.d c.η z - 1 / xc c.rr c.d c.η y := by
        rw [hΔ_frac, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (1 / 101 : ℝ) * xc c.rr c.d c.η y ≤ xc c.rr c.d c.η y - xc c.rr c.d c.η z := by
          linarith
        nlinarith [hxz_pos, hxy_pos]
      have htw_lo := hray.2.2.2.2.1
      have htw_lt := hray.1
      have hdiam_le : ‖s • KernelToBox3D.diagLin (scale c.rr c.d c.η z)
          (LaunchSphereCoV3D.lv l θ)‖ ≤ 2 / (303 * (√κ_min + 1)) := by
        have h1 := hray.2.2.1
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
        have hyz := NormalCutFlowKernel3D.cap_diam_small hρd_pos hηD hz hy
        have hρ_le : ρ_diam ≤ 2 / (303 * (√κ_min + 1)) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        linarith
      have hxs : xc c.rr c.d c.η z * s ≤ 2 / (303 * (√κ_min + 1)) := by
        have h1 : xc c.rr c.d c.η z * |s| ≤ _ := htw_lo.trans hdiam_le
        rwa [abs_of_pos hs] at h1
      have hcs_le : c_raw * s ≤ F / (101 * xc c.rr c.d c.η z) := by
        have hF_ge : √F ≤ F := by
          have : 1 ≤ √F := by rw [Real.le_sqrt zero_le_one hF0.le]; norm_num; linarith
          nlinarith [Real.mul_self_sqrt hF0.le]
        have h1 : c_raw * s ≤ F * √κ_min * s / 2 := by
          dsimp only [c_raw]
          rw [Real.sqrt_mul hF0.le]
          have : √F * √κ_min * s ≤ F * √κ_min * s := by
            have := Real.sqrt_nonneg κ_min; nlinarith
          linarith
        have h2 : s * (√κ_min + 1) ≤ 2 / (303 * xc c.rr c.d c.η z) := by
          rw [le_div_iff₀ (by positivity)]
          have h3 := (le_div_iff₀ (by positivity : 0 < 303 * (√κ_min + 1))).1 hxs
          linarith
        have h3 : √κ_min * s / 2 ≤ 1 / (101 * xc c.rr c.d c.η z) := by
          have : √κ_min * s ≤ s * (√κ_min + 1) := by nlinarith
          have h4 := this.trans h2
          have h5 : (2 / (303 * xc c.rr c.d c.η z)) / 2 = 1 / (303 * xc c.rr c.d c.η z) := by ring
          have h6 : 1 / (303 * xc c.rr c.d c.η z) ≤ 1 / (101 * xc c.rr c.d c.η z) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
          linarith
        calc c_raw * s ≤ F * (√κ_min * s / 2) := by linarith
          _ ≤ F * (1 / (101 * xc c.rr c.d c.η z)) := mul_le_mul_of_nonneg_left h3 hF0.le
          _ = F / (101 * xc c.rr c.d c.η z) := by ring
      have hl_nn : 0 ≤ F * l ^ 2 / (2 * κ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left h101 hF0.le
      have hF101 : F * (1 / (101 * xc c.rr c.d c.η z)) = F / (101 * xc c.rr c.d c.η z) := by ring
      linarith
  split_ifs with h2x
  · -- `2 * xc z < xc y`: split exponent in half!
    have hhalf_x : 1 / (2 * xc c.rr c.d c.η z) ≤
        1 / xc c.rr c.d c.η z - 1 / xc c.rr c.d c.η y := by
      rw [hΔ_frac, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hxz_pos, hxy_pos]
    have hstep_sq : (rexp (-F * l ^ 2 / (2 * κ)) *
        rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z)) ^ 2 ≤
        (rexp 1 * rexp (-F / (4 * xc c.rr c.d c.η z)) * rexp (-2 * c_dec * s)) ^ 2 := by
      have hexp2 : rexp (-F * l ^ 2 / (2 * κ)) *
          rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z) ≤
          rexp (-F / (2 * xc c.rr c.d c.η z)) := by
        rw [hΔ_eq, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hl_nn : 0 ≤ F * l ^ 2 / (2 * κ) := by positivity
        have hm := mul_le_mul_of_nonneg_left hhalf_x hF0.le
        have : F * (1 / (2 * xc c.rr c.d c.η z)) = F / (2 * xc c.rr c.d c.η z) := by ring
        linarith
      have hprod := mul_le_mul hexp_main hexp2 (by positivity) (by positivity)
      have hrhs_eq : (rexp 1 * rexp (-c_raw * s)) * rexp (-F / (2 * xc c.rr c.d c.η z)) ≤
          (rexp 1 * rexp (-F / (4 * xc c.rr c.d c.η z)) * rexp (-2 * c_dec * s)) ^ 2 := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        have he1 : rexp 1 ≤ rexp (2 * 1) := Real.exp_le_exp.2 (by norm_num)
        have h1 : rexp (-c_raw * s) = rexp ((2 : ℕ) * (-2 * c_dec * s)) := by
          congr 1; push_cast; rw [hc_raw_eq]; ring
        have h2 : rexp (-F / (2 * xc c.rr c.d c.η z)) =
            rexp ((2 : ℕ) * (-F / (4 * xc c.rr c.d c.η z))) := by
          congr 1; push_cast; ring
        rw [h1, h2]
        have : 0 ≤ rexp ((2 : ℕ) * (-2 * c_dec * s)) := (Real.exp_pos _).le
        have : 0 ≤ rexp ((2 : ℕ) * (-F / (4 * xc c.rr c.d c.η z))) := (Real.exp_pos _).le
        nlinarith [mul_le_mul_of_nonneg_right he1 (by positivity :
          0 ≤ rexp ((2 : ℕ) * (-2 * c_dec * s)) * rexp ((2 : ℕ) * (-F / (4 * xc c.rr c.d c.η z))))]
      have hlhs_eq : (rexp (-F * l ^ 2 / (2 * κ)) *
          rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z)) ^ 2 =
          (rexp (-F * l ^ 2 / (2 * κ)) * rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z)) *
          (rexp (-F * l ^ 2 / (2 * κ)) * rexp (F / xc c.rr c.d c.η y - F / xc c.rr c.d c.η z)) :=
        sq _
      rw [hlhs_eq]; exact hprod.trans hrhs_eq
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hstep_sq
  · rw [mul_one]
    have hdec_le : rexp (-c_raw * s) ≤ rexp (-2 * c_dec * s) :=
      Real.exp_le_exp.2 (by rw [hc_raw_eq]; have : 0 < c_dec := by positivity; nlinarith)
    exact hexp_main.trans (mul_le_mul_of_nonneg_left hdec_le (Real.exp_pos _).le)

/-- **Part 2 of `Z_k`-derivative (`far_matrix_vel_derivs`)**:
along `Z_t = Z + t • ej k`, `z_t = B_j.map Z_t = z + t • h`, proves `HasDerivAt` at `t = 0` AND
explicit `x`-independent bounds on `A_t`, `det A_t`, `B_t`, and `vArr_t` (`≤ C_vArr * (1 + s^4)`)! -/
private lemma far_matrix_vel_derivs (D : MetricTrueFamData K) (hDR : D.Rrest + 1 ≤ D.R₁)
    (pkg : CapExpPkg K) {R : ℝ} (hR : 4 ≤ R) {c : ChartAt K} (hη : c.η ≤ etaFar D hDR pkg R)
    {F : ℝ} (hF : 1 ≤ F) {δ : ℝ}
    (j : (familyR c (lt_of_lt_of_le (by norm_num) hR)
      (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ).ι)
    {Z y : E3} (hZ : Z ∈ boxSet R) (hy : y ∈ c.ch.region) (k : Fin 3)
    (hs_ge : 2 * farSepConst K pkg ≤ LaunchKernelCoV3D.cylS (KernelToBox3D.diagLin
      (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η
        ((familyR c (lt_of_lt_of_le (by norm_num) hR)
          (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ).box j).B.map Z))
      (psiAt pkg c ((familyR c (lt_of_lt_of_le (by norm_num) hR)
        (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ).box j).B.map Z y)))
    (hl_lt : |LaunchKernelCoV3D.cylL (KernelToBox3D.diagLin
      (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η
        ((familyR c (lt_of_lt_of_le (by norm_num) hR)
          (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ).box j).B.map Z))
      (psiAt pkg c ((familyR c (lt_of_lt_of_le (by norm_num) hR)
        (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ).box j).B.map Z y))| <
      1 / 4) :
    let hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
    let P := familyR c hR0 (hη.trans (etaFar_le_etaLarge D hDR pkg R)) F (one_pos.trans_le hF) δ
    let Zt : ℝ → E3 := fun t => Z + t • WeakDerivToFourierH1_3D.ej k
    let zt : ℝ → E3 := fun t => (P.box j).B.map (Zt t)
    let vt : ℝ → E3 := fun t => KernelToBox3D.diagLin
      (LaunchKernelCoV3D.dinv (scale c.rr c.d c.η (zt t))) (psiAt pkg c (zt t) y)
    let st : ℝ → ℝ := fun t => LaunchKernelCoV3D.cylS (vt t)
    let At : ℝ → E3 →L[ℝ] E3 := fun t => fderiv ℝ (psiAt pkg c (zt t)) y
    let Bt : ℝ → E3 →L[ℝ] E3 := fun t => fderiv ℝ (expAt pkg c (zt t)) (psiAt pkg c (zt t) y)
    let vArrt : ℝ → Fin 3 → ℝ := fun t a =>
      (Bt t ((st t)⁻¹ • psiAt pkg c (zt t) y)) a / scale c.rr c.d c.η y a
    let s_min := 2 * farSepConst K pkg
    let C_z0 := 1 / (2 * K.rlo) + 2 * (pkg.M₂ + pkg.M₃)
    let C_dv := 64 + 16 * (1 + pkg.M₂) * (1 + 1 / K.rlo) + 16 * pkg.M₂ * rhoHi K * (4 + C_z0)
    let C_W := (5 * C_dv / 2 + 2 * (1 + pkg.M₂) * (1 + 1 / K.rlo)) / s_min
    let C_det := 81 * pkg.M₂ * (1 + 1 / K.rlo)
    let C_vArr := 40 * pkg.M₂ * rhoHi K * (1 + 1 / K.rlo) +
      32 * pkg.M₂ * rhoHi K * C_W + 8 * rhoHi K * (C_dv / (K.rlo * s_min) + 2 * C_dv / (K.rlo * s_min)) +
      8 * C_W + 20 * pkg.M₂ * (1 + 1 / K.rlo)
    ∃ (ddet : ℝ) (dvArr : Fin 3 → ℝ),
      |(At 0).toLinearMap.det| ≤ 4 ∧
      HasDerivAt (fun t => (At t).toLinearMap.det) ddet 0 ∧
        |ddet| ≤ C_det ∧
      (∀ a : Fin 3, HasDerivAt (fun t => vArrt t a) (dvArr a) 0 ∧
        |dvArr a| ≤ C_vArr * (1 + st 0 ^ 4)) := by
  intro hR0 P Zt zt vt st At Bt vArrt s_min C_z0 C_dv C_W C_det C_vArr
  have hZ4 : Z ∈ boxSet (4 * R) := fun a => (hZ a).trans (by linarith)
  have heq_box := box_xc_ρc_equiv D hDR pkg hR hη hF j hZ4
  have hη_gs : c.η ≤ etaGlobalSchur D hDR pkg := hη.trans (etaFar_le_globalSchur D hDR pkg R)
  have hηD : c.η ≤ etaGlobalDecay D hDR pkg := hη_gs.trans (min_le_left _ _)
  have hηKB : c.η ≤ min (etaKernel D hDR pkg) (etaBend D) := hηD.trans (min_le_left _ _)
  have hη_pkg : c.η ≤ pkg.η₁ :=
    (hηKB.trans (min_le_left _ _)).trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  obtain ⟨_, hreg, _⟩ := cap_chart_bounds D hDR pkg hηKB
  set z := zt 0
  set p := P.ctr j
  have hz_eq0 : z = (P.box j).B.map Z := by simp [z, zt, Zt]
  have hz_mem : z ∈ c.ch.region := by rw [hz_eq0]; exact (P.place j).1 Z hZ
  have hp_mem : p ∈ c.ch.region := j.2.1
  obtain ⟨hxz_pos, _, hρz_lo, hρz_hi⟩ := hreg z hz_mem
  obtain ⟨hxy_pos, _, hρy_lo, hρy_hi⟩ := hreg y hy
  obtain ⟨hxp_pos, _, hρp_lo, _⟩ := hreg p hp_mem
  have hρz_pos : 0 < ρc c.rr c.d c.η z := lt_of_lt_of_le (by have := K.rlo_pos; positivity) hρz_lo
  have hρy_pos : 0 < ρc c.rr c.d c.η y := lt_of_lt_of_le (by have := K.rlo_pos; positivity) hρy_lo
  have hρp_pos : 0 < ρc c.rr c.d c.η p := lt_of_lt_of_le (by have := K.rlo_pos; positivity) hρp_lo
  have hs_min_pos : 0 < s_min := mul_pos two_pos (farSepConst_pos K pkg)
  have hs_pos : 0 < st 0 := lt_of_lt_of_le hs_min_pos hs_ge
  have hxz_le1 : xc c.rr c.d c.η z ≤ 1 := by
    have h1 := heq_box.2.1; have h2 := heq_box.2.2.2.2; linarith
  -- Tangent vector `h := scale p k • ej k`, `zt t = z + t • h`
  set h : E3 := scale c.rr c.d c.η p k • WeakDerivToFourierH1_3D.ej k
  have hzt_eq : ∀ t : ℝ, zt t = z + t • h := fun t => by
    have hmap := MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily.box_map P j
    change (P.box j).B.map (Z + t • WeakDerivToFourierH1_3D.ej k) =
      (P.box j).B.map Z + t • (scale c.rr c.d c.η p k • WeakDerivToFourierH1_3D.ej k)
    rw [hmap]; ext a
    simp only [polarBox, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      WeakDerivToFourierH1_3D.ej, EuclideanSpace.single_apply]
    by_cases hak : a = k <;> simp [hak] <;> ring
  have hh_norm : ‖h‖ ≤ 2 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z := by
    dsimp only [h]
    rw [norm_smul, Real.norm_eq_abs, show ‖WeakDerivToFourierH1_3D.ej k‖ = 1 by
      simp [WeakDerivToFourierH1_3D.ej], mul_one]
    fin_cases k
    · simp only [scale, ite_true,
        abs_of_pos (by positivity : 0 < xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)]
      have hxp_le1 : xc c.rr c.d c.η p ≤ 1 := by have := heq_box.2.2.2.2; linarith
      have hxp_le2z : xc c.rr c.d c.η p ≤ 2 * xc c.rr c.d c.η z := by linarith [heq_box.1]
      have hdiv : xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p ≤ xc c.rr c.d c.η p / (K.rlo / 2) := by
        calc xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p
            = (xc c.rr c.d c.η p * xc c.rr c.d c.η p) / ρc c.rr c.d c.η p := by ring
          _ ≤ (1 * xc c.rr c.d c.η p) / (K.rlo / 2) :=
              div_le_div₀ (by positivity) (by nlinarith) (by have := K.rlo_pos; positivity) hρp_lo
          _ = xc c.rr c.d c.η p / (K.rlo / 2) := by ring
      have : xc c.rr c.d c.η p / (K.rlo / 2) = 2 * (1 / K.rlo) * xc c.rr c.d c.η p := by ring
      have hkr := K.rlo_pos
      nlinarith [div_nonneg one_pos.le hkr.le]
    · simp only [scale, show (1 : Fin 3) ≠ 0 by decide, ite_false, abs_of_pos hxp_pos]
      have hkr := K.rlo_pos; have : 0 ≤ 1 / K.rlo := by positivity; nlinarith [heq_box.1, hxz_pos]
    · simp only [scale, show (2 : Fin 3) ≠ 0 by decide, ite_false, abs_of_pos hxp_pos]
      have hkr := K.rlo_pos; have : 0 ≤ 1 / K.rlo := by positivity; nlinarith [heq_box.1, hxz_pos]
  -- Diameter bounds on `c.ch.region`
  set M₂ := pkg.M₂; set M₃ := pkg.M₃; set ρ_hi := rhoHi K
  set C_err := 12 * M₂ * (1 + M₂ + M₃) * (1 + ρ_hi) + 4 * M₃ * ρ_hi + 32 * M₂ + 1
  set ρ_diam := min (min (1 / 2) (pkg.ρψ / 6))
    (min (min (NormalCutFlowKernel3D.safeExpRad pkg / 4) (1 / (4 * (M₂ + M₃ + 1))))
      (min (famMD D / (40 * C_err)) (2 / (303 * (√(famMD D) + 1)))))
  have hρd_pos : 0 < ρ_diam := by
    have := pkg.hρψ; have := NormalCutFlowKernel3D.safeExpRad_pos pkg
    have := pkg.hM₂; have := pkg.hM₃; have := rhoHi_pos K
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
  have hyz_M2 : pkg.M₂ * ‖y - z‖ ≤ 1 / 4 := by
    have h1 : ρ_diam ≤ 1 / (4 * (M₂ + M₃ + 1)) :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : ‖y - z‖ ≤ 1 / (4 * (M₂ + M₃ + 1)) := hyz_lt.le.trans h1
    have hpos : 0 < 4 * (M₂ + M₃ + 1) := by have := pkg.hM₂; have := pkg.hM₃; positivity
    have h3 := (le_div_iff₀ hpos).1 h2
    have := pkg.hM₂; have := pkg.hM₃; nlinarith [norm_nonneg (y - z)]
  -- Ray geometry: `xc y ≥ (99/100) xc z ≥ (1/2) xc z`, `‖W 0‖ ≤ (5/4) xc z`, `‖y - z‖ ≤ 2 xc z (s + s^2)`
  set d := scale c.rr c.d c.η z
  set q := LaunchKernelCoV3D.launchCoord d (psiAt pkg c z) y
  have hd_ne : ∀ idx : Fin 3, d idx ≠ 0 := fun idx =>
    PolarCapScatChart3D.scale_ne_zero c.s₀_pos hxz_pos.ne' idx
  have hv_re : KernelToBox3D.diagLin d (vt 0) = psiAt pkg c z y := by
    ext idx; simp [vt, z, KernelToBox3D.diagLin_apply, LaunchKernelCoV3D.dinv,
      mul_inv_cancel_left₀ (hd_ne idx)]
  have hpsi_q : psiAt pkg c z y = q.2.2 • KernelToBox3D.diagLin d
      (LaunchSphereCoV3D.lv q.2.1 q.1) := by
    rw [← hv_re, ← map_smul]; congr 1; exact (cylS_smul_lv_cylInv hs_pos.ne').symm
  have hray := exp_ray_second_order D hDR pkg hηD hz_mem hy hl_lt hpsi_q
  have hxy_ge : (1 / 2 : ℝ) * xc c.rr c.d c.η z ≤ xc c.rr c.d c.η y := by
    have := hray.2.2.2.2.2.2.2.2.2.1; linarith
  have hW0_norm : ‖(st 0)⁻¹ • psiAt pkg c z y‖ ≤ (5 / 4 : ℝ) * xc c.rr c.d c.η z := by
    have h1 := hray.2.2.2.2.2.1
    rw [← hpsi_q, show |q.2.2| = st 0 from abs_of_pos hs_pos] at h1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs_pos, inv_mul_le_iff₀ hs_pos]
    linarith
  have hyz_ray : ‖y - z‖ ≤ 2 * xc c.rr c.d c.η z * (st 0 + st 0 ^ 2) := by
    have h1 := hray.2.2.2.1
    have h2 := hray.2.2.2.2.2.1
    rw [show |q.2.2| = st 0 from abs_of_pos hs_pos] at h2
    calc ‖y - z‖ ≤ (3 / 2 : ℝ) * ‖q.2.2 • KernelToBox3D.diagLin d (LaunchSphereCoV3D.lv q.2.1 q.1)‖ := h1
      _ ≤ (3 / 2 : ℝ) * ((5 / 4 : ℝ) * xc c.rr c.d c.η z * st 0) := by gcongr
      _ ≤ 2 * xc c.rr c.d c.η z * (st 0 + st 0 ^ 2) := by nlinarith [hxz_pos, hs_pos, sq_nonneg (st 0)]
  -- Step 1: `A t = (fderiv Lψ (zt t, y)) ∘ inr` -> `HasDerivAt At A' 0` with `‖A'‖ ≤ pkg.M₂ * ‖h‖`!
  set Lψ := ChartLaunchPsi3D.launchPsi (pullMetric c.O c.rr c.d c.η c.G)
    (pkg.φ (NormalCutFlowKernel3D.capParam c.O c.rr c.d c.η)) pkg.ε₁
  have hline : HasDerivAt (fun t : ℝ => (zt t, y)) (h, (0 : E3)) 0 := by
    have h1 : HasDerivAt zt h 0 := by
      have : zt = fun t => z + t • h := funext hzt_eq
      rw [this]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z
    exact h1.prodMk (hasDerivAt_const (0 : ℝ) y)
  have hAt_eq : ∀ᶠ t in 𝓝 (0 : ℝ),
      At t = (fderiv ℝ Lψ (zt t, y)).comp (ContinuousLinearMap.inr ℝ E3 E3) := by
    have hopen : IsOpen {t : ℝ | ‖zt t‖ < 1 ∧ ‖y - zt t‖ < pkg.ρψ} := by
      have hzt_c : Continuous zt := by
        have : zt = fun t => z + t • h := funext hzt_eq; rw [this]; fun_prop
      exact (isOpen_lt hzt_c.norm continuous_const).inter
        (isOpen_lt (continuous_const.sub hzt_c).norm continuous_const)
    filter_upwards [hopen.mem_nhds ⟨by linarith, hyz_ψ⟩] with t ⟨ht1, ht2⟩
    have hcd := (pkg.hball c hη_pkg (zt t) y ht1.le ht2.le).1
    have hcomp : HasFDerivAt (fun y' => Lψ (zt t, y'))
        ((fderiv ℝ Lψ (zt t, y)).comp (ContinuousLinearMap.inr ℝ E3 E3)) y := by
      have hinr : HasFDerivAt (fun y' : E3 => (zt t, y')) (ContinuousLinearMap.inr ℝ E3 E3) y :=
        (hasFDerivAt_const (zt t) y).prodMk (hasFDerivAt_id y)
      exact (hcd.differentiableAt (by norm_num)).hasFDerivAt.comp y hinr
    exact hcomp.fderiv
  have hψ_cd : ContDiffAt ℝ 3 Lψ (z, y) := (pkg.hball c hη_pkg z y (by linarith) hyz_ψ.le).1
  have hfd_cd : ContDiffAt ℝ 2 (fderiv ℝ Lψ) (z, y) := hψ_cd.fderiv_right (by norm_num)
  have hfd_d : HasDerivAt (fun t => fderiv ℝ Lψ (zt t, y))
      (fderiv ℝ (fderiv ℝ Lψ) (z, y) (h, 0)) 0 :=
    (hfd_cd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hline
  set A' : E3 →L[ℝ] E3 := (fderiv ℝ (fderiv ℝ Lψ) (z, y) (h, 0)).comp (ContinuousLinearMap.inr ℝ E3 E3)
  have hA_deriv : HasDerivAt At A' 0 := by
    have h1 := hfd_d.clm_comp (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.inr ℝ E3 E3))
    have h2 : HasDerivAt (fun t => (fderiv ℝ Lψ (zt t, y)).comp (ContinuousLinearMap.inr ℝ E3 E3))
        A' 0 := by simpa [A'] using h1
    exact h2.congr_of_eventuallyEq hAt_eq
  have hA'_norm : ‖A'‖ ≤ pkg.M₂ * ‖h‖ := by
    have h2 := (pkg.hball c hη_pkg z y (by linarith) hyz_ψ.le).2.1
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := pkg.hM₂; positivity) fun v => ?_
    have hit : A' v = iteratedFDeriv ℝ 2 Lψ (z, y) ![(h, (0 : E3)), ((0 : E3), v)] := by
      simp [A', iteratedFDeriv_two_apply]
    rw [hit]
    calc ‖iteratedFDeriv ℝ 2 Lψ (z, y) ![(h, (0 : E3)), ((0 : E3), v)]‖
        ≤ ‖iteratedFDeriv ℝ 2 Lψ (z, y)‖ *
            ∏ a : Fin 2, ‖(![(h, (0 : E3)), ((0 : E3), v)] : Fin 2 → E3 × E3) a‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ pkg.M₂ * (‖h‖ * ‖v‖) := by
          simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _),
            max_eq_right (norm_nonneg _)]
          gcongr
      _ = pkg.M₂ * ‖h‖ * ‖v‖ := by ring
  -- Bounds on `A 0 - id`, `‖A 0‖ ≤ 5/4 ≤ 3/2`, `‖B 0‖ ≤ 4/3 ≤ 2`, `‖B 0 - id‖ ≤ 2 M₂ ‖y - z‖`!
  have hA0_sub : ‖At 0 - ContinuousLinearMap.id ℝ E3‖ ≤ pkg.M₂ * ‖y - z‖ := by
    have hdiag_A : fderiv ℝ (psiAt pkg c z) z = ContinuousLinearMap.id ℝ E3 := by
      have hcd_z := (pkg.hball c hη_pkg z z (by linarith) (by simp [pkg.hρψ.le])).1
      have hinr : HasFDerivAt (fun y' : E3 => (z, y')) (ContinuousLinearMap.inr ℝ E3 E3) z :=
        (hasFDerivAt_const z z).prodMk (hasFDerivAt_id z)
      have hcomp := (hcd_z.differentiableAt (by norm_num)).hasFDerivAt.comp z hinr
      rw [hcomp.fderiv]
      ext v
      exact (pkg.hdiag c hη_pkg z (by linarith)).2.1 v
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (fun u : ℝ => (fderiv ℝ Lψ (z, z + u • (y - z))).comp
          (ContinuousLinearMap.inr ℝ E3 E3)) t ∧
        ‖deriv (fun u : ℝ => (fderiv ℝ Lψ (z, z + u • (y - z))).comp
          (ContinuousLinearMap.inr ℝ E3 E3)) t‖ ≤ pkg.M₂ * ‖y - z‖ := by
      intro t ht
      have hdist : ‖(z + t • (y - z)) - z‖ ≤ pkg.ρψ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hyz_ψ.le
      have hbt := pkg.hball c hη_pkg z (z + t • (y - z)) (by linarith) hdist
      have hγ : HasDerivAt (fun u : ℝ => (z, z + u • (y - z))) ((0 : E3), y - z) t :=
        (hasDerivAt_const t z).prodMk (by simpa using ((hasDerivAt_id t).smul_const (y - z)).const_add z)
      have h1 : HasDerivAt (fun u : ℝ => fderiv ℝ Lψ (z, z + u • (y - z)))
          (fderiv ℝ (fderiv ℝ Lψ) (z, z + t • (y - z)) ((0 : E3), y - z)) t :=
        ((hbt.1.fderiv_right (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hγ
      have h2 : HasDerivAt (fun u : ℝ => (fderiv ℝ Lψ (z, z + u • (y - z))).comp
            (ContinuousLinearMap.inr ℝ E3 E3))
          ((fderiv ℝ (fderiv ℝ Lψ) (z, z + t • (y - z)) ((0 : E3), y - z)).comp
            (ContinuousLinearMap.inr ℝ E3 E3)) t := by
        simpa using h1.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inr ℝ E3 E3))
      refine ⟨h2.differentiableAt, ?_⟩
      rw [h2.deriv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by have := pkg.hM₂; positivity) fun v => ?_
      have hit : ((fderiv ℝ (fderiv ℝ Lψ) (z, z + t • (y - z)) ((0 : E3), y - z)).comp
          (ContinuousLinearMap.inr ℝ E3 E3)) v =
          iteratedFDeriv ℝ 2 Lψ (z, z + t • (y - z)) ![((0 : E3), y - z), ((0 : E3), v)] := by
        simp [iteratedFDeriv_two_apply]
      rw [hit]
      calc ‖iteratedFDeriv ℝ 2 Lψ (z, z + t • (y - z)) ![((0 : E3), y - z), ((0 : E3), v)]‖
          ≤ ‖iteratedFDeriv ℝ 2 Lψ (z, z + t • (y - z))‖ *
              ∏ a : Fin 2, ‖(![((0 : E3), y - z), ((0 : E3), v)] : Fin 2 → E3 × E3) a‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ pkg.M₂ * (‖y - z‖ * ‖v‖) := by
            simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
            have := hbt.2.1; gcongr
        _ = pkg.M₂ * ‖y - z‖ * ‖v‖ := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hseg t ht).1) (fun t ht => (hseg t ht).2)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have h0_eq : (fderiv ℝ Lψ (z, z)).comp (ContinuousLinearMap.inr ℝ E3 E3) =
        ContinuousLinearMap.id ℝ E3 := by
      have hcd_z := (pkg.hball c hη_pkg z z (by linarith) (by simp [pkg.hρψ.le])).1
      have hinr : HasFDerivAt (fun y' : E3 => (z, y')) (ContinuousLinearMap.inr ℝ E3 E3) z :=
        (hasFDerivAt_const z z).prodMk (hasFDerivAt_id z)
      rw [← ((hcd_z.differentiableAt (by norm_num)).hasFDerivAt.comp z hinr).fderiv]
      exact hdiag_A
    have h1_eq : (fderiv ℝ Lψ (z, y)).comp (ContinuousLinearMap.inr ℝ E3 E3) = At 0 :=
      (hAt_eq.self_of_nhds).symm
    simpa [h0_eq, h1_eq] using hmvt
  have hA0_norm : ‖At 0‖ ≤ 3 / 2 := by
    have h1 := norm_add_le (At 0 - ContinuousLinearMap.id ℝ E3) (ContinuousLinearMap.id ℝ E3)
    rw [sub_add_cancel] at h1
    have hid : ‖ContinuousLinearMap.id ℝ E3‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith
  obtain ⟨hBA0, hAB0⟩ := fderiv_expAt_comp_fderiv_psiAt pkg hη_pkg (by linarith) hyz_ψ.le
  have hB0_norm : ‖Bt 0‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have hv_eq : v = At 0 (Bt 0 v) := by
      have := ContinuousLinearMap.ext_iff.1 hAB0 v; simpa [At, Bt, z] using this.symm
    have hdiff : ‖At 0 (Bt 0 v) - Bt 0 v‖ ≤ (1 / 4 : ℝ) * ‖Bt 0 v‖ := by
      have h1 : At 0 (Bt 0 v) - Bt 0 v = (At 0 - ContinuousLinearMap.id ℝ E3) (Bt 0 v) := by simp
      rw [h1]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hA0_sub.trans hyz_M2) (norm_nonneg _))
    have htri := norm_sub_norm_le (Bt 0 v) (At 0 (Bt 0 v))
    rw [norm_sub_rev] at htri
    rw [← hv_eq] at htri
    linarith
  have hB0_sub : ‖Bt 0 - ContinuousLinearMap.id ℝ E3‖ ≤ 2 * pkg.M₂ * ‖y - z‖ := by
    have heq : Bt 0 - ContinuousLinearMap.id ℝ E3 =
        -(Bt 0).comp (At 0 - ContinuousLinearMap.id ℝ E3) := by
      ext v
      have h1 := ContinuousLinearMap.ext_iff.1 hBA0 v
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub]
      change Bt 0 v - v = -(Bt 0 (At 0 v) - Bt 0 v)
      have : Bt 0 (At 0 v) = v := by simpa [At, Bt, z] using h1
      rw [this]; abel
    rw [heq, norm_neg]
    calc ‖(Bt 0).comp (At 0 - ContinuousLinearMap.id ℝ E3)‖
        ≤ ‖Bt 0‖ * ‖At 0 - ContinuousLinearMap.id ℝ E3‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * (pkg.M₂ * ‖y - z‖) := mul_le_mul hB0_norm hA0_sub (norm_nonneg _) (by norm_num)
      _ = 2 * pkg.M₂ * ‖y - z‖ := by ring
  -- Step 2: `det (At t)` bound & derivative via `Matrix.det_fin_three`!
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let Mt : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t => LinearMap.toMatrix e e (At t).toLinearMap
  have hMt_ent : ∀ a b : Fin 3,
      HasDerivAt (fun t => Mt t a b) ((A' (e b)) a) 0 ∧
      |Mt 0 a b| ≤ 3 / 2 ∧ |(A' (e b)) a| ≤ pkg.M₂ * ‖h‖ := by
    intro a b
    have hproj : HasDerivAt (fun t => (At t (e b)) a) ((A' (e b)) a) 0 :=
      (EuclideanSpace.proj a).hasFDerivAt.comp_hasDerivAt 0
        (hA_deriv.clm_apply (hasDerivAt_const (0 : ℝ) (e b)))
    have hfun : (fun t => Mt t a b) = fun t => (At t (e b)) a := by
      ext t; simp [Mt, e, LinearMap.toMatrix_apply]
    rw [hfun]
    have heb : ‖e b‖ = 1 := by simp [e, EuclideanSpace.basisFun_apply]
    refine ⟨hproj, ?_, ?_⟩
    · calc |(At 0 (e b)) a| ≤ ‖At 0 (e b)‖ := BoxModelOwnBend3D.abs_apply_le _ a
        _ ≤ ‖At 0‖ * ‖e b‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 3 / 2 := by rw [heb, mul_one]; exact hA0_norm
    · calc |(A' (e b)) a| ≤ ‖A' (e b)‖ := BoxModelOwnBend3D.abs_apply_le _ a
        _ ≤ ‖A'‖ * ‖e b‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ pkg.M₂ * ‖h‖ := by rw [heb, mul_one]; exact hA'_norm
  have hdet_eq : ∀ t, (At t).toLinearMap.det = (Mt t).det := fun t => (LinearMap.det_toMatrix e _).symm
  have hdet0_le : |(At 0).toLinearMap.det| ≤ 4 := by
    -- Actually `6 * (3/2)^3 = 81/4`... wait: `|(At 0).det| ≤ (‖At 0‖)^3 ≤ (5/4)^3 < 2 ≤ 4`!
    -- Even simpler: `|Mt 0 a b| ≤ 5/4` for `a = b`, `≤ 1/4` for `a ≠ b`!
    have hdiag : ∀ a : Fin 3, |Mt 0 a a| ≤ 5 / 4 := fun a => by
      have h1 : Mt 0 a a - 1 = ((At 0 - ContinuousLinearMap.id ℝ E3) (e a)) a := by
        simp [Mt, e, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      have h2 : |Mt 0 a a - 1| ≤ 1 / 4 := by
        rw [h1]
        have heb : ‖e a‖ = 1 := by simp [e, EuclideanSpace.basisFun_apply]
        calc _ ≤ ‖(At 0 - ContinuousLinearMap.id ℝ E3) (e a)‖ := BoxModelOwnBend3D.abs_apply_le _ a
          _ ≤ ‖At 0 - ContinuousLinearMap.id ℝ E3‖ * ‖e a‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 / 4 := by rw [heb, mul_one]; exact hA0_sub.trans hyz_M2
      have := abs_sub_abs_le_abs_sub (Mt 0 a a) 1; rw [abs_one] at this; linarith
    have hoff : ∀ a b : Fin 3, a ≠ b → |Mt 0 a b| ≤ 1 / 4 := fun a b hab => by
      have h1 : Mt 0 a b = ((At 0 - ContinuousLinearMap.id ℝ E3) (e b)) a := by
        simp [Mt, e, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
          EuclideanSpace.single_apply, hab]
      rw [h1]
      have heb : ‖e b‖ = 1 := by simp [e, EuclideanSpace.basisFun_apply]
      calc _ ≤ ‖(At 0 - ContinuousLinearMap.id ℝ E3) (e b)‖ := BoxModelOwnBend3D.abs_apply_le _ a
        _ ≤ ‖At 0 - ContinuousLinearMap.id ℝ E3‖ * ‖e b‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 / 4 := by rw [heb, mul_one]; exact hA0_sub.trans hyz_M2
    rw [hdet_eq, Matrix.det_fin_three]
    have d0 := hdiag 0; have d1 := hdiag 1; have d2 := hdiag 2
    have o01 := hoff 0 1 (by decide); have o02 := hoff 0 2 (by decide)
    have o10 := hoff 1 0 (by decide); have o12 := hoff 1 2 (by decide)
    have o20 := hoff 2 0 (by decide); have o21 := hoff 2 1 (by decide)
    have htr := abs_sub (Mt 0 0 0 * Mt 0 1 1 * Mt 0 2 2 - Mt 0 0 0 * Mt 0 1 2 * Mt 0 2 1 -
      Mt 0 0 1 * Mt 0 1 0 * Mt 0 2 2 + Mt 0 0 1 * Mt 0 1 2 * Mt 0 2 0 +
      Mt 0 0 2 * Mt 0 1 0 * Mt 0 2 1) (Mt 0 0 2 * Mt 0 1 1 * Mt 0 2 0)
    have hprod3 : ∀ x y z bx by_ bz : ℝ, |x| ≤ bx → |y| ≤ by_ → |z| ≤ bz →
        0 ≤ bx → 0 ≤ by_ → 0 ≤ bz → |x * y * z| ≤ bx * by_ * bz := fun x y z bx by_ bz hx hy hz hbx hby hbz => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) hbx) hz (abs_nonneg _) (mul_nonneg hbx hby)
    have p1 := hprod3 _ _ _ _ _ _ d0 d1 d2 (by norm_num) (by norm_num) (by norm_num)
    have p2 := hprod3 _ _ _ _ _ _ d0 o12 o21 (by norm_num) (by norm_num) (by norm_num)
    have p3 := hprod3 _ _ _ _ _ _ o01 o10 d2 (by norm_num) (by norm_num) (by norm_num)
    have p4 := hprod3 _ _ _ _ _ _ o01 o12 o20 (by norm_num) (by norm_num) (by norm_num)
    have p5 := hprod3 _ _ _ _ _ _ o02 o10 o21 (by norm_num) (by norm_num) (by norm_num)
    have p6 := hprod3 _ _ _ _ _ _ o02 d1 o20 (by norm_num) (by norm_num) (by norm_num)
    have t1 := abs_add_le (Mt 0 0 0 * Mt 0 1 1 * Mt 0 2 2 - Mt 0 0 0 * Mt 0 1 2 * Mt 0 2 1 -
      Mt 0 0 1 * Mt 0 1 0 * Mt 0 2 2 + Mt 0 0 1 * Mt 0 1 2 * Mt 0 2 0) (Mt 0 0 2 * Mt 0 1 0 * Mt 0 2 1)
    have t2 := abs_add_le (Mt 0 0 0 * Mt 0 1 1 * Mt 0 2 2 - Mt 0 0 0 * Mt 0 1 2 * Mt 0 2 1 -
      Mt 0 0 1 * Mt 0 1 0 * Mt 0 2 2) (Mt 0 0 1 * Mt 0 1 2 * Mt 0 2 0)
    have t3 := abs_sub (Mt 0 0 0 * Mt 0 1 1 * Mt 0 2 2 - Mt 0 0 0 * Mt 0 1 2 * Mt 0 2 1)
      (Mt 0 0 1 * Mt 0 1 0 * Mt 0 2 2)
    have t4 := abs_sub (Mt 0 0 0 * Mt 0 1 1 * Mt 0 2 2) (Mt 0 0 0 * Mt 0 1 2 * Mt 0 2 1)
    linarith
  have hdet_deriv : ∃ ddet : ℝ, HasDerivAt (fun t => (At t).toLinearMap.det) ddet 0 ∧
      |ddet| ≤ C_det := by
    have htri3 : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : Fin 3),
        ∃ d : ℝ, HasDerivAt (fun t => Mt t a₁ b₁ * Mt t a₂ b₂ * Mt t a₃ b₃) d 0 ∧
          |d| ≤ (27 / 4 : ℝ) * (pkg.M₂ * ‖h‖) := by
      intro a₁ b₁ a₂ b₂ a₃ b₃
      obtain ⟨hd1, hb1, h1'⟩ := hMt_ent a₁ b₁
      obtain ⟨hd2, hb2, h2'⟩ := hMt_ent a₂ b₂
      obtain ⟨hd3, hb3, h3'⟩ := hMt_ent a₃ b₃
      refine ⟨_, (hd1.mul hd2).mul hd3, ?_⟩
      have hM : 0 ≤ pkg.M₂ * ‖h‖ := by have := pkg.hM₂; positivity
      have t1 := abs_add_le (((A' (e b₁)) a₁ * Mt 0 a₂ b₂ + Mt 0 a₁ b₁ * (A' (e b₂)) a₂) * Mt 0 a₃ b₃)
        (Mt 0 a₁ b₁ * Mt 0 a₂ b₂ * (A' (e b₃)) a₃)
      have t2 := abs_add_le ((A' (e b₁)) a₁ * Mt 0 a₂ b₂) (Mt 0 a₁ b₁ * (A' (e b₂)) a₂)
      rw [abs_mul, abs_mul, abs_mul] at t1; rw [abs_mul, abs_mul] at t2
      have b12 : |(A' (e b₁)) a₁| * |Mt 0 a₂ b₂| ≤ (pkg.M₂ * ‖h‖) * (3 / 2) :=
        mul_le_mul h1' hb2 (abs_nonneg _) hM
      have b21 : |Mt 0 a₁ b₁| * |(A' (e b₂)) a₂| ≤ (3 / 2) * (pkg.M₂ * ‖h‖) :=
        mul_le_mul hb1 h2' (abs_nonneg _) (by norm_num)
      have b3 : |Mt 0 a₁ b₁| * |Mt 0 a₂ b₂| * |(A' (e b₃)) a₃| ≤ (3 / 2) * (3 / 2) * (pkg.M₂ * ‖h‖) :=
        mul_le_mul (mul_le_mul hb1 hb2 (abs_nonneg _) (by norm_num)) h3' (abs_nonneg _) (by norm_num)
      have b123 : (|(A' (e b₁)) a₁ * Mt 0 a₂ b₂ + Mt 0 a₁ b₁ * (A' (e b₂)) a₂|) * |Mt 0 a₃ b₃| ≤
          (3 * (pkg.M₂ * ‖h‖)) * (3 / 2) :=
        mul_le_mul (by linarith) hb3 (abs_nonneg _) (by positivity)
      linarith
    obtain ⟨d1, hd1, hb1⟩ := htri3 0 0 1 1 2 2
    obtain ⟨d2, hd2, hb2⟩ := htri3 0 0 1 2 2 1
    obtain ⟨d3, hd3, hb3⟩ := htri3 0 1 1 0 2 2
    obtain ⟨d4, hd4, hb4⟩ := htri3 0 1 1 2 2 0
    obtain ⟨d5, hd5, hb5⟩ := htri3 0 2 1 0 2 1
    obtain ⟨d6, hd6, hb6⟩ := htri3 0 2 1 1 2 0
    have hfun : (fun t => (At t).toLinearMap.det) = fun t =>
        Mt t 0 0 * Mt t 1 1 * Mt t 2 2 - Mt t 0 0 * Mt t 1 2 * Mt t 2 1 -
        Mt t 0 1 * Mt t 1 0 * Mt t 2 2 + Mt t 0 1 * Mt t 1 2 * Mt t 2 0 +
        Mt t 0 2 * Mt t 1 0 * Mt t 2 1 - Mt t 0 2 * Mt t 1 1 * Mt t 2 0 := by
      ext t; rw [hdet_eq, Matrix.det_fin_three]
    rw [hfun]
    refine ⟨_, ((((hd1.sub hd2).sub hd3).add hd4).add hd5).sub hd6, ?_⟩
    have t1 := abs_sub (d1 - d2 - d3 + d4 + d5) d6
    have t2 := abs_add_le (d1 - d2 - d3 + d4) d5
    have t3 := abs_add_le (d1 - d2 - d3) d4
    have t4 := abs_sub (d1 - d2) d3
    have t5 := abs_sub d1 d2
    have hM : 0 ≤ pkg.M₂ := pkg.hM₂
    have hkr : 0 < K.rlo := K.rlo_pos
    have hMh : pkg.M₂ * ‖h‖ ≤ 2 * pkg.M₂ * (1 + 1 / K.rlo) := by
      calc pkg.M₂ * ‖h‖ ≤ pkg.M₂ * (2 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z) :=
            mul_le_mul_of_nonneg_left hh_norm hM
        _ ≤ pkg.M₂ * (2 * (1 + 1 / K.rlo) * 1) := by gcongr
        _ = 2 * pkg.M₂ * (1 + 1 / K.rlo) := by ring
    dsimp only [C_det]; linarith
  -- Step 3: `HasDerivAt Bt B' 0` via `hasDerivAt_clm_inv_zero`, with `‖B'‖ ≤ 4 * pkg.M₂ * ‖h‖`!
  have hB_inv_ev : (∀ᶠ t in 𝓝 (0 : ℝ), (Bt t).comp (At t) = ContinuousLinearMap.id ℝ E3) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), (At t).comp (Bt t) = ContinuousLinearMap.id ℝ E3) := by
    have hzt_c : Continuous zt := by
      have : zt = fun t => z + t • h := funext hzt_eq; rw [this]; fun_prop
    have hopen : IsOpen {t : ℝ | ‖zt t‖ < 1 ∧ ‖y - zt t‖ < pkg.ρψ} :=
      (isOpen_lt hzt_c.norm continuous_const).inter
        (isOpen_lt (continuous_const.sub hzt_c).norm continuous_const)
    have hmem : (0 : ℝ) ∈ {t : ℝ | ‖zt t‖ < 1 ∧ ‖y - zt t‖ < pkg.ρψ} := ⟨by linarith, hyz_ψ⟩
    refine ⟨?_, ?_⟩
    · filter_upwards [hopen.mem_nhds hmem] with t ⟨ht1, ht2⟩
      exact (fderiv_expAt_comp_fderiv_psiAt pkg hη_pkg ht1.le ht2.le).1
    · filter_upwards [hopen.mem_nhds hmem] with t ⟨ht1, ht2⟩
      exact (fderiv_expAt_comp_fderiv_psiAt pkg hη_pkg ht1.le ht2.le).2
  have hdet0_ne : (At 0).toLinearMap.det ≠ 0 := by
    rcases kernelTrue_eq_two_posSheet D hDR pkg hηD hz_mem hy 0 0 (F := F) with
      ⟨hbad, _⟩ | ⟨_, _, hpos, _, _, _⟩
    · rcases hbad with hs0 | hl
      · exact (hs_pos.ne' hs0).elim
      · exact (not_lt.2 hl hl_lt).elim
    · exact hpos.ne'
  set B' : E3 →L[ℝ] E3 := -((Bt 0).comp (A'.comp (Bt 0)))
  have hB_deriv : HasDerivAt Bt B' 0 :=
    hasDerivAt_clm_inv_zero hA_deriv hB_inv_ev.1 hB_inv_ev.2 hdet0_ne
  have hB'_norm : ‖B'‖ ≤ 4 * pkg.M₂ * ‖h‖ := by
    dsimp only [B']; rw [norm_neg]
    calc ‖(Bt 0).comp (A'.comp (Bt 0))‖
        ≤ ‖Bt 0‖ * ‖A'.comp (Bt 0)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Bt 0‖ * (‖A'‖ * ‖Bt 0‖) := mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ 2 * ((pkg.M₂ * ‖h‖) * 2) := by
            have := pkg.hM₂
            exact mul_le_mul hB0_norm (mul_le_mul hA'_norm hB0_norm (norm_nonneg _) (by positivity))
              (by positivity) (by norm_num)
      _ = 4 * pkg.M₂ * ‖h‖ := by ring
  -- Step 4: `W t := (st t)⁻¹ • psiAt (zt t) y` derivative & `vArrt` derivative (`x`-independent!)
  obtain ⟨dv, ds, _, _, _, _, _, _, _, _, _, _, hst_d, hds_bd, _⟩ :=
    far_geom_derivs D hDR pkg hR hη hF j hZ hy k hs_ge hl_lt
  have hψ_deriv : HasDerivAt (fun t => psiAt pkg c (zt t) y) (fderiv ℝ Lψ (z, y) (h, 0)) 0 :=
    (hψ_cd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hline
  set dψ : E3 := fderiv ℝ Lψ (z, y) (h, 0)
  have hdψ_norm : ‖dψ‖ ≤ (1 + pkg.M₂) * ‖h‖ := by
    have hdiag_eq : fderiv ℝ Lψ (z, z) (h, 0) = -h :=
      fderiv_launchPsi_diag_fst pkg hη_pkg (by linarith) h
    have hseg_d : ∀ t ∈ Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (fun u : ℝ => fderiv ℝ Lψ (z, z + u • (y - z)) (h, 0)) t ∧
        ‖deriv (fun u : ℝ => fderiv ℝ Lψ (z, z + u • (y - z)) (h, 0)) t‖ ≤ pkg.M₂ * ‖y - z‖ * ‖h‖ := by
      intro t ht
      have hdist : ‖(z + t • (y - z)) - z‖ ≤ pkg.ρψ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hyz_ψ.le
      have hbt := pkg.hball c hη_pkg z (z + t • (y - z)) (by linarith) hdist
      have hγ : HasDerivAt (fun u : ℝ => (z, z + u • (y - z))) ((0 : E3), y - z) t :=
        (hasDerivAt_const t z).prodMk (by simpa using ((hasDerivAt_id t).smul_const (y - z)).const_add z)
      have h1 : HasDerivAt (fun u : ℝ => fderiv ℝ Lψ (z, z + u • (y - z)) (h, 0))
          (fderiv ℝ (fderiv ℝ Lψ) (z, z + t • (y - z)) ((0 : E3), y - z) (h, 0)) t :=
        (((hbt.1.fderiv_right (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
          t hγ).clm_apply (hasDerivAt_const t (h, (0 : E3)))
      refine ⟨h1.differentiableAt, ?_⟩
      rw [h1.deriv]
      have hit : fderiv ℝ (fderiv ℝ Lψ) (z, z + t • (y - z)) ((0 : E3), y - z) (h, 0) =
          iteratedFDeriv ℝ 2 Lψ (z, z + t • (y - z)) ![((0 : E3), y - z), (h, (0 : E3))] := by
        rw [iteratedFDeriv_two_apply]; rfl
      rw [hit]
      calc ‖iteratedFDeriv ℝ 2 Lψ (z, z + t • (y - z)) ![((0 : E3), y - z), (h, (0 : E3))]‖
          ≤ ‖iteratedFDeriv ℝ 2 Lψ (z, z + t • (y - z))‖ *
              ∏ a : Fin 2, ‖(![((0 : E3), y - z), (h, (0 : E3))] : Fin 2 → E3 × E3) a‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ pkg.M₂ * (‖y - z‖ * ‖h‖) := by
            simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _),
              max_eq_left (norm_nonneg _)]
            have := hbt.2.1; gcongr
        _ = pkg.M₂ * ‖y - z‖ * ‖h‖ := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hseg_d t ht).1) (fun t ht => (hseg_d t ht).2)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hmvt' : ‖dψ - (-h)‖ ≤ pkg.M₂ * ‖y - z‖ * ‖h‖ := by
      simpa [dψ, hdiag_eq] using hmvt
    have hyz1 : ‖y - z‖ ≤ 1 :=
      hyz_lt.le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (by norm_num))
    have htr := norm_add_le (dψ - (-h)) (-h)
    rw [sub_add_cancel, norm_neg] at htr
    have : pkg.M₂ * ‖y - z‖ * ‖h‖ ≤ pkg.M₂ * 1 * ‖h‖ := by have := pkg.hM₂; gcongr
    linarith
  have hdψ0_bd : |dψ 0| ≤ C_dv * (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * (1 + st 0 ^ 2) := by
    -- Reuse `dψ 0 = dv 0 * scale z 0 + vt 0 0 * dda`, or directly bound `|dψ 0|` from `|h 0|` + `M₂ ‖y-z‖ ‖h‖`!
    have hh0_le : |h 0| ≤ 8 * (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) := by
      have hh0p : |h 0| ≤ xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p := by
        dsimp only [h, WeakDerivToFourierH1_3D.ej]
        simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply]
        by_cases hk0 : (0 : Fin 3) = k
        · subst hk0
          simp [scale, abs_of_pos (by positivity : 0 < xc c.rr c.d c.η p ^ 2 / ρc c.rr c.d c.η p)]
        · simp [hk0]; positivity
      have h1 : ρc c.rr c.d c.η z ≤ 2 * ρc c.rr c.d c.η p := heq_box.2.2.2.1
      have h2 : xc c.rr c.d c.η p ≤ 2 * xc c.rr c.d c.η z := by linarith [heq_box.1]
      have h3 : xc c.rr c.d c.η p ^ 2 ≤ 4 * xc c.rr c.d c.η z ^ 2 := by nlinarith
      calc |h 0| ≤ (4 * xc c.rr c.d c.η z ^ 2) / (ρc c.rr c.d c.η z / 2) :=
            hh0p.trans (div_le_div₀ (by positivity) h3 (by positivity) (by linarith))
        _ = 8 * (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) := by ring
    have hmvt0 : |dψ 0 - (-h 0)| ≤ pkg.M₂ * ‖y - z‖ * ‖h‖ := by
      have hdiag_eq : fderiv ℝ Lψ (z, z) (h, 0) = -h :=
        fderiv_launchPsi_diag_fst pkg hη_pkg (by linarith) h
      have hseg_d : ∀ t ∈ Icc (0 : ℝ) 1,
          DifferentiableAt ℝ (fun u : ℝ => fderiv ℝ Lψ (z, z + u • (y - z)) (h, 0)) t ∧
          ‖deriv (fun u : ℝ => fderiv ℝ Lψ (z, z + u • (y - z)) (h, 0)) t‖ ≤ pkg.M₂ * ‖y - z‖ * ‖h‖ := by
        intro t ht
        have hdist : ‖(z + t • (y - z)) - z‖ ≤ pkg.ρψ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hyz_ψ.le
        have hbt := pkg.hball c hη_pkg z (z + t • (y - z)) (by linarith) hdist
        have hγ : HasDerivAt (fun u : ℝ => (z, z + u • (y - z))) ((0 : E3), y - z) t :=
          (hasDerivAt_const t z).prodMk
            (by simpa using ((hasDerivAt_id t).smul_const (y - z)).const_add z)
        have h1 : HasDerivAt (fun u : ℝ => fderiv ℝ Lψ (z, z + u • (y - z)) (h, 0))
            (fderiv ℝ (fderiv ℝ Lψ) (z, z + t • (y - z)) ((0 : E3), y - z) (h, 0)) t :=
          (((hbt.1.fderiv_right (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
            t hγ).clm_apply (hasDerivAt_const t (h, (0 : E3)))
        refine ⟨h1.differentiableAt, ?_⟩
        rw [h1.deriv]
        have hit : fderiv ℝ (fderiv ℝ Lψ) (z, z + t • (y - z)) ((0 : E3), y - z) (h, 0) =
            iteratedFDeriv ℝ 2 Lψ (z, z + t • (y - z)) ![((0 : E3), y - z), (h, (0 : E3))] := by
          rw [iteratedFDeriv_two_apply]; rfl
        rw [hit]
        calc ‖iteratedFDeriv ℝ 2 Lψ (z, z + t • (y - z)) ![((0 : E3), y - z), (h, (0 : E3))]‖
            ≤ ‖iteratedFDeriv ℝ 2 Lψ (z, z + t • (y - z))‖ *
                ∏ a : Fin 2, ‖(![((0 : E3), y - z), (h, (0 : E3))] : Fin 2 → E3 × E3) a‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ ≤ pkg.M₂ * (‖y - z‖ * ‖h‖) := by
              simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.head_cons, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _),
                max_eq_left (norm_nonneg _)]
              have := hbt.2.1; gcongr
          _ = pkg.M₂ * ‖y - z‖ * ‖h‖ := by ring
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t ht => (hseg_d t ht).1) (fun t ht => (hseg_d t ht).2)
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      have h0 : ‖dψ - (-h)‖ ≤ pkg.M₂ * ‖y - z‖ * ‖h‖ := by simpa [dψ, hdiag_eq] using hmvt
      have ha := BoxModelOwnBend3D.abs_apply_le (dψ - (-h)) 0
      simpa using ha.trans h0
    have htri := abs_add_le (dψ 0 - (-h 0)) (-h 0)
    rw [sub_add_cancel, abs_neg] at htri
    have hst2 : st 0 + st 0 ^ 2 ≤ 2 * (1 + st 0 ^ 2) := by nlinarith [sq_nonneg (st 0 - 1)]
    have hkr := K.rlo_pos; have hM₂ := pkg.hM₂; have hM₃ := pkg.hM₃; have hρh := rhoHi_pos K
    have hmvt_bd : pkg.M₂ * ‖y - z‖ * ‖h‖ ≤
        16 * pkg.M₂ * rhoHi K * (1 + 1 / K.rlo) * (1 + st 0 ^ 2) *
          (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) := by
      have hprod : ‖y - z‖ * ‖h‖ ≤ 8 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z ^ 2 * (1 + st 0 ^ 2) := by
        calc ‖y - z‖ * ‖h‖
            ≤ (2 * xc c.rr c.d c.η z * (st 0 + st 0 ^ 2)) *
                (2 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z) :=
              mul_le_mul hyz_ray hh_norm (norm_nonneg _) (by positivity)
          _ = 4 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z ^ 2 * (st 0 + st 0 ^ 2) := by ring
          _ ≤ 4 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z ^ 2 * (2 * (1 + st 0 ^ 2)) := by gcongr
          _ = 8 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z ^ 2 * (1 + st 0 ^ 2) := by ring
      calc pkg.M₂ * ‖y - z‖ * ‖h‖ = pkg.M₂ * (‖y - z‖ * ‖h‖) := by ring
        _ ≤ pkg.M₂ * (8 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z ^ 2 * (1 + st 0 ^ 2)) :=
            mul_le_mul_of_nonneg_left hprod hM₂
        _ = 8 * pkg.M₂ * ρc c.rr c.d c.η z * (1 + 1 / K.rlo) * (1 + st 0 ^ 2) *
              (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) := by
            field_simp [hρz_pos.ne']; ring
        _ ≤ 16 * pkg.M₂ * rhoHi K * (1 + 1 / K.rlo) * (1 + st 0 ^ 2) *
              (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) := by
            have : 8 * pkg.M₂ * ρc c.rr c.d c.η z ≤ 16 * pkg.M₂ * rhoHi K := by nlinarith
            gcongr
    have h1_le_Cz : 1 + 1 / K.rlo ≤ 4 + C_z0 := by dsimp only [C_z0]; nlinarith
    have hC_ge : 8 + 16 * pkg.M₂ * rhoHi K * (1 + 1 / K.rlo) ≤ C_dv := by
      dsimp only [C_dv]
      have : pkg.M₂ * rhoHi K * (1 + 1 / K.rlo) ≤ pkg.M₂ * rhoHi K * (4 + C_z0) := by gcongr
      have : 0 ≤ 16 * (1 + pkg.M₂) * (1 + 1 / K.rlo) := by positivity
      linarith
    have hscale_pos : 0 < xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z := by positivity
    nlinarith [sq_nonneg (st 0)]
  set Wt : ℝ → E3 := fun t => (st t)⁻¹ • psiAt pkg c (zt t) y
  set W' : E3 := (-(ds / st 0 ^ 2)) • psiAt pkg c z y + (st 0)⁻¹ • dψ
  have hW_deriv : HasDerivAt Wt W' 0 := by
    have hinv : HasDerivAt (fun t => (st t)⁻¹) (-(ds / st 0 ^ 2)) 0 := by
      simpa [neg_div] using hst_d.inv hs_pos.ne'
    exact hinv.smul hψ_deriv
  have hCdv_nn : 0 ≤ C_dv := by
    have := K.rlo_pos; have := pkg.hM₂; have := pkg.hM₃; have := rhoHi_pos K; positivity
  have hW'_norm : ‖W'‖ ≤ C_W * xc c.rr c.d c.η z * (1 + st 0 ^ 2) := by
    have ht1 : ‖(-(ds / st 0 ^ 2)) • psiAt pkg c z y‖ ≤
        (5 * C_dv / 2 / s_min) * xc c.rr c.d c.η z * (1 + st 0 ^ 2) := by
      have heq : (-(ds / st 0 ^ 2)) • psiAt pkg c z y = (-(ds / st 0)) • ((st 0)⁻¹ • psiAt pkg c z y) := by
        rw [smul_smul]; congr 1; field_simp [hs_pos.ne']
      rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos hs_pos]
      have h1 : |ds| / st 0 ≤ (2 * C_dv / s_min) * (1 + st 0 ^ 2) := by
        calc |ds| / st 0 ≤ (2 * C_dv * (1 + st 0 ^ 2)) / s_min :=
              div_le_div₀ (by positivity) hds_bd hs_min_pos hs_ge
          _ = (2 * C_dv / s_min) * (1 + st 0 ^ 2) := by ring
      calc |ds| / st 0 * ‖(st 0)⁻¹ • psiAt pkg c z y‖
          ≤ ((2 * C_dv / s_min) * (1 + st 0 ^ 2)) * ((5 / 4 : ℝ) * xc c.rr c.d c.η z) :=
            mul_le_mul h1 hW0_norm (norm_nonneg _) (by positivity)
        _ = (5 * C_dv / 2 / s_min) * xc c.rr c.d c.η z * (1 + st 0 ^ 2) := by ring
    have ht2 : ‖(st 0)⁻¹ • dψ‖ ≤
        (2 * (1 + pkg.M₂) * (1 + 1 / K.rlo) / s_min) * xc c.rr c.d c.η z * (1 + st 0 ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs_pos]
      have hinv : (st 0)⁻¹ ≤ s_min⁻¹ := inv_anti₀ hs_min_pos hs_ge
      have h1 : ‖dψ‖ ≤ 2 * (1 + pkg.M₂) * (1 + 1 / K.rlo) * xc c.rr c.d c.η z :=
        hdψ_norm.trans (by
          have := pkg.hM₂; have := K.rlo_pos
          calc (1 + pkg.M₂) * ‖h‖ ≤ (1 + pkg.M₂) * (2 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z) :=
                mul_le_mul_of_nonneg_left hh_norm (by positivity)
            _ = _ := by ring)
      calc (st 0)⁻¹ * ‖dψ‖ ≤ s_min⁻¹ * (2 * (1 + pkg.M₂) * (1 + 1 / K.rlo) * xc c.rr c.d c.η z) :=
            mul_le_mul hinv h1 (norm_nonneg _) (by positivity)
        _ = (2 * (1 + pkg.M₂) * (1 + 1 / K.rlo) / s_min) * xc c.rr c.d c.η z * 1 := by ring
        _ ≤ (2 * (1 + pkg.M₂) * (1 + 1 / K.rlo) / s_min) * xc c.rr c.d c.η z * (1 + st 0 ^ 2) := by
            have := pkg.hM₂; have := K.rlo_pos
            gcongr; nlinarith [sq_nonneg (st 0)]
    have htr := norm_add_le ((-(ds / st 0 ^ 2)) • psiAt pkg c z y) ((st 0)⁻¹ • dψ)
    have hCW_eq : C_W = 5 * C_dv / 2 / s_min + 2 * (1 + pkg.M₂) * (1 + 1 / K.rlo) / s_min := by
      dsimp only [C_W]; ring
    rw [hCW_eq]; linarith
  have hBW_deriv : HasDerivAt (fun t => Bt t (Wt t)) (B' (Wt 0) + Bt 0 W') 0 :=
    hB_deriv.clm_apply hW_deriv
  set dBW : E3 := B' (Wt 0) + Bt 0 W'
  have hCW_nn : 0 ≤ C_W := by
    have := pkg.hM₂; have := K.rlo_pos; positivity
  refine ⟨_, _, hdet0_le, hdet_deriv.choose_spec.1, hdet_deriv.choose_spec.2, fun a => ?_⟩
  have hda : HasDerivAt (fun t => vArrt t a) (dBW a / scale c.rr c.d c.η y a) 0 := by
    have h1 := ((EuclideanSpace.proj a).hasFDerivAt.comp_hasDerivAt 0 hBW_deriv).div_const
      (scale c.rr c.d c.η y a)
    exact h1
  refine ⟨hda, ?_⟩
  have hdy_pos : 0 < scale c.rr c.d c.η y a := PolarCapScatChart3D.scale_pos c.s₀_pos hxy_pos a
  rw [abs_div, abs_of_pos hdy_pos]
  have hkr := K.rlo_pos; have hM₂ := pkg.hM₂; have hρh := rhoHi_pos K
  have h1_le_s4 : 1 ≤ 1 + st 0 ^ 4 := by nlinarith [pow_nonneg hs_pos.le 4]
  have hs2_le_s4 : 1 + st 0 ^ 2 ≤ 2 * (1 + st 0 ^ 4) := by
    have : (st 0 ^ 2 - 1) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [pow_nonneg hs_pos.le 4]
  fin_cases a
  · -- `a = 0`: divide by `scale y 0 = xc y ^ 2 / ρc y ≥ xc z ^ 2 / (4 * rhoHi K)` — ALL terms `O(xc z ^ 2)`!
    have hd0 : scale c.rr c.d c.η y 0 = xc c.rr c.d c.η y ^ 2 / ρc c.rr c.d c.η y := rfl
    rw [hd0]
    have hden_ge : xc c.rr c.d c.η z ^ 2 / (4 * rhoHi K) ≤
        xc c.rr c.d c.η y ^ 2 / ρc c.rr c.d c.η y := by
      have hxy2 : xc c.rr c.d c.η z ^ 2 / 4 ≤ xc c.rr c.d c.η y ^ 2 := by nlinarith [hxy_ge, hxz_pos]
      calc xc c.rr c.d c.η z ^ 2 / (4 * rhoHi K)
          = (xc c.rr c.d c.η z ^ 2 / 4) / rhoHi K := by ring
        _ ≤ xc c.rr c.d c.η y ^ 2 / ρc c.rr c.d c.η y :=
            div_le_div₀ (by positivity) hxy2 hρy_pos hρy_hi
    -- Split `dBW 0 = (B' (Wt 0)) 0 + ((Bt 0 - id) W') 0 + W' 0`
    have hsplit : dBW 0 = (B' (Wt 0)) 0 + ((Bt 0 - ContinuousLinearMap.id ℝ E3) W') 0 + W' 0 := by
      dsimp only [dBW]; simp [add_assoc]
    have hb1 : |(B' (Wt 0)) 0| ≤ 10 * pkg.M₂ * (1 + 1 / K.rlo) * xc c.rr c.d c.η z ^ 2 := by
      calc |(B' (Wt 0)) 0| ≤ ‖B' (Wt 0)‖ := BoxModelOwnBend3D.abs_apply_le _ 0
        _ ≤ ‖B'‖ * ‖Wt 0‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (4 * pkg.M₂ * (2 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z)) *
              ((5 / 4 : ℝ) * xc c.rr c.d c.η z) := by
            refine mul_le_mul (hB'_norm.trans (mul_le_mul_of_nonneg_left hh_norm (by positivity)))
              hW0_norm (norm_nonneg _) (by positivity)
        _ = 10 * pkg.M₂ * (1 + 1 / K.rlo) * xc c.rr c.d c.η z ^ 2 := by ring
    have hb2 : |((Bt 0 - ContinuousLinearMap.id ℝ E3) W') 0| ≤
        8 * pkg.M₂ * C_W * xc c.rr c.d c.η z ^ 2 * (1 + st 0 ^ 4) := by
      have hst_prod : (st 0 + st 0 ^ 2) * (1 + st 0 ^ 2) ≤ 2 * (1 + st 0 ^ 4) := by
        have h1 : 0 ≤ (st 0 - 1) ^ 2 * (st 0 ^ 2 + st 0 + 1) := by nlinarith [sq_nonneg (st 0 - 1)]
        have h2 : 0 ≤ (st 0 ^ 2 - 1) ^ 2 := sq_nonneg _
        nlinarith [pow_nonneg hs_pos.le 4]
      calc |((Bt 0 - ContinuousLinearMap.id ℝ E3) W') 0|
          ≤ ‖(Bt 0 - ContinuousLinearMap.id ℝ E3) W'‖ := BoxModelOwnBend3D.abs_apply_le _ 0
        _ ≤ ‖Bt 0 - ContinuousLinearMap.id ℝ E3‖ * ‖W'‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (2 * pkg.M₂ * (2 * xc c.rr c.d c.η z * (st 0 + st 0 ^ 2))) *
              (C_W * xc c.rr c.d c.η z * (1 + st 0 ^ 2)) := by
            refine mul_le_mul (hB0_sub.trans (mul_le_mul_of_nonneg_left hyz_ray (by positivity)))
              hW'_norm (norm_nonneg _) (by positivity)
        _ = 4 * pkg.M₂ * C_W * xc c.rr c.d c.η z ^ 2 * ((st 0 + st 0 ^ 2) * (1 + st 0 ^ 2)) := by
            ring
        _ ≤ 4 * pkg.M₂ * C_W * xc c.rr c.d c.η z ^ 2 * (2 * (1 + st 0 ^ 4)) := by gcongr
        _ = 8 * pkg.M₂ * C_W * xc c.rr c.d c.η z ^ 2 * (1 + st 0 ^ 4) := by ring
    have hb3 : |W' 0| ≤
        2 * (C_dv / (K.rlo * s_min) + 2 * C_dv / (K.rlo * s_min)) * xc c.rr c.d c.η z ^ 2 *
          (1 + st 0 ^ 4) := by
      have hW00 : |(Wt 0) 0| ≤ (1 / (2 * K.rlo)) * xc c.rr c.d c.η z ^ 2 := by
        have heq : (Wt 0) 0 = (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * (vt 0 0 / st 0) := by
          have h1 : psiAt pkg c z y 0 = (xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) * vt 0 0 := by
            have := congrArg (fun u : E3 => u 0) hv_re
            simpa [d, scale, KernelToBox3D.diagLin_apply] using this.symm
          change (st 0)⁻¹ * psiAt pkg c z y 0 = _
          rw [h1]; ring
        rw [heq, abs_mul, abs_of_pos (by positivity : 0 < xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z)]
        have hl1 : |vt 0 0 / st 0| ≤ 1 / 4 := hl_lt.le
        have hρ_inv : xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z ≤
            xc c.rr c.d c.η z ^ 2 / (K.rlo / 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hρz_lo
        calc _ ≤ (xc c.rr c.d c.η z ^ 2 / (K.rlo / 2)) * (1 / 4) :=
              mul_le_mul hρ_inv hl1 (abs_nonneg _) (by positivity)
          _ = (1 / (2 * K.rlo)) * xc c.rr c.d c.η z ^ 2 := by ring
      have hterm_a : |(-(ds / st 0 ^ 2)) * psiAt pkg c z y 0| ≤
          (C_dv / (K.rlo * s_min)) * xc c.rr c.d c.η z ^ 2 * (1 + st 0 ^ 2) := by
        have heq : (-(ds / st 0 ^ 2)) * psiAt pkg c z y 0 = (-(ds / st 0)) * (Wt 0) 0 := by
          change _ = (-(ds / st 0)) * ((st 0)⁻¹ * psiAt pkg c z y 0)
          field_simp [hs_pos.ne']
        rw [heq, abs_mul, abs_neg, abs_div, abs_of_pos hs_pos]
        have h1 : |ds| / st 0 ≤ (2 * C_dv / s_min) * (1 + st 0 ^ 2) := by
          calc |ds| / st 0 ≤ (2 * C_dv * (1 + st 0 ^ 2)) / s_min :=
                div_le_div₀ (by positivity) hds_bd hs_min_pos hs_ge
            _ = (2 * C_dv / s_min) * (1 + st 0 ^ 2) := by ring
        calc |ds| / st 0 * |(Wt 0) 0|
            ≤ ((2 * C_dv / s_min) * (1 + st 0 ^ 2)) * ((1 / (2 * K.rlo)) * xc c.rr c.d c.η z ^ 2) :=
              mul_le_mul h1 hW00 (abs_nonneg _) (by positivity)
          _ = (C_dv / (K.rlo * s_min)) * xc c.rr c.d c.η z ^ 2 * (1 + st 0 ^ 2) := by ring
      have hterm_b : |(st 0)⁻¹ * dψ 0| ≤
          (2 * C_dv / (K.rlo * s_min)) * xc c.rr c.d c.η z ^ 2 * (1 + st 0 ^ 2) := by
        rw [abs_mul, abs_inv, abs_of_pos hs_pos]
        have hinv : (st 0)⁻¹ ≤ s_min⁻¹ := inv_anti₀ hs_min_pos hs_ge
        have hdψ0' : |dψ 0| ≤ C_dv * (xc c.rr c.d c.η z ^ 2 / (K.rlo / 2)) * (1 + st 0 ^ 2) := by
          refine hdψ0_bd.trans ?_
          have hρ_inv : xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z ≤
              xc c.rr c.d c.η z ^ 2 / (K.rlo / 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hρz_lo
          gcongr
        calc (st 0)⁻¹ * |dψ 0|
            ≤ s_min⁻¹ * (C_dv * (xc c.rr c.d c.η z ^ 2 / (K.rlo / 2)) * (1 + st 0 ^ 2)) :=
              mul_le_mul hinv hdψ0' (abs_nonneg _) (by positivity)
          _ = (2 * C_dv / (K.rlo * s_min)) * xc c.rr c.d c.η z ^ 2 * (1 + st 0 ^ 2) := by ring
      have htr : |W' 0| ≤ |(-(ds / st 0 ^ 2)) * psiAt pkg c z y 0| + |(st 0)⁻¹ * dψ 0| :=
        abs_add_le _ _
      calc |W' 0| ≤ (C_dv / (K.rlo * s_min) + 2 * C_dv / (K.rlo * s_min)) *
              xc c.rr c.d c.η z ^ 2 * (1 + st 0 ^ 2) := by linarith
        _ ≤ (C_dv / (K.rlo * s_min) + 2 * C_dv / (K.rlo * s_min)) *
              xc c.rr c.d c.η z ^ 2 * (2 * (1 + st 0 ^ 4)) := by gcongr
        _ = 2 * (C_dv / (K.rlo * s_min) + 2 * C_dv / (K.rlo * s_min)) *
              xc c.rr c.d c.η z ^ 2 * (1 + st 0 ^ 4) := by ring
    have hnum : |dBW 0| ≤
        (10 * pkg.M₂ * (1 + 1 / K.rlo) + 8 * pkg.M₂ * C_W +
          2 * (C_dv / (K.rlo * s_min) + 2 * C_dv / (K.rlo * s_min))) *
        xc c.rr c.d c.η z ^ 2 * (1 + st 0 ^ 4) := by
      rw [hsplit]
      have t1 := abs_add_le ((B' (Wt 0)) 0 + ((Bt 0 - ContinuousLinearMap.id ℝ E3) W') 0) (W' 0)
      have t2 := abs_add_le ((B' (Wt 0)) 0) (((Bt 0 - ContinuousLinearMap.id ℝ E3) W') 0)
      have hb1' : |(B' (Wt 0)) 0| ≤
          10 * pkg.M₂ * (1 + 1 / K.rlo) * xc c.rr c.d c.η z ^ 2 * (1 + st 0 ^ 4) := by
        have : 0 ≤ 10 * pkg.M₂ * (1 + 1 / K.rlo) * xc c.rr c.d c.η z ^ 2 := by positivity
        nlinarith [hb1, h1_le_s4]
      linarith
    calc |dBW 0| / (xc c.rr c.d c.η y ^ 2 / ρc c.rr c.d c.η y)
        ≤ ((10 * pkg.M₂ * (1 + 1 / K.rlo) + 8 * pkg.M₂ * C_W +
            2 * (C_dv / (K.rlo * s_min) + 2 * C_dv / (K.rlo * s_min))) *
            xc c.rr c.d c.η z ^ 2 * (1 + st 0 ^ 4)) /
            (xc c.rr c.d c.η z ^ 2 / (4 * rhoHi K)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden_ge
      _ = (40 * pkg.M₂ * rhoHi K * (1 + 1 / K.rlo) + 32 * pkg.M₂ * rhoHi K * C_W +
            8 * rhoHi K * (C_dv / (K.rlo * s_min) + 2 * C_dv / (K.rlo * s_min))) *
            (1 + st 0 ^ 4) := by field_simp [hxz_pos.ne', hρh.ne']; ring
      _ ≤ C_vArr * (1 + st 0 ^ 4) := by
          dsimp only [C_vArr]
          have : 0 ≤ 8 * C_W + 20 * pkg.M₂ * (1 + 1 / K.rlo) := by positivity
          nlinarith [h1_le_s4]
  · -- `a = 1`: divide by `scale y 1 = xc y ≥ (1 / 2) * xc z`!
    have hd1 : scale c.rr c.d c.η y 1 = xc c.rr c.d c.η y := rfl
    rw [hd1]
    have hnum : |dBW 1| ≤
        (10 * pkg.M₂ * (1 + 1 / K.rlo) + 4 * C_W) * xc c.rr c.d c.η z * (1 + st 0 ^ 4) := by
      have h1 : ‖B' (Wt 0)‖ ≤ 10 * pkg.M₂ * (1 + 1 / K.rlo) * xc c.rr c.d c.η z := by
        calc ‖B' (Wt 0)‖ ≤ ‖B'‖ * ‖Wt 0‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (4 * pkg.M₂ * (2 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z)) *
                ((5 / 4 : ℝ) * xc c.rr c.d c.η z) :=
              mul_le_mul (hB'_norm.trans (mul_le_mul_of_nonneg_left hh_norm (by positivity)))
                hW0_norm (norm_nonneg _) (by positivity)
          _ = 10 * pkg.M₂ * (1 + 1 / K.rlo) * xc c.rr c.d c.η z * xc c.rr c.d c.η z := by ring
          _ ≤ 10 * pkg.M₂ * (1 + 1 / K.rlo) * xc c.rr c.d c.η z * 1 := by gcongr
          _ = 10 * pkg.M₂ * (1 + 1 / K.rlo) * xc c.rr c.d c.η z := mul_one _
      have h2 : ‖Bt 0 W'‖ ≤ 4 * C_W * xc c.rr c.d c.η z * (1 + st 0 ^ 4) := by
        calc ‖Bt 0 W'‖ ≤ ‖Bt 0‖ * ‖W'‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 2 * (C_W * xc c.rr c.d c.η z * (1 + st 0 ^ 2)) :=
              mul_le_mul hB0_norm hW'_norm (norm_nonneg _) (by norm_num)
          _ ≤ 2 * (C_W * xc c.rr c.d c.η z * (2 * (1 + st 0 ^ 4))) := by gcongr
          _ = 4 * C_W * xc c.rr c.d c.η z * (1 + st 0 ^ 4) := by ring
      have htr := (BoxModelOwnBend3D.abs_apply_le dBW 1).trans (norm_add_le (B' (Wt 0)) (Bt 0 W'))
      have : 0 ≤ 10 * pkg.M₂ * (1 + 1 / K.rlo) * xc c.rr c.d c.η z := by positivity
      nlinarith [h1_le_s4]
    calc |dBW 1| / xc c.rr c.d c.η y
        ≤ ((10 * pkg.M₂ * (1 + 1 / K.rlo) + 4 * C_W) * xc c.rr c.d c.η z * (1 + st 0 ^ 4)) /
            ((1 / 2 : ℝ) * xc c.rr c.d c.η z) :=
          div_le_div₀ (by positivity) hnum (by positivity) hxy_ge
      _ = (20 * pkg.M₂ * (1 + 1 / K.rlo) + 8 * C_W) * (1 + st 0 ^ 4) := by
          field_simp [hxz_pos.ne']; ring
      _ ≤ C_vArr * (1 + st 0 ^ 4) := by
          dsimp only [C_vArr]
          have : 0 ≤ 40 * pkg.M₂ * rhoHi K * (1 + 1 / K.rlo) + 32 * pkg.M₂ * rhoHi K * C_W +
            8 * rhoHi K * (C_dv / (K.rlo * s_min) + 2 * C_dv / (K.rlo * s_min)) := by positivity
          nlinarith [h1_le_s4]
  · -- `a = 2`: identical to `a = 1`
    have hd2 : scale c.rr c.d c.η y 2 = xc c.rr c.d c.η y := rfl
    rw [hd2]
    have hnum : |dBW 2| ≤
        (10 * pkg.M₂ * (1 + 1 / K.rlo) + 4 * C_W) * xc c.rr c.d c.η z * (1 + st 0 ^ 4) := by
      have h1 : ‖B' (Wt 0)‖ ≤ 10 * pkg.M₂ * (1 + 1 / K.rlo) * xc c.rr c.d c.η z := by
        calc ‖B' (Wt 0)‖ ≤ ‖B'‖ * ‖Wt 0‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (4 * pkg.M₂ * (2 * (1 + 1 / K.rlo) * xc c.rr c.d c.η z)) *
                ((5 / 4 : ℝ) * xc c.rr c.d c.η z) :=
              mul_le_mul (hB'_norm.trans (mul_le_mul_of_nonneg_left hh_norm (by positivity)))
                hW0_norm (norm_nonneg _) (by positivity)
          _ = 10 * pkg.M₂ * (1 + 1 / K.rlo) * xc c.rr c.d c.η z * xc c.rr c.d c.η z := by ring
          _ ≤ 10 * pkg.M₂ * (1 + 1 / K.rlo) * xc c.rr c.d c.η z * 1 := by gcongr
          _ = 10 * pkg.M₂ * (1 + 1 / K.rlo) * xc c.rr c.d c.η z := mul_one _
      have h2 : ‖Bt 0 W'‖ ≤ 4 * C_W * xc c.rr c.d c.η z * (1 + st 0 ^ 4) := by
        calc ‖Bt 0 W'‖ ≤ ‖Bt 0‖ * ‖W'‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 2 * (C_W * xc c.rr c.d c.η z * (1 + st 0 ^ 2)) :=
              mul_le_mul hB0_norm hW'_norm (norm_nonneg _) (by norm_num)
          _ ≤ 2 * (C_W * xc c.rr c.d c.η z * (2 * (1 + st 0 ^ 4))) := by gcongr
          _ = 4 * C_W * xc c.rr c.d c.η z * (1 + st 0 ^ 4) := by ring
      have htr := (BoxModelOwnBend3D.abs_apply_le dBW 2).trans (norm_add_le (B' (Wt 0)) (Bt 0 W'))
      have : 0 ≤ 10 * pkg.M₂ * (1 + 1 / K.rlo) * xc c.rr c.d c.η z := by positivity
      nlinarith [h1_le_s4]
    calc |dBW 2| / xc c.rr c.d c.η y
        ≤ ((10 * pkg.M₂ * (1 + 1 / K.rlo) + 4 * C_W) * xc c.rr c.d c.η z * (1 + st 0 ^ 4)) /
            ((1 / 2 : ℝ) * xc c.rr c.d c.η z) :=
          div_le_div₀ (by positivity) hnum (by positivity) hxy_ge
      _ = (20 * pkg.M₂ * (1 + 1 / K.rlo) + 8 * C_W) * (1 + st 0 ^ 4) := by
          field_simp [hxz_pos.ne']; ring
      _ ≤ C_vArr * (1 + st 0 ^ 4) := by
          dsimp only [C_vArr]
          have : 0 ≤ 40 * pkg.M₂ * rhoHi K * (1 + 1 / K.rlo) + 32 * pkg.M₂ * rhoHi K * C_W +
            8 * rhoHi K * (C_dv / (K.rlo * s_min) + 2 * C_dv / (K.rlo * s_min)) := by positivity
          nlinarith [h1_le_s4]

end FarKernelFullDeriv

end MathlibExt.Analysis.Scattering.NormalCutFarDecay3D
