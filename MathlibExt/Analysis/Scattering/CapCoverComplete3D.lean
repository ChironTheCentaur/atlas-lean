/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.CapCoverGlue3D
import MathlibExt.Analysis.Scattering.CapCoverNForm3D
import MathlibExt.Analysis.Scattering.ShellRestCurved3D

/-!
# Complete `CapSplit` for every smooth curved `C⁴` convex shell metric (`CapCoverComplete3D`)

Assembles all fields of `GlobalTensorRigidity3D.CapSplit` for EVERY smooth curved `C⁴` convex
shell metric `G` by joining:

* `CapCoverSplit3D` (`#1804`): `caps`, `classBridge`, `fromCap`;
* `CapCoverGlue3D` (`#1807`): `depth`, `depth_pos`, `ηcap`, `ηcap_pos`, `glue`;
* `CapCoverTrueFam3D` (`#1808`): `MetricTrueFamData`, `ηfam`, `ηfam_pos`, `fam`, `fam_true`;
* `CapCoverNForm3D` (`#1810`): `nForm` (jointly with `fam` via `nForm_of_hasClamp`).

Moreover, every margin class `Kof m` (both room margins and the flat fallback `K₁'`) carries the
uniform analytic package `CurvedClassData (Kof m)`: `r = 0`, `χ = TensorChartClassWitness3D.χ₁`,
`Λχ = 1 / 2`, and `Nonempty (CapCoverTrueFam3D.MetricTrueFamData (Kof m))`. Consequently,
`global_tensor_rigidity_of_singleClass` reduces
`GlobalTensorRigidityMetric3D.global_tensor_rigidity_metric` with ZERO remaining `CapSplit` or
`ShellRest` obligations to the single pointwise class-local obligation
`∀ K, CurvedClassData K → Nonempty (SingleClassRung K)`.

No mathematical novelty is claimed; this completes the cap-wrapper layer of Stefanov–Uhlmann–Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory Metric

noncomputable section

namespace MathlibExt.Analysis.Scattering.CapCoverComplete3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D)
open MathlibExt.Analysis.Scattering.UCOnTau3D (shellXt)
open MathlibExt.Analysis.Scattering.TensorLayerStripping3D (Omega)
open MathlibExt.Analysis.Scattering.TauChartFamily3D (sphereMarg)
open MathlibExt.Analysis.Scattering.ShellClassBridge3D (ShellScalings exists_coercive
  shell_classBridge_of_consts shellAnn shellCollar)
open MathlibExt.Analysis.Scattering.ShellConvexExtension3D (sphereForm)
open MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass (hessG)
open MathlibExt.Analysis.Scattering.TensorChartClassWitness3D (K₁' χ₁)
open MathlibExt.Analysis.Scattering.UnitFamChr3D (UnitMetric)
open MathlibExt.Analysis.Scattering.AmbientGeoUnit3D (ambientGeo)
open MathlibExt.Analysis.Scattering.CapFieldBdry3D (capRead capRead_supp)
open MathlibExt.Analysis.Scattering.CapCoverGeom3D (pieceOf)
open MathlibExt.Analysis.Scattering.CapCoverDepth3D (depth depth_pos)
open MathlibExt.Analysis.Scattering.CapCoverSplit3D (capOK caps fromCap_caps)
open MathlibExt.Analysis.Scattering.CapCoverGlue3D (ηcap ηcap_pos glue_caps)
open MathlibExt.Analysis.Scattering.CapCoverTrueFam3D (MetricTrueFamData metricTrueFamData_K₁'
  famOfClamp trueFam_famOfClamp)
open MathlibExt.Analysis.Scattering.CapCoverNForm3D (nForm_of_hasClamp)
open MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D (ShellData NormalKernelCoVAE CapSplit)
open MathlibExt.Analysis.Scattering.GlobalTensorRigidityMetric3D (ShellRest)
open MathlibExt.Analysis.Scattering.ShellRestCurved3D (colC levC RungOpen curved_shellRest
  shellDataOf annC isCompact_annC exists_upper hconv_of_sphereForm fderiv_norm_eq_zero_iff
  liftClass)

/-- Per-margin analytic package carried by every class `K = Kof m` produced from a smooth curved
`C⁴` convex shell metric (both room margins and the flat fallback `K₁'`). Includes
`D.Rrest + 1 ≤ D.R₁` so `K.G` is globally Euclidean outside `D.R₁` and satisfies global exterior
sphere convexity for every `‖z‖ ≥ D.τlo`. -/
def CurvedClassData (K : LocalInjectivity3D.ChartClass) : Prop :=
  K.r = 0 ∧ K.χ = χ₁ ∧ K.Λχ = 1 / 2 ∧ ∃ D : MetricTrueFamData K, D.Rrest + 1 ≤ D.R₁

/-- Pointwise single-class bundle of the four local scattering-calculus obligations in
`ShellRestCurved3D.RungOpen`. -/
structure SingleClassRung (K : LocalInjectivity3D.ChartClass) where
  Bx : LocalInjectivity3D.BoxSystem K
  Nt : LocalInjectivity3D.NormalOps K
  hZero : LocalInjectivity3D.HZero K Bx
  starSol : LocalInjectivity3D.StarSolBound K Bx Nt
  normalUpper : LocalInjectivity3D.NormalUpperBound K Bx Nt
  kernelCoVAE : NormalKernelCoVAE K Nt

/-- Assemble `ShellRestCurved3D.RungOpen Kof` pointwise from `SingleClassRung (Kof m)`. -/
def rungOpenOfSingle {Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass}
    (h : ∀ m, SingleClassRung (Kof m)) : RungOpen Kof where
  Bx := fun m => (h m).Bx
  Nt := fun m => (h m).Nt
  hZero := fun m _ => (h m).hZero
  starSol := fun m _ => (h m).starSol
  normalUpper := fun m _ => (h m).normalUpper
  kernelCoVAE := fun m _ => (h m).kernelCoVAE

/-- Concrete default `ShellScalings` witness (`l₂ = 5 > lt + lw + 2 = 4`). -/
def defaultShellScalings : ShellScalings where
  l₂ := 5
  lt := 1
  lw := 1
  lℓ := 1
  m₂ := 1 / 4
  m₃ := 1 / 4
  lt_pos := by norm_num
  lw_pos := by norm_num
  lℓ_pos := by norm_num
  m₂_pos := by norm_num
  m₃_pos := by norm_num
  lateral_room := by norm_num

/-- Admissible caps gated on positive margin vectors `∀ i, 0 < m i` (empty when `¬ ∀ i, 0 < m i`,
matching `CapSplit.glue`, `CapSplit.classBridge`, and `RungOpen.kernelCoVAE`). -/
def capsPos {ι : Type*} {Kof : (ι → ℝ) → LocalInjectivity3D.ChartClass} (G : Form3D)
    (τlo R₀ R : ℝ) (m : ι → ℝ) (η σ : ℝ) : Set (LocalInjectivity3D.ChartAt (Kof m)) :=
  {c | (∀ i, 0 < m i) ∧ capOK G τlo R₀ R η σ c}

private lemma curved_kof_with_data (sc : ShellScalings) {G : Form3D}
    (hGm : ThinCapDefs3D.SmoothMetric G) (hG4 : ContDiff ℝ 4 G) {τlo r₁ R : ℝ}
    (hτ : 0 < τlo) (hτ₁ : τlo ≤ r₁) (hR : 0 < R)
    (hfar : ∀ z : E3, R - 1 ≤ ‖z‖ → G z = OuterShellBoundaryRigidityConditional3D.euclid3D z)
    (htan : ∃ κ > 0, ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3, inner ℝ z v = 0 →
      κ * ‖v‖ ^ 2 ≤ sphereForm G z v)
    (hfull : ∃ κf > 0, ∃ C₁ ≥ 0, ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3,
      κf * ‖v‖ ^ 2 - C₁ * inner ℝ z v ^ 2 ≤ sphereForm G z v) :
    ∃ d > 0, d ≤ 1 ∧ ∃ κ' > 0, ∃ cG > 0,
      ∃ Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass,
        (∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → r₁ + m 2 ≤ R - m 3 →
          (Kof m).r = 0 ∧ (Kof m).κmin = κ' ∧ (Kof m).cG = cG ∧ (Kof m).rlo = r₁ + m 2 ∧
          (Kof m).rhi = R - m 3 ∧ (Kof m).dlo = d ∧ (Kof m).dhi = d ∧ (Kof m).G = G ∧
          (Kof m).l₂ = sc.l₂ ∧ (Kof m).ηbar = min (m 2 / 2) (m 3 / (2 * sc.l₂)) ∧
          ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m →
            (Kof m).Mem O r d G (shellCollar r₁ R m) (shellXt R)) ∧
        (∀ m : Fin 4 → ℝ, CurvedClassData (Kof m)) := by
  classical
  obtain ⟨κ, hκ0, hκv⟩ := htan
  obtain ⟨κf, hκf0, C₁, hC₁0, hfullv⟩ := hfull
  obtain ⟨cG_um, hUM⟩ := UnitMetric.of_isCoercive (R₀ := R - 1) (hG4.of_le (by norm_num))
    (fun x u w => hGm.symm x u w) (fun x => hGm.coercive x)
    (fun x hx u w => by rw [hfar x hx]; rfl)
  obtain ⟨cG, hcG, hcoer⟩ := exists_coercive hGm (isCompact_annC τlo R)
  obtain ⟨C, hC, hup⟩ := exists_upper hG4 (isCompact_annC τlo R)
  set κ' := κ / (R * C)
  have hκ'0 : 0 < κ' := by positivity
  set d := min 1 (κ' * cG * r₁ / 2)
  have hd0 : 0 < d := lt_min one_pos (by have := hτ.trans_le hτ₁; positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdc : d ≤ κ' * cG * r₁ / 2 := min_le_right _ _
  have hconvκ := hconv_of_sphereForm hτ hκ0 hC hκv hup
  have hhess_ann : ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3, inner ℝ z v = 0 →
      (κ' * cG) * ‖v‖ ^ 2 ≤ hessG G (fun y => ‖y‖) z v v := by
    intro z hz1 hz2 v hv
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hτ.trans_le hz1)
    have h1 := hconvκ z ⟨hz1, hz2⟩ v ((fderiv_norm_eq_zero_iff hz0 v).2 hv)
    rw [ShellClassBridge3D.norm_fderiv_norm hz0, mul_one] at h1
    have h2 := hcoer z ⟨hz1, hz2⟩ v
    calc (κ' * cG) * ‖v‖ ^ 2 = κ' * (cG * ‖v‖ ^ 2) := by ring
      _ ≤ κ' * G z v v := mul_le_mul_of_nonneg_left h2 hκ'0.le
      _ ≤ hessG G (fun y => ‖y‖) z v v := h1
  have hsub_ann : ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → shellAnn r₁ R m ⊆ annC τlo R :=
    fun m hm z hz => ⟨by linarith [hz.1, hm 2], by linarith [hz.2, hm 3]⟩
  have hexK : ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → r₁ + m 2 ≤ R - m 3 →
      ∃ K : TensorChartClass3D.ChartClass, K.rlo = r₁ + m 2 ∧ K.rhi = R - m 3 ∧ K.dlo = d ∧
        K.dhi = d ∧ K.l₂ = sc.l₂ ∧ K.m₄ = m 1 ∧ K.ηbar = min (m 2 / 2) (m 3 / (2 * sc.l₂)) ∧
        K.κmin = κ' ∧ K.cG = cG ∧
        ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m →
          K.Mem O r d G (shellCollar r₁ R m) (shellXt R) := by
    intro m hm hle
    have hceil : d / ((1 + d) * (r₁ + m 2)) < κ' * cG := by
      have hpos : 0 < (1 + d) * (r₁ + m 2) := by have := hm 2; have := hτ.trans_le hτ₁; positivity
      have hge : r₁ ≤ (1 + d) * (r₁ + m 2) := by nlinarith [hm 2, hτ.trans_le hτ₁]
      rw [div_lt_iff₀ hpos]
      have : κ' * cG * r₁ ≤ κ' * cG * ((1 + d) * (r₁ + m 2)) :=
        mul_le_mul_of_nonneg_left hge (by positivity)
      nlinarith [mul_pos hκ'0 hcG]
    exact shell_classBridge_of_consts sc hd0 hd1 (hτ.le.trans hτ₁) hG4 hGm hm hle hκ'0 hcG
      (fun z hz u => hcoer z (hsub_ann m hm hz) u)
      (fun z hz u hu => hconvκ z (hsub_ann m hm hz) u hu) hceil
  let Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass := fun m =>
    if h : (∀ i, 0 < m i) ∧ r₁ + m 2 ≤ R - m 3 then liftClass G hG4 hGm (hexK m h.1 h.2).choose
    else K₁'
  have hKof_spec : ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → r₁ + m 2 ≤ R - m 3 →
      (Kof m).r = 0 ∧ (Kof m).κmin = κ' ∧ (Kof m).cG = cG ∧ (Kof m).rlo = r₁ + m 2 ∧
      (Kof m).rhi = R - m 3 ∧ (Kof m).dlo = d ∧ (Kof m).dhi = d ∧ (Kof m).G = G ∧
      (Kof m).l₂ = sc.l₂ ∧ (Kof m).ηbar = min (m 2 / 2) (m 3 / (2 * sc.l₂)) ∧
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m →
        (Kof m).Mem O r d G (shellCollar r₁ R m) (shellXt R) := by
    intro m hm hle
    have h : (∀ i, 0 < m i) ∧ r₁ + m 2 ≤ R - m 3 := ⟨hm, hle⟩
    dsimp only [Kof]
    rw [dite_eq_left h]
    obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, h9, h10⟩ := (hexK m hm hle).choose_spec
    exact ⟨rfl, h8, h9, h1, h2, h3, h4, rfl, h5, h7, h10⟩
  have hdata : ∀ m : Fin 4 → ℝ, CurvedClassData (Kof m) := by
    intro m
    by_cases h : (∀ i, 0 < m i) ∧ r₁ + m 2 ≤ R - m 3
    · have hKeq : Kof m = liftClass G hG4 hGm (hexK m h.1 h.2).choose := by
        dsimp only [Kof]; rw [dite_eq_left h]
      obtain ⟨_, _, _, hrlo, hrhi, _, hdhi, hKG, _, _, _⟩ := hKof_spec m h.1 h.2
      have hceil : (Kof m).dhi / ((1 + (Kof m).dhi) * (Kof m).rlo) < κ' * cG := by
        rw [hdhi, hrlo]
        have hpos : 0 < (1 + d) * (r₁ + m 2) := by
          have := h.1 2; have := hτ.trans_le hτ₁; positivity
        have hge : r₁ ≤ (1 + d) * (r₁ + m 2) := by nlinarith [h.1 2, hτ.trans_le hτ₁]
        rw [div_lt_iff₀ hpos]
        have : κ' * cG * r₁ ≤ κ' * cG * ((1 + d) * (r₁ + m 2)) :=
          mul_le_mul_of_nonneg_left hge (by positivity)
        nlinarith [mul_pos hκ'0 hcG]
      refine ⟨by rw [hKeq]; rfl, by rw [hKeq]; rfl, by rw [hKeq]; rfl, ⟨{
        Rrest := R - 1
        cG := cG_um
        hUM := hKG.symm ▸ hUM
        hG4 := hKG.symm ▸ hG4
        τlo := τlo
        R₁ := R
        κh := κ' * cG
        κf := κf
        C₁ := C₁
        hτlo := hτ
        hτrlo := by rw [hrlo]; linarith [h.1 2]
        hrhiR₁ := by rw [hrhi]; linarith [h.1 3]
        hκh := mul_pos hκ'0 hcG
        hκf := hκf0
        hC₁ := hC₁0
        hceil := hceil
        hhess := fun z hz1 hz2 v hv => by
          have := hhess_ann z hz1 hz2 v hv; rwa [← hKG] at this
        hfull := fun z hz1 hz2 v => by
          have := hfullv z hz1 hz2 v; rwa [← hKG] at this }, by dsimp only; linarith⟩⟩
    · have hKeq : Kof m = K₁' := by dsimp only [Kof]; rw [dite_eq_right h]
      rw [hKeq]
      exact ⟨rfl, rfl, rfl, metricTrueFamData_K₁', by change (0 : ℝ) + 1 ≤ 2; norm_num⟩
  exact ⟨d, hd0, hd1, κ', hκ'0, cG, hcG, Kof, hKof_spec, hdata⟩

/-- **Complete `CapSplit` for every smooth curved `C⁴` convex shell metric `G`** and every normal
operator family `Nt` satisfying `NormalKernelCoVAE` on positive margin vectors, exporting
`CurvedClassData (Kof m)` for every margin vector `m`. -/
theorem exists_capSplit_of_curved (sc : ShellScalings) {R : ℝ} {G : Form3D} (D : ShellData R G)
    (hGm : ThinCapDefs3D.SmoothMetric G) (hG4 : ContDiff ℝ 4 G) {τlo r₁ r₀ : ℝ}
    (hτ : 0 < τlo) (hτ₁ : τlo ≤ r₁)
    (hband : {z : E3 | τlo ≤ ‖z‖ ∧ ‖z‖ < D.R₀} ⊆ D.Mset)
    (hfar : ∀ z : E3, R - 1 ≤ ‖z‖ → G z = OuterShellBoundaryRigidityConditional3D.euclid3D z)
    (htan : ∃ κ > 0, ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3, inner ℝ z v = 0 →
      κ * ‖v‖ ^ 2 ≤ sphereForm G z v)
    (hfull : ∃ κf > 0, ∃ C₁ ≥ 0, ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3,
      κf * ‖v‖ ^ 2 - C₁ * inner ℝ z v ^ 2 ≤ sphereForm G z v) :
    ∃ d > 0, d ≤ 1 ∧ ∃ κ' > 0, ∃ cG > 0,
      ∃ Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass,
        (∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → r₁ + m 2 ≤ R - m 3 →
          (Kof m).r = 0 ∧ (Kof m).κmin = κ' ∧ (Kof m).cG = cG ∧ (Kof m).rlo = r₁ + m 2 ∧
          (Kof m).rhi = R - m 3 ∧ (Kof m).dlo = d ∧ (Kof m).dhi = d ∧ (Kof m).G = G ∧
          (Kof m).l₂ = sc.l₂ ∧ (Kof m).ηbar = min (m 2 / 2) (m 3 / (2 * sc.l₂)) ∧
          ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m →
            (Kof m).Mem O r d G (shellCollar r₁ R m) (shellXt R)) ∧
        (∀ m : Fin 4 → ℝ, CurvedClassData (Kof m)) ∧
        ∀ (Nt : ∀ m, LocalInjectivity3D.NormalOps (Kof m)),
          (∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → NormalKernelCoVAE (Kof m) (Nt m)) →
          Nonempty (CapSplit D Kof Nt (colC D) (sphereMarg d r₁ R) Prod.fst (levC D r₀)) := by
  have hl₂ : 0 < sc.l₂ := by linarith [sc.lt_pos, sc.lw_pos, sc.lℓ_pos, sc.lateral_room]
  have hR : 0 < R := D.R₀_nonneg.trans_lt D.R₀_lt
  obtain ⟨κf, hκf, C₁, hC₁, hfullv⟩ := hfull
  obtain ⟨d, hd0, hd1, κ', hκ'0, cG, hcG, Kof, hKof, hdata⟩ :=
    curved_kof_with_data sc hGm hG4 hτ hτ₁ hR hfar htan ⟨κf, hκf, C₁, hC₁, hfullv⟩
  let Dof : ∀ m, MetricTrueFamData (Kof m) := fun m => (hdata m).2.2.2.choose
  have hcl : ∀ m, ∃ ηfam > 0, ∀ c : LocalInjectivity3D.ChartAt (Kof m), c.η ≤ ηfam →
      GeneralFamily3D.HasClamp c (ambientGeo (c.metric_eq.symm ▸ (Dof m).hUM)) :=
    fun m => (Dof m).exists_hasClamp
  let ηfam : (Fin 4 → ℝ) → ℝ := fun m => (hcl m).choose
  have hηfam : ∀ m, 0 < ηfam m := fun m => (hcl m).choose_spec.1
  have hClamp : ∀ m (c : LocalInjectivity3D.ChartAt (Kof m)), c.η ≤ ηfam m →
      GeneralFamily3D.HasClamp c (ambientGeo (c.metric_eq.symm ▸ (Dof m).hUM)) :=
    fun m => (hcl m).choose_spec.2
  refine ⟨d, hd0, hd1, κ', hκ'0, cG, hcG, Kof, hKof, hdata, fun Nt hCoV => ⟨?_⟩⟩
  have hKglue : ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → r₁ + m 2 ≤ R - m 3 →
      (Kof m).rhi = R - m 3 ∧ (Kof m).G = G ∧ (Kof m).l₂ = sc.l₂ ∧
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m →
        (Kof m).Mem O r d G (shellCollar r₁ R m) (shellXt R) := by
    intro m hm hroom
    obtain ⟨_, _, _, _, hrhi, _, _, hG, hl, _, hmem⟩ := hKof m hm hroom
    exact ⟨hrhi, hG, hl, hmem⟩
  have hcaps : ∀ m η σ c, c ∈ capsPos (Kof := Kof) G τlo D.R₀ R m η σ →
      (∀ i, 0 < m i) ∧ c.η = η ∧ c.G = G ∧ c.rr ≤ D.R₀ ∧ (c.rr = σ ∨ c.rr = D.R₀) ∧
      τlo ≤ c.rr - c.η / 2 := by
    intro m η σ c ⟨hm, hη, hG, _, _, _, hτc, hrR₀, _, htop⟩
    exact ⟨hm, hη, hG, hrR₀, htop.imp And.left id, hτc⟩
  exact {
    caps := capsPos G τlo D.R₀ R
    depth := depth d r₁ D.R₀ R sc.l₂
    depth_pos := fun m η hη => depth_pos D.R₀_lt hl₂ m hη
    classBridge := fun _ _ _ _ _ _ hc => hc.2.1
    toCap := fun _ c g => capRead c g
    toCap_supp := fun _ c g z hz => capRead_supp c g hz
    ηfam := ηfam
    ηfam_pos := hηfam
    fam := fun m => famOfClamp (Dof m).hUM (ηfam m) (hClamp m)
    fam_true := fun m _ hc => trueFam_famOfClamp (Dof m).hUM (hClamp m) hc
    nForm := nForm_of_hasClamp D hG4 hτ hκf hC₁ hfar hfullv (fun m => (Dof m).hUM) hηfam hClamp
      hCoV (depth d r₁ D.R₀ R sc.l₂) hcaps
    piece := fun _ c => pieceOf c
    fromCap := fun m η σ g hMz hΩ c hc F hpot =>
      fromCap_caps D hτ.le hband m η σ g hMz hΩ c hc.2 F hpot
    ηcap := ηcap Kof d r₁ D.R₀ R sc.l₂
    ηcap_pos := fun m => ηcap_pos Kof hd0 (hτ.trans_le hτ₁) D.R₀_lt hl₂ m
    glue := fun m hm η hη hηc σ hlo hσ g hMz hΩ hcap =>
      glue_caps hGm D (fun _ => sdiff_subset) hd0 hτ hτ₁ hl₂ hKglue m hm η hη hηc σ hlo hσ g
        hMz hΩ (fun c hc => hcap c ⟨hm, hc⟩)
  }

/-- **`ShellRest` for every smooth curved `C⁴` convex shell metric `G` from `RungOpen` alone**:
completely eliminates the `CapSplit` obligation from `ShellRestCurved3D.shellRest_of_rungs` and
exports `CurvedClassData (Kof m)` for every margin vector `m`. -/
theorem shellRest_of_rungOpen (sc : ShellScalings) {G : Form3D}
    (hGm : ThinCapDefs3D.SmoothMetric G) (hG4 : ContDiff ℝ 4 G) {τlo r₁ r₀ R R₀ : ℝ}
    (hτ : 0 < τlo) (hτ₁ : τlo ≤ r₁) (hr : r₁ < r₀) (h0 : 0 ≤ R₀) (hR : R₀ < R)
    (hr₀R : r₀ ≤ (R₀ + R) / 2)
    (hfar : ∀ z : E3, R - 1 ≤ ‖z‖ → G z = OuterShellBoundaryRigidityConditional3D.euclid3D z)
    (htan : ∃ κ > 0, ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3, inner ℝ z v = 0 →
      κ * ‖v‖ ^ 2 ≤ sphereForm G z v)
    (hfull : ∃ κf > 0, ∃ C₁ ≥ 0, ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3,
      κf * ‖v‖ ^ 2 - C₁ * inner ℝ z v ^ 2 ≤ sphereForm G z v)
    {M : Set E3} (hM : M ⊆ Metric.closedBall 0 R₀)
    (hband : {z : E3 | τlo ≤ ‖z‖ ∧ ‖z‖ < R₀} ⊆ M) (f : E3 → Sym6) :
    ∃ d > 0, d ≤ 1 ∧ ∃ κ' > 0, ∃ cG > 0,
      ∃ Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass,
        (∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → r₁ + m 2 ≤ R - m 3 →
          (Kof m).r = 0 ∧ (Kof m).κmin = κ' ∧ (Kof m).cG = cG ∧ (Kof m).rlo = r₁ + m 2 ∧
          (Kof m).rhi = R - m 3 ∧ (Kof m).dlo = d ∧ (Kof m).dhi = d ∧ (Kof m).G = G ∧
          (Kof m).l₂ = sc.l₂ ∧ (Kof m).ηbar = min (m 2 / 2) (m 3 / (2 * sc.l₂)) ∧
          ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m →
            (Kof m).Mem O r d G (shellCollar r₁ R m) (shellXt R)) ∧
        (∀ m : Fin 4 → ℝ, CurvedClassData (Kof m)) ∧
        (RungOpen Kof → ShellRest ℝ (Fin 4) Unit r₀ R G M f) := by
  let D : ShellData R G := shellDataOf (G := G) M h0 hR hM
  obtain ⟨d, hd0, hd1, κ', hκ'0, cG, hcG, Kof, hKof, hdata, hSp⟩ :=
    exists_capSplit_of_curved sc D hGm hG4 hτ hτ₁ hband hfar htan hfull
  refine ⟨d, hd0, hd1, κ', hκ'0, cG, hcG, Kof, hKof, hdata, fun O => ?_⟩
  obtain ⟨Sp⟩ := hSp O.Nt O.kernelCoVAE
  exact curved_shellRest D hGm O f hd0 (hτ.le.trans hτ₁) hr hr₀R Sp

/-- **Curved 3D global symmetric 2-tensor rigidity from `RungOpen` alone**: wires
`shellRest_of_rungOpen` directly into `GlobalTensorRigidityMetric3D.global_tensor_rigidity_metric`,
requiring `RungOpen Kof` only on class families carrying `CurvedClassData`. -/
theorem global_tensor_rigidity_of_rungOpen {g : Form3D} {R₀ ε c τlo r₀ : ℝ}
    (hτ : 0 < τlo) (hR : τlo ≤ R₀) (hε : 0 < ε) (hc : 0 < c)
    (hsym : ∀ x u w, g x u w = g x w u)
    (hg : MetricChordFlowOfMetric3D.MetricNearShell g 0 (R₀ + 3 * ε) c 4)
    (hconv : ShellConvexExtension3D.SpheresConvexOn g τlo (R₀ + ε)) (hr₀ : τlo < r₀)
    {f : E3 → Sym6} {Mset : Set E3} (hM : Mset ⊆ Metric.closedBall 0 R₀)
    (hMband : {z : E3 | τlo ≤ ‖z‖ ∧ ‖z‖ < R₀} ⊆ Mset)
    (hreg : GlobalTensorRigidity3D.ShellReg Mset f) (hsupp : ∀ z, z ∉ Mset → f z = 0)
    (hdata : ShellGlobalChart3D.NullG (R₀ + ε / 4) g f)
    (hRung : ∀ (Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass),
      (∀ m : Fin 4 → ℝ, CurvedClassData (Kof m)) → Nonempty (RungOpen Kof)) :
    ∃ R > R₀ + 3 * ε, ∃ w : E3 → UCOnTau3D.EField,
      GlobalTensorRigidity3D.shellBdry Mset (Metric.ball 0 R) w ∧
      ∀ᵐ z ∂volume, r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ R₀ → f z = GlobalTensorRigidity3D.dsE g w z := by
  refine GlobalTensorRigidityMetric3D.global_tensor_rigidity_metric (P := ℝ) (ι := Fin 4)
    (B := Unit) hτ hR hε hc hsym hg hconv hr₀ hM hMband hreg hsupp hdata ?_
  intro R G _ hr₀R hGS hG4 _ hfar _ htan hfull
  have hτ₁ : τlo ≤ (τlo + r₀) / 2 := by linarith
  have hr₁ : (τlo + r₀) / 2 < r₀ := by linarith
  have hR₀0 : 0 ≤ R₀ := hτ.le.trans hR
  have hR₀R : R₀ < R := by linarith
  have htan' : ∃ κ > 0, ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3, inner ℝ z v = 0 →
      κ * ‖v‖ ^ 2 ≤ sphereForm G z v := by
    obtain ⟨κ, hκ, hv⟩ := htan
    exact ⟨κ, hκ, fun z hz _ v hzv => hv z hz v hzv⟩
  have hfull' : ∃ κf > 0, ∃ C₁ ≥ 0, ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3,
      κf * ‖v‖ ^ 2 - C₁ * inner ℝ z v ^ 2 ≤ sphereForm G z v := by
    obtain ⟨κf, hκf, C₁, hC₁, hv⟩ := hfull
    exact ⟨κf, hκf, C₁, hC₁, fun z hz hzR v => hv z hz (by linarith) v⟩
  obtain ⟨_, _, _, _, _, _, _, Kof, _, hKdata, hSR⟩ :=
    shellRest_of_rungOpen defaultShellScalings hGS hG4 hτ hτ₁ hr₁ hR₀0 hR₀R hr₀R hfar htan'
      hfull' hM hMband f
  obtain ⟨O⟩ := hRung Kof hKdata
  exact hSR O

/-- **Curved 3D global symmetric 2-tensor rigidity from a single-class scattering rung**: reduces
the entire top-level global theorem to constructing `SingleClassRung K` for a single `ChartClass K`
carrying `CurvedClassData K`. -/
theorem global_tensor_rigidity_of_singleClass {g : Form3D} {R₀ ε c τlo r₀ : ℝ}
    (hτ : 0 < τlo) (hR : τlo ≤ R₀) (hε : 0 < ε) (hc : 0 < c)
    (hsym : ∀ x u w, g x u w = g x w u)
    (hg : MetricChordFlowOfMetric3D.MetricNearShell g 0 (R₀ + 3 * ε) c 4)
    (hconv : ShellConvexExtension3D.SpheresConvexOn g τlo (R₀ + ε)) (hr₀ : τlo < r₀)
    {f : E3 → Sym6} {Mset : Set E3} (hM : Mset ⊆ Metric.closedBall 0 R₀)
    (hMband : {z : E3 | τlo ≤ ‖z‖ ∧ ‖z‖ < R₀} ⊆ Mset)
    (hreg : GlobalTensorRigidity3D.ShellReg Mset f) (hsupp : ∀ z, z ∉ Mset → f z = 0)
    (hdata : ShellGlobalChart3D.NullG (R₀ + ε / 4) g f)
    (hSingle : ∀ K : LocalInjectivity3D.ChartClass, CurvedClassData K →
      Nonempty (SingleClassRung K)) :
    ∃ R > R₀ + 3 * ε, ∃ w : E3 → UCOnTau3D.EField,
      GlobalTensorRigidity3D.shellBdry Mset (Metric.ball 0 R) w ∧
      ∀ᵐ z ∂volume, r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ R₀ → f z = GlobalTensorRigidity3D.dsE g w z :=
  global_tensor_rigidity_of_rungOpen hτ hR hε hc hsym hg hconv hr₀ hM hMband hreg hsupp hdata
    fun Kof hKdata => ⟨rungOpenOfSingle fun m => (hSingle (Kof m) (hKdata m)).some⟩

end MathlibExt.Analysis.Scattering.CapCoverComplete3D
