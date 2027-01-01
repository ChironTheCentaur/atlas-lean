/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ShellClassBridge3D
public import MathlibExt.Analysis.Scattering.LocalInjectivity3D
public import MathlibExt.Analysis.Scattering.TensorChartClassWitness3D

/-!
# A non-flat member of the end theorem's class (REVIEW_1794_SECOND H3)

The metric `G_ε(z) = (1 + ε sin z₀) ⟪·,·⟫` with `ε = 1/20`, on the shell `1 ≤ ‖z‖ ≤ 3` at depth
`d = 1/10` with all margins `1/10`, meets every hypothesis of `shell_classBridge_of` with the
explicit constants `κ = 1/5`, `c_G = 19/20`:

* `‖DG_ε‖ ≤ ε` and `G_ε ≥ (1 − ε) ⟪·,·⟫` everywhere, so the Koszul bound gives
  `‖Γ(u, u)‖ ≤ 3ε/(2(1 − ε)) ‖u‖² = 3/38 ‖u‖²` (`norm_chrMap_le`);
* for tangent `u`, `Hess_G ‖·‖(u, u) = ‖u‖²/‖z‖ − d‖·‖(Γ(u, u)) ≥ (1/3 − 3/38) ‖u‖²`, which is
  `≥ (1/5) (1 + ε) ‖u‖² ≥ κ · |d‖·‖| · G(u, u)`;
* the d-ceiling `(1/10)/((11/10)(11/10)) < κ c_G = 19/100`.

So `bump_class` gives one class holding the cap at level `2` for every rotation, and
`bump_chartAt` a chart of the 5d class (weight `r = 0`, any cutoff) with metric `G_ε`.

`G_ε` is not flat (paper, not formalised here): it is `f(z₀) |dz|²` with `f = 1 + ε sin z₀`, and
its curvature component `R₁₂₁₂ = −f'²/(4f) = −cos² z₀ / (1600 + 80 sin z₀)` is `−1/1600` at
`z = (0, 2, 0)` (REVIEW_1794_H3, exact sympy check). `bump_not_const` records only that `G_ε` is
not constant.

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace MathlibExt.Analysis.Scattering.ShellBumpWitness3D

open Set Filter Topology
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D s₀)
open MathlibExt.Analysis.Scattering.ShellClassBridge3D
open MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass (hessG)
open MathlibExt.Analysis.Scattering.CapToEuclid3D (chrMap)

/-- The bump size. -/
def ε : ℝ := 1 / 20

/-- The conformal factor `1 + ε sin z₀`. -/
def fac (z : E3) : ℝ := 1 + ε * Real.sin (z 0)

/-- The Euclidean inner product, as a real bilinear form. -/
def B₁ : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ

/-- **The bumped metric** `G_ε(z) = (1 + ε sin z₀) ⟪·,·⟫`. -/
def Gb : Form3D := fun z => fac z • B₁

/-- The coordinate `z₀` as a continuous linear map. -/
def p0 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)

theorem p0_apply (z : E3) : p0 z = z 0 := rfl

theorem norm_p0_le : ‖p0‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul, p0_apply, Real.norm_eq_abs]
    exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le z 0)

theorem fac_eq : fac = fun z => 1 + ε * Real.sin (p0 z) := rfl

theorem contDiff_fac : ContDiff ℝ ⊤ fac := by
  rw [fac_eq]
  exact contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp p0.contDiff))

theorem contDiff_Gb : ContDiff ℝ ⊤ Gb :=
  contDiff_fac.smul (contDiff_const (c := B₁))

theorem fac_ge (z : E3) : 1 - ε ≤ fac z := by
  have := Real.neg_one_le_sin (z 0)
  simp only [fac, ε] at *; nlinarith

theorem fac_le (z : E3) : fac z ≤ 1 + ε := by
  have := Real.sin_le_one (z 0)
  simp only [fac, ε] at *; nlinarith

theorem Gb_apply (z u w : E3) : Gb z u w = fac z * inner ℝ u w := by
  simp only [Gb, B₁, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rfl

theorem Gb_symm (z u w : E3) : Gb z u w = Gb z w u := by
  rw [Gb_apply, Gb_apply, real_inner_comm]

theorem Gb_coercive (z u : E3) : (1 - ε) * ‖u‖ ^ 2 ≤ Gb z u u := by
  rw [Gb_apply, real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right (fac_ge z) (by positivity)

theorem Gb_le (z u : E3) : Gb z u u ≤ (1 + ε) * ‖u‖ ^ 2 := by
  rw [Gb_apply, real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right (fac_le z) (by positivity)

theorem smoothMetric_Gb : ThinCapDefs3D.SmoothMetric Gb where
  smooth := contDiff_Gb.of_le (by exact_mod_cast le_top)
  symm := Gb_symm
  coercive z := ⟨1 - ε, by norm_num [ε], fun u => by
    have := Gb_coercive z u
    rw [sq] at this; linarith⟩

/-- The derivative of the factor. -/
theorem hasFDerivAt_fac (z : E3) :
    HasFDerivAt fac (ε • (Real.cos (z 0) • p0)) z := by
  have h := ((Real.hasDerivAt_sin (p0 z)).comp_hasFDerivAt z p0.hasFDerivAt).const_mul ε
  rw [fac_eq]
  exact (h.const_add 1)

theorem norm_fderiv_Gb_le (z : E3) : ‖fderiv ℝ Gb z‖ ≤ ε := by
  have h : HasFDerivAt Gb ((ε • (Real.cos (z 0) • p0)).smulRight B₁)
      z := (hasFDerivAt_fac z).smul_const B₁
  rw [h.fderiv, ContinuousLinearMap.norm_smulRight_apply]
  have h1 : ‖ε • (Real.cos (z 0) • p0)‖ ≤ ε := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num [ε])]
    have := Real.abs_cos_le_one (z 0)
    have := norm_p0_le
    have : |Real.cos (z 0)| * ‖p0‖ ≤ 1 := by
      calc |Real.cos (z 0)| * ‖p0‖ ≤ 1 * 1 :=
            mul_le_mul (by assumption) norm_p0_le (norm_nonneg _) zero_le_one
        _ = 1 := by ring
    have hε : (0 : ℝ) < ε := by norm_num [ε]
    nlinarith
  have h2 : ‖B₁‖ ≤ 1 := norm_innerSL_le ℝ
  calc ‖ε • (Real.cos (z 0) • p0)‖ * ‖B₁‖ ≤ ε * 1 :=
        mul_le_mul h1 h2 (norm_nonneg _) (by norm_num [ε])
    _ = ε := mul_one ε

/-- **Strict convexity of the spheres for `G_ε`**, with the explicit constant `κ = 1/5`, on
the shell `0 < ‖z‖ ≤ 3`. -/
theorem bump_conv {z : E3} (hz : z ≠ 0) (hR : ‖z‖ ≤ 3) (u : E3)
    (ht : fderiv ℝ (fun y : E3 => ‖y‖) z u = 0) :
    (1 / 5 : ℝ) * ‖fderiv ℝ (fun y : E3 => ‖y‖) z‖ * Gb z u u ≤
      hessG Gb (fun y : E3 => ‖y‖) z u u := by
  have hzu : inner ℝ z u = 0 := by
    rw [fderiv_norm' hz] at ht
    simpa [innerSL_apply_apply, norm_ne_zero_iff.2 hz] using ht
  rw [hessG_eq_chrMap (contDiffAt_norm' hz), fderiv_fderiv_norm hz, hzu, norm_fderiv_norm hz]
  have hΓ := norm_chrMap_le (contDiff_Gb.differentiable (by simp)) Gb_symm
    (norm_fderiv_Gb_le z) (by norm_num [ε] : (0 : ℝ) < 1 - ε) (Gb_coercive z) u u
  have hd1 : ‖fderiv ℝ (fun y : E3 => ‖y‖) z‖ = 1 := norm_fderiv_norm hz
  have hB : |fderiv ℝ (fun y : E3 => ‖y‖) z (chrMap Gb z u u)| ≤ ‖chrMap Gb z u u‖ := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (fun y : E3 => ‖y‖) z).le_opNorm _).trans ?_
    rw [hd1, one_mul]
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hinv : (1 / 3 : ℝ) ≤ ‖z‖⁻¹ := by
    rw [one_div]; exact inv_anti₀ hn hR
  have huu : inner ℝ u u = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  have hGu := Gb_le z u
  have hu2 : 0 ≤ ‖u‖ ^ 2 := by positivity
  have hc : 3 * ε / (2 * (1 - ε)) * ‖u‖ * ‖u‖ = 3 / 38 * ‖u‖ ^ 2 := by
    norm_num [ε]; ring
  rw [hc] at hΓ
  have hA : (1 / 3 : ℝ) * ‖u‖ ^ 2 ≤ ‖z‖⁻¹ * inner ℝ u u := by
    rw [huu]; exact mul_le_mul_of_nonneg_right hinv hu2
  have hε : (1 + ε) = 21 / 20 := by norm_num [ε]
  rw [hε] at hGu
  have := abs_le.1 (hB.trans hΓ)
  simp only [mul_zero, sub_zero]
  nlinarith

/-- `G_ε` is not constant (`G_ε(0) ≠ G_ε((π/2) e₀)`); non-flatness itself is on paper only. -/
theorem bump_not_const : ∃ z w : E3, Gb z ≠ Gb w := by
  refine ⟨0, EuclideanSpace.single 0 (Real.pi / 2), fun h => ?_⟩
  have h1 := congrArg (fun B : E3 →L[ℝ] E3 →L[ℝ] ℝ => B (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 1)) h
  simp only [Gb_apply, fac, ε] at h1
  simp at h1

/-! ## The class and the 5d chart -/

open MathlibExt.Analysis.Scattering.TauChartFamily3D (sphereMarg)
open MathlibExt.Analysis.Scattering.UCOnTau3D (shellXt)

/-- Scalings with the lateral room `1/2 + 1/2 + 2 < 4 = λ₂`. -/
def σb : ShellScalings where
  l₂ := 4
  lt := 1 / 2
  lw := 1 / 2
  lℓ := 1
  m₂ := 1
  m₃ := 1
  lt_pos := by norm_num
  lw_pos := by norm_num
  lℓ_pos := by norm_num
  m₂_pos := by norm_num
  m₃_pos := by norm_num
  lateral_room := by norm_num

/-- The level `r = 2` of the shell `1 ≤ ‖z‖ ≤ 3`, `d = 1/10`, has all margins `≥ 1/10`
(`sphereMarg = (11/100, 22/25, 1, 1)`). -/
theorem two_mem : (2 : ℝ) ∈ UniformLayerStep3D.ChartClass (sphereMarg (1 / 10) 1 3)
    (fun _ => 1 / 10) := by
  intro i
  fin_cases i <;> norm_num [sphereMarg]

/-- **`G_ε` is in a shell class** (`shell_classBridge_of` with `κ = 1/5`, `c_G = 1 − ε`): one class
holds every cap of `G_ε` whose level is in the margin class, for every rotation. -/
theorem bump_class : ∃ K : TensorChartClass3D.ChartClass,
    K.rlo = 1 + 1 / 10 ∧ K.rhi = 3 - 1 / 10 ∧ K.dlo = 1 / 10 ∧ K.dhi = 1 / 10 ∧ K.l₂ = σb.l₂ ∧
      K.m₄ = 1 / 10 ∧ K.ηbar = min (1 / 10 / 2) (1 / 10 / (2 * σb.l₂)) ∧ K.κmin = 1 / 5 ∧
      K.cG = 1 - ε ∧ ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ UniformLayerStep3D.ChartClass
        (sphereMarg (1 / 10) 1 3) (fun _ => 1 / 10) →
        K.Mem O r (1 / 10) Gb (shellCollar 1 3 fun _ => 1 / 10) (shellXt 3) := by
  have h0 : ∀ z ∈ shellAnn 1 3 (fun _ => (1 : ℝ) / 10), z ≠ 0 := fun z hz h => by
    have := hz.1; rw [h, norm_zero] at this; norm_num at this
  have hR : ∀ z ∈ shellAnn 1 3 (fun _ => (1 : ℝ) / 10), ‖z‖ ≤ 3 := fun z hz => by
    have := hz.2; norm_num at this; linarith
  exact shell_classBridge_of_consts σb (d := 1 / 10) (r₀ := 1) (R := 3) (m := fun _ => 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (contDiff_Gb.of_le (by exact_mod_cast le_top))
    smoothMetric_Gb (fun _ => by norm_num) (by norm_num) (κ := 1 / 5) (cG := 1 - ε) (by norm_num)
    (by norm_num [ε]) (fun z _ u => Gb_coercive z u)
    (fun z hz u ht => bump_conv (h0 z hz) (hR z hz) u ht) (by norm_num [ε])

/-- The bump class, chosen. -/
def Kb : TensorChartClass3D.ChartClass := bump_class.choose

theorem Kb_ηbar : Kb.ηbar = min (1 / 10 / 2) (1 / 10 / (2 * σb.l₂)) :=
  bump_class.choose_spec.2.2.2.2.2.2.1

/-- The class's convexity constant is the explicit `κ = 1/5` (REVIEW_1794_H3 B1). -/
theorem Kb_κmin : Kb.κmin = 1 / 5 := bump_class.choose_spec.2.2.2.2.2.2.2.1

/-- The class's coercivity constant is the explicit `c_G = 1 − ε = 19/20` (REVIEW_1794_H3 B1). -/
theorem Kb_cG : Kb.cG = 1 - ε := bump_class.choose_spec.2.2.2.2.2.2.2.2.1

/-- The bend d-ceiling `d / ((1 + d) r_lo) < κ_min c_G` of `Kb`, with the explicit constants:
`(1/10)/((11/10)(11/10)) < (1/5)(19/20)`. -/
theorem Kb_d_ceiling : Kb.dhi / ((1 + Kb.dhi) * Kb.rlo) < Kb.κmin * Kb.cG := Kb.d_ceiling

theorem Kb_mem (O : E3 ≃ₗᵢ[ℝ] E3) :
    Kb.Mem O 2 (1 / 10) Gb (shellCollar 1 3 fun _ => 1 / 10) (shellXt 3) :=
  bump_class.choose_spec.2.2.2.2.2.2.2.2.2 O 2 two_mem

/-- The 5d class over `Kb`: weight `r = 0`, launch cutoff `χ₁` of the flat witness. -/
def Kb' : LocalInjectivity3D.ChartClass where
  toChartClass := Kb
  G := Gb
  G_smooth := (Kb_mem (LinearIsometryEquiv.refl ℝ E3)).smooth
  G_metric := (Kb_mem (LinearIsometryEquiv.refl ℝ E3)).metric
  r := 0
  χ := TensorChartClassWitness3D.χ₁
  χ_ne_zero := ⟨1 / 2, by norm_num, fun lam hlam =>
    (TensorChartClassWitness3D.χ₁_ne_zero_iff lam).2 (abs_lt.2 hlam)⟩
  Λχ := 1 / 2
  χ_supp := fun lam h => ((TensorChartClassWitness3D.χ₁_ne_zero_iff lam).1 h).le

/-- **A chart of the 5d class with the non-flat metric `G_ε`** at every height `η ∈ (0, η̄]`. -/
def chartb (η : ℝ) (hη : η ∈ Ioc 0 Kb.ηbar) : LocalInjectivity3D.ChartAt Kb' where
  O := LinearIsometryEquiv.refl ℝ E3
  rr := 2
  d := 1 / 10
  G := Gb
  Ucol := shellCollar 1 3 fun _ => 1 / 10
  xt := shellXt 3
  η := η
  mem := Kb_mem _
  metric_eq := rfl
  η_pos := hη.1
  s₀_pos := by
    have h : η ≤ min (1 / 10 / 2) (1 / 10 / (2 * σb.l₂)) := Kb_ηbar ▸ hη.2
    have h2 : min (1 / 10 / 2 : ℝ) (1 / 10 / (2 * σb.l₂)) ≤ 1 / 10 / 2 := min_le_left _ _
    simp only [s₀]; linarith

/-- **H3 (non-vacuity beyond the flat case)**: the 5d class `Kb'` has a chart with metric `G_ε`
at every admitted height, and `G_ε` is not constant. -/
theorem bump_chartAt (η : ℝ) (hη : η ∈ Ioc 0 Kb'.ηbar) :
    ∃ c : LocalInjectivity3D.ChartAt Kb', c.η = η ∧ c.G = Gb :=
  ⟨chartb η hη, rfl, rfl⟩

theorem Kb'_ηbar_pos : 0 < Kb'.ηbar := Kb.ηbar_pos

end MathlibExt.Analysis.Scattering.ShellBumpWitness3D
