/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GlobalTensorRigidityMetric3D
public import MathlibExt.Analysis.Scattering.ChordNullSubShell3D
public import MathlibExt.Analysis.Scattering.ShellClassBridge3D
public import MathlibExt.Analysis.Scattering.TensorChartClassWitness3D

/-!
# `ShellRest` for a curved metric: the metric-generic inputs (REMAINING_INPUTS 1b, Kof row)

`ShellRest P ι B r₀ R G M f` (`GlobalTensorRigidityMetric3D`) is the open input `hrest` of the end
theorem, asked for every convex extension `G`. This file proves every part of it that does not
depend on the kernel, the box cover or the cap cover, for ANY smooth `G` (not only `δ`):

* **Layer instance** (`curved_inputs`): every `Prop` field of `TensorRigidityInputs` except the
  five rung inputs (`hZero`, `starSol`, `normalUpper`, `kernelCoVAE` with their `Bx`, `Nt`) is a
  theorem for any `D : ShellData R G` with `SmoothMetric G`, margins `sphereMarg d r₁ R`
  (`0 ≤ r₁ < r₀`, `0 < d`) and levels `[r₀, (R₀ + R)/2] × Unit`. This is `flat_inputs` of the flat
  test with `G` free; `nullSub` is `ChordNullSubShell3D.ShellData.nullSub_nullS` (#1795).
* **ShellRest from the rung inputs and a cap split** (`curved_shellRest`): including the level field
  (`∃ RS > R₀, ∀ σ ∈ [r₀, RS], ∃ p, (σ, p) ∈ S`).
* **F5 bridge** (`hessG_norm_tangent`): on vectors tangent to the sphere through `z ≠ 0`,
  `Hess_G ‖·‖ (u, u) = ‖z‖⁻¹ · sphereForm G z u`. So `hrest`'s convexity
  `κ ‖v‖² ≤ sphereForm G z v` is `shell_classBridge`'s `0 < Hess_G ‖·‖`, with a constant.
* **The classes `Kof m`** (`exists_kof`): one cap depth `d` (chosen from `G` once: `d ≤ κ' c_G r₁/2`
  with `κ' = κ/(R C_G)`), the launch cutoff `χ₁` and weight `r = 0` for every margin vector, and
  for every `m > 0` with room (`r₁ + m₂ ≤ R − m₃`) the class `Kof m` of
  `ShellClassBridge3D.shell_classBridge_of_consts`, with its constants EXPORTED:
  `(Kof m).κmin = κ'`, `(Kof m).cG = c_G` (the same for every `m`), and every cap `(O, r, d, G)`
  of a level `r` in the margin class is a member. Margin vectors without room get the flat witness
  class `K₁'` (no chart of them is ever asked for: a level in their class would give room).
* `shellRest_of_rungs`: `ShellRest` for every `G` meeting (a part of) `hrest`'s hypotheses, from
  the rung inputs and a cap split for the classes of `exists_kof`, and nothing else.

Non-vacuity on the curved bump metric `ShellBumpWitness3D.Gb` is in the test tree
(`ShellRestCurved3D` test): the class, the layer instance and the margin class all at `G_ε`.

No mathematical novelty is claimed; this is bookkeeping around Stefanov–Uhlmann–Vasy
(J. Amer. Math. Soc. 31 (2018), arXiv:1702.03638).
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace MathlibExt.Analysis.Scattering.ShellRestCurved3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D)
open MathlibExt.Analysis.Scattering.UCOnTau3D (EField shellXt)
open MathlibExt.Analysis.Scattering.TensorLayerStripping3D (Omega)
open MathlibExt.Analysis.Scattering.TauChartFamily3D (sphereMarg)
open MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D
open MathlibExt.Analysis.Scattering.GlobalTensorRigidityMetric3D
open MathlibExt.Analysis.Scattering.ShellClassBridge3D
open MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass (hessG)
open MathlibExt.Analysis.Scattering.ShellConvexExtension3D (sphereForm)

/-! ## The layer instance for any smooth `G` -/

section Layer

variable {R : ℝ} {G : Form3D}

/-- The collar of the level `σ`: `Ω_σ \ closure M`. -/
def colC (D : ShellData R G) (σ : ℝ) : Set E3 := Omega (shellXt R) σ \ closure D.Mset

/-- The loop levels `[r₀, (R₀ + R)/2] × Unit` (they reach `r₀`, F7, and pass `R₀`). -/
def levC (D : ShellData R G) (r₀ : ℝ) : Set (ℝ × Unit) := Icc r₀ ((D.R₀ + R) / 2) ×ˢ univ

/-- **The five rung inputs**, the only fields of `TensorRigidityInputs` that are not theorems for
every smooth `G` (their owners: REMAINING_INPUTS 1a). -/
structure RungOpen (Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass) where
  Bx : ∀ m, LocalInjectivity3D.BoxSystem (Kof m)
  Nt : ∀ m, LocalInjectivity3D.NormalOps (Kof m)
  hZero : ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → LocalInjectivity3D.HZero (Kof m) (Bx m)
  starSol : ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) →
    LocalInjectivity3D.StarSolBound (Kof m) (Bx m) (Nt m)
  normalUpper : ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) →
    LocalInjectivity3D.NormalUpperBound (Kof m) (Bx m) (Nt m)
  kernelCoVAE : ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → NormalKernelCoVAE (Kof m) (Nt m)

theorem levC_pos (D : ShellData R G) {d r₁ r₀ : ℝ} (hd : 0 < d) (hr₁ : 0 ≤ r₁) (hr : r₁ < r₀) :
    ∀ x ∈ levC D r₀, ∀ i, 0 < sphereMarg d r₁ R (Prod.fst x) i := fun x hx i =>
  TauChartFamily3D.sphereMarg_pos hd (by linarith [hx.1.1]) (by linarith [hx.1.1])
    (by linarith [hx.1.2, D.R₀_lt]) i

/-- **The metric-generic fields, for any smooth `G`** (REMAINING_INPUTS 1b): a copy of the flat
test's `flat_inputs` with `G`, `R`, `M` free. -/
theorem curved_inputs (D : ShellData R G) (hG : ThinCapDefs3D.SmoothMetric G)
    {Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass} (O : RungOpen Kof) (f : E3 → Sym6)
    {d r₁ r₀ : ℝ} (hd : 0 < d) (hr₁ : 0 ≤ r₁) (hr : r₁ < r₀) (hr₀R : r₀ ≤ (D.R₀ + R) / 2) :
    TensorRigidityInputs Kof O.Bx O.Nt volume (shellXt R) D.ds D.bdry f D.nullS (colC D) r₀ R
      (sphereMarg d r₁ R) Prod.fst (levC D r₀) (shellAdm D.Mset (Metric.ball 0 R)) where
  hZero := O.hZero
  starSol := O.starSol
  normalUpper := O.normalUpper
  kernelCoVAE := O.kernelCoVAE
  compactS := isCompact_Icc.prod isCompact_univ
  tauCont := fun i =>
    ((TauChartFamily3D.continuous_sphereMarg _ _ _ i).comp continuous_fst).continuousOn
  tauPos := levC_pos D hd hr₁ hr
  colSub := fun _ => sdiff_subset
  ucOnTau := fun τ σ _ =>
    ucOnTau_shellAdm hG D.R₀_nonneg D.R₀_lt D.Mset_sub τ (colC D σ)
  admSub := fun _ _ hu hw => shellBdry_shellAdm_sub hu hw
  dsAdd := fun u w => Filter.EventuallyEq.of_eq (dsE_add G u w)
  bdryAdd := fun _ _ hu hw => shellBdry_add hu hw
  bdryZero := shellBdry_zero _ _
  nullSub := fun u σ hu hf => ChordNullSubShell3D.ShellData.nullSub_nullS D hG u σ hu hf
  topEmpty := omega_shellXt_top (D.R₀_nonneg.trans D.R₀_lt.le)
  lowS := ⟨(r₀, ()), ⟨⟨le_rfl, hr₀R⟩, trivial⟩, le_rfl⟩

variable {P ι B : Type*}

/-- **`ShellRest` for any smooth `G`, from the rung inputs and a cap split**, with the level
field proved (`RS = (R₀ + R)/2`). -/
theorem curved_shellRest (D : ShellData R G) (hG : ThinCapDefs3D.SmoothMetric G)
    {Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass} (O : RungOpen Kof) (f : E3 → Sym6)
    {d r₁ r₀ : ℝ} (hd : 0 < d) (hr₁ : 0 ≤ r₁) (hr : r₁ < r₀) (hr₀R : r₀ ≤ (D.R₀ + R) / 2)
    (Sp : CapSplit D Kof O.Nt (colC D) (sphereMarg d r₁ R) Prod.fst (levC D r₀)) :
    ShellRest ℝ (Fin 4) Unit r₀ R G D.Mset f :=
  ⟨D, Kof, O.Bx, O.Nt, colC D, sphereMarg d r₁ R, Prod.fst, levC D r₀, rfl,
    ⟨(D.R₀ + R) / 2, by linarith [D.R₀_lt], fun σ hσ => ⟨(), hσ, trivial⟩⟩, ⟨Sp⟩,
    ⟨curved_inputs D hG O f hd hr₁ hr hr₀R⟩⟩

/-- Shell data from any `M ⊆ closedBall 0 R₀`, `0 ≤ R₀ < R` (`M` need not be closed). -/
def shellDataOf (M : Set E3) {R₀ : ℝ} (h0 : 0 ≤ R₀) (hR : R₀ < R)
    (hM : M ⊆ Metric.closedBall 0 R₀) : ShellData R G where
  Mset := M
  R₀ := R₀
  R₀_nonneg := h0
  R₀_lt := hR
  Mset_sub := hM

end Layer

/-! ## F5: `hrest`'s convexity form is `shell_classBridge`'s -/

section Bridge

variable {G : Form3D}

/-- **F5.** For `z ≠ 0` and `u` tangent to the sphere through `z`,
`Hess_G ‖·‖ (u, u) = ‖z‖⁻¹ · sphereForm G z u`. -/
theorem hessG_norm_tangent {z : E3} (hz : z ≠ 0) {u : E3} (hu : inner ℝ z u = 0) :
    hessG G (fun y : E3 => ‖y‖) z u u = ‖z‖⁻¹ * sphereForm G z u := by
  rw [hessG_eq_chrMap (contDiffAt_norm' hz), fderiv_fderiv_norm hz, hu, fderiv_norm' hz]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, sphereForm,
    real_inner_self_eq_norm_sq, mul_zero, sub_zero]
  have : CapToEuclid3D.chrMap G z u u = ShellGlobalChart3D.chrBil G z u u := rfl
  rw [this]
  ring

/-- `d‖·‖ z u = 0` is tangency. -/
theorem fderiv_norm_eq_zero_iff {z : E3} (hz : z ≠ 0) (u : E3) :
    fderiv ℝ (fun y : E3 => ‖y‖) z u = 0 ↔ inner ℝ z u = 0 := by
  rw [fderiv_norm' hz]
  simp [innerSL_apply_apply, norm_ne_zero_iff.2 hz]

/-- The closed annulus `r₁ ≤ ‖z‖ ≤ R`. -/
def annC (r₁ R : ℝ) : Set E3 := {z | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R}

theorem isCompact_annC (r₁ R : ℝ) : IsCompact (annC r₁ R) :=
  (isCompact_closedBall (0 : E3) R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun z hz => by simpa using hz.2

theorem shellAnn_subset_annC {r₁ R : ℝ} {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) :
    shellAnn r₁ R m ⊆ annC r₁ R := fun z hz =>
  ⟨by linarith [hz.1, hm 2], by linarith [hz.2, hm 3]⟩

/-- An upper bound `G z u u ≤ C ‖u‖²`, `C > 0`, on a compact set. -/
theorem exists_upper (hG : ContDiff ℝ 4 G) {S : Set E3} (hS : IsCompact S) :
    ∃ C > 0, ∀ z ∈ S, ∀ u, G z u u ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := exists_c4_bound hG hS
  refine ⟨B + 1, by linarith, fun z hz u => ?_⟩
  have h0 : ‖G z‖ ≤ B := by
    have := hB z hz 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero] at this
  calc G z u u ≤ ‖G z u u‖ := Real.le_norm_self _
    _ ≤ ‖G z u‖ * ‖u‖ := (G z u).le_opNorm u
    _ ≤ ‖G z‖ * ‖u‖ * ‖u‖ := by gcongr; exact (G z).le_opNorm u
    _ ≤ (B + 1) * ‖u‖ ^ 2 := by nlinarith [norm_nonneg u, norm_nonneg (G z)]

/-- **`shell_classBridge`'s convexity from `hrest`'s**, with an explicit constant: if
`κ ‖v‖² ≤ sphereForm G z v` on tangent vectors for `r₁ ≤ ‖z‖ ≤ R` (`r₁ > 0`) and
`G z u u ≤ C ‖u‖²` there, then `(κ/(R C)) |d‖·‖| G(u,u) ≤ Hess_G ‖·‖ (u, u)` on tangent `u`. -/
theorem hconv_of_sphereForm {r₁ R κ C : ℝ} (hr₁ : 0 < r₁) (hκ : 0 < κ) (hC : 0 < C)
    (hconv : ∀ z : E3, r₁ ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3, inner ℝ z v = 0 →
      κ * ‖v‖ ^ 2 ≤ sphereForm G z v)
    (hup : ∀ z ∈ annC r₁ R, ∀ u, G z u u ≤ C * ‖u‖ ^ 2) :
    ∀ z ∈ annC r₁ R, ∀ u, fderiv ℝ (fun y : E3 => ‖y‖) z u = 0 →
      κ / (R * C) * ‖fderiv ℝ (fun y : E3 => ‖y‖) z‖ * G z u u ≤
        hessG G (fun y : E3 => ‖y‖) z u u := by
  intro z hz u hu
  have hn : 0 < ‖z‖ := hr₁.trans_le hz.1
  have hz0 : z ≠ 0 := norm_pos_iff.1 hn
  rw [fderiv_norm_eq_zero_iff hz0] at hu
  rw [norm_fderiv_norm hz0, mul_one, hessG_norm_tangent hz0 hu]
  have h1 := hconv z hz.1 hz.2 u hu
  have h2 := hup z hz u
  have hu2 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  -- `κ/(R C) · G(u,u) ≤ κ ‖u‖²/R ≤ κ ‖u‖²/‖z‖ ≤ sphereForm/‖z‖`
  have hA : κ / (R * C) * G z u u ≤ κ / R * ‖u‖ ^ 2 := by
    have : κ / (R * C) * G z u u ≤ κ / (R * C) * (C * ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (div_nonneg hκ.le (mul_pos (hn.trans_le hz.2) hC).le)
    calc _ ≤ _ := this
      _ = κ / R * ‖u‖ ^ 2 := by field_simp
  have hB : κ / R * ‖u‖ ^ 2 ≤ κ / ‖z‖ * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hκ.le hn hz.2) hu2
  have hC' : κ / ‖z‖ * ‖u‖ ^ 2 ≤ ‖z‖⁻¹ * sphereForm G z u := by
    rw [div_mul_eq_mul_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hn.le)
  linarith

end Bridge

/-! ## The classes `Kof m` -/

section Kof

variable {G : Form3D}

/-- The 5d class over a chart class: weight `r = 0`, the flat witness's launch cutoff `χ₁` (the
choice of `ShellBumpWitness3D.Kb'`). -/
def liftClass (G : Form3D) (K : TensorChartClass3D.ChartClass) : LocalInjectivity3D.ChartClass where
  toChartClass := K
  G := G
  r := 0
  χ := TensorChartClassWitness3D.χ₁
  χ_ne_zero := ⟨1 / 2, by norm_num, fun lam hlam =>
    (TensorChartClassWitness3D.χ₁_ne_zero_iff lam).2 (abs_lt.2 hlam)⟩
  Λχ := 1 / 2
  χ_supp := fun lam h => ((TensorChartClassWitness3D.χ₁_ne_zero_iff lam).1 h).le

/-- **The classes of a curved `G` (Kof row of REMAINING_INPUTS 1a).** For `G` `C⁴` and a smooth
metric whose spheres are uniformly convex in `hrest`'s form (`κ ‖v‖² ≤ sphereForm G z v` on tangent
`v`, `r₁ ≤ ‖z‖ ≤ R`, `r₁ > 0`), there are ONE depth `d ∈ (0, 1]`, constants `κ' > 0`, `c_G > 0`
and a family `Kof` such that for every margin vector `m > 0` with room (`r₁ + m₂ ≤ R − m₃`):
`Kof m` has `r = 0`, `κmin = κ'`, `cG = c_G`, `rlo = r₁ + m₂`, `rhi = R − m₃`, depth `d`, and
holds every cap `(O, r, d, G)` with collar `shellCollar r₁ R m`, foliation `shellXt R`, for every
level `r` in the margin class of `sphereMarg d r₁ R`. `d` does not depend on `m`: it is fixed from
`G` by `d ≤ κ' c_G r₁ / 2`, which gives the class's d-ceiling for every `m` at once. -/
theorem exists_kof (σ : ShellScalings) (hG : ContDiff ℝ 4 G)
    (hGm : ThinCapDefs3D.SmoothMetric G) {r₁ R κ : ℝ} (hr₁ : 0 < r₁) (hRp : 0 < R)
    (hκ : 0 < κ)
    (hconv : ∀ z : E3, r₁ ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3, inner ℝ z v = 0 →
      κ * ‖v‖ ^ 2 ≤ sphereForm G z v) :
    ∃ d > 0, d ≤ 1 ∧ ∃ κ' > 0, ∃ cG > 0, ∃ Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass,
      ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → r₁ + m 2 ≤ R - m 3 →
        (Kof m).r = 0 ∧ (Kof m).κmin = κ' ∧ (Kof m).cG = cG ∧ (Kof m).rlo = r₁ + m 2 ∧
        (Kof m).rhi = R - m 3 ∧ (Kof m).dlo = d ∧ (Kof m).dhi = d ∧ (Kof m).G = G ∧
        (Kof m).l₂ = σ.l₂ ∧ (Kof m).ηbar = min (m 2 / 2) (m 3 / (2 * σ.l₂)) ∧
        ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m →
          (Kof m).Mem O r d G (shellCollar r₁ R m) (shellXt R) := by
  classical
  obtain ⟨cG, hcG, hcoer⟩ := exists_coercive hGm (isCompact_annC r₁ R)
  obtain ⟨C, hC, hup⟩ := exists_upper hG (isCompact_annC r₁ R)
  set κ' := κ / (R * C) with hκ'
  have hκ'0 : 0 < κ' := by positivity
  set d := min 1 (κ' * cG * r₁ / 2) with hd
  have hd0 : 0 < d := lt_min one_pos (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdc : d ≤ κ' * cG * r₁ / 2 := min_le_right _ _
  have hconvκ := hconv_of_sphereForm hr₁ hκ hC hconv hup
  have hex : ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → r₁ + m 2 ≤ R - m 3 →
      ∃ K : TensorChartClass3D.ChartClass, K.rlo = r₁ + m 2 ∧ K.rhi = R - m 3 ∧ K.dlo = d ∧
        K.dhi = d ∧ K.l₂ = σ.l₂ ∧ K.m₄ = m 1 ∧ K.ηbar = min (m 2 / 2) (m 3 / (2 * σ.l₂)) ∧
        K.κmin = κ' ∧ K.cG = cG ∧
        ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m →
          K.Mem O r d G (shellCollar r₁ R m) (shellXt R) := by
    intro m hm hle
    have hceil : d / ((1 + d) * (r₁ + m 2)) < κ' * cG := by
      have hpos : 0 < (1 + d) * (r₁ + m 2) := by have := hm 2; positivity
      have hge : r₁ ≤ (1 + d) * (r₁ + m 2) := by nlinarith [hm 2]
      rw [div_lt_iff₀ hpos]
      have : κ' * cG * r₁ ≤ κ' * cG * ((1 + d) * (r₁ + m 2)) :=
        mul_le_mul_of_nonneg_left hge (by positivity)
      nlinarith [mul_pos hκ'0 hcG]
    exact shell_classBridge_of_consts σ hd0 hd1 hr₁.le hG hGm hm hle hκ'0 hcG
      (fun z hz u => hcoer z (shellAnn_subset_annC hm hz) u)
      (fun z hz u hu => hconvκ z (shellAnn_subset_annC hm hz) u hu) hceil
  refine ⟨d, hd0, hd1, κ', hκ'0, cG, hcG, fun m =>
    if h : (∀ i, 0 < m i) ∧ r₁ + m 2 ≤ R - m 3 then liftClass G (hex m h.1 h.2).choose
    else TensorChartClassWitness3D.K₁', fun m hm hle => ?_⟩
  have h : (∀ i, 0 < m i) ∧ r₁ + m 2 ≤ R - m 3 := ⟨hm, hle⟩
  simp only [dif_pos h]
  obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, h9, h10⟩ := (hex m hm hle).choose_spec
  exact ⟨rfl, h8, h9, h1, h2, h3, h4, rfl, h5, h7, h10⟩

end Kof

/-! ## `ShellRest` from the rung inputs, for every `G` with `hrest`'s hypotheses -/

/-- **`hrest` reduced to the rung inputs and a cap split, for every curved `G`.** For `G`
smooth, `C⁴`, with uniformly convex spheres in `hrest`'s form on `τlo ≤ ‖z‖ ≤ R` (implied by
the hypothesis `hrest` receives, which has no upper bound on `‖z‖`), `M` any subset of
`closedBall 0 R₀`, `0 ≤ R₀ < R`, and `τlo ≤ r₁ < r₀`:
there are one depth `d` and classes `Kof` (those of `exists_kof`, constants exported) such that
`ShellRest` holds as soon as the five rung inputs (`RungOpen Kof`) and a cap split for the
margins `sphereMarg d r₁ R` and the levels `[r₀, (R₀+R)/2]` are given. Every other field of
`ShellRest` is proved here, for every such `G`. -/
theorem shellRest_of_rungs (σ : ShellScalings) {G : Form3D} (hGm : ThinCapDefs3D.SmoothMetric G)
    (hG : ContDiff ℝ 4 G) {τlo r₁ r₀ R R₀ : ℝ} (hτ : 0 < τlo) (hτ₁ : τlo ≤ r₁) (hr : r₁ < r₀)
    (h0 : 0 ≤ R₀) (hR : R₀ < R) (hr₀R : r₀ ≤ (R₀ + R) / 2)
    (hκ : ∃ κ > 0, ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3, inner ℝ z v = 0 →
      κ * ‖v‖ ^ 2 ≤ sphereForm G z v)
    {M : Set E3} (hM : M ⊆ Metric.closedBall 0 R₀) (f : E3 → Sym6) :
    ∃ d > 0, d ≤ 1 ∧ ∃ κ' > 0, ∃ cG > 0, ∃ Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass,
      (∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → r₁ + m 2 ≤ R - m 3 →
        (Kof m).r = 0 ∧ (Kof m).κmin = κ' ∧ (Kof m).cG = cG ∧ (Kof m).rlo = r₁ + m 2 ∧
        (Kof m).rhi = R - m 3 ∧ (Kof m).dlo = d ∧ (Kof m).dhi = d ∧ (Kof m).G = G ∧
        (Kof m).l₂ = σ.l₂ ∧ (Kof m).ηbar = min (m 2 / 2) (m 3 / (2 * σ.l₂)) ∧
        ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m →
          (Kof m).Mem O r d G (shellCollar r₁ R m) (shellXt R)) ∧
      ∀ O : RungOpen Kof,
        CapSplit (shellDataOf (G := G) M h0 hR hM) Kof O.Nt
            (colC (shellDataOf (G := G) M h0 hR hM)) (sphereMarg d r₁ R) Prod.fst
            (levC (shellDataOf (G := G) M h0 hR hM) r₀) →
          ShellRest ℝ (Fin 4) Unit r₀ R G M f := by
  obtain ⟨κ, hκ0, hκv⟩ := hκ
  obtain ⟨d, hd0, hd1, κ', hκ', cG, hcG, Kof, hK⟩ :=
    exists_kof σ hG hGm (hτ.trans_le hτ₁) (h0.trans_lt hR) hκ0
    (fun z hz hzR v hv => hκv z (hτ₁.trans hz) hzR v hv)
  exact ⟨d, hd0, hd1, κ', hκ', cG, hcG, Kof, hK, fun O Sp =>
    curved_shellRest _ hGm O f hd0 (hτ.le.trans hτ₁) hr hr₀R Sp⟩

end MathlibExt.Analysis.Scattering.ShellRestCurved3D
