/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.CollarAssembly3D
public import MathlibExt.Analysis.Scattering.ScatPoincare3D
public import MathlibExt.Analysis.Scattering.PotentialsKilled3D
public import MathlibExt.Analysis.Scattering.ScatStarSolBoxNorms3D
public import MathlibExt.Analysis.Scattering.TensorChartClass3D
public import MathlibExt.Analysis.Scattering.GraphLimitLocalZero3D

/-!
# Local injectivity on one cap (tensor rigidity rung 5d): statement and coupling core

This file states rung 5d of the curved 3D tensor rigidity theorem: the local injectivity of the
geodesic ray transform on symmetric 2-tensors, modulo potentials, on one lens cap of the polar cap
chart (`PolarCapScatChart3D.polarCapChart`). The theorem and the coupling argument behind it are
due to Stefanov, Uhlmann and Vasy (local and global rigidity, and the solenoidal-gauge coupling
with a cutoff). As far as we know this is the first formal statement of that local step for
2-tensors on a curved chart; nothing here claims more.

## What is proved here, and what is named

* `coupling_core`: the abstract absorption step `P ≤ (C/W) Z`, `Z ≤ C' P`, `C C' < W ⇒ P = 0`,
  with the control `coupling_fails_at_threshold` (`W = C C'` leaves `P = 1`).
* `BF_conj`: the base-point-weighted transform of the conjugated field `u = e^{-F/x} f` is
  `e^{-F/x(z)}` times the plain ray integral `rayI f` of the ORIGINAL field `f` (fix F5).
* `ChartClass`: the bounded class of polar-cap charts (fixes F8, F10; the class holds only the
  `η → 0` limits of the margins), and `ChartClass.Mem`.
* The named hypotheses of route (b) (`RULING_FLOW_2010`): `StarSolBound`, `NormalUpperBound`,
  `HZero`, `ClosedRangePot`, `NormalKernelCoV`, stated here as Props over the class, all about
  ONE normal-operator family `Nt` and ONE box-norm system `Bx`. `LateralSectorCollar` and
  `ChartClassBounds` (owner "Shrink collar charts") are not stated yet.
* `clmKillsPotSpace` and `normalKillsPot_of_kernelCoV` (item B2): `N` kills every potential.
* The headline Prop `LocalInjectivity`.

Nothing in this file proves `LocalInjectivity`; that is the rest of rung 5d.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate ContDiff
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (polarCapChart s₀ Ψ xc Form3D)
open MathlibExt.Analysis.Scattering.ScatStarSolBoxNorms3D
open MathlibExt.Analysis.Scattering.ScatKorn3D (symD)
open MathlibExt.Analysis.Scattering.ScatCollarPoincare3D (continuous_unsym)

namespace MathlibExt.Analysis.Scattering.LocalInjectivity3D

/-! ## The coupling core -/

/-- **Coupling core.** `P = ‖ψ g₂‖`, `Z = ‖v₂‖_Z + ‖g₂‖_Z` on the support of `∇ψ`. Step 3 gives
`P ≤ (C/W) Z` and step 4 gives `Z ≤ C' P`; once the cutoff width beats the product of the two
constants, `ψ g₂ = 0`. -/
theorem coupling_core {P Z C C' W : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C) (hW : 0 < W)
    (h3 : P ≤ C / W * Z) (h4 : Z ≤ C' * P) (hWbig : C * C' < W) : P = 0 := by
  have h3' : P * W ≤ C * Z := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hW] at h3; exact h3
  have h4' : C * Z ≤ C * (C' * P) := mul_le_mul_of_nonneg_left h4 hC
  nlinarith

/-- **Control (threshold).** At `W = C C'` the two bounds do not force `P = 0`. -/
theorem coupling_fails_at_threshold :
    ∃ P Z C C' W : ℝ, 0 ≤ P ∧ 0 ≤ C ∧ 0 < W ∧ P ≤ C / W * Z ∧ Z ≤ C' * P ∧ C * C' = W ∧
      P ≠ 0 :=
  ⟨1, 1, 1, 1, 1, by norm_num⟩

/-! ## The ray integral of the original field -/

section Ray

variable {ch : ScatChart} (fam : CurveFamily ch)

/-- The plain ray integral of the ORIGINAL field `f` along the curve from `(z, lam, θ)`:
`∫ 1_Ω(γ t) ⟪γ̇ ⊗ γ̇, f(γ t)⟫ dt`. -/
def rayI (f : E3 → Sym6) (z : E3) (lam θ : ℝ) : ℂ :=
  ∫ t : ℝ, ch.region.indicator (fun _ => (1 : ℂ)) (fam.γ z lam θ t) *
    ⟪symPair (fam.vel z lam θ t), f (fam.γ z lam θ t)⟫_ℂ

/-- The conjugated field `u = e^{-F/x} f`. -/
def conjDown (ch : ScatChart) (F : ℝ) (f : E3 → Sym6) (y : E3) : Sym6 :=
  ((rexp (-F / ch.x y) : ℝ) : ℂ) • f y

/-- **F5.** `B_F u = e^{-F/x(z)} · I f` for `u = e^{-F/x} f`: the hypothesis `I f = 0` of rung 5d
on the original field is the hypothesis `B_F u = 0` of the normal operator. -/
theorem BF_conj (F : ℝ) (f : E3 → Sym6) (z : E3) (lam θ : ℝ) :
    fam.BF F (conjDown ch F f) z lam θ = ((rexp (-F / ch.x z) : ℝ) : ℂ) * rayI fam f z lam θ := by
  unfold CurveFamily.BF rayI conjDown
  rw [← integral_const_mul]
  congr 1
  ext t
  rw [inner_smul_right]
  have he : rexp (F / ch.x (fam.γ z lam θ t) - F / ch.x z) * rexp (-F / ch.x (fam.γ z lam θ t)) =
      rexp (-F / ch.x z) := by
    rw [← Real.exp_add]; congr 1; ring
  have he' : ((rexp (F / ch.x (fam.γ z lam θ t) - F / ch.x z) : ℝ) : ℂ) *
      ((rexp (-F / ch.x (fam.γ z lam θ t)) : ℝ) : ℂ) = ((rexp (-F / ch.x z) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, he]
  calc _ = ch.region.indicator (fun _ => (1 : ℂ)) (fam.γ z lam θ t) *
        (((rexp (F / ch.x (fam.γ z lam θ t) - F / ch.x z) : ℝ) : ℂ) *
          ((rexp (-F / ch.x (fam.γ z lam θ t)) : ℝ) : ℂ)) *
        ⟪symPair (fam.vel z lam θ t), f (fam.γ z lam θ t)⟫_ℂ := by ring
    _ = _ := by rw [he']; ring

/-- `I f = 0` on the whole family implies `B_F u = 0` on the whole family. -/
theorem BF_conj_eq_zero {F : ℝ} {f : E3 → Sym6} (hI : ∀ z lam θ, rayI fam f z lam θ = 0)
    (z : E3) (lam θ : ℝ) : fam.BF F (conjDown ch F f) z lam θ = 0 := by
  rw [BF_conj, hI, mul_zero]

end Ray

/-! ## The chart class -/

/-- **The 5d class `K`**: the shared chart class `TensorChartClass3D.ChartClass` (CHART_CLASS.md,
one definition for 5d, the uniform chart constants, the layer step and the end theorem), plus
the two ANALYTIC parameters of 5d's statement: the weight `r` of `μ_r` and the launch cutoff `χ`
in `lam` (nonzero near `lam = 0`), and ONE metric `G` (CHART_METRIC, 2027-01-01): every chart of
the class has `c.G = K.G` (`ChartAt.metric_eq`). So the class constants of 5d's inputs
(`HZero`, `StarSolBound`, `NormalUpperBound`, `NormalKernelCoV`) are uniform over the charts of
one metric only; the end theorem fixes `G` before it picks the class, so it is unchanged. Every
other chart field (ranges, scalings, lateral room, metric bounds, convexity, margins) is the
shared class's. -/
structure ChartClass extends TensorChartClass3D.ChartClass where
  /-- The one metric of the class's charts. -/
  G : Form3D
  /-- `G` is `C⁴` (REVIEW_1798_DELTA W2: available before any chart is chosen). -/
  G_smooth : ContDiff ℝ 4 G
  /-- `G` is a smooth metric: symmetric and coercive at every point (W2). -/
  G_metric : MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmoothMetric G
  /-- The weight exponent of `μ_r`. -/
  r : ℝ
  /-- The launch cutoff in `lam`. -/
  χ : ℝ → ℝ
  χ_ne_zero : ∃ ε > 0, ∀ lam ∈ Ioo (-ε) ε, χ lam ≠ 0
  /-- A bound on the launch parameters the cutoff sees (FAMILY_PLAN (c′)). -/
  Λχ : ℝ
  /-- The cutoff vanishes for `|lam| > Λχ`: only small normal launches enter (Uhlmann–Vasy's small
  `λ̃`), the ones whose geodesics leave the region without reaching `x = 0`. -/
  χ_supp : ∀ lam, χ lam ≠ 0 → |lam| ≤ Λχ

/-- **A chart of the class at height `η`**: a member cap (with the collar `Ucol` of its closed
chart region and its foliation `xt`, as the shared class's `Mem` takes them; `Mem.metric` is the
`SmoothMetric` that `polarCapChart` needs), `0 < η` with `0 < s₀`, and the polar cap chart with
`η₂′ = l₂ η`. -/
structure ChartAt (K : ChartClass) where
  O : E3 ≃ₗᵢ[ℝ] E3
  rr : ℝ
  d : ℝ
  G : Form3D
  Ucol : Set E3
  xt : E3 → ℝ
  η : ℝ
  mem : K.Mem O rr d G Ucol xt
  /-- The chart's metric is the class's. -/
  metric_eq : G = K.G
  η_pos : 0 < η
  s₀_pos : 0 < s₀ rr d η

namespace ChartAt

variable {K : ChartClass} (c : ChartAt K)

/-- The polar cap chart of `c`, with `η₂′ = l₂ η`. -/
def ch : ScatChart := polarCapChart c.O c.rr c.d c.η (K.l₂ * c.η) c.G c.s₀_pos c.mem.metric

/-- The cap `M` (the `rr`-ball, pulled back by `Ψ`). -/
def M : Set E3 := {w | ‖Ψ c.O c.rr c.d c.η w‖ ≤ c.rr}

/-- The collar `𝒞 = Ω₂ \ M`. -/
def collar : Set E3 := c.ch.region \ c.M

/-- **The lateral cut set** `U_lat = Ω₂ ∩ {‖Ψ‖ < r + (l₂ − λ_w/3) η}` (RULING_LATERAL §2): the
region cut in sphere levels, a margin `λ_w η / 3` below the free lateral sphere
`‖Ψ‖ = r + l₂ η`. `(★sol′)` is stated on it (`StarSolBound`), since on the whole region it is
false: a potential `dsF v` with `v` supported near the lateral sphere, where no box sees it, has
`N u = 0` and box divergence `0`. -/
def Ulat : Set E3 := c.ch.region ∩ {w | ‖Ψ c.O c.rr c.d c.η w‖ < c.rr + (K.l₂ - K.lw / 3) * c.η}

end ChartAt

/-! ## Box norms

The box norms (ruling 6.1) and the operator forms `StarSolBoundOn`, `NormalUpperBoundOn` are 4f-D's
(`ScatStarSolBoxNorms3D`, imported unchanged), so the named hypotheses below match theirs by
`Iff.rfl`. -/

/-! ## The chart-level objects -/

/-! ## The cutoff identities

`dsF (χ v) = χ dsF v + sym(dχ ⊗ v)` (`PotentialsCutoff3D.dsF_smul`) moves a cutoff across the weak
divergence: `δ_F (χ u) = χ δ_F u - (dχ) ⌟ u` on test one-forms. For a weakly solenoidal `u` this is
`δ_F (χ u) = -(dχ) ⌟ u`, an `L²` one-form, which is what `HZero` reads (step 3). -/

section Cutoff

variable (ch : ScatChart)

/-- The contraction `(a ⌟ U)_j = Σ_i a_i U_ij` of a real covector with a symmetric tensor. -/
def contrV (a : Fin 3 → ℝ) (u : Sym6) : Vec3C :=
  WithLp.toLp 2 fun j => ∑ i, (a i : ℂ) * unsym u i j

theorem inner_symD_eq_contrV (a : Fin 3 → ℝ) (b : Vec3C) (u : Sym6) :
    ⟪u, toSym6 (symD fun i j => (a i : ℂ) * b j)⟫_ℂ = ⟪contrV a u, b⟫_ℂ := by
  have hsym : ∀ i j, symD (fun i j => (a i : ℂ) * b j) i j =
      symD (fun i j => (a i : ℂ) * b j) j i := fun i j => by simp only [symD]; ring
  rw [← inner_conj_symm, inner_toSym6 _ hsym]
  simp only [contrV, PiLp.inner_apply, RCLike.inner_apply', Fin.sum_univ_three, symD, map_add,
    map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_conj]
  rw [unsym_symm u 1 0, unsym_symm u 2 0, unsym_symm u 2 1]
  ring

/-- **Cutoff identity, pointwise.** `⟪χ g, dsF v⟫ = ⟪g, dsF (χ v)⟫ - ⟪(dχ) ⌟ g, v⟫`. -/
theorem inner_smul_dsF (F : ℝ) {χ : E3 → ℝ} {v : E3 → Vec3C} {z : E3} (hz : z ∈ ch.region)
    (hχ : DifferentiableAt ℝ χ z) (hv : DifferentiableAt ℝ v z) (g : Sym6) :
    ⟪(χ z : ℂ) • g, ch.dsF F v z⟫_ℂ = ⟪g, ch.dsF F (fun y => (χ y : ℂ) • v y) z⟫_ℂ -
      ⟪contrV (fun i => fderiv ℝ χ z (ch.frame z i)) g, v z⟫_ℂ := by
  rw [PotentialsCutoff3D.dsF_smul ch F hz hχ hv, inner_add_right, inner_smul_left,
    inner_smul_right, inner_symD_eq_contrV, Complex.conj_ofReal]
  ring

/-- **Cutoff identity, integrated.** For `P = χ u` in `L²_F` and a test one-form `v`,
`∫ ⟪P, dsF v⟫ = ∫ ⟪u, dsF (χ v)⟫ - ∫ ⟪(dχ) ⌟ u, v⟫`. -/
theorem integral_cutoff (F r : ℝ) {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) {u P : ch.L2F r}
    (hP : (P : E3 → Sym6) =ᵐ[ch.measureF r] fun z => (χ z : ℂ) • (u : E3 → Sym6) z)
    {v : E3 → Vec3C} (hv : ch.IsTestField v) :
    ∫ z, ⟪(P : E3 → Sym6) z, ch.dsF F v z⟫_ℂ ∂ch.measureF r =
      ∫ z, ⟪(u : E3 → Sym6) z, ch.dsF F (fun y => (χ y : ℂ) • v y) z⟫_ℂ ∂ch.measureF r -
      ∫ z, ⟪contrV (fun i => fderiv ℝ χ z (ch.frame z i)) ((u : E3 → Sym6) z), v z⟫_ℂ
        ∂ch.measureF r := by
  obtain ⟨hvs, hvc, hvr⟩ := hv
  have hχc : ContDiff ℝ ∞ fun y => (χ y : ℂ) := Complex.ofRealCLM.contDiff.comp hχ
  have hw : ContDiff ℝ ∞ fun y => (χ y : ℂ) • v y := hχc.smul hvs
  have hwc : HasCompactSupport fun y => (χ y : ℂ) • v y :=
    HasCompactSupport.smul_left (f := fun y => (χ y : ℂ)) hvc
  have hwr : tsupport (fun y => (χ y : ℂ) • v y) ⊆ ch.region :=
    (tsupport_smul_subset_right _ _).trans hvr
  have m1 := PotentialsDensity3D.memLp_dsF ch F r (hvs.of_le (by simp)) hvc hvr
  have m2 := PotentialsDensity3D.memLp_dsF ch F r (hw.of_le (by simp)) hwc hwr
  have hA : Integrable (fun z => ⟪(P : E3 → Sym6) z, ch.dsF F v z⟫_ℂ) (ch.measureF r) :=
    (L2.integrable_inner P (m1.toLp _)).congr
      (by filter_upwards [m1.coeFn_toLp] with z hz; rw [hz])
  have hB : Integrable (fun z => ⟪(u : E3 → Sym6) z,
      ch.dsF F (fun y => (χ y : ℂ) • v y) z⟫_ℂ) (ch.measureF r) :=
    (L2.integrable_inner u (m2.toLp _)).congr
      (by filter_upwards [m2.coeFn_toLp] with z hz; rw [hz])
  have hC : ∫ z, ⟪contrV (fun i => fderiv ℝ χ z (ch.frame z i)) ((u : E3 → Sym6) z), v z⟫_ℂ
      ∂ch.measureF r = (∫ z, ⟪(u : E3 → Sym6) z, ch.dsF F (fun y => (χ y : ℂ) • v y) z⟫_ℂ
        ∂ch.measureF r) - ∫ z, ⟪(P : E3 → Sym6) z, ch.dsF F v z⟫_ℂ ∂ch.measureF r := by
    rw [← integral_sub hB hA]
    refine integral_congr_ae ?_
    filter_upwards [hP, PotentialsCutoff3D.ae_mem_region ch r] with z hz hzr
    rw [hz, inner_smul_dsF ch F hzr (hχ.differentiable (by simp) z)
      (hvs.differentiable (by simp) z)]
    ring
  rw [hC]; ring

/-- The contraction is bounded: `‖a ⌟ u‖ ≤ 3 A ‖u‖` when `|a_i| ≤ A`. -/
theorem norm_contrV_le {a : Fin 3 → ℝ} {A : ℝ} (ha : ∀ i, |a i| ≤ A) (u : Sym6) :
    ‖contrV a u‖ ≤ 3 * A * ‖u‖ := by
  set b := contrV a u
  have hA : 0 ≤ A := (abs_nonneg _).trans (ha 0)
  have h1 : ‖b‖ ^ 2 ≤ ‖u‖ * (3 * (A * ‖b‖)) := by
    have hb : (‖b‖ ^ 2 : ℝ) = RCLike.re ⟪b, b⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hb, ← inner_symD_eq_contrV]
    refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left (PotentialsCutoff3D.norm_toSym6_symD_le
      fun i => by simpa using ha i) (norm_nonneg _)
  rcases (norm_nonneg b).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

theorem continuous_contrV : Continuous fun p : (Fin 3 → ℝ) × Sym6 => contrV p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  exact continuous_finsetSum _ fun i _ =>
    (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_unsym i j).comp continuous_snd)

/-- A test one-form cut off by a smooth `χ` is a test one-form. -/
theorem isTestField_smul {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) {v : E3 → Vec3C}
    (hv : ch.IsTestField v) : ch.IsTestField fun y => (χ y : ℂ) • v y :=
  ⟨(Complex.ofRealCLM.contDiff.comp hχ).smul hv.1,
    HasCompactSupport.smul_left (f := fun y => (χ y : ℂ)) hv.2.1,
    (tsupport_smul_subset_right _ _).trans hv.2.2⟩

/-- The contraction of a cutoff's frame derivatives with an `L²_F` tensor is `L²_F`. -/
theorem memLp_contrV (r : ℝ) {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) {A : ℝ}
    (hA : ∀ z i, |fderiv ℝ χ z (ch.frame z i)| ≤ A) (u : ch.L2F r) :
    MemLp (fun z => contrV (fun i => fderiv ℝ χ z (ch.frame z i)) ((u : E3 → Sym6) z)) 2
      (ch.measureF r) := by
  have ha : Continuous fun z i => fderiv ℝ χ z (ch.frame z i) := continuous_pi fun i =>
    (hχ.continuous_fderiv (by simp)).clm_apply (ch.contDiff_frame i).continuous
  refine (Lp.memLp u).of_le_mul (c := 3 * A)
    (continuous_contrV.comp_aestronglyMeasurable
      (ha.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable u))) ?_
  exact Eventually.of_forall fun z => norm_contrV_le (hA z) _

end Cutoff

section ChartObjects

variable {K : ChartClass} (c : ChartAt K)

/-- One-form functionals: the weak divergence `δ_F u` and the `L²` one-forms live here, as
functionals on test one-forms. -/
abbrev Funct := (E3 → Vec3C) → ℂ

/-- The weak conjugated divergence `δ_F u : v ↦ ⟪u, dsF v⟫` (its `μ_r`-adjoint, M4 / ruling 4), as a
distribution: it reads test one-forms only, and is `0` on every other `v`. -/
def divF (F : ℝ) (u : c.ch.L2F K.r) : Funct := by
  classical exact fun v =>
    if c.ch.IsTestField v then ∫ z, ⟪(u : E3 → Sym6) z, c.ch.dsF F v z⟫_ℂ ∂c.ch.measureF K.r else 0

/-- `L²` one-forms as functionals: `h ↦ (v ↦ ∫ ⟪h, v⟫ dμ_r)` on test one-forms, `0` elsewhere. -/
def embOne (h : c.ch.L2F1 K.r) : Funct := by
  classical exact fun v =>
    if c.ch.IsTestField v then ∫ z, ⟪(h : E3 → Vec3C) z, v z⟫_ℂ ∂c.ch.measureF K.r else 0

/-- **Cutoff divergence (step 3).** If `u` is weakly solenoidal (`δ_F u = 0` on test one-forms)
and `P = χ u`, then `δ_F P = -(dχ) ⌟ u`, read as the `L²` one-form `-h` with `h =ᵐ (dχ) ⌟ u`. -/
theorem divF_cutoff (F : ℝ) {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) {u P : c.ch.L2F K.r}
    (hsol : ∀ w, c.ch.IsTestField w → divF c F u w = 0)
    (hP : (P : E3 → Sym6) =ᵐ[c.ch.measureF K.r] fun z => (χ z : ℂ) • (u : E3 → Sym6) z)
    {h : c.ch.L2F1 K.r}
    (hh : (h : E3 → Vec3C) =ᵐ[c.ch.measureF K.r]
      fun z => contrV (fun i => fderiv ℝ χ z (c.ch.frame z i)) ((u : E3 → Sym6) z)) :
    divF c F P = embOne c (-h) := by
  funext v
  by_cases hv : c.ch.IsTestField v
  · have h0 := hsol _ (isTestField_smul c.ch hχ hv)
    simp only [divF, embOne, hv, isTestField_smul c.ch hχ hv, ite_true] at h0 ⊢
    rw [integral_cutoff c.ch F K.r hχ hP hv, h0, zero_sub]
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hh, Lp.coeFn_neg h] with z hz hz'
    rw [hz', Pi.neg_apply, inner_neg_left, hz]
  · simp only [divF, embOne, hv, ite_false]

/-- The admissible set of `(★sol′)`: support in `{x < δ₀} ∩ U`. -/
def admSet (U : Set E3) (δ₀ : ℝ) : Set (c.ch.L2F K.r) :=
  {u | ∀ᵐ z ∂c.ch.measureF K.r, z ∉ {w | c.ch.x w < δ₀} ∩ U → (u : E3 → Sym6) z = 0}

end ChartObjects

/-! ## Geodesic on the region, for launches in the cutoff's support (FAMILY_PLAN (c′)) -/

/-- **Geodesic on the region, for launches in `S`** (the (c′) restatement, FAMILY_PLAN §2,
REVIEW_FAMILY_PLAN_SECOND). For `lam ∈ S` the velocity is continuous, and the frame geodesic ODE
`vel' = -Γ(vel, vel)` holds at every time the curve is in `D` (`TrueFam` takes `D` = the region;
a consumer that reads the curve further out, REVIEW_FAMILY_PLAN_SECOND A5, asks for a larger `D`).
On a polar cap chart no family
satisfies `IsGeodesic` together with the launch condition (the frame vanishes at `x = 0`, which
inward geodesics reach), so this is the form the true family can meet. -/
def IsGeodesicOn {ch : ScatChart} (fam : CurveFamily ch) (S : Set ℝ) (D : Set E3) : Prop :=
  ∀ z lam θ, lam ∈ S → Continuous (fam.vel z lam θ) ∧
    ∀ t, fam.γ z lam θ t ∈ D → HasDerivAt (fam.vel z lam θ)
      (WithLp.toLp 2 fun k => -∑ i, ∑ j, ch.Γ (fam.γ z lam θ t) k i j *
        fam.vel z lam θ t i * fam.vel z lam θ t j) t

/-- A geodesic family is geodesic on the region for every launch set. -/
theorem isGeodesicOn_of_isGeodesic {ch : ScatChart} {fam : CurveFamily ch} (hg : fam.IsGeodesic)
    (S : Set ℝ) (D : Set E3) : IsGeodesicOn fam S D := fun z lam θ _ =>
  ⟨continuous_iff_continuousAt.2 fun t => (hg z lam θ t).continuousAt, fun t _ => hg z lam θ t⟩

/-- **Gauge annihilation on a curved chart, region form.** If the family is geodesic on the region
for launches in `S` on a set `D ⊇ region` (`IsGeodesicOn S D`), `BF` kills `dsF v` for a test
one-form `v` at each
`(z, lam, θ)` with `lam ∈ S` whose curve leaves `tsupport v` for large `|t|`: the integrand is
`e^{-F/x(z)} d/dt ⟨γ̇, e^{F/x} v⟩(γ t)`. Off `tsupport v` (which lies in the region) the primitive
vanishes near `t`, so the ODE is needed only while the curve is in the region. -/
theorem BF_dsF_eq_zero_on {ch : ScatChart} (fam : CurveFamily ch) {S : Set ℝ} {D : Set E3}
    (hg : IsGeodesicOn fam S D) (hD : ch.region ⊆ D) (F : ℝ) {v : E3 → Vec3C}
    (hv : ch.IsTestField v) {z : E3} {lam θ : ℝ} (hlam : lam ∈ S)
    (hexit : ∃ T, ∀ t, T < |t| → fam.γ z lam θ t ∉ tsupport v) :
    fam.BF F (ch.dsF F v) z lam θ = 0 := by
  obtain ⟨T, hT⟩ := hexit
  set γ := fam.γ z lam θ with hγ
  set vel := fam.vel z lam θ with hvel
  set w : E3 → Vec3C := fun y => ((rexp (F / ch.x y) : ℝ) : ℂ) • v y with hw
  have hwk : ∀ k, ContDiff ℝ 1 fun y => w y k := ch.contDiff_conjField F hv
  have hwd : ∀ k, Differentiable ℝ fun y => w y k := fun k => (hwk k).differentiable one_ne_zero
  have hγd : ∀ t, HasDerivAt γ (∑ i, vel t i • ch.frame (γ t) i) t := fam.hasDerivAt_γ z lam θ
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγd t).continuousAt
  have hvc : Continuous vel := (hg z lam θ hlam).1
  have hvk : ∀ i, Continuous fun t => vel t i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hvc
  -- the primitive and its derivative
  set acc : Fin 3 → ℝ → ℝ := fun k t => -∑ i, ∑ j, ch.Γ (γ t) k i j * vel t i * vel t j with hacc
  set f : ℝ → ℂ := fun t => ∑ k, ((vel t k : ℝ) : ℂ) * w (γ t) k with hf
  set f' : ℝ → ℂ := fun t => ∑ k, (((acc k t : ℝ) : ℂ) * w (γ t) k +
    ((vel t k : ℝ) : ℂ) * fderiv ℝ (fun y => w y k) (γ t) (∑ i, vel t i • ch.frame (γ t) i))
    with hf'
  -- off `tsupport v` both vanish
  have hw0 : ∀ y ∉ tsupport v, ∀ k, w y k = 0 := fun y hy k =>
    (ch.conjField_eventually_zero F hy k).self_of_nhds
  have hdw0 : ∀ y ∉ tsupport v, ∀ k, fderiv ℝ (fun y => w y k) y = 0 := fun y hy k => by
    rw [(ch.conjField_eventually_zero F hy k).fderiv_eq]; simp
  have hf'0 : ∀ t, γ t ∉ tsupport v → f' t = 0 := fun t ht => by
    simp [hf', hw0 _ ht, hdw0 _ ht]
  have hf0 : ∀ t, γ t ∉ tsupport v → f t = 0 := fun t ht => by simp [hf, hw0 _ ht]
  have hderiv : ∀ t, HasDerivAt f (f' t) t := fun t => by
    by_cases hts : γ t ∈ tsupport v
    · refine HasDerivAt.fun_sum fun k _ => ?_
      have h1 : HasDerivAt (fun t => vel t k) (acc k t) t := by
        exact (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
          ((hg z lam θ hlam).2 t (hD (hv.2.2 hts)))
      exact h1.ofReal_comp.mul ((hwd k (γ t)).hasFDerivAt.comp_hasDerivAt t (hγd t))
    · have hev : f =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
        filter_upwards [hγc.continuousAt.eventually_mem
          ((isClosed_tsupport v).isOpen_compl.mem_nhds hts)] with s hs
        exact hf0 s hs
      rw [hf'0 t hts]
      exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev
  have hcs : ∀ g : ℝ → ℂ, (∀ t, γ t ∉ tsupport v → g t = 0) → HasCompactSupport g :=
    fun g hg0 => HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T)) fun t ht => by
      refine hg0 t (hT t ?_)
      by_contra h
      exact ht (abs_le.1 (not_lt.1 h))
  have hwc : ∀ k, Continuous fun t => w (γ t) k := fun k => (hwk k).continuous.comp hγc
  have hfc : Continuous f := continuous_finsetSum _ fun k _ =>
    (Complex.continuous_ofReal.comp (hvk k)).mul (hwc k)
  have hf'c : Continuous f' := by
    refine continuous_finsetSum _ fun k _ => ?_
    have hΓ : ∀ i j, Continuous fun t => ch.Γ (γ t) k i j := fun i j =>
      (ch.contDiff_Γ k i j).continuous.comp hγc
    have hacc_c : Continuous (acc k) := (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ((hΓ i j).mul (hvk i)).mul (hvk j)).neg
    have hdir : Continuous fun t => ∑ i, vel t i • ch.frame (γ t) i :=
      continuous_finsetSum _ fun i _ =>
        (hvk i).smul (((ch.contDiff_frame i).continuous).comp hγc)
    exact ((Complex.continuous_ofReal.comp hacc_c).mul (hwc k)).add
      ((Complex.continuous_ofReal.comp (hvk k)).mul
        ((((hwk k).continuous_fderiv one_ne_zero).comp hγc).clm_apply hdir))
  have hint := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (hf'c.integrable_of_hasCompactSupport (hcs f' hf'0))
    (hfc.integrable_of_hasCompactSupport (hcs f hf0))
  -- the integrand is `e^{-F/x(z)} f'`
  have hpt : ∀ t, ch.region.indicator (fun _ => (1 : ℂ)) (γ t) *
      ((rexp (F / ch.x (γ t) - F / ch.x z) : ℝ) : ℂ) *
      ⟪symPair (vel t), ch.dsF F v (γ t)⟫_ℂ = ((rexp (-F / ch.x z) : ℝ) : ℂ) * f' t := by
    intro t
    by_cases hp : γ t ∈ tsupport v
    swap
    · rw [ch.dsF_eq_zero_of_notMem F hp, hf'0 t hp]; simp
    rw [indicator_of_mem (hv.2.2 hp), one_mul]
    have hsym := ch.dsym_symm w (γ t)
    simp only [ScatChart.dsF, ← hw, inner_smul_right, symPair]
    rw [inner_toSym6 (fun i j => ((vel t i * vel t j : ℝ) : ℂ)) (fun i j => by rw [mul_comm])]
    simp only [unsym_toSym6 hsym, Complex.conj_ofReal]
    have hex : rexp (F / ch.x (γ t) - F / ch.x z) * rexp (-F / ch.x (γ t)) =
        rexp (-F / ch.x z) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [hf', map_sum, map_smul, Complex.real_smul]
    simp only [hacc, ScatChart.dsym, ScatChart.frameD, ScatChart.Γs, Fin.sum_univ_three]
    rw [← hex]
    push_cast
    ring
  unfold CurveFamily.BF
  exact (integral_congr_ae (Eventually.of_forall hpt)).trans
    (by rw [integral_const_mul, hint, mul_zero])

/-! ## The named hypotheses (route (b), RULING_FLOW_2010), as Props over the class

The true normal operator `N` is the launch-sphere operator at each base point (lane A2, B1). It is
an ARGUMENT `Nt` of every hypothesis below, so they all speak of the same operator; likewise the
box-norm system `Bx`. -/

/-- The weak-escape condition: every curve leaves every compact subset of the region. -/
def Escapes {ch : ScatChart} (fam : CurveFamily ch) : Prop :=
  ∀ L : Set E3, IsCompact L → L ⊆ ch.region → ∀ z lam θ, ∃ T, ∀ t, T < |t| → fam.γ z lam θ t ∉ L

/-- **The launch condition** (REVIEW_1716 S1; END_THEOREM_PLAN 00:50Z/01:00Z, model velocity). The
curve from `(z, λ, θ)` starts with frame velocity `(λ, cos θ, sin θ)` in the scattering frame
`(x²∂_x, x∂_{y₁}, x∂_{y₂})` (the chart's frame, frozen at the base point `z`; Euclidean launch
velocity `D(z)(λ, cos θ, sin θ)`), the velocity of the normal operator's model (#1730), and the
family's cutoff is the class's `χ`. Without this a family launched in one direction only would be
allowed. -/
def Launch {K : ChartClass} {ch : ScatChart} (fam : CurveFamily ch) : Prop :=
  fam.χ = K.χ ∧ ∀ z lam θ, fam.vel z lam θ 0 = WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ]

/-- **Control (S1).** A family satisfying `Launch` is not launched in one direction only: the
launches at `θ = 0` and `θ = π/2` differ. -/
theorem Launch.not_one_direction {K : ChartClass} {ch : ScatChart} {fam : CurveFamily ch}
    (h : Launch (K := K) fam) : ¬ ∃ e : E3, ∀ z lam θ, fam.vel z lam θ 0 = e := by
  rintro ⟨e, he⟩
  have h0 := (h.2 0 0 0).symm.trans (he 0 0 0)
  have h1 := (h.2 0 0 (π / 2)).symm.trans (he 0 0 (π / 2))
  have h2 := congrArg (fun v : E3 => v 1) (h0.trans h1.symm)
  simp at h2

/-- The weak-escape condition for launches in `S`: those curves leave every compact subset of the
region. -/
def EscapesOn {ch : ScatChart} (fam : CurveFamily ch) (S : Set ℝ) : Prop :=
  ∀ L : Set E3, IsCompact L → L ⊆ ch.region → ∀ z lam θ, lam ∈ S →
    ∃ T, ∀ t, T < |t| → fam.γ z lam θ t ∉ L

/-- **Single arc for launches in `S`** (RULING_1805_NT_SECOND, #1799 `famG_geodesic_interval`):
between any two times at which the curve is in `D`, it solves the frame geodesic ODE at EVERY
time, in or out of `D`. So a curve that leaves `D` comes back to it only along a geodesic path. -/
def SingleArcOn {ch : ScatChart} (fam : CurveFamily ch) (S : Set ℝ) (D : Set E3) : Prop :=
  ∀ z lam θ, lam ∈ S → ∀ t₁ t₂, fam.γ z lam θ t₁ ∈ D → fam.γ z lam θ t₂ ∈ D → ∀ s ∈ Icc t₁ t₂,
    HasDerivAt (fam.vel z lam θ)
      (WithLp.toLp 2 fun k => -∑ i, ∑ j, ch.Γ (fam.γ z lam θ s) k i j *
        fam.vel z lam θ s i * fam.vel z lam θ s j) s

/-- A geodesic family is a single arc for every launch set. -/
theorem singleArcOn_of_isGeodesic {ch : ScatChart} {fam : CurveFamily ch} (hg : fam.IsGeodesic)
    (S : Set ℝ) (D : Set E3) : SingleArcOn fam S D := fun z lam θ _ _ _ _ _ s _ => hg z lam θ s

/-- **The former true-family conditions** (geodesic for ALL times and launches, escaping compacts,
launched by `Launch`). Kept as the red control of the restatement: on a polar cap chart it is
empty (no-go, FAMILY_PLAN §0), so every statement `∀ fam, TrueFamAll K fam → …` would be vacuous
there. -/
def TrueFamAll (K : ChartClass) {ch : ScatChart} (fam : CurveFamily ch) : Prop :=
  fam.IsGeodesic ∧ Escapes fam ∧ Launch (K := K) fam

/-- **The true-family conditions** (restatement (c′), FAMILY_PLAN §2, REVIEW_FAMILY_PLAN_SECOND
A1-A4): for launches `lam` in the support of the class's cutoff `χ`, the curve is geodesic while it
is in the region (`IsGeodesicOn`) and leaves every compact subset of the region (`EscapesOn`); every
launch satisfies `Launch`. Only those launches enter the normal operator (it carries `χ(lam)²`).
Those curves are also a single arc (`SingleArcOn`, RULING_1805_NT_SECOND): they do not come back
to the region along a non-geodesic path, since `starSol` and `normalUpper` range over every such
family. -/
def TrueFam (K : ChartClass) {ch : ScatChart} (fam : CurveFamily ch) : Prop :=
  IsGeodesicOn fam (Function.support K.χ) ch.region ∧ EscapesOn fam (Function.support K.χ) ∧
    Launch (K := K) fam ∧ SingleArcOn fam (Function.support K.χ) ch.region

/-- The former conditions imply the new ones. -/
theorem TrueFamAll.trueFam {K : ChartClass} {ch : ScatChart} {fam : CurveFamily ch}
    (h : TrueFamAll K fam) : TrueFam K fam :=
  ⟨isGeodesicOn_of_isGeodesic h.1 _ _, fun L hL hLr z lam θ _ => h.2.1 L hL hLr z lam θ, h.2.2,
    singleArcOn_of_isGeodesic h.1 _ _⟩

/-- The family of normal operators, one per chart, weight `F` and curve family. -/
abbrev NormalOps (K : ChartClass) :=
  ∀ (c : ChartAt K) (_F : ℝ) (_fam : CurveFamily c.ch), c.ch.L2F K.r →L[ℂ] c.ch.L2F K.r

/-- **The box data of a chart at weight `F`** (supplied by 4f; #1729 instantiates it with
`W = ι → Hm1F F`, `B = boxNormsL2`, `div = deltaBox D` for the extended `L² → H⁻¹_F` operators
`D j = φ_j δ_F` of `DivL2Extension3D`). `div` is `δ_F` on `L²` tensors and `one` the same map on
`L²` one-forms; `compat` says both read the weak divergence: if `δ_F u` is the one-form `h` as a
distribution (`divF u = embOne h`), then `div u = one h`. Both cut AFTER the divergence:
`div u j ↔ φ_j δ_F u` and `one h j ↔ φ_j h` (cutting first, `δ_F(φ_j u)`, would make `compat` false
by the commutator `∇φ_j ⌟ u`). Step 3 needs exactly this, to turn
`divF_cutoff` into a bound by `HZero`. -/
structure BoxData {K : ChartClass} (c : ChartAt K) (F : ℝ) where
  ι : Type
  W : Type
  B : BoxNorms ι (c.ch.L2F K.r) W
  div : c.ch.L2F K.r → W
  one : c.ch.L2F1 K.r → W
  compat : ∀ u h, divF c F u = embOne c h → div u = one h

/-- **Step 3's divergence, in the box data.** For weakly solenoidal `u` and `P = χ u`, the box
divergence of `P` is the box image of the one-form `-h`, `h =ᵐ (dχ) ⌟ u` (`divF_cutoff` and
`compat`); `HZero` then bounds it by `(√Λ/F) ‖h‖`. -/
theorem BoxData.div_cutoff {K : ChartClass} {c : ChartAt K} {F : ℝ} (D : BoxData c F)
    {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) {u P : c.ch.L2F K.r}
    (hsol : ∀ w, c.ch.IsTestField w → divF c F u w = 0)
    (hP : (P : E3 → Sym6) =ᵐ[c.ch.measureF K.r] fun z => (χ z : ℂ) • (u : E3 → Sym6) z)
    {h : c.ch.L2F1 K.r}
    (hh : (h : E3 → Vec3C) =ᵐ[c.ch.measureF K.r]
      fun z => contrV (fun i => fderiv ℝ χ z (c.ch.frame z i)) ((u : E3 → Sym6) z)) :
    D.div P = D.one (-h) :=
  D.compat P (-h) (divF_cutoff c F hχ hsol hP hh)

/-- The box data of every chart of the class, at every weight. -/
abbrev BoxSystem (K : ChartClass) :=
  ∀ (c : ChartAt K) (F : ℝ), BoxData c F

/-- **NormalKernelCoV K Nt** (lane A2, B1): `N u(z)` is an integral over launches at `z` of the
curve data of `u`, so it vanishes when the transform of a representative vanishes on every curve.
(The kernel identity itself, by main's change of variables, is what B1 proves; this is the
consequence 5d uses.)

Quantifiers (C1): `∃ F₀, ∀ F ≥ F₀, ∃ η₁`, as the other four inputs. The cap height may depend on
`F`: the kernel bound of #1788 holds only for `t ≲ 1/√F`. -/
def NormalKernelCoV (K : ChartClass) (Nt : NormalOps K) : Prop :=
  ∃ F₀ : ℝ, ∀ F, F₀ ≤ F → ∃ η₁ > 0, ∀ c : ChartAt K, c.η ≤ η₁ →
    ∀ fam : CurveFamily c.ch, TrueFam K fam →
    ∀ (u : c.ch.L2F K.r) (g : E3 → Sym6), (u : E3 → Sym6) =ᵐ[c.ch.measureF K.r] g →
      (∀ z lam θ, K.χ lam ≠ 0 → fam.BF F g z lam θ = 0) → Nt c F fam u = 0

/-- `NormalKernelCoV` at one chart and one `F`: the form the step-1 lemmas take. -/
def NormalKernelCoVAt (K : ChartClass) (Nt : NormalOps K) (c : ChartAt K) (F : ℝ) : Prop :=
  ∀ fam : CurveFamily c.ch, TrueFam K fam →
    ∀ (u : c.ch.L2F K.r) (g : E3 → Sym6), (u : E3 → Sym6) =ᵐ[c.ch.measureF K.r] g →
      (∀ z lam θ, K.χ lam ≠ 0 → fam.BF F g z lam θ = 0) → Nt c F fam u = 0

/-- **NormalKillsPot K Nt** (B2, this rung): `N` kills every potential, i.e. the closure in `L2F`
of `dsF` of test fields (so all of `dsF '' Dom`). Proved below from `NormalKernelCoV`. -/
def NormalKillsPot (K : ChartClass) (Nt : NormalOps K) : Prop :=
  ∃ F₀ : ℝ, ∀ F, F₀ ≤ F → ∃ η₁ > 0, ∀ c : ChartAt K, c.η ≤ η₁ →
    ∀ fam : CurveFamily c.ch, TrueFam K fam → ∀ p ∈ c.ch.potSpace F K.r, Nt c F fam p = 0

/-- **ClosedRangePot K** (3d, #1712): `u - solProj u` is a graph-norm limit of `dsF` of test fields
of the chart region (`v ∈ Dom`), with `‖v‖ ≤ C_Q ‖u‖`. -/
def ClosedRangePot (K : ChartClass) : Prop :=
  ∃ F₀ : ℝ, ∀ F, F₀ ≤ F → ∃ η₁ > 0, ∃ CQ : ℝ, ∀ c : ChartAt K, c.η ≤ η₁ →
    ∀ u : c.ch.L2F K.r,
    ∃ (w : ℕ → E3 → Vec3C) (v : E3 → Vec3C), (∀ n, c.ch.IsTestField (w n)) ∧
      Tendsto (fun n => eLpNorm (w n - v) 2 (c.ch.measureF K.r)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (c.ch.dsF F (w n) -
        ((u - c.ch.solProj F K.r u : c.ch.L2F K.r) : E3 → Sym6)) 2 (c.ch.measureF K.r))
        atTop (𝓝 0) ∧
      eLpNorm v 2 (c.ch.measureF K.r) ≤ ENNReal.ofReal CQ * ENNReal.ofReal ‖u‖

/-! ## The slab cutoff and the Combes–Thomas hypothesis (step 4, slab piece)

The slab cutoff is `ψ_x = ψ₀((x - η - t)/w)` with `t = λ_t η`, `w = λ_w η` (SETTLE_M1_M2, option
(d)): `ψ_x = 1` on `{x ≤ η + t} ⊇ M`, and `∇ψ_x` lives in the slab `{η + t ≤ x ≤ η + t + w}` of
#1692's outer collar. `CTInstanceDsF` is the slab bound that 5a (Combes–Thomas for `dsF`, thread
"Instantiate Combes–Thomas for dsF") and 5b give together: for a graph-norm limit `v₂` of test
fields whose `p = lim dsF (w n)` is weakly solenoidal off `M`, the slab mass of `(v₂, p)` is bounded
by the `ψ_x`-weighted mass of `p` off `M`, with `C` uniform in `η ≤ η₁`. It is a named
hypothesis until that thread lands. -/

/-- A slab profile: smooth, `1` on `(-∞, 0]`, `0` on `[1, ∞)`, values in `[0, 1]`. -/
def SlabProfile (ψ₀ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ₀ ∧ (∀ s ≤ 0, ψ₀ s = 1) ∧ (∀ s, 1 ≤ s → ψ₀ s = 0) ∧ ∀ s, ψ₀ s ∈ Icc (0 : ℝ) 1

/-- The slab cutoff `ψ_x z = ψ₀((x z - η - λ_t η)/(λ_w η))`. -/
def ChartAt.psiX {K : ChartClass} (c : ChartAt K) (ψ₀ : ℝ → ℝ) (z : E3) : ℝ :=
  ψ₀ ((c.ch.x z - c.η - K.lt * c.η) / (K.lw * c.η))

/-- The slab `{η + t ≤ x ≤ η + t + w}` in the region. -/
def ChartAt.slab {K : ChartClass} (c : ChartAt K) : Set E3 :=
  c.ch.region ∩ {z | c.η + K.lt * c.η ≤ c.ch.x z ∧ c.ch.x z ≤ c.η + K.lt * c.η + K.lw * c.η}

/-- **CTInstanceDsF K** (5a + 5b on the slab; thread "Instantiate Combes–Thomas for dsF"). -/
def CTInstanceDsF (K : ChartClass) : Prop :=
  ∃ η₁ > 0, ∃ F₀, ∀ F ≥ F₀, ∀ ψ₀, SlabProfile ψ₀ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ c : ChartAt K, c.η ≤ η₁ →
    ∀ (w : ℕ → E3 → Vec3C) (v₂ : E3 → Vec3C) (p : E3 → Sym6),
      (∀ n, c.ch.IsTestField (w n)) →
      Tendsto (fun n => eLpNorm (w n - v₂) 2 (c.ch.measureF K.r)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (c.ch.dsF F (w n) - p) 2 (c.ch.measureF K.r)) atTop (𝓝 0) →
      (∀ φ, c.ch.IsTestField φ → Disjoint (tsupport φ) c.M →
        ∫ z, ⟪p z, c.ch.dsF F φ z⟫_ℂ ∂c.ch.measureF K.r = 0) →
      ∫⁻ z in c.slab, (‖v₂ z‖ₑ ^ 2 + ‖p z‖ₑ ^ 2) ∂c.ch.measureF K.r ≤
        ENNReal.ofReal C *
          ∫⁻ z in c.ch.region \ c.M, ‖((c.psiX ψ₀ z : ℝ) : ℂ) • p z‖ₑ ^ 2 ∂c.ch.measureF K.r

/-- **StarSolBound K Bx Nt** (4f): `(★sol′)` for the true `N` on `{x < δ₀} ∩ U_lat` (the lateral cut
set `ChartAt.Ulat`, not all of `Ω₂`: see the control below), uniformly on the class: `C` and `δ₀`
depend on the class and `F` only. The box system must reach the level `r + (l₂ − λ_w/3) η` inside
the region (box unit `b ≤ λ_w / (3 (1 + l₂))`, stated on the cover side). -/
def StarSolBound (K : ChartClass) (Bx : BoxSystem K) (Nt : NormalOps K) : Prop :=
  ∃ F₀ : ℝ, ∀ F, F₀ ≤ F → ∃ η₁ > 0, ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ c : ChartAt K, c.η ≤ η₁ →
    ∀ fam : CurveFamily c.ch, TrueFam K fam →
    StarSolBoundOn (Bx c F).B (fun u => ‖u‖) (Nt c F fam) (Bx c F).div (admSet c c.Ulat) C δ₀

/-! ### Control for the lateral cut (RULING_LATERAL §1)

`StarSolBound` reads only fields of `admSet c c.Ulat`, and those vanish a.e. on the lateral strip
`{‖Ψ‖ ≥ r + (l₂ − λ_w/3) η}`, where the counterexample `u = dsF v` of the ruling lives. The old set
`admSet c c.ch.region` does not force this (gate plant: restating `admSet_Ulat_zero_of_level` with
`c.ch.region` must fail). -/

/-- **The lateral strip is cut.** A field of `admSet c c.Ulat δ₀` vanishes a.e. where
`‖Ψ‖ ≥ r + (l₂ − λ_w/3) η`. -/
theorem admSet_Ulat_zero_of_level {K : ChartClass} (c : ChartAt K) {δ₀ : ℝ} {u : c.ch.L2F K.r}
    (hu : u ∈ admSet c c.Ulat δ₀) :
    ∀ᵐ z ∂c.ch.measureF K.r, c.rr + (K.l₂ - K.lw / 3) * c.η ≤ ‖Ψ c.O c.rr c.d c.η z‖ →
      (u : E3 → Sym6) z = 0 := by
  filter_upwards [hu] with z hz hlev
  exact hz fun h => absurd h.2.2 (not_lt.2 hlev)

/-- The new admissible set is a subset of the old one (`U_lat ⊆ Ω₂`), so `StarSolBound` is
weaker than the statement on the whole region. -/
theorem admSet_Ulat_subset {K : ChartClass} (c : ChartAt K) (δ₀ : ℝ) :
    admSet c c.Ulat δ₀ ⊆ admSet c c.ch.region δ₀ := by
  intro u hu
  change ∀ᵐ z ∂c.ch.measureF K.r, _ at hu ⊢
  filter_upwards [hu] with z hz hnot
  exact hz fun h => hnot ⟨h.1, h.2.1⟩

/-- **NormalUpperBound K Bx Nt** (4f-U): `‖N u‖_{H¹_box} ≤ C_U ‖u‖`, uniformly in the number of
boxes and on the class. -/
def NormalUpperBound (K : ChartClass) (Bx : BoxSystem K) (Nt : NormalOps K) : Prop :=
  ∃ F₀ : ℝ, ∀ F, F₀ ≤ F → ∃ η₁ > 0, ∃ CU : ℝ, ∀ c : ChartAt K, c.η ≤ η₁ →
    ∀ fam : CurveFamily c.ch, TrueFam K fam →
    NormalUpperBoundOn (Bx c F).B (fun u => ‖u‖) (Nt c F fam) CU

/-- **HZero K Bx** (Hodge rung; ruling 6.2, H-zero with `c = 1` plus overlap `Λ`): on `L²`
one-forms `h`, `‖h‖_{H⁻¹_box} ≤ (√Λ / F) ‖h‖`. This is `HZeroOn` of `ScatStarSolBoxNorms3D` read on
the image of the box data's `one`. -/
def HZero (K : ChartClass) (Bx : BoxSystem K) : Prop :=
  ∃ F₀ : ℝ, ∀ F, F₀ ≤ F → ∃ η₁ > 0, ∃ Λ : ℝ, ∀ c : ChartAt K, c.η ≤ η₁ → ∀ h : c.ch.L2F1 K.r,
    (Bx c F).B.hm1Box ((Bx c F).one h) ≤ ENNReal.ofReal (Real.sqrt Λ / F) * ENNReal.ofReal ‖h‖

/-! ### B2: `NormalKernelCoV` gives `NormalKillsPot` -/

/-- **CLMKillsPotSpace.** A continuous linear map on `L2F r`, into any normed space, that
vanishes on the class of `dsF v` for every test field `v` vanishes on all of `potSpace` (the
`L2F`-closure). -/
theorem clmKillsPotSpace {ch : ScatChart} {F r : ℝ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] (T : ch.L2F r →L[ℂ] Y)
    (hT : ∀ v, ch.IsTestField v → ∀ f : ch.L2F r,
      (f : E3 → Sym6) =ᵐ[ch.measureF r] ch.dsF F v → T f = 0)
    {p : ch.L2F r} (hp : p ∈ ch.potSpace F r) : T p = 0 := by
  have hle : ch.potSpace F r ≤ LinearMap.ker (T : ch.L2F r →ₗ[ℂ] Y) := by
    refine Submodule.topologicalClosure_minimal _ ?_ T.isClosed_ker
    refine Submodule.span_le.2 ?_
    rintro f ⟨v, hv, hf⟩
    exact hT v hv f hf
  exact hle hp

/-- **B2.** Per-curve FTC along the geodesic family (`BF_dsF_eq_zero_on`, which needs the geodesic
equation while the curve is in the region and the escape of compacts, both only for launches with
`χ lam ≠ 0`) kills the transform of `dsF v` at those launches for every test field `v`;
`NormalKernelCoV` (whose premise reads only those launches) turns that into `N [dsF v] = 0`, and
`clmKillsPotSpace` (N is a CLM on `L2F`) extends it to the closure. -/
theorem normalKillsPot_of_kernelCoV {K : ChartClass} {Nt : NormalOps K}
    (h : NormalKernelCoV K Nt) : NormalKillsPot K Nt := by
  obtain ⟨F₀, h⟩ := h
  refine ⟨F₀, fun F hF => ?_⟩
  obtain ⟨η₁, hη₁, h⟩ := h F hF
  refine ⟨η₁, hη₁, fun c hc fam hfam p hp => ?_⟩
  have hg := hfam.1
  have hesc := hfam.2.1
  refine clmKillsPotSpace (Nt c F fam) (fun v hv f hf => ?_) hp
  exact h c hc fam hfam f _ hf fun z lam θ hlam =>
    BF_dsF_eq_zero_on fam hg subset_rfl F hv hlam (hesc _ hv.2.1 hv.2.2 z lam θ hlam)

/-! ## Step 1: the solenoidal part is killed too -/

/-- `u - solProj u` lies in `potSpace` (the potentials are closed, so `potSpaceᗮᗮ = potSpace`). -/
theorem sub_solProj_mem (ch : ScatChart) (F r : ℝ) (u : ch.L2F r) :
    u - ch.solProj F r u ∈ ch.potSpace F r := by
  have h := Submodule.sub_starProjection_mem_orthogonal (K := (ch.potSpace F r)ᗮ) u
  have hc : IsClosed (ch.potSpace F r : Set (ch.L2F r)) :=
    Submodule.isClosed_topologicalClosure _
  rw [Submodule.orthogonal_orthogonal_eq_closure, hc.submodule_topologicalClosure_eq] at h
  exact h

/-- **Step 1, N-form.** If `N u = 0`, then `N` kills the solenoidal part too (B2 on `u - f_s`).
This is the form the headline takes: its data is `N u = 0` for the `L²` class `u`, so it applies to
residuals that are only classes (layer stripping, #1718). -/
theorem step1_sol_killed_N {K : ChartClass} {Nt : NormalOps K} {c : ChartAt K} {F : ℝ}
    (h : NormalKernelCoVAt K Nt c F) (fam : CurveFamily c.ch)
    (hfam : TrueFam K fam) (u : c.ch.L2F K.r) (hN : Nt c F fam u = 0) :
    Nt c F fam (c.ch.solProj F K.r u) = 0 := by
  have hp : Nt c F fam (u - c.ch.solProj F K.r u) = 0 := by
    have hg := hfam.1
    have hesc := hfam.2.1
    refine clmKillsPotSpace (Nt c F fam) (fun v hv f' hf' => ?_) (sub_solProj_mem c.ch F K.r u)
    exact h fam hfam f' _ hf' fun z lam θ hlam =>
      BF_dsF_eq_zero_on fam hg subset_rfl F hv hlam (hesc _ hv.2.1 hv.2.2 z lam θ hlam)
  rw [map_sub, hN, zero_sub, neg_eq_zero] at hp
  exact hp

/-- **Step 1.** If the ray integral of the original field `f` vanishes on the family, then
`N u = 0` for `u = [e^{-F/x} f]`, and `N f_s = 0` for its solenoidal part `f_s = solProj u`
(`N` kills `u - f_s ∈ potSpace` by B2). -/
theorem step1_sol_killed {K : ChartClass} {Nt : NormalOps K} {c : ChartAt K} {F : ℝ}
    (h : NormalKernelCoVAt K Nt c F) (fam : CurveFamily c.ch)
    (hfam : TrueFam K fam) {f : E3 → Sym6}
    (hI : ∀ z lam θ, K.χ lam ≠ 0 → rayI fam f z lam θ = 0)
    (u : c.ch.L2F K.r)
    (hu : (u : E3 → Sym6) =ᵐ[c.ch.measureF K.r] conjDown c.ch F f) :
    Nt c F fam u = 0 ∧ Nt c F fam (c.ch.solProj F K.r u) = 0 := by
  have hN : Nt c F fam u = 0 := h fam hfam u _ hu fun z lam θ hlam => by
    rw [BF_conj fam F f z lam θ, hI z lam θ hlam, mul_zero]
  exact ⟨hN, step1_sol_killed_N h fam hfam u hN⟩

/-! ## Step 3: `(★sol′)` on the cut-off field, in real numbers -/

/-- **Step 3, norm chain.** Let `P = ψ g₂` be admissible for `(★sol′)`, with
`‖N P‖_{H¹_box} = ‖N a‖_{H¹_box}` for `a = ∇ψ ⊙ v₂` (since `N g₂ = 0` and `N` kills the potential
part) and `δ_F P = ι b` for `b = ∇ψ ⌟ g₂` (since `δ_F g₂ = 0`). Then `NormalUpperBound` and `HZero`
give `‖P‖ ≤ C (C_U ‖a‖ + (√Λ/F) ‖b‖)`. Generic in the spaces. -/
theorem step3_bound {ι V W H : Type*} (B : BoxNorms ι V W) (nrm : V → ℝ) (N : V → V)
    (δF : V → W) (adm : ℝ → Set V) {C δ₀ CU Λ F : ℝ} (emb : H → W) (nrmH : H → ℝ)
    (hC : 0 ≤ C) (hCU : 0 ≤ CU) (hF : 0 < F)
    (hstar : StarSolBoundOn B nrm N δF adm C δ₀) (hNU : NormalUpperBoundOn B nrm N CU)
    (hHZ : ∀ h, B.hm1Box (emb h) ≤ ENNReal.ofReal (Real.sqrt Λ / F) * ENNReal.ofReal (nrmH h))
    {P a : V} {b : H} (hP : P ∈ adm δ₀) (hNa : B.h1Box (N P) = B.h1Box (N a))
    (hδb : δF P = emb b) (ha : 0 ≤ nrm a) (hb : 0 ≤ nrmH b) :
    nrm P ≤ C * (CU * nrm a + Real.sqrt Λ / F * nrmH b) := by
  have hq : 0 ≤ Real.sqrt Λ / F := div_nonneg (Real.sqrt_nonneg _) hF.le
  have h1 := hstar P hP
  rw [hNa, hδb] at h1
  have h2 : B.h1Box (N a) + B.hm1Box (emb b) ≤
      ENNReal.ofReal (CU * nrm a + Real.sqrt Λ / F * nrmH b) := by
    rw [ENNReal.ofReal_add (mul_nonneg hCU ha) (mul_nonneg hq hb), ENNReal.ofReal_mul hCU,
      ENNReal.ofReal_mul hq]
    exact add_le_add (hNU a) (hHZ b)
  have h3 : ENNReal.ofReal (nrm P) ≤
      ENNReal.ofReal (C * (CU * nrm a + Real.sqrt Λ / F * nrmH b)) := by
    rw [ENNReal.ofReal_mul hC]
    exact h1.trans (by gcongr)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

/-- **Steps 3 + 4 + coupling, in real numbers.** With the cutoff bounds `‖a‖, ‖b‖ ≤ (Cψ/W) Z`
(`|∇_sc ψ| ≤ Cψ/W`), the collar bound `Z ≤ C' ‖P‖` of step 4, and `W` beyond the threshold,
`‖P‖ = 0`. -/
theorem steps34_zero {ι V W H : Type*} (B : BoxNorms ι V W) (nrm : V → ℝ) (N : V → V)
    (δF : V → W) (adm : ℝ → Set V) {C δ₀ CU Λ F Cψ Wd C' Z : ℝ} (emb : H → W) (nrmH : H → ℝ)
    (hC : 0 ≤ C) (hCU : 0 ≤ CU) (hF : 0 < F) (hCψ : 0 ≤ Cψ) (hWd : 0 < Wd)
    (hstar : StarSolBoundOn B nrm N δF adm C δ₀) (hNU : NormalUpperBoundOn B nrm N CU)
    (hHZ : ∀ h, B.hm1Box (emb h) ≤ ENNReal.ofReal (Real.sqrt Λ / F) * ENNReal.ofReal (nrmH h))
    {P a : V} {b : H} (hP : P ∈ adm δ₀) (hNa : B.h1Box (N P) = B.h1Box (N a))
    (hδb : δF P = emb b) (hP0 : 0 ≤ nrm P) (ha : 0 ≤ nrm a) (hb : 0 ≤ nrmH b)
    (hacut : nrm a ≤ Cψ / Wd * Z) (hbcut : nrmH b ≤ Cψ / Wd * Z) (h4 : Z ≤ C' * nrm P)
    (hWbig : C * (CU + Real.sqrt Λ / F) * Cψ * C' < Wd) : nrm P = 0 := by
  have hq : 0 ≤ Real.sqrt Λ / F := div_nonneg (Real.sqrt_nonneg _) hF.le
  have h3 := step3_bound B nrm N δF adm emb nrmH hC hCU hF hstar hNU hHZ hP hNa hδb ha hb
  have hlin : nrm P ≤ (C * (CU + Real.sqrt Λ / F) * Cψ) / Wd * Z := by
    have e1 : CU * nrm a + Real.sqrt Λ / F * nrmH b ≤ (CU + Real.sqrt Λ / F) * (Cψ / Wd * Z) := by
      nlinarith [mul_le_mul_of_nonneg_left hacut hCU, mul_le_mul_of_nonneg_left hbcut hq]
    calc nrm P ≤ C * (CU * nrm a + Real.sqrt Λ / F * nrmH b) := h3
      _ ≤ C * ((CU + Real.sqrt Λ / F) * (Cψ / Wd * Z)) := mul_le_mul_of_nonneg_left e1 hC
      _ = _ := by ring
  exact coupling_core hP0 (by positivity) hWd hlin h4 hWbig

/-! ## Step 5's local lemma on the collar -/

theorem ChartAt.isClosed_M {K : ChartClass} (c : ChartAt K) : IsClosed c.M :=
  isClosed_le (PolarCapScatChart3D.contDiff_Ψ (n := 0)).continuous.norm continuous_const

theorem ChartAt.isOpen_collar {K : ChartClass} (c : ChartAt K) : IsOpen c.collar :=
  c.ch.isOpen_region.sdiff c.isClosed_M

/-- **Step 5, local lemma.** For a graph-norm limit (`w n → v₂`, `dsF (w n) → p` in `L²(μ_r)`, `w n`
test fields), `v₂ = 0` a.e. on the collar `Ω₂ \ M` gives `p = 0` a.e. on the collar. -/
theorem ChartAt.p_zero_on_collar {K : ChartClass} (c : ChartAt K) (F : ℝ)
    {w : ℕ → E3 → Vec3C} {v₂ : E3 → Vec3C} {p : E3 → Sym6} (hw : ∀ n, c.ch.IsTestField (w n))
    (hv : Tendsto (fun n => eLpNorm (w n - v₂) 2 (c.ch.measureF K.r)) atTop (𝓝 0))
    (hp : Tendsto (fun n => eLpNorm (c.ch.dsF F (w n) - p) 2 (c.ch.measureF K.r)) atTop (𝓝 0))
    (hv0 : ∀ᵐ z ∂volume.restrict c.collar, v₂ z = 0) :
    ∀ᵐ z ∂volume.restrict c.collar, p z = 0 :=
  GraphLimitLocalZero3D.ae_eq_zero_of_graph_limit_vol c.ch F K.r c.isOpen_collar sdiff_subset hw
    hv hp hv0

/-! ## The headline -/

/-- **Local injectivity on one cap (rung 5d).** There is `F₀` depending on the class only, and for
every `F ≥ F₀` an `η₀ > 0` depending on the class and `F` (F is fixed BEFORE η: the constants of
`StarSolBound`, `NormalUpperBound` and `δ₀` depend on `F`), such that, on every chart of the class
at height `η ≤ η₀`: if the
original field `f` (supported in `M ∩ Ω₂`, with `u = e^{-F/x} f ∈ L²(μ_r)`) has `N u = 0` for the
true family of the chart (geodesic, escaping compacts, launched with frame velocity
`(λ, cos θ, sin θ)` and the class's cutoff: `TrueFam`), then `f = d^s(e^{F/x} v₂)` on the whole
region `Ω₂` (so `d^s(e^{F/x} v₂) = 0` off `M`), with `v₂` a graph-norm limit of test fields
(`v₂ ∈ Dom`) and `v₂ = 0` a.e. on the collar. In conjugated form: `dsF F (w n) → e^{-F/x} f` on
`Ω₂`. (On `M` from the coupling; on the collar since `v₂ = 0` there and `u = 0` off `M`.)
`v₂` and `p` are `volume`-a.e. strongly measurable (take the `StronglyMeasurable` representative
of each `L²` limit), so the collar, `L²` and Korn statements of the end theorem are about one
function. -/
def LocalInjectivity (K : ChartClass) (Nt : NormalOps K) : Prop :=
  ∃ F₀ : ℝ, ∀ F, F₀ ≤ F → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ c : ChartAt K, c.η ≤ η₀ →
    ∀ fam : CurveFamily c.ch, TrueFam K fam →
    ∀ f : E3 → Sym6, AEStronglyMeasurable f volume →
      (∀ z, z ∉ c.M ∩ c.ch.region → f z = 0) →
      ∀ hmem : MemLp (conjDown c.ch F f) 2 (c.ch.measureF K.r),
      Nt c F fam (hmem.toLp _) = 0 →
      ∃ (w : ℕ → E3 → Vec3C) (v₂ : E3 → Vec3C) (p : E3 → Sym6),
        (∀ n, c.ch.IsTestField (w n)) ∧
        AEStronglyMeasurable v₂ volume ∧ AEStronglyMeasurable p volume ∧
        Tendsto (fun n => eLpNorm (w n - v₂) 2 (c.ch.measureF K.r)) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (c.ch.dsF F (w n) - p) 2 (c.ch.measureF K.r)) atTop (𝓝 0) ∧
        (∀ᵐ z ∂(c.ch.measureF K.r).restrict c.ch.region, p z = conjDown c.ch F f z) ∧
        (∀ᵐ z ∂volume.restrict c.collar, v₂ z = 0)

end MathlibExt.Analysis.Scattering.LocalInjectivity3D
