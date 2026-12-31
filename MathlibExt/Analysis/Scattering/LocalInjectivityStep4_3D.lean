/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.LocalInjectivity3D
public import MathlibExt.Analysis.Scattering.LateralCoverClass3D

/-!
# Step 4 of rung 5d: the lateral cutoff, the lateral piece, and the collar bound `Z ≤ C′ P`

Rung 5d's coupling (Stefanov–Uhlmann–Vasy) cuts the solenoidal part `g₂` off with
`ψ = ψX · ψ_lat`, where `ψX` (`ChartAt.psiX`) cuts in `x` on the outer slab and `ψ_lat` cuts in
`|y|` beyond the lens edge `Y_c` of `LateralCoverClass3D`. Step 4 must bound the collar data
`Z` (the mass of `(v₂, p)` where `ψ` is not constant) by `P² = ∫_collar ‖ψ p‖²` (off `M`,
`g₂ = −p`).

The slab piece is `CTInstanceDsF` (Combes–Thomas for `dsF`, proved for every class in #1753). Its
right side carries `ψX`, not `ψ`. The difference `∫ ψX² (1 − ψ_lat²) ‖p‖²` lives on the lateral
zone `cutZone = collar ∩ {ψX > 0} ∩ {ψ_lat < 1}`, where neither `P` nor the slab measures `p`
(reviewer, 5d/REVIEW_5D_STEP4_DESIGN.md, 22:22Z). So the lateral piece must bound `v₂` AND `p` on
the whole lateral zone:

  `∫_cutZone (‖v₂‖² + ‖p‖²) ≤ C_lat ∫_collar ‖ψ p‖² + θ ∫_slab (‖v₂‖² + ‖p‖²)`,

for every `θ > 0` (the corner error is `O(√η / F)`). That is the named hypothesis
`LateralSectorCollar` below (the sector solenoidal decay of `p` and the two-set corner Poincaré of
`v₂`); it is not proved here.

## Main results

* `ChartAt.Yc`, `ChartAt.psiLat`, `ChartAt.psi`, `ChartAt.cutZone`, `GraphLimitOffM`.
* `LateralSectorCollar K`: the named lateral piece.
* `psiX_sq_le`: on the collar, `‖ψX p‖² ≤ ‖ψ p‖² + 1_cutZone ‖p‖²`.
* `step4_collar_bound`: `CTInstanceDsF K` and `LateralSectorCollar K` give
  `Z_slab + Z_lat ≤ C′ ∫_collar ‖ψ p‖²` (the loop closes with `θ = 1/(2(C_CT + 1))`).

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal InnerProductSpace ContDiff
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D (ynorm)
open MathlibExt.Analysis.Scattering.LateralCoverClass3D (YcOf roomL)

namespace MathlibExt.Analysis.Scattering.LocalInjectivityStep4_3D

variable {K : ChartClass}

/-! ## The lateral cutoff -/

/-- The lens-edge room `Y_c` of the chart (`LateralCoverClass3D.YcOf` at slack `(L − 1) η`):
`|y| ≥ Y_c` lies in the four half-planes that avoid `M` (`lateralCover_class`). -/
def _root_.MathlibExt.Analysis.Scattering.LocalInjectivity3D.ChartAt.Yc
    (c : ChartAt K) : ℝ := YcOf c.rr c.d c.η (roomL K.toChartClass - 1)

/-- The lateral cutoff `ψ_lat z = ψ₁((|y| − Y_c)/Y_c)`: `1` on `|y| ≤ Y_c`, `0` on `|y| ≥ 2 Y_c`
(for a `SlabProfile` `ψ₁`). A function of `|y|` (REVIEW_1762), width `Y_c` (the `√η` scale). -/
def _root_.MathlibExt.Analysis.Scattering.LocalInjectivity3D.ChartAt.psiLat
    (c : ChartAt K) (ψ₁ : ℝ → ℝ) (z : E3) : ℝ :=
  ψ₁ ((ynorm z - c.Yc) / c.Yc)

/-- The coupling cutoff `ψ = ψX · ψ_lat`. -/
def _root_.MathlibExt.Analysis.Scattering.LocalInjectivity3D.ChartAt.psi
    (c : ChartAt K) (ψ₀ ψ₁ : ℝ → ℝ) (z : E3) : ℝ :=
  c.psiX ψ₀ z * c.psiLat ψ₁ z

/-- The lateral zone `collar ∩ {ψX > 0} ∩ {ψ_lat < 1}`: where `ψX` is on and `ψ_lat` has
started to cut, including the part beyond `ψ_lat`'s support. -/
def _root_.MathlibExt.Analysis.Scattering.LocalInjectivity3D.ChartAt.cutZone
    (c : ChartAt K) (ψ₀ ψ₁ : ℝ → ℝ) : Set E3 :=
  c.collar ∩ {z | 0 < c.psiX ψ₀ z} ∩ {z | c.psiLat ψ₁ z < 1}

/-- A graph-norm limit whose potential part is weakly solenoidal off `M` (the data of step 4, as
in `CTInstanceDsF`). -/
def GraphLimitOffM (c : ChartAt K) (F : ℝ) (w : ℕ → E3 → Vec3C) (v₂ : E3 → Vec3C)
    (p : E3 → Sym6) : Prop :=
  (∀ n, c.ch.IsTestField (w n)) ∧
    Tendsto (fun n => eLpNorm (w n - v₂) 2 (c.ch.measureF K.r)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (c.ch.dsF F (w n) - p) 2 (c.ch.measureF K.r)) atTop (𝓝 0) ∧
    ∀ φ, c.ch.IsTestField φ → Disjoint (tsupport φ) c.M →
      ∫ z, ⟪p z, c.ch.dsF F φ z⟫_ℂ ∂c.ch.measureF K.r = 0

/-- The collar data on a set: `∫_A (‖v₂‖² + ‖p‖²) dμ_r`. -/
def massOn (c : ChartAt K) (A : Set E3) (v₂ : E3 → Vec3C) (p : E3 → Sym6) : ℝ≥0∞ :=
  ∫⁻ z in A, (‖v₂ z‖ₑ ^ 2 + ‖p z‖ₑ ^ 2) ∂c.ch.measureF K.r

/-- `P² = ∫_collar ‖ψ p‖² dμ_r` (off `M`, `g₂ = −p`). -/
def cutMass (c : ChartAt K) (ψ₀ ψ₁ : ℝ → ℝ) (p : E3 → Sym6) : ℝ≥0∞ :=
  ∫⁻ z in c.collar, ‖((c.psi ψ₀ ψ₁ z : ℝ) : ℂ) • p z‖ₑ ^ 2 ∂c.ch.measureF K.r

/-- `ψX` is continuous (`x` is the global `xc` of the polar cap chart). -/
theorem continuous_psiX (c : ChartAt K) {ψ₀ : ℝ → ℝ} (h₀ : SlabProfile ψ₀) :
    Continuous (c.psiX ψ₀) := by
  have hx : Continuous c.ch.x := (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous
  unfold ChartAt.psiX
  exact h₀.1.continuous.comp (((hx.sub continuous_const).sub continuous_const).div_const _)

/-- `ψ_lat` is continuous. -/
theorem continuous_psiLat (c : ChartAt K) {ψ₁ : ℝ → ℝ} (h₁ : SlabProfile ψ₁) :
    Continuous (c.psiLat ψ₁) := by
  unfold ChartAt.psiLat
  exact h₁.1.continuous.comp
    ((PolarCapCollarGeom3D.continuous_ynorm.sub continuous_const).div_const _)

/-- The lateral zone is open. -/
theorem isOpen_cutZone (c : ChartAt K) {ψ₀ ψ₁ : ℝ → ℝ} (h₀ : SlabProfile ψ₀)
    (h₁ : SlabProfile ψ₁) : IsOpen (c.cutZone ψ₀ ψ₁) :=
  (c.isOpen_collar.inter (isOpen_lt continuous_const (continuous_psiX c h₀))).inter
    (isOpen_lt (continuous_psiLat c h₁) continuous_const)

/-! ## The named lateral piece -/

/-- **LateralSectorCollar K** (named; owner to be set by the coordinator). For every weight
`F ≥ F₀`, every pair of profiles and every `θ > 0` there are `C_lat` and `η₁ > 0` such that on
every chart of the class at height `η ≤ η₁`, every graph-norm limit `(v₂, p)` with `p` weakly
solenoidal off `M` has

  `∫_cutZone (‖v₂‖² + ‖p‖²) ≤ C_lat ∫_collar ‖ψ p‖² + θ ∫_slab (‖v₂‖² + ‖p‖²)`.

The `p` part is a sector (angular) solenoidal decay of `p` away from `M`; the `v₂` part is the
sector Poincaré with the two-set corner bound (collarP/CORNER_CHECK.md). `θ` is arbitrary because
the corner error is `O(√η / F)`; `η₁` may depend on `θ` and `F`. -/
def LateralSectorCollar (K : ChartClass) : Prop :=
  ∃ F₀ : ℝ, ∀ F, F₀ ≤ F → ∀ ψ₀ ψ₁, SlabProfile ψ₀ → SlabProfile ψ₁ → ∀ θ : ℝ, 0 < θ →
    ∃ Clat : ℝ, 0 ≤ Clat ∧ ∃ η₁ > 0, ∀ c : ChartAt K, c.η ≤ η₁ →
    ∀ (w : ℕ → E3 → Vec3C) (v₂ : E3 → Vec3C) (p : E3 → Sym6), GraphLimitOffM c F w v₂ p →
      massOn c (c.cutZone ψ₀ ψ₁) v₂ p ≤
        ENNReal.ofReal Clat * cutMass c ψ₀ ψ₁ p + ENNReal.ofReal θ * massOn c c.slab v₂ p

/-! ## The pointwise split of `ψX` -/

lemma enorm_ofReal_smul_le {t : ℝ} (ht : |t| ≤ 1) (v : Sym6) : ‖((t : ℝ) : ℂ) • v‖ₑ ≤ ‖v‖ₑ := by
  rw [eNorm_smul]
  refine mul_le_of_le_one_left zero_le ?_
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_one.2 ht

/-- **The split.** On the collar, `‖ψX p‖² ≤ ‖ψ p‖² + 1_cutZone ‖p‖²`, for profiles with values
in `[0, 1]`. Off the lateral zone either `ψX = 0` or `ψ_lat = 1`. -/
theorem psiX_sq_le (c : ChartAt K) {ψ₀ ψ₁ : ℝ → ℝ} (h₀ : SlabProfile ψ₀) (h₁ : SlabProfile ψ₁)
    (p : E3 → Sym6) {z : E3} (hz : z ∈ c.collar) :
    ‖((c.psiX ψ₀ z : ℝ) : ℂ) • p z‖ₑ ^ 2 ≤ ‖((c.psi ψ₀ ψ₁ z : ℝ) : ℂ) • p z‖ₑ ^ 2 +
      (c.cutZone ψ₀ ψ₁).indicator (fun z => ‖p z‖ₑ ^ 2) z := by
  have hX := h₀.2.2.2 ((c.ch.x z - c.η - K.lt * c.η) / (K.lw * c.η))
  have hL := h₁.2.2.2 ((ynorm z - c.Yc) / c.Yc)
  change c.psiX ψ₀ z ∈ Icc (0 : ℝ) 1 at hX
  change c.psiLat ψ₁ z ∈ Icc (0 : ℝ) 1 at hL
  by_cases hzL : z ∈ c.cutZone ψ₀ ψ₁
  · rw [indicator_of_mem hzL]
    refine le_add_left ?_
    have h := enorm_ofReal_smul_le (abs_le.2 ⟨by linarith [hX.1], hX.2⟩) (p z)
    exact pow_le_pow_left₀ zero_le h 2
  · rw [indicator_of_notMem hzL, add_zero]
    have hor : c.psiX ψ₀ z = 0 ∨ c.psiLat ψ₁ z = 1 := by
      by_contra h
      push Not at h
      exact hzL ⟨⟨hz, lt_of_le_of_ne hX.1 (Ne.symm h.1)⟩, lt_of_le_of_ne hL.2 h.2⟩
    rcases hor with h | h
    · simp [h]
    · simp [ChartAt.psi, h]

/-! ## Step 4: `Z ≤ C′ P²` -/

lemma lintegral_sq_ne_top {μ : Measure E3} {X : Type*} [NormedAddCommGroup X] {f : E3 → X}
    (hf : MemLp f 2 μ) (A : Set E3) : ∫⁻ z in A, ‖f z‖ₑ ^ 2 ∂μ ≠ ⊤ := by
  rw [CollarKornClosure3D.lintegral_sq_eq (hf.restrict A).aestronglyMeasurable]
  exact ENNReal.pow_ne_top (hf.restrict A).eLpNorm_lt_top.ne

/-- The two limits of a graph-norm limit are in `L²(μ_r)`. -/
theorem memLp_of_graph (c : ChartAt K) {F : ℝ} {w : ℕ → E3 → Vec3C} {v₂ : E3 → Vec3C}
    {p : E3 → Sym6} (h : GraphLimitOffM c F w v₂ p) :
    MemLp v₂ 2 (c.ch.measureF K.r) ∧ MemLp p 2 (c.ch.measureF K.r) := by
  obtain ⟨hw, hv, hp, -⟩ := h
  have hwL : ∀ n, MemLp (w n) 2 (c.ch.measureF K.r) := fun n =>
    GraphLimitLocalZero3D.memLp_testField c.ch K.r (hw n)
  have hDL : ∀ n, MemLp (c.ch.dsF F (w n)) 2 (c.ch.measureF K.r) := fun n =>
    PotentialsDensity3D.memLp_dsF c.ch F K.r ((hw n).1.of_le (by exact_mod_cast le_top))
      (hw n).2.1 (hw n).2.2
  exact ⟨GraphLimitLocalZero3D.memLp_of_tendsto c.ch hwL hv,
    GraphLimitLocalZero3D.memLp_of_tendsto c.ch hDL hp⟩

/-- The collar data of a graph-norm limit is finite on every set. -/
theorem massOn_ne_top (c : ChartAt K) {F : ℝ} {w : ℕ → E3 → Vec3C} {v₂ : E3 → Vec3C}
    {p : E3 → Sym6} (h : GraphLimitOffM c F w v₂ p) (A : Set E3) : massOn c A v₂ p ≠ ⊤ := by
  obtain ⟨hvL, hpL⟩ := memLp_of_graph c h
  unfold massOn
  rw [lintegral_add_left' (hvL.aestronglyMeasurable.restrict.eNorm.pow_const 2)]
  exact ENNReal.add_ne_top.2 ⟨lintegral_sq_ne_top hvL A, lintegral_sq_ne_top hpL A⟩

/-- **The loop.** `Zs ≤ C (P + Zl)`, `Zl ≤ Cl P + θ Zs`, `C θ ≤ 1/2`, `Zs < ∞` give
`Zs + Zl ≤ (2C(1 + Cl) (1 + θ) + Cl) P`. -/
theorem loop_close {Zs Zl P C Cl θ : ℝ≥0∞} (hZs : Zs ≠ ⊤)
    (h1 : Zs ≤ C * (P + Zl)) (h2 : Zl ≤ Cl * P + θ * Zs) (hθ : C * θ ≤ 2⁻¹) :
    Zs + Zl ≤ (2 * (C * (1 + Cl)) * (1 + θ) + Cl) * P := by
  have h3 : Zs ≤ C * (1 + Cl) * P + 2⁻¹ * Zs := by
    calc Zs ≤ C * (P + (Cl * P + θ * Zs)) := h1.trans (by gcongr)
      _ = C * (1 + Cl) * P + (C * θ) * Zs := by ring
      _ ≤ C * (1 + Cl) * P + 2⁻¹ * Zs := by gcongr
  have h4 : Zs ≤ 2 * (C * (1 + Cl) * P) := by
    have hh : 2⁻¹ * Zs ≠ ⊤ := ENNReal.mul_ne_top (by simp) hZs
    have h5 : Zs - 2⁻¹ * Zs ≤ C * (1 + Cl) * P := tsub_le_iff_right.2 h3
    have h6 : Zs - 2⁻¹ * Zs = 2⁻¹ * Zs := by
      rw [ENNReal.sub_eq_of_eq_add hh]
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    rw [h6] at h5
    calc Zs = 2 * (2⁻¹ * Zs) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ 2 * (C * (1 + Cl) * P) := by gcongr
  calc Zs + Zl ≤ Zs + (Cl * P + θ * Zs) := by gcongr
    _ = (1 + θ) * Zs + Cl * P := by ring
    _ ≤ (1 + θ) * (2 * (C * (1 + Cl) * P)) + Cl * P := by gcongr
    _ = (2 * (C * (1 + Cl)) * (1 + θ) + Cl) * P := by ring

/-- **Step 4 (collar bound).** `CTInstanceDsF K` (slab) and `LateralSectorCollar K` (lateral
zone) give, for every `F ≥ F₀` and profiles, a `C′` and `η₁ > 0` with
`Z_slab + Z_lat ≤ C′ ∫_collar ‖ψ p‖²` on every chart at height `η ≤ η₁`. -/
theorem step4_collar_bound (hCT : CTInstanceDsF K) (hLat : LateralSectorCollar K) :
    ∃ F₀ : ℝ, ∀ F, F₀ ≤ F → ∀ ψ₀ ψ₁, SlabProfile ψ₀ → SlabProfile ψ₁ →
      ∃ C' : ℝ, 0 ≤ C' ∧ ∃ η₁ > 0, ∀ c : ChartAt K, c.η ≤ η₁ →
      ∀ (w : ℕ → E3 → Vec3C) (v₂ : E3 → Vec3C) (p : E3 → Sym6), GraphLimitOffM c F w v₂ p →
        massOn c c.slab v₂ p + massOn c (c.cutZone ψ₀ ψ₁) v₂ p ≤
          ENNReal.ofReal C' * cutMass c ψ₀ ψ₁ p := by
  obtain ⟨ηc, hηc, Fc, hCT⟩ := hCT
  obtain ⟨Fl, hLat⟩ := hLat
  refine ⟨max Fc Fl, fun F hF ψ₀ ψ₁ h₀ h₁ => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hCT F (le_trans (le_max_left _ _) hF) ψ₀ h₀
  set θ : ℝ := 1 / (2 * (C + 1)) with hθdef
  have hθ0 : 0 < θ := by positivity
  obtain ⟨Cl, hCl0, ηl, hηl, hL⟩ := hLat F (le_trans (le_max_right _ _) hF) ψ₀ ψ₁ h₀ h₁ θ hθ0
  refine ⟨2 * (C * (1 + Cl)) * (1 + θ) + Cl, by positivity, min ηc ηl, lt_min hηc hηl,
    fun c hc w v₂ p hg => ?_⟩
  set μ := c.ch.measureF K.r
  obtain ⟨hw, hv, hp, hsol⟩ := hg
  have hS := hC c (hc.trans (min_le_left _ _)) w v₂ p hw hv hp hsol
  have hLz := hL c (hc.trans (min_le_right _ _)) w v₂ p ⟨hw, hv, hp, hsol⟩
  -- the slab's right side, split
  have hsplit : ∫⁻ z in c.ch.region \ c.M, ‖((c.psiX ψ₀ z : ℝ) : ℂ) • p z‖ₑ ^ 2 ∂μ ≤
      cutMass c ψ₀ ψ₁ p + massOn c (c.cutZone ψ₀ ψ₁) v₂ p := by
    have hcm : MeasurableSet c.collar := c.isOpen_collar.measurableSet
    have hlm : MeasurableSet (c.cutZone ψ₀ ψ₁) := (isOpen_cutZone c h₀ h₁).measurableSet
    calc ∫⁻ z in c.ch.region \ c.M, ‖((c.psiX ψ₀ z : ℝ) : ℂ) • p z‖ₑ ^ 2 ∂μ
        ≤ ∫⁻ z in c.collar, (‖((c.psi ψ₀ ψ₁ z : ℝ) : ℂ) • p z‖ₑ ^ 2 +
            (c.cutZone ψ₀ ψ₁).indicator (fun z => ‖p z‖ₑ ^ 2) z) ∂μ :=
          setLIntegral_mono' hcm fun z hz => psiX_sq_le c h₀ h₁ p hz
      _ ≤ cutMass c ψ₀ ψ₁ p + ∫⁻ z in c.collar,
            (c.cutZone ψ₀ ψ₁).indicator (fun z => ‖p z‖ₑ ^ 2) z ∂μ := by
          rw [cutMass, lintegral_add_right' _
            (((memLp_of_graph c ⟨hw, hv, hp, hsol⟩).2.aestronglyMeasurable.eNorm.pow_const
              2).indicator hlm).restrict]
      _ ≤ cutMass c ψ₀ ψ₁ p + massOn c (c.cutZone ψ₀ ψ₁) v₂ p := by
          gcongr
          refine (setLIntegral_le_lintegral _ _).trans ?_
          rw [lintegral_indicator hlm, massOn]
          exact lintegral_mono fun z => le_add_self
  have hfin := massOn_ne_top c ⟨hw, hv, hp, hsol⟩ c.slab
  have hθC : ENNReal.ofReal C * ENNReal.ofReal θ ≤ 2⁻¹ := by
    have hle : C * θ ≤ 2⁻¹ := by
      rw [hθdef, mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc ENNReal.ofReal C * ENNReal.ofReal θ = ENNReal.ofReal (C * θ) :=
          (ENNReal.ofReal_mul hC0).symm
      _ ≤ ENNReal.ofReal 2⁻¹ := ENNReal.ofReal_le_ofReal hle
      _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos]; simp
  have := loop_close hfin (hS.trans (by gcongr)) hLz hθC
  refine this.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) hCl0, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hC0, ENNReal.ofReal_add zero_le_one hCl0,
    ENNReal.ofReal_add zero_le_one hθ0.le]
  simp

end MathlibExt.Analysis.Scattering.LocalInjectivityStep4_3D
