/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalInjectivity3D
public import MathlibExt.Analysis.Scattering.DivCutSplit3D
public import MathlibExt.Analysis.Scattering.GaugeChainBox3D

/-!
# The box data of 5d's `StarSolBound`, with `compat` by duality (tensor rigidity 4f)

`LocalInjectivity3D` (5d, #1716) takes, per chart, a `BoxData c F`: box norms `B` on `L2F`, a box
divergence `div : L2F → W`, the same map `one` on `L²` one-forms, and
`compat : divF u = embOne h → div u = one h` (if `δ_F u` is the one-form `h` as a distribution,
the box divergences agree). This file builds it on `#1729`'s divergence type `W = ι → Hm1F F`.

## Part 1 (this file, abstract): compat by duality

* **Frequency tests.** `tst θ` is a smooth compactly supported `θ : ℝ³ → ℂ³` as an element of
  `Hm1F F = L²(⟨ζ⟩⁻² dν; ℂ³)`. `eq_zero_of_inner_tst`: an element with `⟪g, tst θ⟫ = 0` for
  every such `θ` is `0` (smooth compactly supported functions are dense in `L²(⟨ζ⟩⁻² dν)`).
* **`DualBox c F`**: per box `j`, maps `D j : L2F → Hm1F`, `O j : L2F1 → Hm1F`, a chart test
  one-form `test j θ` for each frequency test, and the two pairing identities
  `⟪D j u, tst θ⟫ = divF c F u (test j θ)` and `⟪O j h, tst θ⟫ = embOne c h (test j θ)`, plus the
  box norms' cut-offs and `H¹` norms on `L2F`.
* **`DualBox.toBoxData`** is 5d's `BoxData`, with `W = ι → Hm1F F`, `cutW j = id`,
  `hm1 j g = ‖g j‖` (`#1729`'s `boxNormsL2` shape), `div u j = D j u`, `one h j = O j h`, and
  `compat` PROVED (`DualBox.compat`): `D j u − O j h` pairs to `0` with every test, so it is `0`.
  No Friedrichs step: the hypothesis `divF u = embOne h` is used only at the test one-forms
  `test j θ`.

## Part 2: the transported instance

* `emb : L² →L Hm1F` (`‖emb g‖ ≤ ‖g‖/F`); the physical test `physTest θ` (`𝓕 physTest θ =
  ⟨ζ⟩⁻² θ`); `inner_emb_fourier_tst` (`⟪emb (𝓕 f), tst θ⟫ = ⟪f, physTest θ⟫`, Plancherel).
* The affine box `AffBox` (`Φ Z = p + L Z`), the one-measure weight `sT` (`s² = |det L| dens_r ∘ Φ`)
  and the transport `tr : L²(μ_r) →ₗᵢ L²` (an isometry, tensors and one-forms alike).
* **P2** (`inner_oneMap_tst`): `O_j h = 𝓕 (χ_j T_j h)` pairs with `tst θ` as
  `∫ ⟪h, testOf θ⟫ dμ_r`, where `testOf θ = χ · |det L|^{-1/2} x^{-(r-2)} · ψ ∘ Φ⁻¹` is a test
  one-form (`isTestField_testOf`, given `x` smooth on the region).
* **P1** (`inner_Dop_tr_tst`): `D_j = Dop_j ∘ T_j` (`#1729`'s `CutData.Dop`) pairs with `tst θ` as
  `∫ ⟪u, dsF (testOf θ)⟫ dμ_r`. Steps: `inner_toHm1_tst` (Plancherel on `L¹ ∩ L²`),
  `integral_errOp_pair` (integration by parts on `C¹_c` fields, formal adjoint `errAdj`),
  `inner_Dop_tst` (density of `C¹_c` in `L²`), then the isometry `T_j`.
  **Hypothesis**: the chain identity `errAdj (cD, dD) ψ = s · (dsF testOf θ) ∘ Φ`
  (`BoxFamily.chain`), which is C1's `chain_dsF` with the cut coefficients of the box. NOT
  discharged here.
* `BoxFamily c F` (boxes, cut data, frozen parameters, chain identity, box norms) →
  `toDualBox` (both pairing identities proved) → `toBoxData : BoxData c F` with
  `div u j = Dop_j (T_j u)` and `compat` proved.

No mathematical novelty is claimed: weak divergences are determined by their pairings with test
functions (e.g. Stefanov–Uhlmann–Vasy, J. Anal. Math. 136 (2018)).
-/
@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.BoxDataTransport3D

open Real MeasureTheory
open scoped ContDiff _root_.InnerProductSpace FourierTransform
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (ScatChart Vec3C Sym6)
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3 V3 zetaSq zetaSq_pos continuous_zetaSq)
open MathlibExt.Analysis.Scattering.DivL2Extension3D (Hm1F hm1Meas hm1Wt measurable_hm1Wt)
open MathlibExt.Analysis.Scattering.ScatStarSolBoxNorms3D (BoxNorms)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt BoxData divF embOne)

/-! ## 1. Frequency tests in `Hm1F` and separation -/

section Tests

variable {F : ℝ}

lemma hm1Wt_lt_top (_hF : 0 < F) (ν : E3) : hm1Wt F ν < ⊤ := ENNReal.ofReal_lt_top

lemma isFiniteMeasureOnCompacts_hm1Meas (hF : 0 < F) :
    IsFiniteMeasureOnCompacts (hm1Meas F) := by
  refine ⟨fun K hK => ?_⟩
  have hc : Continuous fun ν => 1 / zetaSq F ν :=
    continuous_const.div (continuous_zetaSq F) fun ν => (zetaSq_pos hF ν).ne'
  rw [withDensity_apply _ hK.measurableSet]
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  calc ∫⁻ ν in K, hm1Wt F ν ≤ ∫⁻ _ in K, ENNReal.ofReal M :=
        setLIntegral_mono measurable_const fun ν hν =>
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa using hM ν hν))
    _ = ENNReal.ofReal M * volume K := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- A smooth compactly supported frequency test `θ` as an element of `Hm1F F`. -/
def tst (hF : 0 < F) (θ : E3 → V3) (hc : HasCompactSupport θ) (hd : ContDiff ℝ ∞ θ) : Hm1F F :=
  have := isFiniteMeasureOnCompacts_hm1Meas hF
  (hd.continuous.memLp_of_hasCompactSupport hc).toLp θ

/-- **Separation.** An element of `Hm1F F` orthogonal to every frequency test is `0`. -/
theorem eq_zero_of_inner_tst (hF : 0 < F) {g : Hm1F F}
    (h : ∀ θ hc hd, ⟪g, tst hF θ hc hd⟫_ℂ = 0) : g = 0 := by
  have := isFiniteMeasureOnCompacts_hm1Meas hF
  have hD := MeasureTheory.Lp.dense_hasCompactSupport_contDiff (E := E3) (F := V3)
    (μ := hm1Meas F) (p := 2) ENNReal.ofNat_ne_top
  have hS : {f : Hm1F F | ∃ θ : E3 → V3, f =ᵐ[hm1Meas F] θ ∧ HasCompactSupport θ ∧
      ContDiff ℝ ∞ θ} ⊆ {f | ⟪g, f⟫_ℂ = 0} := by
    rintro f ⟨θ, hfθ, hc, hd⟩
    have hf : f = tst hF θ hc hd := Lp.ext (hfθ.trans ((hd.continuous.memLp_of_hasCompactSupport
      (μ := hm1Meas F) hc).coeFn_toLp).symm)
    simp only [Set.mem_ofPred_eq, hf, h θ hc hd]
  have hcl : IsClosed {f : Hm1F F | ⟪g, f⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hg : ⟪g, g⟫_ℂ = 0 := hcl.closure_subset_iff.2 hS (hD.closure_eq ▸ Set.mem_univ g)
  exact inner_self_eq_zero.1 hg

end Tests

/-! ## 3. `L²` into `Hm1F`, and the physical test of a frequency test

`emb` is the inclusion `L²(dν) ⊆ L²(⟨ζ⟩⁻² dν) = Hm1F F` (`⟨ζ⟩² ≥ F²`, so `‖emb g‖ ≤ ‖g‖ / F`).
For a frequency test `θ`, `physTest θ` is the Schwartz field with `𝓕 (physTest θ) = ⟨ζ⟩⁻² θ`.
Then `⟪emb (𝓕 f), tst θ⟫ = ⟪f, physTest θ⟫_{L²}` (`inner_emb_fourier_tst`): the `⟨ζ⟩` weights
cancel and Plancherel moves `𝓕` across. -/

section Emb

variable {F : ℝ}

/-- `L²(ℝ³; ℂ³)`, Lebesgue. -/
abbrev L2V := Lp (α := E3) V3 2 (volume : Measure E3)

lemma ae_hm1_of_ae {p : E3 → Prop} (h : ∀ᵐ ν ∂volume, p ν) : ∀ᵐ ν ∂hm1Meas F, p ν :=
  (withDensity_absolutelyContinuous _ _).ae_le h

/-- The inclusion `L² ⊆ Hm1F F`, as a linear map. -/
def embLin (hF : 0 < F) : L2V →ₗ[ℂ] Hm1F F where
  toFun g := (DivL2Extension3D.memLp_hm1 hF (Lp.memLp g)).toLp g
  map_add' g g' := by
    refine Lp.ext ?_
    filter_upwards [(DivL2Extension3D.memLp_hm1 hF (Lp.memLp (g + g'))).coeFn_toLp,
      (DivL2Extension3D.memLp_hm1 hF (Lp.memLp g)).coeFn_toLp,
      (DivL2Extension3D.memLp_hm1 hF (Lp.memLp g')).coeFn_toLp,
      Lp.coeFn_add ((DivL2Extension3D.memLp_hm1 hF (Lp.memLp g)).toLp g)
        ((DivL2Extension3D.memLp_hm1 hF (Lp.memLp g')).toLp g'),
      ae_hm1_of_ae (Lp.coeFn_add g g')] with ν h1 h2 h3 h4 h5
    rw [h4, h1, Pi.add_apply, h2, h3, h5, Pi.add_apply]
  map_smul' a g := by
    refine Lp.ext ?_
    filter_upwards [(DivL2Extension3D.memLp_hm1 hF (Lp.memLp (a • g))).coeFn_toLp,
      (DivL2Extension3D.memLp_hm1 hF (Lp.memLp g)).coeFn_toLp,
      Lp.coeFn_smul a ((DivL2Extension3D.memLp_hm1 hF (Lp.memLp g)).toLp g),
      ae_hm1_of_ae (Lp.coeFn_smul a g)] with ν h1 h2 h3 h4
    rw [RingHom.id_apply, h3, h1, Pi.smul_apply, h2, h4, Pi.smul_apply]

lemma embLin_ae (hF : 0 < F) (g : L2V) : (embLin hF g : E3 → V3) =ᵐ[hm1Meas F] g :=
  (DivL2Extension3D.memLp_hm1 hF (Lp.memLp g)).coeFn_toLp

/-- `‖emb g‖ ≤ ‖g‖ / F`. -/
lemma norm_embLin_le (hF : 0 < F) (g : L2V) : ‖embLin hF g‖ ≤ (1 / F) * ‖g‖ := by
  have hle := DivL2Extension3D.hm1Meas_le hF
  simp only [embLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Lp.norm_toLp, Lp.norm_def]
  have h1 : eLpNorm (g : E3 → V3) 2 (hm1Meas F) ≤
      eLpNorm (g : E3 → V3) 2 (ENNReal.ofReal (1 / F ^ 2) • volume) :=
    eLpNorm_mono_measure _ hle
  have h3 : eLpNorm (g : E3 → V3) 2 (ENNReal.ofReal (1 / F ^ 2) • volume) =
      ENNReal.ofReal (1 / F) * eLpNorm (g : E3 → V3) 2 volume := by
    rw [eLpNorm_smul_measure_of_ne_top (p := 2) (by norm_num), smul_eq_mul]
    · congr 1
      have e2 : ((1 : ENNReal) / 2).toReal = (1 / 2 : ℝ) := by
        rw [ENNReal.toReal_div]; norm_num
      rw [e2, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_div' _ (sq_nonneg F), Real.sqrt_sq hF.le, Real.sqrt_one]
    · exact Lp.aestronglyMeasurable g
  have hfin : eLpNorm (g : E3 → V3) 2 volume ≠ ⊤ := (Lp.memLp g).eLpNorm_ne_top
  calc (eLpNorm (g : E3 → V3) 2 (hm1Meas F)).toReal
      ≤ (ENNReal.ofReal (1 / F) * eLpNorm (g : E3 → V3) 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (h1.trans h3.le)
    _ = (1 / F) * (eLpNorm (g : E3 → V3) 2 volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- **The inclusion `L² →L Hm1F F`**, `‖emb g‖ ≤ ‖g‖ / F`. -/
def emb (hF : 0 < F) : L2V →L[ℂ] Hm1F F :=
  (embLin hF).mkContinuous (1 / F) (norm_embLin_le hF)

lemma emb_ae (hF : 0 < F) (g : L2V) : (emb hF g : E3 → V3) =ᵐ[hm1Meas F] g := embLin_ae hF g

lemma norm_emb_le (hF : 0 < F) (g : L2V) : ‖emb hF g‖ ≤ (1 / F) * ‖g‖ := norm_embLin_le hF g

end Emb

section PhysTest

variable {F : ℝ}

lemma contDiff_zetaSq (F : ℝ) : ContDiff ℝ ∞ (zetaSq F) := by
  have hc : ∀ i, ContDiff ℝ ∞ fun ν : E3 => ν i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff
  change ContDiff ℝ _ fun ν : E3 =>
    F ^ 2 + (2 * π * ν 0) ^ 2 + (2 * π * ν 1) ^ 2 + (2 * π * ν 2) ^ 2
  exact ((contDiff_const.add ((contDiff_const.mul (hc 0)).pow 2)).add
    ((contDiff_const.mul (hc 1)).pow 2)).add ((contDiff_const.mul (hc 2)).pow 2)

/-- The frequency profile `⟨ζ⟩⁻² θ` of the physical test. -/
def wTest (F : ℝ) (θ : E3 → V3) (ν : E3) : V3 := ((1 / zetaSq F ν : ℝ) : ℂ) • θ ν

lemma hasCompactSupport_wTest {θ : E3 → V3} (hc : HasCompactSupport θ) :
    HasCompactSupport (wTest F θ) :=
  HasCompactSupport.smul_left (f := fun ν => ((1 / zetaSq F ν : ℝ) : ℂ)) hc

lemma contDiff_wTest (hF : 0 < F) {θ : E3 → V3} (hd : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (wTest F θ) := by
  have h1 : ContDiff ℝ ∞ fun ν => 1 / zetaSq F ν :=
    contDiff_const.div (contDiff_zetaSq F) fun ν => (zetaSq_pos hF ν).ne'
  exact (Complex.ofRealCLM.contDiff.comp h1).smul hd

/-- **The physical test** of a frequency test: the Schwartz field with `𝓕 ψ = ⟨ζ⟩⁻² θ`. -/
def physTest (hF : 0 < F) (θ : E3 → V3) (hc : HasCompactSupport θ) (hd : ContDiff ℝ ∞ θ) :
    SchwartzMap E3 V3 :=
  𝓕⁻ ((hasCompactSupport_wTest (F := F) hc).toSchwartzMap (contDiff_wTest hF hd))

lemma fourier_physTest (hF : 0 < F) (θ : E3 → V3) (hc : HasCompactSupport θ)
    (hd : ContDiff ℝ ∞ θ) (ν : E3) : 𝓕 (physTest hF θ hc hd) ν = wTest F θ ν := by
  rw [physTest, FourierTransform.fourier_fourierInv_eq]
  rfl

/-- `⟪emb g, tst θ⟫_{Hm1F} = ⟪g, ⟨ζ⟩⁻² θ⟫_{L²}`: the weights cancel. -/
theorem inner_emb_tst (hF : 0 < F) (g : L2V) (θ : E3 → V3) (hc : HasCompactSupport θ)
    (hd : ContDiff ℝ ∞ θ) :
    ⟪emb hF g, tst hF θ hc hd⟫_ℂ = ⟪g, (𝓕 (physTest hF θ hc hd)).toLp 2⟫_ℂ := by
  have := isFiniteMeasureOnCompacts_hm1Meas hF
  rw [L2.inner_def, L2.inner_def]
  have e1 : ∫ ν, ⟪(emb hF g : E3 → V3) ν, (tst hF θ hc hd : E3 → V3) ν⟫_ℂ ∂hm1Meas F =
      ∫ ν, ⟪(g : E3 → V3) ν, θ ν⟫_ℂ ∂hm1Meas F := by
    refine integral_congr_ae ?_
    filter_upwards [emb_ae hF g, (hd.continuous.memLp_of_hasCompactSupport
      (μ := hm1Meas F) hc).coeFn_toLp] with ν h1 h2
    rw [h1]; congr 1
  rw [e1, integral_withDensity_eq_integral_toReal_smul (measurable_hm1Wt F)
    (Filter.Eventually.of_forall fun ν => hm1Wt_lt_top hF ν)]
  refine integral_congr_ae ?_
  filter_upwards [(𝓕 (physTest hF θ hc hd)).coeFn_toLp 2 (volume : Measure E3)] with ν h
  rw [h, fourier_physTest, wTest, inner_smul_right, hm1Wt,
    ENNReal.toReal_ofReal (one_div_nonneg.2 (zetaSq_pos hF ν).le), Complex.real_smul]

/-- **The pairing on Fourier images**: `⟪emb (𝓕 f), tst θ⟫ = ⟪f, physTest θ⟫_{L²}` (Plancherel). -/
theorem inner_emb_fourier_tst (hF : 0 < F) (f : L2V) (θ : E3 → V3) (hc : HasCompactSupport θ)
    (hd : ContDiff ℝ ∞ θ) :
    ⟪emb hF (𝓕 f), tst hF θ hc hd⟫_ℂ = ⟪f, (physTest hF θ hc hd).toLp 2⟫_ℂ := by
  rw [inner_emb_tst, ← SchwartzMap.toLp_fourier_eq]
  exact (Lp.fourierTransformₗᵢ E3 V3).inner_map_map f _

end PhysTest

/-! ## 4. The transport `T_j` (one measure, STATUS_COEFF)

A box is an affine bijection `Φ Z = p + L Z` of `ℝ³` (the (b') box map is the case
`L = diag(a t², t, t)`). With `s(Z)² = |det L| · dens_r(Φ Z)`, `T u (Z) = s(Z) u(Φ Z)` maps `L2F r`
(tensors) and `L2F1 r` (one-forms) isometrically into Lebesgue `L²`: `∫ s² |u∘Φ|² = ∫ |u|² dμ_r`. -/

/-- An affine box chart `Φ Z = p + L Z`. -/
structure AffBox where
  p : E3
  L : E3 ≃L[ℝ] E3

namespace AffBox

variable (B : AffBox)

/-- The box map. -/
def map (Z : E3) : E3 := B.p + B.L Z

/-- `|det L|`. -/
def jac : ℝ := |LinearMap.det (B.L : E3 →ₗ[ℝ] E3)|

lemma det_ne_zero : LinearMap.det (B.L : E3 →ₗ[ℝ] E3) ≠ 0 :=
  (LinearEquiv.isUnit_det' B.L.toLinearEquiv).ne_zero

lemma jac_pos : 0 < B.jac := abs_pos.2 B.det_ne_zero

lemma continuous_map : Continuous B.map := continuous_const.add B.L.continuous

lemma measurable_map : Measurable B.map := B.continuous_map.measurable

/-- **Change of variables**: `volume.map Φ = |det L|⁻¹ • volume`. -/
theorem map_volume : (volume : Measure E3).map B.map = ENNReal.ofReal B.jac⁻¹ • volume := by
  have hL : (volume : Measure E3).map (B.L : E3 →ₗ[ℝ] E3) =
      ENNReal.ofReal |(LinearMap.det (B.L : E3 →ₗ[ℝ] E3))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ B.det_ne_zero
  have hcomp : B.map = (fun z => B.p + z) ∘ fun Z => B.L Z := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_add B.p) B.L.continuous.measurable]
  change ((volume : Measure E3).map (B.L : E3 →ₗ[ℝ] E3)).map _ = _
  rw [hL, Measure.map_smul, map_add_left_eq_self, jac, abs_inv]
  exact (measurable_const_add B.p).aemeasurable

lemma lintegral_comp (g : E3 → ENNReal) (hg : Measurable g) :
    ∫⁻ Z, g (B.map Z) = ENNReal.ofReal B.jac⁻¹ * ∫⁻ z, g z := by
  rw [← lintegral_map hg B.measurable_map, B.map_volume, lintegral_smul_measure, smul_eq_mul]

/-- Pull-back of an a.e. statement. -/
lemma ae_comp {P : E3 → Prop} (h : ∀ᵐ z ∂(volume : Measure E3), P z) :
    ∀ᵐ Z ∂(volume : Measure E3), P (B.map Z) := by
  refine ae_of_ae_map B.measurable_map.aemeasurable ?_
  rw [B.map_volume]
  exact Measure.ae_smul_measure h _

end AffBox

section Transport

variable (ch : ScatChart) (r : ℝ) (B : AffBox)

/-- The transport weight `s(Z) = (|det L| dens_r(Φ Z))^{1/2}`. -/
def sT (Z : E3) : ℝ := Real.sqrt (B.jac * (ch.dens r (B.map Z) : ℝ))

lemma sT_nonneg (Z : E3) : 0 ≤ sT ch r B Z := Real.sqrt_nonneg _

lemma sT_sq (Z : E3) : sT ch r B Z ^ 2 = B.jac * (ch.dens r (B.map Z) : ℝ) :=
  Real.sq_sqrt (mul_nonneg B.jac_pos.le (NNReal.coe_nonneg _))

lemma measurable_sT : Measurable (sT ch r B) :=
  (measurable_const.mul (measurable_coe_nnreal_real.comp
    ((ch.measurable_dens r).comp B.measurable_map))).sqrt

/-- **The one-measure change of variables**: `∫⁻ s² g∘Φ = ∫⁻ g dμ_r`. -/
theorem lintegral_sT_sq (g : E3 → ENNReal) (hg : Measurable g) :
    ∫⁻ Z, ENNReal.ofReal (sT ch r B Z ^ 2) * g (B.map Z) = ∫⁻ z, g z ∂ch.measureF r := by
  have e : ∀ Z, ENNReal.ofReal (sT ch r B Z ^ 2) * g (B.map Z) =
      ENNReal.ofReal B.jac * ((ch.dens r (B.map Z) : ENNReal) * g (B.map Z)) := fun Z => by
    rw [sT_sq, ENNReal.ofReal_mul B.jac_pos.le, ENNReal.ofReal_coe_nnreal, mul_assoc]
  have hd : Measurable fun z => (ch.dens r z : ENNReal) :=
    measurable_coe_nnreal_ennreal.comp (ch.measurable_dens r)
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    B.lintegral_comp (fun z => (ch.dens r z : ENNReal) * g z) (hd.mul hg), ← mul_assoc,
    ← ENNReal.ofReal_mul B.jac_pos.le, mul_inv_cancel₀ B.jac_pos.ne', ENNReal.ofReal_one,
    one_mul, ScatChart.measureF, lintegral_withDensity_eq_lintegral_mul _ hd hg]
  rfl

/-- A `μ_r`-a.e. statement holds at `Φ Z` wherever `s(Z) ≠ 0`. -/
lemma ae_pull {P : E3 → Prop} (h : ∀ᵐ z ∂ch.measureF r, P z) :
    ∀ᵐ Z ∂(volume : Measure E3), sT ch r B Z ≠ 0 → P (B.map Z) := by
  have hd : Measurable fun z => (ch.dens r z : ENNReal) :=
    measurable_coe_nnreal_ennreal.comp (ch.measurable_dens r)
  rw [ScatChart.measureF, ae_withDensity_iff hd] at h
  filter_upwards [B.ae_comp h] with Z hZ hs
  refine hZ ?_
  intro h0
  apply hs
  simp only [ENNReal.coe_eq_zero] at h0
  simp [sT, h0]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma aesm_tr (u : Lp E 2 (ch.measureF r)) :
    AEStronglyMeasurable (fun Z => (sT ch r B Z : ℂ) • (u : E3 → E) (B.map Z)) volume :=
  ((Complex.continuous_ofReal.measurable.comp (measurable_sT ch r B)).aestronglyMeasurable).smul
    ((Lp.stronglyMeasurable u).comp_measurable B.measurable_map).aestronglyMeasurable

lemma enorm_tr_sq (Z : E3) (v : E) :
    ‖(sT ch r B Z : ℂ) • v‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (sT ch r B Z ^ 2) * ‖v‖ₑ ^ (2 : ℝ) := by
  rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  congr 1
  rw [show ‖(sT ch r B Z : ℂ)‖ₑ = ENNReal.ofReal (sT ch r B Z) by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sT_nonneg ch r B Z)],
    ENNReal.ofReal_rpow_of_nonneg (sT_nonneg ch r B Z) (by norm_num)]
  norm_cast

/-- **`T` is an isometry** at the level of `eLpNorm`. -/
theorem eLpNorm_tr (u : Lp E 2 (ch.measureF r)) :
    eLpNorm (fun Z => (sT ch r B Z : ℂ) • (u : E3 → E) (B.map Z)) 2 volume =
      eLpNorm (u : E3 → E) 2 (ch.measureF r) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (aesm_tr ch r B u),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable u)]
  congr 1
  simp only [ENNReal.toReal_ofNat]
  simp_rw [enorm_tr_sq]
  exact lintegral_sT_sq ch r B (fun z => ‖(u : E3 → E) z‖ₑ ^ (2 : ℝ))
    ((Lp.stronglyMeasurable u).eNorm.pow_const _)

lemma memLp_tr (u : Lp E 2 (ch.measureF r)) :
    MemLp (fun Z => (sT ch r B Z : ℂ) • (u : E3 → E) (B.map Z)) 2 volume :=
  memLp_iff.2 ((eLpNorm_tr ch r B u).trans_lt (Lp.eLpNorm_lt_top u))

/-- `T` on representatives: `μ_r`-a.e. equal fields have a.e. equal transports. -/
lemma tr_congr {f g : E3 → E} (h : f =ᵐ[ch.measureF r] g) :
    (fun Z => (sT ch r B Z : ℂ) • f (B.map Z)) =ᵐ[volume]
      fun Z => (sT ch r B Z : ℂ) • g (B.map Z) := by
  filter_upwards [ae_pull ch r B h] with Z hZ
  by_cases hs : sT ch r B Z = 0
  · simp [hs]
  · rw [hZ hs]

/-- **The transport** `T u = s · u∘Φ`, as a linear map `L²(μ_r; E) → L²(ℝ³; E)`. -/
def trLin : Lp E 2 (ch.measureF r) →ₗ[ℂ] Lp E 2 (volume : Measure E3) where
  toFun u := (memLp_tr ch r B u).toLp _
  map_add' u v := by
    refine Lp.ext ?_
    filter_upwards [(memLp_tr ch r B (u + v)).coeFn_toLp, (memLp_tr ch r B u).coeFn_toLp,
      (memLp_tr ch r B v).coeFn_toLp, Lp.coeFn_add ((memLp_tr ch r B u).toLp _)
        ((memLp_tr ch r B v).toLp _), tr_congr ch r B (Lp.coeFn_add u v)] with Z h1 h2 h3 h4 h5
    rw [h4, h1, Pi.add_apply, h2, h3, h5, Pi.add_apply, smul_add]
  map_smul' a u := by
    refine Lp.ext ?_
    filter_upwards [(memLp_tr ch r B (a • u)).coeFn_toLp, (memLp_tr ch r B u).coeFn_toLp,
      Lp.coeFn_smul a ((memLp_tr ch r B u).toLp _), tr_congr ch r B (Lp.coeFn_smul a u)]
      with Z h1 h2 h3 h4
    rw [RingHom.id_apply, h3, h1, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_comm]

lemma trLin_ae (u : Lp E 2 (ch.measureF r)) :
    (trLin ch r B u : E3 → E) =ᵐ[volume] fun Z => (sT ch r B Z : ℂ) • (u : E3 → E) (B.map Z) :=
  (memLp_tr ch r B u).coeFn_toLp

lemma norm_trLin (u : Lp E 2 (ch.measureF r)) : ‖trLin ch r B u‖ = ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (trLin_ae ch r B u), eLpNorm_tr]

/-- **The transport `T_j` as a linear isometry** `L²(μ_r; E) → L²(ℝ³; E)` (`E = Sym⁶` for
tensors, `ℂ³` for one-forms). -/
def tr : Lp E 2 (ch.measureF r) →ₗᵢ[ℂ] Lp E 2 (volume : Measure E3) :=
  ⟨trLin ch r B, norm_trLin ch r B⟩

lemma tr_ae (u : Lp E 2 (ch.measureF r)) :
    (tr ch r B u : E3 → E) =ᵐ[volume] fun Z => (sT ch r B Z : ℂ) • (u : E3 → E) (B.map Z) :=
  trLin_ae ch r B u

end Transport

/-! ## 5. One-forms: `O h = emb (𝓕 (χ T h))` and its pairing identity -/

section OneForms

variable (ch : ScatChart) (r : ℝ) (B : AffBox)

/-- `ν = s² dZ` pushes forward to `μ_r` under `Φ`. -/
theorem map_nu :
    ((volume : Measure E3).withDensity fun Z => ENNReal.ofReal (sT ch r B Z ^ 2)).map B.map =
      ch.measureF r := by
  ext A hA
  rw [Measure.map_apply B.measurable_map hA, withDensity_apply _ (B.measurable_map hA),
    ← lintegral_indicator (B.measurable_map hA), ← lintegral_indicator_one hA]
  rw [← lintegral_sT_sq ch r B _ (measurable_one.indicator hA)]
  refine lintegral_congr fun Z => ?_
  by_cases hZ : B.map Z ∈ A
  · simp [Set.indicator_of_mem hZ, Set.indicator_of_mem (show Z ∈ B.map ⁻¹' A from hZ)]
  · simp [Set.indicator_of_notMem hZ, Set.indicator_of_notMem (show Z ∉ B.map ⁻¹' A from hZ)]

/-- **The one-measure change of variables for integrals**: `∫ G dμ_r = ∫ s² · G∘Φ`. -/
theorem integral_measureF_eq {G : E3 → ℂ} (hG : StronglyMeasurable G) :
    ∫ z, G z ∂ch.measureF r = ∫ Z, ((sT ch r B Z ^ 2 : ℝ) : ℂ) * G (B.map Z) := by
  rw [← map_nu ch r B, integral_map_of_stronglyMeasurable B.measurable_map hG]
  have e : (fun Z => ENNReal.ofReal (sT ch r B Z ^ 2)) =
      fun Z => ((Real.toNNReal (sT ch r B Z ^ 2) : NNReal) : ENNReal) := rfl
  rw [e, integral_withDensity_eq_integral_smul
    (((measurable_sT ch r B).pow_const 2).real_toNNReal)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), Complex.real_smul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma eLpNorm_trCut_le {χ : E3 → ℝ} (hχm : Measurable χ) (hχ1 : ∀ z, |χ z| ≤ 1)
    (u : Lp E 2 (ch.measureF r)) :
    eLpNorm (fun Z => ((χ (B.map Z) * sT ch r B Z : ℝ) : ℂ) • (u : E3 → E) (B.map Z)) 2 volume ≤
      eLpNorm (u : E3 → E) 2 (ch.measureF r) := by
  have hm : AEStronglyMeasurable
      (fun Z => ((χ (B.map Z) * sT ch r B Z : ℝ) : ℂ) • (u : E3 → E) (B.map Z)) volume :=
    ((Complex.continuous_ofReal.measurable.comp ((hχm.comp B.measurable_map).mul
      (measurable_sT ch r B))).aestronglyMeasurable).smul
      ((Lp.stronglyMeasurable u).comp_measurable B.measurable_map).aestronglyMeasurable
  rw [← eLpNorm_tr ch r B u]
  refine eLpNorm_mono hm fun Z => ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (hχ1 _))
    (norm_nonneg _)

lemma memLp_trCut {χ : E3 → ℝ} (hχm : Measurable χ) (hχ1 : ∀ z, |χ z| ≤ 1)
    (u : Lp E 2 (ch.measureF r)) :
    MemLp (fun Z => ((χ (B.map Z) * sT ch r B Z : ℝ) : ℂ) • (u : E3 → E) (B.map Z)) 2 volume :=
  memLp_iff.2 ((eLpNorm_trCut_le ch r B hχm hχ1 u).trans_lt (Lp.eLpNorm_lt_top u))

/-- The cut transport `(χ T u)(Z) = χ(Φ Z) s(Z) u(Φ Z)`, `|χ| ≤ 1`, as a linear map. -/
def trCutLin {χ : E3 → ℝ} (hχm : Measurable χ) (hχ1 : ∀ z, |χ z| ≤ 1) :
    Lp E 2 (ch.measureF r) →ₗ[ℂ] Lp E 2 (volume : Measure E3) where
  toFun u := (memLp_trCut ch r B hχm hχ1 u).toLp _
  map_add' u v := by
    refine Lp.ext ?_
    filter_upwards [(memLp_trCut ch r B hχm hχ1 (u + v)).coeFn_toLp,
      (memLp_trCut ch r B hχm hχ1 u).coeFn_toLp, (memLp_trCut ch r B hχm hχ1 v).coeFn_toLp,
      Lp.coeFn_add ((memLp_trCut ch r B hχm hχ1 u).toLp _)
        ((memLp_trCut ch r B hχm hχ1 v).toLp _),
      ae_pull ch r B (Lp.coeFn_add u v)] with Z h1 h2 h3 h4 h5
    rw [h4, h1, Pi.add_apply, h2, h3]
    by_cases hs : sT ch r B Z = 0
    · simp [hs]
    · rw [h5 hs, Pi.add_apply, smul_add]
  map_smul' a u := by
    refine Lp.ext ?_
    filter_upwards [(memLp_trCut ch r B hχm hχ1 (a • u)).coeFn_toLp,
      (memLp_trCut ch r B hχm hχ1 u).coeFn_toLp,
      Lp.coeFn_smul a ((memLp_trCut ch r B hχm hχ1 u).toLp _),
      ae_pull ch r B (Lp.coeFn_smul a u)] with Z h1 h2 h3 h4
    rw [RingHom.id_apply, h3, h1, Pi.smul_apply, h2]
    by_cases hs : sT ch r B Z = 0
    · simp [hs]
    · rw [h4 hs, Pi.smul_apply, smul_comm]

lemma norm_trCutLin_le {χ : E3 → ℝ} (hχm : Measurable χ) (hχ1 : ∀ z, |χ z| ≤ 1)
    (u : Lp E 2 (ch.measureF r)) : ‖trCutLin ch r B hχm hχ1 u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  change ‖(memLp_trCut ch r B hχm hχ1 u).toLp _‖ ≤ ‖u‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_trCut_le ch r B hχm hχ1 u)

/-- **The cut transport** `u ↦ χ∘Φ · T u`, `‖χ T u‖ ≤ ‖u‖`. -/
def trCut {χ : E3 → ℝ} (hχm : Measurable χ) (hχ1 : ∀ z, |χ z| ≤ 1) :
    Lp E 2 (ch.measureF r) →L[ℂ] Lp E 2 (volume : Measure E3) :=
  (trCutLin ch r B hχm hχ1).mkContinuous 1 (norm_trCutLin_le ch r B hχm hχ1)

lemma trCut_ae {χ : E3 → ℝ} (hχm : Measurable χ) (hχ1 : ∀ z, |χ z| ≤ 1)
    (u : Lp E 2 (ch.measureF r)) :
    (trCut ch r B hχm hχ1 u : E3 → E) =ᵐ[volume]
      fun Z => ((χ (B.map Z) * sT ch r B Z : ℝ) : ℂ) • (u : E3 → E) (B.map Z) :=
  (memLp_trCut ch r B hχm hχ1 u).coeFn_toLp

end OneForms

/-! ## 6. The chart test one-form of a frequency test, and `pairO` -/

/-- **A box of the chart**: the affine box map and a chart cut-off `χ` (smooth, compactly
supported inside the region, `|χ| ≤ 1`); the box cut-off is `φ = χ ∘ Φ`. -/
structure ChartBox (ch : ScatChart) where
  B : AffBox
  χ : E3 → ℝ
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  supp : tsupport χ ⊆ ch.region
  le_one : ∀ z, |χ z| ≤ 1

namespace AffBox

variable (B : AffBox)

/-- `Φ⁻¹ z = L⁻¹ (z − p)`. -/
def inv (z : E3) : E3 := B.L.symm (z - B.p)

lemma inv_map (Z : E3) : B.inv (B.map Z) = Z := by simp [inv, map]

lemma contDiff_inv {n : WithTop ℕ∞} : ContDiff ℝ n B.inv :=
  B.L.symm.contDiff.comp (contDiff_id.sub contDiff_const)

end AffBox

section TestField

variable {ch : ScatChart} (r : ℝ) (X : ChartBox ch)

/-- The smooth inverse weight `|det L|^{-1/2} x^{-(r-2)}` (equal to `s⁻¹ ∘ Φ⁻¹` on the region;
REVIEW_BOXDATA_STATEMENT S2: no indicator). -/
def sigInv (z : E3) : ℝ := X.B.jac ^ (-(1 / 2 : ℝ)) * ch.x z ^ (-(r - 2))

lemma sT_sq_mul_sigInv {Z : E3} (hz : X.B.map Z ∈ ch.region) :
    sT ch r X.B Z ^ 2 * sigInv r X (X.B.map Z) = sT ch r X.B Z := by
  have hx := ch.x_pos _ hz
  have hj := X.B.jac_pos
  set x := ch.x (X.B.map Z)
  have hd : (ch.dens r (X.B.map Z) : ℝ) = x ^ (2 * r - 4) := by
    rw [ScatChart.dens, Set.indicator_of_mem hz, Real.coe_toNNReal _ (ch.weight_pos r hz).le]
    rfl
  have hs : sT ch r X.B Z = X.B.jac ^ (1 / 2 : ℝ) * x ^ (r - 2) := by
    rw [sT, hd, Real.sqrt_eq_rpow, Real.mul_rpow hj.le (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hx.le]
    congr 2; ring
  rw [hs, sigInv]
  rw [show (X.B.jac ^ (1 / 2 : ℝ) * x ^ (r - 2)) ^ 2 * (X.B.jac ^ (-(1 / 2 : ℝ)) * x ^ (-(r - 2)))
      = (X.B.jac ^ (1 / 2 : ℝ) * X.B.jac ^ (1 / 2 : ℝ) * X.B.jac ^ (-(1 / 2 : ℝ))) *
        (x ^ (r - 2) * x ^ (r - 2) * x ^ (-(r - 2))) by ring]
  rw [← Real.rpow_add hj, ← Real.rpow_add hj, ← Real.rpow_add hx, ← Real.rpow_add hx]
  congr 2 <;> ring

/-- **The chart test one-form** of a frequency test `θ`:
`test θ z = χ(z) sigInv(z) ψ(Φ⁻¹ z)`, `ψ = physTest θ`. -/
def testOf {F : ℝ} (hF : 0 < F) (θ : E3 → V3) (hc : HasCompactSupport θ) (hd : ContDiff ℝ ∞ θ)
    (z : E3) : Vec3C :=
  ((X.χ z * sigInv r X z : ℝ) : ℂ) • (physTest hF θ hc hd) (X.B.inv z)

lemma testOf_map {F : ℝ} (hF : 0 < F) (θ : E3 → V3) (hc : HasCompactSupport θ)
    (hd : ContDiff ℝ ∞ θ) (Z : E3) :
    testOf r X hF θ hc hd (X.B.map Z) =
      ((X.χ (X.B.map Z) * sigInv r X (X.B.map Z) : ℝ) : ℂ) • (physTest hF θ hc hd) Z := by
  rw [testOf, X.B.inv_map]

/-- A smooth function times a function smooth on an open set containing its `tsupport` is
smooth. -/
lemma contDiff_mul_of_tsupport {U : Set E3} (hU : IsOpen U) {g f : E3 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgU : tsupport g ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ fun z => g z * f z := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ U
  · exact hg.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hz))
  · have h0 : z ∉ tsupport g := fun h => hz (hgU h)
    rw [notMem_tsupport_iff_eventuallyEq] at h0
    refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [h0] with y hy
    simp [hy]

/-- `testOf θ` is a test one-form, given `x` smooth on the region (the polar chart's
`contDiff_xc`). -/
theorem isTestField_testOf (hx : ContDiffOn ℝ ∞ ch.x ch.region) {F : ℝ} (hF : 0 < F)
    (θ : E3 → V3) (hc : HasCompactSupport θ) (hd : ContDiff ℝ ∞ θ) :
    ch.IsTestField (testOf r X hF θ hc hd) := by
  have hsig : ContDiffOn ℝ ∞ (sigInv r X) ch.region :=
    contDiffOn_const.mul (hx.rpow_const_of_ne fun z hz => (ch.x_pos z hz).ne')
  have hprod : ContDiff ℝ ∞ fun z => X.χ z * sigInv r X z :=
    contDiff_mul_of_tsupport ch.isOpen_region X.smooth X.supp hsig
  have hcs : HasCompactSupport fun z => X.χ z * sigInv r X z :=
    HasCompactSupport.mul_right (f := X.χ) X.compact
  have hts : tsupport (fun z => X.χ z * sigInv r X z) ⊆ ch.region :=
    (tsupport_mul_subset_left (f := X.χ)).trans X.supp
  have hcC : HasCompactSupport fun z => ((X.χ z * sigInv r X z : ℝ) : ℂ) :=
    hcs.comp_left Complex.ofReal_zero
  refine ⟨(Complex.ofRealCLM.contDiff.comp hprod).smul
      ((physTest hF θ hc hd).smooth ⊤ |>.comp X.B.contDiff_inv), ?_, ?_⟩
  · exact HasCompactSupport.smul_right (f := fun z => ((X.χ z * sigInv r X z : ℝ) : ℂ)) hcC
  · refine (tsupport_smul_subset_left _ _).trans ?_
    exact (tsupport_comp_subset Complex.ofReal_zero _).trans hts

/-- **The pairing identity for one-forms (P2).** For `h ∈ L²(μ_r)` one-forms,
`⟪emb (𝓕 (χ T h)), tst θ⟫ = ∫ ⟪h, testOf θ⟫ dμ_r`. -/
theorem inner_oneMap_tst (hx : ContDiffOn ℝ ∞ ch.x ch.region) {F : ℝ} (hF : 0 < F)
    (h : ch.L2F1 r) (θ : E3 → V3) (hc : HasCompactSupport θ) (hd : ContDiff ℝ ∞ θ) :
    ⟪emb hF (𝓕 (trCut ch r X.B X.smooth.continuous.measurable X.le_one h)), tst hF θ hc hd⟫_ℂ =
      ∫ z, ⟪(h : E3 → Vec3C) z, testOf r X hF θ hc hd z⟫_ℂ ∂ch.measureF r := by
  have hT : Continuous (testOf r X hF θ hc hd) :=
    (isTestField_testOf r X hx hF θ hc hd).1.continuous
  rw [inner_emb_fourier_tst, L2.inner_def,
    integral_measureF_eq ch r X.B ((Lp.stronglyMeasurable h).inner hT.stronglyMeasurable)]
  refine integral_congr_ae ?_
  filter_upwards [trCut_ae ch r X.B X.smooth.continuous.measurable X.le_one h,
    (physTest hF θ hc hd).coeFn_toLp 2 (volume : Measure E3)] with Z h1 h2
  rw [h1, h2, testOf_map, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  by_cases h0 : X.χ (X.B.map Z) = 0
  · simp [h0]
  have hz : X.B.map Z ∈ ch.region := X.supp (subset_tsupport _ h0)
  have key := sT_sq_mul_sigInv r X hz
  have e : ((sT ch r X.B Z ^ 2 : ℝ) : ℂ) * (((X.χ (X.B.map Z) * sigInv r X (X.B.map Z) : ℝ) : ℂ) *
      ⟪(h : E3 → Vec3C) (X.B.map Z), (physTest hF θ hc hd) Z⟫_ℂ) =
      (((X.χ (X.B.map Z) * (sT ch r X.B Z ^ 2 * sigInv r X (X.B.map Z))) : ℝ) : ℂ) *
        ⟪(h : E3 → Vec3C) (X.B.map Z), (physTest hF θ hc hd) Z⟫_ℂ := by
    push_cast; ring
  rw [e, key]

end TestField

/-! ## 7. The tensor pairing (P1): `D_j = Dop ∘ T_j`

For `w ∈ L²`, `⟪Dop w, tst θ⟫ = ⟪w, G⟫` whenever `G` is the formal adjoint `errAdj (cD, dD)` of the
cut error operator applied to `ψ = physTest θ` (`inner_Dop_tst`: Plancherel, integration by parts
on `C¹_c` fields, density). With `G = T_j V`, `V = dsF (testOf θ)`, and the isometry `T_j`, this is
`divF u (testOf θ)` (`inner_Dop_tr_tst`); the chain identity `errAdj ψ = s · (dsF testOf θ) ∘ Φ`
(C1's `chain_dsF`) is its hypothesis `hchain`. -/

section TensorPair

open MathlibExt.Analysis.Scattering.DivL2Extension3D (L12 toHm1 toHm1_ae fourierVec C1c toL2
  toL2_ae denseRange_toL2 vec mem_C1c)
open MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D (errOp)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D (coordDeriv)
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (S6 L2S)
open MathlibExt.Analysis.Scattering.DivCutSplit3D (CutData)
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2 (memLp_two_fourier
  integral_conj_mul_fourier_eq)

variable {F : ℝ}

lemma integrable_conj_mul {f g : E3 → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable fun x => starRingEnd ℂ (f x) * g x := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply, mul_comm]

/-- The `l`-th component of a Schwartz 3-vector field. -/
def compV (φ : SchwartzMap E3 V3) (l : Fin 3) (x : E3) : ℂ := φ x l

lemma compV_eq (φ : SchwartzMap E3 V3) (l : Fin 3) :
    compV φ l = (EuclideanSpace.proj (𝕜 := ℂ) l) ∘ (φ : E3 → V3) := rfl

lemma integrable_compV (φ : SchwartzMap E3 V3) (l : Fin 3) : Integrable (compV φ l) := by
  rw [compV_eq]; exact (EuclideanSpace.proj (𝕜 := ℂ) l).integrable_comp φ.integrable

lemma memLp_compV (φ : SchwartzMap E3 V3) (l : Fin 3) : MemLp (compV φ l) 2 := by
  rw [compV_eq]; exact (EuclideanSpace.proj (𝕜 := ℂ) l).comp_memLp' (φ.memLp 2)

lemma contDiff_compV (φ : SchwartzMap E3 V3) (l : Fin 3) : ContDiff ℝ 1 (compV φ l) := by
  rw [compV_eq]
  exact ((EuclideanSpace.proj (𝕜 := ℂ) l).restrictScalars ℝ).contDiff.comp (φ.smooth 1)

lemma fourier_compV (φ : SchwartzMap E3 V3) (l : Fin 3) (ν : E3) :
    𝓕 (compV φ l) ν = 𝓕 φ ν l := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  have hi : Integrable (fun v => 𝐞 (-inner ℝ v ν) • (φ : E3 → V3) v) :=
    (Real.fourierIntegral_convergent_iff ν).2 φ.integrable
  exact (EuclideanSpace.proj (𝕜 := ℂ) l).integral_comp_comm hi

/-- **Plancherel against a frequency test**: `⟪toHm1 g, tst θ⟫ = Σ_l ∫ conj(g_l) ψ_l`,
`ψ = physTest θ`. -/
theorem inner_toHm1_tst (hF : 0 < F) {g : Fin 3 → E3 → ℂ} (hg : L12 g) (θ : E3 → V3)
    (hc : HasCompactSupport θ) (hd : ContDiff ℝ ∞ θ) :
    ⟪toHm1 hF g hg, tst hF θ hc hd⟫_ℂ =
      ∑ l, ∫ x, starRingEnd ℂ (g l x) * compV (physTest hF θ hc hd) l x := by
  have := isFiniteMeasureOnCompacts_hm1Meas hF
  set φ := physTest hF θ hc hd
  rw [L2.inner_def]
  have e1 : ∫ ν, ⟪(toHm1 hF g hg : E3 → V3) ν, (tst hF θ hc hd : E3 → V3) ν⟫_ℂ ∂hm1Meas F =
      ∫ ν, ⟪fourierVec g ν, θ ν⟫_ℂ ∂hm1Meas F := by
    refine integral_congr_ae ?_
    filter_upwards [toHm1_ae hF hg, (hd.continuous.memLp_of_hasCompactSupport
      (μ := hm1Meas F) hc).coeFn_toLp] with ν h1 h2
    rw [h1]; congr 1
  rw [e1, integral_withDensity_eq_integral_toReal_smul (measurable_hm1Wt F)
    (Filter.Eventually.of_forall fun ν => hm1Wt_lt_top hF ν)]
  have e2 : ∀ ν, (hm1Wt F ν).toReal • ⟪fourierVec g ν, θ ν⟫_ℂ =
      ∑ l, starRingEnd ℂ (𝓕 (g l) ν) * 𝓕 (compV φ l) ν := by
    intro ν
    have h1 : (hm1Wt F ν).toReal • ⟪fourierVec g ν, θ ν⟫_ℂ = ⟪fourierVec g ν, wTest F θ ν⟫_ℂ := by
      rw [wTest, inner_smul_right, hm1Wt,
        ENNReal.toReal_ofReal (one_div_nonneg.2 (zetaSq_pos hF ν).le), Complex.real_smul]
    rw [h1, ← fourier_physTest hF θ hc hd ν, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [fourier_compV, RCLike.inner_apply, mul_comm]
    rfl
  simp_rw [e2]
  rw [integral_finsetSum _ fun l _ => integrable_conj_mul
    (memLp_two_fourier ((hg.int l)) (hg.memLp l))
    (memLp_two_fourier (integrable_compV φ l) (memLp_compV φ l))]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact integral_conj_mul_fourier_eq (hg.int l) (hg.memLp l) (integrable_compV φ l)
    (memLp_compV φ l)

lemma integrable_mul_cs {a b : E3 → ℂ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hb : Continuous b) : Integrable fun x => a x * b x :=
  (ha.mul hb).integrable_of_hasCompactSupport (hac.mul_right (f' := b))

lemma continuous_coordDeriv {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (k : Fin 3) :
    Continuous (coordDeriv k f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma hasCompactSupport_coordDeriv {f : E3 → ℂ} (hf : HasCompactSupport f) (k : Fin 3) :
    HasCompactSupport (coordDeriv k f) :=
  hf.fderiv_apply (𝕜 := ℝ) _

lemma coordDeriv_conj (u : E3 → ℂ) (k : Fin 3) (x : E3) :
    coordDeriv k (fun y => starRingEnd ℂ (u y)) x = starRingEnd ℂ (coordDeriv k u x) := by
  unfold coordDeriv
  have : (fun y => starRingEnd ℂ (u y)) = Complex.conjCLE ∘ u := rfl
  rw [this, Complex.conjCLE.comp_fderiv]; rfl

/-- **Integration by parts, one coordinate**: `∫ conj(∂_k u) f = -∫ conj(u) ∂_k f` for `u ∈ C¹_c`,
`f ∈ C¹`. -/
lemma integral_conj_coordDeriv_mul {u f : E3 → ℂ} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (hf : ContDiff ℝ 1 f) (k : Fin 3) :
    ∫ x, starRingEnd ℂ (coordDeriv k u x) * f x =
      -∫ x, starRingEnd ℂ (u x) * coordDeriv k f x := by
  set g : E3 → ℂ := fun y => starRingEnd ℂ (u y)
  have hg : ContDiff ℝ 1 g := Complex.conjCLE.contDiff.comp hu
  have hgc : HasCompactSupport g := huc.comp_left (map_zero _)
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f) (g := g)
    (v := EuclideanSpace.single k (1 : ℝ))
    ((integrable_mul_cs hg.continuous hgc (continuous_coordDeriv hf k)).congr
      (.of_forall fun x => mul_comm _ _))
    ((integrable_mul_cs (continuous_coordDeriv hg k) (hasCompactSupport_coordDeriv hgc k)
      hf.continuous).congr (.of_forall fun x => mul_comm _ _))
    ((integrable_mul_cs hg.continuous hgc hf.continuous).congr
      (.of_forall fun x => mul_comm _ _))
    (fun x _ => (hf.differentiable one_ne_zero) x) (fun x _ => (hg.differentiable one_ne_zero) x)
  have e1 : ∀ x, starRingEnd ℂ (coordDeriv k u x) * f x =
      f x * fderiv ℝ g x (EuclideanSpace.single k 1) := fun x => by
    rw [← coordDeriv_conj, mul_comm]; rfl
  have e2 : ∀ x, starRingEnd ℂ (u x) * coordDeriv k f x =
      fderiv ℝ f x (EuclideanSpace.single k 1) * g x := fun x => mul_comm _ _
  simp_rw [e1, e2]; exact key

/-- The formal adjoint of `errOp c d` on a 3-vector field `ψ`:
`(errAdj ψ)_i = Σ_l (−Σ_k ∂_k (c_{lik} ψ_l) + d_{li} ψ_l)`. -/
def errAdj (c : Fin 3 → Fin 6 → Fin 3 → E3 → ℝ) (d : Fin 3 → Fin 6 → E3 → ℝ)
    (ψ : Fin 3 → E3 → ℂ) (i : Fin 6) (x : E3) : ℂ :=
  ∑ l, ((-∑ k, coordDeriv k (fun y => (c l i k y : ℂ) * ψ l y) x) + (d l i x : ℂ) * ψ l x)

/-- **Integration by parts for `errOp`** on `C¹_c` fields `t` against `C¹` fields `ψ`:
`Σ_l ∫ conj((errOp c d t)_l) ψ_l = Σ_i ∫ conj(t_i) (errAdj c d ψ)_i`. -/
theorem integral_errOp_pair {c : Fin 3 → Fin 6 → Fin 3 → E3 → ℝ} {d : Fin 3 → Fin 6 → E3 → ℝ}
    (hc : ∀ j i k, ContDiff ℝ 1 (c j i k)) (hd : ∀ j i, Continuous (d j i))
    {ψ : Fin 3 → E3 → ℂ} (hψ : ∀ l, ContDiff ℝ 1 (ψ l)) (t : C1c) :
    ∑ l, ∫ x, starRingEnd ℂ (errOp c d t l x) * ψ l x =
      ∑ i, ∫ x, starRingEnd ℂ ((t : Fin 6 → E3 → ℂ) i x) * errAdj c d ψ i x := by
  set u : Fin 6 → E3 → ℂ := (t : Fin 6 → E3 → ℂ)
  have hu : ∀ i, ContDiff ℝ 1 (u i) := fun i => (t.2 i).1
  have huc : ∀ i, HasCompactSupport (u i) := fun i => (t.2 i).2
  have hcψ : ∀ l i k, ContDiff ℝ 1 fun y => (c l i k y : ℂ) * ψ l y := fun l i k =>
    (Complex.ofRealCLM.contDiff.comp (hc l i k)).mul (hψ l)
  have hdψ : ∀ l i, Continuous fun y => (d l i y : ℂ) * ψ l y := fun l i =>
    (Complex.continuous_ofReal.comp (hd l i)).mul (hψ l).continuous
  have iA : ∀ l i k, Integrable fun x => starRingEnd ℂ (coordDeriv k (u i) x) *
      ((c l i k x : ℂ) * ψ l x) := fun l i k =>
    integrable_mul_cs (Complex.continuous_conj.comp (continuous_coordDeriv (hu i) k))
      ((hasCompactSupport_coordDeriv (huc i) k).comp_left (map_zero _)) (hcψ l i k).continuous
  have iA' : ∀ l i k, Integrable fun x => starRingEnd ℂ (u i x) *
      coordDeriv k (fun y => (c l i k y : ℂ) * ψ l y) x := fun l i k =>
    integrable_mul_cs (Complex.continuous_conj.comp (hu i).continuous)
      ((huc i).comp_left (map_zero _)) (continuous_coordDeriv (hcψ l i k) k)
  have iB : ∀ l i, Integrable fun x => starRingEnd ℂ (u i x) * ((d l i x : ℂ) * ψ l x) :=
    fun l i => integrable_mul_cs (Complex.continuous_conj.comp (hu i).continuous)
      ((huc i).comp_left (map_zero _)) (hdψ l i)
  have eL : ∀ l x, starRingEnd ℂ (errOp c d u l x) * ψ l x =
      (∑ i, ∑ k, starRingEnd ℂ (coordDeriv k (u i) x) * ((c l i k x : ℂ) * ψ l x)) +
        ∑ i, starRingEnd ℂ (u i x) * ((d l i x : ℂ) * ψ l x) := fun l x => by
    simp only [errOp, map_add, map_sum, map_mul, Complex.conj_ofReal, add_mul, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · exact Finset.sum_congr rfl fun k _ => by ring
    · ring
  have eR : ∀ i x, starRingEnd ℂ (u i x) * errAdj c d ψ i x =
      ∑ l, ((-∑ k, starRingEnd ℂ (u i x) * coordDeriv k (fun y => (c l i k y : ℂ) * ψ l y) x) +
        starRingEnd ℂ (u i x) * ((d l i x : ℂ) * ψ l x)) := fun i x => by
    simp only [errAdj, Finset.mul_sum, mul_add, mul_neg]
  simp_rw [eL, eR]
  have hL : ∀ l, ∫ x, ((∑ i, ∑ k, starRingEnd ℂ (coordDeriv k (u i) x) *
      ((c l i k x : ℂ) * ψ l x)) + ∑ i, starRingEnd ℂ (u i x) * ((d l i x : ℂ) * ψ l x)) =
      ∑ i, ((-∑ k, ∫ x, starRingEnd ℂ (u i x) *
        coordDeriv k (fun y => (c l i k y : ℂ) * ψ l y) x) +
        ∫ x, starRingEnd ℂ (u i x) * ((d l i x : ℂ) * ψ l x)) := fun l => by
    rw [integral_add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => iA l i k)
      (integrable_finsetSum _ fun i _ => iB l i),
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => iA l i k,
      integral_finsetSum _ fun i _ => iB l i, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun k _ => iA l i k, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    exact integral_conj_coordDeriv_mul (hu i) (huc i) (hcψ l i k) k
  have hR : ∀ i, ∫ x, ∑ l, ((-∑ k, starRingEnd ℂ (u i x) *
      coordDeriv k (fun y => (c l i k y : ℂ) * ψ l y) x) +
        starRingEnd ℂ (u i x) * ((d l i x : ℂ) * ψ l x)) =
      ∑ l, ((-∑ k, ∫ x, starRingEnd ℂ (u i x) *
        coordDeriv k (fun y => (c l i k y : ℂ) * ψ l y) x) +
        ∫ x, starRingEnd ℂ (u i x) * ((d l i x : ℂ) * ψ l x)) := fun i => by
    have iS : ∀ l, Integrable fun x => -∑ k, starRingEnd ℂ (u i x) *
        coordDeriv k (fun y => (c l i k y : ℂ) * ψ l y) x := fun l =>
      (integrable_finsetSum _ fun k _ => iA' l i k).neg
    have iT : ∀ l, Integrable fun x => (-∑ k, starRingEnd ℂ (u i x) *
        coordDeriv k (fun y => (c l i k y : ℂ) * ψ l y) x) +
          starRingEnd ℂ (u i x) * ((d l i x : ℂ) * ψ l x) := fun l => (iS l).add (iB l i)
    rw [integral_finsetSum _ fun l _ => iT l]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_add (iS l) (iB l i), integral_neg, integral_finsetSum _ fun k _ => iA' l i k]
  simp_rw [hL, hR]
  exact Finset.sum_comm

/-- `⟪toL2 t, G⟫ = Σ_i ∫ conj(t_i) G_i`. -/
lemma inner_toL2 (t : C1c) (G : L2S) :
    ⟪toL2 t, G⟫_ℂ = ∑ i, ∫ x, starRingEnd ℂ ((t : Fin 6 → E3 → ℂ) i x) * (G : E3 → S6) x i := by
  rw [L2.inner_def]
  have e : ∀ᵐ x ∂(volume : Measure E3), ⟪(toL2 t : E3 → S6) x, (G : E3 → S6) x⟫_ℂ =
      ∑ i, starRingEnd ℂ ((t : Fin 6 → E3 → ℂ) i x) * (G : E3 → S6) x i := by
    filter_upwards [toL2_ae t] with x hx
    rw [hx, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply, mul_comm]
    rfl
  have hG : ∀ i, MemLp (fun x => (G : E3 → S6) x i) 2 :=
    fun i => (EuclideanSpace.proj (𝕜 := ℂ) i).comp_memLp' (Lp.memLp G)
  rw [integral_congr_ae e, integral_finsetSum _ fun i _ => integrable_conj_mul
    ((t.2 i).1.continuous.memLp_of_hasCompactSupport (t.2 i).2) (hG i)]

/-- **The tensor pairing on Lebesgue `L²` (P1, Lebesgue side).** If `G ∈ L²` is the formal adjoint
`errAdj (cD, dD) ψ` of the box's cut error operator at `ψ = physTest θ`, then
`⟪Dop w, tst θ⟫ = ⟪w, G⟫` for every `w ∈ L²`. -/
theorem inner_Dop_tst (B : CutData) (hF : 0 < F) (a₁ a₂ b : ℝ) (θ : E3 → V3)
    (hc : HasCompactSupport θ) (hd : ContDiff ℝ ∞ θ) (G : L2S)
    (hG : ∀ᵐ x ∂(volume : Measure E3), ∀ i, (G : E3 → S6) x i =
      errAdj B.cD (B.dD F a₁ a₂ b) (compV (physTest hF θ hc hd)) i x) (w : L2S) :
    ⟪B.Dop hF a₁ a₂ b w, tst hF θ hc hd⟫_ℂ = ⟪w, G⟫_ℂ := by
  refine denseRange_toL2.induction_on w (isClosed_eq ?_ ?_) fun t => ?_
  · exact (B.Dop hF a₁ a₂ b).continuous.inner continuous_const
  · exact continuous_id.inner continuous_const
  rw [B.Dop_toL2, inner_toHm1_tst, integral_errOp_pair B.contDiff_cD (B.continuous_dD F a₁ a₂ b)
    (fun l => contDiff_compV _ l) t, inner_toL2]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [hG] with x hx
  rw [hx i]

section ChartPair

variable {ch : ScatChart} (r : ℝ) (X : ChartBox ch)

lemma memLp_dsF_testOf (hx : ContDiffOn ℝ ∞ ch.x ch.region) (hF : 0 < F) (θ : E3 → V3)
    (hc : HasCompactSupport θ) (hd : ContDiff ℝ ∞ θ) :
    MemLp (ch.dsF F (testOf r X hF θ hc hd)) 2 (ch.measureF r) :=
  have hv := isTestField_testOf r X hx hF θ hc hd
  MathlibExt.Analysis.Scattering.PotentialsDensity3D.memLp_dsF ch F r (hv.1.of_le (by simp))
    hv.2.1 hv.2.2

/-- **The tensor pairing (P1).** For `D_j = Dop ∘ T_j`: if the box's cut error operator has formal
adjoint `errAdj ψ = s · (dsF testOf θ) ∘ Φ` at `ψ = physTest θ` (the chain identity `hchain`,
C1's `chain_dsF`), then `⟪Dop (T_j u), tst θ⟫ = ∫ ⟪u, dsF (testOf θ)⟫ dμ_r`. -/
theorem inner_Dop_tr_tst (hx : ContDiffOn ℝ ∞ ch.x ch.region) (B : CutData) (hF : 0 < F)
    (a₁ a₂ b : ℝ) (θ : E3 → V3) (hc : HasCompactSupport θ) (hd : ContDiff ℝ ∞ θ)
    (hchain : ∀ Z i, errAdj B.cD (B.dD F a₁ a₂ b) (compV (physTest hF θ hc hd)) i Z =
      (sT ch r X.B Z : ℂ) * ch.dsF F (testOf r X hF θ hc hd) (X.B.map Z) i)
    (u : ch.L2F r) :
    ⟪B.Dop hF a₁ a₂ b (tr ch r X.B u), tst hF θ hc hd⟫_ℂ =
      ∫ z, ⟪(u : E3 → Sym6) z, ch.dsF F (testOf r X hF θ hc hd) z⟫_ℂ ∂ch.measureF r := by
  have hV := memLp_dsF_testOf r X hx hF θ hc hd
  set V : ch.L2F r := hV.toLp _
  rw [inner_Dop_tst B hF a₁ a₂ b θ hc hd (tr ch r X.B V) ?_, LinearIsometry.inner_map_map,
    L2.inner_def]
  · refine integral_congr_ae ?_
    filter_upwards [hV.coeFn_toLp] with z hz
    rw [hz]
  · filter_upwards [tr_ae ch r X.B V, ae_pull ch r X.B hV.coeFn_toLp] with Z h1 h2 i
    rw [h1, hchain]
    by_cases hs : sT ch r X.B Z = 0
    · simp [hs]
    · rw [PiLp.smul_apply, h2 hs, smul_eq_mul]

end ChartPair

/-! ## 7b. The chain identity from coefficients `α` (step toward `BoxFamily.chain`)

If the box's cut data has total coefficients `cFr + c = −α_kᵀ`, `dFr + d = α_0ᵀ − Σ_k ∂_k α_kᵀ`
(`α` real, `C¹`), then `errAdj (cD, dD) ψ = Σ_m α_m ∂_m (φ ψ) + α_0 φ ψ` (`errAdj_alpha`, one
product rule); this is C1's `chain_dsF` right-hand side for the transported field `φ ψ`. -/

section ChainAlpha

open MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D (dphi coordDeriv_mul)
open MathlibExt.Analysis.Scattering.DivCutSplit3D (cFr dFr cTot dTot)

lemma dphi_neg (a : E3 → ℝ) (k : Fin 3) (y : E3) : dphi (fun y => -a y) k y = -dphi a k y := by
  simp [dphi]

/-- **The product rule for the formal adjoint.** -/
theorem errAdj_alpha (B : CutData) (F a₁ a₂ b : ℝ)
    (α : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℝ) (hα : ∀ m i l, ContDiff ℝ 1 (α (some m) i l))
    (hc : ∀ l i k y, cFr l i k y + B.c l i k y = -α (some k) i l y)
    (hd : ∀ l i y, dFr F a₁ a₂ b l i y + B.d l i y =
      α none i l y - ∑ k, dphi (α (some k) i l) k y)
    {ψ : Fin 3 → E3 → ℂ} (hψ : ∀ l, ContDiff ℝ 1 (ψ l)) (i : Fin 6) (Z : E3) :
    errAdj B.cD (B.dD F a₁ a₂ b) ψ i Z =
      ∑ l, ∑ m, (α (some m) i l Z : ℂ) * coordDeriv m (fun y => (B.φ y : ℂ) * ψ l y) Z +
        ∑ l, (α none i l Z : ℂ) * ((B.φ Z : ℂ) * ψ l Z) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hY : DifferentiableAt ℝ (fun y => (B.φ y : ℂ) * ψ l y) Z :=
    ((Complex.ofRealCLM.contDiff.comp B.contDiff1).mul (hψ l)).differentiable one_ne_zero Z
  have hk : ∀ k, coordDeriv k (fun y => (B.cD l i k y : ℂ) * ψ l y) Z =
      (-α (some k) i l Z : ℂ) * coordDeriv k (fun y => (B.φ y : ℂ) * ψ l y) Z +
        (-dphi (α (some k) i l) k Z : ℂ) * ((B.φ Z : ℂ) * ψ l Z) := fun k => by
    have e : (fun y => (B.cD l i k y : ℂ) * ψ l y) =
        fun y => ((-α (some k) i l y : ℝ) : ℂ) * ((B.φ y : ℂ) * ψ l y) := by
      funext y
      simp only [CutData.cD, cTot, hc]
      push_cast; ring
    rw [e, coordDeriv_mul (φ := fun y => -α (some k) i l y)
      ((hα k i l).differentiable one_ne_zero Z).neg hY, dphi_neg]
    push_cast; ring
  simp only [hk]
  have e2 : (B.dD F a₁ a₂ b l i Z : ℂ) =
      (B.φ Z : ℂ) * ((α none i l Z : ℂ) - ∑ k, (dphi (α (some k) i l) k Z : ℂ)) := by
    simp only [CutData.dD, dTot, hd]
    push_cast; ring
  rw [e2]
  simp only [neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_add, neg_neg,
    mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  have e3 : ∑ x, (B.φ Z : ℂ) * (dphi (α (some x) i l) x Z : ℂ) * ψ l Z =
      ∑ x, (dphi (α (some x) i l) x Z : ℂ) * ((B.φ Z : ℂ) * ψ l Z) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [e3]
  ring

end ChainAlpha

section ChainOfAlpha

open MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D (dphi)
open MathlibExt.Analysis.Scattering.DivCutSplit3D (cFr dFr)

variable {ch : ScatChart} (r : ℝ) (X : ChartBox ch)

lemma sT_mul_sigInv {Z : E3} (hz : X.B.map Z ∈ ch.region) :
    sT ch r X.B Z * sigInv r X (X.B.map Z) = 1 := by
  have key := sT_sq_mul_sigInv r X hz
  have hd : (0 : ℝ) < ch.dens r (X.B.map Z) := by
    rw [ScatChart.dens, Set.indicator_of_mem hz, Real.coe_toNNReal _ (ch.weight_pos r hz).le]
    exact ch.weight_pos r hz
  have hpos : 0 < sT ch r X.B Z := Real.sqrt_pos.2 (mul_pos X.B.jac_pos hd)
  have : sT ch r X.B Z * (sT ch r X.B Z * sigInv r X (X.B.map Z)) = sT ch r X.B Z * 1 := by
    rw [← mul_assoc, ← sq, key, mul_one]
  exact mul_left_cancel₀ hpos.ne' this

lemma tsupport_testOf_subset {F : ℝ} (hF : 0 < F) (θ : E3 → V3) (hc : HasCompactSupport θ)
    (hd : ContDiff ℝ ∞ θ) : tsupport (testOf r X hF θ hc hd) ⊆ tsupport X.χ :=
  (tsupport_smul_subset_left _ _).trans <| (tsupport_comp_subset Complex.ofReal_zero _).trans
    (tsupport_mul_subset_left (f := X.χ))

/-- The transported test is `φ ψ` near every point whose image lies in the region. -/
lemma tr_testOf_eventually {φ₀ : E3 → ℝ} (hφ : ∀ Z, φ₀ Z = X.χ (X.B.map Z)) {F : ℝ} (hF : 0 < F)
    (θ : E3 → V3) (hc : HasCompactSupport θ) (hd : ContDiff ℝ ∞ θ) (l : Fin 3) {Z : E3}
    (hz : X.B.map Z ∈ ch.region) :
    (fun Y => (sT ch r X.B Y : ℂ) * testOf r X hF θ hc hd (X.B.map Y) l) =ᶠ[nhds Z]
      fun Y => (φ₀ Y : ℂ) * compV (physTest hF θ hc hd) l Y := by
  have hU : ∀ᶠ Y in nhds Z, X.B.map Y ∈ ch.region :=
    X.B.continuous_map.continuousAt.preimage_mem_nhds (ch.isOpen_region.mem_nhds hz)
  filter_upwards [hU] with Y hY
  rw [testOf_map, hφ, PiLp.smul_apply, smul_eq_mul, compV]
  have h1 := sT_mul_sigInv r X hY
  calc (sT ch r X.B Y : ℂ) * (((X.χ (X.B.map Y) * sigInv r X (X.B.map Y) : ℝ) : ℂ) *
        (physTest hF θ hc hd) Y l)
      = ((X.χ (X.B.map Y) * (sT ch r X.B Y * sigInv r X (X.B.map Y)) : ℝ) : ℂ) *
        (physTest hF θ hc hd) Y l := by push_cast; ring
    _ = _ := by rw [h1, mul_one]

/-- **The chain identity from coefficients `α`.** If the cut data's totals are `−α_kᵀ` and
`α_0ᵀ − Σ ∂_k α_kᵀ` (`hcα`, `hdα`), `φ = χ ∘ Φ`, and C1's `chain_dsF` holds with coefficients `α`
for `w = testOf θ` at every point of `Φ⁻¹ (tsupport χ)` (`hchainα`, its right-hand side verbatim
with `s = sT`), then `BoxFamily.chain` holds for this box. -/
theorem chain_of_alpha (B : CutData) (hφ : ∀ Z, B.φ Z = X.χ (X.B.map Z)) {F : ℝ} (hF : 0 < F)
    (a₁ a₂ b : ℝ) (α : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℝ)
    (hα : ∀ m i l, ContDiff ℝ 1 (α (some m) i l))
    (hcα : ∀ l i k y, cFr l i k y + B.c l i k y = -α (some k) i l y)
    (hdα : ∀ l i y, dFr F a₁ a₂ b l i y + B.d l i y =
      α none i l y - ∑ k, dphi (α (some k) i l) k y)
    (θ : E3 → V3) (hc : HasCompactSupport θ) (hd : ContDiff ℝ ∞ θ)
    (hchainα : ∀ Z, X.B.map Z ∈ tsupport X.χ → ∀ i,
      (sT ch r X.B Z : ℂ) * ch.dsF F (testOf r X hF θ hc hd) (X.B.map Z) i =
        ∑ l, ∑ m, (α (some m) i l Z : ℂ) * coordDeriv m
            (fun Y => (sT ch r X.B Y : ℂ) * testOf r X hF θ hc hd (X.B.map Y) l) Z +
          ∑ l, (α none i l Z : ℂ) * ((sT ch r X.B Z : ℂ) * testOf r X hF θ hc hd (X.B.map Z) l))
    (Z : E3) (i : Fin 6) :
    errAdj B.cD (B.dD F a₁ a₂ b) (compV (physTest hF θ hc hd)) i Z =
      (sT ch r X.B Z : ℂ) * ch.dsF F (testOf r X hF θ hc hd) (X.B.map Z) i := by
  rw [errAdj_alpha B F a₁ a₂ b α hα hcα hdα (fun l => contDiff_compV _ l)]
  by_cases hZ : X.B.map Z ∈ tsupport X.χ
  · have hz : X.B.map Z ∈ ch.region := X.supp hZ
    rw [hchainα Z hZ i]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      congr 1
      unfold coordDeriv
      rw [(tr_testOf_eventually r X hφ hF θ hc hd l hz).fderiv_eq]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [(tr_testOf_eventually r X hφ hF θ hc hd l hz).eq_of_nhds]
  · have h0 : ∀ᶠ Y in nhds Z, X.χ (X.B.map Y) = 0 :=
      X.B.continuous_map.continuousAt.preimage_mem_nhds
        ((notMem_tsupport_iff_eventuallyEq).1 hZ)
    have hzero : ∀ l, (fun Y => (B.φ Y : ℂ) * compV (physTest hF θ hc hd) l Y) =ᶠ[nhds Z]
        fun _ => 0 := fun l => by
      filter_upwards [h0] with Y hY
      rw [hφ, hY]; simp
    have hφZ : B.φ Z = 0 := by rw [hφ]; exact h0.self_of_nhds
    have hT : X.B.map Z ∉ tsupport (testOf r X hF θ hc hd) :=
      fun h => hZ (tsupport_testOf_subset r X hF θ hc hd h)
    rw [ch.dsF_eq_zero_of_notMem F hT]
    simp only [hφZ, Complex.ofReal_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
      PiLp.zero_apply]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m _ => ?_
    have : coordDeriv m (fun Y => (B.φ Y : ℂ) * compV (physTest hF θ hc hd) l Y) Z = 0 := by
      unfold coordDeriv
      rw [(hzero l).fderiv_eq]; simp
    rw [this, mul_zero]

end ChainOfAlpha

section FrozenCheck

open MathlibExt.Analysis.Scattering.DivCutSplit3D (cFr dFr)
open MathlibExt.Analysis.Scattering.GaugeCoeffToBox3D (dsCoefR dsCoefG stdE stdC kd)
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (symIdx symCoef modelΓ bendMat)

set_option linter.flexible false in
/-- **Frozen check, first order**: `cFr_{lik} = −α_k[i, l]` for the model coefficients (the
frozen `alphaF`, `dsCoefR_model`). `54` entries, `fin_cases`. -/
theorem cFr_eq_model (F a₁ a₂ b : ℝ) (l : Fin 3) (i : Fin 6) (k : Fin 3) (y : E3) :
    cFr l i k y = -dsCoefR stdE (stdC F) (modelΓ a₁ a₂ b) (some k) i l := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  fin_cases l <;> fin_cases i <;> fin_cases k <;>
    simp [cFr, dsCoefG, stdE, kd, symIdx, symCoef] <;> field_simp <;> linarith

set_option linter.flexible false in
/-- **Frozen check, zeroth order**: `dFr_{li} = α_0[i, l]` (constant frozen coefficients, so the
`Σ ∂_k α_k` term vanishes). `18` entries, `fin_cases`. -/
theorem dFr_eq_model (F a₁ a₂ b : ℝ) (l : Fin 3) (i : Fin 6) (y : E3) :
    dFr F a₁ a₂ b l i y = dsCoefR stdE (stdC F) (modelΓ a₁ a₂ b) none i l := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  fin_cases l <;> fin_cases i <;>
    simp [dFr, dsCoefG, stdC, kd, symIdx, symCoef, modelΓ, bendMat] <;> field_simp <;>
    (try rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]) <;> linarith

end FrozenCheck

end TensorPair

/-! ## 2. Box data from duality -/

variable {K : ChartClass}

/-- **Box data by duality.** Per box `j`: the box divergence `D j` of tensors and the same map `O j`
on one-forms (into `Hm1F F`), a chart test one-form `test j θ` for each frequency test `θ`, and the
pairing identities: `D j u` and `O j h` pair with `θ` as `divF u` and `embOne h` read at
`test j θ`. The box norms' cut-offs `cut` and `H¹` norms `h1` on `L2F` ride along. -/
structure DualBox (c : ChartAt K) (F : ℝ) where
  ι : Type
  hF : 0 < F
  D : ι → c.ch.L2F K.r → Hm1F F
  O : ι → c.ch.L2F1 K.r → Hm1F F
  test : ι → (E3 → V3) → (E3 → Vec3C)
  pairD : ∀ j u θ (hc : HasCompactSupport θ) (hd : ContDiff ℝ ∞ θ),
    ⟪D j u, tst hF θ hc hd⟫_ℂ = divF c F u (test j θ)
  pairO : ∀ j h θ (hc : HasCompactSupport θ) (hd : ContDiff ℝ ∞ θ),
    ⟪O j h, tst hF θ hc hd⟫_ℂ = embOne c h (test j θ)
  cut : ι → c.ch.L2F K.r → c.ch.L2F K.r
  h1 : ι → c.ch.L2F K.r → ℝ
  h1_nonneg : ∀ j v, 0 ≤ h1 j v

namespace DualBox

variable {c : ChartAt K} {F : ℝ} (X : DualBox c F)

/-- The box norms: `#1729`'s `boxNormsL2` shape on `L2F` (`W = ι → Hm1F F`, `cutW j = id`,
`hm1 j g = ‖g j‖`). -/
def boxNorms : BoxNorms X.ι (c.ch.L2F K.r) (X.ι → Hm1F F) where
  cut := X.cut
  cutW _ g := g
  h1 := X.h1
  hm1 j g := ‖g j‖
  h1_nonneg := X.h1_nonneg
  hm1_nonneg _ _ := norm_nonneg _

/-- **compat by duality**: if `δ_F u` is the one-form `h` as a distribution, then
`D j u = O j h` in every box. -/
theorem compat (u : c.ch.L2F K.r) (h : c.ch.L2F1 K.r) (hd : divF c F u = embOne c h) (j : X.ι) :
    X.D j u = X.O j h := by
  refine sub_eq_zero.1 (eq_zero_of_inner_tst X.hF fun θ hc hθ => ?_)
  rw [inner_sub_left, X.pairD, X.pairO, hd, sub_self]

/-- **5d's `BoxData`**, with `compat` proved. -/
def toBoxData : BoxData c F where
  ι := X.ι
  W := X.ι → Hm1F F
  B := X.boxNorms
  div u j := X.D j u
  one h j := X.O j h
  compat u h hd := funext (X.compat u h hd)

/-- The `H⁻¹_box` square of the box data is `Σ_j ‖g j‖²` (ruling 6.1, `hm1BoxSq_deltaBox`). -/
theorem hm1BoxSq_toBoxData (g : X.ι → Hm1F F) :
    X.toBoxData.B.hm1BoxSq g = ∑' j, ENNReal.ofReal ‖g j‖ ^ 2 := rfl

theorem toBoxData_div (u : c.ch.L2F K.r) (j : X.ι) : X.toBoxData.div u j = X.D j u := rfl

theorem toBoxData_one (h : c.ch.L2F1 K.r) (j : X.ι) : X.toBoxData.one h j = X.O j h := rfl

end DualBox

/-! ## 8. The concrete instance: transported boxes -/

open MathlibExt.Analysis.Scattering.DivCutSplit3D (CutData)

/-- **A family of transported boxes** on the chart `c`: per box `j`, the affine box and its chart
cut-off (`X j`), the box's cut error coefficients (`B j`, `#1729`'s `CutData`) and frozen
parameters, the chain identity `errAdj ψ = s · (dsF testOf θ) ∘ Φ` (hypothesis `chain`, to be
discharged from C1's `chain_dsF`), `x` smooth on the region, and the box norms' cut-offs and `H¹`
norms. -/
structure BoxFamily (c : ChartAt K) (F : ℝ) where
  ι : Type
  hF : 0 < F
  hx : ContDiffOn ℝ ∞ c.ch.x c.ch.region
  X : ι → ChartBox c.ch
  B : ι → CutData
  a₁ : ι → ℝ
  a₂ : ι → ℝ
  b : ι → ℝ
  chain : ∀ j θ (hc : HasCompactSupport θ) (hd : ContDiff ℝ ∞ θ) Z i,
    errAdj (B j).cD ((B j).dD F (a₁ j) (a₂ j) (b j)) (compV (physTest hF θ hc hd)) i Z =
      (sT c.ch K.r (X j).B Z : ℂ) * c.ch.dsF F (testOf K.r (X j) hF θ hc hd) ((X j).B.map Z) i
  cut : ι → c.ch.L2F K.r → c.ch.L2F K.r
  h1 : ι → c.ch.L2F K.r → ℝ
  h1_nonneg : ∀ j v, 0 ≤ h1 j v

namespace BoxFamily

variable {c : ChartAt K} {F : ℝ} (Y : BoxFamily c F)

/-- `D_j = Dop_j ∘ T_j` (the agreed form). -/
def D (j : Y.ι) (u : c.ch.L2F K.r) : Hm1F F :=
  (Y.B j).Dop Y.hF (Y.a₁ j) (Y.a₂ j) (Y.b j) (tr c.ch K.r (Y.X j).B u)

/-- `O_j h = 𝓕 (χ_j T_j h)` in `Hm1F F`. -/
def O (j : Y.ι) (h : c.ch.L2F1 K.r) : Hm1F F :=
  emb Y.hF (𝓕 (trCut c.ch K.r (Y.X j).B (Y.X j).smooth.continuous.measurable (Y.X j).le_one h))

/-- The test one-form of box `j` (`testOf`, read as `0` off smooth compactly supported `θ`). -/
def test (j : Y.ι) (θ : E3 → V3) : E3 → Vec3C := by
  classical
  exact if h : HasCompactSupport θ ∧ ContDiff ℝ ∞ θ then testOf K.r (Y.X j) Y.hF θ h.1 h.2 else 0

lemma test_eq (j : Y.ι) (θ : E3 → V3) (hc : HasCompactSupport θ) (hd : ContDiff ℝ ∞ θ) :
    Y.test j θ = testOf K.r (Y.X j) Y.hF θ hc hd := by
  simp [test, hc, hd]

/-- **The transported boxes as `DualBox`**: both pairing identities proved (P1, P2). -/
def toDualBox : DualBox c F where
  ι := Y.ι
  hF := Y.hF
  D := Y.D
  O := Y.O
  test := Y.test
  pairD j u θ hc hd := by
    have hv := isTestField_testOf K.r (Y.X j) Y.hx Y.hF θ hc hd
    rw [Y.test_eq j θ hc hd]
    simp only [divF, D, hv, ite_true]
    exact inner_Dop_tr_tst K.r (Y.X j) Y.hx (Y.B j) Y.hF _ _ _ θ hc hd (Y.chain j θ hc hd) u
  pairO j h θ hc hd := by
    have hv := isTestField_testOf K.r (Y.X j) Y.hx Y.hF θ hc hd
    rw [Y.test_eq j θ hc hd]
    simp only [embOne, O, hv, ite_true]
    exact inner_oneMap_tst K.r (Y.X j) Y.hx Y.hF h θ hc hd
  cut := Y.cut
  h1 := Y.h1
  h1_nonneg := Y.h1_nonneg

/-- **5d's `BoxData` from transported boxes**, `div u j = Dop_j (T_j u)`, `compat` proved. -/
def toBoxData : BoxData c F := Y.toDualBox.toBoxData

theorem toBoxData_div (u : c.ch.L2F K.r) (j : Y.ι) :
    Y.toBoxData.div u j = (Y.B j).Dop Y.hF (Y.a₁ j) (Y.a₂ j) (Y.b j) (tr c.ch K.r (Y.X j).B u) :=
  rfl

end BoxFamily

end MathlibExt.Analysis.Scattering.BoxDataTransport3D
