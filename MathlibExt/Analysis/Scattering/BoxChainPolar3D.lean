/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxDataTransport3D
public import MathlibExt.Analysis.Scattering.PolarBoxClass3D

/-!
# The polar boxes as a `BoxFamily`: `BoxFamily.chain` discharged (tensor rigidity 4f)

`BoxDataTransport3D.BoxFamily` (#1748) carries the chain identity
`errAdj ψ = s · (dsF testOf θ) ∘ Φ` as a hypothesis (`chain`). Here it is proved for the polar
boxes of C2 (`PolarBoxDeviation3D`, #1752): box map `Φ_j = boxMapA (1/ρ_j) x_j c_j` (the (b') box
of `RULING_C2_BOXCOORD`), cut coefficients the `ψ`-cut deviations of C2 (bend frozen at the
centre), via `chain_of_alpha` and C1's `chain_dsF_A`.

## Main results

* `polarAff`: the box as an `AffBox` (`polarAff_map : map = polarBox`).
* `sT_eq_rpow`, `s_eq_of_place`: the transport factor is `√jac · x(Φ Z)^{r−2}` on the region, so
  C2's `s_eq` holds under the placement `Φ_j(boxSet L) ⊆ region` (REVIEW_1752 P2).
* `polarChartBox`: the chart box with `χ_j := φ₀ ∘ Φ_j⁻¹` (REVIEW_1748_CHAIN J2: one fixed bump
  `φ₀` in box coordinates, so `φ_j = φ₀` and `G₁ = G_φ` for every box).
* `polarCut`: the `CutData` with `c, d` the `ψ`-cut deviation coefficients (REVIEW_1748 I1: global,
  `α := alphaF + ψ · (α_true − alphaF)`), `A = δ`, `A₁ = K₁`, `A₂ = δ + 3 K₁`.
* `polar_chain`: **`BoxFamily.chain` for one polar box.**
* `PolarBoxFamily.toBoxFamily`: the polar boxes of a chart as a `BoxFamily`, with
  `cut j := (χ_j ·)` (`mulCut`) and `h1 j := h1L2 j ∘ T_j` fixed by definition (J1).

The Christoffel bounds of each box are fields (`chr0`, `chr1`, discharged over the class by
`PolarBoxDeviation3D.chr_box_class` under the CC1 placement conditions).

No mathematical novelty is claimed.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.BoxChainPolar3D

open Real MeasureTheory
open scoped ContDiff _root_.InnerProductSpace
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (ScatChart Vec3C Sym6 modelΓ symIdx symCoef)
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3 V3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc ρc chr pullMetric polarCapChart Form3D
  s₀ contDiff_xc)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA boxMapA boxMapA_apply)
open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (boxLinA boxLinA_apply polarBox boxSet
  isClosed_boxSet BoxScalar PolarBoxData cutE cutC cutΓ a1C a2C bC devEA devCA devΓA frameBoxA
  cBoxA ΓBoxA chain_dsF_A hasFDerivAt_boxMapA gammaδ gamma1 norm_le_of_box)
open MathlibExt.Analysis.Scattering.BoxDataTransport3D
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt)
open MathlibExt.Analysis.Scattering.GaugeCoeffToBox3D (dsCoefR dsCoefG stdE stdC dsCoefG_add
  norm_dsCoefG_le hasFDerivAt_dsCoefG kd)
open MathlibExt.Analysis.Scattering.DivCutSplit3D (CutData cFr dFr)
open MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D (dphi)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D (coordDeriv)

/-! ## 1. The box as an `AffBox` -/

/-- `diag(1/(a t²), 1/t, 1/t)`. -/
def boxLinInvCLM (a t : ℝ) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap (diagLin ![(a * t ^ 2)⁻¹, t⁻¹, t⁻¹])

/-- `diag(a t², t, t)` as a continuous linear equivalence. -/
def boxEquivA {a t : ℝ} (ha : a ≠ 0) (ht : t ≠ 0) : E3 ≃L[ℝ] E3 :=
  ContinuousLinearEquiv.equivOfInverse (boxLinA a t) (boxLinInvCLM a t)
    (fun V => by
      ext i
      fin_cases i <;> simp [boxLinA_apply, boxLinInvCLM, diagLin_apply, boxScaleA] <;> field_simp)
    (fun V => by
      ext i
      fin_cases i <;> simp [boxLinA_apply, boxLinInvCLM, diagLin_apply, boxScaleA] <;> field_simp)

variable {r d η : ℝ}

/-- **The polar box as an `AffBox`**: `p = c`, `L = diag(x_j²/ρ_j, x_j, x_j)`. -/
def polarAff {c : E3} {L : ℝ} (hb : BoxScalar (ρc r d η c) (xc r d η c) L) : AffBox :=
  ⟨c, boxEquivA (inv_ne_zero hb.p_pos.ne') hb.t_pos.ne'⟩

theorem polarAff_map {c : E3} {L : ℝ} (hb : BoxScalar (ρc r d η c) (xc r d η c) L) :
    (polarAff hb).map = polarBox r d η c := by
  funext Z
  ext i
  simp [AffBox.map, polarAff, boxEquivA, boxMapA_apply, boxLinA_apply]

lemma _root_.MathlibExt.Analysis.Scattering.BoxDataTransport3D.AffBox.map_inv' (B : AffBox)
    (z : E3) : B.map (B.inv z) = z := by
  simp [AffBox.inv, AffBox.map]

/-! ## 2. The transport factor on the region -/

/-- `s = √jac · x(Φ Z)^{r−2}` where `Φ Z` lies in the region. -/
theorem sT_eq_rpow {ch : ScatChart} {wr : ℝ} {B : AffBox} {Z : E3} (hz : B.map Z ∈ ch.region) :
    sT ch wr B Z = B.jac ^ (1 / 2 : ℝ) * ch.x (B.map Z) ^ (wr - 2) := by
  have hx := ch.x_pos _ hz
  have hd : (ch.dens wr (B.map Z) : ℝ) = ch.x (B.map Z) ^ (2 * wr - 4) := by
    rw [ScatChart.dens, Set.indicator_of_mem hz, Real.coe_toNNReal _ (ch.weight_pos wr hz).le]
    rfl
  rw [sT, hd, Real.sqrt_eq_rpow, Real.mul_rpow B.jac_pos.le (Real.rpow_nonneg hx.le _),
    ← Real.rpow_mul hx.le]
  congr 2; ring

section Polar

variable {O : E3 ≃ₗᵢ[ℝ] E3} {η₂ : ℝ} {G : Form3D} {hs : 0 < s₀ r d η}
  {hG : MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmoothMetric G}

/-- **C2's `s_eq` from the placement** `Φ_j(boxSet L) ⊆ region` (REVIEW_1752 P2), with
`σ = √jac`, `q = r − 2`. -/
theorem s_eq_of_place {wr : ℝ} {c : E3} {L : ℝ} (hb : BoxScalar (ρc r d η c) (xc r d η c) L)
    (hpl : ∀ Z ∈ boxSet L, polarBox r d η c Z ∈ (polarCapChart O r d η η₂ G hs hG).region) :
    ∀ Z ∈ boxSet L, sT (polarCapChart O r d η η₂ G hs hG) wr (polarAff hb) =ᶠ[nhds Z]
      fun Z => (polarAff hb).jac ^ (1 / 2 : ℝ) * xc r d η (polarBox r d η c Z) ^ (wr - 2) := by
  intro Z hZ
  have hcont : Continuous (polarBox r d η c) := by
    rw [← polarAff_map hb]; exact (polarAff hb).continuous_map
  have hU : ∀ᶠ Y in nhds Z, polarBox r d η c Y ∈ (polarCapChart O r d η η₂ G hs hG).region :=
    hcont.continuousAt.preimage_mem_nhds
      ((polarCapChart O r d η η₂ G hs hG).isOpen_region.mem_nhds (hpl Z hZ))
  filter_upwards [hU] with Y hY
  rw [← polarAff_map hb] at hY
  rw [sT_eq_rpow hY, polarAff_map hb]
  rfl

/-! ## 3. The chart box `χ_j = φ₀ ∘ Φ_j⁻¹` -/

variable {c : E3} {L q σ X0 X1 Gφ Gψ : ℝ} {s φ ψ : E3 → ℝ}

lemma tsupport_subset_boxSet (D : PolarBoxData O r d η G c L q σ X0 X1 Gφ Gψ s φ ψ) :
    tsupport φ ⊆ boxSet L :=
  closure_minimal (fun Z hZ => D.φ_supp Z hZ) (isClosed_boxSet L)

lemma isCompact_boxSet (L : ℝ) : IsCompact (boxSet L) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_boxSet L) ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨2 * L, fun Z hZ => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_of_box hZ

/-- `ψ = 1` on `tsupport φ` (`φ ψ = φ`, closed). -/
lemma ψ_eq_one (D : PolarBoxData O r d η G c L q σ X0 X1 Gφ Gψ s φ ψ) {Z : E3}
    (hZ : Z ∈ tsupport φ) : ψ Z = 1 := by
  have hcl : IsClosed {Z | ψ Z = 1} := isClosed_eq D.ψ_C1.continuous continuous_const
  refine closure_minimal (fun Y hY => ?_) hcl hZ
  have h := D.φψ Y
  have hY' : φ Y ≠ 0 := hY
  exact (mul_eq_left₀ hY').1 h

/-- **The chart box** of a polar box: `B = polarAff`, `χ = φ ∘ Φ⁻¹`, under the placement
`Φ(boxSet L) ⊆ region`. -/
def polarChartBox (D : PolarBoxData O r d η G c L q σ X0 X1 Gφ Gψ s φ ψ)
    (hφ : ContDiff ℝ ∞ φ)
    (hpl : ∀ Z ∈ boxSet L, polarBox r d η c Z ∈ (polarCapChart O r d η η₂ G hs hG).region) :
    ChartBox (polarCapChart O r d η η₂ G hs hG) where
  B := polarAff D.box
  χ z := φ ((polarAff D.box).inv z)
  smooth := hφ.comp (polarAff D.box).contDiff_inv
  compact := by
    set B := polarAff D.box
    have hsub : tsupport (fun z => φ (B.inv z)) ⊆ B.map '' boxSet L := by
      intro z hz
      have h1 : B.inv z ∈ tsupport φ :=
        tsupport_comp_subset_preimage φ (B.contDiff_inv (n := 0)).continuous hz
      exact ⟨B.inv z, tsupport_subset_boxSet D h1, B.map_inv' z⟩
    exact ((isCompact_boxSet L).image B.continuous_map).of_isClosed_subset (isClosed_tsupport _)
      hsub
  supp := by
    set B := polarAff D.box
    intro z hz
    have h1 : B.inv z ∈ tsupport φ :=
      tsupport_comp_subset_preimage φ (B.contDiff_inv (n := 0)).continuous hz
    have h2 := hpl _ (tsupport_subset_boxSet D h1)
    rwa [← polarAff_map D.box, B.map_inv'] at h2
  le_one z := D.φ_le _

/-! ## 4. The cut coefficients and the `CutData` -/

variable (O r d η η₂ G hs hG)

/-- The `ψ`-cut deviation coefficients `dsCoefR (cutE, cutC, cutΓ)`. -/
def cutR (F : ℝ) (s ψ : E3 → ℝ) (c : E3) (o : Option (Fin 3)) (i : Fin 6) (l : Fin 3)
    (Z : E3) : ℝ :=
  dsCoefR (cutE r d η O η₂ G hs hG ψ c Z) (cutC r d η O η₂ G hs hG F s ψ c Z)
    (cutΓ r d η O η₂ G hs hG ψ c Z) o i l

variable {O r d η η₂ G hs hG}

lemma contDiff_dsCoefG {pE : E3 → Fin 3 → Fin 3 → ℝ} {pc : E3 → Fin 3 → ℝ}
    {pΓ : E3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hE : ∀ i m, ContDiff ℝ 1 fun Z => pE Z i m) (hc : ∀ i, ContDiff ℝ 1 fun Z => pc Z i)
    (hΓ : ∀ k i j, ContDiff ℝ 1 fun Z => pΓ Z k i j) (o : Option (Fin 3)) (k : Fin 6)
    (l : Fin 3) : ContDiff ℝ 1 fun Z => dsCoefG (pE Z) (pc Z) (pΓ Z) o k l := by
  rcases o with _ | m
  · simp only [dsCoefG]
    exact (((((hc (symIdx k).1).const_smul (kd (symIdx k).2 l)).add
      ((hc (symIdx k).2).const_smul (kd (symIdx k).1 l))).const_smul (1 / 2 : ℝ)).sub
      (((hΓ l (symIdx k).1 (symIdx k).2).add (hΓ l (symIdx k).2 (symIdx k).1)).const_smul
        (1 / 2 : ℝ))).const_smul (symCoef k)
  · simp only [dsCoefG]
    exact ((((hE (symIdx k).1 m).const_smul (kd (symIdx k).2 l)).add
      ((hE (symIdx k).2 m).const_smul (kd (symIdx k).1 l))).const_smul (1 / 2 : ℝ)).const_smul
        (symCoef k)

/-- `|∂_k f| ≤ ‖Df‖`. -/
lemma abs_dphi_le (f : E3 → ℝ) (k : Fin 3) (y : E3) : |dphi f k y| ≤ ‖fderiv ℝ f y‖ := by
  have h := (fderiv ℝ f y).le_opNorm (EuclideanSpace.single k (1 : ℝ))
  simpa [dphi, Real.norm_eq_abs] using h

lemma continuous_dphi {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (k : Fin 3) : Continuous (dphi f k) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma dphi_const_add (a : ℝ) (f : E3 → ℝ) (k : Fin 3) (y : E3) :
    dphi (fun y => a + f y) k y = dphi f k y := by
  simp [dphi, fderiv_const_add]

/-- The size of the cut coefficients: `√2 (10 x_j L + (3/2)|q| x_j + γ_δ)`. -/
def cutA (p t L q X0 X1 : ℝ) : ℝ := √2 * (10 * t * L + 3 / 2 * |q| * t + gammaδ p t L X0 X1)

/-- The size of the cut coefficients' derivative. -/
def cutA1 (p t L q X0 X1 Gψ : ℝ) : ℝ :=
  √2 * ((6 * t + Gψ * (10 * t * L)) + (3 / 2 * |q| * t ^ 2 + Gψ * (3 / 2 * |q| * t)) +
    (gamma1 p t X0 X1 + Gψ * gammaδ p t L X0 X1))

section CutBounds

variable (D : PolarBoxData O r d η G c L q σ X0 X1 Gφ Gψ s φ ψ) (F : ℝ)
include D

theorem cutR_contDiff (o : Option (Fin 3)) (i : Fin 6) (l : Fin 3) :
    ContDiff ℝ 1 (cutR r d η O η₂ G hs hG F s ψ c o i l) :=
  contDiff_dsCoefG (fun i m => ((D.cut_C1 (η₂ := η₂) (hs := hs) (hG := hG) F).1 i m).1)
    (fun i => ((D.cut_C1 (η₂ := η₂) (hs := hs) (hG := hG) F).2.1 i).1)
    (fun k i j => ((D.cut_C1 (η₂ := η₂) (hs := hs) (hG := hG) F).2.2 k i j).1) o i l

theorem cutR_abs_le (o : Option (Fin 3)) (i : Fin 6) (l : Fin 3) (Z : E3) :
    |cutR r d η O η₂ G hs hG F s ψ c o i l Z| ≤
      cutA (ρc r d η c) (xc r d η c) L q X0 X1 := by
  have hC := D.cut_C1 (η₂ := η₂) (hs := hs) (hG := hG) F
  rw [← Real.norm_eq_abs]
  exact norm_dsCoefG_le (fun i m => by rw [Real.norm_eq_abs]; exact (hC.1 i m).2.1 Z)
    (fun i => by rw [Real.norm_eq_abs]; exact (hC.2.1 i).2.1 Z)
    (fun k i j => by rw [Real.norm_eq_abs]; exact (hC.2.2 k i j).2.1 Z) o i l

theorem cutR_fderiv_le (o : Option (Fin 3)) (i : Fin 6) (l : Fin 3) (Z : E3) :
    ‖fderiv ℝ (cutR r d η O η₂ G hs hG F s ψ c o i l) Z‖ ≤
      cutA1 (ρc r d η c) (xc r d η c) L q X0 X1 Gψ := by
  have hC := D.cut_C1 (η₂ := η₂) (hs := hs) (hG := hG) F
  have hD := hasFDerivAt_dsCoefG
    (fun i m => (((hC.1 i m).1.differentiable one_ne_zero) Z).hasFDerivAt)
    (fun i => (((hC.2.1 i).1.differentiable one_ne_zero) Z).hasFDerivAt)
    (fun k i j => (((hC.2.2 k i j).1.differentiable one_ne_zero) Z).hasFDerivAt) o i l
  rw [show cutR r d η O η₂ G hs hG F s ψ c o i l = fun Z => dsCoefG
      (cutE r d η O η₂ G hs hG ψ c Z) (cutC r d η O η₂ G hs hG F s ψ c Z)
      (cutΓ r d η O η₂ G hs hG ψ c Z) o i l from rfl, hD.fderiv]
  exact norm_dsCoefG_le (fun i m => (hC.1 i m).2.2 Z) (fun i => (hC.2.1 i).2.2 Z)
    (fun k i j => (hC.2.2 k i j).2.2 Z) o i l

end CutBounds

variable (η₂ hs hG) in
/-- **The cut data of a polar box**: `φ` the box bump, `c = −α_k^{cut}`, `d = α_0^{cut} − Σ ∂_k
α_k^{cut}` (the `ψ`-cut deviation coefficients; REVIEW_1748 I1), `A = δ`, `A₁ = K₁`,
`A₂ = δ + 3 K₁`. -/
def polarCut (D : PolarBoxData O r d η G c L q σ X0 X1 Gφ Gψ s φ ψ) (F : ℝ)
    (hφ : ContDiff ℝ ∞ φ) : CutData where
  φ := φ
  smooth := hφ
  le_one := D.φ_le
  G1 := Gφ
  dphi_le k y := (abs_dphi_le φ k y).trans (D.φ_grad y)
  c l i k y := -cutR r d η O η₂ G hs hG F s ψ c (some k) i l y
  d l i y := cutR r d η O η₂ G hs hG F s ψ c none i l y -
    ∑ k, dphi (cutR r d η O η₂ G hs hG F s ψ c (some k) i l) k y
  hc l i k := (cutR_contDiff D F (some k) i l).neg
  hd l i := (cutR_contDiff D F none i l).continuous.sub
    (continuous_finsetSum _ fun k _ => continuous_dphi (cutR_contDiff D F (some k) i l) k)
  A := cutA (ρc r d η c) (xc r d η c) L q X0 X1
  A₁ := cutA1 (ρc r d η c) (xc r d η c) L q X0 X1 Gψ
  A₂ := cutA (ρc r d η c) (xc r d η c) L q X0 X1 + 3 * cutA1 (ρc r d η c) (xc r d η c) L q X0 X1 Gψ
  h₀ l i k y := by rw [abs_neg]; exact cutR_abs_le D F _ i l y
  h₁ l i k y := by
    rw [dphi_neg, abs_neg]
    exact (abs_dphi_le _ k y).trans (cutR_fderiv_le D F _ i l y)
  h₂ l i y := by
    calc |cutR r d η O η₂ G hs hG F s ψ c none i l y -
          ∑ k, dphi (cutR r d η O η₂ G hs hG F s ψ c (some k) i l) k y|
        ≤ |cutR r d η O η₂ G hs hG F s ψ c none i l y| +
          |∑ k, dphi (cutR r d η O η₂ G hs hG F s ψ c (some k) i l) k y| := abs_sub _ _
      _ ≤ cutA (ρc r d η c) (xc r d η c) L q X0 X1 +
          ∑ _k : Fin 3, cutA1 (ρc r d η c) (xc r d η c) L q X0 X1 Gψ :=
          add_le_add (cutR_abs_le D F _ i l y) ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ =>
              (abs_dphi_le _ k y).trans (cutR_fderiv_le D F _ i l y)))
      _ = _ := by simp

/-! ## 5. `BoxFamily.chain` for one polar box -/

/-- **`BoxFamily.chain` for a polar box** (REVIEW_1748 I1). With `s = sT` (the box's own transport
factor), the chart box `χ = φ ∘ Φ⁻¹` and the cut data `polarCut`, the chain identity
`errAdj ψ = s · (dsF testOf θ) ∘ Φ` holds at every point, the frozen parameters being the centre
bend `a1C, a2C, bC`. Global coefficients `α := alphaF + ψ · (α_true − alphaF)`; the chain is read
only where `ψ = 1`. -/
theorem polar_chain {wr F : ℝ} (hF : 0 < F) (hb : BoxScalar (ρc r d η c) (xc r d η c) L)
    (D : PolarBoxData O r d η G c L q σ X0 X1 Gφ Gψ
      (sT (polarCapChart O r d η η₂ G hs hG) wr (polarAff hb)) φ ψ)
    (hφ : ContDiff ℝ ∞ φ)
    (hpl : ∀ Z ∈ boxSet L, polarBox r d η c Z ∈ (polarCapChart O r d η η₂ G hs hG).region)
    (θ : E3 → V3) (hc : HasCompactSupport θ) (hd : ContDiff ℝ ∞ θ) (Z : E3) (i : Fin 6) :
    errAdj (polarCut η₂ hs hG D F hφ).cD
        ((polarCut η₂ hs hG D F hφ).dD F (a1C r d η (pullMetric O r d η G) c)
          (a2C r d η (pullMetric O r d η G) c) (bC r d η (pullMetric O r d η G) c))
        (compV (physTest hF θ hc hd)) i Z =
      (sT (polarCapChart O r d η η₂ G hs hG) wr (polarChartBox D hφ hpl).B Z : ℂ) *
        (polarCapChart O r d η η₂ G hs hG).dsF F
          (testOf wr (polarChartBox D hφ hpl) hF θ hc hd) ((polarChartBox D hφ hpl).B.map Z) i := by
  set ch := polarCapChart O r d η η₂ G hs hG with hch
  set X := polarChartBox D hφ hpl with hX
  set g := pullMetric O r d η G
  set a₁ := a1C r d η g c
  set a₂ := a2C r d η g c
  set b := bC r d η g c
  set R := cutR r d η O η₂ G hs hG F (sT ch wr (polarAff hb)) ψ c with hR
  refine chain_of_alpha wr X (polarCut η₂ hs hG D F hφ) (fun Y => ?_) hF a₁ a₂ b
    (fun o i l Y => dsCoefR stdE (stdC F) (modelΓ a₁ a₂ b) o i l + R o i l Y)
    (fun m i l => contDiff_const.add (cutR_contDiff D F (some m) i l))
    (fun l i k y => ?_) (fun l i y => ?_) θ hc hd (fun Y hY i => ?_) Z i
  · change φ Y = φ ((polarAff D.box).inv ((polarAff D.box).map Y))
    rw [AffBox.inv_map]
  · change cFr l i k y + -R (some k) i l y = -(dsCoefR stdE (stdC F) (modelΓ a₁ a₂ b) (some k) i l +
      R (some k) i l y)
    rw [cFr_eq_model F a₁ a₂ b]; ring
  · change dFr F a₁ a₂ b l i y + (R none i l y - ∑ k, dphi (R (some k) i l) k y) =
      (dsCoefR stdE (stdC F) (modelΓ a₁ a₂ b) none i l + R none i l y) -
        ∑ k, dphi (fun Y => dsCoefR stdE (stdC F) (modelΓ a₁ a₂ b) (some k) i l + R (some k) i l Y)
          k y
    simp only [dphi_const_add, dFr_eq_model F a₁ a₂ b]; ring
  -- the chain, read where `ψ = 1`
  have hmap : X.B.map = boxMapA (ρc r d η c)⁻¹ (xc r d η c) c := polarAff_map hb
  have hYφ : Y ∈ tsupport φ := by
    have h1 : (polarAff D.box).inv (X.B.map Y) ∈ tsupport φ :=
      tsupport_comp_subset_preimage φ ((polarAff D.box).contDiff_inv (n := 0)).continuous hY
    rwa [show (polarAff D.box).inv (X.B.map Y) = Y from AffBox.inv_map _ Y] at h1
  have hψ := ψ_eq_one D hYφ
  have hYL := tsupport_subset_boxSet D hYφ
  have hreg : boxMapA (ρc r d η c)⁻¹ (xc r d η c) c Y ∈ ch.region := hpl Y hYL
  have hxpos : 0 < xc r d η (boxMapA (ρc r d η c)⁻¹ (xc r d η c) c Y) := ch.x_pos _ hreg
  have hdiffB : DifferentiableAt ℝ (boxMapA (ρc r d η c)⁻¹ (xc r d η c) c) Y :=
    (hasFDerivAt_boxMapA _ _ c Y).differentiableAt
  have hs' : DifferentiableAt ℝ (sT ch wr (polarAff hb)) Y := by
    have h : DifferentiableAt ℝ
        (fun Z => σ * xc r d η (boxMapA (ρc r d η c)⁻¹ (xc r d η c) c Z) ^ q) Y :=
      (differentiableAt_const σ).mul
        ((((contDiff_xc (n := 1)).differentiable one_ne_zero _).comp Y hdiffB).rpow_const
          (Or.inl hxpos.ne'))
    exact h.congr_of_eventuallyEq (D.s_eq Y hYL)
  have hs0 : sT ch wr (polarAff hb) Y ≠ 0 := by
    have hz : X.B.map Y ∈ ch.region := by rw [hmap]; exact hreg
    exact left_ne_zero_of_mul_eq_one (sT_mul_sigInv wr X hz)
  have hT := (isTestField_testOf wr X (contDiff_xc (r := r) (d := d) (η := η)).contDiffOn hF θ hc
    hd).1
  have hw : ∀ l, DifferentiableAt ℝ (fun z => testOf wr X hF θ hc hd z l)
      (boxMapA (ρc r d η c)⁻¹ (xc r d η c) c Y) := fun l =>
    (((EuclideanSpace.proj (𝕜 := ℂ) l : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).comp _
      ((hT.differentiable (by simp)) _)
  have key := chain_dsF_A (ch := ch) (F := F) (s := sT ch wr (polarAff hb)) (c := c)
    (inv_ne_zero D.box.p_pos.ne') D.box.t_pos.ne' hs' hs0
    (((contDiff_xc (n := 1)).differentiable one_ne_zero) _) hxpos.ne' hw i
  -- the coefficients agree where `ψ = 1`
  set a := (ρc r d η c)⁻¹
  set t := xc r d η c
  have hE : stdE + cutE r d η O η₂ G hs hG ψ c Y = frameBoxA ch a t c Y := by
    funext i m; simp [cutE, hψ, devEA, ch, a, t]
  have hC : stdC F + cutC r d η O η₂ G hs hG F (sT ch wr (polarAff hb)) ψ c Y =
      cBoxA ch F a t c (sT ch wr (polarAff hb)) Y := by
    funext i; simp [cutC, hψ, devCA, ch, a, t]
  have hΓ : modelΓ a₁ a₂ b + cutΓ r d η O η₂ G hs hG ψ c Y = ΓBoxA ch a t c Y := by
    funext k i j; simp [cutΓ, hψ, devΓA, ch, a, t, a₁, a₂, b, g]
  have hcoef : ∀ o i l, dsCoefR (frameBoxA ch a t c Y) (cBoxA ch F a t c (sT ch wr (polarAff hb)) Y)
      (ΓBoxA ch a t c Y) o i l = dsCoefR stdE (stdC F) (modelΓ a₁ a₂ b) o i l + R o i l Y := by
    intro o i l
    rw [← hE, ← hC, ← hΓ]
    exact dsCoefG_add _ _ _ _ _ _ o i l
  rw [hmap]
  refine key.trans ?_
  simp only [hcoef]
  rfl

end Polar

/-! ## 6. The polar boxes as a `BoxFamily` (REVIEW_1748_CHAIN J1, J2) -/

section Mul

variable {μ : Measure E3} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma memLp_mulCut {χ : E3 → ℝ} (hχm : Measurable χ) (hχ1 : ∀ z, |χ z| ≤ 1) (u : Lp E 2 μ) :
    MemLp (fun z => ((χ z : ℝ) : ℂ) • (u : E3 → E) z) 2 μ :=
  (Lp.memLp u).of_le
    ((Complex.measurable_ofReal.comp hχm).aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
    (Filter.Eventually.of_forall fun z => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 z))

/-- **Multiplication by a cut-off** `|χ| ≤ 1` on `L²(μ)` (the box norms' `cut j = (χ_j ·)`). -/
def mulCut {χ : E3 → ℝ} (hχm : Measurable χ) (hχ1 : ∀ z, |χ z| ≤ 1) (u : Lp E 2 μ) : Lp E 2 μ :=
  (memLp_mulCut hχm hχ1 u).toLp _

lemma mulCut_ae {χ : E3 → ℝ} (hχm : Measurable χ) (hχ1 : ∀ z, |χ z| ≤ 1) (u : Lp E 2 μ) :
    (mulCut hχm hχ1 u : E3 → E) =ᵐ[μ] fun z => ((χ z : ℝ) : ℂ) • (u : E3 → E) z :=
  (memLp_mulCut hχm hχ1 u).coeFn_toLp

end Mul

variable {K : ChartClass} (c : ChartAt K) (F : ℝ)

/-- **The polar boxes of a chart** (C2 data per box): one fixed box-coordinate bump `φ₀` and cut
`ψ₀` for every box (J2), centres `c_j` with their box scalars and the placement
`Φ_j(boxSet L) ⊆ region` (REVIEW_1752 P2), the C2 data of each box with `s = sT` (its own
transport factor), and the box-coordinate `H¹` norms `h1L2 j`. -/
structure PolarBoxFamily where
  ι : Type
  hF : 0 < F
  φ₀ : E3 → ℝ
  ψ₀ : E3 → ℝ
  hφ₀ : ContDiff ℝ ∞ φ₀
  L : ℝ
  q : ℝ
  σ : ι → ℝ
  X0 : ℝ
  X1 : ℝ
  Gφ : ℝ
  Gψ : ℝ
  ctr : ι → E3
  hb : ∀ j, BoxScalar (ρc c.rr c.d c.η (ctr j)) (xc c.rr c.d c.η (ctr j)) L
  place : ∀ j, ∀ Z ∈ boxSet L, polarBox c.rr c.d c.η (ctr j) Z ∈ c.ch.region
  data : ∀ j, PolarBoxData c.O c.rr c.d c.η c.G (ctr j) L q (σ j) X0 X1 Gφ Gψ
    (sT c.ch K.r (polarAff (hb j))) φ₀ ψ₀
  h1L2 : ι → Lp Sym6 2 (volume : Measure E3) → ℝ
  h1L2_nonneg : ∀ j v, 0 ≤ h1L2 j v

namespace PolarBoxFamily

variable {c F} (P : PolarBoxFamily c F)

/-- The chart box of box `j`: `χ_j = φ₀ ∘ Φ_j⁻¹` (J2). -/
def box (j : P.ι) : ChartBox c.ch := polarChartBox (P.data j) P.hφ₀ (P.place j)

/-- **The polar boxes as a `BoxFamily`**: `chain` proved (`polar_chain`), `cut j := (χ_j ·)`,
`h1 j := h1L2 j ∘ T_j` by definition (J1), the frozen bend at each centre. -/
def toBoxFamily : BoxFamily c F where
  ι := P.ι
  hF := P.hF
  hx := contDiff_xc.contDiffOn
  X := P.box
  B j := polarCut (K.l₂ * c.η) c.s₀_pos c.mem.metric (P.data j) F P.hφ₀
  a₁ j := a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (P.ctr j)
  a₂ j := a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (P.ctr j)
  b j := bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (P.ctr j)
  chain j θ hc hd Z i := polar_chain P.hF (P.hb j) (P.data j) P.hφ₀ (P.place j) θ hc hd Z i
  cut j := mulCut (P.box j).smooth.continuous.measurable (P.box j).le_one
  h1 j v := P.h1L2 j (tr c.ch K.r (P.box j).B v)
  h1_nonneg j v := P.h1L2_nonneg j _

/-! The pins, by definition. -/

/-- J2: the chart cut-off of box `j` is `φ₀ ∘ Φ_j⁻¹`. -/
theorem box_χ (j : P.ι) (z : E3) : (P.box j).χ z = P.φ₀ ((P.box j).B.inv z) := rfl

/-- J2: the box map is the polar box map. -/
theorem box_map (j : P.ι) : (P.box j).B.map = polarBox c.rr c.d c.η (P.ctr j) :=
  polarAff_map (P.hb j)

/-- J2: the cut data's bump is `φ₀` for every box, `G₁ = G_φ`. -/
theorem B_φ (j : P.ι) : (P.toBoxFamily.B j).φ = P.φ₀ ∧ (P.toBoxFamily.B j).G1 = P.Gφ :=
  ⟨rfl, rfl⟩

/-- J1: `cut j = (χ_j ·)`. -/
theorem cut_ae (j : P.ι) (u : c.ch.L2F K.r) :
    (P.toBoxFamily.cut j u : E3 → Sym6) =ᵐ[c.ch.measureF K.r]
      fun z => (((P.box j).χ z : ℝ) : ℂ) • (u : E3 → Sym6) z :=
  mulCut_ae (P.box j).smooth.continuous.measurable (P.box j).le_one u

/-- J1: `h1 j = h1L2 j ∘ T_j`. -/
theorem h1_eq (j : P.ι) (v : c.ch.L2F K.r) :
    P.toBoxFamily.h1 j v = P.h1L2 j (tr c.ch K.r (P.toBoxFamily.X j).B v) := rfl

/-- The box family's `X` is `box`. -/
theorem X_eq (j : P.ι) : P.toBoxFamily.X j = P.box j := rfl

end PolarBoxFamily

end MathlibExt.Analysis.Scattering.BoxChainPolar3D
