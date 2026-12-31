/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Definitions for the scattering gauge argument on symmetric 2-tensors (tensor rigidity, rung 3a)

The shared definitions of lane B of the curved 3D tensor-rigidity plan: a scattering chart
`ScatChart` (a boundary defining function `x`, a frame, connection coefficients in the frame, and
the metric, all as data with bounds), the weighted measure `x^{2r - 4} dz` and its `L²` spaces of
symmetric 2-tensors (`L2F`) and one-forms (`L2F1`), the conjugated symmetric gradient
`dsF v = e^{-F/x} d^s(e^{F/x} v)` and its formal adjoint `dsFAdj`, the base-point-weighted ray
transform `BF` of a curve family, the operator `AF = BF* BF + D M D*`, and the projection `solProj`
onto the orthogonal complement of the potentials.

Symmetric 2-tensors are vectors of `ℂ⁶` in the orthonormal basis of `ScatteringTensorSymbol3D`,
`(u₀₀, u₁₁, u₂₂, √2 u₀₁, √2 u₀₂, √2 u₁₂)` (`toSym6`, `unsym`); the Euclidean norm of `ℂ⁶` is that
file's `normSq6` (`norm_sq_toSym6_eq_normSq6`).

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy (J. Anal.
Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).

## Main results

* `inner_dsF_dsFAdj`: `∫ ⟪dsF v, u⟫ dμ_r = ∫ ⟪v, dsFAdj u⟫ dμ_r` for a test one-form `v` and a
  `C¹` tensor field `u` (integration by parts along the frame, with the weights `e^{±F/x}` and
  `x^{2r - 4}` kept explicit).
* `AF_nonneg`, `AF_kills_potential_of_BF_zero`, `AF_eq_zero_iff`.
* `solProj_idem`, `inner_solProj_dsF`.

## References

* P. Stefanov, G. Uhlmann, A. Vasy, *Inverting the local geodesic X-ray transform on tensors*,
  J. Anal. Math. 136 (2018), 151-208.
* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83-120.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace ComplexConjugate ContDiff ENNReal NNReal

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatTensorDefs3D

/-- Euclidean `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Symmetric 2-tensors on `ℝ³`, complexified, in the orthonormal basis of `ℂ⁶`. -/
abbrev Sym6 := EuclideanSpace ℂ (Fin 6)

/-- Complex one-forms on `ℝ³`. -/
abbrev Vec3C := EuclideanSpace ℂ (Fin 3)

/-! ## The basis of symmetric tensors -/

/-- The index pair of each basis vector: `(0,0), (1,1), (2,2), (0,1), (0,2), (1,2)`. -/
def symIdx : Fin 6 → Fin 3 × Fin 3 := ![(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]

/-- The normalisation of each basis vector: `1` on the diagonal, `√2` off it. -/
def symCoef : Fin 6 → ℝ := ![1, 1, 1, √2, √2, √2]

/-- A symmetric matrix `T`, as a vector of `ℂ⁶`. -/
def toSym6 (T : Fin 3 → Fin 3 → ℂ) : Sym6 :=
  WithLp.toLp 2 fun k => (symCoef k : ℂ) * T (symIdx k).1 (symIdx k).2

/-- The symmetric matrix of a vector of `ℂ⁶` (the inverse of `toSym6` on symmetric matrices). -/
def unsym (u : Sym6) : Fin 3 → Fin 3 → ℂ :=
  ![![u 0, u 3 / √2, u 4 / √2], ![u 3 / √2, u 1, u 5 / √2], ![u 4 / √2, u 5 / √2, u 2]]

/-- `unsym u` is symmetric. -/
theorem unsym_symm (u : Sym6) (i j : Fin 3) : unsym u i j = unsym u j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The inner product of `ℂ⁶` is the Frobenius pairing of the symmetric matrices. -/
theorem inner_toSym6 (T : Fin 3 → Fin 3 → ℂ) (hT : ∀ i j, T i j = T j i) (u : Sym6) :
    ⟪toSym6 T, u⟫_ℂ = ∑ i, ∑ j, conj (T i j) * unsym u i j := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have h22 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
  simp only [PiLp.inner_apply, RCLike.inner_apply', toSym6, unsym, Fin.sum_univ_succ,
    Fin.sum_univ_zero, symIdx, symCoef, map_mul, Complex.conj_ofReal]
  simp [Fin.succ_zero_eq_one, hT 1 0, hT 2 0, hT 2 1]
  field_simp
  ring_nf
  rw [show ((√2 : ℝ) : ℂ) ^ 2 = 2 by rw [sq, h22]]
  ring

/-! ## The chart -/

/-- A scattering chart: a boundary defining function `x`, positive on an open region, a frame
(the scattering frame `(x² ∂_x, x ∂_{y₁}, x ∂_{y₂})` in the application) with `C²` bounds on the
region, the connection coefficients `Γ z k i j` of the metric in the frame, and the metric itself.
All are data; nothing here derives the frame or `Γ` from the metric. -/
structure ScatChart where
  /-- The boundary defining function. -/
  x : E3 → ℝ
  /-- The region where the chart is used (`x > 0` there). -/
  region : Set E3
  /-- The frame vector fields. -/
  frame : E3 → Fin 3 → E3
  /-- The connection coefficients in the frame: `∇_{V_i} V_j = Σ_k Γ k i j V_k`. -/
  Γ : E3 → Fin 3 → Fin 3 → Fin 3 → ℝ
  /-- The metric. -/
  g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ
  /-- A bound on the frame and its first two derivatives on the region. -/
  frameC2 : ℝ
  isOpen_region : IsOpen region
  contDiff_x : ContDiff ℝ 3 x
  x_pos : ∀ z ∈ region, 0 < x z
  contDiff_frame : ∀ i, ContDiff ℝ 2 fun z => frame z i
  frame_bound : ∀ z ∈ region, ∀ i, ∀ m ≤ 2,
    ‖iteratedFDeriv ℝ m (fun z => frame z i) z‖ ≤ frameC2
  contDiff_Γ : ∀ k i j, ContDiff ℝ 1 fun z => Γ z k i j
  contDiff_g : ContDiff ℝ 3 g
  g_symm : ∀ z a b, g z a b = g z b a
  g_pos : ∀ z a, a ≠ 0 → 0 < g z a a

/-- The divergence of a vector field on `ℝ³` (for the Lebesgue measure). -/
def divE (V : E3 → E3) (z : E3) : ℝ :=
  ∑ k : Fin 3, fderiv ℝ (fun z => V z k) z (EuclideanSpace.single k 1)

/-! ## Integration by parts along a vector field -/

section IBP

variable {s : Set E3}

/-- A continuous function times a function continuous on an open set holding its support is
continuous. -/
lemma continuous_mul_of_tsupport {f g : E3 → ℂ} (hf : Continuous f) (hg : ContinuousOn g s)
    (hs : IsOpen s) (hfs : tsupport f ⊆ s) : Continuous fun z => f z * g z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ s
  · exact hf.continuousAt.mul (hg.continuousAt (hs.mem_nhds hz))
  · have h0 : ∀ᶠ y in 𝓝 z, f y * g y = 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hfs h)] with y hy
      simp [hy]
    exact (continuousAt_const (y := (0 : ℂ))).congr (h0.mono fun y hy => hy.symm)

/-- The same product is integrable when the first factor has compact support. -/
lemma integrable_mul_of_tsupport {f g : E3 → ℂ} (hf : Continuous f) (hg : ContinuousOn g s)
    (hs : IsOpen s) (hfs : tsupport f ⊆ s) (hfc : HasCompactSupport f) :
    Integrable fun z => f z * g z :=
  (continuous_mul_of_tsupport hf hg hs hfs).integrable_of_hasCompactSupport hfc.mul_right

/-- A derivative of a function on `ℝ³`, in coordinates. -/
lemma fderiv_apply_eq_sum (f : E3 → ℂ) (z V : E3) :
    fderiv ℝ f z V = ∑ k, (V k : ℂ) * fderiv ℝ f z (EuclideanSpace.single k 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr V]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    Complex.real_smul]

/-- **Integration by parts along a vector field.** For a compactly supported `C¹` function `f` with
support in an open set `s` and a function `g` that is `C¹` on `s`,
`∫ (V f) g = -∫ f (V g + (div V) g)`. -/
theorem integral_fderiv_mul_eq {V : E3 → E3} (hV : ContDiff ℝ 1 V) {f g : E3 → ℂ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hs : IsOpen s) (hfs : tsupport f ⊆ s)
    (hg : ContDiffOn ℝ 1 g s) :
    ∫ z, fderiv ℝ f z (V z) * g z =
      -∫ z, f z * (fderiv ℝ g z (V z) + (divE V z : ℂ) * g z) := by
  set e : Fin 3 → E3 := fun k => EuclideanSpace.single k 1 with he
  set Vk : Fin 3 → E3 → ℂ := fun k z => ((V z k : ℝ) : ℂ) with hVkdef
  have hVk : ∀ k, ContDiff ℝ 1 (Vk k) := fun k =>
    Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) k : E3 →L[ℝ] ℝ).contDiff.comp hV)
  have hgk : ∀ k, ContDiffOn ℝ 1 (fun z => Vk k z * g z) s := fun k => (hVk k).contDiffOn.mul hg
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hdf : ∀ k, Continuous fun z => fderiv ℝ f z (e k) := fun k =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdfs : ∀ k, tsupport (fun z => fderiv ℝ f z (e k)) ⊆ s := fun k =>
    (tsupport_fderiv_apply_subset ℝ (e k)).trans hfs
  have hdfc : ∀ k, HasCompactSupport fun z => fderiv ℝ f z (e k) := fun k =>
    hfc.fderiv_apply ℝ (e k)
  have hdgk : ∀ k, ContinuousOn (fun z => fderiv ℝ (fun z => Vk k z * g z) z (e k)) s :=
    fun k => ((hgk k).continuousOn_fderiv_of_isOpen hs le_rfl).clm_apply continuousOn_const
  -- one coordinate at a time
  have hk : ∀ k, ∫ z, fderiv ℝ f z (e k) * (Vk k z * g z) =
      -∫ z, f z * fderiv ℝ (fun z => Vk k z * g z) z (e k) := fun k => by
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (integrable_mul_of_tsupport (hdf k) (hgk k).continuousOn hs (hdfs k) (hdfc k))
      (integrable_mul_of_tsupport hf.continuous (hdgk k) hs hfs hfc)
      (integrable_mul_of_tsupport hf.continuous (hgk k).continuousOn hs hfs hfc)
      (fun z _ => hfd z)
      (fun z hz => ((hgk k).differentiableOn one_ne_zero z (hfs hz)).differentiableAt
        (hs.mem_nhds (hfs hz))), neg_neg]
  have hL : ∀ z, fderiv ℝ f z (V z) * g z = ∑ k, fderiv ℝ f z (e k) * (Vk k z * g z) := by
    intro z
    rw [fderiv_apply_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hR : ∀ z, f z * (fderiv ℝ g z (V z) + (divE V z : ℂ) * g z) =
      ∑ k, f z * fderiv ℝ (fun z => Vk k z * g z) z (e k) := by
    intro z
    by_cases hz : z ∈ s
    · have hgd : DifferentiableAt ℝ g z :=
        (hg.differentiableOn one_ne_zero z hz).differentiableAt (hs.mem_nhds hz)
      have hprod : ∀ k, fderiv ℝ (fun z => Vk k z * g z) z (e k) =
          Vk k z * fderiv ℝ g z (e k) +
            ((fderiv ℝ (fun z => V z k) z (e k) : ℝ) : ℂ) * g z := fun k => by
        have hVd : DifferentiableAt ℝ (fun z => V z k) z :=
          ((EuclideanSpace.proj (𝕜 := ℝ) k : E3 →L[ℝ] ℝ).contDiff.comp hV).differentiable one_ne_zero z
        have hc : HasFDerivAt (Vk k)
            (Complex.ofRealCLM.comp (fderiv ℝ (fun z => V z k) z)) z :=
          Complex.ofRealCLM.hasFDerivAt.comp z hVd.hasFDerivAt
        rw [show (fun z => Vk k z * g z) = Vk k * g from rfl, (hc.mul hgd.hasFDerivAt).fderiv]
        simp only [add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
        ring
      simp only [hprod, divE, Complex.ofReal_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_mul, fderiv_apply_eq_sum g z (V z)]
      rfl
    · have hf0 : f z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hfs h)
      simp [hf0]
  have hint : ∀ k, Integrable fun z => fderiv ℝ f z (e k) * (Vk k z * g z) := fun k =>
    integrable_mul_of_tsupport (hdf k) (hgk k).continuousOn hs (hdfs k) (hdfc k)
  have hint' : ∀ k, Integrable fun z => f z * fderiv ℝ (fun z => Vk k z * g z) z (e k) := fun k =>
    integrable_mul_of_tsupport hf.continuous (hdgk k) hs hfs hfc
  simp_rw [hL, hR]
  rw [integral_finsetSum _ fun k _ => hint k, integral_finsetSum _ fun k _ => hint' k,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => hk k

/-- A function `C^n` on an open set times a `C^n` function with support in it is `C^n`. -/
lemma contDiff_mul_of_tsupport {n : ℕ∞} {f g : E3 → ℂ} (hf : ContDiff ℝ n f)
    (hg : ContDiffOn ℝ n g s) (hs : IsOpen s) (hfs : tsupport f ⊆ s) :
    ContDiff ℝ n fun z => g z * f z := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ s
  · exact (hg.contDiffAt (hs.mem_nhds hz)).mul hf.contDiffAt
  · have h0 : (fun y => g y * f y) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hfs h)] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- The derivative of the conjugate. -/
lemma fderiv_conj_apply {h : E3 → ℂ} {z : E3} (hh : DifferentiableAt ℝ h z) (d : E3) :
    fderiv ℝ (fun y => conj (h y)) z d = conj (fderiv ℝ h z d) := by
  have : HasFDerivAt (fun y => conj (h y))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ h z)) z :=
    Complex.conjCLE.hasFDerivAt.comp z hh.hasFDerivAt
  rw [this.fderiv]
  rfl

end IBP

namespace ScatChart

variable (ch : ScatChart)

/-! ## Weighted measures and `L²` spaces -/

/-- The weight `x^{2r - 4}` (a real power; used only on the region, where `x > 0`). -/
def weight (r : ℝ) (z : E3) : ℝ := ch.x z ^ (2 * r - 4)

/-- The density of `μ_r`: `x^{2r - 4}` on the region, `0` outside. -/
def dens (r : ℝ) (z : E3) : ℝ≥0 := Real.toNNReal (ch.region.indicator (ch.weight r) z)

/-- The measure `μ_r = x^{2r} · x^{-4} dz` on the region (`x^{-4} dz` is the scattering volume in
the chart, and `x^{2r}` the polynomial weight). -/
def measureF (r : ℝ) : Measure E3 := volume.withDensity fun z => (ch.dens r z : ℝ≥0∞)

/-- The scattering measure `x^{-4} dz` on the region (`μ_0`). -/
def scatMeasure : Measure E3 := ch.measureF 0

/-- `L²` symmetric 2-tensor fields with weight `x^{2r}` (conjugated fields: the weight `e^{-F/x}`
is absorbed by conjugation). -/
abbrev L2F (r : ℝ) := Lp Sym6 2 (ch.measureF r)

/-- `L²` one-forms with weight `x^{2r}`. -/
abbrev L2F1 (r : ℝ) := Lp Vec3C 2 (ch.measureF r)

/-! ## The conjugated symmetric gradient -/

/-- The derivative of the `j`-th component of `w` along the frame vector `V_i`. -/
def frameD (w : E3 → Vec3C) (z : E3) (i j : Fin 3) : ℂ :=
  fderiv ℝ (fun z => w z j) z (ch.frame z i)

/-- The symmetrised connection coefficient `(Γ k i j + Γ k j i) / 2`. -/
def Γs (z : E3) (k i j : Fin 3) : ℝ := (ch.Γ z k i j + ch.Γ z k j i) / 2

/-- The symmetric gradient in the frame:
`(d^s w)_{ij} = (V_i w_j + V_j w_i) / 2 - Σ_k Γs k i j w_k`. -/
def dsym (w : E3 → Vec3C) (z : E3) (i j : Fin 3) : ℂ :=
  (ch.frameD w z i j + ch.frameD w z j i) / 2 - ∑ k, (ch.Γs z k i j : ℂ) * w z k

/-- The conjugated symmetric gradient `dsF v = e^{-F/x} d^s(e^{F/x} v)`. -/
def dsF (F : ℝ) (v : E3 → Vec3C) (z : E3) : Sym6 :=
  (rexp (-F / ch.x z) : ℂ) • toSym6 (ch.dsym (fun z => (rexp (F / ch.x z) : ℂ) • v z) z)

/-- The weighted tensor that the adjoint differentiates: `e^{-F/x} x^{2r - 4} U_{ij}`. -/
def wU (F r : ℝ) (u : E3 → Sym6) (i j : Fin 3) (z : E3) : ℂ :=
  ((rexp (-F / ch.x z) * ch.weight r z : ℝ) : ℂ) * unsym (u z) i j

/-- The formal adjoint of `dsF` in the inner product of `L2F r`:
`(dsFAdj u)_j = -(e^{F/x} / x^{2r-4}) Σ_i (V_i + div V_i)(e^{-F/x} x^{2r-4} U_{ij})
  - Σ_{i,l} Γs j i l U_{il}`. -/
def dsFAdj (F r : ℝ) (u : E3 → Sym6) (z : E3) : Vec3C :=
  WithLp.toLp 2 fun j =>
    -(((rexp (F / ch.x z) / ch.weight r z : ℝ) : ℂ) *
      ∑ i, (fderiv ℝ (ch.wU F r u i j) z (ch.frame z i) +
        (divE (fun z => ch.frame z i) z : ℂ) * ch.wU F r u i j z)) -
    ∑ i, ∑ l, (ch.Γs z j i l : ℂ) * unsym (u z) i l

/-- A test one-form: smooth, compactly supported, with support in the region. -/
def IsTestField (v : E3 → Vec3C) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ ch.region

/-! ## Integration by parts for `dsF` -/

lemma measurable_dens (r : ℝ) : Measurable (ch.dens r) :=
  measurable_real_toNNReal.comp
    ((ch.contDiff_x.continuous.measurable.pow_const _).indicator ch.isOpen_region.measurableSet)

lemma weight_pos (r : ℝ) {z : E3} (hz : z ∈ ch.region) : 0 < ch.weight r z :=
  Real.rpow_pos_of_pos (ch.x_pos z hz) _

/-- An integral for `μ_r` of a function vanishing off the region is the integral against
`x^{2r - 4}`. -/
lemma integral_measureF (r : ℝ) {h : E3 → ℂ} (h0 : ∀ z ∉ ch.region, h z = 0) :
    ∫ z, h z ∂ch.measureF r = ∫ z, (ch.weight r z : ℂ) * h z := by
  rw [measureF, integral_withDensity_eq_integral_smul (ch.measurable_dens r)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ ch.region
  · simp only [dens, indicator_of_mem hz, NNReal.smul_def, Real.coe_toNNReal _
      (ch.weight_pos r hz).le, Complex.real_smul]
  · simp [h0 z hz]

lemma contDiffOn_div_x (F : ℝ) : ContDiffOn ℝ 3 (fun z => F / ch.x z) ch.region :=
  contDiffOn_const.div ch.contDiff_x.contDiffOn fun z hz => (ch.x_pos z hz).ne'

lemma contDiffOn_expC (F : ℝ) :
    ContDiffOn ℝ 3 (fun z => ((rexp (F / ch.x z) : ℝ) : ℂ)) ch.region :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (Real.contDiff_exp.comp_contDiffOn
    (ch.contDiffOn_div_x F))

lemma contDiffOn_weight (r : ℝ) : ContDiffOn ℝ 3 (ch.weight r) ch.region :=
  ch.contDiff_x.contDiffOn.rpow_const_of_ne fun z hz => (ch.x_pos z hz).ne'

lemma contDiffOn_wU (F r : ℝ) {u : E3 → Sym6} (hu : ContDiff ℝ 1 u) (i j : Fin 3) :
    ContDiffOn ℝ 1 (ch.wU F r u i j) ch.region := by
  have h1 : ContDiffOn ℝ 1 (fun z => ((rexp (-F / ch.x z) * ch.weight r z : ℝ) : ℂ))
      ch.region :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (((Real.contDiff_exp.comp_contDiffOn (ch.contDiffOn_div_x (-F))).of_le (by norm_cast)).mul
        ((ch.contDiffOn_weight r).of_le (by norm_num)))
  have hc : ∀ k : Fin 6, ContDiff ℝ 1 fun z => u z k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℂ) k : Sym6 →L[ℂ] ℂ).restrictScalars ℝ |>.contDiff.comp hu
  have h2 : ContDiff ℝ 1 fun z => unsym (u z) i j := by
    fin_cases i <;> fin_cases j <;> simp only [unsym] <;>
      first | exact hc _ | exact (hc _).div_const _
  exact h1.mul h2.contDiffOn

/-- **Integration by parts for the conjugated symmetric gradient.** For a test one-form `v` and a
`C¹` tensor field `u`, `∫ ⟪dsF v, u⟫ dμ_r = ∫ ⟪v, dsFAdj u⟫ dμ_r`. -/
theorem inner_dsF_dsFAdj (F r : ℝ) {v : E3 → Vec3C} (hv : ch.IsTestField v) {u : E3 → Sym6}
    (hu : ContDiff ℝ 1 u) :
    ∫ z, ⟪ch.dsF F v z, u z⟫_ℂ ∂ch.measureF r = ∫ z, ⟪v z, ch.dsFAdj F r u z⟫_ℂ ∂ch.measureF r := by
  obtain ⟨hvs, hvc, hvr⟩ := hv
  have hreg := ch.isOpen_region
  set w : E3 → Vec3C := fun z => ((rexp (F / ch.x z) : ℝ) : ℂ) • v z with hw
  -- the components of `v` and `w`
  have hvk : ∀ k : Fin 3, ContDiff ℝ 1 fun z => v z k := fun k =>
    ((EuclideanSpace.proj (𝕜 := ℂ) k : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
      (hvs.of_le (by norm_cast))
  have hsup : ∀ k : Fin 3, Function.support (fun z => v z k) ⊆ Function.support v := fun k z hz h =>
    hz (by simp [h])
  have hvks : ∀ k : Fin 3, tsupport (fun z => v z k) ⊆ ch.region := fun k =>
    (closure_mono (hsup k)).trans hvr
  have hvkc : ∀ k : Fin 3, HasCompactSupport fun z => v z k := fun k =>
    hvc.mono' ((hsup k).trans subset_closure)
  have hwk : ∀ k : Fin 3, ContDiff ℝ 1 fun z => w z k := fun k => by
    have := contDiff_mul_of_tsupport (hvk k) ((ch.contDiffOn_expC F).of_le (by norm_cast)) hreg
      (hvks k)
    simpa [hw] using this
  set f : Fin 3 → E3 → ℂ := fun k z => conj (w z k) with hf
  have hfk : ∀ k, ContDiff ℝ 1 (f k) := fun k =>
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff).comp (hwk k)
  have hfs : ∀ k, tsupport (f k) ⊆ tsupport fun z => v z k := fun k =>
    closure_mono fun z hz => by
      simp only [hf, hw, Function.mem_support, ne_eq, map_eq_zero, PiLp.smul_apply, smul_eq_mul,
        mul_eq_zero, Complex.ofReal_eq_zero, (Real.exp_pos _).ne', false_or] at hz ⊢
      exact hz
  have hfr : ∀ k, tsupport (f k) ⊆ ch.region := fun k => (hfs k).trans (hvks k)
  have hfc : ∀ k, HasCompactSupport (f k) := fun k => (hvkc k).mono' (subset_closure.trans (hfs k))
  have hfd : ∀ k, Differentiable ℝ (f k) := fun k => (hfk k).differentiable one_ne_zero
  have hwd : ∀ k, Differentiable ℝ (fun z => w z k) := fun k => (hwk k).differentiable one_ne_zero
  have hV : ∀ i, ContDiff ℝ 1 fun z => ch.frame z i := fun i =>
    (ch.contDiff_frame i).of_le (by norm_num)
  have hwU := ch.contDiffOn_wU F r hu
  have hexp : ∀ z, ((rexp (F / ch.x z) : ℝ) : ℂ) * ((rexp (-F / ch.x z) : ℝ) : ℂ) = 1 := fun z => by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one]
  -- the integrands
  set A : Fin 3 → Fin 3 → E3 → ℂ := fun i j z => fderiv ℝ (f j) z (ch.frame z i) * ch.wU F r u i j z
    with hA
  set B : Fin 3 → Fin 3 → E3 → ℂ := fun i j z => f j z * (fderiv ℝ (ch.wU F r u i j) z
    (ch.frame z i) + (divE (fun z => ch.frame z i) z : ℂ) * ch.wU F r u i j z) with hB
  set G : Fin 3 → Fin 3 → Fin 3 → E3 → ℂ := fun k i j z =>
    f k z * ((ch.Γs z k i j : ℂ) * ch.wU F r u i j z) with hG
  -- off the region everything vanishes
  have hev : ∀ k, ∀ z ∉ ch.region, (fun y => w y k) =ᶠ[𝓝 z] fun _ => 0 := fun k z hz => by
    have h1 := notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hvks k h)
    filter_upwards [h1] with y hy
    simp only [Pi.zero_apply] at hy
    simp [hw, hy]
  have hdsF0 : ∀ z ∉ ch.region, ch.dsF F v z = 0 := fun z hz => by
    have hD : ∀ i j, ch.frameD w z i j = 0 := fun i j => by
      simp [frameD, (hev j z hz).fderiv_eq]
    have hw0 : ∀ k, w z k = 0 := fun k => (hev k z hz).self_of_nhds
    have : ∀ i j, ch.dsym w z i j = 0 := fun i j => by simp [dsym, hD, hw0]
    simp only [dsF, ← hw]
    rw [show ch.dsym w z = fun _ _ => 0 from funext fun i => funext fun j => this i j]
    ext k
    simp [toSym6]
  have hv0 : ∀ z ∉ ch.region, v z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hvr h)
  have hf0 : ∀ k, ∀ z ∉ ch.region, f k z = 0 := fun k z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hfr k h)
  have hfd0 : ∀ k, ∀ z ∉ ch.region, ∀ d, fderiv ℝ (f k) z d = 0 := fun k z hz d => by
    have h1 := notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hfr k h)
    rw [h1.fderiv_eq]; simp
  -- the left side, pointwise
  have hLp : ∀ z, (ch.weight r z : ℂ) * ⟪ch.dsF F v z, u z⟫_ℂ =
      ∑ i, ∑ j, A i j z - ∑ i, ∑ j, ∑ k, G k i j z := by
    intro z
    by_cases hz : z ∈ ch.region
    · have hsym : ∀ i j, ch.dsym w z i j = ch.dsym w z j i := fun i j => by
        simp only [dsym, Γs]
        rw [add_comm (ch.frameD w z i j)]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by rw [add_comm (ch.Γ z k i j)]
      have hcD : ∀ i j, conj (ch.frameD w z i j) = fderiv ℝ (f j) z (ch.frame z i) := fun i j =>
        (fderiv_conj_apply ((hwd j) z) _).symm
      simp only [dsF, ← hw, inner_smul_left, Complex.conj_ofReal]
      rw [inner_toSym6 _ hsym]
      simp only [dsym, map_sub, map_div₀, map_add, map_sum, map_mul, Complex.conj_ofReal, hcD,
        map_ofNat, hA, hG, hf, wU]
      simp only [Fin.sum_univ_three]
      rw [unsym_symm (u z) 1 0, unsym_symm (u z) 2 0, unsym_symm (u z) 2 1]
      simp only [neg_div, Real.exp_neg, Complex.ofReal_inv]
      have hE : ((rexp (F / ch.x z) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
      simp only [Complex.ofReal_mul, Complex.ofReal_inv]
      field_simp
      ring
    · simp [hdsF0 z hz, hA, hG, hf0 _ z hz, hfd0 _ z hz]
  -- the right side, pointwise
  have hRp : ∀ z, (ch.weight r z : ℂ) * ⟪v z, ch.dsFAdj F r u z⟫_ℂ =
      -∑ i, ∑ j, B i j z - ∑ i, ∑ j, ∑ k, G k i j z := by
    intro z
    by_cases hz : z ∈ ch.region
    · have hwz : (ch.weight r z : ℂ) ≠ 0 := by exact_mod_cast (ch.weight_pos r hz).ne'
      have hfz : ∀ k, f k z = ((rexp (F / ch.x z) : ℝ) : ℂ) * conj (v z k) := fun k => by
        simp only [hf, hw, PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
      simp only [PiLp.inner_apply, RCLike.inner_apply', dsFAdj, hB, hG, hfz, wU]
      simp only [Fin.sum_univ_three]
      simp only [neg_div, Real.exp_neg]
      have hE : ((rexp (F / ch.x z) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div]
      field_simp
      ring
    · simp [hv0 z hz, hB, hG, hf0 _ z hz]
  -- integrability
  have hwUc : ∀ i j, ContinuousOn (ch.wU F r u i j) ch.region := fun i j => (hwU i j).continuousOn
  have hΓc : ∀ k i j, Continuous fun z => ((ch.Γs z k i j : ℝ) : ℂ) := fun k i j =>
    Complex.continuous_ofReal.comp
      ((((ch.contDiff_Γ k i j).continuous).add (ch.contDiff_Γ k j i).continuous).div_const 2)
  have hdiv : ∀ i, Continuous fun z => ((divE (fun z => ch.frame z i) z : ℝ) : ℂ) := fun i =>
    Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ =>
      ((((EuclideanSpace.proj (𝕜 := ℝ) k : E3 →L[ℝ] ℝ).contDiff.comp
        (ch.contDiff_frame i)).continuous_fderiv (by norm_num)).clm_apply continuous_const))
  have hiA : ∀ i j, Integrable (A i j) := fun i j => by
    have hsub : Function.support (fun z => fderiv ℝ (f j) z (ch.frame z i)) ⊆
        Function.support (fderiv ℝ (f j)) := fun z hz h => hz (by simp [h])
    exact integrable_mul_of_tsupport
      (((hfk j).continuous_fderiv one_ne_zero).clm_apply (hV i).continuous) (hwUc i j) hreg
      ((closure_mono hsub).trans ((tsupport_fderiv_subset ℝ).trans (hfr j)))
      ((hfc j).fderiv (𝕜 := ℝ) |>.mono' (hsub.trans subset_closure))
  have hiB : ∀ i j, Integrable (B i j) := fun i j =>
    integrable_mul_of_tsupport (hfk j).continuous
      ((((hwU i j).continuousOn_fderiv_of_isOpen hreg le_rfl).clm_apply
        (hV i).continuous.continuousOn).add ((hdiv i).continuousOn.mul (hwUc i j)))
      hreg (hfr j) (hfc j)
  have hiG : ∀ k i j, Integrable (G k i j) := fun k i j =>
    integrable_mul_of_tsupport (hfk k).continuous ((hΓc k i j).continuousOn.mul (hwUc i j))
      hreg (hfr k) (hfc k)
  have hsA : Integrable fun z => ∑ i, ∑ j, A i j z :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hiA i j
  have hsB : Integrable fun z => ∑ i, ∑ j, B i j z :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hiB i j
  have hsG : Integrable fun z => ∑ i, ∑ j, ∑ k, G k i j z :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => hiG k i j
  have hAB : ∀ i j, ∫ z, A i j z = -∫ z, B i j z := fun i j =>
    integral_fderiv_mul_eq (hV i) (hfk j) (hfc j) hreg (hfr j) (hwU i j)
  rw [ch.integral_measureF r fun z hz => by simp [hdsF0 z hz],
    ch.integral_measureF r fun z hz => by simp [hv0 z hz]]
  simp_rw [hLp, hRp]
  rw [integral_sub hsA hsG, integral_sub (f := fun z => -∑ i, ∑ j, B i j z) hsB.neg hsG, integral_neg]
  congr 1
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hiA i j,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hiB i j,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hiA i j, integral_finsetSum _ fun j _ => hiB i j,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => hAB i j

end ScatChart

end MathlibExt.Analysis.Scattering.ScatTensorDefs3D
