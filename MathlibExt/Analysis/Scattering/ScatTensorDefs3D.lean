/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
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
* `AF_nonneg`, `AF_kills_potential_of_BF_zero`, `AF_eq_zero_iff`, for `AF = B† B + D M D†` with
  `M` bounded and positive (`AF_flip_not_nonneg`: the control with the penalty sign flipped).
* `solProj_idem`, `inner_solProj_dsF`.
* `BF_modelFamily`, `dsF_modelChart`: on the model chart (`x = -1/z₀` on `z₀ < 0`, coordinate
  frame, bend coefficients `(a₁, a₂, b)`, parabolic rays) `BF` is `frozenTensorXRay` and `dsF` is
  `dScatCurvedOp` of `ScatteringTensorFrozenOp3D`, so the two definitions cannot drift apart.
* `BF_dsF_eq_zero`: along a geodesic family (`IsGeodesic`, `vel' = -Γ(vel, vel)`), `BF` kills
  `dsF v` for a test one-form `v` wherever the curve leaves `tsupport v`
  (`modelFamily_isGeodesic`: the model rays are geodesics).
* `nonvacuity_witness`: a nonzero `dsF v`, `v` a test one-form, killed by the model `BF`.

## Conventions and scope

* `BF` takes `(z, lam, θ)`; the weight is `e^{F (1/x(γ t) - 1/x(z))}` (`e^{-F ΔX}` in box
  coordinates), cut off by the indicator of the region (so `BF` reads `u` and `x` only there); the
  cutoff `χ` enters only the normal form `BFform`, as in `frozenNormalForm`. `BFform` is a lower
  integral (`ℝ≥0∞`), so a non-integrable integrand gives `∞`, not `0`.
* The model identities are pointwise. `μ_r` on `modelChart` has weight `|z₀|^{4 - 2r}`, not the
  frozen `dz`, so `BFform (modelFamily …) ≠ frozenNormalForm`; freezing the form, measure weight
  included, is rung 4e's job.
* `AF` is stated for bounded operators between Hilbert spaces: `B`, `D` and the penalty `M` are
  abstract there (in the application `M = ⟨D⟩⁻³` with Mathlib's `𝓕` and
  `⟨ζ⟩ = √(F² + Σ (2π ν_k)²)`). Unbounded `dsF` and `BF` on `L2F` are not set up as operators here.
* The chart's frame, connection coefficients and metric are data; nothing derives the frame or
  `Γ` from the metric. The metric `g` is unused here, and the frame is not assumed to be a basis
  (a degenerate frame can collapse `potSpace`): end-to-end rungs must add a frame
  nondegeneracy bound, `g`-orthonormality of the frame and that `Γ` is `g`'s Levi-Civita
  connection (`modelChart`'s flat `g` is not compatible with its `Γ`, by design).
  The frozen limit of `dsFAdj` (`divScatCurvedOp` up to density-derivative
  terms) is not proved here.

## References

* P. Stefanov, G. Uhlmann, A. Vasy, *Inverting the local geodesic X-ray transform on tensors*,
  J. Anal. Math. 136 (2018), 151-208.
* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83-120.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace ComplexConjugate ContDiff ENNReal NNReal SchwartzMap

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

/-- `unsym` inverts `toSym6` on symmetric matrices. -/
theorem unsym_toSym6 {T : Fin 3 → Fin 3 → ℂ} (hT : ∀ i j, T i j = T j i) (i j : Fin 3) :
    unsym (toSym6 T) i j = T i j := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  fin_cases i <;> fin_cases j <;> simp [unsym, toSym6, symIdx, symCoef, h2, hT 1 0, hT 2 0, hT 2 1]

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
All are data; nothing here derives the frame or `Γ` from the metric. The metric `g` is unused
in this file, and the frame is not assumed to be a basis: rungs that need either must add it. -/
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
  contDiffOn_x : ContDiffOn ℝ 3 x region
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
          ((EuclideanSpace.proj (𝕜 := ℝ) k : E3 →L[ℝ] ℝ).contDiff.comp hV).differentiable
            one_ne_zero z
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

lemma measurable_dens (r : ℝ) : Measurable (ch.dens r) := by
  classical
  refine measurable_real_toNNReal.comp ?_
  rw [← piecewise_eq_indicator]
  exact ContinuousOn.measurable_piecewise
    (ch.contDiffOn_x.continuousOn.rpow_const fun z hz => Or.inl (ch.x_pos z hz).ne')
    continuousOn_const ch.isOpen_region.measurableSet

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
  contDiffOn_const.div ch.contDiffOn_x fun z hz => (ch.x_pos z hz).ne'

lemma contDiffOn_expC (F : ℝ) :
    ContDiffOn ℝ 3 (fun z => ((rexp (F / ch.x z) : ℝ) : ℂ)) ch.region :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (Real.contDiff_exp.comp_contDiffOn
    (ch.contDiffOn_div_x F))

lemma contDiffOn_weight (r : ℝ) : ContDiffOn ℝ 3 (ch.weight r) ch.region :=
  ch.contDiffOn_x.rpow_const_of_ne fun z hz => (ch.x_pos z hz).ne'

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
  rw [integral_sub hsA hsG, integral_sub (f := fun z => -∑ i, ∑ j, B i j z) hsB.neg hsG,
    integral_neg]
  congr 1
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hiA i j,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hiB i j,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hiA i j, integral_finsetSum _ fun j _ => hiB i j,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => hAB i j

/-! ## The conjugated field and where `dsF v` vanishes -/

/-- The components of `e^{F/x} v` are `C¹` for a test one-form `v`. -/
lemma contDiff_conjField (F : ℝ) {v : E3 → Vec3C} (hv : ch.IsTestField v) (k : Fin 3) :
    ContDiff ℝ 1 fun z => (((rexp (F / ch.x z) : ℝ) : ℂ) • v z : Vec3C) k := by
  obtain ⟨hvs, -, hvr⟩ := hv
  have hvk : ContDiff ℝ 1 fun z => v z k :=
    ((EuclideanSpace.proj (𝕜 := ℂ) k : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
      (hvs.of_le (by norm_cast))
  have hsup : Function.support (fun z => v z k) ⊆ Function.support v := fun z hz h =>
    hz (by simp [h])
  have := contDiff_mul_of_tsupport hvk ((ch.contDiffOn_expC F).of_le (by norm_cast))
    ch.isOpen_region ((closure_mono hsup).trans hvr)
  simpa using this

/-- The conjugated field is eventually `0` near a point off `tsupport v`. -/
lemma conjField_eventually_zero (F : ℝ) {v : E3 → Vec3C} {z : E3} (hz : z ∉ tsupport v)
    (k : Fin 3) :
    (fun y => (((rexp (F / ch.x y) : ℝ) : ℂ) • v y : Vec3C) k) =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
  simp [hy]

/-- `dsF v` vanishes off `tsupport v`. -/
lemma dsF_eq_zero_of_notMem (F : ℝ) {v : E3 → Vec3C} {z : E3} (hz : z ∉ tsupport v) :
    ch.dsF F v z = 0 := by
  have hD : ∀ i j, ch.frameD (fun y => ((rexp (F / ch.x y) : ℝ) : ℂ) • v y) z i j = 0 :=
    fun i j => by
      simp only [frameD]
      rw [(ch.conjField_eventually_zero F hz j).fderiv_eq]
      simp
  have hw0 : ∀ k, ((((rexp (F / ch.x z) : ℝ) : ℂ) • v z : Vec3C)) k = 0 := fun k =>
    (ch.conjField_eventually_zero F hz k).self_of_nhds
  have : ∀ i j, ch.dsym (fun y => ((rexp (F / ch.x y) : ℝ) : ℂ) • v y) z i j = 0 :=
    fun i j => by simp only [dsym, hD, hw0]; simp
  simp only [dsF]
  rw [show ch.dsym (fun y => ((rexp (F / ch.x y) : ℝ) : ℂ) • v y) z = fun _ _ => 0 from
    funext fun i => funext fun j => this i j]
  ext k
  simp [toSym6]

/-- `dsF v` vanishes off the region. -/
lemma dsF_eq_zero_of_notMem_region (F : ℝ) {v : E3 → Vec3C} (hv : ch.IsTestField v) {z : E3}
    (hz : z ∉ ch.region) : ch.dsF F v z = 0 :=
  ch.dsF_eq_zero_of_notMem F fun h => hz (hv.2.2 h)

/-- The symmetric gradient is symmetric. -/
lemma dsym_symm (w : E3 → Vec3C) (z : E3) (i j : Fin 3) : ch.dsym w z i j = ch.dsym w z j i := by
  simp only [dsym, Γs]
  rw [add_comm (ch.frameD w z i j)]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [add_comm (ch.Γ z k i j)]

/-! ## The potentials and the projection off them -/

/-- The potentials in `L2F r`: the closed span of the classes of `dsF v`, `v` a test one-form. -/
def potSpace (F r : ℝ) : Submodule ℂ (ch.L2F r) :=
  (Submodule.span ℂ {f : ch.L2F r | ∃ v, ch.IsTestField v ∧
    (f : E3 → Sym6) =ᵐ[ch.measureF r] ch.dsF F v}).topologicalClosure

instance (F r : ℝ) : (ch.potSpace F r)ᗮ.HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The orthogonal projection onto the complement of the potentials (the solenoidal part). -/
def solProj (F r : ℝ) : ch.L2F r →L[ℂ] ch.L2F r := (ch.potSpace F r)ᗮ.starProjection

theorem solProj_idem (F r : ℝ) (f : ch.L2F r) :
    ch.solProj F r (ch.solProj F r f) = ch.solProj F r f :=
  Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ f)

/-- The solenoidal part is orthogonal to every potential. -/
theorem inner_solProj_pot (F r : ℝ) (f : ch.L2F r) {p : ch.L2F r} (hp : p ∈ ch.potSpace F r) :
    ⟪ch.solProj F r f, p⟫_ℂ = 0 :=
  Submodule.inner_left_of_mem_orthogonal hp (Submodule.starProjection_apply_mem _ f)

/-- The solenoidal part is orthogonal to the class of `dsF v` for each test one-form `v`. -/
theorem inner_solProj_dsF (F r : ℝ) (f p : ch.L2F r) {v : E3 → Vec3C} (hv : ch.IsTestField v)
    (hp : (p : E3 → Sym6) =ᵐ[ch.measureF r] ch.dsF F v) :
    ⟪ch.solProj F r f, p⟫_ℂ = 0 :=
  ch.inner_solProj_pot F r f
    ((Submodule.span ℂ _).le_topologicalClosure (Submodule.subset_span ⟨v, hv, hp⟩))

end ScatChart

/-! ## Curve families and the ray transform -/

/-- The tensor `a ⊗ a` of a frame-component velocity, in the basis of `toSym6`. -/
def symPair (a : E3) : Sym6 := toSym6 fun i j => ((a i * a j : ℝ) : ℂ)

/-- A family of curves `t ↦ γ z lam θ t` from each base point `z` (`lam` the normal speed
parameter, `θ` the tangential direction), with velocity `vel` in frame components, and the cutoff
`χ` in `lam` of the normal form. -/
structure CurveFamily (ch : ScatChart) where
  /-- The curves. -/
  γ : E3 → ℝ → ℝ → ℝ → E3
  /-- The velocity, in the frame. -/
  vel : E3 → ℝ → ℝ → ℝ → E3
  /-- The cutoff in `lam`. -/
  χ : ℝ → ℝ
  start : ∀ z lam θ, γ z lam θ 0 = z
  hasDerivAt_γ : ∀ z lam θ t,
    HasDerivAt (γ z lam θ) (∑ i, vel z lam θ t i • ch.frame (γ z lam θ t) i) t

namespace CurveFamily

variable {ch : ScatChart} (fam : CurveFamily ch)

/-- The base-point-weighted ray transform
`BF u (z, lam, θ) = ∫ 1_Ω(γ t) e^{F (1/x(γ t) - 1/x(z))} ⟪γ̇ ⊗ γ̇, u(γ t)⟫ dt`, with the
indicator of the region `Ω`, so that `BF` reads `u` (and `x`) only on the region. -/
def BF (F : ℝ) (u : E3 → Sym6) (z : E3) (lam θ : ℝ) : ℂ :=
  ∫ t : ℝ, ch.region.indicator (fun _ => (1 : ℂ)) (fam.γ z lam θ t) *
    ((rexp (F / ch.x (fam.γ z lam θ t) - F / ch.x z) : ℝ) : ℂ) *
    ⟪symPair (fam.vel z lam θ t), u (fam.γ z lam θ t)⟫_ℂ

/-- The normal form `∫ χ(lam)² ∫_0^{2π} ∫ |BF u|² dμ_r`, as a lower integral (so it is `∞`, not
`0`, where an integrand fails to be integrable). Freezing it to `frozenNormalForm`, including the
measure weight, is rung 4e's job: on `modelChart` only the pointwise identity `BF_modelFamily`
holds, since `μ_r` there has weight `|z₀|^{4 - 2r}`. -/
def BFform (F r : ℝ) (u : E3 → Sym6) : ℝ≥0∞ :=
  ∫⁻ lam : ℝ, ‖fam.χ lam‖ₑ ^ 2 *
    ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ z, ‖fam.BF F u z lam θ‖ₑ ^ 2 ∂ch.measureF r

/-- The curves are geodesics of the connection `Γ`: in frame components,
`vel' = -Γ(vel, vel)`, i.e. `vel'_k = -Σ_{i,j} Γ k i j vel_i vel_j`. -/
def IsGeodesic : Prop :=
  ∀ z lam θ t, HasDerivAt (fam.vel z lam θ)
    (WithLp.toLp 2 fun k => -∑ i, ∑ j, ch.Γ (fam.γ z lam θ t) k i j *
      fam.vel z lam θ t i * fam.vel z lam θ t j) t

/-- **Gauge annihilation on a curved chart.** Along a geodesic family, `BF` kills `dsF v` for a
test one-form `v` at each `(z, lam, θ)` whose curve leaves `tsupport v` for large `|t|`: the
integrand is `e^{-F/x(z)} d/dt ⟨γ̇, e^{F/x} v⟩(γ t)`. -/
theorem BF_dsF_eq_zero (hg : fam.IsGeodesic) (F : ℝ) {v : E3 → Vec3C} (hv : ch.IsTestField v)
    {z : E3} {lam θ : ℝ} (hexit : ∃ T, ∀ t, T < |t| → fam.γ z lam θ t ∉ tsupport v) :
    fam.BF F (ch.dsF F v) z lam θ = 0 := by
  obtain ⟨T, hT⟩ := hexit
  set γ := fam.γ z lam θ with hγ
  set vel := fam.vel z lam θ with hvel
  set w : E3 → Vec3C := fun y => ((rexp (F / ch.x y) : ℝ) : ℂ) • v y with hw
  have hwk : ∀ k, ContDiff ℝ 1 fun y => w y k := ch.contDiff_conjField F hv
  have hwd : ∀ k, Differentiable ℝ fun y => w y k := fun k => (hwk k).differentiable one_ne_zero
  have hγd : ∀ t, HasDerivAt γ (∑ i, vel t i • ch.frame (γ t) i) t := fam.hasDerivAt_γ z lam θ
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγd t).continuousAt
  have hvc : Continuous vel := continuous_iff_continuousAt.2 fun t => (hg z lam θ t).continuousAt
  have hvk : ∀ i, Continuous fun t => vel t i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hvc
  -- the primitive and its derivative
  set acc : Fin 3 → ℝ → ℝ := fun k t => -∑ i, ∑ j, ch.Γ (γ t) k i j * vel t i * vel t j with hacc
  set f : ℝ → ℂ := fun t => ∑ k, ((vel t k : ℝ) : ℂ) * w (γ t) k with hf
  set f' : ℝ → ℂ := fun t => ∑ k, (((acc k t : ℝ) : ℂ) * w (γ t) k +
    ((vel t k : ℝ) : ℂ) * fderiv ℝ (fun y => w y k) (γ t) (∑ i, vel t i • ch.frame (γ t) i))
    with hf'
  have hderiv : ∀ t, HasDerivAt f (f' t) t := fun t => by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h1 : HasDerivAt (fun t => vel t k) (acc k t) t := by
      exact (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t (hg z lam θ t)
    exact h1.ofReal_comp.mul ((hwd k (γ t)).hasFDerivAt.comp_hasDerivAt t (hγd t))
  -- off `tsupport v` both vanish
  have hw0 : ∀ y ∉ tsupport v, ∀ k, w y k = 0 := fun y hy k =>
    (ch.conjField_eventually_zero F hy k).self_of_nhds
  have hdw0 : ∀ y ∉ tsupport v, ∀ k, fderiv ℝ (fun y => w y k) y = 0 := fun y hy k => by
    rw [(ch.conjField_eventually_zero F hy k).fderiv_eq]; simp
  have hf'0 : ∀ t, γ t ∉ tsupport v → f' t = 0 := fun t ht => by
    simp [hf', hw0 _ ht, hdw0 _ ht]
  have hf0 : ∀ t, γ t ∉ tsupport v → f t = 0 := fun t ht => by simp [hf, hw0 _ ht]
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
  unfold BF
  exact (integral_congr_ae (Eventually.of_forall hpt)).trans
    (by rw [integral_const_mul, hint, mul_zero])

end CurveFamily

/-! ## The operator `AF = BF* BF + D M D*`, on Hilbert spaces

`B` stands for `BF`, `D` for `dsF` and `M` for the penalty `Mpen` (in the application `⟨D⟩⁻³`, as
`negThreeHalfSobolevNormSq3` of `ScatteringTensorFrozenOp3D`); only boundedness and positivity of
`M` are used. -/

section AF

variable {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- `AF = B† B + D M D†`. -/
def AF (B : H →L[ℂ] K) (D : L →L[ℂ] H) (M : L →L[ℂ] L) : H →L[ℂ] H :=
  B.adjoint ∘L B + D ∘L M ∘L D.adjoint

theorem inner_AF (B : H →L[ℂ] K) (D : L →L[ℂ] H) (M : L →L[ℂ] L) (u : H) :
    ⟪AF B D M u, u⟫_ℂ = ⟪B u, B u⟫_ℂ + ⟪M (D.adjoint u), D.adjoint u⟫_ℂ := by
  simp only [AF, add_apply, ContinuousLinearMap.comp_apply, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left]
  exact congrArg _ (ContinuousLinearMap.adjoint_inner_right D _ _).symm

theorem AF_nonneg (B : H →L[ℂ] K) (D : L →L[ℂ] H) {M : L →L[ℂ] L} (hM : M.IsPositive) (u : H) :
    0 ≤ RCLike.re ⟪AF B D M u, u⟫_ℂ := by
  rw [inner_AF, map_add]
  exact add_nonneg (by rw [inner_self_eq_norm_sq_to_K]; norm_cast; positivity)
    (hM.re_inner_nonneg_left _)

/-- A field with `B u = 0` and `D† u = 0` is in the kernel of `AF`. -/
theorem AF_kills_potential_of_BF_zero (B : H →L[ℂ] K) (D : L →L[ℂ] H) (M : L →L[ℂ] L) {u : H}
    (hB : B u = 0) (hD : D.adjoint u = 0) : AF B D M u = 0 := by
  simp [AF, hB, hD]

/-- With `M` strictly positive, `AF u = 0` exactly when `B u = 0` and `D† u = 0`. -/
theorem AF_eq_zero_iff (B : H →L[ℂ] K) (D : L →L[ℂ] H) {M : L →L[ℂ] L} (hM : M.IsPositive)
    (hMs : ∀ w, w ≠ 0 → 0 < RCLike.re ⟪M w, w⟫_ℂ) (u : H) :
    AF B D M u = 0 ↔ B u = 0 ∧ D.adjoint u = 0 := by
  refine ⟨fun h => ?_, fun h => AF_kills_potential_of_BF_zero B D M h.1 h.2⟩
  have h0 := congrArg RCLike.re (inner_AF B D M u)
  rw [h, inner_zero_left, map_add, map_zero, inner_self_eq_norm_sq_to_K] at h0
  norm_cast at h0
  have h1 := hM.re_inner_nonneg_left (D.adjoint u)
  have h2 : ‖B u‖ ^ 2 = 0 := by linarith [sq_nonneg ‖B u‖]
  refine ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2), ?_⟩
  by_contra hne
  linarith [hMs _ hne]

/-- **Control.** With the penalty's sign flipped, `B† B - D M D†` is not nonnegative: on `ℂ`
with `B = 0`, `D = M = 1` and `u = 1` the form is `-1`. -/
theorem AF_flip_not_nonneg :
    ¬ ∀ (B D M : ℂ →L[ℂ] ℂ), M.IsPositive → ∀ u : ℂ,
      0 ≤ RCLike.re ⟪(B.adjoint ∘L B - D ∘L M ∘L D.adjoint) u, u⟫_ℂ := by
  intro h
  have h1 := h 0 1 1 ContinuousLinearMap.isPositive_one 1
  simp at h1
  norm_num at h1

end AF

/-! ## The model chart: the frozen operators of `ScatteringTensorFrozenOp3D`

On the half-space `z₀ < 0` with `x = -1/z₀`, the coordinate frame, the bend coefficients
`(a₁, a₂, b)` as the only connection coefficients, and the parabolic rays of
`ScatteringTensorFrozenOp3D` as the family, `BF` is that file's `frozenTensorXRay` and `dsF` its
`dScatCurvedOp`. So the two definitions of the frozen transform cannot drift apart. -/

section Model

open ScatteringTensorSymbol3D ScatteringTensorFrozenOp3D

/-- The bend matrix `[[0, 0, 0], [0, a₁, b], [0, b, a₂]]`. -/
def bendMat (a₁ a₂ b : ℝ) : Fin 3 → Fin 3 → ℝ := ![![0, 0, 0], ![0, a₁, b], ![0, b, a₂]]

/-- The model connection coefficients: `Γ 0 i j = -2 (bendMat) i j`, the rest `0`. -/
def modelΓ (a₁ a₂ b : ℝ) (k i j : Fin 3) : ℝ := if k = 0 then -2 * bendMat a₁ a₂ b i j else 0

lemma isOpen_halfSpace : IsOpen {z : E3 | z 0 < 0} :=
  isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const

/-- The model chart. -/
def modelChart (a₁ a₂ b : ℝ) : ScatChart where
  x z := -(z 0)⁻¹
  region := {z | z 0 < 0}
  frame _ i := EuclideanSpace.single i 1
  Γ _ := modelΓ a₁ a₂ b
  g _ := innerSL ℝ
  frameC2 := 1
  isOpen_region := isOpen_halfSpace
  contDiffOn_x := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn.inv
    fun z hz => (show z 0 < 0 from hz).ne).neg
  x_pos z hz := neg_pos.2 (inv_lt_zero.2 hz)
  contDiff_frame _ := contDiff_const
  frame_bound z _ i m _ := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [iteratedFDeriv_const_of_ne hm.ne']; simp
  contDiff_Γ _ _ _ := contDiff_const
  contDiff_g := contDiff_const
  g_symm _ a b := real_inner_comm b a
  g_pos _ a ha := real_inner_self_pos.2 ha

lemma modelChart_div_x (a₁ a₂ b F : ℝ) (z : E3) :
    F / (modelChart a₁ a₂ b).x z = -(F * z 0) := by
  simp only [modelChart, div_neg, div_inv_eq_mul]

/-- The parabolic velocity `(lam + 2κt, cos θ, sin θ)`. -/
def parabolicVel (a₁ a₂ b lam θ t : ℝ) : E3 :=
  (lam + 2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * t) •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    (Real.cos θ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
    (Real.sin θ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

lemma hasDerivAt_parabolicRay' (a₁ a₂ b : ℝ) (x : E3) (lam θ s : ℝ) :
    HasDerivAt (fun t : ℝ => parabolicRay a₁ a₂ b x lam θ t) (parabolicVel a₁ a₂ b lam θ s) s := by
  unfold parabolicRay parabolicShift parabolicVel
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  have h0 : HasDerivAt (fun t : ℝ => lam * t + κ * t ^ 2) (lam + 2 * κ * s) s := by
    have ha : HasDerivAt (fun t : ℝ => lam * t) lam s := by
      simpa using (hasDerivAt_id s).const_mul lam
    have hb : HasDerivAt (fun t : ℝ => κ * t ^ 2) (2 * κ * s) s := by
      have := (hasDerivAt_pow 2 s).const_mul κ
      convert this using 1; ring
    exact ha.add hb
  have h1 : HasDerivAt (fun t : ℝ => t * Real.cos θ) (Real.cos θ) s := by
    simpa using (hasDerivAt_id s).mul_const (Real.cos θ)
  have h2 : HasDerivAt (fun t : ℝ => t * Real.sin θ) (Real.sin θ) s := by
    simpa using (hasDerivAt_id s).mul_const (Real.sin θ)
  have hs := ((h0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (h1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
    (h2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  simpa using hs.const_add x

lemma sum_smul_single (V : E3) : ∑ i, V i • EuclideanSpace.single i (1 : ℝ) = V := by
  ext k; fin_cases k <;> simp [Fin.sum_univ_three]

/-- The model family: the parabolic rays, with cutoff `χ`. -/
def modelFamily (a₁ a₂ b : ℝ) (χ : ℝ → ℝ) : CurveFamily (modelChart a₁ a₂ b) where
  γ z lam θ t := parabolicRay a₁ a₂ b z lam θ t
  vel _ lam θ t := parabolicVel a₁ a₂ b lam θ t
  χ := χ
  start z lam θ := by simp [parabolicRay, parabolicShift]
  hasDerivAt_γ z lam θ t := by
    simpa only [modelChart, sum_smul_single] using hasDerivAt_parabolicRay' a₁ a₂ b z lam θ t

/-- The model rays are geodesics of the model connection: `vel' = (2κ, 0, 0) = -Γ(vel, vel)`. -/
theorem modelFamily_isGeodesic (a₁ a₂ b : ℝ) (χ : ℝ → ℝ) :
    (modelFamily a₁ a₂ b χ).IsGeodesic := by
  intro z lam θ t
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) with hκ
  have h : HasDerivAt (fun t => parabolicVel a₁ a₂ b lam θ t)
      ((2 * κ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) t := by
    have h0 : HasDerivAt (fun t : ℝ => lam + 2 * κ * t) (2 * κ) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * κ)).const_add lam
    simpa [parabolicVel, ← hκ] using
      ((h0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add_const
        ((Real.cos θ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).add_const
        ((Real.sin θ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  refine h.congr_deriv ?_
  ext k
  fin_cases k <;> simp [modelFamily, modelChart, modelΓ, bendMat, parabolicVel, Fin.sum_univ_three,
    hκ, bendForm]
  ring

/-- **`BF` on the model is the frozen transform** `frozenTensorXRay`. -/
theorem BF_modelFamily (a₁ a₂ b F : ℝ) (χ : ℝ → ℝ) {u : E3 → Sym6}
    (hu : ∀ y, ¬ y 0 < 0 → u y = 0) (z : E3) (lam θ : ℝ) :
    (modelFamily a₁ a₂ b χ).BF F u z lam θ =
      frozenTensorXRay F a₁ a₂ b lam θ (fun i y => u y i) z := by
  unfold CurveFamily.BF frozenTensorXRay
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [modelFamily]
  by_cases hp : (parabolicRay a₁ a₂ b z lam θ t) 0 < 0
  swap
  · simp [hu _ hp]
  rw [indicator_of_mem (show parabolicRay a₁ a₂ b z lam θ t ∈ (modelChart a₁ a₂ b).region from hp),
    one_mul, modelChart_div_x, modelChart_div_x]
  congr 1
  · congr 2
    simp [parabolicRay, parabolicShift]
    ring
  · simp only [PiLp.inner_apply, RCLike.inner_apply', Fin.sum_univ_six, symPair, toSym6,
      symIdx, symCoef, parabolicTensorVec, parabolicVel]
    simp
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.conj_ofReal, map_ofNat]
    ring

/-- The derivative of `e^{-F z₀} f` along `d`. -/
lemma fderiv_expMul (F : ℝ) {f : E3 → ℂ} (hf : Differentiable ℝ f) (y d : E3) :
    fderiv ℝ (fun y : E3 => ((rexp (-(F * y 0)) : ℝ) : ℂ) * f y) y d =
      ((rexp (-(F * y 0)) : ℝ) : ℂ) * (fderiv ℝ f y d - (F * d 0 : ℝ) * f y) := by
  have hlin : HasFDerivAt (fun y : E3 => -(F * y 0))
      (-(F • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ))) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_smul F).neg
  have hE := Complex.ofRealCLM.hasFDerivAt.comp y hlin.exp
  rw [show (fun y : E3 => ((rexp (-(F * y 0)) : ℝ) : ℂ) * f y) =
      (Complex.ofRealCLM ∘ fun y : E3 => rexp (-(F * y 0))) * f from rfl,
    (hE.mul (hf y).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    neg_apply, smul_eq_mul, Function.comp_apply, PiLp.proj_apply]
  push_cast
  ring

/-- **`dsF` on the model is the frozen gradient** `dScatCurvedOp`. -/
theorem dsF_modelChart (a₁ a₂ b F : ℝ) {v : Fin 3 → E3 → ℂ} (hv : ∀ j, Differentiable ℝ (v j))
    (z : E3) (i : Fin 6) :
    (modelChart a₁ a₂ b).dsF F (fun y => WithLp.toLp 2 fun j => v j y) z i =
      dScatCurvedOp F a₁ a₂ b v i z := by
  have hw : ∀ j, (fun y => ((((rexp (F / (modelChart a₁ a₂ b).x y) : ℝ) : ℂ) •
      (WithLp.toLp 2 fun j => v j y : Vec3C)) : Vec3C) j) =
      fun y : E3 => ((rexp (-(F * y 0)) : ℝ) : ℂ) * v j y := fun j => by
    funext y; simp [modelChart_div_x]
  have hD : ∀ k j, (modelChart a₁ a₂ b).frameD
      (fun y => ((rexp (F / (modelChart a₁ a₂ b).x y) : ℝ) : ℂ) • WithLp.toLp 2 fun j => v j y)
      z k j = ((rexp (-(F * z 0)) : ℝ) : ℂ) *
        (coordDeriv k (v j) z - ((F * (EuclideanSpace.single k (1 : ℝ) : E3) 0 : ℝ) : ℂ) * v j z) :=
    fun k j => by
      simp only [ScatChart.frameD]
      rw [hw j, fderiv_expMul F (hv j)]
      rfl
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2' : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  simp only [ScatChart.dsF, PiLp.smul_apply, smul_eq_mul, toSym6, ScatChart.dsym, hD,
    ScatChart.Γs]
  simp only [modelChart, modelΓ, bendMat, Fin.sum_univ_three]
  have hdiv : ∀ X : ℂ, X / ((√2 : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) * X / 2 := fun X => by
    rw [div_eq_div_iff h2' two_ne_zero]; linear_combination (-X) * h2
  fin_cases i <;> simp [symIdx, symCoef, dScatCurvedOp, hdiv] <;>
    simp only [div_neg, div_inv_eq_mul, Complex.exp_neg] <;> field_simp <;> ring

/-! ## Non-vacuity: a nonzero potential that the model transform kills -/

/-- The point `(-2, 0, 0)` of the model half-space. -/
def witnessCenter : E3 := (-2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- A smooth bump at `witnessCenter`, equal to `1` near it and supported in the unit ball. -/
def witnessBump : ContDiffBump witnessCenter := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The bump, complex valued. -/
def witnessφ (z : E3) : ℂ := ((witnessBump z : ℝ) : ℂ)

/-- The witness one-form `(φ, 0, 0)`. -/
def witnessV : Fin 3 → E3 → ℂ := ![witnessφ, 0, 0]

lemma contDiff_witnessφ : ContDiff ℝ ∞ witnessφ :=
  Complex.ofRealCLM.contDiff.comp witnessBump.contDiff

lemma hasCompactSupport_witnessφ : HasCompactSupport witnessφ :=
  witnessBump.hasCompactSupport.comp_left Complex.ofReal_zero

lemma tsupport_witnessφ : tsupport witnessφ ⊆ {z : E3 | z 0 < 0} := by
  have hsub : tsupport witnessφ ⊆ Metric.closedBall witnessCenter 1 := by
    rw [← show witnessBump.rOut = 1 from rfl, ← witnessBump.tsupport_eq]
    exact closure_mono fun z hz h => hz (by simp [witnessφ, h])
  refine hsub.trans fun z hz => ?_
  have h1 := (PiLp.norm_apply_le (z - witnessCenter) 0).trans (mem_closedBall_iff_norm.1 hz)
  simp only [witnessCenter, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs] at h1
  simp at h1
  change z 0 < 0
  linarith [(abs_le.1 h1).2]

lemma differentiable_witnessV (j : Fin 3) : Differentiable ℝ (witnessV j) := by
  fin_cases j
  · exact contDiff_witnessφ.differentiable (by simp)
  · exact differentiable_const 0
  · exact differentiable_const 0

/-- The witness one-form as a field of `Vec3C`. -/
def witnessField (y : E3) : Vec3C := WithLp.toLp 2 fun j => witnessV j y

lemma witnessField_eq :
    witnessField = fun y => witnessφ y • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) := by
  funext y; ext j; fin_cases j <;> simp [witnessField, witnessV]

lemma isTestField_witnessField : (modelChart 1 1 0).IsTestField witnessField := by
  rw [witnessField_eq]
  exact ⟨contDiff_witnessφ.smul contDiff_const, hasCompactSupport_witnessφ.smul_right,
    (tsupport_smul_subset_left _ _).trans tsupport_witnessφ⟩

lemma dsF_witnessField_ne (F : ℝ) : (modelChart 1 1 0).dsF F witnessField ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : E3 → Sym6 => f witnessCenter 1) h
  rw [show witnessField = fun y => WithLp.toLp 2 fun j => witnessV j y from rfl,
    dsF_modelChart 1 1 0 F differentiable_witnessV] at h1
  have hc : witnessBump witnessCenter = 1 :=
    witnessBump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [witnessBump]))
  simp [dScatCurvedOp, witnessV, witnessφ, coordDeriv, hc] at h1

/-- **Non-vacuity witness.** On the model chart with bend `(1, 1, 0)` and `F > 0`, the test
one-form `(φ, 0, 0)` (`φ` a bump in the half-space) has `dsF v ≠ 0`, and the model ray transform
kills `dsF v` at every `(z, lam, θ)`. -/
theorem nonvacuity_witness (F : ℝ) (hF : 0 < F) (χ : ℝ → ℝ) :
    ∃ v, (modelChart 1 1 0).IsTestField v ∧ (modelChart 1 1 0).dsF F v ≠ 0 ∧
      ∀ z lam θ, (modelFamily 1 1 0 χ).BF F ((modelChart 1 1 0).dsF F v) z lam θ = 0 := by
  refine ⟨witnessField, isTestField_witnessField, dsF_witnessField_ne F, fun z lam θ => ?_⟩
  rw [BF_modelFamily 1 1 0 F χ (fun y hy =>
    (modelChart 1 1 0).dsF_eq_zero_of_notMem_region F isTestField_witnessField hy)]
  set vS : Fin 3 → 𝓢(E3, ℂ) :=
    ![hasCompactSupport_witnessφ.toSchwartzMap contDiff_witnessφ, 0, 0] with hvS
  have hv : (fun j => (vS j : E3 → ℂ)) = witnessV := by
    funext j; fin_cases j <;> rfl
  have hfun : (fun i y => (modelChart 1 1 0).dsF F witnessField y i) =
      dScatCurvedOp F 1 1 0 (fun j => vS j) := by
    funext i y
    rw [hv]
    exact dsF_modelChart 1 1 0 F differentiable_witnessV y i
  rw [hfun]
  exact frozenTensorXRay_dScatCurvedOp_eq_zero hF (by simp [bendForm]) vS z

end Model

end MathlibExt.Analysis.Scattering.ScatTensorDefs3D
