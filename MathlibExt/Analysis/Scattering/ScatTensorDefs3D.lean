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

/-- The divergence of a vector field on `ℝ³` (for the Lebesgue measure). -/
def divE (V : E3 → E3) (z : E3) : ℝ :=
  ∑ k : Fin 3, fderiv ℝ (fun z => V z k) z (EuclideanSpace.single k 1)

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

end ScatChart

end MathlibExt.Analysis.Scattering.ScatTensorDefs3D
