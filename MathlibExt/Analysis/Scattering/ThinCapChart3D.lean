/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapDefs3D
public import MathlibExt.Analysis.Scattering.MetricDerivLipschitz3D

/-!
# Coordinates for the thin-cap route (`BR-13`, piece `A5`)

Near a point `p` of a sphere `S_r` that is convex for a `C³` metric `G`, there are coordinates in
which `G` becomes a metric `g` that is Euclidean to first order at `x₁ = e p`, has the bounds of
the collar on the shell `ρ/2 ≤ |x| ≤ 2ρ` and satisfies the convexity condition up to `4ρ`; and the
chart carries the ball `|x| ≤ r` into the ball of radius `ρ`. The inverse chart maps unit-speed
geodesics of `g` to unit-speed geodesics of `G`.

The inverse chart is explicit: `ψ(y) = p + S(y - x₁) - Γ(S(y - x₁), S(y - x₁))/2`, with `S` a frame
for `G(p)` and `Γ` the Christoffel form of `G` at `p`. The metric `g` is the pull-back `ψ*G` blended
into the Euclidean metric by a bump of radius `δ` around `x₁`, so it is `C³` on all of `ℝ³` and
needs no inverse map. The chart `e` is the local inverse of `ψ`, from the inverse function theorem.

* `exists_frame`: a positive symmetric form is Euclidean in some linear frame.
* `chr`, `chr_compat`, `norm_chr_le`: the Christoffel form at a point, metric compatibility, and
  `|Γ(u, u)| ≤ 3M/(2c₀) |u|²`.
* `fderiv_gp_self`: the pulled-back metric has zero derivative at `x₁`.
* `norm_le_of_psi`: the image of the ball lies in the ball of radius `ρ` tangent at `x₁`. This is
  where `3/(2c₀) M R < 1` (convexity of `S_r` for `G`) is used; no Taylor expansion is needed.
* `a5_chart : A5ChartStatement`, `a5_geodesic : A5GeodesicStatement`.

## Scope

The constants `ρ`, `M'`, `K'` of the `GoodMetric` are not explicit beyond what the statement asks:
`c₀' = 1/2`, `C' = 3/2`, and `12 ρ M' = 1/2`. `K'` comes from compactness (via
`MetricDerivLipschitz3D`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Real
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GlobalCapDuality3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D
open MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.MetricDerivLipschitz3D

noncomputable section

/-- Instance search does not reach the norm on `E3 →L E3 →L E3 →L ℝ` on its own; these two local
instances (the standard ones) let it. -/
noncomputable local instance instNACGBilA5 :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

noncomputable local instance instNSBilA5 :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

namespace MathlibExt.Analysis.Scattering.ThinCapChart3D

/-! ## A frame for a positive form -/

/-- The standard basis of `ℝ³`. -/
abbrev b0 : Module.Basis (Fin 3) ℝ E3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

/-- A positive symmetric form is the Euclidean one in a suitable linear frame. -/
theorem exists_frame (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (hsymm : ∀ u w, B u w = B w u)
    (hpos : ∀ w, w ≠ 0 → 0 < B w w) :
    ∃ S : E3 ≃L[ℝ] E3, ∀ a b, B (S a) (S b) = inner ℝ a b := by
  let Bl : LinearMap.BilinForm ℝ E3 := ContinuousLinearMap.toLinearMap₁₂ B
  have hBl : LinearMap.IsSymm Bl :=
    LinearMap.BilinForm.isSymm_iff.1 ⟨fun u w => hsymm u w⟩
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (K := ℝ) hBl
  have hvpos : ∀ i, 0 < B (v i) (v i) := fun i => hpos _ (v.ne_zero i)
  let c : Fin (Module.finrank ℝ E3) → ℝˣ := fun i =>
    Units.mk0 (√(B (v i) (v i)))⁻¹ (inv_ne_zero (Real.sqrt_pos.2 (hvpos i)).ne')
  let w := v.unitsSMul c
  have hfr : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  let ei : Fin 3 ≃ Fin (Module.finrank ℝ E3) := finCongr hfr.symm
  let S : E3 ≃L[ℝ] E3 := (b0.equiv w ei).toContinuousLinearEquiv
  refine ⟨S, ?_⟩
  have hS : ∀ i, S (b0 i) = (√(B (v (ei i)) (v (ei i))))⁻¹ • v (ei i) := by
    intro i
    simp only [S, LinearEquiv.coe_toContinuousLinearEquiv', Module.Basis.equiv_apply, w,
      Module.Basis.unitsSMul_apply, c, Units.smul_mk0]
  have key : ∀ i j, B (S (b0 i)) (S (b0 j)) = inner ℝ (b0 i) (b0 j) := by
    intro i j
    rw [hS, hS, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    have hon := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal
    rw [orthonormal_iff_ite] at hon
    simp only [b0, OrthonormalBasis.coe_toBasis]
    rw [hon i j]
    by_cases hij : i = j
    · subst hij
      have h0 := hvpos (ei i)
      simp only [ite_true]
      field_simp
      rw [Real.sq_sqrt h0.le]
    · simp only [hij, ite_false]
      have : B (v (ei i)) (v (ei j)) = 0 := hv (fun h => hij (ei.injective h))
      rw [this]; ring
  intro a b
  have := LinearMap.BilinForm.ext_basis (B := ContinuousLinearMap.toLinearMap₁₂
      ((B.bilinearComp (S : E3 →L[ℝ] E3) (S : E3 →L[ℝ] E3))))
    (F₂ := ContinuousLinearMap.toLinearMap₁₂ (innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ)) b0
    (fun i j => by simp only [ContinuousLinearMap.toLinearMap₁₂_apply]; exact key i j)
  have h2 := LinearMap.congr_fun₂ this a b
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply] at h2
  exact h2

/-! ## The Christoffel form at a point -/

section Christoffel

variable (D : E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ) (S : E3 ≃L[ℝ] E3)

/-- `chrB u a b = (D u a b + D a u b - D b u a) / 2`, the Christoffel form of the first kind, for
`D u a b` the derivative in the direction `u` of the metric applied to `a`, `b`. -/
def chrB (u a : E3) : E3 →L[ℝ] ℝ := (1 / 2 : ℝ) • (D u a + D a u - (D.flip u).flip a)

theorem chrB_apply (u a b : E3) : chrB D u a b = (D u a b + D a u b - D b u a) / 2 := by
  simp [chrB]; ring

theorem chrB_add_left (u u' a : E3) : chrB D (u + u') a = chrB D u a + chrB D u' a := by
  ext b; simp only [chrB_apply, add_apply, map_add]; ring

theorem chrB_smul_left (c : ℝ) (u a : E3) : chrB D (c • u) a = c • chrB D u a := by
  ext b; simp only [chrB_apply, smul_apply, map_smul, smul_eq_mul]; ring

theorem chrB_add_right (u a a' : E3) : chrB D u (a + a') = chrB D u a + chrB D u a' := by
  ext b; simp only [chrB_apply, add_apply, map_add]; ring

theorem chrB_smul_right (c : ℝ) (u a : E3) : chrB D u (c • a) = c • chrB D u a := by
  ext b; simp only [chrB_apply, smul_apply, map_smul, smul_eq_mul]; ring

/-- The Christoffel form of the second kind, in the frame `S`. -/
def chrFun (u a : E3) : E3 := ∑ i, chrB D u a (S (b0 i)) • S (b0 i)

/-- The Christoffel form of the second kind, as a bilinear map. -/
def chr : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E3 →ₗ[ℝ] E3) ≃ₗ[ℝ] E3 →L[ℝ] E3).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (chrFun D S)
        (fun u u' a => by
          simp [chrFun, chrB_add_left, add_smul, Finset.sum_add_distrib])
        (fun c u a => by simp [chrFun, chrB_smul_left, Finset.smul_sum, smul_smul])
        (fun u a a' => by
          simp [chrFun, chrB_add_right, add_smul, Finset.sum_add_distrib])
        (fun c u a => by simp [chrFun, chrB_smul_right, Finset.smul_sum, smul_smul]))

theorem chr_apply (u a : E3) : chr D S u a = chrFun D S u a := rfl

variable {D S} {B : E3 →L[ℝ] E3 →L[ℝ] ℝ}

/-- `B (Γ u a) b = chrB u a b` when `S` is a frame for `B`. -/
theorem chr_pair (hS : ∀ a b, B (S a) (S b) = inner ℝ a b) (u a b : E3) :
    B (chr D S u a) b = chrB D u a b := by
  have h : ((B (chr D S u a)).comp (S : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] ℝ) =
      ((chrB D u a).comp (S : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] ℝ) := by
    refine b0.ext fun j => ?_
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearEquiv.coe_coe, chr_apply, chrFun, map_sum, map_smul,
      FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, hS]
    simp [b0, EuclideanSpace.inner_single_left]
  have := LinearMap.congr_fun h (S.symm b)
  simpa using this

/-- `Γ` is symmetric when `D u` is. -/
theorem chr_symm (hD : ∀ u a b, D u a b = D u b a) (u a : E3) : chr D S u a = chr D S a u := by
  have : chrB D u a = chrB D a u := by
    ext b; rw [chrB_apply, chrB_apply, hD b u a]; ring
  simp only [chr_apply, chrFun, this]

/-- Metric compatibility: `B (Γ u a) b + B a (Γ u b) = D u a b`. -/
theorem chr_compat (hS : ∀ a b, B (S a) (S b) = inner ℝ a b) (hB : ∀ a b, B a b = B b a)
    (hD : ∀ u a b, D u a b = D u b a) (u a b : E3) :
    B (chr D S u a) b + B a (chr D S u b) = D u a b := by
  rw [hB a, chr_pair hS, chr_pair hS, chrB_apply, chrB_apply]
  have := hD a u b; have := hD b u a; have := hD u a b; linarith

/-- `|Γ(u, u)| ≤ 3M/(2c₀) |u|²`. -/
theorem norm_chr_le (hS : ∀ a b, B (S a) (S b) = inner ℝ a b) {c₀ M : ℝ} (hc₀ : 0 < c₀)
    (hM0 : 0 ≤ M)
    (hlow : ∀ w, c₀ * ‖w‖ ^ 2 ≤ B w w) (hM : ∀ u a b, |D u a b| ≤ M * ‖u‖ * ‖a‖ * ‖b‖)
    (u : E3) : ‖chr D S u u‖ ≤ 3 * M / (2 * c₀) * ‖u‖ ^ 2 := by
  set w := chr D S u u
  have h1 : c₀ * ‖w‖ ^ 2 ≤ 3 / 2 * M * ‖u‖ ^ 2 * ‖w‖ := by
    refine (hlow w).trans ?_
    rw [chr_pair hS, chrB_apply]
    have := hM u u w; have := hM w u u
    have h3 : (D u u w + D u u w - D w u u) / 2 ≤ |D u u w| + |D w u u| / 2 := by
      have := le_abs_self (D u u w); have := neg_abs_le (D w u u); linarith
    nlinarith [h3]
  rcases (norm_nonneg w).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith

end Christoffel

/-! ## The inverse chart and the pulled-back metric -/

section Psi

variable (Γ : E3 →L[ℝ] E3 →L[ℝ] E3) (S : E3 ≃L[ℝ] E3) (p x₁ : E3)

/-- The inverse chart `ψ(y) = p + S(y - x₁) - Γ(S(y - x₁), S(y - x₁)) / 2`. -/
def psi (y : E3) : E3 := p + S (y - x₁) - (1 / 2 : ℝ) • Γ (S (y - x₁)) (S (y - x₁))

/-- The derivative of `psi`. -/
def dpsi (y : E3) : E3 →L[ℝ] E3 := (S : E3 →L[ℝ] E3) - (Γ (S (y - x₁))).comp (S : E3 →L[ℝ] E3)

theorem psi_self : psi Γ S p x₁ x₁ = p := by simp [psi]

theorem dpsi_self : dpsi Γ S x₁ x₁ = (S : E3 →L[ℝ] E3) := by simp [dpsi]

theorem dpsi_apply (y a : E3) : dpsi Γ S x₁ y a = S a - Γ (S (y - x₁)) (S a) := rfl

theorem hasFDerivAt_lin (y : E3) :
    HasFDerivAt (fun y => S (y - x₁)) (S : E3 →L[ℝ] E3) y :=
  (S : E3 →L[ℝ] E3).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₁) |>.congr_fderiv
    (by ext; simp)

variable {Γ} in
theorem hasFDerivAt_psi (hΓ : ∀ u a, Γ u a = Γ a u) (y : E3) :
    HasFDerivAt (psi Γ S p x₁) (dpsi Γ S x₁ y) y := by
  have hk := hasFDerivAt_lin S x₁ y
  have hq := (Γ.hasFDerivAt.comp y hk).clm_apply hk
  have := ((hk.const_add p).sub (hq.const_smul (1 / 2 : ℝ)))
  refine this.congr_fderiv ?_
  ext h : 1
  simp only [dpsi, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearEquiv.coe_coe]
  rw [hΓ (S h) (S (y - x₁))]
  module

theorem contDiff_lin {n : WithTop ℕ∞} : ContDiff ℝ n (fun y => S (y - x₁)) :=
  (S : E3 →L[ℝ] E3).contDiff.comp (contDiff_id.sub contDiff_const)

theorem contDiff_psi {n : WithTop ℕ∞} : ContDiff ℝ n (psi Γ S p x₁) := by
  have hk := contDiff_lin (n := n) S x₁
  exact (contDiff_const.add hk).sub
    (((Γ.contDiff.comp hk).clm_apply hk).const_smul (1 / 2 : ℝ))

theorem contDiff_dpsi {n : WithTop ℕ∞} : ContDiff ℝ n (dpsi Γ S x₁) :=
  contDiff_const.sub ((Γ.contDiff.comp (contDiff_lin S x₁)).clm_comp contDiff_const)

theorem hasFDerivAt_dpsi_apply (a y : E3) :
    HasFDerivAt (fun y => dpsi Γ S x₁ y a) (-((Γ.flip (S a)).comp (S : E3 →L[ℝ] E3))) y := by
  have hk := hasFDerivAt_lin S x₁ y
  have := (hasFDerivAt_const (S a) y).sub ((Γ.flip (S a)).hasFDerivAt.comp y hk)
  refine (this.congr_fderiv (by simp)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun z => by simp [dpsi_apply]

variable (G : Form3D)

/-- The metric `G` pulled back by `psi`: `gp y a b = G (ψ y) (Dψ y a) (Dψ y b)`. -/
def gp (y : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E3 E3 ℝ).flip (dpsi Γ S x₁ y)).comp
    ((G (psi Γ S p x₁ y)).comp (dpsi Γ S x₁ y))

theorem gp_apply (y a b : E3) :
    gp Γ S p x₁ G y a b = G (psi Γ S p x₁ y) (dpsi Γ S x₁ y a) (dpsi Γ S x₁ y b) := rfl

theorem contDiff_gp {n : WithTop ℕ∞} (hG : ContDiff ℝ n G) : ContDiff ℝ n (gp Γ S p x₁ G) :=
  (contDiff_const.clm_apply (contDiff_dpsi Γ S x₁)).clm_comp
    ((hG.comp (contDiff_psi Γ S p x₁)).clm_comp (contDiff_dpsi Γ S x₁))

theorem gp_self (hS : ∀ a b, G p (S a) (S b) = inner ℝ a b) (a b : E3) :
    gp Γ S p x₁ G x₁ a b = inner ℝ a b := by
  rw [gp_apply, psi_self, dpsi_self]; exact hS a b

/-- The derivative of the metric is symmetric in its last two slots. -/
theorem fderiv_symm {g : Form3D} (hg : Differentiable ℝ g) (hsymm : ∀ x u w, g x u w = g x w u)
    (x u a b : E3) : fderiv ℝ g x u a b = fderiv ℝ g x u b a := by
  rw [← metricDeriv_apply, ← metricDeriv_apply]
  have h1 := hasFDerivAt_metric_apply (hg x) a b
  have h2 := hasFDerivAt_metric_apply (hg x) b a
  have : (fun y => g y a b) = fun y => g y b a := funext fun y => hsymm y a b
  rw [this] at h1
  rw [h1.unique h2]

end Psi

/-- With `S` a frame for `G p` and `Γ` the Christoffel form of `G` at `p`, the pulled-back metric
has vanishing derivative at `x₁`. -/
theorem fderiv_gp_self {G : Form3D} (hG : ContDiff ℝ 1 G) (hsymm : ∀ x u w, G x u w = G x w u)
    {S : E3 ≃L[ℝ] E3} {p : E3} (hS : ∀ a b, G p (S a) (S b) = inner ℝ a b) (x₁ : E3) :
    fderiv ℝ (gp (chr (fderiv ℝ G p) S) S p x₁ G) x₁ = 0 := by
  set D := fderiv ℝ G p
  set Γ := chr D S
  have hD : ∀ u a b, D u a b = D u b a := fderiv_symm (hG.differentiable one_ne_zero) hsymm p
  have hΓ : ∀ u a, Γ u a = Γ a u := chr_symm hD
  have hgd : Differentiable ℝ (gp Γ S p x₁ G) :=
    (contDiff_gp Γ S p x₁ G hG).differentiable one_ne_zero
  have hψ := hasFDerivAt_psi S p x₁ hΓ x₁
  have hGd : HasFDerivAt G D (psi Γ S p x₁ x₁) := by
    rw [psi_self]; exact ((hG.differentiable one_ne_zero) p).hasFDerivAt
  ext u a b
  rw [zero_apply, zero_apply,
    zero_apply, ← metricDeriv_apply]
  have h1 := hasFDerivAt_metric_apply (hgd x₁) a b
  have h2 := ((hGd.comp x₁ hψ).clm_apply (hasFDerivAt_dpsi_apply Γ S x₁ a x₁)).clm_apply
    (hasFDerivAt_dpsi_apply Γ S x₁ b x₁)
  have h3 : HasFDerivAt (fun y => gp Γ S p x₁ G y a b) (0 : E3 →L[ℝ] ℝ) x₁ := by
    refine h2.congr_fderiv ?_
    ext v
    have := chr_compat hS (hsymm p) hD (S v) (S a) (S b)
    simp only [dpsi_self] at *
    simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.flip_add, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, zero_apply]
    rw [psi_self]
    linarith
  rw [h1.unique h3]; rfl

/-! ## The image of the ball lies in a ball tangent at `x₁` -/

/-- If `|p + k - Γ(k,k)/2| ≤ |p|`, with `|Γ(k,k)| ≤ B|k|²`, `|p| B ≤ κ < 1` and `B|k|` small, then
`2⟪p, k⟫ ≤ -(1 - κ)/2 |k|²`. -/
theorem inner_le_of_norm_le (Γ : E3 →L[ℝ] E3 →L[ℝ] E3) {p k : E3} {Bc κ : ℝ} (hBc : 0 ≤ Bc)
    (hΓ : ‖Γ k k‖ ≤ Bc * ‖k‖ ^ 2) (hκ : ‖p‖ * Bc ≤ κ)
    (hk : Bc * ‖k‖ ≤ (1 - κ) / 2) (h : ‖p + (k - (1 / 2 : ℝ) • Γ k k)‖ ≤ ‖p‖) :
    2 * inner ℝ p k ≤ -((1 - κ) / 2) * ‖k‖ ^ 2 := by
  set w := k - (1 / 2 : ℝ) • Γ k k
  have e1 := norm_add_sq_real p w
  have e2 : inner ℝ p w = inner ℝ p k - 1 / 2 * inner ℝ p (Γ k k) := by
    simp only [w, inner_sub_right, inner_smul_right]
  have e3 : inner ℝ p (Γ k k) ≤ κ * ‖k‖ ^ 2 := by
    have := real_inner_le_norm p (Γ k k)
    have : ‖p‖ * ‖Γ k k‖ ≤ ‖p‖ * (Bc * ‖k‖ ^ 2) := mul_le_mul_of_nonneg_left hΓ (norm_nonneg _)
    nlinarith [norm_nonneg k, sq_nonneg ‖k‖]
  have e4 : ‖k‖ - 1 / 2 * ‖Γ k k‖ ≤ ‖w‖ := by
    have := norm_sub_norm_le k ((1 / 2 : ℝ) • Γ k k)
    rw [norm_smul] at this; simpa [w] using this
  have e5 : 1 / 2 * ‖Γ k k‖ ≤ (1 - κ) / 4 * ‖k‖ := by
    nlinarith [norm_nonneg k]
  have ht : (1 - (1 - κ) / 4) * ‖k‖ ≤ ‖w‖ := by linarith
  have ht0 : 0 ≤ (1 - (1 - κ) / 4) * ‖k‖ := by
    have : 0 ≤ 1 - (1 - κ) / 4 := by
      have : 0 ≤ ‖p‖ * Bc := mul_nonneg (norm_nonneg p) hBc
      linarith
    exact mul_nonneg this (norm_nonneg k)
  have hw2 : ((1 - (1 - κ) / 4) * ‖k‖) ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ ht0 ht 2
  have hp2 : ‖p + w‖ ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg ((1 - κ) / 4 * ‖k‖)]

/-- The chart's image of the ball `|x| ≤ |p|` near `x₁ = (ρ/|m|) m`, `m = S* p`, lies in the
ball of radius `ρ`. -/
theorem norm_le_of_psi (Γ : E3 →L[ℝ] E3 →L[ℝ] E3) (S : E3 ≃L[ℝ] E3) {p x₁ y : E3}
    {Bc κ ρ : ℝ} (hBc : 0 ≤ Bc) (hΓ : ∀ k, ‖Γ k k‖ ≤ Bc * ‖k‖ ^ 2) (hκ : ‖p‖ * Bc ≤ κ) (hκ1 : κ < 1)
    (hm : 0 < ‖ContinuousLinearMap.adjoint (S : E3 →L[ℝ] E3) p‖)
    (hρ : 2 * ‖ContinuousLinearMap.adjoint (S : E3 →L[ℝ] E3) p‖ *
      ‖(S.symm : E3 →L[ℝ] E3)‖ ^ 2 / (1 - κ) ≤ ρ)
    (hx₁ : x₁ = (ρ / ‖ContinuousLinearMap.adjoint (S : E3 →L[ℝ] E3) p‖) •
      ContinuousLinearMap.adjoint (S : E3 →L[ℝ] E3) p)
    (hy : Bc * ‖S (y - x₁)‖ ≤ (1 - κ) / 2) (hψ : ‖psi Γ S p x₁ y‖ ≤ ‖p‖) : ‖y‖ ≤ ρ := by
  set m := ContinuousLinearMap.adjoint (S : E3 →L[ℝ] E3) p
  set k := S (y - x₁)
  have hpk : 2 * inner ℝ p k ≤ -((1 - κ) / 2) * ‖k‖ ^ 2 := by
    refine inner_le_of_norm_le Γ hBc (hΓ k) hκ hy ?_
    have : psi Γ S p x₁ y = p + (k - (1 / 2 : ℝ) • Γ k k) := by
      simp only [psi, k]; abel
    rwa [← this]
  have h1κ : 0 < 1 - κ := by linarith
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
  have hyk : y = x₁ + S.symm k := by simp [k]
  have hx₁n : ‖x₁‖ = ρ := by
    rw [hx₁, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ hm.ne']
  have hinner : inner ℝ x₁ (S.symm k) = ρ / ‖m‖ * inner ℝ p k := by
    rw [hx₁, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
    simp
  have hsk : ‖S.symm k‖ ≤ ‖(S.symm : E3 →L[ℝ] E3)‖ * ‖k‖ :=
    (S.symm : E3 →L[ℝ] E3).le_opNorm k
  have hsk2 : ‖S.symm k‖ ^ 2 ≤ ‖(S.symm : E3 →L[ℝ] E3)‖ ^ 2 * ‖k‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hsk 2
  have hy2 : ‖y‖ ^ 2 = ρ ^ 2 + 2 * (ρ / ‖m‖ * inner ℝ p k) + ‖S.symm k‖ ^ 2 := by
    rw [hyk, norm_add_sq_real, hx₁n, hinner]
  have hcoef : ‖(S.symm : E3 →L[ℝ] E3)‖ ^ 2 ≤ ρ / ‖m‖ * ((1 - κ) / 2) := by
    rw [div_le_iff₀ h1κ] at hρ
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    nlinarith
  have hk2 : 0 ≤ ‖k‖ ^ 2 := sq_nonneg _
  have : ‖y‖ ^ 2 ≤ ρ ^ 2 := by
    have hρm : 0 ≤ ρ / ‖m‖ := by positivity
    have := mul_le_mul_of_nonneg_left hpk hρm
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hρ0 two_ne_zero).1 this

/-! ## Blending a metric into the Euclidean one -/

section Blend

variable (gp : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (θ : E3 → ℝ)

/-- The Euclidean form. -/
abbrev ip : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ

theorem ip_apply (a b : E3) : ip a b = inner ℝ a b := rfl

/-- `blend gp θ = I + θ (gp - I)`. -/
def blend (y : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ := ip + θ y • (gp y - ip)

theorem blend_apply (y a b : E3) :
    blend gp θ y a b = inner ℝ a b + θ y * (gp y a b - inner ℝ a b) := by
  simp [blend, ip_apply]

theorem blend_eq (y : E3) (h : θ y = 1) : blend gp θ y = gp y := by
  simp [blend, h]

theorem contDiff_blend {n : WithTop ℕ∞} (hgp : ContDiff ℝ n gp) (hθ : ContDiff ℝ n θ) :
    ContDiff ℝ n (blend gp θ) :=
  contDiff_const.add (hθ.smul (hgp.sub contDiff_const))

theorem hasFDerivAt_blend (hgp : Differentiable ℝ gp) (hθ : Differentiable ℝ θ) (y : E3) :
    HasFDerivAt (blend gp θ)
      (θ y • fderiv ℝ gp y + (fderiv ℝ θ y).smulRight (gp y - ip)) y := by
  have := ((hθ y).hasFDerivAt.smul ((hgp y).hasFDerivAt.sub_const (ip))).const_add
    (ip : E3 →L[ℝ] E3 →L[ℝ] ℝ)
  exact this

theorem norm_fderiv_blend_le (hgp : Differentiable ℝ gp) (hθ : Differentiable ℝ θ) (y : E3) :
    ‖fderiv ℝ (blend gp θ) y‖ ≤
      |θ y| * ‖fderiv ℝ gp y‖ + ‖fderiv ℝ θ y‖ * ‖gp y - ip‖ := by
  rw [(hasFDerivAt_blend gp θ hgp hθ y).fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply]

theorem blend_bounds (y w : E3) (h0 : 0 ≤ θ y) (h1 : θ y ≤ 1)
    (h : θ y ≠ 0 → ‖gp y - ip‖ ≤ 1 / 2) :
    1 / 2 * ‖w‖ ^ 2 ≤ blend gp θ y w w ∧ blend gp θ y w w ≤ 3 / 2 * ‖w‖ ^ 2 := by
  rw [blend_apply, real_inner_self_eq_norm_sq]
  rcases eq_or_ne (θ y) 0 with hz | hz
  · rw [hz]; constructor <;> nlinarith [sq_nonneg ‖w‖]
  have hd : |gp y w w - ‖w‖ ^ 2| ≤ 1 / 2 * ‖w‖ ^ 2 := by
    have : gp y w w - ‖w‖ ^ 2 = (gp y - ip) w w := by
      simp [ip_apply]
    rw [this]
    refine ((gp y - ip) w).le_opNorm w |>.trans ?_
    refine (mul_le_mul_of_nonneg_right ((gp y - ip).le_opNorm w) (norm_nonneg w)).trans ?_
    have := h hz
    nlinarith [norm_nonneg w, sq_nonneg ‖w‖, norm_nonneg (gp y - ip)]
  have := abs_le.1 hd
  constructor <;> nlinarith [sq_nonneg ‖w‖]

end Blend

/-! ## A cut-off at scale `δ` around `x₁` -/

section Bump

/-- A smooth bump, `1` on the ball of radius `1/2` and `0` off the ball of radius `1`. -/
def bump0 : ContDiffBump (0 : E3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The bump at scale `δ` around `x₁`. -/
def theta (δ : ℝ) (x₁ y : E3) : ℝ := bump0 (δ⁻¹ • (y - x₁))

variable {δ : ℝ} {x₁ : E3}

theorem contDiff_theta {n : ℕ∞} : ContDiff ℝ n (theta δ x₁) :=
  bump0.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul δ⁻¹)

theorem theta_nonneg (y : E3) : 0 ≤ theta δ x₁ y := bump0.nonneg

theorem theta_le_one (y : E3) : theta δ x₁ y ≤ 1 := bump0.le_one

theorem theta_eq_one (hδ : 0 < δ) {y : E3} (h : ‖y - x₁‖ ≤ δ / 2) : theta δ x₁ y = 1 := by
  refine bump0.one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ]
  change δ⁻¹ * ‖y - x₁‖ ≤ 1 / 2
  rw [inv_mul_le_iff₀ hδ]; linarith

theorem norm_lt_of_theta_ne (hδ : 0 < δ) {y : E3} (h : theta δ x₁ y ≠ 0) : ‖y - x₁‖ < δ := by
  have : δ⁻¹ • (y - x₁) ∈ Function.support bump0 := h
  rw [bump0.support_eq, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hδ] at this
  change δ⁻¹ * ‖y - x₁‖ < 1 at this
  rwa [inv_mul_lt_iff₀ hδ, mul_one] at this

theorem hasFDerivAt_theta (y : E3) :
    HasFDerivAt (theta δ x₁) ((fderiv ℝ bump0 (δ⁻¹ • (y - x₁))).comp
      (δ⁻¹ • ContinuousLinearMap.id ℝ E3)) y := by
  have h1 : HasFDerivAt (fun y : E3 => δ⁻¹ • (y - x₁)) (δ⁻¹ • ContinuousLinearMap.id ℝ E3) y :=
    ((hasFDerivAt_id y).sub_const x₁).const_smul δ⁻¹
  exact ((bump0.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp y h1

/-- `|∇θ| ≤ C/δ`, with `C` independent of `δ` and `x₁`. -/
theorem exists_norm_fderiv_theta_le : ∃ Cβ, 0 ≤ Cβ ∧ ∀ δ, 0 < δ → ∀ (x₁ y : E3),
    ‖fderiv ℝ (theta δ x₁) y‖ ≤ Cβ / δ := by
  obtain ⟨Cβ, hC⟩ := ((bump0.contDiff (n := 1)).continuous_fderiv one_ne_zero
    ).bounded_above_of_compact_support (HasCompactSupport.fderiv (𝕜 := ℝ) bump0.hasCompactSupport)
  refine ⟨Cβ, (norm_nonneg _).trans (hC 0), fun δ hδ x₁ y => ?_⟩
  rw [(hasFDerivAt_theta y).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have : ‖(δ⁻¹ • ContinuousLinearMap.id ℝ E3)‖ ≤ δ⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  calc _ ≤ Cβ * δ⁻¹ := mul_le_mul (hC _) this (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
    _ = Cβ / δ := by ring

theorem fderiv_theta_eq_zero (hδ : 0 < δ) {y : E3} (h : δ < ‖y - x₁‖) :
    fderiv ℝ (theta δ x₁) y = 0 := by
  rw [(hasFDerivAt_theta y).fderiv]
  have : fderiv ℝ bump0 (δ⁻¹ • (y - x₁)) = 0 := by
    by_contra hne
    have := support_fderiv_subset ℝ (f := bump0) hne
    rw [bump0.tsupport_eq, mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hδ] at this
    change δ⁻¹ * ‖y - x₁‖ ≤ 1 at this
    rw [inv_mul_le_iff₀ hδ, mul_one] at this
    linarith
  rw [this, ContinuousLinearMap.zero_comp]

end Bump

theorem small_radius {Bc s κ : ℝ} (hBc : 0 ≤ Bc) (hs : 0 ≤ s) (hκ : 0 < 1 - κ) :
    Bc * (s * ((1 - κ) / (2 * ((s + 1) * (Bc + 1))))) ≤ (1 - κ) / 2 := by
  have hd : 0 < 2 * ((s + 1) * (Bc + 1)) := by positivity
  rw [← mul_assoc, mul_div_assoc', div_le_div_iff₀ hd (by norm_num)]
  nlinarith [mul_nonneg hBc hs, mul_nonneg (mul_nonneg hBc hs) hκ.le]

theorem convex_const {ρ Cβ : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ Cβ) :
    3 / (2 * (1 / 2)) * ((Cβ + 1) * (1 / (24 * ρ * (Cβ + 1)))) * (4 * ρ) < 1 := by
  have : 3 / (2 * (1 / 2 : ℝ)) * ((Cβ + 1) * (1 / (24 * ρ * (Cβ + 1)))) * (4 * ρ) = 1 / 2 := by
    field_simp; ring
  rw [this]; norm_num

/-! ## `A5`, coordinates -/

/-- **`A5`, coordinates.** Every boundary point `p` of a sphere `S_r` that is convex for `G` has a
`CapChart` to a `GoodMetric`. -/
theorem a5_chart : A5ChartStatement := by
  intro G r₀ R r c₀ C M p hG hr₀ hr₀r hrR hp hc₀ hC hM hcol hconv
  have hpshell : p ∈ outerShell3D r₀ R := ⟨hp ▸ hr₀r.le, hp ▸ hrR⟩
  -- the frame
  obtain ⟨cG, hcGpos, hcG⟩ := hG.coercive p
  have hpos : ∀ w, w ≠ 0 → 0 < G p w w := fun w hw =>
    lt_of_lt_of_le (by have := norm_pos_iff.2 hw; positivity) (hcG w)
  obtain ⟨S, hS⟩ := exists_frame (G p) (hG.symm p) hpos
  -- the Christoffel form
  set D := fderiv ℝ G p with hDdef
  set Γ := chr D S with hΓdef
  set Bc := 3 * M / (2 * c₀) with hBcdef
  have hBc : 0 ≤ Bc := by positivity
  have hD' : ∀ u a b, |D u a b| ≤ M * ‖u‖ * ‖a‖ * ‖b‖ := fun u a b => by
    have := hcol.deriv_bd p hpshell a b u
    rw [metricDeriv_apply] at this
    calc |D u a b| ≤ M * ‖a‖ * ‖b‖ * ‖u‖ := this
      _ = M * ‖u‖ * ‖a‖ * ‖b‖ := by ring
  have hΓ : ∀ k, ‖Γ k k‖ ≤ Bc * ‖k‖ ^ 2 := norm_chr_le hS hc₀ hM
    (fun w => hcol.lower p hpshell w) hD'
  have hG1 : ContDiff ℝ 1 G := hG.smooth.of_le (by norm_num)
  have hΓs : ∀ u a, Γ u a = Γ a u :=
    chr_symm (fderiv_symm (hG1.differentiable one_ne_zero) hG.symm p)
  set κ := ‖p‖ * Bc with hκdef
  have hκ1 : κ < 1 := by
    have : κ ≤ 3 / (2 * c₀) * M * R := by
      rw [hκdef, hp, hBcdef]
      have : r * (3 * M / (2 * c₀)) = 3 / (2 * c₀) * M * r := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hrR (by positivity)
    linarith
  have h1κ : 0 < 1 - κ := by linarith
  -- the centre
  set m := ContinuousLinearMap.adjoint (S : E3 →L[ℝ] E3) p with hmdef
  have hm : 0 < ‖m‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    have : inner ℝ m (S.symm p) = ‖p‖ ^ 2 := by
      rw [hmdef, ContinuousLinearMap.adjoint_inner_left]; simp
    rw [h0, inner_zero_left, hp] at this
    nlinarith
  set ρ := 2 * ‖m‖ * (‖(S.symm : E3 →L[ℝ] E3)‖ ^ 2 + 1) / (1 - κ) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρle : 2 * ‖m‖ * ‖(S.symm : E3 →L[ℝ] E3)‖ ^ 2 / (1 - κ) ≤ ρ := by
    rw [hρdef]; gcongr; linarith
  set x₁ := (ρ / ‖m‖) • m with hx₁def
  have hx₁n : ‖x₁‖ = ρ := by
    rw [hx₁def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ hm.ne']
  -- the pulled-back metric
  set gq := gp Γ S p x₁ G with hgqdef
  have hgq3 : ContDiff ℝ 3 gq := contDiff_gp Γ S p x₁ G hG.smooth
  have hgq0 : gq x₁ = ip := by ext a b; exact gp_self Γ S p x₁ G hS a b
  have hdgq0 : fderiv ℝ gq x₁ = 0 := fderiv_gp_self hG1 hG.symm hS x₁
  have hgqsymm : ∀ y a b, gq y a b = gq y b a := fun y a b => by
    rw [gp_apply, gp_apply, hG.symm]
  -- the scales
  obtain ⟨Cβ, hCβ0, hCβ⟩ := exists_norm_fderiv_theta_le
  set ε := 1 / (24 * ρ * (Cβ + 1)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.continuousAt_iff.1
    ((hgq3.continuous_fderiv (by norm_num)).continuousAt (x := x₁)) ε hε
  set δ := min (δ₀ / 2) (1 / (2 * ε)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδδ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεδ : ε * δ ≤ 1 / 2 := by
    have := min_le_right (δ₀ / 2) (1 / (2 * ε))
    calc ε * δ ≤ ε * (1 / (2 * ε)) := mul_le_mul_of_nonneg_left this hε.le
      _ = 1 / 2 := by field_simp
  have hgqd : ∀ z ∈ closedBall x₁ δ, ‖fderiv ℝ gq z‖ ≤ ε := fun z hz => by
    have := hδ₀' (lt_of_le_of_lt (mem_closedBall.1 hz) hδδ₀)
    rw [dist_eq_norm, hdgq0, sub_zero] at this
    exact this.le
  have hgqI : ∀ z, ‖z - x₁‖ ≤ δ → ‖gq z - ip‖ ≤ ε * ‖z - x₁‖ := fun z hz => by
    rw [← hgq0]
    exact (convex_closedBall x₁ δ).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => (hgq3.differentiable (by norm_num)).differentiableAt) hgqd
      (mem_closedBall_self hδ.le) (mem_closedBall_iff_norm.2 hz)
  -- the metric
  set θ := theta δ x₁ with hθdef
  set g := blend gq θ with hgdef
  have hθ3 : ContDiff ℝ 3 θ := contDiff_theta
  have hg3 : ContDiff ℝ 3 g := contDiff_blend gq θ hgq3 hθ3
  have hgnear : ∀ y, ‖y - x₁‖ ≤ δ / 2 → g y = gq y := fun y hy =>
    blend_eq gq θ y (theta_eq_one hδ hy)
  have hgsymm : ∀ y a b, g y a b = g y b a := fun y a b => by
    rw [blend_apply, blend_apply, hgqsymm, real_inner_comm]
  have hgbd : ∀ y w, 1 / 2 * ‖w‖ ^ 2 ≤ g y w w ∧ g y w w ≤ 3 / 2 * ‖w‖ ^ 2 := fun y w =>
    blend_bounds gq θ y w (theta_nonneg y) (theta_le_one y) fun h => by
      have hy := norm_lt_of_theta_ne hδ h
      exact (hgqI y hy.le).trans ((mul_le_mul_of_nonneg_left hy.le hε.le).trans hεδ)
  set M' := (Cβ + 1) * ε with hM'def
  have hM'0 : 0 ≤ M' := by positivity
  have hdg : ∀ y, ‖fderiv ℝ g y‖ ≤ M' := fun y => by
    refine (norm_fderiv_blend_le gq θ (hgq3.differentiable (by norm_num))
      (hθ3.differentiable (by norm_num)) y).trans ?_
    rcases le_or_gt ‖y - x₁‖ δ with hy | hy
    · have h1 : |θ y| * ‖fderiv ℝ gq y‖ ≤ ε := by
        rw [abs_of_nonneg (theta_nonneg y)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (theta_le_one y)).trans
          (hgqd y (mem_closedBall_iff_norm.2 hy))
      have h2 : ‖fderiv ℝ θ y‖ * ‖gq y - ip‖ ≤ Cβ / δ * (ε * δ) :=
        mul_le_mul (hCβ δ hδ x₁ y) ((hgqI y hy).trans (mul_le_mul_of_nonneg_left hy hε.le))
          (norm_nonneg _) (by positivity)
      have h3 : Cβ / δ * (ε * δ) = Cβ * ε := by field_simp
      have h4 : M' = Cβ * ε + ε := by rw [hM'def]; ring
      linarith
    · have h0 : θ y = 0 := by
        by_contra hne; exact absurd (norm_lt_of_theta_ne hδ hne) (not_lt.2 hy.le)
      rw [h0, fderiv_theta_eq_zero hδ hy]
      simpa using hM'0
  have hdgb : ∀ y u v w : E3, |metricDeriv g y u v w| ≤ M' * ‖u‖ * ‖v‖ * ‖w‖ := by
    intro y u v w
    rw [metricDeriv_apply]
    calc |fderiv ℝ g y w u v| ≤ ‖fderiv ℝ g y w u‖ * ‖v‖ := by
          rw [← Real.norm_eq_abs]; exact (fderiv ℝ g y w u).le_opNorm v
      _ ≤ ‖fderiv ℝ g y w‖ * ‖u‖ * ‖v‖ := by
          gcongr; exact (fderiv ℝ g y w).le_opNorm u
      _ ≤ ‖fderiv ℝ g y‖ * ‖w‖ * ‖u‖ * ‖v‖ := by
          gcongr; exact (fderiv ℝ g y).le_opNorm w
      _ ≤ M' * ‖w‖ * ‖u‖ * ‖v‖ := by gcongr; exact hdg y
      _ = M' * ‖u‖ * ‖v‖ * ‖w‖ := by ring
  obtain ⟨K, hK0, hK⟩ := exists_derivLipschitz_metricDeriv_of_contDiff_three hg3 (2 * ρ)
  -- the chart
  have hψd : ∀ y, HasFDerivAt (psi Γ S p x₁) (dpsi Γ S x₁ y) y := hasFDerivAt_psi S p x₁ hΓs
  have hψinf : ContDiff ℝ ∞ (psi Γ S p x₁) := contDiff_psi Γ S p x₁
  have hψx₁ : HasFDerivAt (psi Γ S p x₁) ((S : E3 →L[ℝ] E3)) x₁ := by
    have := hψd x₁; rwa [dpsi_self] at this
  let Φ := (hψinf.contDiffAt (x := x₁)).toOpenPartialHomeomorph (psi Γ S p x₁) hψx₁
    (by simp)
  set r₂ := (1 - κ) / (2 * ((‖(S : E3 →L[ℝ] E3)‖ + 1) * (Bc + 1))) with hr₂def
  have hr₂ : 0 < r₂ := by positivity
  set r₁ := min (δ / 2) r₂ with hr₁def
  have hr₁ : 0 < r₁ := by positivity
  set U := ball x₁ r₁ ∩ dpsi Γ S x₁ ⁻¹' {T | T.IsInvertible} with hUdef
  have hU : IsOpen U := isOpen_ball.inter
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
      (contDiff_dpsi Γ S x₁ (n := 0)).continuous)
  let Φ' := Φ.restrOpen U hU
  have hΦ' : ∀ y, Φ' y = psi Γ S p x₁ y := fun y => rfl
  have hx₁src : x₁ ∈ Φ'.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    refine ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, mem_ball_self hr₁, ?_⟩
    change (dpsi Γ S x₁ x₁).IsInvertible
    rw [dpsi_self]; exact ⟨S, rfl⟩
  have hΦ'x₁ : Φ' x₁ = p := psi_self Γ S p x₁
  have hsrc : ∀ y ∈ Φ'.source, ‖y - x₁‖ < r₁ ∧ (dpsi Γ S x₁ y).IsInvertible := by
    intro y hy
    rw [OpenPartialHomeomorph.restrOpen_source] at hy
    exact ⟨mem_ball_iff_norm.1 hy.2.1, hy.2.2⟩
  have he_p : Φ'.symm p = x₁ := by rw [← hΦ'x₁]; exact Φ'.left_inv hx₁src
  refine ⟨Φ'.symm, g, ρ, 1 / 2, 3 / 2, M', K, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.symm_source, ← hΦ'x₁]; exact Φ'.map_source hx₁src
    · intro x hx
      rw [OpenPartialHomeomorph.symm_source] at hx
      obtain ⟨f₀', hf₀'⟩ := (hsrc _ (Φ'.map_target hx)).2
      refine (Φ'.contDiffAt_symm hx (f₀' := f₀') ?_ hψinf.contDiffAt).contDiffWithinAt
      rw [hf₀']; exact hψd _
    · rw [OpenPartialHomeomorph.symm_symm]; exact hψinf.contDiffOn
    · intro y hy a b
      rw [OpenPartialHomeomorph.symm_target] at hy
      rw [OpenPartialHomeomorph.symm_symm]
      have hfd : fderiv ℝ (Φ' : E3 → E3) y = dpsi Γ S x₁ y := (hψd y).fderiv
      rw [hfd, hgnear y ((hsrc y hy).1.le.trans (min_le_left _ _))]
      rfl
    · intro x hx hxr
      rw [OpenPartialHomeomorph.symm_source] at hx
      have hy := Φ'.map_target hx
      have hψy : psi Γ S p x₁ (Φ'.symm x) = x := Φ'.right_inv hx
      refine norm_le_of_psi Γ S hBc hΓ le_rfl hκ1 hm hρle hx₁def ?_ (by rw [hψy, hp]; exact hxr)
      have h1 := (hsrc _ hy).1
      have h2 : ‖S (Φ'.symm x - x₁)‖ ≤ ‖(S : E3 →L[ℝ] E3)‖ * r₂ :=
        ((S : E3 →L[ℝ] E3).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (h1.le.trans (min_le_right _ _)) (norm_nonneg _))
      have h3 : Bc * (‖(S : E3 →L[ℝ] E3)‖ * r₂) ≤ (1 - κ) / 2 :=
        small_radius hBc (norm_nonneg _) h1κ
      exact (mul_le_mul_of_nonneg_left h2 hBc).trans h3
  · rw [he_p]
    have hx₁near : g x₁ = gq x₁ := hgnear x₁ (by simp only [sub_self, norm_zero]; positivity)
    exact
      { smooth := hg3
        symm := hgsymm
        coercive := fun x => ⟨1 / 2, by norm_num, fun u =>
          (le_of_eq (by ring)).trans (hgbd x u).1⟩
        ρ_pos := hρ0
        norm_x₁ := hx₁n
        eq_euclid := fun u w => by rw [hx₁near, hgq0]; rfl
        deriv_eq_zero := by
          rw [← hdgq0]
          refine Filter.EventuallyEq.fderiv_eq ?_
          filter_upwards [Metric.ball_mem_nhds x₁ (half_pos hδ)] with y hy
          exact hgnear y (mem_ball_iff_norm.1 hy).le
        c₀_pos := by norm_num
        lower := fun x w => (hgbd x w).1
        C_pos := by norm_num
        M_nonneg := hM'0
        K_nonneg := hK0
        bounds :=
          { symm := fun x _ u w => hgsymm x u w
            cont := hg3.continuous.continuousOn
            deriv := fun x _ a b =>
              (hasFDerivAt_metric_apply (hg3.differentiable (by norm_num) x) a b).hasFDerivWithinAt
            lower := fun x _ w => (hgbd x w).1
            upper := fun x _ w => (hgbd x w).2
            deriv_bd := fun x _ u v w => hdgb x u v w }
        lipschitz := hK
        convex := convex_const hρ0 hCβ0 }

/-! ## `A5`, geodesics -/

section Geodesic

variable {G g : Form3D} {r ρ : ℝ} {p : E3} {e : OpenPartialHomeomorph E3 E3}

/-- The derivative of a metric that is the pull-back of `G` by `φ = e.symm` on the open target. -/
theorem metricDeriv_of_isometry (hG : SmoothMetric G) (hg : SmoothMetric g)
    (he : CapChart G r p e g ρ) {y : E3} (hy : y ∈ e.target) (a b u : E3) :
    metricDeriv g y a b u =
      fderiv ℝ G (e.symm y) (fderiv ℝ e.symm y u) (fderiv ℝ e.symm y a) (fderiv ℝ e.symm y b) +
      G (e.symm y) (fderiv ℝ (fderiv ℝ e.symm) y u a) (fderiv ℝ e.symm y b) +
      G (e.symm y) (fderiv ℝ e.symm y a) (fderiv ℝ (fderiv ℝ e.symm) y u b) := by
  have hφ : ContDiffAt ℝ ∞ e.symm y := (he.smooth_symm y hy).contDiffAt (e.open_target.mem_nhds hy)
  have hφd : HasFDerivAt e.symm (fderiv ℝ e.symm y) y :=
    (hφ.differentiableAt (by simp)).hasFDerivAt
  have hDφ : HasFDerivAt (fderiv ℝ e.symm) (fderiv ℝ (fderiv ℝ e.symm) y) y :=
    ((hφ.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hGd : HasFDerivAt G (fderiv ℝ G (e.symm y)) (e.symm y) :=
    ((hG.smooth.differentiable (by norm_num)) _).hasFDerivAt
  have h2 := ((hGd.comp y hφd).clm_apply (hDφ.clm_apply (hasFDerivAt_const a y))).clm_apply
    (hDφ.clm_apply (hasFDerivAt_const b y))
  have h1 := hasFDerivAt_metric_apply ((hg.smooth.differentiable (by norm_num)) y) a b
  have heq : (fun z => g z a b) =ᶠ[𝓝 y]
      fun z => G (e.symm z) (fderiv ℝ e.symm z a) (fderiv ℝ e.symm z b) := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact he.isometry z hz a b
  rw [(h1.congr_of_eventuallyEq heq.symm).unique h2]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero,
    zero_add]
  ring

/-- `fderiv e.symm y` is onto on the target. -/
theorem fderiv_symm_surjective (he : CapChart G r p e g ρ) {y : E3} (hy : y ∈ e.target)
    (W : E3) : ∃ w, fderiv ℝ e.symm y w = W := by
  have hx := e.map_target hy
  have hφ : ContDiffAt ℝ ∞ e.symm y := (he.smooth_symm y hy).contDiffAt (e.open_target.mem_nhds hy)
  have he' : ContDiffAt ℝ ∞ e (e.symm y) := (he.smooth _ hx).contDiffAt (e.open_source.mem_nhds hx)
  have hey : e (e.symm y) = y := e.right_inv hy
  have h1 : HasFDerivAt e.symm (fderiv ℝ e.symm y) (e (e.symm y)) := by
    rw [hey]; exact (hφ.differentiableAt (by simp)).hasFDerivAt
  have hc := h1.comp (e.symm y) ((he'.differentiableAt (by simp)).hasFDerivAt)
  have hid : (e.symm ∘ e) =ᶠ[𝓝 (e.symm y)] id := by
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    exact e.left_inv hz
  have := (hc.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id _)
  refine ⟨fderiv ℝ e (e.symm y) W, ?_⟩
  have h := congrArg (fun L : E3 →L[ℝ] E3 => L W) this
  simpa using h

/-- **`A5`, geodesics.** The inverse chart maps unit-speed geodesics of `g` to unit-speed
geodesics of `G`. -/
theorem a5_geodesic : A5GeodesicStatement := by
  intro G g r ρ p e hG hg he γ γ' γ'' a b _ hγ hin
  set φ : E3 → E3 := (e.symm : E3 → E3) with hφdef
  refine ⟨fun t => fderiv ℝ (fderiv ℝ φ) (γ t) (γ' t) (γ' t) + fderiv ℝ φ (γ t) (γ'' t), ?_⟩
  have hφ : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ φ (γ t) := fun t ht =>
    (he.smooth_symm _ (hin t ht)).contDiffAt (e.open_target.mem_nhds (hin t ht))
  have hφd : ∀ t ∈ Icc a b, HasFDerivAt φ (fderiv ℝ φ (γ t)) (γ t) := fun t ht =>
    ((hφ t ht).differentiableAt (by simp)).hasFDerivAt
  have hDφ : ∀ t ∈ Icc a b, HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (γ t)) (γ t) :=
    fun t ht => (((hφ t ht).fderiv_right (m := 1) (by simp)).differentiableAt
      one_ne_zero).hasFDerivAt
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht w => ?_, fun t ht => ?_⟩
  · exact (hφd t ht).comp_hasDerivWithinAt t (hγ.hasDeriv_γ t ht)
  · exact ((hDφ t ht).comp_hasDerivWithinAt t (hγ.hasDeriv_γ t ht)).clm_apply
      (hγ.hasDeriv_γ' t ht)
  · obtain ⟨w', rfl⟩ := fderiv_symm_surjective he (hin t ht) w
    have hode := hγ.ode t ht w'
    have hsym := (hφ t ht).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
    simp only [koszulForm] at hode ⊢
    rw [he.isometry _ (hin t ht), metricDeriv_of_isometry hG hg he (hin t ht),
      metricDeriv_of_isometry hG hg he (hin t ht)] at hode
    rw [metricDeriv_apply, metricDeriv_apply, map_add, add_apply]
    have h1 := hsym (γ' t) w'
    have h2 := hG.symm (φ (γ t)) (fderiv ℝ φ (γ t) (γ' t))
      (fderiv ℝ (fderiv ℝ φ) (γ t) w' (γ' t))
    rw [h1] at hode
    simp only [hφdef] at h1 h2 hode ⊢
    linarith
  · rw [← he.isometry _ (hin t ht)]; exact hγ.unit t ht

end Geodesic

end MathlibExt.Analysis.Scattering.ThinCapChart3D
