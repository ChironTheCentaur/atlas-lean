/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.ODE.FlowContDiffDependence
public import MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D

/-!
# `C²` dependence of the geodesic flow on launch data and time (BR-11a-1)

`BR-5` (`CurvedGrazingGeodesicExistencePicard3D`) writes the geodesic equation of a metric
`g : E3 → E3 →L E3 →L ℝ` as the first-order system for the geodesic field
`geodesicField g Dg (x, v) = (v, Γ(x, v))` (`TwoSidedGrazingFlowRegularity3D`), with the Christoffel
acceleration `Γ = christoffel g Dg` defined by Lax–Milgram from a metric derivative `Dg` that is a
separate argument. `BR-8c` (#1534) proves the flow is Lipschitz in its launch data. This file
proves it is `C²`, jointly in launch data and time, when `g` is `C³` and `Dg` is the derivative of
`g`:

* `metricDeriv g`: the metric derivative built from `fderiv ℝ g`, with
  `hasFDerivAt_metric_apply` (it is the derivative of `y ↦ g y a b`, as `BR-5` requires).
* `christoffel_metricDeriv_eq`: the closed form `Γ(x, v) = -(g x)⁻¹ (koszulLin g x v)` for
  coercive `g x`, with `koszulLin g x v = D g x v v - ½ D g x (·) v v`.
* `contDiffOn_christoffel`, `contDiffOn_geodesicField`: for `g` `C³` and coercive on an open `W`,
  the spray `(x, v) ↦ Γ(x, v)` and the geodesic field are `C²` on `W × E3` (the inverse is smooth
  by `contDiffAt_map_inverse`).
* `contDiffOn_geodesic_flow`: any family of geodesic phase curves `t ↦ (γ t, γ' t)` from launch
  data in an open `P`, defined on `(-T, T)` and staying in a set whose `δ`-balls lie in a compact
  subset of `W × E3`, depends `C²` on `((x₀, v₀), t)` on `P × (-T, T)`. This is the general flow
  theorem `FlowContDiffDependence.contDiffOn_two_flow_joint` applied to the geodesic field.

## Not in this file

* Symmetry of `g`: the theorems do not assume it. Only for symmetric `g` is `geodesicField` the
  geodesic equation of a Riemannian metric; for general coercive `g` it is just the spray built
  from the Koszul term.
* Existence of the geodesic family for a given `T` (the hypotheses take any family). For grazing
  data, existence is `BR-5`'s `exists_twoSided_grazing_geodesic_3D`.
* The local exponential-map diffeomorphism and its Jacobian (`BR-11a-2`, held).

## References

* P. Hartman, *Ordinary Differential Equations*, 2nd ed., SIAM 2002, Chapter V.
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser 1992, Chapter 3, §2–§3.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped NNReal
open MathlibExt.Analysis.ODE.FlowContDiffDependence
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D

namespace MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The metric derivative built from `fderiv ℝ g`: `metricDeriv g x a b u = (D g x u) a b`, the
derivative at `x` in direction `u` of `y ↦ g y a b`. -/
noncomputable def metricDeriv (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (x a b : E3) : E3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ b).comp
    ((ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) a).comp (fderiv ℝ g x))

lemma metricDeriv_apply (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (x a b u : E3) :
    metricDeriv g x a b u = fderiv ℝ g x u a b := rfl

/-- `metricDeriv g x a b` is the derivative of `y ↦ g y a b` at `x`. -/
lemma hasFDerivAt_metric_apply {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {x : E3}
    (hg : DifferentiableAt ℝ g x) (a b : E3) :
    HasFDerivAt (fun y => g y a b) (metricDeriv g x a b) x := by
  have h := (hg.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  convert h using 1
  ext u
  simp [metricDeriv_apply]

/-- The Koszul functional `w ↦ D g x v v w - ½ D g x w v v` as a continuous linear map. -/
noncomputable def koszulLin (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (x v : E3) : E3 →L[ℝ] ℝ :=
  fderiv ℝ g x v v - (1 / 2 : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ v).comp
    ((ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) v).comp (fderiv ℝ g x)))

lemma koszulLin_apply (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (x v w : E3) :
    koszulLin g x v w = koszulForm (metricDeriv g) x v w := by
  simp [koszulLin, koszulForm, metricDeriv_apply]

lemma koszulCLM_metricDeriv (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (x v : E3) :
    koszulCLM (metricDeriv g) x v = koszulLin g x v := by
  have hfun : koszulForm (metricDeriv g) x v = ⇑(koszulLin g x v) :=
    funext fun w => (koszulLin_apply g x v w).symm
  have hlin : IsLinearMap ℝ (koszulForm (metricDeriv g) x v) := by
    rw [hfun]; exact (koszulLin g x v).toLinearMap.isLinear
  ext w
  rw [koszulCLM_apply hlin, koszulLin_apply]

/-- A coercive bilinear form on `E3` is a continuous linear equivalence `E3 ≃L (E3 →L ℝ)`. -/
noncomputable def coerciveEquiv {B : E3 →L[ℝ] E3 →L[ℝ] ℝ} (hB : IsCoercive B) :
    E3 ≃L[ℝ] (E3 →L[ℝ] ℝ) :=
  ContinuousLinearEquiv.ofBijective B
    (by
      rw [LinearMap.ker_eq_bot']
      intro a ha
      obtain ⟨C, hC, h⟩ := hB
      have h1 := h a
      have : B a a = 0 := by
        have := congrArg (fun f : E3 →L[ℝ] ℝ => f a) ha; simpa using this
      rw [this] at h1
      have : ‖a‖ * ‖a‖ ≤ 0 := by nlinarith [norm_nonneg a]
      exact norm_eq_zero.1 (by nlinarith [norm_nonneg a]))
    (by
      rw [LinearMap.range_eq_top]
      intro ℓ
      exact ⟨solveLM B ℓ, by ext w; exact solveLM_spec hB ℓ w⟩)

lemma coe_coerciveEquiv {B : E3 →L[ℝ] E3 →L[ℝ] ℝ} (hB : IsCoercive B) :
    (coerciveEquiv hB : E3 →L[ℝ] (E3 →L[ℝ] ℝ)) = B :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _

/-- **Closed form of the Christoffel acceleration.** For coercive `g x`,
`Γ(x, v) = -(g x)⁻¹ (koszulLin g x v)`. -/
lemma christoffel_metricDeriv_eq {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {x : E3} (hx : IsCoercive (g x))
    (v : E3) :
    christoffel g (metricDeriv g) x v =
      -(ContinuousLinearMap.inverse (g x)) (koszulLin g x v) := by
  set e := coerciveEquiv hx
  have he : (e : E3 →L[ℝ] (E3 →L[ℝ] ℝ)) = g x := coe_coerciveEquiv hx
  rw [← he, ContinuousLinearMap.inverse_equiv]
  apply e.injective
  ext w
  have h1 := solveLM_spec hx (-koszulCLM (metricDeriv g) x v) w
  simp only [christoffel]
  rw [show (e : E3 → E3 →L[ℝ] ℝ) = ⇑(g x) from congrArg DFunLike.coe he]
  rw [h1, koszulCLM_metricDeriv]
  rw [← he]
  simp

set_option maxSynthPendingDepth 2 in
/-- **The Christoffel spray of a `C³` metric is `C²`.** If `g` is `C³` on an open `W` and every
`g x` (`x ∈ W`) is coercive, then `(x, v) ↦ Γ(x, v)` (with `Dg = metricDeriv g`) is `C²` on
`W × E3`. -/
theorem contDiffOn_christoffel {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} (hW : IsOpen W)
    (hg : ContDiffOn ℝ 3 g W) (hcoer : ∀ x ∈ W, IsCoercive (g x)) :
    ContDiffOn ℝ 2 (fun p : E3 × E3 => christoffel g (metricDeriv g) p.1 p.2) (W ×ˢ univ) := by
  have hD : ContDiffOn ℝ 2 (fderiv ℝ g) W := hg.fderiv_of_isOpen hW (m := 2) (by norm_num)
  have key : ContDiffOn ℝ 2
      (fun p : E3 × E3 => -(ContinuousLinearMap.inverse (g p.1)) (koszulLin g p.1 p.2))
      (W ×ˢ univ) := by
    intro p hp
    have hp1 : W ∈ 𝓝 p.1 := hW.mem_nhds hp.1
    refine ContDiffAt.contDiffWithinAt ?_
    have hgA : ContDiffAt ℝ 2 (fun p : E3 × E3 => g p.1) p :=
      ((hg.contDiffAt hp1).of_le (by norm_num)).comp p contDiffAt_fst
    have hinv0 := contDiffAt_map_inverse (𝕜 := ℝ) (n := 2) (coerciveEquiv (hcoer _ hp.1))
    rw [coe_coerciveEquiv] at hinv0
    have hinv : ContDiffAt ℝ 2 (fun p : E3 × E3 => ContinuousLinearMap.inverse (g p.1)) p := by
      have h := hinv0.comp p hgA
      exact h
    have hDA : ContDiffAt ℝ 2 (fun p : E3 × E3 => fderiv ℝ g p.1) p :=
      (hD.contDiffAt hp1).comp p contDiffAt_fst
    have hap1 : ContDiffAt ℝ 2 (fun p : E3 × E3 => ContinuousLinearMap.apply ℝ ℝ p.2) p :=
      (ContinuousLinearMap.apply ℝ ℝ : E3 →L[ℝ] (E3 →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp p
        contDiffAt_snd
    have hap2 : ContDiffAt ℝ 2
        (fun p : E3 × E3 => ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) p.2) p := by
      have h0 : ContDiff ℝ 2 (ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) :
          E3 → (E3 →L[ℝ] E3 →L[ℝ] ℝ) →L[ℝ] (E3 →L[ℝ] ℝ)) :=
        ContinuousLinearMap.contDiff _
      have h := h0.contDiffAt.comp p (contDiffAt_snd (n := 2) (p := p))
      exact h
    have hK : ContDiffAt ℝ 2 (fun p : E3 × E3 => koszulLin g p.1 p.2) p :=
      ((hDA.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).sub
        ((hap1.clm_comp (hap2.clm_comp hDA)).const_smul (1 / 2 : ℝ))
    exact (hinv.clm_apply hK).neg
  refine key.congr fun p hp => ?_
  exact christoffel_metricDeriv_eq (hcoer _ hp.1) p.2

/-- **The geodesic field of a `C³` metric is `C²`** on `W × E3`. -/
theorem contDiffOn_geodesicField {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} (hW : IsOpen W)
    (hg : ContDiffOn ℝ 3 g W) (hcoer : ∀ x ∈ W, IsCoercive (g x)) :
    ContDiffOn ℝ 2 (geodesicField g (metricDeriv g)) (W ×ˢ univ) :=
  contDiff_snd.contDiffOn.prodMk (contDiffOn_christoffel hW hg hcoer)

/-- **`C²` dependence of the geodesic flow on launch data and time.** Let `g` be `C³` and
coercive on an open `W`, and let `S` be a set of phase points whose `δ`-balls lie in a compact
`C ⊆ W × E3`. Let `φ (x₀, v₀)` be, for each launch datum in an open set `P`, a phase curve
`t ↦ (γ t, γ' t)` of the geodesic field on `(-T, T)` from `(x₀, v₀)` with values in `S`. Then
`((x₀, v₀), t) ↦ (γ t, γ' t)` is `C²` on `P × (-T, T)`. -/
theorem contDiffOn_geodesic_flow {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} (hW : IsOpen W)
    (hg : ContDiffOn ℝ 3 g W) (hcoer : ∀ x ∈ W, IsCoercive (g x)) {C S : Set (E3 × E3)}
    (hC : IsCompact C) (hCW : C ⊆ W ×ˢ univ) {δ : ℝ} (hδ : 0 < δ)
    (hSC : ∀ z ∈ S, closedBall z δ ⊆ C) {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}
    (hP : IsOpen P) {T : ℝ} (h0 : ∀ q ∈ P, φ q 0 = q)
    (hd : ∀ q ∈ P, ∀ s ∈ Ioo (-T) T,
      HasDerivAt (φ q) (geodesicField g (metricDeriv g) (φ q s)) s)
    (hS : ∀ q ∈ P, ∀ s ∈ Ioo (-T) T, φ q s ∈ S) :
    ContDiffOn ℝ 2 (fun z : (E3 × E3) × ℝ => φ z.1 z.2) (P ×ˢ Ioo (-T) T) :=
  contDiffOn_two_flow_joint (hW.prod isOpen_univ) (contDiffOn_geodesicField hW hg hcoer) hC hCW
    hδ hSC hP h0 hd hS

end MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
