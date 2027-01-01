/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.ODE.SmoothDependence
public import MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D

/-!
# `Cⁿ` and `C^∞` dependence of the geodesic flow on launch data and time (FLOW-CN)

`GeodesicFlowC2Dependence3D` (`BR-11a-1`) proves that the geodesic flow of a `C³` metric is `C²`
in launch data and time. That is the ceiling of `FlowContDiffDependence`. The nonlinear boundary
rigidity line (`BR-NL-2`) needs every order: a gauge diffeomorphism built from the flow of a
`C^{k+1}` metric is only `C^k`, so pulling a metric back by it loses a derivative per layer unless
the metrics are smooth and the flow is smooth.

This file lifts the `C²` statements to every order `n : ℕ∞` with `1 ≤ n` (so `n = ∞` included):

* `contDiffOn_christoffel_of_le`: for `g` `C^{n+1}` and coercive on an open `W`, the spray
  `(x, v) ↦ Γ(x, v)` (with `Dg = metricDeriv g`) is `Cⁿ` on `W × E3`.
* `contDiffOn_geodesicField_of_le`: the same for the geodesic field `(x, v) ↦ (v, Γ(x, v))`.
* `contDiffOn_geodesic_flow_of_le`: any family of geodesic phase curves from launch data in an
  open `P`, defined on an open interval `J ∋ 0` and with positions in `W`, depends `Cⁿ` on
  `((x₀, v₀), t)` on `P × J`.
* `contDiffOn_geodesic_flow_smooth`: the `C^∞` case, for a smooth metric.

The general ODE theorem is `ODE.contDiffOn_solutions` of `MathlibExt.Analysis.ODE.SmoothDependence`,
ported unchanged (byte-identical to its head `f28db23ff`) from the upstream ATLAS pull request
facebookresearch/atlas-lean#13811 (Charles Arnal, adapted there from a formalization by Tsutomu
Okano). Unlike `contDiffOn_geodesic_flow`, no
compact set and no uniform `δ`-ball condition is needed: positions in the open `W` suffice.

## Not in this file

* Existence of the family for a given interval (the hypotheses take any family).
* Symmetry of `g`, as in `GeodesicFlowC2Dependence3D`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Theorem D.5.
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser 1992, Chapter 3.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D

namespace MathlibExt.Analysis.Scattering.GeodesicFlowSmoothDependence3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

set_option maxSynthPendingDepth 2 in
/-- **The Christoffel spray of a `C^{n+1}` metric is `Cⁿ`.** If `g` is `C^{n+1}` on an open `W`
and every `g x` (`x ∈ W`) is coercive, then `(x, v) ↦ Γ(x, v)` (with `Dg = metricDeriv g`) is `Cⁿ`
on `W × E3`. -/
theorem contDiffOn_christoffel_of_le {n : ℕ∞} {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3}
    (hW : IsOpen W) (hg : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) g W)
    (hcoer : ∀ x ∈ W, IsCoercive (g x)) :
    ContDiffOn ℝ n (fun p : E3 × E3 => christoffel g (metricDeriv g) p.1 p.2) (W ×ˢ univ) := by
  have hD : ContDiffOn ℝ n (fderiv ℝ g) W := hg.fderiv_of_isOpen hW le_rfl
  have key : ContDiffOn ℝ n
      (fun p : E3 × E3 => -(ContinuousLinearMap.inverse (g p.1)) (koszulLin g p.1 p.2))
      (W ×ˢ univ) := by
    intro p hp
    have hp1 : W ∈ 𝓝 p.1 := hW.mem_nhds hp.1
    refine ContDiffAt.contDiffWithinAt ?_
    have hgA : ContDiffAt ℝ n (fun p : E3 × E3 => g p.1) p :=
      ((hg.contDiffAt hp1).of_le le_self_add).comp p contDiffAt_fst
    have hinv0 := contDiffAt_map_inverse (𝕜 := ℝ) (n := n) (coerciveEquiv (hcoer _ hp.1))
    rw [coe_coerciveEquiv] at hinv0
    have hinv : ContDiffAt ℝ n (fun p : E3 × E3 => ContinuousLinearMap.inverse (g p.1)) p := by
      have h := hinv0.comp p hgA
      exact h
    have hDA : ContDiffAt ℝ n (fun p : E3 × E3 => fderiv ℝ g p.1) p :=
      (hD.contDiffAt hp1).comp p contDiffAt_fst
    have hap1 : ContDiffAt ℝ n (fun p : E3 × E3 => ContinuousLinearMap.apply ℝ ℝ p.2) p :=
      (ContinuousLinearMap.apply ℝ ℝ : E3 →L[ℝ] (E3 →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp p
        contDiffAt_snd
    have hap2 : ContDiffAt ℝ n
        (fun p : E3 × E3 => ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) p.2) p := by
      have h0 : ContDiff ℝ n (ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) :
          E3 → (E3 →L[ℝ] E3 →L[ℝ] ℝ) →L[ℝ] (E3 →L[ℝ] ℝ)) :=
        ContinuousLinearMap.contDiff _
      exact h0.contDiffAt.comp p (contDiffAt_snd (n := n) (p := p))
    have hK : ContDiffAt ℝ n (fun p : E3 × E3 => koszulLin g p.1 p.2) p :=
      ((hDA.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).sub
        ((hap1.clm_comp (hap2.clm_comp hDA)).const_smul (1 / 2 : ℝ))
    exact (hinv.clm_apply hK).neg
  refine key.congr fun p hp => ?_
  exact christoffel_metricDeriv_eq (hcoer _ hp.1) p.2

/-- **The geodesic field of a `C^{n+1}` metric is `Cⁿ`** on `W × E3`. -/
theorem contDiffOn_geodesicField_of_le {n : ℕ∞} {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3}
    (hW : IsOpen W) (hg : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) g W)
    (hcoer : ∀ x ∈ W, IsCoercive (g x)) :
    ContDiffOn ℝ n (geodesicField g (metricDeriv g)) (W ×ˢ univ) :=
  contDiff_snd.contDiffOn.prodMk (contDiffOn_christoffel_of_le hW hg hcoer)

/-- **`Cⁿ` dependence of the geodesic flow on launch data and time.** Let `1 ≤ n` (`n = ∞`
allowed), let `g` be `C^{n+1}` and coercive on an open `W`, let `P` be an open set of launch data
and `J` an open interval containing `0`. Let `φ (x₀, v₀)` be, for each `(x₀, v₀) ∈ P`, a phase
curve `t ↦ (γ t, γ' t)` of the geodesic field on `J` from `(x₀, v₀)` whose positions stay in `W`.
Then `((x₀, v₀), t) ↦ (γ t, γ' t)` is `Cⁿ` on `P × J`. -/
theorem contDiffOn_geodesic_flow_of_le {n : ℕ∞} (hn : 1 ≤ n) {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ}
    {W : Set E3} (hW : IsOpen W) (hg : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) g W)
    (hcoer : ∀ x ∈ W, IsCoercive (g x)) {P : Set (E3 × E3)} (hP : IsOpen P) {J : Set ℝ}
    (hJ : IsOpen J) (hJc : J.OrdConnected) (hJ0 : (0 : ℝ) ∈ J)
    {φ : E3 × E3 → ℝ → E3 × E3} (h0 : ∀ q ∈ P, φ q 0 = q)
    (hd : ∀ q ∈ P, ∀ s ∈ J, HasDerivAt (φ q) (geodesicField g (metricDeriv g) (φ q s)) s)
    (hpos : ∀ q ∈ P, ∀ s ∈ J, (φ q s).1 ∈ W) :
    ContDiffOn ℝ n (fun z : (E3 × E3) × ℝ => φ z.1 z.2) (P ×ˢ J) := by
  have hθ : ContDiffOn ℝ n (fun p : ℝ × (E3 × E3) => φ p.2 p.1) (J ×ˢ P) :=
    ODE.contDiffOn_solutions (U := W ×ˢ univ) (t₀ := 0) hn (hW.prod isOpen_univ) hP hJ hJc
      (contDiffOn_geodesicField_of_le hW hg hcoer)
      (fun p hp => ⟨hpos p.2 hp.2 p.1 hp.1, mem_univ _⟩) h0
      (fun q hq s hs => (hd q hq s hs).hasDerivWithinAt) hJ0
  have hswap : ContDiffOn ℝ n (fun z : (E3 × E3) × ℝ => (z.2, z.1)) (P ×ˢ J) :=
    (contDiff_snd.prodMk contDiff_fst).contDiffOn
  exact hθ.comp hswap fun z hz => ⟨hz.2, hz.1⟩

/-- **`C^∞` dependence of the geodesic flow** for a smooth coercive metric. -/
theorem contDiffOn_geodesic_flow_smooth {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3}
    (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W) (hcoer : ∀ x ∈ W, IsCoercive (g x))
    {P : Set (E3 × E3)} (hP : IsOpen P) {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hJ0 : (0 : ℝ) ∈ J) {φ : E3 × E3 → ℝ → E3 × E3} (h0 : ∀ q ∈ P, φ q 0 = q)
    (hd : ∀ q ∈ P, ∀ s ∈ J, HasDerivAt (φ q) (geodesicField g (metricDeriv g) (φ q s)) s)
    (hpos : ∀ q ∈ P, ∀ s ∈ J, (φ q s).1 ∈ W) :
    ContDiffOn ℝ ∞ (fun z : (E3 × E3) × ℝ => φ z.1 z.2) (P ×ˢ J) :=
  contDiffOn_geodesic_flow_of_le (n := ⊤) le_top hW (hg.of_le (by simp)) hcoer hP hJ hJc hJ0 h0
    hd hpos

end MathlibExt.Analysis.Scattering.GeodesicFlowSmoothDependence3D
