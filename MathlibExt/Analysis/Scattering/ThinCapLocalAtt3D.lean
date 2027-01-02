/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapLocalWInjectivity3D
public import MathlibExt.Analysis.Scattering.ThinCapAttW3D

/-!
# Local injectivity of the attenuated X-ray transform at a boundary point (`BR-13n`)

A proof of `ThinCapLocalAttDefs3D.LocalAttStatement`: at a point `p` of the outer sphere
`|x| = R`, a continuous `f` whose attenuated integrals `∫ exp(-∫_t^b a) f` vanish over the shell
chords lying in `B̄(p, ε)` vanishes on the shell near `p`.

`ThinCapAttW3D.attW` gives a weight `W` of the whole shell (`N = 1`) that equals, on each shell
chord, the attenuation factor `exp(-∫_t^b a)` times a nonzero constant `κ` of the chord. So the
attenuated local data are, up to `κ`, the weighted local data of `LocalWStatement`, and
`ThinCapLocalWInjectivity3D.localW` applies (`localAtt_of_localW`).

This is a formalization of a known theorem (the attenuated case of Paternain, Salo, Uhlmann and
Zhou 2019, in the local form of Uhlmann and Vasy 2016), not new mathematics. The scope is that of
`ThinCapLocalAttDefs3D`: global collar bounds and convexity on the shell, a `C³` attenuation on
`ℝ³`, `f` continuous, no stability.

## Main results

* `localAtt_of_localW`: `LocalWStatement` and `AttWStatement` give `LocalAttStatement`.
* `localAtt : LocalAttStatement`.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, H. Zhou, *The geodesic X-ray transform with matrix weights*,
  Amer. J. Math. 141 (2019), 1707-1750.
* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83-120.
-/
@[expose] public section

open MeasureTheory Set Metric Real
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
open MathlibExt.Analysis.Scattering.ThinCapLocalAttDefs3D
open MathlibExt.Analysis.Scattering.ThinCapLocalWInjectivity3D
open MathlibExt.Analysis.Scattering.ThinCapAttW3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThinCapLocalAtt3D

/-- **Attenuated from weighted.** With the weight of `AttWStatement`, the attenuated local data of
`f` are the weighted local data of `f • e₀` up to the nonzero constant of each chord, so
`LocalWStatement` gives `LocalAttStatement`. -/
theorem localAtt_of_localW (hW : LocalWStatement) (hA : AttWStatement) : LocalAttStatement := by
  intro G r₀ R c₀ C M att p ε hG hr₀ hr₀R hc₀ hC hM hg hconv hatt hp hε f hfc hI
  obtain ⟨W, hWs, hWchord⟩ := hA G r₀ R c₀ C M att hG hr₀ hr₀R hc₀ hC hM hg hconv hatt
  set v : Vec 1 := EuclideanSpace.single 0 1 with hv
  obtain ⟨δ, hδ, hz⟩ := hW 1 G r₀ R c₀ C M W p ε hG hr₀ hr₀R hc₀ hC hM hg hconv hWs hp hε
    (fun z => f z • v) (hfc.smul continuousOn_const) fun ξ ξ' ξ'' a b hab hξ ha hb hB => by
      obtain ⟨κ, -, hκ⟩ := hWchord ξ ξ' ξ'' a b hab hξ ha hb
      have hcongr : EqOn (fun t => W (ξ t) (ξ' t) (f (ξ t) • v))
          (fun t => (κ * (rexp (-∫ s in t..b, att (ξ s)) * f (ξ t))) • v) (uIcc a b) := by
        intro t ht
        rw [uIcc_of_le hab.le] at ht
        simp only
        rw [hκ t ht, smul_smul, mul_assoc]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul_const,
        intervalIntegral.integral_const_mul, hI ξ ξ' ξ'' a b hab hξ ha hb hB, mul_zero,
        zero_smul]
  refine ⟨δ, hδ, fun z hz' => ?_⟩
  have hv0 : v ≠ 0 := by
    rw [hv]
    intro h0
    have := congrArg (fun x : Vec 1 => x 0) h0
    simp at this
  exact (smul_eq_zero.1 (hz z hz')).resolve_right hv0

/-- **Local injectivity of the attenuated X-ray transform at a point of the outer sphere.** Let `G`
be a `C³` metric with the collar bounds and convex spheres on the shell `r₀ ≤ |x| ≤ R`, `att` a
`C³` attenuation, `p` a point of `|x| = R` and `ε > 0`. A function continuous on the shell whose
attenuated integrals vanish over the shell chords in `B̄(p, ε)` vanishes on the shell near `p`. -/
theorem localAtt : LocalAttStatement := localAtt_of_localW localW attW

end MathlibExt.Analysis.Scattering.ThinCapLocalAtt3D
