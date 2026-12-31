/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ChordWindow3D

/-!
# The chart amplitudes along a chart geodesic (`BR-13c-V2`)

Along the chart geodesic `u ↦ exp_x(u L)` the chart chord maps of `V2` are those of the global
chord through `(e⁻¹ x, D(e⁻¹)(x) L)`. So the chart amplitudes are the entries of the normalized
weight, forward for `u > 0` and backward for `u < 0`, and the normalized launch weight applied
to the transform integrand is a sum of entries.

## Main results

* `chartAmp_fwd`, `chartAmp_bwd`: `chartAmp b i j (x, exp_x(± u L))` is the `ampEntry` of
  `normAmp` between times `exitT` and `exitT ∓ u`.
* `inner_clm_integral`: `⟪a, Λ ∫ H⟫ = ∑ᵢ aᵢ ∫ (Λ H)ᵢ`.
* `entry_eq_ampEntry`: `(c • P_v ∘ snd ∘ DΦ₂⁻¹) (DΦ₂ (0, P f))ᵢ = ∑ⱼ c · ampEntry i j · fⱼ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChordAmpMatch3D

variable {G g : Form3D} {DΦ₂ : Weight} {e : OpenPartialHomeomorph E3 E3}
  {φ : E3 × E3 → ℝ → E3 × E3} {ψ : E3 × E3 → E3} {exitT : E3 → E3 → ℝ}

/-- **The forward chart amplitude along the chart geodesic.** At `y = exp_x(u L)`, `u > 0`, the
chart chord maps give the launch `D(e⁻¹)(x) L`, the arrival `D(e⁻¹)(y) k'(u)` and the time `u`, so
the forward chart amplitude is the entry of the normalized weight between times `exitT` and
`exitT - u`. -/
theorem chartAmp_fwd {x L k'u : E3} {u Te : ℝ} (hu : 0 < u) (hL : g x L L = 1)
    (hx : x ∈ e.target) (hy : expMap g φ (x, u • L) ∈ e.target)
    (hψ : ψ (x, expMap g φ (x, u • L)) = u • L)
    (hflow : (φ (x, u • L) 1).2 = u • k'u)
    (hne : e.symm x ≠ e.symm (expMap g φ (x, u • L)))
    (hex : exitT (e.symm x) (fderiv ℝ e.symm x L) = Te) (i j : Fin 3) :
    chartAmp G DΦ₂ (chartChordMaps e g φ ψ exitT) e true i j (x, expMap g φ (x, u • L)) =
      ampEntry G (e.symm x) (fderiv ℝ e.symm x L) (e.symm (expMap g φ (x, u • L)))
        (fderiv ℝ e.symm (expMap g φ (x, u • L)) k'u)
        (normAmp DΦ₂ (e.symm x, fderiv ℝ e.symm x L) Te
          (e.symm (expMap g φ (x, u • L)), fderiv ℝ e.symm (expMap g φ (x, u • L)) k'u)
          (Te - u)) i j := by
  have hsq : √(g x (u • L) (u • L)) = u := by
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, hL]
    rw [show u * (u * 1) = u ^ 2 by ring, Real.sqrt_sq hu.le]
  simp only [chartAmp, vecAmp, hne, ite_false, chartChordMaps, e.right_inv hx, e.right_inv hy,
    hψ, hflow, hsq, inv_smul_smul₀ hu.ne', ite_true, one_smul, one_mul, hex]

/-- **The backward chart amplitude along the chart geodesic**, at `y = exp_x(-u L)`, `u > 0`:
the backward sheet launches `-vel = D(e⁻¹)(x) L`, so the entry is that of the normalized weight
between times `exitT` and `exitT + u`. -/
theorem chartAmp_bwd {x L k'u : E3} {u Te : ℝ} (hu : 0 < u) (hL : g x L L = 1)
    (hx : x ∈ e.target) (hy : expMap g φ (x, (-u) • L) ∈ e.target)
    (hψ : ψ (x, expMap g φ (x, (-u) • L)) = (-u) • L)
    (hflow : (φ (x, (-u) • L) 1).2 = (-u) • k'u)
    (hne : e.symm x ≠ e.symm (expMap g φ (x, (-u) • L)))
    (hex : exitT (e.symm x) (fderiv ℝ e.symm x L) = Te) (i j : Fin 3) :
    chartAmp G DΦ₂ (chartChordMaps e g φ ψ exitT) e false i j (x, expMap g φ (x, (-u) • L)) =
      ampEntry G (e.symm x) (fderiv ℝ e.symm x L) (e.symm (expMap g φ (x, (-u) • L)))
        (fderiv ℝ e.symm (expMap g φ (x, (-u) • L)) k'u)
        (normAmp DΦ₂ (e.symm x, fderiv ℝ e.symm x L) Te
          (e.symm (expMap g φ (x, (-u) • L)), fderiv ℝ e.symm (expMap g φ (x, (-u) • L)) k'u)
          (Te + u)) i j := by
  have hsq : √(g x ((-u) • L) ((-u) • L)) = u := by
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, hL]
    rw [show -u * (-u * 1) = u ^ 2 by ring, Real.sqrt_sq hu.le]
  have h1 : ∀ w : E3, (-1 : ℝ) • (u⁻¹ • ((-u) • w)) = w := fun w => by
    rw [smul_smul, smul_smul]
    rw [show -1 * u⁻¹ * -u = 1 by field_simp, one_smul]
  have h2 : ∀ (A : E3 →L[ℝ] E3) (w : E3), (-1 : ℝ) • A (u⁻¹ • ((-u) • w)) = A w := fun A w => by
    rw [← map_smul, h1]
  simp only [chartAmp, vecAmp, hne, ite_false, chartChordMaps, e.right_inv hx, e.right_inv hy,
    hψ, hflow, hsq, Bool.false_eq_true, h2, hex]
  congr 2
  ring

/-- An inner product against a linear image of an integral, in components. -/
lemma inner_clm_integral (Λ : (E3 × E3) →L[ℝ] E3) {H : ℝ → E3 × E3} {s : Set ℝ}
    (hH : IntegrableOn H s) (a : E3) :
    inner ℝ a (Λ (∫ u in s, H u)) = ∑ i : Fin 3, a i * ∫ u in s, Λ (H u) i := by
  have hΛ : IntegrableOn (fun u => Λ (H u)) s := Λ.integrable_comp hH
  rw [← Λ.integral_comp_comm hH, ← integral_inner hΛ]
  have hc : ∀ i : Fin 3, IntegrableOn (fun u => a i * Λ (H u) i) s := fun i =>
    ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).integrable_comp hΛ).const_mul (a i)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [integral_finsetSum _ (fun i _ => ?_)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    ring
  · refine (hc i).congr (Eventually.of_forall fun u => ?_)
    simp only
    ring

/-- `P_v` is linear in the vector it projects. -/
lemma projP_sum (G : Form3D) (z v f : E3) :
    projP G z v f = ∑ j : Fin 3, f j • projP G z v (EuclideanSpace.single j 1) := by
  have h : projP G z v = projPL G z v := funext fun u => (projPL_apply G z v u).symm
  rw [h]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr f]
  simp [map_sum, map_smul]

/-- **One entry of the normalized weight applied to the transform integrand** is `ampEntry`. -/
lemma entry_eq_ampEntry (DΦ₂ : Weight) (c : ℝ) (z v y' v' : E3) (Te s : ℝ) (f : E3) (i : Fin 3) :
    (c • ((projPL G z v).comp ((ContinuousLinearMap.snd ℝ E3 E3).comp (DΦ₂ (z, v) Te).inverse)))
        (DΦ₂ (y', v') s (0, projP G y' v' f)) i =
      ∑ j : Fin 3, c * ampEntry G z v y' v' (normAmp DΦ₂ (z, v) Te (y', v') s) i j * f j := by
  rw [projP_sum G y' v' f]
  have hsum : ((0 : E3), ∑ j : Fin 3, f j • projP G y' v' (EuclideanSpace.single j 1)) =
      ∑ j : Fin 3, f j • ((0 : E3), projP G y' v' (EuclideanSpace.single j 1)) := by
    rw [Prod.ext_iff]
    simp [Prod.fst_sum, Prod.snd_sum]
  rw [hsum]
  simp only [map_sum, map_smul, _root_.smul_apply, PiLp.smul_apply,
    WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ampEntry, normAmp, EuclideanSpace.inner_single_left, projPL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', map_one, one_mul]
  ring

end MathlibExt.Analysis.Scattering.ChordAmpMatch3D
