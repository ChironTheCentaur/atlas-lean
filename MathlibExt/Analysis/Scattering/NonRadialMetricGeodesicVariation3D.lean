/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Non-Radial 3D Riemannian Metric Geodesic Variation, Concavity Rigidity, and
Stefanov–Uhlmann Quadratic Pseudolinearization

This file develops the non-radial Riemannian geometry and variational machinery around arbitrary-
amplitude `C²` simple Herglotz radial metrics `g₀ = n(‖x‖)² |dx|²` on `B_R ⊂ ℝ³`, advancing the
nonlinear non-radial 3D boundary rigidity program (Barrier Track B / `B2a`):

1. **Non-radial Riemannian arc-length, boundary distance, and exact `C¹` boundary-fixing
   diffeomorphism invariance** (`riemLen`, `riemBdryDist`, `pullbackMetric`,
   `riemBdryDist_diffeo_invariant`): establishes gauge invariance of boundary distances under all
   `C¹` diffeomorphisms of `closedBall 0 R` fixing `Metric.sphere 0 R`.
2. **Exact non-perturbative global concavity and quadratic remainder bounds**
   (`sqrt_add_le_linear`, `sqrt_add_sub_linear_eq`, `riemLen_add_le_radialLen_add_half_xray`,
   `riemBdryDist_add_le_concavity`, `riemLen_add_ge_radialLen_add_half_xray_sub_quad`):
   for every positive-semidefinite non-radial perturbation `g₁ = g₀ + h` (with NO smallness
   restriction on `h` for the upper bound!),
   `L_{g₀}(c) + (1/2) I₂(h)(c) - (M_h² / (2 c_n⁴)) L_{g₀}(c) ≤`
   `L_{g₀ + h}(c) ≤ L_{g₀}(c) + (1/2) I₂(h)(c)`.
3. **Unconditional 3D non-radial nonlinear deformation boundary rigidity from true `S²_R × S²_R`
   boundary distances** (`curved_herglotz_sym2Tensor_bdry_xray_rigidity_3D`,
   `nonradial_nonlinear_deformation_boundary_rigidity_3D`,
   `quadIndex_nonradial_deformation_rigidity_3D_example`):
   for any arbitrary-amplitude `C²` simple Herglotz metric `g₀` on `B_R ⊂ ℝ³`, any `C²` symmetric
   2-tensor `h`, and any non-radial metric family `g_ε = g₀ + ε h + r_ε` (`‖r_ε‖_{C⁰} = o(|ε|)`)
   satisfying `d_{g_ε}(x, y) ≥ d_{g₀}(x, y) - o(|ε|)` for all `x, y ∈ S²_R`, necessarily
   `h = L_v g₀` on `closedBall 0 R \ {0}` with `v|_{S²_R} = 0` — unconditionally, with zero
   geodesic-convergence or non-conjugacy hypothesis!
4. **Non-radial geodesic ODE, Koszul formula, exact first variation (Gauss lemma), constant speed,
   coordinate-free Christoffel perturbation bound, and Mathlib Grönwall `C¹` trajectory stability**
   (`koszulForm`, `IsNonRadialGeodesic`, `IsNonRadialGeodesic.speed_const`,
   `nonradial_geodesic_first_variation_energy`, `christoffel_sub_norm_le`,
   `nonradial_geodesic_gronwall_stability`).
5. **Two-sided Stefanov–Uhlmann quadratic pseudolinearization estimate, `#1500` (`D16g`)
   outer-shell stability fusion theorem, and local nonlinear contraction closure**
   (`sym2TensorXRayIntegral_sub_le`, `stefanov_uhlmann_pseudolinearization_bound_3D`,
   `local_nonradial_nonlinear_stability_fusion_3D`,
   `stefanov_uhlmann_nonlinear_contraction_rigidity_3D`).

## References

* V. A. Sharafutdinov, *Integral Geometry of Tensor Fields*, Inverse and Ill-Posed Problems
  Series, VSP, Utrecht, 1994.
* G. P. Paternain, M. Salo, G. Uhlmann, *Tensor tomography on surfaces*, Invent. Math. 193
  (2013), 229–247.
* P. Stefanov, G. Uhlmann, *Rigidity for metrics with the same lengths of geodesics*,
  Math. Res. Lett. 5 (1998), 83–96.
* P. Stefanov, G. Uhlmann, *Boundary rigidity and stability for generic simple metrics*,
  J. Amer. Math. Soc. 18 (2005), 975–1003.
-/

open Set MeasureTheory Real Filter Topology
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
open MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
open MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D

namespace MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D

set_option autoImplicit false

@[expose] public section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## Section 1: Non-Radial Riemannian Length, Boundary Distance, and Diffeomorphism Invariance -/

omit [CompleteSpace V] in
/-- The conformal radial Riemannian metric tensor `g₀(x)(u, w) = n(‖x‖)² ⟨u, w⟩`. -/
noncomputable def conformalMetric (n : ℝ → ℝ) (x : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  (n ‖x‖ ^ 2) • innerSL ℝ (E := V)

omit [CompleteSpace V] in
theorem conformalMetric_apply (n : ℝ → ℝ) (x u w : V) :
    conformalMetric n x u w = n ‖x‖ ^ 2 * inner ℝ u w := by
  simp only [conformalMetric, smul_apply, smul_eq_mul]
  rw [innerSL_apply_apply]

omit [CompleteSpace V] in
theorem conformalMetric_self (n : ℝ → ℝ) (x v : V) :
    conformalMetric n x v v = n ‖x‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [conformalMetric_apply, real_inner_self_eq_norm_sq]

omit [CompleteSpace V] in
/-- Riemannian arc-length of a `C¹` curve `(γ, γ')` on `[0, 1]` with respect to a general
(non-radial) metric tensor field `g : V → V →L[ℝ] V →L[ℝ] ℝ`. -/
noncomputable def riemLen (g : V → V →L[ℝ] V →L[ℝ] ℝ) (γ γ' : ℝ → V) : ℝ :=
  ∫ t in (0 : ℝ)..1, √(g (γ t) (γ' t) (γ' t))

omit [CompleteSpace V] in
/-- Riemannian boundary distance between `x` and `y` in the closed ball `B_R` for a general
(non-radial) metric tensor field `g`. -/
noncomputable def riemBdryDist (g : V → V →L[ℝ] V →L[ℝ] ℝ) (R : ℝ) (x y : V) : ℝ :=
  sInf {L : ℝ | ∃ c : AdmissibleRadialCurve R x y, riemLen g c.γ c.γ' = L}

/-- A continuous symmetric uniformly positive-definite Riemannian metric tensor on
`Metric.closedBall 0 R`. -/
structure IsSymPosDefMetricOnBall
    (g : V → V →L[ℝ] V →L[ℝ] ℝ) (c₀ C₀ R : ℝ) : Prop where
  c₀_pos : 0 < c₀
  symm : ∀ x ∈ Metric.closedBall (0 : V) R, ∀ u w : V, g x u w = g x w u
  cont : ContinuousOn g (Metric.closedBall 0 R)
  lower : ∀ x ∈ Metric.closedBall (0 : V) R, ∀ v : V, c₀ * ‖v‖ ^ 2 ≤ g x v v
  upper : ∀ x ∈ Metric.closedBall (0 : V) R, ∀ v : V, g x v v ≤ C₀ * ‖v‖ ^ 2

omit [CompleteSpace V] in
theorem riemLen_nonneg (g : V → V →L[ℝ] V →L[ℝ] ℝ) (γ γ' : ℝ → V) :
    0 ≤ riemLen g γ γ' :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _

omit [CompleteSpace V] in
theorem riemBdryDist_le (g : V → V →L[ℝ] V →L[ℝ] ℝ) {R : ℝ} {x y : V}
    (c : AdmissibleRadialCurve R x y) :
    riemBdryDist g R x y ≤ riemLen g c.γ c.γ' :=
  csInf_le ⟨0, by rintro _ ⟨c', rfl⟩; exact riemLen_nonneg g c'.γ c'.γ'⟩ ⟨c, rfl⟩

omit [CompleteSpace V] in
theorem le_riemBdryDist (g : V → V →L[ℝ] V →L[ℝ] ℝ) {R L : ℝ} {x y : V}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (hle : ∀ c : AdmissibleRadialCurve R x y, L ≤ riemLen g c.γ c.γ') :
    L ≤ riemBdryDist g R x y :=
  le_csInf ⟨_, segmentAdmissible hx hy, rfl⟩ (by rintro _ ⟨c, rfl⟩; exact hle c)

omit [CompleteSpace V] in
theorem riemBdryDist_nonneg (g : V → V →L[ℝ] V →L[ℝ] ℝ) {R : ℝ} {x y : V}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    0 ≤ riemBdryDist g R x y :=
  le_riemBdryDist g hx hy fun c => riemLen_nonneg g c.γ c.γ'

omit [CompleteSpace V] in
theorem riemLen_conformalMetric {n : ℝ → ℝ} {R : ℝ} {x y : V}
    (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r) (c : AdmissibleRadialCurve R x y) :
    riemLen (conformalMetric n) c.γ c.γ' = radialLen n c.γ c.γ' := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
  have hn0 : 0 ≤ n ‖c.γ t‖ := hnn ‖c.γ t‖ ⟨norm_nonneg _, c.in_ball t ht'⟩
  rw [conformalMetric_self, ← mul_pow, Real.sqrt_sq (mul_nonneg hn0 (norm_nonneg _))]

omit [CompleteSpace V] in
theorem riemBdryDist_conformalMetric {n : ℝ → ℝ} {R : ℝ} {x y : V}
    (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r) :
    riemBdryDist (conformalMetric n) R x y = radialBdryDist n R x y := by
  simp only [riemBdryDist, radialBdryDist]
  congr 1
  ext L
  constructor <;> rintro ⟨c, rfl⟩
  · exact ⟨c, (riemLen_conformalMetric hnn c).symm⟩
  · exact ⟨c, riemLen_conformalMetric hnn c⟩

omit [CompleteSpace V] in
/-- Pullback `(ψ* g)(x)(u, w) = g(ψ x)(Dψ x u, Dψ x w)` of a Riemannian metric tensor `g`
under a `C¹` map `ψ` with Fréchet derivative `Dψ`. -/
noncomputable def pullbackMetric (ψ : V → V) (Dψ : V → V →L[ℝ] V)
    (g : V → V →L[ℝ] V →L[ℝ] ℝ) (x : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ V V ℝ).flip (Dψ x)).comp ((g (ψ x)).comp (Dψ x))

omit [CompleteSpace V] in
theorem pullbackMetric_apply (ψ : V → V) (Dψ : V → V →L[ℝ] V)
    (g : V → V →L[ℝ] V →L[ℝ] ℝ) (x u w : V) :
    pullbackMetric ψ Dψ g x u w = g (ψ x) (Dψ x u) (Dψ x w) := by
  simp [pullbackMetric]

omit [CompleteSpace V] in
/-- Pushforward of an admissible `C¹` curve `c` in `closedBall 0 R` under a `C¹` self-map `ψ`. -/
def pushforwardCurve {R : ℝ} {x y : V}
    (ψ : V → V) (Dψ : V → V →L[ℝ] V)
    (hmaps : ∀ z ∈ Metric.closedBall (0 : V) R, ψ z ∈ Metric.closedBall (0 : V) R)
    (hψ_d : ∀ z ∈ Metric.closedBall (0 : V) R,
      HasFDerivWithinAt ψ (Dψ z) (Metric.closedBall 0 R) z)
    (hDψ_c : ContinuousOn Dψ (Metric.closedBall 0 R))
    (c : AdmissibleRadialCurve R x y) :
    AdmissibleRadialCurve R (ψ x) (ψ y) where
  γ := ψ ∘ c.γ
  γ' t := Dψ (c.γ t) (c.γ' t)
  hasDeriv t ht := by
    have hzt : c.γ t ∈ Metric.closedBall (0 : V) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using c.in_ball t ht
    exact (hψ_d (c.γ t) hzt).comp_hasDerivWithinAt t (c.hasDeriv t ht) fun s hs => by
      simpa [Metric.mem_closedBall, dist_zero_right] using c.in_ball s hs
  cont_deriv := by
    have hγ_c : ContinuousOn c.γ (Icc 0 1) :=
      fun t ht => (c.hasDeriv t ht).continuousWithinAt
    have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) :=
      fun t ht => by simpa [Metric.mem_closedBall, dist_zero_right] using c.in_ball t ht
    exact (hDψ_c.comp hγ_c hγ_maps).clm_apply c.cont_deriv
  in_ball t ht := by
    have hzt : c.γ t ∈ Metric.closedBall (0 : V) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using c.in_ball t ht
    simpa [Metric.mem_closedBall, dist_zero_right] using hmaps (c.γ t) hzt
  start_eq := by simp [c.start_eq]
  end_eq := by simp [c.end_eq]

omit [CompleteSpace V] in
theorem riemLen_pushforward {R : ℝ} {x y : V}
    (ψ : V → V) (Dψ : V → V →L[ℝ] V) (g : V → V →L[ℝ] V →L[ℝ] ℝ)
    (hmaps : ∀ z ∈ Metric.closedBall (0 : V) R, ψ z ∈ Metric.closedBall (0 : V) R)
    (hψ_d : ∀ z ∈ Metric.closedBall (0 : V) R,
      HasFDerivWithinAt ψ (Dψ z) (Metric.closedBall 0 R) z)
    (hDψ_c : ContinuousOn Dψ (Metric.closedBall 0 R))
    (c : AdmissibleRadialCurve R x y) :
    riemLen g (pushforwardCurve ψ Dψ hmaps hψ_d hDψ_c c).γ
      (pushforwardCurve ψ Dψ hmaps hψ_d hDψ_c c).γ' =
    riemLen (pullbackMetric ψ Dψ g) c.γ c.γ' := by
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp [pushforwardCurve, pullbackMetric_apply]

omit [CompleteSpace V] in
/-- **Exact `C¹` Boundary-Fixing Diffeomorphism Gauge Invariance of Non-Radial Boundary Distances:**
If `ψ` is a `C¹` diffeomorphism of `Metric.closedBall 0 R` fixing `Metric.sphere 0 R` pointwise,
then the pullback metric `ψ* g` has identically the same boundary distance function as `g` for
every pair `x, y ∈ Metric.sphere 0 R`. -/
theorem riemBdryDist_diffeo_invariant {R : ℝ}
    (ψ ψInv : V → V) (Dψ DψInv : V → V →L[ℝ] V)
    (g : V → V →L[ℝ] V →L[ℝ] ℝ)
    (hmaps : ∀ z ∈ Metric.closedBall (0 : V) R, ψ z ∈ Metric.closedBall (0 : V) R)
    (hmapsInv : ∀ z ∈ Metric.closedBall (0 : V) R, ψInv z ∈ Metric.closedBall (0 : V) R)
    (hψ_d : ∀ z ∈ Metric.closedBall (0 : V) R,
      HasFDerivWithinAt ψ (Dψ z) (Metric.closedBall 0 R) z)
    (hψInv_d : ∀ z ∈ Metric.closedBall (0 : V) R,
      HasFDerivWithinAt ψInv (DψInv z) (Metric.closedBall 0 R) z)
    (hDψ_c : ContinuousOn Dψ (Metric.closedBall 0 R))
    (hDψInv_c : ContinuousOn DψInv (Metric.closedBall 0 R))
    (hcomp : ∀ z ∈ Metric.closedBall (0 : V) R, ψ (ψInv z) = z)
    (hDcomp : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ v : V,
      Dψ (ψInv z) (DψInv z v) = v)
    (hbdry : ∀ z ∈ Metric.sphere (0 : V) R, ψ z = z)
    (hbdryInv : ∀ z ∈ Metric.sphere (0 : V) R, ψInv z = z)
    {x y : V} (hx : x ∈ Metric.sphere (0 : V) R) (hy : y ∈ Metric.sphere (0 : V) R) :
    riemBdryDist (pullbackMetric ψ Dψ g) R x y = riemBdryDist g R x y := by
  have hxR : ‖x‖ ≤ R := (by simpa [Metric.mem_sphere, dist_zero_right] using hx : ‖x‖ = R).le
  have hyR : ‖y‖ ≤ R := (by simpa [Metric.mem_sphere, dist_zero_right] using hy : ‖y‖ = R).le
  apply le_antisymm
  · refine le_riemBdryDist g hxR hyR fun c => ?_
    let c'₀ := pushforwardCurve ψInv DψInv hmapsInv hψInv_d hDψInv_c c
    let c' : AdmissibleRadialCurve R x y :=
      { γ := c'₀.γ
        γ' := c'₀.γ'
        hasDeriv := c'₀.hasDeriv
        cont_deriv := c'₀.cont_deriv
        in_ball := c'₀.in_ball
        start_eq := by rw [c'₀.start_eq, hbdryInv x hx]
        end_eq := by rw [c'₀.end_eq, hbdryInv y hy] }
    have hlen : riemLen (pullbackMetric ψ Dψ g) c'.γ c'.γ' = riemLen g c.γ c.γ' := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
      have hzt : c.γ t ∈ Metric.closedBall (0 : V) R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using c.in_ball t ht'
      simp only [c', c'₀, pushforwardCurve, Function.comp_apply, pullbackMetric_apply,
        hcomp _ hzt, hDcomp _ hzt]
    rw [← hlen]
    exact riemBdryDist_le _ c'
  · refine le_riemBdryDist (pullbackMetric ψ Dψ g) hxR hyR fun c => ?_
    let c'₀ := pushforwardCurve ψ Dψ hmaps hψ_d hDψ_c c
    let c' : AdmissibleRadialCurve R x y :=
      { γ := c'₀.γ
        γ' := c'₀.γ'
        hasDeriv := c'₀.hasDeriv
        cont_deriv := c'₀.cont_deriv
        in_ball := c'₀.in_ball
        start_eq := by rw [c'₀.start_eq, hbdry x hx]
        end_eq := by rw [c'₀.end_eq, hbdry y hy] }
    have hlen : riemLen g c'.γ c'.γ' = riemLen (pullbackMetric ψ Dψ g) c.γ c.γ' :=
      riemLen_pushforward ψ Dψ g hmaps hψ_d hDψ_c c
    rw [← hlen]
    exact riemBdryDist_le g c'

/-! ## Section 2: Exact Non-Perturbative Global Concavity & Quadratic Remainder Bounds -/

/-- Exact algebraic concavity of `√`: for all `a > 0` and `a + b ≥ 0`,
`√(a + b) ≤ √a + b / (2 √a)`. Zero smallness assumption on `b`! -/
theorem sqrt_add_le_linear {a b : ℝ} (ha : 0 < a) (hab : 0 ≤ a + b) :
    √(a + b) ≤ √a + b / (2 * √a) := by
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have h2 : 0 < 2 * √a := by positivity
  rw [← sub_le_iff_le_add', le_div_iff₀ h2]
  have hsq : 0 ≤ (√(a + b) - √a) ^ 2 := sq_nonneg _
  have h1 : √(a + b) ^ 2 = a + b := Real.sq_sqrt hab
  have h2' : √a ^ 2 = a := Real.sq_sqrt ha.le
  nlinarith

/-- Exact algebraic quadratic deficit identity for `√(a + b)`:
`√a + b / (2 √a) - √(a + b) = b² / (2 √a (√(a + b) + √a)²)`. -/
theorem sqrt_add_sub_linear_eq {a b : ℝ} (ha : 0 < a) (hab : 0 ≤ a + b) :
    √a + b / (2 * √a) - √(a + b) =
      b ^ 2 / (2 * √a * (√(a + b) + √a) ^ 2) := by
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hsum : 0 < √(a + b) + √a := by linarith [Real.sqrt_nonneg (a + b)]
  have h1 : √(a + b) ^ 2 = a + b := Real.sq_sqrt hab
  have h2 : √a ^ 2 = a := Real.sq_sqrt ha.le
  have hdiff : (√(a + b) - √a) * (√(a + b) + √a) = b := by nlinarith
  field_simp [hsa.ne', hsum.ne']
  nlinarith [hdiff, sq_nonneg (√(a + b) - √a)]

/-- Exact global quadratic lower bound for `√(a + b)` (requires only `a > 0` and `a + b ≥ 0`,
no smallness constant!): `√a + b / (2 √a) - b² / (2 a √a) ≤ √(a + b)`. -/
theorem sqrt_add_ge_linear_sub_quad {a b : ℝ} (ha : 0 < a) (hab : 0 ≤ a + b) :
    √a + b / (2 * √a) - b ^ 2 / (2 * a * √a) ≤ √(a + b) := by
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hdef := sqrt_add_sub_linear_eq ha hab
  have hden : a ≤ (√(a + b) + √a) ^ 2 := by
    have h1 : √a ≤ √(a + b) + √a := by linarith [Real.sqrt_nonneg (a + b)]
    calc a = √a ^ 2 := (Real.sq_sqrt ha.le).symm
      _ ≤ (√(a + b) + √a) ^ 2 := pow_le_pow_left₀ hsa.le h1 2
  have hle : b ^ 2 / (2 * √a * (√(a + b) + √a) ^ 2) ≤ b ^ 2 / (2 * a * √a) := by
    have hden' : 2 * a * √a ≤ 2 * √a * (√(a + b) + √a) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (sq_nonneg b) (by positivity) hden'
  linarith

omit [CompleteSpace V] in
private lemma continuousOn_bilin_add {s : Set V} {f g : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => f x + g x) s := by
  have : ContinuousAdd (V →L[ℝ] V →L[ℝ] ℝ) :=
    (inferInstance : IsTopologicalAddGroup (V →L[ℝ] V →L[ℝ] ℝ)).toContinuousAdd
  exact hf.add hg

omit [CompleteSpace V] in
private lemma continuousOn_bilin_sub {s : Set V} {f g : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => f x - g x) s := by
  have : ContinuousNeg (V →L[ℝ] V →L[ℝ] ℝ) :=
    (inferInstance : IsTopologicalAddGroup (V →L[ℝ] V →L[ℝ] ℝ)).toContinuousNeg
  refine (continuousOn_bilin_add hf hg.neg).congr fun x _ => ?_
  ext u w
  simp [sub_eq_add_neg]

omit [CompleteSpace V] in
private lemma exists_bilin_bound_on_Icc {f : ℝ → V →L[ℝ] V →L[ℝ] ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ M := by
  let : SeminormedAddCommGroup (V →L[ℝ] ℝ) := ContinuousLinearMap.toSeminormedAddCommGroup
  let : NormedSpace ℝ (V →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let : SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  have hbd : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨M, hM⟩ := hbd
  exact ⟨max M 0, le_max_right _ _, fun t ht => (hM t ht).trans (le_max_left _ _)⟩

omit [CompleteSpace V] in
/-- Every continuous 2-tensor `h` has an `IntervalIntegrable` X-ray integrand along EVERY
admissible curve `c` (even if `c.γ'` vanishes at some points!), because `‖h(x)(v, v)‖ ≤ ‖h(x)‖ ‖v‖²`
cancels the denominator `‖v‖`. -/
theorem sym2TensorXRayIntegrand_intervalIntegrable {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {h : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hh_c : ContinuousOn h (Metric.closedBall 0 R))
    (c : AdmissibleRadialCurve R x y) :
    IntervalIntegrable
      (fun t => h (c.γ t) (c.γ' t) (c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖)) volume 0 1 := by
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) :=
    fun t ht => by simpa [Metric.mem_closedBall, dist_zero_right] using c.in_ball t ht
  have hn_maps : MapsTo (fun t => ‖c.γ t‖) (Icc 0 1) (Icc 0 R) :=
    fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
  have hnum_c : ContinuousOn (fun t => h (c.γ t) (c.γ' t) (c.γ' t)) (Icc 0 1) :=
    ((hh_c.comp hγ_c hγ_maps).clm_apply c.cont_deriv).clm_apply c.cont_deriv
  have hden_c : ContinuousOn (fun t => n ‖c.γ t‖ * ‖c.γ' t‖) (Icc 0 1) :=
    (hn_c.comp (continuous_norm.continuousOn.comp hγ_c (mapsTo_univ _ _)) hn_maps).mul
      (continuous_norm.continuousOn.comp c.cont_deriv (mapsTo_univ _ _))
  obtain ⟨M_h, hM_h_nn, hM_h⟩ := exists_bilin_bound_on_Icc (hh_c.comp hγ_c hγ_maps)
  obtain ⟨M_v, hM_v⟩ := isCompact_Icc.exists_bound_of_continuousOn c.cont_deriv
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨t₀, ht₀, ht₀_min⟩ := isCompact_Icc.exists_isMinOn hne
    (hn_c.comp (continuous_norm.continuousOn.comp hγ_c (mapsTo_univ _ _)) hn_maps)
  set c_n := n ‖c.γ t₀‖
  have hcn_pos : 0 < c_n := hn_pos _ (hn_maps ht₀)
  have hM_v_nn : 0 ≤ M_v := (norm_nonneg _).trans (hM_v 0 (left_mem_Icc.2 zero_le_one))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Integrable.mono' (g := fun _ => M_h * M_v / c_n)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
  · exact ((((hnum_c.mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc).aemeasurable).div
      (((hden_c.mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc).aemeasurable)).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    rw [Real.norm_eq_abs, abs_div]
    by_cases hv : c.γ' t = 0
    · simp only [hv, map_zero, norm_zero, mul_zero, abs_zero, div_zero]
      positivity
    · have hv_pos : 0 < ‖c.γ' t‖ := norm_pos_iff.2 hv
      have hn_ge : c_n ≤ n ‖c.γ t‖ := ht₀_min htI
      have hn_t : 0 < n ‖c.γ t‖ := lt_of_lt_of_le hcn_pos hn_ge
      have hbd1 : |h (c.γ t) (c.γ' t) (c.γ' t)| ≤ ‖h (c.γ t)‖ * ‖c.γ' t‖ ^ 2 := by
        calc |h (c.γ t) (c.γ' t) (c.γ' t)|
            = ‖h (c.γ t) (c.γ' t) (c.γ' t)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖h (c.γ t) (c.γ' t)‖ * ‖c.γ' t‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖h (c.γ t)‖ * ‖c.γ' t‖) * ‖c.γ' t‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖h (c.γ t)‖ * ‖c.γ' t‖ ^ 2 := by ring
      have hbd2 : ‖h (c.γ t)‖ ≤ M_h := hM_h t htI
      have hbd3 : ‖c.γ' t‖ ≤ M_v := hM_v t htI
      rw [abs_of_pos (mul_pos hn_t hv_pos), div_le_div_iff₀ (mul_pos hn_t hv_pos) hcn_pos]
      calc |h (c.γ t) (c.γ' t) (c.γ' t)| * c_n
          ≤ (M_h * ‖c.γ' t‖ ^ 2) * c_n :=
            mul_le_mul_of_nonneg_right
              (hbd1.trans (mul_le_mul_of_nonneg_right hbd2 (sq_nonneg _))) hcn_pos.le
        _ = (M_h * ‖c.γ' t‖) * (c_n * ‖c.γ' t‖) := by ring
        _ ≤ (M_h * M_v) * (n ‖c.γ t‖ * ‖c.γ' t‖) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hbd3 hM_h_nn)
              (mul_le_mul_of_nonneg_right hn_ge hv_pos.le) (by positivity) (by positivity)

omit [CompleteSpace V] in
/-- **Exact Global Non-Perturbative Concavity of Non-Radial Riemannian Length:**
For ANY continuous positive-semidefinite metric `g₀ + h` (with `g₀ = conformalMetric n` and
NO smallness assumption on `h`!) and ANY admissible curve `c`:
`riemLen (g₀ + h) c ≤ radialLen n c + (1/2) * sym2TensorXRayIntegral n h c`. -/
theorem riemLen_add_le_radialLen_add_half_xray {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {h : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hh_c : ContinuousOn h (Metric.closedBall 0 R))
    (hpsd : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ v : V,
      0 ≤ conformalMetric n z v v + h z v v)
    (c : AdmissibleRadialCurve R x y) :
    riemLen (fun z => conformalMetric n z + h z) c.γ c.γ' ≤
      radialLen n c.γ c.γ' + (1 / 2) * sym2TensorXRayIntegral n h c.γ c.γ' := by
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) :=
    fun t ht => by simpa [Metric.mem_closedBall, dist_zero_right] using c.in_ball t ht
  have hn_maps : MapsTo (fun t => ‖c.γ t‖) (Icc 0 1) (Icc 0 R) :=
    fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
  have hrad_c : ContinuousOn (fun t => n ‖c.γ t‖ * ‖c.γ' t‖) (Icc 0 1) :=
    (hn_c.comp (continuous_norm.continuousOn.comp hγ_c (mapsTo_univ _ _)) hn_maps).mul
      (continuous_norm.continuousOn.comp c.cont_deriv (mapsTo_univ _ _))
  have hlhs_c : ContinuousOn
      (fun t => √((conformalMetric n (c.γ t) + h (c.γ t)) (c.γ' t) (c.γ' t))) (Icc 0 1) := by
    refine Real.continuous_sqrt.comp_continuousOn ?_
    have h1 : ContinuousOn (fun t => (n ‖c.γ t‖) ^ 2 * ‖c.γ' t‖ ^ 2) (Icc 0 1) :=
      ((hn_c.comp (continuous_norm.continuousOn.comp hγ_c (mapsTo_univ _ _)) hn_maps).pow 2).mul
        ((continuous_norm.continuousOn.comp c.cont_deriv (mapsTo_univ _ _)).pow 2)
    have h2 : ContinuousOn (fun t => h (c.γ t) (c.γ' t) (c.γ' t)) (Icc 0 1) :=
      ((hh_c.comp hγ_c hγ_maps).clm_apply c.cont_deriv).clm_apply c.cont_deriv
    exact (h1.add h2).congr fun t _ => by simp [conformalMetric_self]
  have hint_l : IntervalIntegrable
      (fun t => √((conformalMetric n (c.γ t) + h (c.γ t)) (c.γ' t) (c.γ' t))) volume 0 1 :=
    hlhs_c.intervalIntegrable_of_Icc zero_le_one
  have hint_rad : IntervalIntegrable (fun t => n ‖c.γ t‖ * ‖c.γ' t‖) volume 0 1 :=
    hrad_c.intervalIntegrable_of_Icc zero_le_one
  have hint_x : IntervalIntegrable
      (fun t => h (c.γ t) (c.γ' t) (c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖)) volume 0 1 :=
    sym2TensorXRayIntegrand_intervalIntegrable hn_c hn_pos hh_c c
  rw [riemLen, radialLen, sym2TensorXRayIntegral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hint_rad (hint_x.const_mul (1 / 2))]
  refine intervalIntegral.integral_mono_on zero_le_one hint_l
    (hint_rad.add (hint_x.const_mul (1 / 2))) fun t ht => ?_
  simp only [add_apply]
  by_cases hv : c.γ' t = 0
  · simp [hv]
  · have hn_t : 0 < n ‖c.γ t‖ := hn_pos _ (hn_maps ht)
    have hv_pos : 0 < ‖c.γ' t‖ := norm_pos_iff.2 hv
    have ha : 0 < conformalMetric n (c.γ t) (c.γ' t) (c.γ' t) := by
      rw [conformalMetric_self]; positivity
    have hab : 0 ≤ conformalMetric n (c.γ t) (c.γ' t) (c.γ' t) + h (c.γ t) (c.γ' t) (c.γ' t) :=
      hpsd (c.γ t) (hγ_maps ht) (c.γ' t)
    have hle := sqrt_add_le_linear ha hab
    have hsq : √(conformalMetric n (c.γ t) (c.γ' t) (c.γ' t)) = n ‖c.γ t‖ * ‖c.γ' t‖ := by
      rw [conformalMetric_self, ← mul_pow, Real.sqrt_sq (mul_nonneg hn_t.le hv_pos.le)]
    rw [hsq] at hle
    calc √(conformalMetric n (c.γ t) (c.γ' t) (c.γ' t) + h (c.γ t) (c.γ' t) (c.γ' t))
        ≤ n ‖c.γ t‖ * ‖c.γ' t‖ + h (c.γ t) (c.γ' t) (c.γ' t) / (2 * (n ‖c.γ t‖ * ‖c.γ' t‖)) := hle
      _ = n ‖c.γ t‖ * ‖c.γ' t‖ +
          (1 / 2) * (h (c.γ t) (c.γ' t) (c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖)) := by
          ring

omit [CompleteSpace V] in
/-- **Exact Global Non-Perturbative Boundary-Distance Concavity Bound:**
For EVERY positive-semidefinite non-radial metric `g₀ + h` and EVERY `g₀`-minimizing curve `c₀`
joining `x` to `y`:
`riemBdryDist (g₀ + h) R x y ≤ radialBdryDist n R x y + (1/2) * sym2TensorXRayIntegral n h c₀`. -/
theorem riemBdryDist_add_le_concavity {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {h : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hh_c : ContinuousOn h (Metric.closedBall 0 R))
    (hpsd : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ v : V,
      0 ≤ conformalMetric n z v v + h z v v)
    (c₀ : AdmissibleRadialCurve R x y)
    (hmin : radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y) :
    riemBdryDist (fun z => conformalMetric n z + h z) R x y ≤
      radialBdryDist n R x y + (1 / 2) * sym2TensorXRayIntegral n h c₀.γ c₀.γ' := by
  calc riemBdryDist (fun z => conformalMetric n z + h z) R x y
      ≤ riemLen (fun z => conformalMetric n z + h z) c₀.γ c₀.γ' := riemBdryDist_le _ c₀
    _ ≤ radialLen n c₀.γ c₀.γ' + (1 / 2) * sym2TensorXRayIntegral n h c₀.γ c₀.γ' :=
        riemLen_add_le_radialLen_add_half_xray hn_c hn_pos hh_c hpsd c₀
    _ = radialBdryDist n R x y + (1 / 2) * sym2TensorXRayIntegral n h c₀.γ c₀.γ' := by rw [hmin]

omit [CompleteSpace V] in
/-- **Exact Global Quadratic Lower Bound for Non-Radial Riemannian Length:**
For EVERY positive-semidefinite `g₀ + h` with `c_n ≤ n r` on `[0, R]` and `‖h z‖ ≤ M_h` on
`closedBall 0 R`, and EVERY admissible curve `c`:
`radialLen n c + (1/2) * I₂(h)(c) - (M_h² / (2 c_n⁴)) * radialLen n c ≤ riemLen (g₀ + h) c`. -/
theorem riemLen_add_ge_radialLen_add_half_xray_sub_quad {n : ℝ → ℝ} {R c_n M_h : ℝ} {x y : V}
    {h : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hcn : 0 < c_n) (hn_c : ContinuousOn n (Icc 0 R)) (hn_lo : ∀ r ∈ Icc 0 R, c_n ≤ n r)
    (hh_c : ContinuousOn h (Metric.closedBall 0 R))
    (hh_bd : ∀ z ∈ Metric.closedBall (0 : V) R, ‖h z‖ ≤ M_h)
    (hpsd : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ v : V,
      0 ≤ conformalMetric n z v v + h z v v)
    (c : AdmissibleRadialCurve R x y) :
    radialLen n c.γ c.γ' + (1 / 2) * sym2TensorXRayIntegral n h c.γ c.γ' -
      (M_h ^ 2 / (2 * c_n ^ 4)) * radialLen n c.γ c.γ' ≤
      riemLen (fun z => conformalMetric n z + h z) c.γ c.γ' := by
  have hn_pos : ∀ r ∈ Icc 0 R, 0 < n r := fun r hr => lt_of_lt_of_le hcn (hn_lo r hr)
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) :=
    fun t ht => by simpa [Metric.mem_closedBall, dist_zero_right] using c.in_ball t ht
  have hn_maps : MapsTo (fun t => ‖c.γ t‖) (Icc 0 1) (Icc 0 R) :=
    fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
  have hrad_c : ContinuousOn (fun t => n ‖c.γ t‖ * ‖c.γ' t‖) (Icc 0 1) :=
    (hn_c.comp (continuous_norm.continuousOn.comp hγ_c (mapsTo_univ _ _)) hn_maps).mul
      (continuous_norm.continuousOn.comp c.cont_deriv (mapsTo_univ _ _))
  have hrhs_c : ContinuousOn
      (fun t => √((conformalMetric n (c.γ t) + h (c.γ t)) (c.γ' t) (c.γ' t))) (Icc 0 1) := by
    refine Real.continuous_sqrt.comp_continuousOn ?_
    have h1 : ContinuousOn (fun t => (n ‖c.γ t‖) ^ 2 * ‖c.γ' t‖ ^ 2) (Icc 0 1) :=
      ((hn_c.comp (continuous_norm.continuousOn.comp hγ_c (mapsTo_univ _ _)) hn_maps).pow 2).mul
        ((continuous_norm.continuousOn.comp c.cont_deriv (mapsTo_univ _ _)).pow 2)
    have h2 : ContinuousOn (fun t => h (c.γ t) (c.γ' t) (c.γ' t)) (Icc 0 1) :=
      ((hh_c.comp hγ_c hγ_maps).clm_apply c.cont_deriv).clm_apply c.cont_deriv
    exact (h1.add h2).congr fun t _ => by simp [conformalMetric_self]
  have hint_r : IntervalIntegrable
      (fun t => √((conformalMetric n (c.γ t) + h (c.γ t)) (c.γ' t) (c.γ' t))) volume 0 1 :=
    hrhs_c.intervalIntegrable_of_Icc zero_le_one
  have hint_rad : IntervalIntegrable (fun t => n ‖c.γ t‖ * ‖c.γ' t‖) volume 0 1 :=
    hrad_c.intervalIntegrable_of_Icc zero_le_one
  have hint_x : IntervalIntegrable
      (fun t => h (c.γ t) (c.γ' t) (c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖)) volume 0 1 :=
    sym2TensorXRayIntegrand_intervalIntegrable hn_c hn_pos hh_c c
  set Q := M_h ^ 2 / (2 * c_n ^ 4)
  rw [riemLen, radialLen, sym2TensorXRayIntegral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hint_rad (hint_x.const_mul (1 / 2)),
    ← intervalIntegral.integral_sub (hint_rad.add (hint_x.const_mul (1 / 2)))
      (hint_rad.const_mul Q)]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((hint_rad.add (hint_x.const_mul (1 / 2))).sub (hint_rad.const_mul Q)) hint_r fun t ht => ?_
  simp only [add_apply]
  by_cases hv : c.γ' t = 0
  · simp [hv]
  · have hn_ge : c_n ≤ n ‖c.γ t‖ := hn_lo _ (hn_maps ht)
    have hn_t : 0 < n ‖c.γ t‖ := lt_of_lt_of_le hcn hn_ge
    have hv_pos : 0 < ‖c.γ' t‖ := norm_pos_iff.2 hv
    have ha : 0 < conformalMetric n (c.γ t) (c.γ' t) (c.γ' t) := by
      rw [conformalMetric_self]; positivity
    have hab : 0 ≤ conformalMetric n (c.γ t) (c.γ' t) (c.γ' t) + h (c.γ t) (c.γ' t) (c.γ' t) :=
      hpsd (c.γ t) (hγ_maps ht) (c.γ' t)
    have hge := sqrt_add_ge_linear_sub_quad ha hab
    have hsq : √(conformalMetric n (c.γ t) (c.γ' t) (c.γ' t)) = n ‖c.γ t‖ * ‖c.γ' t‖ := by
      rw [conformalMetric_self, ← mul_pow, Real.sqrt_sq (mul_nonneg hn_t.le hv_pos.le)]
    rw [hsq, conformalMetric_self] at hge
    have hbd1 : |h (c.γ t) (c.γ' t) (c.γ' t)| ≤ M_h * ‖c.γ' t‖ ^ 2 := by
      have hMh : ‖h (c.γ t)‖ ≤ M_h := hh_bd (c.γ t) (hγ_maps ht)
      calc |h (c.γ t) (c.γ' t) (c.γ' t)|
          = ‖h (c.γ t) (c.γ' t) (c.γ' t)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖h (c.γ t) (c.γ' t)‖ * ‖c.γ' t‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖h (c.γ t)‖ * ‖c.γ' t‖) * ‖c.γ' t‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (M_h * ‖c.γ' t‖) * ‖c.γ' t‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMh (norm_nonneg _))
              (norm_nonneg _)
        _ = M_h * ‖c.γ' t‖ ^ 2 := by ring
    have hMh_nn : 0 ≤ M_h :=
      (ContinuousLinearMap.opNorm_nonneg _).trans (hh_bd (c.γ t) (hγ_maps ht))
    have hsq_b : h (c.γ t) (c.γ' t) (c.γ' t) ^ 2 ≤ M_h ^ 2 * ‖c.γ' t‖ ^ 4 := by
      calc h (c.γ t) (c.γ' t) (c.γ' t) ^ 2
          = |h (c.γ t) (c.γ' t) (c.γ' t)| ^ 2 := (sq_abs _).symm
        _ ≤ (M_h * ‖c.γ' t‖ ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbd1 2
        _ = M_h ^ 2 * ‖c.γ' t‖ ^ 4 := by ring
    have hquad_le :
        h (c.γ t) (c.γ' t) (c.γ' t) ^ 2 /
            (2 * (n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2) * (n ‖c.γ t‖ * ‖c.γ' t‖)) ≤
          Q * (n ‖c.γ t‖ * ‖c.γ' t‖) := by
      have hden_pos :
          0 < 2 * (n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2) * (n ‖c.γ t‖ * ‖c.γ' t‖) := by positivity
      have hcn4 : c_n ^ 4 ≤ n ‖c.γ t‖ ^ 4 := pow_le_pow_left₀ hcn.le hn_ge 4
      rw [div_le_iff₀ hden_pos]
      calc h (c.γ t) (c.γ' t) (c.γ' t) ^ 2
          ≤ M_h ^ 2 * ‖c.γ' t‖ ^ 4 := hsq_b
        _ = (M_h ^ 2 / (2 * c_n ^ 4)) * (2 * c_n ^ 4 * ‖c.γ' t‖ ^ 4) := by
            field_simp [hcn.ne']
        _ ≤ Q * (2 * n ‖c.γ t‖ ^ 4 * ‖c.γ' t‖ ^ 4) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith [hcn4, pow_nonneg hv_pos.le 4]
        _ = Q * (n ‖c.γ t‖ * ‖c.γ' t‖) *
            (2 * (n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2) * (n ‖c.γ t‖ * ‖c.γ' t‖)) := by ring
    have hrew : h (c.γ t) (c.γ' t) (c.γ' t) / (2 * (n ‖c.γ t‖ * ‖c.γ' t‖)) =
        (1 / 2) * (h (c.γ t) (c.γ' t) (c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖)) := by ring
    rw [conformalMetric_self]
    linarith

omit [CompleteSpace V] in
/-- Immediate quantitative one-sided non-radial boundary-distance-to-`I₂` lower bound. -/
theorem nonradial_oneSided_xray_bound_of_bdryDist {n : ℝ → ℝ} {R δ : ℝ} {x y : V}
    {h : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hh_c : ContinuousOn h (Metric.closedBall 0 R))
    (hpsd : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ v : V,
      0 ≤ conformalMetric n z v v + h z v v)
    (c₀ : AdmissibleRadialCurve R x y)
    (hmin : radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y)
    (hd : radialBdryDist n R x y - δ ≤
      riemBdryDist (fun z => conformalMetric n z + h z) R x y) :
    -2 * δ ≤ sym2TensorXRayIntegral n h c₀.γ c₀.γ' := by
  have hup := riemBdryDist_add_le_concavity hn_c hn_pos hh_c hpsd c₀ hmin
  linarith

/-! ## Section 3: CROWN JEWEL 1 — Unconditional 3D Non-Radial Deformation Rigidity, Linearized
(first variation of the family; true `S²_R × S²_R` boundary data) -/

omit [CompleteSpace V] in
private lemma continuousOn_conformalLieDerivCLM_b {n n' : ℝ → ℝ} {s : Set V}
    {v : V → V} {Dv : V → V →L[ℝ] V}
    (hs0 : ∀ x ∈ s, x ≠ 0)
    (hn_c : ContinuousOn (fun x : V => n ‖x‖) s)
    (hn'_c : ContinuousOn (fun x : V => n' ‖x‖) s)
    (hv_c : ContinuousOn v s) (hDv_c : ContinuousOn Dv s) :
    ContinuousOn (conformalLieDerivCLM n n' v Dv) s := by
  let I : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ (E := V)
  have hc_coeff : ContinuousOn (fun x : V =>
      2 * n ‖x‖ * n' ‖x‖ * (inner ℝ (v x) x / ‖x‖)) s :=
    ((continuousOn_const.mul hn_c).mul hn'_c).mul
      ((ContinuousOn.inner (𝕜 := ℝ) hv_c continuousOn_id).div continuous_norm.continuousOn
        fun x hx => norm_ne_zero_iff.2 (hs0 x hx))
  have hA : ContinuousOn (fun x : V =>
      ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ) I (Dv x)) s :=
    (ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ) I).continuous.comp_continuousOn hDv_c
  have hAf : ContinuousOn (fun x : V =>
      (ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ) I (Dv x)).flip) s :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).continuous.comp_continuousOn hA
  have h1 : ContinuousOn (fun x : V =>
      (2 * n ‖x‖ * n' ‖x‖ * (inner ℝ (v x) x / ‖x‖)) • I) s :=
    hc_coeff.smul continuousOn_const
  have h2 : ContinuousOn (fun x : V =>
      (n ‖x‖ ^ 2) • (ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ) I (Dv x) +
        (ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ) I (Dv x)).flip)) s :=
    (hn_c.pow 2).smul (continuousOn_bilin_add hA hAf)
  exact continuousOn_bilin_add h1 h2

private lemma herglotz_index_pos_on_Icc {n : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R) :
    ∀ r ∈ Icc 0 R, 0 < n r := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, -, -, -⟩ := hH.exists_rho_deriv_lip
  have hn_c := hH.simple.cont
  have hs := hasDerivWithinAt_iff_tendsto_slope.1 (hρd 0 ⟨le_rfl, hR.le⟩)
  have hmem_nhds : Ioo 0 R ∈ 𝓝[Ioi (0 : ℝ)] 0 := Ioo_mem_nhdsGT hR
  have hsub : Ioo 0 R ⊆ Icc 0 R \ {0} := fun r hr => ⟨⟨hr.1.le, hr.2.le⟩, hr.1.ne'⟩
  have hle : 𝓝[Ioi (0 : ℝ)] 0 ≤ 𝓝[Icc 0 R \ {0}] 0 :=
    nhdsWithin_le_iff.2 (Filter.mem_of_superset hmem_nhds hsub)
  have h2 : Filter.Tendsto n (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (ρ' 0)) := by
    refine (hs.mono_left hle).congr' ?_
    filter_upwards [hmem_nhds] with r hr
    simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, rho]
    field_simp [hr.1.ne']; ring
  have h3 : Filter.Tendsto n (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (n 0)) := by
    have hle2 : 𝓝[Ioi (0 : ℝ)] 0 ≤ 𝓝[Icc 0 R] 0 :=
      nhdsWithin_le_iff.2 (Filter.mem_of_superset hmem_nhds fun r hr => ⟨hr.1.le, hr.2.le⟩)
    exact (hn_c 0 ⟨le_rfl, hR.le⟩).tendsto.mono_left hle2
  have hn0_pos : 0 < n 0 := by rw [tendsto_nhds_unique h3 h2]; exact hρ'pos 0 ⟨le_rfl, hR.le⟩
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hrp
  · exact hn0_pos
  · obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
    have hρp : 0 < rho n r := by
      have := hm ⟨le_rfl, hR.le⟩ hr hrp; rwa [rho_zero] at this
    exact pos_of_mul_pos_right (by simpa [rho] using hρp) hrp.le

/-- **True Boundary-Only Full-Gauge 3D Curved Herglotz Symmetric 2-Tensor X-Ray Rigidity:**
Upgrades `curved_herglotz_sym2Tensor_xray_rigidity_3D` so that `I₂(h)(c) = 0` is assumed ONLY
along boundary-to-boundary minimizing curves (`x, y ∈ Metric.sphere 0 R`)! -/
theorem curved_herglotz_sym2Tensor_bdry_xray_rigidity_3D {n : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R) (hh : IsC2Sym2TensorOnBall h Dh D2h R)
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        sym2TensorXRayIntegral n h c.γ c.γ' = 0) :
    ∃ (n' : ℝ → ℝ)
      (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      (∀ r ∈ Ioo 0 R, HasDerivAt n (n' r) r) ∧
      ContinuousOn v (Metric.closedBall 0 R \ {0}) ∧
      ContinuousOn Dv (Metric.closedBall 0 R \ {0}) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, HasFDerivAt v (Dv x) x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, v x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
        ∀ u w : EuclideanSpace ℝ (Fin 3), h x u w = conformalLieDeriv n n' v Dv x u w) := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, -, -, -⟩ := hH.exists_rho_deriv_lip
  have hn_c := hH.simple.cont
  have hn_pos := herglotz_index_pos_on_Icc hR hH
  let n' : ℝ → ℝ := fun r => (r * ρ' r - rho n r) / r ^ 2
  let v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := radialGaugePotential n h Dh R
  obtain ⟨Dv, hv_c, hDv_c, hv_d, hv_bdry, hgauge_cball⟩ :=
    exists_radial_gauge_potential_3D hR hH hρd hρ'c hh
  let h_rem : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun x => h x - conformalLieDerivCLM n n' v Dv x
  have hmaps_Icc : MapsTo (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖)
      (Metric.closedBall 0 R \ {0}) (Icc 0 R) :=
    fun x hx => ⟨norm_nonneg x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1⟩
  have hn_x : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) => n ‖x‖)
      (Metric.closedBall 0 R \ {0}) :=
    hn_c.comp continuous_norm.continuousOn hmaps_Icc
  have hn'_x : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) => n' ‖x‖)
      (Metric.closedBall 0 R \ {0}) := by
    have hρ'_x := hρ'c.comp continuous_norm.continuousOn hmaps_Icc
    exact ((continuous_norm.continuousOn.mul hρ'_x).sub
      (continuous_norm.continuousOn.mul hn_x)).div
      (continuous_norm.continuousOn.pow 2) fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.2 hx.2)
  have hLie_c : ContinuousOn (conformalLieDerivCLM n n' v Dv) (Metric.closedBall 0 R \ {0}) :=
    continuousOn_conformalLieDerivCLM_b (fun _ hx => hx.2) hn_x hn'_x hv_c hDv_c
  have hsub_cball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0} ⊆
      Metric.closedBall 0 R := fun _ hx => hx.1
  have hrem_c : ContinuousOn h_rem (Metric.closedBall 0 R \ {0}) :=
    continuousOn_bilin_sub (hh.cont_h.mono hsub_cball) hLie_c
  have hrem_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      ∀ u w, h_rem x u w = h_rem x w u :=
    fun x hx u w => by
      dsimp only [h_rem]
      simp only [sub_apply, conformalLieDerivCLM_apply]
      rw [hh.symm x hx.1 u w, conformalLieDeriv_symm]
  have hrem_rad : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      ∀ w, h_rem x x w = 0 :=
    fun x hx w => by
      dsimp only [h_rem]
      simp only [sub_apply, conformalLieDerivCLM_apply]
      rw [hgauge_cball x hx w, sub_self]
  have hrem_tan : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      ∀ w : EuclideanSpace ℝ (Fin 3), inner ℝ x w = 0 → h_rem x w w = 0 := by
    intro x hx w hxw
    by_cases hw0 : w = 0
    · simp [hw0]
    · set r := ‖x‖
      have hr0 : 0 < r := norm_pos_iff.2 hx.2
      have hrR : r ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
      set e₁ : EuclideanSpace ℝ (Fin 3) := r⁻¹ • x
      set e₂ : EuclideanSpace ℝ (Fin 3) := ‖w‖⁻¹ • w
      have he₁ : ‖e₁‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_cancel₀ hr0.ne']
      have he₂ : ‖e₂‖ = 1 := by
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
      have he₁₂ : inner ℝ e₁ e₂ = 0 := by
        rw [inner_smul_left, inner_smul_right, hxw, mul_zero, mul_zero]
      have hplane := sym2Tensor_radial_gauge_plane_eq_zero (n := n) (R := R) (h := h_rem)
        hR hH he₁ he₂ he₁₂ hrem_c (by
          intro p hp hπ φ₀
          dsimp only
          let u_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
          let w_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
          have hu_norm : ∀ a, ‖u_e a‖ = 1 := fun a => by
            have hsq : ‖u_e a‖ ^ 2 = 1 := by
              dsimp only [u_e]
              rw [norm_add_sq_real, norm_smul (Real.cos a) e₁, norm_smul (Real.sin a) e₂,
                inner_smul_left, inner_smul_right, he₁, he₂, he₁₂,
                Real.norm_eq_abs, Real.norm_eq_abs]
              simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
              linarith [Real.sin_sq_add_cos_sq a]
            exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
          have hw_norm : ∀ a, ‖w_e a‖ = 1 := fun a => by
            have hsq : ‖w_e a‖ ^ 2 = 1 := by
              dsimp only [w_e]
              rw [norm_add_sq_real, norm_smul (-Real.sin a) e₁, norm_smul (Real.cos a) e₂,
                inner_smul_left, inner_smul_right, he₁, he₂, he₁₂,
                Real.norm_eq_abs, Real.norm_eq_abs]
              simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs, abs_neg]
              linarith [Real.sin_sq_add_cos_sq a]
            exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
          have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he₁₂]
          have huw_orth : inner ℝ (u_e φ₀) (w_e φ₀) = 0 := by
            simp only [u_e, w_e, inner_add_left, inner_add_right, real_inner_smul_left,
              real_inner_smul_right, real_inner_self_eq_norm_sq, he₁, he₂, he₁₂, he₂₁]
            ring
          obtain ⟨c, hmin, hrp_le, _, hgauge_c, hrad_eval⟩ :=
            exists_minimizing_clairaut_sym2Tensor hR hn_c hρd hρ'c hρ'pos
              hH.simple.angle_strictAnti.antitoneOn hp hπ (hu_norm φ₀) (hw_norm φ₀) huw_orth
          obtain ⟨hrp, -, -, -, -, -⟩ :=
            smooth_herglotz_integrability hR hn_c hρd hρ'c hρ'pos hp
          have hr₀_pos : 0 < turn n R p / 2 := half_pos hrp.1
          have hr₀_lt : turn n R p / 2 < turn n R p := half_lt_self hrp.1
          have hann_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \
              Metric.ball 0 (turn n R p / 2) ⊆ Metric.closedBall 0 R \ {0} := fun y hy =>
            ⟨hy.1, fun h0 => hy.2 (by rw [h0]; exact Metric.mem_ball_self hr₀_pos)⟩
          have hann_open_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \
              Metric.closedBall 0 (turn n R p / 2) ⊆ Metric.ball 0 R \ {0} := fun y hy =>
            ⟨hy.1, fun h0 => hy.2 (by rw [h0]; exact Metric.mem_closedBall_self hr₀_pos.le)⟩
          have hrot_u : ∀ a : ℝ, Real.cos a • u_e φ₀ + Real.sin a • w_e φ₀ = u_e (φ₀ + a) :=
            fun a => by
              simp only [u_e, w_e, smul_add, smul_smul, Real.cos_add, Real.sin_add]
              module
          have hrot_w : ∀ a : ℝ, (-Real.sin a) • u_e φ₀ + Real.cos a • w_e φ₀ = w_e (φ₀ + a) :=
            fun a => by
              simp only [u_e, w_e, smul_add, smul_smul, Real.cos_add, Real.sin_add]
              module
          have hx_sph : R • (Real.cos (-(rayAngle n R p / 2)) • u_e φ₀ +
              Real.sin (-(rayAngle n R p / 2)) • w_e φ₀) ∈
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
            rw [hrot_u, Metric.mem_sphere, dist_zero_right, norm_smul,
              Real.norm_of_nonneg hR.le, hu_norm, mul_one]
          have hy_sph : R • (Real.cos (rayAngle n R p / 2) • u_e φ₀ +
              Real.sin (rayAngle n R p / 2) • w_e φ₀) ∈
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
            rw [hrot_u, Metric.mem_sphere, dist_zero_right, norm_smul,
              Real.norm_of_nonneg hR.le, hu_norm, mul_one]
          have hI_h : sym2TensorXRayIntegral n h c.γ c.γ' = 0 :=
            hxray _ hx_sph _ hy_sph c hmin
          have hI_L : sym2TensorXRayIntegral n (conformalLieDerivCLM n n' v Dv) c.γ c.γ' = 0 :=
            hgauge_c (turn n R p / 2) hr₀_pos hr₀_lt v Dv (hv_c.mono hann_sub)
              (hDv_c.mono hann_sub) (fun y hy => hv_d y (hann_open_sub hy)) hv_bdry
          have hI_rem : sym2TensorXRayIntegral n h_rem c.γ c.γ' = 0 := by
            have hγ_c : ContinuousOn c.γ (Icc 0 1) :=
              fun t ht => (c.hasDeriv t ht).continuousWithinAt
            have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R \ {0}) := fun t ht =>
              ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using c.in_ball t ht,
                fun h0 => by
                  have := hrp_le t ht; rw [h0, norm_zero] at this; linarith [hrp.1]⟩
            have hsub_int : IntervalIntegrable
                (fun t => conformalLieDerivCLM n n' v Dv (c.γ t) (c.γ' t) (c.γ' t) /
                  (n ‖c.γ t‖ * ‖c.γ' t‖)) volume 0 1 := by
              have hnum_c : ContinuousOn
                  (fun t => conformalLieDerivCLM n n' v Dv (c.γ t) (c.γ' t) (c.γ' t)) (Icc 0 1) :=
                ((hLie_c.comp hγ_c hγ_maps).clm_apply c.cont_deriv).clm_apply c.cont_deriv
              have hn_maps : MapsTo (fun t => ‖c.γ t‖) (Icc 0 1) (Icc 0 R) :=
                fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
              have hden_c : ContinuousOn (fun t => n ‖c.γ t‖ * ‖c.γ' t‖) (Icc 0 1) :=
                (hn_c.comp (continuous_norm.continuousOn.comp hγ_c (mapsTo_univ _ _)) hn_maps).mul
                  (continuous_norm.continuousOn.comp c.cont_deriv (mapsTo_univ _ _))
              obtain ⟨M_L, hML_nn, hM_L⟩ := exists_bilin_bound_on_Icc (hLie_c.comp hγ_c hγ_maps)
              obtain ⟨M_v, hM_v⟩ := isCompact_Icc.exists_bound_of_continuousOn c.cont_deriv
              obtain ⟨t₀, ht₀, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
                ⟨0, left_mem_Icc.2 zero_le_one⟩
                (hn_c.comp (continuous_norm.continuousOn.comp hγ_c (mapsTo_univ _ _)) hn_maps)
              have hcn_pos : 0 < n ‖c.γ t₀‖ := hn_pos _ (hn_maps ht₀)
              have hMv_nn : 0 ≤ M_v := (norm_nonneg _).trans (hM_v 0 (left_mem_Icc.2 zero_le_one))
              rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
              refine Integrable.mono' (g := fun _ => M_L * M_v / n ‖c.γ t₀‖)
                (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                ((((hnum_c.mono Ioc_subset_Icc_self).aestronglyMeasurable
                    measurableSet_Ioc).aemeasurable.div
                  ((hden_c.mono Ioc_subset_Icc_self).aestronglyMeasurable
                    measurableSet_Ioc).aemeasurable).aestronglyMeasurable) ?_
              refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
              have htI := Ioc_subset_Icc_self ht
              rw [Real.norm_eq_abs, abs_div]
              by_cases hv : c.γ' t = 0
              · simp only [hv, map_zero, norm_zero, mul_zero, abs_zero, div_zero]; positivity
              · have hv_pos : 0 < ‖c.γ' t‖ := norm_pos_iff.2 hv
                have hn_ge : n ‖c.γ t₀‖ ≤ n ‖c.γ t‖ := ht₀_min htI
                have hn_t : 0 < n ‖c.γ t‖ := lt_of_lt_of_le hcn_pos hn_ge
                have hbd1 : |conformalLieDerivCLM n n' v Dv (c.γ t) (c.γ' t) (c.γ' t)| ≤
                    ‖conformalLieDerivCLM n n' v Dv (c.γ t)‖ * ‖c.γ' t‖ ^ 2 := by
                  calc |conformalLieDerivCLM n n' v Dv (c.γ t) (c.γ' t) (c.γ' t)|
                      = ‖conformalLieDerivCLM n n' v Dv (c.γ t) (c.γ' t) (c.γ' t)‖ :=
                        (Real.norm_eq_abs _).symm
                    _ ≤ ‖conformalLieDerivCLM n n' v Dv (c.γ t) (c.γ' t)‖ * ‖c.γ' t‖ :=
                        ContinuousLinearMap.le_opNorm _ _
                    _ ≤ (‖conformalLieDerivCLM n n' v Dv (c.γ t)‖ * ‖c.γ' t‖) * ‖c.γ' t‖ :=
                        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
                          (norm_nonneg _)
                    _ = ‖conformalLieDerivCLM n n' v Dv (c.γ t)‖ * ‖c.γ' t‖ ^ 2 := by ring
                rw [abs_of_pos (mul_pos hn_t hv_pos), div_le_div_iff₀ (mul_pos hn_t hv_pos) hcn_pos]
                have hMLt : ‖conformalLieDerivCLM n n' v Dv (c.γ t)‖ ≤ M_L := hM_L t htI
                have hMvt := hM_v t htI
                calc |conformalLieDerivCLM n n' v Dv (c.γ t) (c.γ' t) (c.γ' t)| * n ‖c.γ t₀‖
                    ≤ (M_L * ‖c.γ' t‖ ^ 2) * n ‖c.γ t₀‖ :=
                      mul_le_mul_of_nonneg_right
                        (hbd1.trans (mul_le_mul_of_nonneg_right hMLt (sq_nonneg _))) hcn_pos.le
                  _ = (M_L * ‖c.γ' t‖) * (n ‖c.γ t₀‖ * ‖c.γ' t‖) := by ring
                  _ ≤ (M_L * M_v) * (n ‖c.γ t‖ * ‖c.γ' t‖) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hMvt hML_nn)
                        (mul_le_mul_of_nonneg_right hn_ge hv_pos.le) (by positivity) (by positivity)
            have hint_h := sym2TensorXRayIntegrand_intervalIntegrable hn_c hn_pos hh.cont_h c
            have hsplit : sym2TensorXRayIntegral n h_rem c.γ c.γ' =
                sym2TensorXRayIntegral n h c.γ c.γ' -
                  sym2TensorXRayIntegral n (conformalLieDerivCLM n n' v Dv) c.γ c.γ' := by
              simp only [sym2TensorXRayIntegral, h_rem, sub_apply, sub_div]
              exact intervalIntegral.integral_sub hint_h hsub_int
            rw [hsplit, hI_h, hI_L, sub_self]
          have hev := hrad_eval (turn n R p / 2) hr₀_pos hr₀_lt h_rem
            (hrem_c.mono hann_sub) (fun y hy => hrem_symm y (hann_sub hy))
            (fun y hy => hrem_rad y (hann_sub hy))
          rw [hev] at hI_rem
          have h0 := (mul_eq_zero.1 hI_rem).resolve_left (pow_ne_zero 2 hp.1.ne')
          refine Eq.trans ?_ h0
          refine setIntegral_congr_fun measurableSet_Ioo fun r' _ => ?_
          simp only [hrot_u, hrot_w, sub_eq_add_neg, u_e, w_e])
      have h0 := hplane r ⟨hr0, hrR⟩ 0
      simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, neg_zero,
        zero_add] at h0
      have hx_eq : r • e₁ = x := smul_inv_smul₀ hr0.ne' x
      rw [hx_eq] at h0
      have hw_eq : w = ‖w‖ • e₂ := (smul_inv_smul₀ (norm_ne_zero_iff.2 hw0) w).symm
      have h1 : h_rem x w w = ‖w‖ * (‖w‖ * h_rem x e₂ e₂) := by
        conv_lhs => rw [hw_eq]
        simp only [map_smul, smul_apply, smul_eq_mul]
      rw [h1, h0, mul_zero, mul_zero]
  have hLie_eq : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      ∀ u w : EuclideanSpace ℝ (Fin 3), h x u w = conformalLieDeriv n n' v Dv x u w :=
    fun x hx u w => by
      have h0 := sym2_eq_zero_of_radial_gauge_and_tan_diag hx.2 (h_rem x)
        (hrem_symm x hx) (hrem_rad x hx) (hrem_tan x hx) u w
      dsimp only [h_rem] at h0
      simp only [sub_apply, conformalLieDerivCLM_apply] at h0
      linarith
  exact ⟨n', v, Dv, fun r hr => hasDerivAt_index_of_rho_deriv hr.1 hr.2 hρd,
    hv_c, hDv_c, hv_d, hv_bdry, hLie_eq⟩

omit [CompleteSpace V] in
/-- **Unconditional Non-Radial Deformation → Vanishing `I₂`:**
If `g_ε = g₀ + ε h + r_ε` is ANY one-parameter family of positive-semidefinite non-radial metrics
with `sup_{z ∈ closedBall 0 R} ‖r_ε z‖ = o(|ε|)` and `d_{g_ε}(x, y) ≥ d_{g₀}(x, y) - o(|ε|)`
as `ε → 0`, then `sym2TensorXRayIntegral n h c₀ = 0` on EVERY `g₀`-minimizer `c₀` — with ZERO
geodesic-ODE or non-conjugacy hypothesis! -/
theorem nonradial_deformation_xray_vanish {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {h : V → V →L[ℝ] V →L[ℝ] ℝ}
    {rem : ℝ → V → V →L[ℝ] V →L[ℝ] ℝ}
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hh_c : ContinuousOn h (Metric.closedBall 0 R))
    (hrem_c : ∀ ε, ContinuousOn (rem ε) (Metric.closedBall 0 R))
    (hpsd : ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ → ∀ z ∈ Metric.closedBall (0 : V) R, ∀ v : V,
      0 ≤ conformalMetric n z v v + (ε • h z + rem ε z) v v)
    (hrem_o : ∀ η > 0, ∃ ε₁ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₁ →
      ∀ z ∈ Metric.closedBall (0 : V) R, ‖rem ε z‖ ≤ η * |ε|)
    (hdist_ge : ∀ η > 0, ∃ ε₂ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₂ →
      radialBdryDist n R x y - η * |ε| ≤
        riemBdryDist (fun z => conformalMetric n z + (ε • h z + rem ε z)) R x y)
    (c₀ : AdmissibleRadialCurve R x y)
    (hmin : radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y) :
    sym2TensorXRayIntegral n h c₀.γ c₀.γ' = 0 := by
  have hγ_c : ContinuousOn c₀.γ (Icc 0 1) := fun t ht => (c₀.hasDeriv t ht).continuousWithinAt
  have hγ_maps : MapsTo c₀.γ (Icc 0 1) (Metric.closedBall 0 R) :=
    fun t ht => by simpa [Metric.mem_closedBall, dist_zero_right] using c₀.in_ball t ht
  have hn_maps : MapsTo (fun t => ‖c₀.γ t‖) (Icc 0 1) (Icc 0 R) :=
    fun t ht => ⟨norm_nonneg _, c₀.in_ball t ht⟩
  obtain ⟨t₀, ht₀, ht₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 zero_le_one⟩
    (hn_c.comp (continuous_norm.continuousOn.comp hγ_c (mapsTo_univ _ _)) hn_maps)
  set c_n := n ‖c₀.γ t₀‖
  have hcn_pos : 0 < c_n := hn_pos _ (hn_maps ht₀)
  obtain ⟨M_v, hM_v⟩ := isCompact_Icc.exists_bound_of_continuousOn c₀.cont_deriv
  have hMv_nn : 0 ≤ M_v := (norm_nonneg _).trans (hM_v 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨ε₀, hε₀, hpsd'⟩ := hpsd
  have hI_rem_bd : ∀ (ε M : ℝ), 0 ≤ M →
      (∀ z ∈ Metric.closedBall (0 : V) R, ‖rem ε z‖ ≤ M) →
      |sym2TensorXRayIntegral n (rem ε) c₀.γ c₀.γ'| ≤ M * M_v / c_n := by
    intro ε M hM_nn hM
    rw [sym2TensorXRayIntegral]
    calc |∫ t in (0 : ℝ)..1, rem ε (c₀.γ t) (c₀.γ' t) (c₀.γ' t) / (n ‖c₀.γ t‖ * ‖c₀.γ' t‖)|
        = ‖∫ t in (0 : ℝ)..1, rem ε (c₀.γ t) (c₀.γ' t) (c₀.γ' t) / (n ‖c₀.γ t‖ * ‖c₀.γ' t‖)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ (M * M_v / c_n) * |1 - (0 : ℝ)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
          have htI : t ∈ Icc (0 : ℝ) 1 := by
            rw [Set.uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
          rw [Real.norm_eq_abs, abs_div]
          by_cases hv : c₀.γ' t = 0
          · simp only [hv, map_zero, norm_zero, mul_zero, abs_zero, div_zero]; positivity
          · have hv_pos : 0 < ‖c₀.γ' t‖ := norm_pos_iff.2 hv
            have hn_ge : c_n ≤ n ‖c₀.γ t‖ := ht₀_min htI
            have hn_t : 0 < n ‖c₀.γ t‖ := lt_of_lt_of_le hcn_pos hn_ge
            have hbd1 : |rem ε (c₀.γ t) (c₀.γ' t) (c₀.γ' t)| ≤ M * ‖c₀.γ' t‖ ^ 2 := by
              have hrem_bd := hM (c₀.γ t) (hγ_maps htI)
              calc |rem ε (c₀.γ t) (c₀.γ' t) (c₀.γ' t)|
                  = ‖rem ε (c₀.γ t) (c₀.γ' t) (c₀.γ' t)‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖rem ε (c₀.γ t) (c₀.γ' t)‖ * ‖c₀.γ' t‖ := ContinuousLinearMap.le_opNorm _ _
                _ ≤ (‖rem ε (c₀.γ t)‖ * ‖c₀.γ' t‖) * ‖c₀.γ' t‖ :=
                    mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
                _ ≤ (M * ‖c₀.γ' t‖) * ‖c₀.γ' t‖ :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrem_bd (norm_nonneg _))
                      (norm_nonneg _)
                _ = M * ‖c₀.γ' t‖ ^ 2 := by ring
            rw [abs_of_pos (mul_pos hn_t hv_pos), div_le_div_iff₀ (mul_pos hn_t hv_pos) hcn_pos]
            calc |rem ε (c₀.γ t) (c₀.γ' t) (c₀.γ' t)| * c_n
                ≤ (M * ‖c₀.γ' t‖ ^ 2) * c_n := by nlinarith [hbd1]
              _ = (M * ‖c₀.γ' t‖) * (c_n * ‖c₀.γ' t‖) := by ring
              _ ≤ (M * M_v) * (n ‖c₀.γ t‖ * ‖c₀.γ' t‖) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hM_v t htI) hM_nn)
                    (mul_le_mul_of_nonneg_right hn_ge hv_pos.le) (by positivity) (by positivity)
      _ = M * M_v / c_n := by norm_num
  have hI_lin : ∀ ε : ℝ,
      sym2TensorXRayIntegral n (fun z => ε • h z + rem ε z) c₀.γ c₀.γ' =
        ε * sym2TensorXRayIntegral n h c₀.γ c₀.γ' +
          sym2TensorXRayIntegral n (rem ε) c₀.γ c₀.γ' := fun ε => by
    have hint_h := sym2TensorXRayIntegrand_intervalIntegrable hn_c hn_pos hh_c c₀
    have hint_r := sym2TensorXRayIntegrand_intervalIntegrable hn_c hn_pos (hrem_c ε) c₀
    simp only [sym2TensorXRayIntegral, add_apply, smul_apply, smul_eq_mul, add_div, mul_div_assoc]
    rw [intervalIntegral.integral_add (hint_h.const_mul ε) hint_r,
      intervalIntegral.integral_const_mul]
  set I_h := sym2TensorXRayIntegral n h c₀.γ c₀.γ'
  set d₀ := radialBdryDist n R x y
  have habs_le : ∀ η > 0, |I_h| ≤ (2 + M_v / c_n) * η := by
    intro η hη
    obtain ⟨ε₁, hε₁, hrem₁⟩ := hrem_o η hη
    obtain ⟨ε₂, hε₂, hdist₂⟩ := hdist_ge η hη
    set m := min ε₀ (min ε₁ ε₂)
    have hm_pos : 0 < m := lt_min hε₀ (lt_min hε₁ hε₂)
    set ε := m / 2
    have hε_pos : 0 < ε := half_pos hm_pos
    have hε_lt0 : ε < ε₀ := (half_lt_self hm_pos).trans_le (min_le_left _ _)
    have hε_lt1 : ε < ε₁ :=
      (half_lt_self hm_pos).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hε_lt2 : ε < ε₂ :=
      (half_lt_self hm_pos).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hstep : ∀ s : ℝ, |s| = ε →
        -2 * η * ε ≤ s * I_h + sym2TensorXRayIntegral n (rem s) c₀.γ c₀.γ' := by
      intro s hs
      have hs0 : 0 < |s| := hs.symm ▸ hε_pos
      have hs_c : ContinuousOn (fun z => s • h z + rem s z) (Metric.closedBall 0 R) :=
        continuousOn_bilin_add ((continuousOn_const (c := s)).smul hh_c) (hrem_c s)
      have hup := riemBdryDist_add_le_concavity hn_c hn_pos hs_c
        (hpsd' s (hs.symm ▸ hε_lt0)) c₀ hmin
      have hlo := hdist₂ s hs0 (hs.symm ▸ hε_lt2)
      rw [hI_lin s] at hup
      rw [hs] at hlo
      set D_s := riemBdryDist (fun z => conformalMetric n z + (s • h z + rem s z)) R x y
      set I_r := sym2TensorXRayIntegral n (rem s) c₀.γ c₀.γ'
      change D_s ≤ d₀ + (1 / 2) * (s * I_h + I_r) at hup
      change d₀ - η * ε ≤ D_s at hlo
      linarith
    set Irp := sym2TensorXRayIntegral n (rem ε) c₀.γ c₀.γ'
    set Irm := sym2TensorXRayIntegral n (rem (-ε)) c₀.γ c₀.γ'
    have hp : -2 * η * ε ≤ ε * I_h + Irp := hstep ε (abs_of_pos hε_pos)
    have hm : -2 * η * ε ≤ -ε * I_h + Irm := hstep (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
    have hrp : |Irp| ≤ (η * ε) * M_v / c_n :=
      hI_rem_bd ε (η * ε) (by positivity) fun z hz => by
        simpa [abs_of_pos hε_pos] using hrem₁ ε (by rwa [abs_of_pos hε_pos])
          (by rwa [abs_of_pos hε_pos]) z hz
    have hrm : |Irm| ≤ (η * ε) * M_v / c_n :=
      hI_rem_bd (-ε) (η * ε) (by positivity) fun z hz => by
        simpa [abs_neg, abs_of_pos hε_pos] using hrem₁ (-ε)
          (by rwa [abs_neg, abs_of_pos hε_pos]) (by rwa [abs_neg, abs_of_pos hε_pos]) z hz
    have hrp' : Irp ≤ (η * ε) * M_v / c_n := (abs_le.1 hrp).2
    have hrm' : Irm ≤ (η * ε) * M_v / c_n := (abs_le.1 hrm).2
    have hrew : (η * ε) * M_v / c_n = (M_v / c_n) * η * ε := by ring
    have h1 : -(2 + M_v / c_n) * η * ε ≤ ε * I_h := by linarith
    have h2 : ε * I_h ≤ (2 + M_v / c_n) * η * ε := by linarith
    rw [abs_le]
    exact ⟨by nlinarith, by nlinarith⟩
  by_contra hne
  have hpos : 0 < |I_h| := abs_pos.2 hne
  have hC_pos : 0 < 2 + M_v / c_n := by positivity
  have hcontr := habs_le (|I_h| / (2 * (2 + M_v / c_n))) (by positivity)
  have hsim : (2 + M_v / c_n) * (|I_h| / (2 * (2 + M_v / c_n))) = |I_h| / 2 := by
    field_simp [hC_pos.ne']
  linarith

/-- **CROWN JEWEL 1 — Unconditional 3D Non-Radial Deformation Boundary Rigidity, Linearized
(the conclusion is about the first variation `h` of the family only), Around Arbitrary-Amplitude
Curved Herglotz Metrics (True `S²_R × S²_R` Boundary Data!):**
Let `g₀ = n(‖x‖)² |dx|²` be ANY arbitrary-amplitude `C²` simple Herglotz radial metric on
`B_R ⊂ ℝ³`, let `h` be ANY `C²` symmetric 2-tensor on `closedBall 0 R`, and let
`g_ε = g₀ + ε h + rem ε` be ANY non-radial nonlinear metric family with `‖rem ε‖_{C⁰} = o(|ε|)`
satisfying the one-sided boundary-distance preservation `d_{g_ε}(x, y) ≥ d_{g₀}(x, y) - o(|ε|)`
for all `x, y ∈ Metric.sphere 0 R` (in particular ANY boundary-isometric family `d_{g_ε} = d_{g₀}`).
Then `h` is unconditionally a conformal Lie derivative `h = L_v g₀` on `closedBall 0 R \ {0}`
for a vector field `v`, `C¹` on `closedBall 0 R \ {0}` with no condition at `0`, vanishing on
`Metric.sphere 0 R` — with ZERO geodesic-ODE or
non-conjugacy hypothesis! -/
theorem nonradial_nonlinear_deformation_boundary_rigidity_3D {n : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {rem : ℝ → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R) (hh : IsC2Sym2TensorOnBall h Dh D2h R)
    (hrem_c : ∀ ε, ContinuousOn (rem ε) (Metric.closedBall 0 R))
    (hpsd : ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3),
        0 ≤ conformalMetric n z v v + (ε • h z + rem ε z) v v)
    (hrem_o : ∀ η > 0, ∃ ε₁ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₁ →
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ‖rem ε z‖ ≤ η * |ε|)
    (hdist_ge : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ η > 0, ∃ ε₂ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₂ →
        radialBdryDist n R x y - η * |ε| ≤
          riemBdryDist (fun z => conformalMetric n z + (ε • h z + rem ε z)) R x y) :
    ∃ (n' : ℝ → ℝ)
      (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      (∀ r ∈ Ioo 0 R, HasDerivAt n (n' r) r) ∧
      ContinuousOn v (Metric.closedBall 0 R \ {0}) ∧
      ContinuousOn Dv (Metric.closedBall 0 R \ {0}) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, HasFDerivAt v (Dv x) x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, v x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
        ∀ u w : EuclideanSpace ℝ (Fin 3), h x u w = conformalLieDeriv n n' v Dv x u w) := by
  have hn_c := hH.simple.cont
  have hn_pos := herglotz_index_pos_on_Icc hR hH
  refine curved_herglotz_sym2Tensor_bdry_xray_rigidity_3D hR hH hh ?_
  intro x hx y hy c hmin
  exact nonradial_deformation_xray_vanish hn_c hn_pos hh.cont_h hrem_c hpsd hrem_o
    (hdist_ge x hx y hy) c hmin

/-- Concrete arbitrary-amplitude strongly curved 3D witness for Crown Jewel 1:
for `n(r) = quadIndex 1 10 r = 1 + 10 r²` on `B_R ⊂ ℝ³` (`R > 0`, NOT near flat!),
any boundary-distance-preserving non-radial deformation `g_ε = g₀ + ε h + o(|ε|)` has
`h = L_v g₀` on `closedBall 0 R \ {0}` with `v|_{S²_R} = 0`. -/
theorem quadIndex_nonradial_deformation_rigidity_3D_example {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {rem : ℝ → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R) (hh : IsC2Sym2TensorOnBall h Dh D2h R)
    (hrem_c : ∀ ε, ContinuousOn (rem ε) (Metric.closedBall 0 R))
    (hpsd : ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3),
        0 ≤ conformalMetric (quadIndex 1 10) z v v + (ε • h z + rem ε z) v v)
    (hrem_o : ∀ η > 0, ∃ ε₁ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₁ →
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ‖rem ε z‖ ≤ η * |ε|)
    (hdist_eq : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∃ ε₂ > 0, ∀ ε : ℝ, |ε| < ε₂ →
        riemBdryDist (fun z => conformalMetric (quadIndex 1 10) z + (ε • h z + rem ε z)) R x y =
          radialBdryDist (quadIndex 1 10) R x y) :
    ∃ (n' : ℝ → ℝ)
      (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      (∀ r ∈ Ioo 0 R, HasDerivAt (quadIndex 1 10) (n' r) r) ∧
      ContinuousOn v (Metric.closedBall 0 R \ {0}) ∧
      ContinuousOn Dv (Metric.closedBall 0 R \ {0}) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, HasFDerivAt v (Dv x) x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, v x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
        ∀ u w : EuclideanSpace ℝ (Fin 3),
          h x u w = conformalLieDeriv (quadIndex 1 10) n' v Dv x u w) := by
  refine nonradial_nonlinear_deformation_boundary_rigidity_3D hR
    (quadIndex_isC2SimpleHerglotzRadial hR one_pos (by norm_num)) hh hrem_c hpsd hrem_o ?_
  intro x hx y hy η hη
  obtain ⟨ε₂, hε₂, heq⟩ := hdist_eq x hx y hy
  exact ⟨ε₂, hε₂, fun ε _ hε => by rw [heq ε hε]; linarith [mul_nonneg hη.le (abs_nonneg ε)]⟩

/-! ## Section 4: Non-Radial Geodesic ODE, Koszul Formula, Gauss Lemma & Grönwall Stability -/

omit [CompleteSpace V] in
/-- The Koszul 1-form `K_g(x, v)(w) = Dg(x)(v, w)(v) - (1/2) Dg(x)(v, v)(w)` encoding the
Levi-Civita connection `g(x)(Γ_g(x, v), w) = K_g(x, v)(w)` in coordinate-free Euclidean form. -/
noncomputable def koszulForm (Dg : V → V → V → V →L[ℝ] ℝ) (x v w : V) : ℝ :=
  Dg x v w v - (1 / 2) * Dg x v v w

/-- A `C²` curve `(γ, γ', γ'')` in `Metric.closedBall 0 R` solving the general non-radial
Riemannian geodesic Euler–Lagrange equation `g(γ t)(γ'' t, w) + K_g(γ t, γ' t)(w) = 0`. -/
structure IsNonRadialGeodesic
    (g : V → V →L[ℝ] V →L[ℝ] ℝ) (Dg : V → V → V → V →L[ℝ] ℝ)
    (γ γ' γ'' : ℝ → V) (R : ℝ) : Prop where
  in_ball : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ R
  hasDeriv_γ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t
  hasDeriv_γ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ' (γ'' t) (Icc 0 1) t
  cont_γ' : ContinuousOn γ' (Icc 0 1)
  cont_γ'' : ContinuousOn γ'' (Icc 0 1)
  ode : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : V,
    g (γ t) (γ'' t) w + koszulForm Dg (γ t) (γ' t) w = 0

omit [CompleteSpace V] in
/-- Product-chain rule for the bilinear pairing `t ↦ g(γ t)(u t, w t)` along a `C¹` curve `γ`
and `C¹` vector fields `u, w`. -/
theorem hasDerivWithinAt_metric_eval {R : ℝ}
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {Dg : V → V → V → V →L[ℝ] ℝ}
    {γ γ' u u' w w' : ℝ → V} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : V) R, ∀ a b : V,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hγ_ball : ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s‖ ≤ R)
    (hγ_d : HasDerivWithinAt γ (γ' t) (Icc 0 1) t)
    (hu_d : HasDerivWithinAt u (u' t) (Icc 0 1) t)
    (hw_d : HasDerivWithinAt w (w' t) (Icc 0 1) t) :
    HasDerivWithinAt (fun s => g (γ s) (u s) (w s))
      (Dg (γ t) (u t) (w t) (γ' t) + g (γ t) (u' t) (w t) + g (γ t) (u t) (w' t))
      (Icc 0 1) t := by
  have hmaps : MapsTo γ (Icc 0 1) (Metric.closedBall 0 R) :=
    fun s hs => by simpa [Metric.mem_closedBall, dist_zero_right] using hγ_ball s hs
  have h1 : HasDerivWithinAt (fun s => g (γ s) (u t) (w t))
      (Dg (γ t) (u t) (w t) (γ' t)) (Icc 0 1) t :=
    (hg_d (γ t) (hmaps ht) (u t) (w t)).comp_hasDerivWithinAt t hγ_d hmaps
  have hγ_cont : ContinuousWithinAt γ (Icc 0 1) t := hγ_d.continuousWithinAt
  have hg_cont : ContinuousWithinAt (fun s => g (γ s)) (Icc 0 1) t :=
    (hg_c (γ t) (hmaps ht)).comp hγ_cont hmaps
  have hu_cont : ContinuousWithinAt u (Icc 0 1) t := hu_d.continuousWithinAt
  have hw_cont : ContinuousWithinAt w (Icc 0 1) t := hw_d.continuousWithinAt
  have hsub_nhds : 𝓝[Icc (0 : ℝ) 1 \ {t}] t ≤ 𝓝[Icc (0 : ℝ) 1] t :=
    nhdsWithin_mono t Set.sdiff_subset
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h2 : Tendsto (fun s => (s - t)⁻¹ * g (γ s) (u s - u t) (w t))
      (𝓝[Icc 0 1 \ {t}] t) (𝓝 (g (γ t) (u' t) (w t))) := by
    have hgu : Tendsto (fun s => g (γ s) (slope u t s) (w t))
        (𝓝[Icc 0 1 \ {t}] t) (𝓝 (g (γ t) (u' t) (w t))) := by
      have hg_t : Tendsto (fun s => g (γ s)) (𝓝[Icc (0 : ℝ) 1 \ {t}] t) (𝓝 (g (γ t))) :=
        hg_cont.tendsto.mono_left hsub_nhds
      have hsl := hasDerivWithinAt_iff_tendsto_slope.1 hu_d
      have h1_t : Tendsto (fun s => g (γ s) (slope u t s))
          (𝓝[Icc (0 : ℝ) 1 \ {t}] t) (𝓝 (g (γ t) (u' t))) :=
        ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := V →L[ℝ] ℝ)).continuous.tendsto _).comp
          (hg_t.prodMk_nhds hsl)
      exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := ℝ)).continuous.tendsto _).comp
        (h1_t.prodMk_nhds tendsto_const_nhds)
    refine hgu.congr fun s => ?_
    simp [slope_def_module, map_smul, smul_eq_mul]
  have h3 : Tendsto (fun s => (s - t)⁻¹ * g (γ s) (u s) (w s - w t))
      (𝓝[Icc 0 1 \ {t}] t) (𝓝 (g (γ t) (u t) (w' t))) := by
    have hgw : Tendsto (fun s => g (γ s) (u s) (slope w t s))
        (𝓝[Icc 0 1 \ {t}] t) (𝓝 (g (γ t) (u t) (w' t))) := by
      have hg_t : Tendsto (fun s => g (γ s)) (𝓝[Icc (0 : ℝ) 1 \ {t}] t) (𝓝 (g (γ t))) :=
        hg_cont.tendsto.mono_left hsub_nhds
      have hu_t : Tendsto u (𝓝[Icc (0 : ℝ) 1 \ {t}] t) (𝓝 (u t)) :=
        hu_cont.tendsto.mono_left hsub_nhds
      have hsl := hasDerivWithinAt_iff_tendsto_slope.1 hw_d
      have h1_t : Tendsto (fun s => g (γ s) (u s))
          (𝓝[Icc (0 : ℝ) 1 \ {t}] t) (𝓝 (g (γ t) (u t))) :=
        ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := V →L[ℝ] ℝ)).continuous.tendsto _).comp
          (hg_t.prodMk_nhds hu_t)
      exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := ℝ)).continuous.tendsto _).comp
        (h1_t.prodMk_nhds hsl)
    refine hgw.congr fun s => ?_
    simp [slope_def_module, map_smul, smul_eq_mul]
  have h1' := hasDerivWithinAt_iff_tendsto_slope.1 h1
  refine ((h1'.add h2).add h3).congr fun s => ?_
  simp only [slope_def_field, map_sub, sub_apply]
  ring

omit [CompleteSpace V] in
/-- **Exact Conservation of Riemannian Speed Along Every Non-Radial Geodesic:**
For any non-radial geodesic `(γ, γ', γ'')` of a `C¹` symmetric metric `g`, the squared speed
`g(γ t)(γ' t, γ' t)` is identically constant on `[0, 1]`. -/
theorem IsNonRadialGeodesic.speed_const {R : ℝ}
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {Dg : V → V → V → V →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → V}
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : V) R, ∀ u w : V, g x u w = g x w u)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : V) R, ∀ a b : V,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hgeo : IsNonRadialGeodesic g Dg γ γ' γ'' R) :
    ∀ t ∈ Icc (0 : ℝ) 1, g (γ t) (γ' t) (γ' t) = g (γ 0) (γ' 0) (γ' 0) := by
  have hderiv0 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => g (γ s) (γ' s) (γ' s)) 0 (Icc 0 1) t := by
    intro t ht
    have hd := hasDerivWithinAt_metric_eval ht hg_c hg_d hgeo.in_ball
      (hgeo.hasDeriv_γ t ht) (hgeo.hasDeriv_γ' t ht) (hgeo.hasDeriv_γ' t ht)
    have hzt : γ t ∈ Metric.closedBall (0 : V) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hgeo.in_ball t ht
    have hode := hgeo.ode t ht (γ' t)
    have hzero : Dg (γ t) (γ' t) (γ' t) (γ' t) + g (γ t) (γ'' t) (γ' t) +
        g (γ t) (γ' t) (γ'' t) = 0 := by
      rw [hg_symm _ hzt (γ' t) (γ'' t)]
      simp only [koszulForm] at hode
      linarith
    rwa [hzero] at hd
  intro t ht
  exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun s hs => (hderiv0 s hs).differentiableWithinAt)
    (fun s hs => by
      have := (hderiv0 s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
      simp [this])
    ht ⟨le_rfl, zero_le_one⟩

omit [CompleteSpace V] in
/-- **Exact First Variation of Non-Radial Riemannian Energy (Gauss Lemma):**
Along any non-radial geodesic `(γ, γ', γ'')` and any `C¹` variation field `(η, η')`:
`∫₀¹ (g(γ t)(γ' t, η' t) + (1/2) Dg(γ t)(γ' t, γ' t)(η t)) dt =`
`g(γ 1)(γ' 1, η 1) - g(γ 0)(γ' 0, η 0)`. -/
theorem nonradial_geodesic_first_variation_energy {R : ℝ}
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {Dg : V → V → V → V →L[ℝ] ℝ}
    {γ γ' γ'' η η' : ℝ → V}
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : V) R, ∀ a b : V,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hgeo : IsNonRadialGeodesic g Dg γ γ' γ'' R)
    (hη_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt η (η' t) (Icc 0 1) t)
    (hη'_c : ContinuousOn η' (Icc 0 1))
    (hDg_int : IntervalIntegrable
      (fun t => Dg (γ t) (γ' t) (γ' t) (η t)) volume 0 1) :
    ∫ t in (0 : ℝ)..1,
      (g (γ t) (γ' t) (η' t) + (1 / 2) * Dg (γ t) (γ' t) (γ' t) (η t)) =
      g (γ 1) (γ' 1) (η 1) - g (γ 0) (γ' 0) (η 0) := by
  have hγ_c : ContinuousOn γ (Icc 0 1) :=
    fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt
  have hmaps : MapsTo γ (Icc 0 1) (Metric.closedBall 0 R) :=
    fun t ht => by simpa [Metric.mem_closedBall, dist_zero_right] using hgeo.in_ball t ht
  have hF_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => g (γ s) (γ' s) (η s))
        (g (γ t) (γ' t) (η' t) + (1 / 2) * Dg (γ t) (γ' t) (γ' t) (η t)) (Icc 0 1) t := by
    intro t ht
    have hd := hasDerivWithinAt_metric_eval ht hg_c hg_d hgeo.in_ball
      (hgeo.hasDeriv_γ t ht) (hgeo.hasDeriv_γ' t ht) (hη_d t ht)
    have hode := hgeo.ode t ht (η t)
    simp only [koszulForm] at hode
    have heq : Dg (γ t) (γ' t) (η t) (γ' t) + g (γ t) (γ'' t) (η t) + g (γ t) (γ' t) (η' t) =
        g (γ t) (γ' t) (η' t) + (1 / 2) * Dg (γ t) (γ' t) (γ' t) (η t) := by linarith
    rwa [heq] at hd
  have h1_int : IntervalIntegrable (fun t => g (γ t) (γ' t) (η' t)) volume 0 1 :=
    (((hg_c.comp hγ_c hmaps).clm_apply hgeo.cont_γ').clm_apply hη'_c).intervalIntegrable_of_Icc
      zero_le_one
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun s => g (γ s) (γ' s) (η s)) zero_le_one
    (fun t ht => (hF_d t ht).continuousWithinAt)
    (fun t ht => (hF_d t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (h1_int.add (hDg_int.const_mul (1 / 2)))

omit [CompleteSpace V] in
/-- **Coordinate-Free Metric `C¹` → Christoffel Perturbation Bound:**
If `g₀, g₁` are `c₀`-coercive at `x` and `Γ₀, Γ₁` satisfy the Levi-Civita Koszul identity
`g_i x (Γ_i x v) w = koszulForm Dg_i x v w`, then without matrix inversion:
`‖Γ₁ x v - Γ₀ x v‖ ≤ c₀⁻¹ * ((3/2) * M_ΔDg * ‖v‖² + M_Δg * ‖Γ₀ x v‖)`. -/
theorem christoffel_sub_norm_le {c₀ M_Δg M_ΔDg : ℝ} {x v : V}
    {g₀ g₁ : V → V →L[ℝ] V →L[ℝ] ℝ}
    {Dg₀ Dg₁ : V → V → V → V →L[ℝ] ℝ}
    {Γ₀ Γ₁ : V → V → V}
    (hc₀ : 0 < c₀)
    (hg₁_lo : ∀ w : V, c₀ * ‖w‖ ^ 2 ≤ g₁ x w w)
    (hΓ₀ : ∀ w : V, g₀ x (Γ₀ x v) w = koszulForm Dg₀ x v w)
    (hΓ₁ : ∀ w : V, g₁ x (Γ₁ x v) w = koszulForm Dg₁ x v w)
    (hΔg : ∀ u w : V, |g₁ x u w - g₀ x u w| ≤ M_Δg * ‖u‖ * ‖w‖)
    (hΔDg : ∀ a b d : V, |Dg₁ x a b d - Dg₀ x a b d| ≤ M_ΔDg * ‖a‖ * ‖b‖ * ‖d‖) :
    ‖Γ₁ x v - Γ₀ x v‖ ≤ c₀⁻¹ * ((3 / 2) * M_ΔDg * ‖v‖ ^ 2 + M_Δg * ‖Γ₀ x v‖) := by
  set w := Γ₁ x v - Γ₀ x v
  by_cases hw : w = 0
  · have hM1 : 0 ≤ M_ΔDg * ‖v‖ ^ 2 := by
      by_cases hv : v = 0
      · simp [hv]
      · have hv3 : 0 < ‖v‖ ^ 3 := pow_pos (norm_pos_iff.2 hv) 3
        have hnn : 0 ≤ M_ΔDg * ‖v‖ ^ 3 := by
          calc (0 : ℝ) ≤ |Dg₁ x v v v - Dg₀ x v v v| := abs_nonneg _
            _ ≤ M_ΔDg * ‖v‖ * ‖v‖ * ‖v‖ := hΔDg v v v
            _ = M_ΔDg * ‖v‖ ^ 3 := by ring
        have hMnn : 0 ≤ M_ΔDg := nonneg_of_mul_nonneg_left hnn hv3
        positivity
    have hM2 : 0 ≤ M_Δg * ‖Γ₀ x v‖ := by
      by_cases hG : Γ₀ x v = 0
      · simp [hG]
      · have hG2 : 0 < ‖Γ₀ x v‖ ^ 2 := pow_pos (norm_pos_iff.2 hG) 2
        have hnn : 0 ≤ M_Δg * ‖Γ₀ x v‖ ^ 2 := by
          calc (0 : ℝ) ≤ |g₁ x (Γ₀ x v) (Γ₀ x v) - g₀ x (Γ₀ x v) (Γ₀ x v)| := abs_nonneg _
            _ ≤ M_Δg * ‖Γ₀ x v‖ * ‖Γ₀ x v‖ := hΔg _ _
            _ = M_Δg * ‖Γ₀ x v‖ ^ 2 := by ring
        have hMnn : 0 ≤ M_Δg := nonneg_of_mul_nonneg_left hnn hG2
        positivity
    rw [hw, norm_zero]
    have hM1' : 0 ≤ (3 / 2) * M_ΔDg * ‖v‖ ^ 2 := by nlinarith
    exact mul_nonneg (inv_nonneg.2 hc₀.le) (add_nonneg hM1' hM2)
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hid : g₁ x w w =
        (Dg₁ x v w v - Dg₀ x v w v) - (1 / 2) * (Dg₁ x v v w - Dg₀ x v v w) -
          (g₁ x (Γ₀ x v) w - g₀ x (Γ₀ x v) w) := by
      have h1 := hΓ₁ w
      have h0 := hΓ₀ w
      have hsub : g₁ x w w = g₁ x (Γ₁ x v) w - g₁ x (Γ₀ x v) w := by
        rw [show g₁ x w = g₁ x (Γ₁ x v) - g₁ x (Γ₀ x v) from map_sub (g₁ x) (Γ₁ x v) (Γ₀ x v),
          sub_apply]
      rw [hsub, h1, h0]
      simp only [koszulForm]
      ring
    have hub : g₁ x w w ≤ ((3 / 2) * M_ΔDg * ‖v‖ ^ 2 + M_Δg * ‖Γ₀ x v‖) * ‖w‖ := by
      have ha1 := (abs_le.1 (hΔDg v w v)).2
      have ha2 := (abs_le.1 (hΔDg v v w)).1
      have ha3 := (abs_le.1 (hΔg (Γ₀ x v) w)).1
      rw [hid]
      nlinarith
    have hlo := hg₁_lo w
    rw [← inv_mul_le_iff₀ (inv_pos.2 hc₀), inv_inv]
    nlinarith [hw_pos]

omit [CompleteSpace V] in
/-- **Non-Radial 3D Geodesic ODE Grönwall `C¹` Trajectory Stability:**
If `γ₀, γ₁` solve the general non-radial geodesic ODEs `γ_i'' + Γ_i(γ_i, γ_i') = 0` on `[0, 1]`,
`Γ₀` is Lipschitz along `(γ₀, γ₀')` with constant `L_Γ`, and
`‖Γ₁(γ₁ t, γ₁' t) - Γ₀(γ₁ t, γ₁' t)‖ ≤ ε_Γ`, then for every `t ∈ [0, 1]`:
`max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖ ≤`
`gronwallBound (max ‖γ₁ 0 - γ₀ 0‖ ‖γ₁' 0 - γ₀' 0‖) (max 1 L_Γ) ε_Γ t`. -/
theorem nonradial_geodesic_gronwall_stability
    {γ₀ γ₀' γ₀'' γ₁ γ₁' γ₁'' : ℝ → V}
    {Γ₀ Γ₁ : V → V → V} {L_Γ ε_Γ : ℝ}
    (hγ₀_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₀ (γ₀' t) (Icc 0 1) t)
    (hγ₀'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₀' (γ₀'' t) (Icc 0 1) t)
    (hγ₁_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁ (γ₁' t) (Icc 0 1) t)
    (hγ₁'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁' (γ₁'' t) (Icc 0 1) t)
    (hode₀ : ∀ t ∈ Icc (0 : ℝ) 1, γ₀'' t + Γ₀ (γ₀ t) (γ₀' t) = 0)
    (hode₁ : ∀ t ∈ Icc (0 : ℝ) 1, γ₁'' t + Γ₁ (γ₁ t) (γ₁' t) = 0)
    (hLip : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Γ₀ (γ₁ t) (γ₁' t) - Γ₀ (γ₀ t) (γ₀' t)‖ ≤ L_Γ * max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖)
    (hΔΓ : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Γ₁ (γ₁ t) (γ₁' t) - Γ₀ (γ₁ t) (γ₁' t)‖ ≤ ε_Γ)
    (hε_nn : 0 ≤ ε_Γ) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖ ≤
        gronwallBound (max ‖γ₁ 0 - γ₀ 0‖ ‖γ₁' 0 - γ₀' 0‖) (max 1 L_Γ) ε_Γ t := by
  let Z : ℝ → V × V := fun t => (γ₁ t - γ₀ t, γ₁' t - γ₀' t)
  let Z' : ℝ → V × V := fun t => (γ₁' t - γ₀' t, γ₁'' t - γ₀'' t)
  have hZ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Z (Z' t) (Icc 0 1) t := fun t ht =>
    ((hγ₁_d t ht).sub (hγ₀_d t ht)).prodMk ((hγ₁'_d t ht).sub (hγ₀'_d t ht))
  have hZ_c : ContinuousOn Z (Icc 0 1) := fun t ht => (hZ_d t ht).continuousWithinAt
  have hZ_r : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt Z (Z' t) (Ici t) t := by
    intro t ht
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t := by
      rw [mem_nhdsWithin]
      refine ⟨Ioo (t - 1) 1, isOpen_Ioo, ⟨by linarith, ht.2⟩, ?_⟩
      intro s hs
      exact ⟨ht.1.trans hs.2, hs.1.2.le⟩
    exact ((hZ_d t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds)
  have hbd : ∀ t ∈ Ico (0 : ℝ) 1, ‖Z' t‖ ≤ max 1 L_Γ * ‖Z t‖ + ε_Γ := by
    intro t ht
    have htI := Ico_subset_Icc_self ht
    rw [Prod.norm_def, Prod.norm_def]
    dsimp only [Z, Z']
    refine max_le ?_ ?_
    · have h1 : (1 : ℝ) ≤ max 1 L_Γ := le_max_left _ _
      have h2 : ‖γ₁' t - γ₀' t‖ ≤ max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖ := le_max_right _ _
      have hnn : 0 ≤ max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖ :=
        (norm_nonneg _).trans (le_max_left _ _)
      nlinarith
    · have heq : γ₁'' t - γ₀'' t =
          -(Γ₁ (γ₁ t) (γ₁' t) - Γ₀ (γ₁ t) (γ₁' t)) -
            (Γ₀ (γ₁ t) (γ₁' t) - Γ₀ (γ₀ t) (γ₀' t)) := by
        have h0 := eq_neg_of_add_eq_zero_left (hode₀ t htI)
        have h1 := eq_neg_of_add_eq_zero_left (hode₁ t htI)
        rw [h0, h1]; abel
      rw [heq]
      calc ‖-(Γ₁ (γ₁ t) (γ₁' t) - Γ₀ (γ₁ t) (γ₁' t)) -
              (Γ₀ (γ₁ t) (γ₁' t) - Γ₀ (γ₀ t) (γ₀' t))‖
          ≤ ‖-(Γ₁ (γ₁ t) (γ₁' t) - Γ₀ (γ₁ t) (γ₁' t))‖ +
            ‖Γ₀ (γ₁ t) (γ₁' t) - Γ₀ (γ₀ t) (γ₀' t)‖ := norm_sub_le _ _
        _ = ‖Γ₁ (γ₁ t) (γ₁' t) - Γ₀ (γ₁ t) (γ₁' t)‖ +
            ‖Γ₀ (γ₁ t) (γ₁' t) - Γ₀ (γ₀ t) (γ₀' t)‖ := by rw [norm_neg]
        _ ≤ ε_Γ + L_Γ * max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖ := add_le_add (hΔΓ t htI) (hLip t htI)
        _ ≤ max 1 L_Γ * max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖ + ε_Γ := by
            have hL : L_Γ ≤ max 1 L_Γ := le_max_right _ _
            have hnn : 0 ≤ max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖ :=
              (norm_nonneg _).trans (le_max_left _ _)
            nlinarith
  intro t ht
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (δ := max ‖γ₁ 0 - γ₀ 0‖ ‖γ₁' 0 - γ₀' 0‖) hZ_c hZ_r
    (by simp [Z, Prod.norm_def]) hbd t ht
  simpa [Z, Prod.norm_def] using hgr

/-! ## Section 5: CROWN JEWEL 2 — Two-Sided Stefanov–Uhlmann Quadratic Pseudolinearization,
`#1500` (`D16g`) Fusion Theorem, & Local Nonlinear Contraction Closure -/

omit [CompleteSpace V] in
/-- Elementary Lipschitz bound for `I₂(h)(c₁) - I₂(h)(c₀)` under `C¹` curve perturbation
`max ‖c₁.γ t - c₀.γ t‖ ‖c₁.γ' t - c₀.γ' t‖ ≤ δ_c`. -/
theorem sym2TensorXRayIntegral_sub_le {n : ℝ → ℝ} {R c_n L_n M_h M_Dh v₀ V₀ δ_c : ℝ}
    {x y : V} {h : V → V →L[ℝ] V →L[ℝ] ℝ} {Dh : V → V → V → V →L[ℝ] ℝ}
    (hcn : 0 < c_n) (hv₀ : 0 < v₀) (hLn : 0 ≤ L_n) (hMh_nn : 0 ≤ M_h) (hMDh_nn : 0 ≤ M_Dh)
    (hδc_nn : 0 ≤ δ_c)
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_lo : ∀ r ∈ Icc 0 R, c_n ≤ n r)
    (hn_lip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |n r₁ - n r₂| ≤ L_n * |r₁ - r₂|)
    (hh_c : ContinuousOn h (Metric.closedBall 0 R))
    (hh_bd : ∀ z ∈ Metric.closedBall (0 : V) R, ‖h z‖ ≤ M_h)
    (hh_d : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ u w : V,
      HasFDerivWithinAt (fun p => h p u w) (Dh z u w) (Metric.closedBall 0 R) z)
    (hDh_bd : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ u w : V,
      ‖Dh z u w‖ ≤ M_Dh * ‖u‖ * ‖w‖)
    (c₀ c₁ : AdmissibleRadialCurve R x y)
    (hv₀_bd : ∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₀.γ' t‖ ∧ ‖c₀.γ' t‖ ≤ V₀)
    (hv₁_bd : ∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₁.γ' t‖ ∧ ‖c₁.γ' t‖ ≤ V₀)
    (hclose : ∀ t ∈ Icc (0 : ℝ) 1,
      max ‖c₁.γ t - c₀.γ t‖ ‖c₁.γ' t - c₀.γ' t‖ ≤ δ_c) :
    |sym2TensorXRayIntegral n h c₁.γ c₁.γ' - sym2TensorXRayIntegral n h c₀.γ c₀.γ'| ≤
      ((V₀ / c_n) * M_Dh +
        ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
          V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * δ_c := by
  have hn_pos : ∀ r ∈ Icc 0 R, 0 < n r := fun r hr => lt_of_lt_of_le hcn (hn_lo r hr)
  have hV₀_pos : 0 < V₀ :=
    lt_of_lt_of_le hv₀ ((hv₀_bd 0 ⟨le_rfl, zero_le_one⟩).1.trans (hv₀_bd 0 ⟨le_rfl, zero_le_one⟩).2)
  have hint₁ := sym2TensorXRayIntegrand_intervalIntegrable hn_c hn_pos hh_c c₁
  have hint₀ := sym2TensorXRayIntegrand_intervalIntegrable hn_c hn_pos hh_c c₀
  rw [sym2TensorXRayIntegral, sym2TensorXRayIntegral, ← intervalIntegral.integral_sub hint₁ hint₀]
  set C := (V₀ / c_n) * M_Dh +
    ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
      V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)
  have hC_nn : 0 ≤ C := by positivity
  calc |∫ t in (0 : ℝ)..1,
          (h (c₁.γ t) (c₁.γ' t) (c₁.γ' t) / (n ‖c₁.γ t‖ * ‖c₁.γ' t‖) -
            h (c₀.γ t) (c₀.γ' t) (c₀.γ' t) / (n ‖c₀.γ t‖ * ‖c₀.γ' t‖))|
      = ‖∫ t in (0 : ℝ)..1,
          (h (c₁.γ t) (c₁.γ' t) (c₁.γ' t) / (n ‖c₁.γ t‖ * ‖c₁.γ' t‖) -
            h (c₀.γ t) (c₀.γ' t) (c₀.γ' t) / (n ‖c₀.γ t‖ * ‖c₀.γ' t‖))‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ (C * δ_c) * |1 - (0 : ℝ)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
        have htI : t ∈ Icc (0 : ℝ) 1 := by
          rw [Set.uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
        rw [Real.norm_eq_abs]
        set x₁ := c₁.γ t; set x₀ := c₀.γ t
        set u₁ := c₁.γ' t; set u₀ := c₀.γ' t
        have hx₁_m : x₁ ∈ Metric.closedBall (0 : V) R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using c₁.in_ball t htI
        have hx₀_m : x₀ ∈ Metric.closedBall (0 : V) R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using c₀.in_ball t htI
        have hn₁_ge : c_n ≤ n ‖x₁‖ := hn_lo _ ⟨norm_nonneg _, c₁.in_ball t htI⟩
        have hn₀_ge : c_n ≤ n ‖x₀‖ := hn_lo _ ⟨norm_nonneg _, c₀.in_ball t htI⟩
        have hn₁_pos : 0 < n ‖x₁‖ := lt_of_lt_of_le hcn hn₁_ge
        have hn₀_pos : 0 < n ‖x₀‖ := lt_of_lt_of_le hcn hn₀_ge
        obtain ⟨hu₀_lo, hu₀_hi⟩ := hv₀_bd t htI
        obtain ⟨hu₁_lo, hu₁_hi⟩ := hv₁_bd t htI
        change v₀ ≤ ‖u₀‖ at hu₀_lo; change ‖u₀‖ ≤ V₀ at hu₀_hi
        change v₀ ≤ ‖u₁‖ at hu₁_lo; change ‖u₁‖ ≤ V₀ at hu₁_hi
        have hu₀_pos : 0 < ‖u₀‖ := lt_of_lt_of_le hv₀ hu₀_lo
        have hu₁_pos : 0 < ‖u₁‖ := lt_of_lt_of_le hv₀ hu₁_lo
        have hdx : ‖x₁ - x₀‖ ≤ δ_c := (le_max_left _ _).trans (hclose t htI)
        have hdu : ‖u₁ - u₀‖ ≤ δ_c := (le_max_right _ _).trans (hclose t htI)
        -- Step A: |h(x₁)(u₁, u₁) - h(x₀)(u₁, u₁)| ≤ M_Dh * ‖u₁‖² * ‖x₁ - x₀‖ via MVT on closedBall
        have hMVT : |h x₁ u₁ u₁ - h x₀ u₁ u₁| ≤ M_Dh * ‖u₁‖ ^ 2 * ‖x₁ - x₀‖ := by
          have hconv := convex_closedBall (0 : V) R
          have hlip := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
            (f := fun p => h p u₁ u₁) (f' := fun p => Dh p u₁ u₁)
            (C := M_Dh * ‖u₁‖ ^ 2)
            (fun z hz => hh_d z hz u₁ u₁)
            (fun z hz => by have := hDh_bd z hz u₁ u₁; rwa [mul_assoc, ← sq] at this)
            hx₀_m hx₁_m
          simpa [Real.norm_eq_abs] using hlip
        -- Step B: |h(x₀)(u₁, u₁) - h(x₀)(u₀, u₀)| ≤ 2 * M_h * V₀ * ‖u₁ - u₀‖
        have hbil : |h x₀ u₁ u₁ - h x₀ u₀ u₀| ≤ 2 * M_h * V₀ * ‖u₁ - u₀‖ := by
          have hid : h x₀ u₁ u₁ - h x₀ u₀ u₀ =
              h x₀ (u₁ - u₀) u₁ + h x₀ u₀ (u₁ - u₀) := by
            simp [map_sub, sub_apply]
          rw [hid]
          have hh0 : ‖h x₀‖ ≤ M_h := hh_bd x₀ hx₀_m
          have ht1 : |h x₀ (u₁ - u₀) u₁| ≤ M_h * ‖u₁ - u₀‖ * ‖u₁‖ := by
            calc |h x₀ (u₁ - u₀) u₁| = ‖h x₀ (u₁ - u₀) u₁‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖h x₀ (u₁ - u₀)‖ * ‖u₁‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ (‖h x₀‖ * ‖u₁ - u₀‖) * ‖u₁‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ ≤ (M_h * ‖u₁ - u₀‖) * ‖u₁‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh0 (norm_nonneg _))
                    (norm_nonneg _)
          have ht2 : |h x₀ u₀ (u₁ - u₀)| ≤ M_h * ‖u₀‖ * ‖u₁ - u₀‖ := by
            calc |h x₀ u₀ (u₁ - u₀)| = ‖h x₀ u₀ (u₁ - u₀)‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖h x₀ u₀‖ * ‖u₁ - u₀‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ (‖h x₀‖ * ‖u₀‖) * ‖u₁ - u₀‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ ≤ (M_h * ‖u₀‖) * ‖u₁ - u₀‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh0 (norm_nonneg _))
                    (norm_nonneg _)
          calc |h x₀ (u₁ - u₀) u₁ + h x₀ u₀ (u₁ - u₀)|
              ≤ |h x₀ (u₁ - u₀) u₁| + |h x₀ u₀ (u₁ - u₀)| := abs_add_le _ _
            _ ≤ M_h * ‖u₁ - u₀‖ * ‖u₁‖ + M_h * ‖u₀‖ * ‖u₁ - u₀‖ := add_le_add ht1 ht2
            _ ≤ M_h * ‖u₁ - u₀‖ * V₀ + M_h * V₀ * ‖u₁ - u₀‖ :=
                add_le_add
                  (mul_le_mul_of_nonneg_left hu₁_hi (mul_nonneg hMh_nn (norm_nonneg _)))
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu₀_hi hMh_nn)
                    (norm_nonneg _))
            _ = 2 * M_h * V₀ * ‖u₁ - u₀‖ := by ring
        -- Step C: |h(x₀)(u₀, u₀)| ≤ M_h * ‖u₀‖²
        have hh₀_bd : |h x₀ u₀ u₀| ≤ M_h * ‖u₀‖ ^ 2 := by
          have hh0 : ‖h x₀‖ ≤ M_h := hh_bd x₀ hx₀_m
          calc |h x₀ u₀ u₀| = ‖h x₀ u₀ u₀‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖h x₀ u₀‖ * ‖u₀‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖h x₀‖ * ‖u₀‖) * ‖u₀‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ (M_h * ‖u₀‖) * ‖u₀‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh0 (norm_nonneg _))
                  (norm_nonneg _)
            _ = M_h * ‖u₀‖ ^ 2 := by ring
        -- Step D: Combine numerator & denominator differences
        set D₁ := n ‖x₁‖ * ‖u₁‖
        set D₀ := n ‖x₀‖ * ‖u₀‖
        have hD₁_pos : 0 < D₁ := mul_pos hn₁_pos hu₁_pos
        have hD₀_pos : 0 < D₀ := mul_pos hn₀_pos hu₀_pos
        set tA := (h x₁ u₁ u₁ - h x₀ u₁ u₁) / D₁
        set tB := (h x₀ u₁ u₁ - h x₀ u₀ u₀) / D₁
        set tC := h x₀ u₀ u₀ * (n ‖x₀‖ - n ‖x₁‖) / (n ‖x₁‖ * n ‖x₀‖ * ‖u₁‖)
        set tD := h x₀ u₀ u₀ * (‖u₀‖ - ‖u₁‖) / (n ‖x₀‖ * ‖u₁‖ * ‖u₀‖)
        have hsplit : h x₁ u₁ u₁ / D₁ - h x₀ u₀ u₀ / D₀ = tA + tB + tC + tD := by
          dsimp only [tA, tB, tC, tD, D₁, D₀]
          field_simp [hn₁_pos.ne', hn₀_pos.ne', hu₁_pos.ne', hu₀_pos.ne']
          ring
        rw [hsplit]
        have htA : |tA| ≤ (V₀ / c_n) * M_Dh * δ_c := by
          dsimp only [tA]
          rw [abs_div, abs_of_pos hD₁_pos, div_le_iff₀ hD₁_pos]
          calc |h x₁ u₁ u₁ - h x₀ u₁ u₁|
              ≤ M_Dh * ‖u₁‖ ^ 2 * ‖x₁ - x₀‖ := hMVT
            _ ≤ M_Dh * (V₀ * ‖u₁‖) * δ_c := by
                have h1 : ‖u₁‖ ^ 2 ≤ V₀ * ‖u₁‖ := by nlinarith [hu₁_hi, hu₁_pos]
                exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hMDh_nn) hdx (norm_nonneg _)
                  (by positivity)
            _ = (V₀ / c_n) * M_Dh * δ_c * (c_n * ‖u₁‖) := by field_simp [hcn.ne']
            _ ≤ (V₀ / c_n) * M_Dh * δ_c * D₁ := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul_of_nonneg_right hn₁_ge hu₁_pos.le
        have htB : |tB| ≤ (2 * V₀ / (c_n * v₀)) * M_h * δ_c := by
          dsimp only [tB]
          rw [abs_div, abs_of_pos hD₁_pos, div_le_iff₀ hD₁_pos]
          have hD₁_ge : c_n * v₀ ≤ D₁ :=
            mul_le_mul hn₁_ge hu₁_lo hv₀.le hn₁_pos.le
          calc |h x₀ u₁ u₁ - h x₀ u₀ u₀|
              ≤ 2 * M_h * V₀ * ‖u₁ - u₀‖ := hbil
            _ ≤ 2 * M_h * V₀ * δ_c := mul_le_mul_of_nonneg_left hdu (by positivity)
            _ = (2 * V₀ / (c_n * v₀)) * M_h * δ_c * (c_n * v₀) := by
                field_simp [hcn.ne', hv₀.ne']
            _ ≤ (2 * V₀ / (c_n * v₀)) * M_h * δ_c * D₁ :=
                mul_le_mul_of_nonneg_left hD₁_ge (by positivity)
        have htC : |tC| ≤ ((L_n * V₀ ^ 2) / (c_n ^ 2 * v₀)) * M_h * δ_c := by
          dsimp only [tC]
          have hden_pos : 0 < n ‖x₁‖ * n ‖x₀‖ * ‖u₁‖ := by positivity
          have hden_ge : c_n ^ 2 * v₀ ≤ n ‖x₁‖ * n ‖x₀‖ * ‖u₁‖ := by
            have h1 : c_n ^ 2 ≤ n ‖x₁‖ * n ‖x₀‖ := by nlinarith [hn₁_ge, hn₀_ge, hcn]
            exact mul_le_mul h1 hu₁_lo hv₀.le (mul_nonneg hn₁_pos.le hn₀_pos.le)
          have hn_d : |n ‖x₀‖ - n ‖x₁‖| ≤ L_n * δ_c := by
            calc |n ‖x₀‖ - n ‖x₁‖|
                ≤ L_n * |‖x₀‖ - ‖x₁‖| := hn_lip _ ⟨norm_nonneg _, c₀.in_ball t htI⟩
                  _ ⟨norm_nonneg _, c₁.in_ball t htI⟩
              _ ≤ L_n * ‖x₀ - x₁‖ := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x₀ x₁) hLn
              _ = L_n * ‖x₁ - x₀‖ := by rw [norm_sub_rev]
              _ ≤ L_n * δ_c := mul_le_mul_of_nonneg_left hdx hLn
          rw [abs_div, abs_mul, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
          calc |h x₀ u₀ u₀| * |n ‖x₀‖ - n ‖x₁‖|
              ≤ (M_h * V₀ ^ 2) * (L_n * δ_c) := by
                have hu2 : ‖u₀‖ ^ 2 ≤ V₀ ^ 2 := pow_le_pow_left₀ hu₀_pos.le hu₀_hi 2
                refine mul_le_mul (hh₀_bd.trans (mul_le_mul_of_nonneg_left hu2 hMh_nn))
                  hn_d (abs_nonneg _) (by positivity)
            _ = ((L_n * V₀ ^ 2) / (c_n ^ 2 * v₀)) * M_h * δ_c * (c_n ^ 2 * v₀) := by
                field_simp [hcn.ne', hv₀.ne']
            _ ≤ ((L_n * V₀ ^ 2) / (c_n ^ 2 * v₀)) * M_h * δ_c * (n ‖x₁‖ * n ‖x₀‖ * ‖u₁‖) :=
                mul_le_mul_of_nonneg_left hden_ge (by positivity)
        have htD : |tD| ≤ (V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h * δ_c := by
          dsimp only [tD]
          have hden_pos : 0 < n ‖x₀‖ * ‖u₁‖ * ‖u₀‖ := by positivity
          have hden_ge : c_n * v₀ ^ 2 ≤ n ‖x₀‖ * ‖u₁‖ * ‖u₀‖ := by
            have h1 : c_n * v₀ ≤ n ‖x₀‖ * ‖u₁‖ := mul_le_mul hn₀_ge hu₁_lo hv₀.le hn₀_pos.le
            have h2 := mul_le_mul h1 hu₀_lo hv₀.le (mul_nonneg hn₀_pos.le hu₁_pos.le)
            linarith [show c_n * v₀ ^ 2 = c_n * v₀ * v₀ by ring]
          have hu_d : |‖u₀‖ - ‖u₁‖| ≤ δ_c := by
            calc |‖u₀‖ - ‖u₁‖| ≤ ‖u₀ - u₁‖ := abs_norm_sub_norm_le u₀ u₁
              _ = ‖u₁ - u₀‖ := norm_sub_rev _ _
              _ ≤ δ_c := hdu
          rw [abs_div, abs_mul, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
          calc |h x₀ u₀ u₀| * |‖u₀‖ - ‖u₁‖|
              ≤ (M_h * V₀ ^ 2) * δ_c := by
                have hu2 : ‖u₀‖ ^ 2 ≤ V₀ ^ 2 := pow_le_pow_left₀ hu₀_pos.le hu₀_hi 2
                exact mul_le_mul (hh₀_bd.trans (mul_le_mul_of_nonneg_left hu2 hMh_nn))
                  hu_d (abs_nonneg _) (by positivity)
            _ = (V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h * δ_c * (c_n * v₀ ^ 2) := by
                field_simp [hcn.ne', hv₀.ne']
            _ ≤ (V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h * δ_c * (n ‖x₀‖ * ‖u₁‖ * ‖u₀‖) :=
                mul_le_mul_of_nonneg_left hden_ge (by positivity)
        have hrew : (V₀ / c_n) * M_Dh * δ_c + (2 * V₀ / (c_n * v₀)) * M_h * δ_c +
            ((L_n * V₀ ^ 2) / (c_n ^ 2 * v₀)) * M_h * δ_c +
            (V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h * δ_c = C * δ_c := by
          dsimp only [C]; ring
        calc |tA + tB + tC + tD|
            ≤ |tA + tB + tC| + |tD| := abs_add_le _ _
          _ ≤ (|tA + tB| + |tC|) + |tD| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ ((|tA| + |tB|) + |tC|) + |tD| :=
              add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
          _ ≤ C * δ_c := by linarith [htA, htB, htC, htD, hrew]
    _ = C * δ_c := by norm_num

omit [CompleteSpace V] in
/-- **CROWN JEWEL 2A — Exact Two-Sided Stefanov–Uhlmann Quadratic Pseudolinearization Estimate:**
For ANY positive-semidefinite non-radial `C¹` metric `g₁ = g₀ + h` (with `g₀ = conformalMetric n`),
ANY `g₀`-minimizing curve `c₀` joining `x` to `y`, and ANY `g₁`-near-minimizing curve `c₁`
(`riemLen g₁ c₁ ≤ riemBdryDist g₁ R x y + τ`) within `C¹` distance `δ_c` of `c₀`:
1. Exact zero-error upper bound: `d_{g₁}(x, y) - d_{g₀}(x, y) ≤ (1/2) I₂(h)(c₀)`,
2. Purely quadratic lower bound, and
3. Combined two-sided estimate:
   `|I₂(h)(c₀)| ≤ 2 |d_{g₁}(x, y) - d_{g₀}(x, y)| + 2 τ +`
   `(M_h² / c_n⁴) L_{g₀}(c₁) + C_Lip(M_h, M_Dh) δ_c`. -/
theorem stefanov_uhlmann_pseudolinearization_bound_3D
    {n : ℝ → ℝ} {R c_n L_n M_h M_Dh v₀ V₀ δ_c τ : ℝ} {x y : V}
    {h : V → V →L[ℝ] V →L[ℝ] ℝ} {Dh : V → V → V → V →L[ℝ] ℝ}
    (hcn : 0 < c_n) (hv₀ : 0 < v₀) (hLn : 0 ≤ L_n) (hMh_nn : 0 ≤ M_h) (hMDh_nn : 0 ≤ M_Dh)
    (hδc_nn : 0 ≤ δ_c) (hτ_nn : 0 ≤ τ)
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_lo : ∀ r ∈ Icc 0 R, c_n ≤ n r)
    (hn_lip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |n r₁ - n r₂| ≤ L_n * |r₁ - r₂|)
    (hh_c : ContinuousOn h (Metric.closedBall 0 R))
    (hh_bd : ∀ z ∈ Metric.closedBall (0 : V) R, ‖h z‖ ≤ M_h)
    (hh_d : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ u w : V,
      HasFDerivWithinAt (fun p => h p u w) (Dh z u w) (Metric.closedBall 0 R) z)
    (hDh_bd : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ u w : V,
      ‖Dh z u w‖ ≤ M_Dh * ‖u‖ * ‖w‖)
    (hpsd : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ v : V,
      0 ≤ conformalMetric n z v v + h z v v)
    (c₀ c₁ : AdmissibleRadialCurve R x y)
    (hmin₀ : radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y)
    (hmin₁ : riemLen (fun z => conformalMetric n z + h z) c₁.γ c₁.γ' ≤
      riemBdryDist (fun z => conformalMetric n z + h z) R x y + τ)
    (hv₀_bd : ∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₀.γ' t‖ ∧ ‖c₀.γ' t‖ ≤ V₀)
    (hv₁_bd : ∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₁.γ' t‖ ∧ ‖c₁.γ' t‖ ≤ V₀)
    (hclose : ∀ t ∈ Icc (0 : ℝ) 1,
      max ‖c₁.γ t - c₀.γ t‖ ‖c₁.γ' t - c₀.γ' t‖ ≤ δ_c) :
    let E_Lip := ((V₀ / c_n) * M_Dh +
      ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
        V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * δ_c
    (riemBdryDist (fun z => conformalMetric n z + h z) R x y - radialBdryDist n R x y ≤
      (1 / 2) * sym2TensorXRayIntegral n h c₀.γ c₀.γ') ∧
    ((1 / 2) * sym2TensorXRayIntegral n h c₀.γ c₀.γ' -
      (riemBdryDist (fun z => conformalMetric n z + h z) R x y - radialBdryDist n R x y) ≤
      τ + (M_h ^ 2 / (2 * c_n ^ 4)) * radialLen n c₁.γ c₁.γ' + (1 / 2) * E_Lip) ∧
    (|sym2TensorXRayIntegral n h c₀.γ c₀.γ'| ≤
      2 * |riemBdryDist (fun z => conformalMetric n z + h z) R x y - radialBdryDist n R x y| +
        2 * τ + (M_h ^ 2 / c_n ^ 4) * radialLen n c₁.γ c₁.γ' + E_Lip) := by
  dsimp only
  have hn_pos : ∀ r ∈ Icc 0 R, 0 < n r := fun r hr => lt_of_lt_of_le hcn (hn_lo r hr)
  have hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r := fun r hr => (hn_pos r hr).le
  have hup := riemBdryDist_add_le_concavity hn_c hn_pos hh_c hpsd c₀ hmin₀
  have hlo₁ := riemLen_add_ge_radialLen_add_half_xray_sub_quad hcn hn_c hn_lo hh_c hh_bd hpsd c₁
  have hdist₀_le : radialBdryDist n R x y ≤ radialLen n c₁.γ c₁.γ' := radialBdryDist_le hnn c₁
  have hI_diff := sym2TensorXRayIntegral_sub_le hcn hv₀ hLn hMh_nn hMDh_nn hδc_nn
    hn_c hn_lo hn_lip hh_c hh_bd hh_d hDh_bd c₀ c₁ hv₀_bd hv₁_bd hclose
  have hI_diff_l := (abs_le.1 hI_diff).1
  have hlen_nn : 0 ≤ radialLen n c₁.γ c₁.γ' := radialLen_nonneg hnn c₁
  have hE_nn : 0 ≤ ((V₀ / c_n) * M_Dh +
      ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
        V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * δ_c := by
    have hV₀_pos : 0 < V₀ :=
      lt_of_lt_of_le hv₀
        ((hv₀_bd 0 ⟨le_rfl, zero_le_one⟩).1.trans (hv₀_bd 0 ⟨le_rfl, zero_le_one⟩).2)
    positivity
  have h1 : riemBdryDist (fun z => conformalMetric n z + h z) R x y - radialBdryDist n R x y ≤
      (1 / 2) * sym2TensorXRayIntegral n h c₀.γ c₀.γ' := by linarith
  have h2 : (1 / 2) * sym2TensorXRayIntegral n h c₀.γ c₀.γ' -
      (riemBdryDist (fun z => conformalMetric n z + h z) R x y - radialBdryDist n R x y) ≤
      τ + (M_h ^ 2 / (2 * c_n ^ 4)) * radialLen n c₁.γ c₁.γ' +
        (1 / 2) * (((V₀ / c_n) * M_Dh +
          ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
            V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * δ_c) := by linarith
  refine ⟨h1, h2, ?_⟩
  have hda := le_abs_self
    (riemBdryDist (fun z => conformalMetric n z + h z) R x y - radialBdryDist n R x y)
  have hdb := neg_le_abs
    (riemBdryDist (fun z => conformalMetric n z + h z) R x y - radialBdryDist n R x y)
  have hq_nn : 0 ≤ (M_h ^ 2 / c_n ^ 4) * radialLen n c₁.γ c₁.γ' := by positivity
  have h2q : 2 * ((M_h ^ 2 / (2 * c_n ^ 4)) * radialLen n c₁.γ c₁.γ') =
      (M_h ^ 2 / c_n ^ 4) * radialLen n c₁.γ c₁.γ' := by ring
  rw [abs_le]
  constructor <;> linarith

/-- **CROWN JEWEL 2B — Local Non-Radial Nonlinear 3D Boundary Stability Interface
(Exact `#1500` / `D16g` Outer-Shell Interface):**
Plugs any outer-shell symmetric 2-tensor X-ray stability black box (matching the hypothesis and
conclusion signature of `CurvedHerglotzSym2TensorXRayStability3D` `#1500`) directly into
`stefanov_uhlmann_pseudolinearization_bound_3D` to bound `|h - L_v g₀|` on the shell
`r₀ ≤ ‖x‖ ≤ R` from noisy boundary distances whenever the total data + quadratic budget fits inside
the stability tolerance `rho n r₀ ^ 2 * δ`. Note: because `#1500` provides a qualitative modulus
without an explicit rate, closing the nonlinear contraction (`h = 0`) additionally requires an
explicit `o(√t)` / Lipschitz-plus-interpolation stability rate (and nonlinear gauge fixing in the
non-conformal case); see `stefanov_uhlmann_nonlinear_contraction_rigidity_3D` and the conformal
specialization in Section 5B below. -/
theorem local_nonradial_nonlinear_stability_fusion_3D
    {n n' : ℝ → ℝ} {R r₀ c_n L_n M_h M_Dh v₀ V₀ L_max C_geo δ_d δ η : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Dv : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hcn : 0 < c_n) (hv₀ : 0 < v₀) (hLn : 0 ≤ L_n) (hMh_nn : 0 ≤ M_h) (hMDh_nn : 0 ≤ M_Dh)
    (hCgeo_nn : 0 ≤ C_geo)
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_lo : ∀ r ∈ Icc 0 R, c_n ≤ n r)
    (hn_lip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |n r₁ - n r₂| ≤ L_n * |r₁ - r₂|)
    (hh_c : ContinuousOn h (Metric.closedBall 0 R))
    (hh_bd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ‖h z‖ ≤ M_h)
    (hh_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => h p u w) (Dh z u w) (Metric.closedBall 0 R) z)
    (hDh_bd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), ‖Dh z u w‖ ≤ M_Dh * ‖u‖ * ‖w‖)
    (hpsd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ w : EuclideanSpace ℝ (Fin 3), 0 ≤ conformalMetric n z w w + h z w w)
    (hdist : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        |riemBdryDist (fun z => conformalMetric n z + h z) R x y - radialBdryDist n R x y| ≤ δ_d)
    (hcurve_stab : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c₀ : AdmissibleRadialCurve R x y,
        radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c₀.γ t‖) →
        (∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₀.γ' t‖ ∧ ‖c₀.γ' t‖ ≤ V₀) →
        ∃ c₁ : AdmissibleRadialCurve R x y,
          riemLen (fun z => conformalMetric n z + h z) c₁.γ c₁.γ' =
            riemBdryDist (fun z => conformalMetric n z + h z) R x y ∧
          radialLen n c₁.γ c₁.γ' ≤ L_max ∧
          (∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₁.γ' t‖ ∧ ‖c₁.γ' t‖ ≤ V₀) ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            max ‖c₁.γ t - c₀.γ t‖ ‖c₁.γ' t - c₀.γ' t‖ ≤ C_geo * (M_h + M_Dh)))
    (hspeed₀ : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c₀ : AdmissibleRadialCurve R x y,
        radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c₀.γ t‖) →
        ∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₀.γ' t‖ ∧ ‖c₀.γ' t‖ ≤ V₀)
    (hbudget :
      2 * δ_d + (M_h ^ 2 / c_n ^ 4) * L_max +
        ((V₀ / c_n) * M_Dh +
          ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
            V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * (C_geo * (M_h + M_Dh)) ≤
        rho n r₀ ^ 2 * δ)
    (hstab_I2 :
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ c₀ : AdmissibleRadialCurve R x y,
          radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
          (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c₀.γ t‖) →
          |sym2TensorXRayIntegral n h c₀.γ c₀.γ'| ≤ rho n r₀ ^ 2 * δ) →
      ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
        ∀ u w : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → ‖w‖ = 1 →
          |h x u w - conformalLieDeriv n n' v Dv x u w| ≤ η * (n ‖x‖ ^ 4 * ‖x‖ ^ 2)) :
    ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
      ∀ u w : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → ‖w‖ = 1 →
        |h x u w - conformalLieDeriv n n' v Dv x u w| ≤ η * (n ‖x‖ ^ 4 * ‖x‖ ^ 2) := by
  refine hstab_I2 fun x hx y hy c₀ hmin₀ hshell₀ => ?_
  have hv₀_c := hspeed₀ x hx y hy c₀ hmin₀ hshell₀
  obtain ⟨c₁, hmin₁, hL₁, hv₁_c, hclose⟩ := hcurve_stab x hx y hy c₀ hmin₀ hshell₀ hv₀_c
  have hsu := (stefanov_uhlmann_pseudolinearization_bound_3D hcn hv₀ hLn hMh_nn hMDh_nn
    (mul_nonneg hCgeo_nn (add_nonneg hMh_nn hMDh_nn)) le_rfl
    hn_c hn_lo hn_lip hh_c hh_bd hh_d hDh_bd hpsd c₀ c₁ hmin₀
    (by rw [hmin₁, add_zero]) hv₀_c hv₁_c hclose).2.2
  have h1 := hdist x hx y hy
  have hq : (M_h ^ 2 / c_n ^ 4) * radialLen n c₁.γ c₁.γ' ≤ (M_h ^ 2 / c_n ^ 4) * L_max :=
    mul_le_mul_of_nonneg_left hL₁ (by positivity)
  linarith

/-- **CROWN JEWEL 2C — Stefanov–Uhlmann Nonlinear Contraction Closure (Conditional on Quantitative
Linear Stability):**
If `g₁ = g₀ + h` has IDENTICAL
boundary distances to `g₀` on `S²_R × S²_R`, satisfies geodesic shooting stability
`max ‖c₁ - c₀‖ ‖c₁' - c₀'‖ ≤ C_geo * (M_h + M_Dh)`, and obeys a quantitative linear stability bound
`M_h + M_Dh ≤ C_stab * B` (explicitly stronger than the borderline `√B` rate) with
`C_stab * C_Q * (M_h + M_Dh) < 1`, then **`h = 0` identically on `Metric.closedBall 0 R`**.
No gauge is a hypothesis: the gauge is hidden in the linear stability bound, whose `B = 0` case
is s-injectivity of the X-ray transform for this particular `h`. -/
theorem stefanov_uhlmann_nonlinear_contraction_rigidity_3D
    {n : ℝ → ℝ} {R c_n L_n M_h M_Dh v₀ V₀ L_max C_geo C_stab : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hcn : 0 < c_n) (hv₀ : 0 < v₀) (hV₀ : 0 < V₀) (hLn : 0 ≤ L_n)
    (hMh_nn : 0 ≤ M_h) (hMDh_nn : 0 ≤ M_Dh) (hLmax_nn : 0 ≤ L_max)
    (hCgeo_nn : 0 ≤ C_geo)
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_lo : ∀ r ∈ Icc 0 R, c_n ≤ n r)
    (hn_lip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |n r₁ - n r₂| ≤ L_n * |r₁ - r₂|)
    (hh_c : ContinuousOn h (Metric.closedBall 0 R))
    (hh_bd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ‖h z‖ ≤ M_h)
    (hh_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => h p u w) (Dh z u w) (Metric.closedBall 0 R) z)
    (hDh_bd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), ‖Dh z u w‖ ≤ M_Dh * ‖u‖ * ‖w‖)
    (hpsd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ w : EuclideanSpace ℝ (Fin 3), 0 ≤ conformalMetric n z w w + h z w w)
    (hdist_eq : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist (fun z => conformalMetric n z + h z) R x y = radialBdryDist n R x y)
    (hcurve_stab : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c₀ : AdmissibleRadialCurve R x y,
        radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₀.γ' t‖ ∧ ‖c₀.γ' t‖ ≤ V₀) →
        ∃ c₁ : AdmissibleRadialCurve R x y,
          riemLen (fun z => conformalMetric n z + h z) c₁.γ c₁.γ' =
            riemBdryDist (fun z => conformalMetric n z + h z) R x y ∧
          radialLen n c₁.γ c₁.γ' ≤ L_max ∧
          (∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₁.γ' t‖ ∧ ‖c₁.γ' t‖ ≤ V₀) ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            max ‖c₁.γ t - c₀.γ t‖ ‖c₁.γ' t - c₀.γ' t‖ ≤ C_geo * (M_h + M_Dh)))
    (hlin_stab : ∀ B : ℝ, 0 ≤ B →
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ c₀ : AdmissibleRadialCurve R x y,
          radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
          (∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₀.γ' t‖ ∧ ‖c₀.γ' t‖ ≤ V₀) →
          |sym2TensorXRayIntegral n h c₀.γ c₀.γ'| ≤ B) →
      M_h + M_Dh ≤ C_stab * B)
    (hsmall :
      C_stab *
        (L_max / c_n ^ 4 +
          (V₀ / c_n + 2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
            V₀ ^ 2 / (c_n * v₀ ^ 2)) * C_geo) * (M_h + M_Dh) < 1) :
    ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, h z = 0 := by
  set M := M_h + M_Dh
  have hM_nn : 0 ≤ M := add_nonneg hMh_nn hMDh_nn
  set K_lip := V₀ / c_n + 2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
    V₀ ^ 2 / (c_n * v₀ ^ 2)
  set C_Q := L_max / c_n ^ 4 + K_lip * C_geo
  have hCQ_nn : 0 ≤ C_Q := by positivity
  have hB : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c₀ : AdmissibleRadialCurve R x y,
        radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₀.γ' t‖ ∧ ‖c₀.γ' t‖ ≤ V₀) →
        |sym2TensorXRayIntegral n h c₀.γ c₀.γ'| ≤ C_Q * M ^ 2 := by
    intro x hx y hy c₀ hmin₀ hv₀_c
    obtain ⟨c₁, hmin₁, hL₁, hv₁_c, hclose⟩ := hcurve_stab x hx y hy c₀ hmin₀ hv₀_c
    have hsu := (stefanov_uhlmann_pseudolinearization_bound_3D hcn hv₀ hLn hMh_nn hMDh_nn
      (mul_nonneg hCgeo_nn hM_nn) le_rfl hn_c hn_lo hn_lip hh_c hh_bd hh_d hDh_bd hpsd
      c₀ c₁ hmin₀ (by rw [hmin₁, add_zero]) hv₀_c hv₁_c hclose).2.2
    simp only [hdist_eq x hx y hy, sub_self, abs_zero, mul_zero, zero_add] at hsu
    have h1 : (M_h ^ 2 / c_n ^ 4) * radialLen n c₁.γ c₁.γ' ≤ (L_max / c_n ^ 4) * M ^ 2 := by
      have hMhM : M_h ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hMh_nn (le_add_of_nonneg_right hMDh_nn) 2
      calc (M_h ^ 2 / c_n ^ 4) * radialLen n c₁.γ c₁.γ'
          ≤ (M_h ^ 2 / c_n ^ 4) * L_max := mul_le_mul_of_nonneg_left hL₁ (by positivity)
        _ = (L_max / c_n ^ 4) * M_h ^ 2 := by ring
        _ ≤ (L_max / c_n ^ 4) * M ^ 2 := mul_le_mul_of_nonneg_left hMhM (by positivity)
    have h2 : ((V₀ / c_n) * M_Dh +
          ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
            V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * (C_geo * M) ≤
        (K_lip * C_geo) * M ^ 2 := by
      have hcoef : (V₀ / c_n) * M_Dh +
          ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
            V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h) ≤ K_lip * M := by
        have h1' : (V₀ / c_n) * M_Dh ≤ (V₀ / c_n) * M :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hMh_nn) (by positivity)
        have h2' : (2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
            V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h ≤
            (2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
              V₀ ^ 2 / (c_n * v₀ ^ 2)) * M :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hMDh_nn) (by positivity)
        dsimp only [K_lip]; linarith
      calc ((V₀ / c_n) * M_Dh +
            ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
              V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * (C_geo * M)
          ≤ (K_lip * M) * (C_geo * M) :=
            mul_le_mul_of_nonneg_right hcoef (mul_nonneg hCgeo_nn hM_nn)
        _ = (K_lip * C_geo) * M ^ 2 := by ring
    calc |sym2TensorXRayIntegral n h c₀.γ c₀.γ'|
        ≤ (M_h ^ 2 / c_n ^ 4) * radialLen n c₁.γ c₁.γ' +
          ((V₀ / c_n) * M_Dh +
            ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
              V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * (C_geo * M) := hsu
      _ ≤ (L_max / c_n ^ 4) * M ^ 2 + (K_lip * C_geo) * M ^ 2 := add_le_add h1 h2
      _ = C_Q * M ^ 2 := by dsimp only [C_Q]; ring
  have hM_le : M ≤ C_stab * (C_Q * M ^ 2) := hlin_stab (C_Q * M ^ 2) (by positivity) hB
  have hM_zero : M = 0 := by
    by_contra hne
    have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hne)
    have hmul : C_stab * C_Q * M * M < 1 * M :=
      mul_lt_mul_of_pos_right hsmall hM_pos
    nlinarith
  have hMh_zero : M_h = 0 := by linarith
  intro z hz
  have hn0 : ‖h z‖ ≤ 0 := by simpa [hMh_zero] using hh_bd z hz
  ext u w
  have h1 : ‖h z u w‖ ≤ ‖h z‖ * ‖u‖ * ‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
  have h2 : ‖h z u w‖ ≤ 0 := h1.trans (by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn0 (norm_nonneg u))
      (norm_nonneg w)
    simpa using this)
  exact norm_le_zero_iff.1 h2

/-! ## Section 5B: Gauge-Free Conformal Non-Radial Specialization (`g₁ = (1 + f) · g₀`)

For non-radial conformal perturbations `g₁(x) = (1 + f(x)) · g₀(x)` (i.e. `h = f · g₀`), there is
ZERO nonlinear diffeomorphism gauge ambiguity, the 2-tensor X-ray transform collapses identically
to the scalar curved-geodesic X-ray transform `∫₀¹ f(γ t) n(‖γ t‖) ‖γ' t‖ dt`, and the quadratic
remainder in the pseudolinearization estimate has NO `1 / c_n⁴` or `1 / v₀` loss. This provides
an explicit-norm plug-in interface for the conformal non-radial rigidity route (combining with
differentiated-data Lipschitz `I₀` stability + interpolation). -/

omit [CompleteSpace V] in
/-- Conformal metric perturbation `h(x) = f(x) · g₀(x)` corresponding to `g₁ = (1 + f) · g₀`. -/
noncomputable def conformalPerturbTensor (n : ℝ → ℝ) (f : V → ℝ) (x : V) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  f x • conformalMetric n x

omit [CompleteSpace V] in
@[simp]
theorem conformalPerturbTensor_apply (n : ℝ → ℝ) (f : V → ℝ) (x u w : V) :
    conformalPerturbTensor n f x u w = f x * n ‖x‖ ^ 2 * inner ℝ u w := by
  simp only [conformalPerturbTensor, smul_apply, smul_eq_mul, conformalMetric_apply]
  ring

omit [CompleteSpace V] in
theorem conformalPerturbTensor_opNorm_le (n : ℝ → ℝ) (f : V → ℝ) (x : V) :
    ‖conformalPerturbTensor n f x‖ ≤ |f x| * n ‖x‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [conformalPerturbTensor_apply, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg (n ‖x‖))]
  calc |f x| * n ‖x‖ ^ 2 * |inner ℝ u w|
      ≤ |f x| * n ‖x‖ ^ 2 * (‖u‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u w) (by positivity)
    _ = |f x| * n ‖x‖ ^ 2 * ‖u‖ * ‖w‖ := by ring

omit [CompleteSpace V] in
/-- On every curve `γ` in `closedBall 0 R`, the symmetric 2-tensor X-ray integral of a conformal
perturbation `h = f · g₀` collapses identically to the scalar curved-geodesic X-ray integral
`∫ t in 0..1, f (γ t) * n ‖γ t‖ * ‖γ' t‖`. -/
theorem sym2TensorXRayIntegral_conformalPerturb {n : ℝ → ℝ} {R : ℝ} {f : V → ℝ}
    {γ γ' : ℝ → V}
    (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ R) :
    sym2TensorXRayIntegral n (conformalPerturbTensor n f) γ γ' =
      ∫ t in (0 : ℝ)..1, f (γ t) * n ‖γ t‖ * ‖γ' t‖ := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hn_t : 0 < n ‖γ t‖ := hn_pos _ ⟨norm_nonneg _, hγ_ball t ht⟩
  rw [conformalPerturbTensor_apply, real_inner_self_eq_norm_sq]
  by_cases hv : ‖γ' t‖ = 0
  · simp [hv]
  · field_simp [hn_t.ne', hv]

omit [CompleteSpace V] in
/-- **Sharp Gauge-Free Conformal Pseudolinearization Bound (`g₁ = (1 + f) · g₀`):**
For ANY continuous positive radial index `n` (`0 < n r ≤ C_n`, `L_n`-Lipschitz on `[0, R]`) and
ANY non-radial scalar perturbation `f : V → ℝ` (`|f z| ≤ M_f`, `L_f`-Lipschitz on `closedBall 0 R`,
`0 ≤ 1 + f z`), comparing a `g₀`-minimizer `c₀` and a `τ`-almost minimizer `c₁` of
`g₁ = (1 + f) · g₀` with `‖c₁' t‖ ≤ V₀` and `max ‖c₁ t - c₀ t‖ ‖c₁' t - c₀' t‖ ≤ δ_c` yields the
exact two-sided scalar X-ray pseudolinearization bound with NO `1 / c_n⁴` or `1 / v₀` loss:
`|∫₀¹ f(c₀ t) n(‖c₀ t‖) ‖c₀' t‖ dt| ≤ 2 |d_{g₁}(x, y) - d_{g₀}(x, y)| + 2 τ
  + M_f² · radialLen n c₁ + (C_n V₀ L_f + (L_n V₀ + C_n) M_f) δ_c`. -/
theorem nonradial_conformal_pseudolinearization_bound_3D
    {n : ℝ → ℝ} {R C_n L_n M_f L_f V₀ δ_c τ : ℝ} {x y : V} {f : V → ℝ}
    (hCn : 0 ≤ C_n) (hLn : 0 ≤ L_n) (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f) (hV₀ : 0 ≤ V₀)
    (hδc : 0 ≤ δ_c)
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hn_hi : ∀ r ∈ Icc 0 R, n r ≤ C_n)
    (hn_lip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |n r₁ - n r₂| ≤ L_n * |r₁ - r₂|)
    (hf_c : ContinuousOn f (Metric.closedBall 0 R))
    (hf_bd : ∀ z ∈ Metric.closedBall (0 : V) R, |f z| ≤ M_f)
    (hf_lip : ∀ z₁ ∈ Metric.closedBall (0 : V) R, ∀ z₂ ∈ Metric.closedBall (0 : V) R,
      |f z₁ - f z₂| ≤ L_f * ‖z₁ - z₂‖)
    (hf_pos : ∀ z ∈ Metric.closedBall (0 : V) R, 0 ≤ 1 + f z)
    (c₀ c₁ : AdmissibleRadialCurve R x y)
    (hmin₀ : radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y)
    (hmin₁ : riemLen (fun z => conformalMetric n z + conformalPerturbTensor n f z) c₁.γ c₁.γ' ≤
      riemBdryDist (fun z => conformalMetric n z + conformalPerturbTensor n f z) R x y + τ)
    (hV₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖c₁.γ' t‖ ≤ V₀)
    (hclose : ∀ t ∈ Icc (0 : ℝ) 1, max ‖c₁.γ t - c₀.γ t‖ ‖c₁.γ' t - c₀.γ' t‖ ≤ δ_c) :
    |∫ t in (0 : ℝ)..1, f (c₀.γ t) * n ‖c₀.γ t‖ * ‖c₀.γ' t‖| ≤
      2 * |riemBdryDist (fun z => conformalMetric n z + conformalPerturbTensor n f z) R x y -
          radialBdryDist n R x y| +
        2 * τ + M_f ^ 2 * radialLen n c₁.γ c₁.γ' +
        (C_n * V₀ * L_f + (L_n * V₀ + C_n) * M_f) * δ_c := by
  have hh_c : ContinuousOn (conformalPerturbTensor n f) (Metric.closedBall 0 R) := by
    let I : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ (E := V)
    have hmaps : MapsTo (fun z : V => ‖z‖) (Metric.closedBall 0 R) (Icc 0 R) :=
      fun z hz => ⟨norm_nonneg _, by simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩
    have hn_z : ContinuousOn (fun z : V => f z * n ‖z‖ ^ 2) (Metric.closedBall 0 R) :=
      hf_c.mul ((hn_c.comp continuous_norm.continuousOn hmaps).pow 2)
    have h1 : ContinuousOn (fun z : V => (f z * n ‖z‖ ^ 2) • I) (Metric.closedBall 0 R) :=
      hn_z.smul continuousOn_const
    refine h1.congr fun z _ => ?_
    ext u w
    rw [conformalPerturbTensor_apply, smul_apply, smul_apply, smul_eq_mul]
    dsimp only [I]
    rw [innerSL_apply_apply]
  have hpsd : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ w : V,
      0 ≤ conformalMetric n z w w + conformalPerturbTensor n f z w w := by
    intro z hz w
    rw [conformalMetric_self, conformalPerturbTensor_apply, real_inner_self_eq_norm_sq]
    have h1 : n ‖z‖ ^ 2 * ‖w‖ ^ 2 + f z * n ‖z‖ ^ 2 * ‖w‖ ^ 2 =
        (1 + f z) * (n ‖z‖ ^ 2 * ‖w‖ ^ 2) := by ring
    rw [h1]
    exact mul_nonneg (hf_pos z hz) (by positivity)
  have hup := riemBdryDist_add_le_concavity hn_c hn_pos hh_c hpsd c₀ hmin₀
  rw [sym2TensorXRayIntegral_conformalPerturb hn_pos c₀.in_ball] at hup
  have hγ₀_c : ContinuousOn c₀.γ (Icc 0 1) := fun t ht => (c₀.hasDeriv t ht).continuousWithinAt
  have hγ₁_c : ContinuousOn c₁.γ (Icc 0 1) := fun t ht => (c₁.hasDeriv t ht).continuousWithinAt
  have hγ₀_m : MapsTo c₀.γ (Icc 0 1) (Metric.closedBall 0 R) :=
    fun t ht => by simpa [Metric.mem_closedBall, dist_zero_right] using c₀.in_ball t ht
  have hγ₁_m : MapsTo c₁.γ (Icc 0 1) (Metric.closedBall 0 R) :=
    fun t ht => by simpa [Metric.mem_closedBall, dist_zero_right] using c₁.in_ball t ht
  have hn₀_m : MapsTo (fun t => ‖c₀.γ t‖) (Icc 0 1) (Icc 0 R) :=
    fun t ht => ⟨norm_nonneg _, c₀.in_ball t ht⟩
  have hn₁_m : MapsTo (fun t => ‖c₁.γ t‖) (Icc 0 1) (Icc 0 R) :=
    fun t ht => ⟨norm_nonneg _, c₁.in_ball t ht⟩
  have hI₀_c : ContinuousOn (fun t => f (c₀.γ t) * n ‖c₀.γ t‖ * ‖c₀.γ' t‖) (Icc 0 1) :=
    ((hf_c.comp hγ₀_c hγ₀_m).mul
      (hn_c.comp (continuous_norm.continuousOn.comp hγ₀_c (mapsTo_univ _ _)) hn₀_m)).mul
      (continuous_norm.continuousOn.comp c₀.cont_deriv (mapsTo_univ _ _))
  have hI₁_c : ContinuousOn (fun t => f (c₁.γ t) * n ‖c₁.γ t‖ * ‖c₁.γ' t‖) (Icc 0 1) :=
    ((hf_c.comp hγ₁_c hγ₁_m).mul
      (hn_c.comp (continuous_norm.continuousOn.comp hγ₁_c (mapsTo_univ _ _)) hn₁_m)).mul
      (continuous_norm.continuousOn.comp c₁.cont_deriv (mapsTo_univ _ _))
  have hrad₁_c : ContinuousOn (fun t => n ‖c₁.γ t‖ * ‖c₁.γ' t‖) (Icc 0 1) :=
    (hn_c.comp (continuous_norm.continuousOn.comp hγ₁_c (mapsTo_univ _ _)) hn₁_m).mul
      (continuous_norm.continuousOn.comp c₁.cont_deriv (mapsTo_univ _ _))
  have hlen₁_c : ContinuousOn
      (fun t => √((conformalMetric n (c₁.γ t) + conformalPerturbTensor n f (c₁.γ t))
        (c₁.γ' t) (c₁.γ' t))) (Icc 0 1) := by
    refine Real.continuous_sqrt.comp_continuousOn ?_
    have h1 : ContinuousOn (fun t => (1 + f (c₁.γ t)) * (n ‖c₁.γ t‖ ^ 2 * ‖c₁.γ' t‖ ^ 2))
        (Icc 0 1) :=
      (continuousOn_const.add (hf_c.comp hγ₁_c hγ₁_m)).mul
        (((hn_c.comp (continuous_norm.continuousOn.comp hγ₁_c (mapsTo_univ _ _)) hn₁_m).pow 2).mul
          ((continuous_norm.continuousOn.comp c₁.cont_deriv (mapsTo_univ _ _)).pow 2))
    refine h1.congr fun t _ => ?_
    simp only [add_apply, conformalMetric_self, conformalPerturbTensor_apply,
      real_inner_self_eq_norm_sq]
    ring
  have hint_I₀ := hI₀_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hint_I₁ := hI₁_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hint_rad₁ := hrad₁_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hint_len₁ := hlen₁_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hlo_len : radialLen n c₁.γ c₁.γ' +
      (1 / 2) * (∫ t in (0 : ℝ)..1, f (c₁.γ t) * n ‖c₁.γ t‖ * ‖c₁.γ' t‖) -
      (M_f ^ 2 / 2) * radialLen n c₁.γ c₁.γ' ≤
      riemLen (fun z => conformalMetric n z + conformalPerturbTensor n f z) c₁.γ c₁.γ' := by
    rw [riemLen, radialLen, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hint_rad₁ (hint_I₁.const_mul (1 / 2)),
      ← intervalIntegral.integral_sub (hint_rad₁.add (hint_I₁.const_mul (1 / 2)))
        (hint_rad₁.const_mul (M_f ^ 2 / 2))]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hint_rad₁.add (hint_I₁.const_mul (1 / 2))).sub (hint_rad₁.const_mul (M_f ^ 2 / 2)))
      hint_len₁ fun t ht => ?_
    have h1f : 0 ≤ 1 + f (c₁.γ t) := hf_pos _ (hγ₁_m ht)
    have hsq1 : 1 + f (c₁.γ t) / 2 - f (c₁.γ t) ^ 2 / 2 ≤ √(1 + f (c₁.γ t)) := by
      have hq := sqrt_add_ge_linear_sub_quad (a := 1) (b := f (c₁.γ t)) zero_lt_one h1f
      simp only [Real.sqrt_one, mul_one] at hq
      linarith
    have hf2 : f (c₁.γ t) ^ 2 ≤ M_f ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bd _ (hγ₁_m ht)) 2
    have hnt_nn : 0 ≤ n ‖c₁.γ t‖ * ‖c₁.γ' t‖ :=
      mul_nonneg (hn_pos _ (hn₁_m ht)).le (norm_nonneg _)
    have hsq_eq : √((conformalMetric n (c₁.γ t) + conformalPerturbTensor n f (c₁.γ t))
        (c₁.γ' t) (c₁.γ' t)) = √(1 + f (c₁.γ t)) * (n ‖c₁.γ t‖ * ‖c₁.γ' t‖) := by
      have hrew : (conformalMetric n (c₁.γ t) + conformalPerturbTensor n f (c₁.γ t))
          (c₁.γ' t) (c₁.γ' t) = (1 + f (c₁.γ t)) * (n ‖c₁.γ t‖ * ‖c₁.γ' t‖) ^ 2 := by
        simp only [add_apply, conformalMetric_self, conformalPerturbTensor_apply,
          real_inner_self_eq_norm_sq]
        ring
      rw [hrew, Real.sqrt_mul h1f, Real.sqrt_sq hnt_nn]
    rw [hsq_eq]
    have hpt : 1 + (1 / 2) * f (c₁.γ t) - M_f ^ 2 / 2 ≤ √(1 + f (c₁.γ t)) := by linarith
    have hdist : n ‖c₁.γ t‖ * ‖c₁.γ' t‖ +
        (1 / 2) * (f (c₁.γ t) * n ‖c₁.γ t‖ * ‖c₁.γ' t‖) -
        (M_f ^ 2 / 2) * (n ‖c₁.γ t‖ * ‖c₁.γ' t‖) =
        (1 + (1 / 2) * f (c₁.γ t) - M_f ^ 2 / 2) * (n ‖c₁.γ t‖ * ‖c₁.γ' t‖) := by ring
    rw [hdist]
    exact mul_le_mul_of_nonneg_right hpt hnt_nn
  have hrad_le : radialBdryDist n R x y ≤ radialLen n c₁.γ c₁.γ' := by
    have hbdd : BddBelow (Set.range fun c : AdmissibleRadialCurve R x y => radialLen n c.γ c.γ') :=
      ⟨0, by rintro _ ⟨c, rfl⟩; exact intervalIntegral.integral_nonneg zero_le_one fun t ht =>
        mul_nonneg (hn_pos _ ⟨norm_nonneg _, c.in_ball t ht⟩).le (norm_nonneg _)⟩
    exact csInf_le hbdd ⟨c₁, rfl⟩
  have hdiff_I : |(∫ t in (0 : ℝ)..1, f (c₁.γ t) * n ‖c₁.γ t‖ * ‖c₁.γ' t‖) -
      (∫ t in (0 : ℝ)..1, f (c₀.γ t) * n ‖c₀.γ t‖ * ‖c₀.γ' t‖)| ≤
      (C_n * V₀ * L_f + (L_n * V₀ + C_n) * M_f) * δ_c := by
    rw [← intervalIntegral.integral_sub hint_I₁ hint_I₀]
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖f (c₁.γ t) * n ‖c₁.γ t‖ * ‖c₁.γ' t‖ - f (c₀.γ t) * n ‖c₀.γ t‖ * ‖c₀.γ' t‖‖ ≤
          (C_n * V₀ * L_f + (L_n * V₀ + C_n) * M_f) * δ_c := by
      intro t ht
      rw [Real.norm_eq_abs]
      have hcl := hclose t ht
      have hx_d : ‖c₁.γ t - c₀.γ t‖ ≤ δ_c := (le_max_left _ _).trans hcl
      have hv_d : ‖c₁.γ' t - c₀.γ' t‖ ≤ δ_c := (le_max_right _ _).trans hcl
      set a₁ := (f (c₁.γ t) - f (c₀.γ t)) * n ‖c₁.γ t‖ * ‖c₁.γ' t‖
      set a₂ := f (c₀.γ t) * (n ‖c₁.γ t‖ - n ‖c₀.γ t‖) * ‖c₁.γ' t‖
      set a₃ := f (c₀.γ t) * n ‖c₀.γ t‖ * (‖c₁.γ' t‖ - ‖c₀.γ' t‖)
      have hdecomp : f (c₁.γ t) * n ‖c₁.γ t‖ * ‖c₁.γ' t‖ - f (c₀.γ t) * n ‖c₀.γ t‖ * ‖c₀.γ' t‖ =
          a₁ + a₂ + a₃ := by dsimp only [a₁, a₂, a₃]; ring
      rw [hdecomp]
      have hn₁_nn : 0 ≤ n ‖c₁.γ t‖ := (hn_pos _ (hn₁_m ht)).le
      have hn₀_nn : 0 ≤ n ‖c₀.γ t‖ := (hn_pos _ (hn₀_m ht)).le
      have hn₁_le : n ‖c₁.γ t‖ ≤ C_n := hn_hi _ (hn₁_m ht)
      have hn₀_le : n ‖c₀.γ t‖ ≤ C_n := hn_hi _ (hn₀_m ht)
      have hf₀_le : |f (c₀.γ t)| ≤ M_f := hf_bd _ (hγ₀_m ht)
      have hv₁_le : ‖c₁.γ' t‖ ≤ V₀ := hV₁ t ht
      have ht1 : |a₁| ≤ C_n * V₀ * L_f * δ_c := by
        dsimp only [a₁]
        rw [abs_mul, abs_mul, abs_of_nonneg hn₁_nn, abs_of_nonneg (norm_nonneg _)]
        have hfl := (hf_lip _ (hγ₁_m ht) _ (hγ₀_m ht)).trans (mul_le_mul_of_nonneg_left hx_d hLf)
        calc |f (c₁.γ t) - f (c₀.γ t)| * n ‖c₁.γ t‖ * ‖c₁.γ' t‖
            ≤ (L_f * δ_c) * C_n * V₀ :=
              mul_le_mul (mul_le_mul hfl hn₁_le hn₁_nn (by positivity)) hv₁_le
                (norm_nonneg _) (by positivity)
          _ = C_n * V₀ * L_f * δ_c := by ring
      have ht2 : |a₂| ≤ L_n * V₀ * M_f * δ_c := by
        dsimp only [a₂]
        rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
        have hnl : |n ‖c₁.γ t‖ - n ‖c₀.γ t‖| ≤ L_n * δ_c :=
          (hn_lip _ (hn₁_m ht) _ (hn₀_m ht)).trans
            (mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans hx_d) hLn)
        calc |f (c₀.γ t)| * |n ‖c₁.γ t‖ - n ‖c₀.γ t‖| * ‖c₁.γ' t‖
            ≤ M_f * (L_n * δ_c) * V₀ :=
              mul_le_mul (mul_le_mul hf₀_le hnl (abs_nonneg _) hMf) hv₁_le
                (norm_nonneg _) (by positivity)
          _ = L_n * V₀ * M_f * δ_c := by ring
      have ht3 : |a₃| ≤ C_n * M_f * δ_c := by
        dsimp only [a₃]
        rw [abs_mul, abs_mul, abs_of_nonneg hn₀_nn]
        have hvl : |‖c₁.γ' t‖ - ‖c₀.γ' t‖| ≤ δ_c := (abs_norm_sub_norm_le _ _).trans hv_d
        calc |f (c₀.γ t)| * n ‖c₀.γ t‖ * |‖c₁.γ' t‖ - ‖c₀.γ' t‖|
            ≤ M_f * C_n * δ_c :=
              mul_le_mul (mul_le_mul hf₀_le hn₀_le hn₀_nn hMf) hvl (abs_nonneg _) (by positivity)
          _ = C_n * M_f * δ_c := by ring
      have htri : |a₁ + a₂ + a₃| ≤ |a₁| + |a₂| + |a₃| :=
        (abs_add_le (a₁ + a₂) a₃).trans (add_le_add (abs_add_le a₁ a₂) le_rfl)
      linarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (C_n * V₀ * L_f + (L_n * V₀ + C_n) * M_f) * δ_c) fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact hpt t (Ioc_subset_Icc_self ht)
    simpa [Real.norm_eq_abs] using hnorm
  have hdiff_u := (abs_le.1 hdiff_I).2
  have hdiff_l := (abs_le.1 hdiff_I).1
  have hrad₁_nn : 0 ≤ radialLen n c₁.γ c₁.γ' :=
    intervalIntegral.integral_nonneg zero_le_one fun t ht =>
      mul_nonneg (hn_pos _ (hn₁_m ht)).le (norm_nonneg _)
  have hda := le_abs_self
    (riemBdryDist (fun z => conformalMetric n z + conformalPerturbTensor n f z) R x y -
      radialBdryDist n R x y)
  have hdb := neg_le_abs
    (riemBdryDist (fun z => conformalMetric n z + conformalPerturbTensor n f z) R x y -
      radialBdryDist n R x y)
  have hq_nn : 0 ≤ M_f ^ 2 * radialLen n c₁.γ c₁.γ' := by positivity
  have hrem_nn : 0 ≤ (C_n * V₀ * L_f + (L_n * V₀ + C_n) * M_f) * δ_c := by positivity
  have h2q : 2 * ((M_f ^ 2 / 2) * radialLen n c₁.γ c₁.γ') = M_f ^ 2 * radialLen n c₁.γ c₁.γ' := by
    ring
  rw [abs_le]
  constructor <;> linarith

/-- **Gauge-Free Conformal Non-Radial Nonlinear Contraction Closure (`g₁ = (1 + f) · g₀`):**
In the conformal class `g₁ = (1 + f) · g₀` (ZERO nonlinear gauge fixing required!), if
`d_{g₁} = d_{g₀}` on `S²_R × S²_R`, geodesic shooting stability
`max ‖c₁ - c₀‖ ‖c₁' - c₀'‖ ≤ C_geo * (M_f + L_f)` holds, and a quantitative scalar `I₀` stability
bound `M_f + L_f ≤ C_stab * B` holds (an assumption: it bounds the sup and Lipschitz constant of `f`
by the undifferentiated sup `B` of the data, so its `B = 0` case is injectivity of `I₀` on this `f`;
the contraction removes only the quadratic error) with `C_stab * (L_max + (C_n * V₀ + L_n * V₀ +
C_n) * C_geo) *
(M_f + L_f) < 1`, then **`f = 0` identically on `Metric.closedBall 0 R`**. -/
theorem nonradial_conformal_contraction_rigidity_3D
    {n : ℝ → ℝ} {R C_n L_n M_f L_f V₀ L_max C_geo C_stab : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hCn : 0 ≤ C_n) (hLn : 0 ≤ L_n) (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f) (hV₀ : 0 ≤ V₀)
    (hLmax : 0 ≤ L_max) (hCgeo : 0 ≤ C_geo)
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hn_hi : ∀ r ∈ Icc 0 R, n r ≤ C_n)
    (hn_lip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |n r₁ - n r₂| ≤ L_n * |r₁ - r₂|)
    (hf_c : ContinuousOn f (Metric.closedBall 0 R))
    (hf_bd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, |f z| ≤ M_f)
    (hf_lip : ∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, |f z₁ - f z₂| ≤ L_f * ‖z₁ - z₂‖)
    (hf_pos : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, 0 ≤ 1 + f z)
    (hdist_eq : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist (fun z => conformalMetric n z + conformalPerturbTensor n f z) R x y =
          radialBdryDist n R x y)
    (hcurve_stab : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c₀ : AdmissibleRadialCurve R x y,
        radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
        ∃ c₁ : AdmissibleRadialCurve R x y,
          riemLen (fun z => conformalMetric n z + conformalPerturbTensor n f z) c₁.γ c₁.γ' =
            riemBdryDist (fun z => conformalMetric n z + conformalPerturbTensor n f z) R x y ∧
          radialLen n c₁.γ c₁.γ' ≤ L_max ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ‖c₁.γ' t‖ ≤ V₀) ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            max ‖c₁.γ t - c₀.γ t‖ ‖c₁.γ' t - c₀.γ' t‖ ≤ C_geo * (M_f + L_f)))
    (hlin_stab : ∀ B : ℝ, 0 ≤ B →
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ c₀ : AdmissibleRadialCurve R x y,
          radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
          |∫ t in (0 : ℝ)..1, f (c₀.γ t) * n ‖c₀.γ t‖ * ‖c₀.γ' t‖| ≤ B) →
      M_f + L_f ≤ C_stab * B)
    (hsmall :
      C_stab * (L_max + (C_n * V₀ + L_n * V₀ + C_n) * C_geo) * (M_f + L_f) < 1) :
    ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, f z = 0 := by
  set M := M_f + L_f
  have hM_nn : 0 ≤ M := add_nonneg hMf hLf
  set K_c := C_n * V₀ + L_n * V₀ + C_n
  set C_Q := L_max + K_c * C_geo
  have hCQ_nn : 0 ≤ C_Q := by positivity
  have hB : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c₀ : AdmissibleRadialCurve R x y,
        radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
        |∫ t in (0 : ℝ)..1, f (c₀.γ t) * n ‖c₀.γ t‖ * ‖c₀.γ' t‖| ≤ C_Q * M ^ 2 := by
    intro x hx y hy c₀ hmin₀
    obtain ⟨c₁, hmin₁, hL₁, hV₁, hclose⟩ := hcurve_stab x hx y hy c₀ hmin₀
    have hsu := nonradial_conformal_pseudolinearization_bound_3D hCn hLn hMf hLf hV₀
      (mul_nonneg hCgeo hM_nn) hn_c hn_pos hn_hi hn_lip hf_c hf_bd hf_lip hf_pos
      c₀ c₁ hmin₀ (by rw [hmin₁, add_zero]) hV₁ hclose
    simp only [hdist_eq x hx y hy, sub_self, abs_zero, mul_zero, zero_add] at hsu
    have h1 : M_f ^ 2 * radialLen n c₁.γ c₁.γ' ≤ L_max * M ^ 2 := by
      have hMfM : M_f ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hMf (le_add_of_nonneg_right hLf) 2
      calc M_f ^ 2 * radialLen n c₁.γ c₁.γ'
          ≤ M_f ^ 2 * L_max := mul_le_mul_of_nonneg_left hL₁ (sq_nonneg M_f)
        _ = L_max * M_f ^ 2 := by ring
        _ ≤ L_max * M ^ 2 := mul_le_mul_of_nonneg_left hMfM hLmax
    have h2 : (C_n * V₀ * L_f + (L_n * V₀ + C_n) * M_f) * (C_geo * M) ≤ (K_c * C_geo) * M ^ 2 := by
      have hcoef : C_n * V₀ * L_f + (L_n * V₀ + C_n) * M_f ≤ K_c * M := by
        have h1' : C_n * V₀ * L_f ≤ C_n * V₀ * M :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hMf) (by positivity)
        have h2' : (L_n * V₀ + C_n) * M_f ≤ (L_n * V₀ + C_n) * M :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hLf) (by positivity)
        dsimp only [K_c]; linarith
      calc (C_n * V₀ * L_f + (L_n * V₀ + C_n) * M_f) * (C_geo * M)
          ≤ (K_c * M) * (C_geo * M) :=
            mul_le_mul_of_nonneg_right hcoef (mul_nonneg hCgeo hM_nn)
        _ = (K_c * C_geo) * M ^ 2 := by ring
    calc |∫ t in (0 : ℝ)..1, f (c₀.γ t) * n ‖c₀.γ t‖ * ‖c₀.γ' t‖|
        ≤ M_f ^ 2 * radialLen n c₁.γ c₁.γ' +
          (C_n * V₀ * L_f + (L_n * V₀ + C_n) * M_f) * (C_geo * M) := hsu
      _ ≤ L_max * M ^ 2 + (K_c * C_geo) * M ^ 2 := add_le_add h1 h2
      _ = C_Q * M ^ 2 := by dsimp only [C_Q]; ring
  have hM_le : M ≤ C_stab * (C_Q * M ^ 2) := hlin_stab (C_Q * M ^ 2) (by positivity) hB
  have hM_zero : M = 0 := by
    by_contra hne
    have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hne)
    have hmul : C_stab * C_Q * M * M < 1 * M := mul_lt_mul_of_pos_right hsmall hM_pos
    nlinarith
  have hMf_zero : M_f = 0 := by linarith
  intro z hz
  have hf0 : |f z| ≤ 0 := by simpa [hMf_zero] using hf_bd z hz
  exact abs_eq_zero.1 (le_antisymm hf0 (abs_nonneg _))

end

end MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
