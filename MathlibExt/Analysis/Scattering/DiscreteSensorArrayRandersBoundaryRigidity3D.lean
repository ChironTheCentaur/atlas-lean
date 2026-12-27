/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.FullRandersAnisotropicHarmonicBoundaryRigidity3D

/-!
# Finite Discrete Boundary Sensor-Array & Mesh-Resolution 3D Nonlinear Randers–Finsler /
  Stationary-Spacetime Fermat Boundary Rigidity (`H⁴(ℝ³) × H¹(ℝ³)`, Rung 13)

This module establishes **Rung 13** of the 3D partial-data near-flat boundary rigidity stack on top
of `FullRandersAnisotropicHarmonicBoundaryRigidity3D` (Rung 12), resolving the **continuum-to-array
measurement gap** between uncountable boundary travel-time maps `(p, q) ∈ Γ_- × Γ_+` and **realistic
finite discrete transceiver arrays** `{(P_- i, Q_+ j) : (i, j) ∈ Fin M_- × Fin M_+} ⊂ Γ_- × Γ_+`
subject to finite spatial sensor mesh spacing `(h_-, h_+)` and clock-jitter noise `δ_clock`:

1. **First-Principles `C¹` Hermite Cubic Curve Gluing, Directed Finsler Triangle Inequality &
   Endpoint Lipschitz Continuity (`Section 1`):**
   - Because `AdmissibleCurve Ω p q γ` requires **globally `C¹` (`ContDiff ℝ 1`)** curves (so naive
     piecewise-linear concatenation fails differentiability at `t = 1 / 2`), we construct the
     explicit Hermite cubic reparameterization `hermiteCubic u = 3 u² - 2 u³` (`φ(0) = 0`,
     `φ(1) = 1`, `φ'(0) = φ'(1) = 0`, `φ'(u) = 6 u (1 - u) ≥ 0` on `[0, 1]`) and `C¹`-glued curve
     `smoothCubicConcat3D γ₁ γ₂`, proving global `ContDiff ℝ 1 (smoothCubicConcat3D γ₁ γ₂)` and
     exact Finsler action additivity
     `randersCurveAction3D g A (smoothCubicConcat3D γ₁ γ₂) 0 1 =
       randersCurveAction3D g A γ₁ 0 1 + randersCurveAction3D g A γ₂ 0 1`.
   - Deduces the **exact directed Randers–Finsler triangle inequality**
     `randersBoundaryDist3D Ω g A p r ≤
       randersBoundaryDist3D Ω g A p q + randersBoundaryDist3D Ω g A q r`,
     the straight-chord upper bound
     `randersBoundaryDist3D Ω (1 + h) A p q ≤ (√(1 + ε) + ε) ‖q - p‖` on convex `Ω`, and the
     **two-endpoint Lipschitz calibration bound**
     `|randersBoundaryDist3D Ω (1 + h) A p q - randersBoundaryDist3D Ω (1 + h) A p' q'| ≤
       (√(1 + ε) + ε) * (‖p - p'‖ + ‖q - q'‖)`.

2. **Finite Discrete Transceiver-Array (`Fin M_- × Fin M_+`) Full 9-Parameter Zero-Gauge
   `H⁴(ℝ³) × H¹(ℝ³)` Disjoint-Patch Squared-Logarithmic Stability (`Section 2`):**
   - `discrete_sensor_array_full_randers_9param_H4_H1_disjoint_patch_log_stability_3D` &
     `discrete_sensor_array_stationary_fermat_deDonder_coulomb_log_stability_3D`:
     Given any finite source array `P_- : Fin M_- → R3` covering `Γ_-` at mesh radius `h_-` and
     finite receiver array `Q_+ : Fin M_+ → R3` covering `Γ_+` at mesh radius `h_+`
     (`Γ_- ∩ Γ_+ = ∅`) with bidirectional discrete travel-time / Fermat arrival discrepancy
     `≤ δ_clock`, transfers discrete array data to continuous patch discrepancy
     `δ_disc = δ_clock + 2 * (√(1 + ε) + ε) * (h_- + h_+)` and recovers **all 9 scalar parameters**
     (full 5-level `H⁴(ℝ³)` Sobolev jet of all 6 symmetric metric entries `h_{ij}` + full `H¹(ℝ³)`
     Sobolev jet of all 3 magnetic / drift / gravitomagnetic entries `A_k`) in `(κ, Coulomb)` /
     De Donder–Coulomb gauge with **zero gauge quotient**!

3. **Sharp Universal Finite-Sensor Under-Sampling Non-Uniqueness Theorem (`δ = 0` Exact
   Invisibility on Any Fixed Finite Ray Set) & Concrete Finite Array Witness (`Section 3`):**
   - `parabola3D_line_intersections_le_two` &
     `finite_sensor_array_exact_invisibility_obstruction_3D`:
     Proves via planar-parabola collinearity exclusion (`P(s) = (s, s², 0)` meets any straight line
     in `ℝ³` in at most `2` points) + finite pigeonhole over `2 * S.card + 1` sample centers that
     for **every finite transceiver pair set `S : Finset (R3 × R3)`** on `closedBall 0 R_Ω` and
     every `0 < ε ≤ 1 / 4`, there exists a smooth near-flat conformal metric
     `g_alias = (1 + c_alias) I₃` (`c_alias ≥ 0`, `supp c_alias ⊂ B(0, R_0)`, `c_alias(z_*) > 0`,
     `D_SV(c_alias I₃) ≠ 0`) whose **exact nonlinear Riemannian and Randers boundary distances equal
     flat Euclidean distance `‖q - p‖` (`δ = 0`) at EVERY sensor pair `(p, q) ∈ S`**!
     Thus quantitative mesh density `(h_-, h_+) → 0` is **strictly necessary** for uniqueness.
   - `concrete_finite_sensor_array_9param_witness_3D`: non-vacuous joint finite array + 9-parameter
     Transverse-Traceless metric + solenoidal vortex witness.
-/

@[expose] public section

open MeasureTheory Metric Set Real Matrix Filter
open scoped BigOperators RealInnerProductSpace Topology
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
open MathlibExt.Analysis.Scattering.NearFlatBoundaryRigidityCalibration3D
open MathlibExt.Analysis.Scattering.DisjointPatchBoundaryRigidityStability3D
open MathlibExt.Analysis.Scattering.GaugeFreeSaintVenantBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.ConformalWaveSpeedBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.RandersMagneticBoundaryActionRigidity3D
open MathlibExt.Analysis.Scattering.NonSimpleBoundaryRigidityObstruction3D
open MathlibExt.Analysis.Scattering.MovingMediumAcousticBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.TransverselyIsotropicSeismicBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.GeneralAxisTransverselyIsotropicBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.OrthotropicSeismicBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.FullAnisotropicHarmonicGaugeBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.FullRandersAnisotropicHarmonicBoundaryRigidity3D

namespace MathlibExt.Analysis.Scattering.DiscreteSensorArrayRandersBoundaryRigidity3D

/-! ## Section 1: `C¹` Hermite Cubic Curve Gluing, Directed Randers–Finsler Triangle Inequality &
    Two-Endpoint Lipschitz Continuity -/

/-- Positive 1-homogeneity of `riemSpeed`:
`riemSpeed g z (c • v) = c * riemSpeed g z v` (`0 ≤ c`). -/
lemma riemSpeed_smul_nonneg (g : AnisoMatR 3) (z v : R3) {c : ℝ} (hc : 0 ≤ c) :
    riemSpeed g z (c • v) = c * riemSpeed g z v := by
  unfold riemSpeed
  have hdot : dotProduct (c • v).ofLp ((g z).mulVec (c • v).ofLp) =
      c ^ 2 * dotProduct v.ofLp ((g z).mulVec v.ofLp) := by
    have hcv : (c • v).ofLp = c • v.ofLp := rfl
    rw [hcv, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  rw [hdot, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Positive 1-homogeneity of `randersSpeed3D`:
`randersSpeed3D g A z (c • v) = c * randersSpeed3D g A z v` whenever `0 ≤ c`. -/
lemma randersSpeed3D_smul_nonneg (g : AnisoMatR 3) (A : R3 → R3) (z v : R3)
    {c : ℝ} (hc : 0 ≤ c) :
    randersSpeed3D g A z (c • v) = c * randersSpeed3D g A z v := by
  unfold randersSpeed3D
  rw [riemSpeed_smul_nonneg g z v hc, real_inner_smul_right]
  ring

/-- Hermite cubic transition `φ(u) = 3 u² - 2 u³` on `[0, 1]` with `φ(0) = 0`, `φ(1) = 1`, and
vanishing endpoint derivatives `φ'(0) = φ'(1) = 0`. -/
def hermiteCubic (u : ℝ) : ℝ :=
  3 * u ^ 2 - 2 * u ^ 3

/-- Derivative `φ'(u) = 6 u - 6 u² = 6 u (1 - u)` of `hermiteCubic`. -/
def hermiteCubicDeriv (u : ℝ) : ℝ :=
  6 * u - 6 * u ^ 2

lemma hermiteCubic_zero : hermiteCubic 0 = 0 := by unfold hermiteCubic; ring

lemma hermiteCubic_one : hermiteCubic 1 = 1 := by unfold hermiteCubic; ring

lemma hermiteCubicDeriv_zero : hermiteCubicDeriv 0 = 0 := by unfold hermiteCubicDeriv; ring

lemma hermiteCubicDeriv_one : hermiteCubicDeriv 1 = 0 := by unfold hermiteCubicDeriv; ring

lemma hermiteCubic_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    hermiteCubic u ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hu with ⟨hu0, hu1⟩
  refine ⟨?_, ?_⟩
  · have hfac : hermiteCubic u = u ^ 2 * (3 - 2 * u) := by unfold hermiteCubic; ring
    rw [hfac]
    exact mul_nonneg (sq_nonneg u) (by linarith)
  · have hfac : 1 - hermiteCubic u = (1 - u) ^ 2 * (1 + 2 * u) := by unfold hermiteCubic; ring
    have hnn : 0 ≤ 1 - hermiteCubic u := by
      rw [hfac]
      exact mul_nonneg (sq_nonneg (1 - u)) (by linarith)
    linarith

lemma hermiteCubicDeriv_nonneg {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ hermiteCubicDeriv u := by
  rcases hu with ⟨hu0, hu1⟩
  have hfac : hermiteCubicDeriv u = 6 * u * (1 - u) := by unfold hermiteCubicDeriv; ring
  rw [hfac]
  exact mul_nonneg (by linarith) (by linarith)

lemma hasDerivAt_hermiteCubic (u : ℝ) :
    HasDerivAt hermiteCubic (hermiteCubicDeriv u) u := by
  unfold hermiteCubic hermiteCubicDeriv
  have h2 : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (3 * (2 * u ^ (2 - 1))) u :=
    (hasDerivAt_pow 2 u).const_mul 3
  have h3 : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (2 * (3 * u ^ (3 - 1))) u :=
    (hasDerivAt_pow 3 u).const_mul 2
  convert h2.sub h3 using 1
  ring

/-- Globally `C¹` Hermite-cubic concatenation of two curves `γ₁, γ₂ : ℝ → R3` (`γ₁ 1 = γ₂ 0`). -/
noncomputable def smoothCubicConcat3D (γ₁ γ₂ : ℝ → R3) (t : ℝ) : R3 :=
  if t ≤ 1 / 2 then γ₁ (hermiteCubic (2 * t)) else γ₂ (hermiteCubic (2 * t - 1))

/-- Explicit derivative of `smoothCubicConcat3D γ₁ γ₂`, vanishing continuously at `t = 1 / 2`. -/
noncomputable def smoothCubicConcatDeriv3D (γ₁ γ₂ : ℝ → R3) (t : ℝ) : R3 :=
  if t ≤ 1 / 2 then
    (2 * hermiteCubicDeriv (2 * t)) • deriv γ₁ (hermiteCubic (2 * t))
  else
    (2 * hermiteCubicDeriv (2 * t - 1)) • deriv γ₂ (hermiteCubic (2 * t - 1))

lemma hasDerivAt_smoothCubicConcat3D {γ₁ γ₂ : ℝ → R3}
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂) (hjoin : γ₁ 1 = γ₂ 0) (t : ℝ) :
    HasDerivAt (smoothCubicConcat3D γ₁ γ₂) (smoothCubicConcatDeriv3D γ₁ γ₂ t) t := by
  have hd₁ : ∀ u : ℝ, HasDerivAt γ₁ (deriv γ₁ u) u :=
    fun u => ((contDiff_one_iff_deriv.mp hγ₁).1 u).hasDerivAt
  have hd₂ : ∀ u : ℝ, HasDerivAt γ₂ (deriv γ₂ u) u :=
    fun u => ((contDiff_one_iff_deriv.mp hγ₂).1 u).hasDerivAt
  have hleft_raw : ∀ s : ℝ,
      HasDerivAt (fun x : ℝ => γ₁ (hermiteCubic (2 * x)))
        ((2 * hermiteCubicDeriv (2 * s)) • deriv γ₁ (hermiteCubic (2 * s))) s := fun s => by
    have hlin : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) (2 * 1) s :=
      (hasDerivAt_id s).const_mul (2 : ℝ)
    rw [mul_one] at hlin
    have hphi : HasDerivAt (fun x : ℝ => hermiteCubic (2 * x))
        (hermiteCubicDeriv (2 * s) * 2) s :=
      HasDerivAt.comp s (hasDerivAt_hermiteCubic (2 * s)) hlin
    rw [mul_comm] at hphi
    exact (hd₁ (hermiteCubic (2 * s))).scomp s hphi
  have hright_raw : ∀ s : ℝ,
      HasDerivAt (fun x : ℝ => γ₂ (hermiteCubic (2 * x - 1)))
        ((2 * hermiteCubicDeriv (2 * s - 1)) • deriv γ₂ (hermiteCubic (2 * s - 1))) s :=
    fun s => by
      have hlin : HasDerivAt (fun x : ℝ => (2 : ℝ) * x - 1) (2 * 1) s :=
        ((hasDerivAt_id s).const_mul (2 : ℝ)).sub_const (1 : ℝ)
      rw [mul_one] at hlin
      have hphi0 := (hasDerivAt_hermiteCubic (2 * s - 1)).comp s hlin
      have hphi : HasDerivAt (fun x : ℝ => hermiteCubic (2 * x - 1))
          (hermiteCubicDeriv (2 * s - 1) * 2) s := hphi0
      rw [mul_comm] at hphi
      exact (hd₂ (hermiteCubic (2 * s - 1))).scomp s hphi
  have hcat_pos : ∀ {x : ℝ}, x ≤ 1 / 2 →
      smoothCubicConcat3D γ₁ γ₂ x = γ₁ (hermiteCubic (2 * x)) := fun {x} hx => by
    unfold smoothCubicConcat3D; split_ifs with h
    · rfl
    · exact False.elim (h hx)
  have hcat_neg : ∀ {x : ℝ}, ¬ x ≤ 1 / 2 →
      smoothCubicConcat3D γ₁ γ₂ x = γ₂ (hermiteCubic (2 * x - 1)) := fun {x} hx => by
    unfold smoothCubicConcat3D; split_ifs with h
    · exact False.elim (hx h)
    · rfl
  have hdcat_pos : ∀ {x : ℝ}, x ≤ 1 / 2 →
      smoothCubicConcatDeriv3D γ₁ γ₂ x =
        (2 * hermiteCubicDeriv (2 * x)) • deriv γ₁ (hermiteCubic (2 * x)) := fun {x} hx => by
    unfold smoothCubicConcatDeriv3D; split_ifs with h
    · rfl
    · exact False.elim (h hx)
  have hdcat_neg : ∀ {x : ℝ}, ¬ x ≤ 1 / 2 →
      smoothCubicConcatDeriv3D γ₁ γ₂ x =
        (2 * hermiteCubicDeriv (2 * x - 1)) • deriv γ₂ (hermiteCubic (2 * x - 1)) :=
    fun {x} hx => by
      unfold smoothCubicConcatDeriv3D; split_ifs with h
      · exact False.elim (hx h)
      · rfl
  rcases lt_trichotomy t (1 / 2 : ℝ) with hlt | rfl | hgt
  · have hev : smoothCubicConcat3D γ₁ γ₂ =ᶠ[𝓝 t] fun x => γ₁ (hermiteCubic (2 * x)) :=
      Filter.eventually_of_mem (isOpen_lt continuous_id continuous_const |>.mem_nhds hlt)
        fun _ hx => hcat_pos (le_of_lt hx)
    rw [hdcat_pos (le_of_lt hlt)]
    exact (hleft_raw t).congr_of_eventuallyEq hev
  · have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    have h0 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
    have hval : smoothCubicConcatDeriv3D γ₁ γ₂ (1 / 2) = 0 := by
      rw [hdcat_pos le_rfl, h1, hermiteCubicDeriv_one, mul_zero, zero_smul]
    rw [hval]
    have h_iic : HasDerivWithinAt (smoothCubicConcat3D γ₁ γ₂) 0
        (Set.Iic (1 / 2 : ℝ)) (1 / 2) := by
      have hw := (hleft_raw (1 / 2)).hasDerivWithinAt (s := Set.Iic (1 / 2 : ℝ))
      rw [h1, hermiteCubicDeriv_one, mul_zero, zero_smul] at hw
      exact hw.congr (fun _ hx => hcat_pos hx) (hcat_pos le_rfl)
    have h_ici : HasDerivWithinAt (smoothCubicConcat3D γ₁ γ₂) 0
        (Set.Ici (1 / 2 : ℝ)) (1 / 2) := by
      have hw := (hright_raw (1 / 2)).hasDerivWithinAt (s := Set.Ici (1 / 2 : ℝ))
      rw [h0, hermiteCubicDeriv_zero, mul_zero, zero_smul] at hw
      have hpt : smoothCubicConcat3D γ₁ γ₂ (1 / 2) =
          γ₂ (hermiteCubic (2 * (1 / 2 : ℝ) - 1)) := by
        rw [hcat_pos le_rfl, h0, h1, hermiteCubic_one, hermiteCubic_zero, hjoin]
      refine hw.congr (fun x hx => ?_) hpt
      rcases eq_or_lt_of_le hx with hxeq | hxlt
      · rw [← hxeq]; exact hpt
      · exact hcat_neg (not_le.mpr hxlt)
    have hunion := h_iic.union h_ici
    have huniv : Set.Iic (1 / 2 : ℝ) ∪ Set.Ici (1 / 2 : ℝ) = Set.univ := Set.Iic_union_Ici
    rw [huniv, hasDerivWithinAt_univ] at hunion
    exact hunion
  · have hev : smoothCubicConcat3D γ₁ γ₂ =ᶠ[𝓝 t] fun x => γ₂ (hermiteCubic (2 * x - 1)) :=
      Filter.eventually_of_mem (isOpen_lt continuous_const continuous_id |>.mem_nhds hgt)
        fun _ hx => hcat_neg (not_le.mpr hx)
    rw [hdcat_neg (not_le.mpr hgt)]
    exact (hright_raw t).congr_of_eventuallyEq hev

lemma contDiff_smoothCubicConcat3D {γ₁ γ₂ : ℝ → R3}
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂) (hjoin : γ₁ 1 = γ₂ 0) :
    ContDiff ℝ 1 (smoothCubicConcat3D γ₁ γ₂) := by
  rw [contDiff_one_iff_deriv]
  have hderiv_eq : deriv (smoothCubicConcat3D γ₁ γ₂) = smoothCubicConcatDeriv3D γ₁ γ₂ :=
    funext fun t => (hasDerivAt_smoothCubicConcat3D hγ₁ hγ₂ hjoin t).deriv
  refine ⟨fun t => (hasDerivAt_smoothCubicConcat3D hγ₁ hγ₂ hjoin t).differentiableAt, ?_⟩
  rw [hderiv_eq]
  unfold smoothCubicConcatDeriv3D
  have hc_phi : Continuous hermiteCubic := by unfold hermiteCubic; fun_prop
  have hc_dphi : Continuous hermiteCubicDeriv := by unfold hermiteCubicDeriv; fun_prop
  have hc1 : Continuous (fun t : ℝ =>
      (2 * hermiteCubicDeriv (2 * t)) • deriv γ₁ (hermiteCubic (2 * t))) :=
    (continuous_const.mul (hc_dphi.comp (continuous_const.mul continuous_id))).smul
      ((contDiff_one_iff_deriv.mp hγ₁).2.comp
        (hc_phi.comp (continuous_const.mul continuous_id)))
  have hc2 : Continuous (fun t : ℝ =>
      (2 * hermiteCubicDeriv (2 * t - 1)) • deriv γ₂ (hermiteCubic (2 * t - 1))) :=
    (continuous_const.mul
      (hc_dphi.comp ((continuous_const.mul continuous_id).sub continuous_const))).smul
      ((contDiff_one_iff_deriv.mp hγ₂).2.comp
        (hc_phi.comp ((continuous_const.mul continuous_id).sub continuous_const)))
  refine continuous_if_le continuous_id continuous_const hc1.continuousOn hc2.continuousOn
    fun t ht => ?_
  subst ht
  have h0 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
  have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [h0, h1, hermiteCubicDeriv_one, hermiteCubicDeriv_zero, mul_zero, zero_smul, zero_smul]

/-- `smoothCubicConcat3D γ₁ γ₂` is an `AdmissibleCurve Ω p r` whenever `γ₁` joins `p → q` and `γ₂`
joins `q → r` inside `Ω`! -/
theorem admissibleCurve_smoothCubicConcat3D {Ω : Set R3} {p q r : R3} {γ₁ γ₂ : ℝ → R3}
    (h₁ : AdmissibleCurve Ω p q γ₁) (h₂ : AdmissibleCurve Ω q r γ₂) :
    AdmissibleCurve Ω p r (smoothCubicConcat3D γ₁ γ₂) := by
  rcases h₁ with ⟨h1_0, h1_1, h1_Ω, h1_cd⟩
  rcases h₂ with ⟨h2_0, h2_1, h2_Ω, h2_cd⟩
  refine ⟨?_, ?_, ?_, contDiff_smoothCubicConcat3D h1_cd h2_cd (h1_1.trans h2_0.symm)⟩
  · unfold smoothCubicConcat3D
    split_ifs with h
    · rw [mul_zero, hermiteCubic_zero, h1_0]
    · norm_num at h
  · unfold smoothCubicConcat3D
    split_ifs with h
    · norm_num at h
    · have h1 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
      rw [h1, hermiteCubic_one, h2_1]
  · intro t ht
    unfold smoothCubicConcat3D
    split_ifs with hle
    · exact h1_Ω _ (hermiteCubic_mem_Icc ⟨by linarith [ht.1], by linarith⟩)
    · exact h2_Ω _ (hermiteCubic_mem_Icc ⟨by linarith, by linarith [ht.2]⟩)

/-- **Exact Randers–Finsler Action Additivity under `C¹` Hermite-Cubic Concatenation:** -/
theorem randersCurveAction3D_smoothCubicConcat3D {g : AnisoMatR 3} {A : R3 → R3}
    (hg_cont : ∀ i j : Fin 3, Continuous (fun y => g y i j))
    (hA_cont : ∀ k : Fin 3, Continuous (fun y => A y k))
    {γ₁ γ₂ : ℝ → R3} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂) (hjoin : γ₁ 1 = γ₂ 0) :
    randersCurveAction3D g A (smoothCubicConcat3D γ₁ γ₂) 0 1 =
      randersCurveAction3D g A γ₁ 0 1 + randersCurveAction3D g A γ₂ 0 1 := by
  let Γ := smoothCubicConcat3D γ₁ γ₂
  have hΓ_cd : ContDiff ℝ 1 Γ := contDiff_smoothCubicConcat3D hγ₁ hγ₂ hjoin
  have hΓ_deriv : ∀ t : ℝ, deriv Γ t = smoothCubicConcatDeriv3D γ₁ γ₂ t :=
    fun t => (hasDerivAt_smoothCubicConcat3D hγ₁ hγ₂ hjoin t).deriv
  have hcont_Γ : Continuous (fun t : ℝ => randersSpeed3D g A (Γ t) (deriv Γ t)) :=
    continuous_randersSpeed3D_along_curve hg_cont hA_cont hΓ_cd
  let F₁ : ℝ → ℝ := fun u => randersSpeed3D g A (γ₁ u) (deriv γ₁ u)
  let F₂ : ℝ → ℝ := fun u => randersSpeed3D g A (γ₂ u) (deriv γ₂ u)
  have hF₁_cont : Continuous F₁ := continuous_randersSpeed3D_along_curve hg_cont hA_cont hγ₁
  have hF₂_cont : Continuous F₂ := continuous_randersSpeed3D_along_curve hg_cont hA_cont hγ₂
  unfold randersCurveAction3D
  change ∫ t in (0 : ℝ)..1, randersSpeed3D g A (Γ t) (deriv Γ t) =
    (∫ u in (0 : ℝ)..1, F₁ u) + ∫ u in (0 : ℝ)..1, F₂ u
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_Γ.intervalIntegrable 0 (1 / 2)) (hcont_Γ.intervalIntegrable (1 / 2) 1)]
  have hc_phi : Continuous hermiteCubic := by unfold hermiteCubic; fun_prop
  have hc_dphi : Continuous hermiteCubicDeriv := by unfold hermiteCubicDeriv; fun_prop
  -- First half [0, 1 / 2]:
  have hhalf1 : (∫ t in (0 : ℝ)..(1 / 2), randersSpeed3D g A (Γ t) (deriv Γ t)) =
      ∫ u in (0 : ℝ)..1, F₁ u := by
    have hcongr : Set.EqOn (fun t : ℝ => randersSpeed3D g A (Γ t) (deriv Γ t))
        (fun t : ℝ => F₁ (hermiteCubic (2 * t)) * (2 * hermiteCubicDeriv (2 * t)))
        (Set.uIcc (0 : ℝ) (1 / 2)) := by
      intro t ht
      dsimp only
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rw [hΓ_deriv t]
      have hG : Γ t = γ₁ (hermiteCubic (2 * t)) := by
        dsimp only [Γ]; unfold smoothCubicConcat3D; split_ifs with h
        · rfl
        · exact False.elim (h ht.2)
      have hD : smoothCubicConcatDeriv3D γ₁ γ₂ t =
          (2 * hermiteCubicDeriv (2 * t)) • deriv γ₁ (hermiteCubic (2 * t)) := by
        unfold smoothCubicConcatDeriv3D; split_ifs with h
        · rfl
        · exact False.elim (h ht.2)
      have hnn : 0 ≤ 2 * hermiteCubicDeriv (2 * t) := by
        have h1 := hermiteCubicDeriv_nonneg (u := 2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        linarith
      rw [hG, hD, randersSpeed3D_smul_nonneg g A _ _ hnn, mul_comm]
    rw [intervalIntegral.integral_congr hcongr]
    let G₁ : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, F₁ s
    have hG₁_deriv : ∀ t : ℝ,
        HasDerivAt (fun x : ℝ => G₁ (hermiteCubic (2 * x)))
          (F₁ (hermiteCubic (2 * t)) * (2 * hermiteCubicDeriv (2 * t))) t := fun t => by
      have hGt : HasDerivAt G₁ (F₁ (hermiteCubic (2 * t))) (hermiteCubic (2 * t)) :=
        intervalIntegral.integral_hasDerivAt_right
          (hF₁_cont.intervalIntegrable 0 (hermiteCubic (2 * t)))
          (hF₁_cont.stronglyMeasurableAtFilter volume _) hF₁_cont.continuousAt
      have hlin : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) (2 * 1) t :=
        (hasDerivAt_id t).const_mul (2 : ℝ)
      rw [mul_one] at hlin
      have hphi : HasDerivAt (fun x : ℝ => hermiteCubic (2 * x))
          (hermiteCubicDeriv (2 * t) * 2) t :=
        HasDerivAt.comp t (hasDerivAt_hermiteCubic (2 * t)) hlin
      rw [mul_comm] at hphi
      exact hGt.comp t hphi
    have hint1 : Continuous (fun t : ℝ =>
        F₁ (hermiteCubic (2 * t)) * (2 * hermiteCubicDeriv (2 * t))) :=
      (hF₁_cont.comp (hc_phi.comp (continuous_const.mul continuous_id))).mul
        (continuous_const.mul (hc_dphi.comp (continuous_const.mul continuous_id)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG₁_deriv t)
      (hint1.intervalIntegrable 0 (1 / 2))]
    have h2_half : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    have h2_zero : (2 : ℝ) * 0 = 0 := by norm_num
    rw [h2_half, h2_zero, hermiteCubic_one, hermiteCubic_zero]
    dsimp only [G₁]
    rw [intervalIntegral.integral_same, sub_zero]
  -- Second half [1 / 2, 1]:
  have hhalf2 : (∫ t in (1 / 2 : ℝ)..1, randersSpeed3D g A (Γ t) (deriv Γ t)) =
      ∫ u in (0 : ℝ)..1, F₂ u := by
    have hcongr : Set.EqOn (fun t : ℝ => randersSpeed3D g A (Γ t) (deriv Γ t))
        (fun t : ℝ => F₂ (hermiteCubic (2 * t - 1)) * (2 * hermiteCubicDeriv (2 * t - 1)))
        (Set.uIcc (1 / 2 : ℝ) 1) := by
      intro t ht
      dsimp only
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rw [hΓ_deriv t]
      rcases eq_or_lt_of_le ht.1 with hteq | htgt
      · subst hteq
        have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
        have h0 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
        have hD0 : smoothCubicConcatDeriv3D γ₁ γ₂ (1 / 2) = 0 := by
          unfold smoothCubicConcatDeriv3D
          split_ifs with h
          · rw [h1, hermiteCubicDeriv_one, mul_zero, zero_smul]
          · exact False.elim (h le_rfl)
        rw [hD0, h0, hermiteCubicDeriv_zero, mul_zero, mul_zero]
        have hz0 : randersSpeed3D g A (Γ (1 / 2)) 0 = 0 := by
          have := randersSpeed3D_smul_nonneg g A (Γ (1 / 2)) 0 le_rfl
          simpa using this
        exact hz0
      · have hG : Γ t = γ₂ (hermiteCubic (2 * t - 1)) := by
          dsimp only [Γ]; unfold smoothCubicConcat3D; split_ifs with h
          · exact False.elim ((not_le.mpr htgt) h)
          · rfl
        have hD : smoothCubicConcatDeriv3D γ₁ γ₂ t =
            (2 * hermiteCubicDeriv (2 * t - 1)) • deriv γ₂ (hermiteCubic (2 * t - 1)) := by
          unfold smoothCubicConcatDeriv3D; split_ifs with h
          · exact False.elim ((not_le.mpr htgt) h)
          · rfl
        have hnn : 0 ≤ 2 * hermiteCubicDeriv (2 * t - 1) := by
          have h1 := hermiteCubicDeriv_nonneg (u := 2 * t - 1)
            ⟨by linarith [ht.1], by linarith [ht.2]⟩
          linarith
        rw [hG, hD, randersSpeed3D_smul_nonneg g A _ _ hnn, mul_comm]
    rw [intervalIntegral.integral_congr hcongr]
    let G₂ : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, F₂ s
    have hG₂_deriv : ∀ t : ℝ,
        HasDerivAt (fun x : ℝ => G₂ (hermiteCubic (2 * x - 1)))
          (F₂ (hermiteCubic (2 * t - 1)) * (2 * hermiteCubicDeriv (2 * t - 1))) t := fun t => by
      have hGt : HasDerivAt G₂ (F₂ (hermiteCubic (2 * t - 1))) (hermiteCubic (2 * t - 1)) :=
        intervalIntegral.integral_hasDerivAt_right
          (hF₂_cont.intervalIntegrable 0 (hermiteCubic (2 * t - 1)))
          (hF₂_cont.stronglyMeasurableAtFilter volume _) hF₂_cont.continuousAt
      have hlin : HasDerivAt (fun x : ℝ => (2 : ℝ) * x - 1) (2 * 1) t :=
        ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
      rw [mul_one] at hlin
      have hphi0 := (hasDerivAt_hermiteCubic (2 * t - 1)).comp t hlin
      have hphi : HasDerivAt (fun x : ℝ => hermiteCubic (2 * x - 1))
          (hermiteCubicDeriv (2 * t - 1) * 2) t := hphi0
      rw [mul_comm] at hphi
      exact hGt.comp t hphi
    have hint2 : Continuous (fun t : ℝ =>
        F₂ (hermiteCubic (2 * t - 1)) * (2 * hermiteCubicDeriv (2 * t - 1))) :=
      (hF₂_cont.comp
        (hc_phi.comp ((continuous_const.mul continuous_id).sub continuous_const))).mul
        (continuous_const.mul
          (hc_dphi.comp ((continuous_const.mul continuous_id).sub continuous_const)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG₂_deriv t)
      (hint2.intervalIntegrable (1 / 2) 1)]
    have h2_one : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    have h2_half : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
    rw [h2_one, h2_half, hermiteCubic_one, hermiteCubic_zero]
    dsimp only [G₂]
    rw [intervalIntegral.integral_same, sub_zero]
  rw [hhalf1, hhalf2]

/-- **Directed Randers–Finsler Triangle Inequality on Any Domain `Ω ⊆ ℝ³`:**
Whenever `randersSpeed3D g A ≥ 0` on `Ω` and `p → q`, `q → r` admit `C¹` curves in `Ω`,
$$d_{g, A}(p, r) \le d_{g, A}(p, q) + d_{g, A}(q, r)!$$ -/
theorem randersBoundaryDist3D_triangle {Ω : Set R3} {g : AnisoMatR 3} {A : R3 → R3}
    (hg_cont : ∀ i j : Fin 3, Continuous (fun y => g y i j))
    (hA_cont : ∀ k : Fin 3, Continuous (fun y => A y k))
    (hspd_nn : ∀ y ∈ Ω, ∀ v : R3, 0 ≤ randersSpeed3D g A y v)
    {p q r : R3}
    (hpq : ∃ γ₁ : ℝ → R3, AdmissibleCurve Ω p q γ₁)
    (hqr : ∃ γ₂ : ℝ → R3, AdmissibleCurve Ω q r γ₂) :
    randersBoundaryDist3D Ω g A p r ≤
      randersBoundaryDist3D Ω g A p q + randersBoundaryDist3D Ω g A q r := by
  let S_act : R3 → R3 → Set ℝ := fun a b =>
    {L : ℝ | ∃ γ : ℝ → R3, AdmissibleCurve Ω a b γ ∧ L = randersCurveAction3D g A γ 0 1}
  have hbdd : ∀ a b : R3, BddBelow (S_act a b) := fun a b =>
    ⟨0, fun L hL => by
      rcases hL with ⟨γ, hγ, rfl⟩
      exact intervalIntegral.integral_nonneg zero_le_one fun t ht =>
        hspd_nn (γ t) (hγ.2.2.1 t ht) (deriv γ t)⟩
  rcases hpq with ⟨γ₁₀, hγ₁₀⟩
  rcases hqr with ⟨γ₂₀, hγ₂₀⟩
  have hne_pq : (S_act p q).Nonempty := ⟨_, γ₁₀, hγ₁₀, rfl⟩
  have hne_qr : (S_act q r).Nonempty := ⟨_, γ₂₀, hγ₂₀, rfl⟩
  have hpair : ∀ L₁ ∈ S_act p q, ∀ L₂ ∈ S_act q r,
      randersBoundaryDist3D Ω g A p r ≤ L₁ + L₂ := by
    rintro L₁ ⟨γ₁, h₁, rfl⟩ L₂ ⟨γ₂, h₂, rfl⟩
    apply csInf_le (hbdd p r)
    refine ⟨smoothCubicConcat3D γ₁ γ₂, admissibleCurve_smoothCubicConcat3D h₁ h₂, ?_⟩
    exact (randersCurveAction3D_smoothCubicConcat3D hg_cont hA_cont
      h₁.2.2.2 h₂.2.2.2 (h₁.2.1.trans h₂.1.symm)).symm
  have hstep1 : ∀ L₂ ∈ S_act q r,
      randersBoundaryDist3D Ω g A p r - L₂ ≤ randersBoundaryDist3D Ω g A p q := fun L₂ hL₂ =>
    le_csInf hne_pq fun L₁ hL₁ => sub_le_iff_le_add.mpr (hpair L₁ hL₁ L₂ hL₂)
  have hstep2 : randersBoundaryDist3D Ω g A p r - randersBoundaryDist3D Ω g A p q ≤
      randersBoundaryDist3D Ω g A q r :=
    le_csInf hne_qr fun L₂ hL₂ => sub_le_comm.mp (hstep1 L₂ hL₂)
  linarith

/-- Straight-line chord `σ(t) = (1 - t) • p + t • q` connecting `p` to `q` in a convex domain `Ω`.
-/
noncomputable def straightChordCurve3D (p q : R3) (t : ℝ) : R3 :=
  (1 - t) • p + t • q

lemma hasDerivAt_straightChordCurve3D (p q : R3) (t : ℝ) :
    HasDerivAt (straightChordCurve3D p q) (q - p) t := by
  unfold straightChordCurve3D
  have hsub : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) t := by
    have h0 := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have h0' : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (0 - 1) t := h0
    simpa using h0'
  have h1 : HasDerivAt (fun s : ℝ => (1 - s) • p) ((-1 : ℝ) • p) t := hsub.smul_const p
  have h2 : HasDerivAt (fun s : ℝ => s • q) ((1 : ℝ) • q) t :=
    (hasDerivAt_id t).smul_const q
  have h12 : HasDerivAt (fun s : ℝ => (1 - s) • p + s • q) ((-1 : ℝ) • p + (1 : ℝ) • q) t :=
    h1.add h2
  have hvec : (-1 : ℝ) • p + (1 : ℝ) • q = q - p := by
    ext i; simp [sub_eq_add_neg, add_comm]
  rwa [hvec] at h12

lemma admissibleCurve_straightChordCurve3D {Ω : Set R3} (hΩ : Convex ℝ Ω)
    {p q : R3} (hp : p ∈ Ω) (hq : q ∈ Ω) :
    AdmissibleCurve Ω p q (straightChordCurve3D p q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold straightChordCurve3D; simp
  · unfold straightChordCurve3D; simp
  · intro t ht
    exact hΩ hp hq (by linarith [ht.2]) ht.1 (by ring)
  · rw [contDiff_one_iff_deriv]
    have hd : deriv (straightChordCurve3D p q) = fun _ => q - p :=
      funext fun t => (hasDerivAt_straightChordCurve3D p q t).deriv
    exact ⟨fun t => (hasDerivAt_straightChordCurve3D p q t).differentiableAt,
      by rw [hd]; exact continuous_const⟩

/-- **Straight-Chord Upper Bound on `randersBoundaryDist3D` over Any Convex Domain `Ω`:**
When `|u₁^T h(z) u₂| ≤ ε ‖u₁‖ ‖u₂‖` and `‖A z‖ ≤ ε` (`0 ≤ ε ≤ 1 / 4`),
$$d_{1 + h, A}(p, q) \le \left(\sqrt{1 + \varepsilon} + \varepsilon\right) \|q - p\|!$$ -/
theorem randersBoundaryDist3D_le_chord_of_convex {Ω : Set R3} (hΩ : Convex ℝ Ω)
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {h : AnisoMatR 3} {A : R3 → R3}
    (hh_cont : ∀ i j : Fin 3, Continuous (fun y => h y i j))
    (hA_cont : ∀ k : Fin 3, Continuous (fun y => A y k))
    (hh_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hA_bd : ∀ z : R3, ‖A z‖ ≤ ε)
    {p q : R3} (hp : p ∈ Ω) (hq : q ∈ Ω) :
    randersBoundaryDist3D Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h z) A p q ≤
      (Real.sqrt (1 + ε) + ε) * ‖q - p‖ := by
  let g : AnisoMatR 3 := fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h z
  have hg_cont : ∀ i j : Fin 3, Continuous (fun y => g y i j) := fun i j => by
    have heq : (fun y : R3 => g y i j) =
        fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + h y i j := funext fun _ => rfl
    rw [heq]; exact continuous_const.add (hh_cont i j)
  have hspd_nn : ∀ y : R3, ∀ v : R3, 0 ≤ randersSpeed3D g A y v := fun y v => by
    obtain ⟨h1, h2, -⟩ := randersSpeed3D_near_flat_comparability hε_nn hε_le hh_op hA_bd y v
    have hrv : 0 ≤ (3 / 4 : ℝ) * ‖v‖ := by positivity
    linarith
  have hbdd : BddBelow
      {L : ℝ | ∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ ∧ L = randersCurveAction3D g A γ 0 1} :=
    ⟨0, fun L hL => by
      rcases hL with ⟨γ, _, rfl⟩
      exact intervalIntegral.integral_nonneg zero_le_one fun t _ => hspd_nn (γ t) (deriv γ t)⟩
  have hadm := admissibleCurve_straightChordCurve3D hΩ hp hq
  calc randersBoundaryDist3D Ω g A p q
      ≤ randersCurveAction3D g A (straightChordCurve3D p q) 0 1 :=
        csInf_le hbdd ⟨straightChordCurve3D p q, hadm, rfl⟩
    _ ≤ ∫ _t in (0 : ℝ)..1, (Real.sqrt (1 + ε) + ε) * ‖q - p‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((continuous_randersSpeed3D_along_curve hg_cont hA_cont hadm.2.2.2).intervalIntegrable
            0 1)
          intervalIntegrable_const fun t _ => ?_
        rw [(hasDerivAt_straightChordCurve3D p q t).deriv]
        unfold randersSpeed3D riemSpeed
        have hdot : dotProduct (q - p).ofLp ((g (straightChordCurve3D p q t)).mulVec (q - p).ofLp) ≤
            (1 + ε) * ‖q - p‖ ^ 2 := by
          dsimp only [g]
          rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_self_eq_norm_sq_3D]
          have hhi := (abs_le.mp (hh_op (straightChordCurve3D p q t) (q - p) (q - p))).2
          nlinarith
        have hrt : Real.sqrt
            (dotProduct (q - p).ofLp ((g (straightChordCurve3D p q t)).mulVec (q - p).ofLp)) ≤
            Real.sqrt (1 + ε) * ‖q - p‖ := by
          calc Real.sqrt (dotProduct (q - p).ofLp
                  ((g (straightChordCurve3D p q t)).mulVec (q - p).ofLp))
              ≤ Real.sqrt ((1 + ε) * ‖q - p‖ ^ 2) := Real.sqrt_le_sqrt hdot
            _ = Real.sqrt (1 + ε) * ‖q - p‖ := by
                rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (norm_nonneg _)]
        have hmag : ⟪A (straightChordCurve3D p q t), q - p⟫ ≤ ε * ‖q - p‖ :=
          (le_abs_self _).trans
            ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (hA_bd _) (norm_nonneg _)))
        linarith
    _ = (Real.sqrt (1 + ε) + ε) * ‖q - p‖ := by
        rw [intervalIntegral.integral_const, sub_zero, one_smul]

/-- **Two-Endpoint Lipschitz Continuity of `randersBoundaryDist3D` on Any Convex Domain `Ω`:**
For any `p, p', q, q' ∈ Ω` (`Convex ℝ Ω`) and near-flat `(1 + h, A)` (`0 ≤ ε ≤ 1 / 4`),
$$|d_{1 + h, A}(p, q) - d_{1 + h, A}(p', q')| \le
  \left(\sqrt{1 + \varepsilon} + \varepsilon\right) \left(\|p - p'\| + \|q - q'\|\right)!$$ -/
theorem abs_randersBoundaryDist3D_sub_le_endpoints {Ω : Set R3} (hΩ : Convex ℝ Ω)
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {h : AnisoMatR 3} {A : R3 → R3}
    (hh_cont : ∀ i j : Fin 3, Continuous (fun y => h y i j))
    (hA_cont : ∀ k : Fin 3, Continuous (fun y => A y k))
    (hh_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hA_bd : ∀ z : R3, ‖A z‖ ≤ ε)
    {p p' q q' : R3} (hp : p ∈ Ω) (hp' : p' ∈ Ω) (hq : q ∈ Ω) (hq' : q' ∈ Ω) :
    |randersBoundaryDist3D Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h z) A p q -
      randersBoundaryDist3D Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h z) A p' q'| ≤
      (Real.sqrt (1 + ε) + ε) * (‖p - p'‖ + ‖q - q'‖) := by
  let g : AnisoMatR 3 := fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h z
  have hg_cont : ∀ i j : Fin 3, Continuous (fun y => g y i j) := fun i j => by
    have heq : (fun y : R3 => g y i j) =
        fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + h y i j := funext fun _ => rfl
    rw [heq]; exact continuous_const.add (hh_cont i j)
  have hspd_nn : ∀ y ∈ Ω, ∀ v : R3, 0 ≤ randersSpeed3D g A y v := fun y _ v => by
    obtain ⟨h1, h2, -⟩ := randersSpeed3D_near_flat_comparability hε_nn hε_le hh_op hA_bd y v
    have hrv : 0 ≤ (3 / 4 : ℝ) * ‖v‖ := by positivity
    linarith
  have hdir : ∀ {a₁ a₂ b₁ b₂ : R3}, a₁ ∈ Ω → a₂ ∈ Ω → b₁ ∈ Ω → b₂ ∈ Ω →
      randersBoundaryDist3D Ω g A a₁ b₁ - randersBoundaryDist3D Ω g A a₂ b₂ ≤
        (Real.sqrt (1 + ε) + ε) * (‖a₁ - a₂‖ + ‖b₁ - b₂‖) :=
    fun {a₁ a₂ b₁ b₂} ha₁ ha₂ hb₁ hb₂ => by
      have ht1 := randersBoundaryDist3D_triangle hg_cont hA_cont hspd_nn
        ⟨straightChordCurve3D a₁ a₂, admissibleCurve_straightChordCurve3D hΩ ha₁ ha₂⟩
        ⟨straightChordCurve3D a₂ b₁, admissibleCurve_straightChordCurve3D hΩ ha₂ hb₁⟩
      have ht2 := randersBoundaryDist3D_triangle hg_cont hA_cont hspd_nn
        ⟨straightChordCurve3D a₂ b₂, admissibleCurve_straightChordCurve3D hΩ ha₂ hb₂⟩
        ⟨straightChordCurve3D b₂ b₁, admissibleCurve_straightChordCurve3D hΩ hb₂ hb₁⟩
      have hc1 := randersBoundaryDist3D_le_chord_of_convex hΩ hε_nn hε_le
        hh_cont hA_cont hh_op hA_bd ha₁ ha₂
      have hc2 := randersBoundaryDist3D_le_chord_of_convex hΩ hε_nn hε_le
        hh_cont hA_cont hh_op hA_bd hb₂ hb₁
      rw [norm_sub_rev a₂ a₁] at hc1
      linarith
  rw [abs_le]
  refine ⟨?_, hdir hp hp' hq hq'⟩
  have hrev := hdir hp' hp hq' hq
  rw [norm_sub_rev p' p, norm_sub_rev q' q] at hrev
  linarith

/-! ## Section 2: Finite Discrete Transceiver-Array (`Fin M_- × Fin M_+`) Full 9-Parameter
    Zero-Gauge `H⁴(ℝ³) × H¹(ℝ³)` Disjoint-Patch Squared-Logarithmic Stability -/

/-- **Discrete-Array to Continuous-Patch Bidirectional Travel-Time Transfer Lemma:**
Given any finite source array `P_minus : Fin M_minus → R3` (`⊂ closedBall 0 R_Ω`) covering
`Γ_- = bdryCap3D R_Ω (-θ₀) η_cap` within mesh radius `h_minus ≥ 0`, any finite receiver array
`Q_plus : Fin M_plus → R3` (`⊂ closedBall 0 R_Ω`) covering `Γ_+ = bdryCap3D R_Ω θ₀ η_cap` within
mesh radius `h_plus ≥ 0`, and bidirectional discrete travel-time discrepancy `≤ δ_clock` at the
`M_minus × M_plus` finite transceiver pairs, **every** continuous pair `(p, q) ∈ Γ_- × Γ_+`
satisfies forward and reverse travel-time discrepancy
`≤ δ_clock + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)`! -/
theorem discrete_array_to_continuous_patch_randersDist_3D
    {M_minus M_plus : ℕ} {R_Ω η_cap ε h_minus h_plus δ_clock : ℝ}
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {θ₀ : R3}
    {h₁ h₂ : AnisoMatR 3} {A₁ A₂ : R3 → R3}
    (hh₁_cont : ∀ i j : Fin 3, Continuous (fun z => h₁ z i j))
    (hh₂_cont : ∀ i j : Fin 3, Continuous (fun z => h₂ z i j))
    (hA₁_cont : ∀ k : Fin 3, Continuous (fun z => A₁ z k))
    (hA₂_cont : ∀ k : Fin 3, Continuous (fun z => A₂ z k))
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hA₁_bd : ∀ z : R3, ‖A₁ z‖ ≤ ε) (hA₂_bd : ∀ z : R3, ‖A₂ z‖ ≤ ε)
    {P_minus : Fin M_minus → R3} {Q_plus : Fin M_plus → R3}
    (hP_in : ∀ i : Fin M_minus, P_minus i ∈ Metric.closedBall (0 : R3) R_Ω)
    (hQ_in : ∀ j : Fin M_plus, Q_plus j ∈ Metric.closedBall (0 : R3) R_Ω)
    (hP_mesh : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∃ i : Fin M_minus, ‖p - P_minus i‖ ≤ h_minus)
    (hQ_mesh : ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap, ∃ j : Fin M_plus, ‖q - Q_plus j‖ ≤ h_plus)
    (hfwd_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ (P_minus i) (Q_plus j) -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ (P_minus i) (Q_plus j)| ≤ δ_clock)
    (hrev_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ (Q_plus j) (P_minus i) -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ (Q_plus j) (P_minus i)| ≤ δ_clock) :
    let Ω := Metric.closedBall (0 : R3) R_Ω
    let δ_disc := δ_clock + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)
    (∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |randersBoundaryDist3D Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ p q -
        randersBoundaryDist3D Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ p q| ≤
        δ_disc) ∧
    (∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |randersBoundaryDist3D Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ q p -
        randersBoundaryDist3D Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ q p| ≤
        δ_disc) := by
  intro Ω δ_disc
  have hΩ_conv : Convex ℝ Ω := convex_closedBall (0 : R3) R_Ω
  have hcap_sub : ∀ (u : R3) {x : R3}, x ∈ bdryCap3D R_Ω u η_cap → x ∈ Ω := fun _ {x} hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_eq hx.1
  have hK_nn : 0 ≤ Real.sqrt (1 + ε) + ε := add_nonneg (Real.sqrt_nonneg _) hε_nn
  refine ⟨fun p hp q hq => ?_, fun p hp q hq => ?_⟩
  · obtain ⟨i, hi⟩ := hP_mesh p hp
    obtain ⟨j, hj⟩ := hQ_mesh q hq
    have hpΩ : p ∈ Ω := hcap_sub (-θ₀) hp
    have hqΩ : q ∈ Ω := hcap_sub θ₀ hq
    have hlip1 := abs_randersBoundaryDist3D_sub_le_endpoints hΩ_conv hε_nn hε_le
      hh₁_cont hA₁_cont hh₁_op hA₁_bd hpΩ (hP_in i) hqΩ (hQ_in j)
    have hlip2 := abs_randersBoundaryDist3D_sub_le_endpoints hΩ_conv hε_nn hε_le
      hh₂_cont hA₂_cont hh₂_op hA₂_bd hpΩ (hP_in i) hqΩ (hQ_in j)
    have hmid := hfwd_disc i j
    set d1 := randersBoundaryDist3D Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ p q
    set d1_ij := randersBoundaryDist3D Ω
      (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ (P_minus i) (Q_plus j)
    set d2 := randersBoundaryDist3D Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ p q
    set d2_ij := randersBoundaryDist3D Ω
      (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ (P_minus i) (Q_plus j)
    have htri : |d1 - d2| ≤ |d1 - d1_ij| + |d1_ij - d2_ij| + |d2 - d2_ij| := by
      have hdecomp : d1 - d2 = (d1 - d1_ij) + (d1_ij - d2_ij) - (d2 - d2_ij) := by ring
      rw [hdecomp]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hmesh_bd : (Real.sqrt (1 + ε) + ε) * (‖p - P_minus i‖ + ‖q - Q_plus j‖) ≤
        (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus) :=
      mul_le_mul_of_nonneg_left (add_le_add hi hj) hK_nn
    dsimp only [δ_disc]
    linarith
  · obtain ⟨i, hi⟩ := hP_mesh p hp
    obtain ⟨j, hj⟩ := hQ_mesh q hq
    have hpΩ : p ∈ Ω := hcap_sub (-θ₀) hp
    have hqΩ : q ∈ Ω := hcap_sub θ₀ hq
    have hlip1 := abs_randersBoundaryDist3D_sub_le_endpoints hΩ_conv hε_nn hε_le
      hh₁_cont hA₁_cont hh₁_op hA₁_bd hqΩ (hQ_in j) hpΩ (hP_in i)
    have hlip2 := abs_randersBoundaryDist3D_sub_le_endpoints hΩ_conv hε_nn hε_le
      hh₂_cont hA₂_cont hh₂_op hA₂_bd hqΩ (hQ_in j) hpΩ (hP_in i)
    have hmid := hrev_disc i j
    set d1 := randersBoundaryDist3D Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ q p
    set d1_ji := randersBoundaryDist3D Ω
      (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ (Q_plus j) (P_minus i)
    set d2 := randersBoundaryDist3D Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ q p
    set d2_ji := randersBoundaryDist3D Ω
      (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ (Q_plus j) (P_minus i)
    have htri : |d1 - d2| ≤ |d1 - d1_ji| + |d1_ji - d2_ji| + |d2 - d2_ji| := by
      have hdecomp : d1 - d2 = (d1 - d1_ji) + (d1_ji - d2_ji) - (d2 - d2_ji) := by ring
      rw [hdecomp]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hmesh_bd : (Real.sqrt (1 + ε) + ε) * (‖q - Q_plus j‖ + ‖p - P_minus i‖) ≤
        (Real.sqrt (1 + ε) + ε) * (h_plus + h_minus) :=
      mul_le_mul_of_nonneg_left (add_le_add hj hi) hK_nn
    dsimp only [δ_disc]
    linarith

/-- **Headline Finite Discrete Boundary Sensor-Array (`Fin M_- × Fin M_+`) Full 9-Parameter
Zero-Gauge `H⁴(ℝ³) × H¹(ℝ³)` Disjoint-Patch Squared-Logarithmic Stability (`κ ≠ 1`):**
From **finitely many** noisy bidirectional transceiver travel-time measurements at discrete boundary
sensors `P_minus : Fin M_minus → R3` and `Q_plus : Fin M_plus → R3` covering strictly disjoint
antipodal patches `Γ_- ∩ Γ_+ = ∅` at spatial mesh radii `(h_minus, h_plus)` with clock jitter
`≤ δ_clock`, recovers **all 9 independent scalar parameters** (`6` symmetric anisotropic metric
entries in full 5-level `H⁴(ℝ³)` Sobolev jet + `3` magnetic / Zermelo drift entries in full `H¹(ℝ³)`
Sobolev jet) in `(κ, Coulomb)` harmonic–solenoidal gauge (`κ ≠ 1`) with **zero gauge quotient**! -/
theorem discrete_sensor_array_full_randers_9param_H4_H1_disjoint_patch_log_stability_3D
    {M_minus M_plus : ℕ}
    {R_0 R_Ω η_dir η_cap ε L_grad L_A M_SV0 M_SV1 M_F0 M_F1 κ h_minus h_plus δ_clock : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ_clock) (hhm_nn : 0 ≤ h_minus) (hhp_nn : 0 ≤ h_plus)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hLA_nn : 0 ≤ L_A)
    (hMw_le : (R_Ω * (L_grad + 2 * L_A) + 1) * ε ≤ 1 / 2)
    (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1)
    (hMF0_nn : 0 ≤ M_F0) (hMF1_nn : 0 ≤ M_F1)
    (hκ : κ ≠ 1) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3} {A₁ A₂ : R3 → R3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp_h₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0)
    (hsupp_h₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hA₁_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₁ z k))
    (hA₂_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₂ z k))
    (hsupp_A₁ : ∀ z : R3, R_0 < ‖z‖ → A₁ z = 0)
    (hsupp_A₂ : ∀ z : R3, R_0 < ‖z‖ → A₂ z = 0)
    (hgauge₁ : IsKappaHarmonicCoulombGauge3D κ h₁ A₁)
    (hgauge₂ : IsKappaHarmonicCoulombGauge3D κ h₂ A₂)
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₁) z w| ≤ (L_grad * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₂) z w| ≤ (L_grad * ε) * ‖w‖)
    (hSV₁_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₁ z i j| ≤ M_SV0)
    (hSV₂_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₂ z i j| ≤ M_SV0)
    (hSV₁_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₁ y i j) z| ≤ M_SV1)
    (hSV₂_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₂ y i j) z| ≤ M_SV1)
    (hA₁_bd : ∀ z : R3, ‖A₁ z‖ ≤ ε) (hA₂_bd : ∀ z : R3, ‖A₂ z‖ ≤ ε)
    (hA₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₁ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hA₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₂ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hF₁_bd : ∀ (z : R3) (i j : Fin 3), |curl3D A₁ z i j| ≤ M_F0)
    (hF₂_bd : ∀ (z : R3) (i j : Fin 3), |curl3D A₂ z i j| ≤ M_F0)
    (hF₁_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D A₁ y i j) z| ≤ M_F1)
    (hF₂_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D A₂ y i j) z| ≤ M_F1)
    {P_minus : Fin M_minus → R3} {Q_plus : Fin M_plus → R3}
    (hP_in : ∀ i : Fin M_minus, P_minus i ∈ Metric.closedBall (0 : R3) R_Ω)
    (hQ_in : ∀ j : Fin M_plus, Q_plus j ∈ Metric.closedBall (0 : R3) R_Ω)
    (hP_mesh : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∃ i : Fin M_minus, ‖p - P_minus i‖ ≤ h_minus)
    (hQ_mesh : ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap, ∃ j : Fin M_plus, ‖q - Q_plus j‖ ≤ h_plus)
    (hfwd_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ (P_minus i) (Q_plus j) -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ (P_minus i) (Q_plus j)| ≤ δ_clock)
    (hrev_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ (Q_plus j) (P_minus i) -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ (Q_plus j) (P_minus i)| ≤ δ_clock)
    (hη_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * (L_grad + 2 * L_A) + 1) ^ 2) * ε ^ 2))
    (hη_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * (L_grad + 2 * L_A) + 1) ^ 2) * ε ^ 2) < 1) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let N := Nat.ceil (32 / α)
    let θ_α := (1 / (2 : ℝ)) ^ N
    let L := 3 * R_0
    let δ_disc := δ_clock + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)
    let C_cal := 5 + 9 * (R_Ω * (L_grad + 2 * L_A) + 1) ^ 2
    let η_disc := (2048 * R_0 ^ 2 / α ^ 2) * (2 * δ_disc + 24 * R_Ω * C_cal * ε ^ 2)
    let A_SV := (1 + (2 * M_SV0 + 1) * L ^ 3) * (1 + (θ_α / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_SV ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13) +
      (192 * L ^ 5 * M_SV1 ^ 2) / θ_α ^ 2)
    let A_F := (1 + (2 * M_F0 + 1) * L ^ 3) * (1 + (θ_α / (4 * L)))
    let C_F := 9 * (((A_F ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (14 / (3 * θ_α)) ^ 7) +
      (192 * L ^ 5 * M_F1 ^ 2) / θ_α ^ 2)
    let K_κ := 2 + (6 * κ ^ 2) / (1 - κ) ^ 2
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2) ≤
      6561 * R_0 ^ 8 * K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
        ∫ z : R3, (dR3 a (fun y => h₁ y i j - h₂ y i j) z) ^ 2) ≤
      729 * R_0 ^ 6 * K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (fun y => h₁ y i j - h₂ y i j)) z) ^ 2) ≤
      81 * R_0 ^ 4 * K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (fun y => h₁ y i j - h₂ y i j))) z) ^ 2) ≤
      9 * R_0 ^ 2 * K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (dR3 d (fun y => h₁ y i j - h₂ y i j)))) z) ^ 2) ≤
      K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2)) ∧
    ((∑ k : Fin 3, ∫ z : R3, (A₁ z k - A₂ z k) ^ 2) ≤
      ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / (Real.log (1 / η_disc)) ^ 2) ∧
    ((∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => A₁ y k - A₂ y k) z) ^ 2) ≤
      ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_disc)) ^ 2) := by
  intro α N θ_α L δ_disc C_cal η_disc A_SV C_SV A_F C_F K_κ
  obtain ⟨hfwd_cont, hrev_cont⟩ := discrete_array_to_continuous_patch_randersDist_3D
    hε_nn hε_le
    (fun i j => (hh₁_cd i j).continuous) (fun i j => (hh₂_cd i j).continuous)
    (fun k => (hA₁_cd k).continuous) (fun k => (hA₂_cd k).continuous)
    hh₁_op hh₂_op hA₁_bd hA₂_bd hP_in hQ_in hP_mesh hQ_mesh hfwd_disc hrev_disc
  have hδ_disc_nn : 0 ≤ δ_disc := by
    have hK_nn : 0 ≤ Real.sqrt (1 + ε) + ε := add_nonneg (Real.sqrt_nonneg _) hε_nn
    dsimp only [δ_disc]
    positivity
  exact full_randers_9param_harmonic_coulomb_H4_H1_disjoint_patch_log_stability_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hδ_disc_nn hε_nn hε_le
    hLg_nn hLA_nn hMw_le hMSV0_nn hMSV1_nn hMF0_nn hMF1_nn hκ hθ₀
    hh₁_cd hh₂_cd hh₁_symm hh₂_symm hsupp_h₁ hsupp_h₂
    hA₁_cd hA₂_cd hsupp_A₁ hsupp_A₂ hgauge₁ hgauge₂
    hh₁_op hh₂_op hQ₁_lip hQ₂_lip hSV₁_bd hSV₂_bd hSV₁_d hSV₂_d
    hA₁_bd hA₂_bd hA₁_lip hA₂_lip hF₁_bd hF₂_bd hF₁_d hF₂_d
    hfwd_cont hrev_cont hη_pos hη_lt1

/-- **Discrete Celestial / Optical Beacon Array (`Fin M_- × Fin M_+`) Stationary `(3+1)`D
Lorentzian Fermat Arrival-Time Stability in De Donder–Coulomb Gauge (`κ = 1/2`):** -/
theorem discrete_sensor_array_stationary_fermat_deDonder_coulomb_log_stability_3D
    {M_minus M_plus : ℕ}
    {R_0 R_Ω η_dir η_cap ε L_grad L_A M_SV0 M_SV1 M_F0 M_F1 h_minus h_plus δ_clock : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ_clock) (hhm_nn : 0 ≤ h_minus) (hhp_nn : 0 ≤ h_plus)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hLA_nn : 0 ≤ L_A)
    (hMw_le : (R_Ω * (L_grad + 2 * L_A) + 1) * ε ≤ 1 / 2)
    (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1)
    (hMF0_nn : 0 ≤ M_F0) (hMF1_nn : 0 ≤ M_F1)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3} {ω₁ ω₂ : R3 → R3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp_h₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0)
    (hsupp_h₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hω₁_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => ω₁ z k))
    (hω₂_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => ω₂ z k))
    (hsupp_ω₁ : ∀ z : R3, R_0 < ‖z‖ → ω₁ z = 0)
    (hsupp_ω₂ : ∀ z : R3, R_0 < ‖z‖ → ω₂ z = 0)
    (hgauge₁ : IsDeDonderCoulombGauge3D h₁ ω₁)
    (hgauge₂ : IsDeDonderCoulombGauge3D h₂ ω₂)
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₁) z w| ≤ (L_grad * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₂) z w| ≤ (L_grad * ε) * ‖w‖)
    (hSV₁_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₁ z i j| ≤ M_SV0)
    (hSV₂_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₂ z i j| ≤ M_SV0)
    (hSV₁_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₁ y i j) z| ≤ M_SV1)
    (hSV₂_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₂ y i j) z| ≤ M_SV1)
    (hω₁_bd : ∀ z : R3, ‖ω₁ z‖ ≤ ε) (hω₂_bd : ∀ z : R3, ‖ω₂ z‖ ≤ ε)
    (hω₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, ω₁ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hω₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, ω₂ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hF₁_bd : ∀ (z : R3) (i j : Fin 3), |curl3D ω₁ z i j| ≤ M_F0)
    (hF₂_bd : ∀ (z : R3) (i j : Fin 3), |curl3D ω₂ z i j| ≤ M_F0)
    (hF₁_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D ω₁ y i j) z| ≤ M_F1)
    (hF₂_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D ω₂ y i j) z| ≤ M_F1)
    {P_minus : Fin M_minus → R3} {Q_plus : Fin M_plus → R3}
    (hP_in : ∀ i : Fin M_minus, P_minus i ∈ Metric.closedBall (0 : R3) R_Ω)
    (hQ_in : ∀ j : Fin M_plus, Q_plus j ∈ Metric.closedBall (0 : R3) R_Ω)
    (hP_mesh : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∃ i : Fin M_minus, ‖p - P_minus i‖ ≤ h_minus)
    (hQ_mesh : ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap, ∃ j : Fin M_plus, ‖q - Q_plus j‖ ≤ h_plus)
    (hfwd_fermat : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |stationaryFermatArrivalDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) ω₁ (P_minus i) (Q_plus j) -
        stationaryFermatArrivalDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) ω₂ (P_minus i) (Q_plus j)| ≤ δ_clock)
    (hrev_fermat : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |stationaryFermatArrivalDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) ω₁ (Q_plus j) (P_minus i) -
        stationaryFermatArrivalDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) ω₂ (Q_plus j) (P_minus i)| ≤ δ_clock)
    (hη_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * (L_grad + 2 * L_A) + 1) ^ 2) * ε ^ 2))
    (hη_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * (L_grad + 2 * L_A) + 1) ^ 2) * ε ^ 2) < 1) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let N := Nat.ceil (32 / α)
    let θ_α := (1 / (2 : ℝ)) ^ N
    let L := 3 * R_0
    let δ_disc := δ_clock + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)
    let C_cal := 5 + 9 * (R_Ω * (L_grad + 2 * L_A) + 1) ^ 2
    let η_disc := (2048 * R_0 ^ 2 / α ^ 2) * (2 * δ_disc + 24 * R_Ω * C_cal * ε ^ 2)
    let A_SV := (1 + (2 * M_SV0 + 1) * L ^ 3) * (1 + (θ_α / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_SV ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13) +
      (192 * L ^ 5 * M_SV1 ^ 2) / θ_α ^ 2)
    let A_F := (1 + (2 * M_F0 + 1) * L ^ 3) * (1 + (θ_α / (4 * L)))
    let C_F := 9 * (((A_F ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (14 / (3 * θ_α)) ^ 7) +
      (192 * L ^ 5 * M_F1 ^ 2) / θ_α ^ 2)
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2) ≤
      (52488 * R_0 ^ 8 * C_SV) / (Real.log (1 / η_disc)) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
        ∫ z : R3, (dR3 a (fun y => h₁ y i j - h₂ y i j) z) ^ 2) ≤
      (5832 * R_0 ^ 6 * C_SV) / (Real.log (1 / η_disc)) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (fun y => h₁ y i j - h₂ y i j)) z) ^ 2) ≤
      (648 * R_0 ^ 4 * C_SV) / (Real.log (1 / η_disc)) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (fun y => h₁ y i j - h₂ y i j))) z) ^ 2) ≤
      (72 * R_0 ^ 2 * C_SV) / (Real.log (1 / η_disc)) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (dR3 d (fun y => h₁ y i j - h₂ y i j)))) z) ^ 2) ≤
      (8 * C_SV) / (Real.log (1 / η_disc)) ^ 2) ∧
    ((∑ k : Fin 3, ∫ z : R3, (ω₁ z k - ω₂ z k) ^ 2) ≤
      ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / (Real.log (1 / η_disc)) ^ 2) ∧
    ((∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => ω₁ y k - ω₂ y k) z) ^ 2) ≤
      ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_disc)) ^ 2) := by
  intro α N θ_α L δ_disc C_cal η_disc A_SV C_SV A_F C_F
  obtain ⟨hdisj, b0, b1, b2, b3, b4, bA0, bA1⟩ :=
    discrete_sensor_array_full_randers_9param_H4_H1_disjoint_patch_log_stability_3D
      (κ := 1 / 2) hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le
      hδ_nn hhm_nn hhp_nn hε_nn hε_le hLg_nn hLA_nn hMw_le
      hMSV0_nn hMSV1_nn hMF0_nn hMF1_nn (by norm_num) hθ₀
      hh₁_cd hh₂_cd hh₁_symm hh₂_symm hsupp_h₁ hsupp_h₂
      hω₁_cd hω₂_cd hsupp_ω₁ hsupp_ω₂ hgauge₁ hgauge₂
      hh₁_op hh₂_op hQ₁_lip hQ₂_lip hSV₁_bd hSV₂_bd hSV₁_d hSV₂_d
      hω₁_bd hω₂_bd hω₁_lip hω₂_lip hF₁_bd hF₂_bd hF₁_d hF₂_d
      hP_in hQ_in hP_mesh hQ_mesh hfwd_fermat hrev_fermat hη_pos hη_lt1
  exact ⟨hdisj,
    b0.trans_eq (by ring),
    b1.trans_eq (by ring),
    b2.trans_eq (by ring),
    b3.trans_eq (by ring),
    b4.trans_eq (by ring),
    bA0, bA1⟩

/-! ## Section 3: Sharp Universal Finite-Sensor Under-Sampling Non-Uniqueness (`δ = 0` Exact
    Invisibility on Any Fixed Finite Transceiver Set) & Concrete Finite Array Witness -/

/-- Planar parabola point `P(s) = (s, s², 0) ∈ ℝ³` used to evade any finite family of straight
chords via Vandermonde / cross-ratio collinearity exclusion. -/
noncomputable def parabolaPt3D (s : ℝ) : R3 :=
  mkR3 s (s ^ 2) 0

/-- Straight chord segment `chordSet3D p q = {(1 - t) • p + t • q | t ∈ [0, 1]} ⊆ ℝ³`. -/
noncomputable def chordSet3D (p q : R3) : Set R3 :=
  straightChordCurve3D p q '' Set.Icc (0 : ℝ) 1

/-- **Planar-Parabola Collinearity Exclusion (`|P(ℝ) ∩ [p, q]| ≤ 2`):**
No straight chord `chordSet3D p q` in `ℝ³` can contain three distinct points of
`s ↦ parabolaPt3D s = (s, s², 0)`! -/
theorem parabola3D_line_intersections_le_two (p q : R3) {s₁ s₂ s₃ : ℝ}
    (h₁ : parabolaPt3D s₁ ∈ chordSet3D p q)
    (h₂ : parabolaPt3D s₂ ∈ chordSet3D p q)
    (h₃ : parabolaPt3D s₃ ∈ chordSet3D p q) :
    s₁ = s₂ ∨ s₁ = s₃ ∨ s₂ = s₃ := by
  rcases h₁ with ⟨t₁, _, ht₁⟩
  rcases h₂ with ⟨t₂, _, ht₂⟩
  rcases h₃ with ⟨t₃, _, ht₃⟩
  have hc0 : ∀ t s : ℝ, straightChordCurve3D p q t = parabolaPt3D s →
      (1 - t) * p 0 + t * q 0 = s := fun t s h => by
    have h0 := congrArg (fun v : R3 => v 0) h
    simpa [straightChordCurve3D, parabolaPt3D, mkR3] using h0
  have hc1 : ∀ t s : ℝ, straightChordCurve3D p q t = parabolaPt3D s →
      (1 - t) * p 1 + t * q 1 = s ^ 2 := fun t s h => by
    have h1' := congrArg (fun v : R3 => v 1) h
    simpa [straightChordCurve3D, parabolaPt3D, mkR3] using h1'
  have e10 := hc0 t₁ s₁ ht₁
  have e20 := hc0 t₂ s₂ ht₂
  have e30 := hc0 t₃ s₃ ht₃
  have e11 := hc1 t₁ s₁ ht₁
  have e21 := hc1 t₂ s₂ ht₂
  have e31 := hc1 t₃ s₃ ht₃
  have hd20 : s₂ - s₁ = (t₂ - t₁) * (q 0 - p 0) := by linarith
  have hd30 : s₃ - s₁ = (t₃ - t₁) * (q 0 - p 0) := by linarith
  have hd21 : s₂ ^ 2 - s₁ ^ 2 = (t₂ - t₁) * (q 1 - p 1) := by linarith
  have hd31 : s₃ ^ 2 - s₁ ^ 2 = (t₃ - t₁) * (q 1 - p 1) := by linarith
  have hdet : (s₂ - s₁) * (s₃ - s₁) * (s₃ - s₂) = 0 := by
    calc (s₂ - s₁) * (s₃ - s₁) * (s₃ - s₂)
        = (s₂ - s₁) * (s₃ ^ 2 - s₁ ^ 2) - (s₃ - s₁) * (s₂ ^ 2 - s₁ ^ 2) := by ring
      _ = ((t₂ - t₁) * (q 0 - p 0)) * ((t₃ - t₁) * (q 1 - p 1)) -
            ((t₃ - t₁) * (q 0 - p 0)) * ((t₂ - t₁) * (q 1 - p 1)) := by
          rw [hd20, hd30, hd21, hd31]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hdet with h12_13 | h32
  · rcases mul_eq_zero.mp h12_13 with h21 | h31
    · left; linarith
    · right; left; linarith
  · right; right; linarith

/-- Finite pigeonhole existence of an interior ball `closedBall z_* r_* ⊂ ball 0 R_0` completely
disjoint from **every** straight chord `chordSet3D e.1 e.2` of any finite sensor pair set
`S : Finset (R3 × R3)`! -/
lemma exists_interior_ball_disjoint_finite_chords_3D {R_0 : ℝ} (hR0_pos : 0 < R_0)
    (S : Finset (R3 × R3)) :
    ∃ (z_star : R3) (r_star : ℝ),
      0 < r_star ∧
      (∀ z : R3, R_0 < ‖z‖ → r_star < ‖z - z_star‖) ∧
      (∀ e ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        r_star < ‖straightChordCurve3D e.1 e.2 t - z_star‖) := by
  classical
  let M : ℕ := S.card
  let N_pts : ℕ := 2 * M + 1
  have hN_pos : 0 < (N_pts : ℝ) := by positivity
  let ρ : ℝ := min (R_0 / 4) (1 / 2)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ_le_R : ρ ≤ R_0 / 4 := min_le_left _ _
  have hρ_le_half : ρ ≤ 1 / 2 := min_le_right _ _
  let s_fn : ℕ → ℝ := fun k => ρ * ((k : ℝ) / (N_pts : ℝ))
  have hs_inj : ∀ a b : ℕ, s_fn a = s_fn b → a = b := fun a b hab => by
    dsimp only [s_fn] at hab
    have hdiv : (a : ℝ) / (N_pts : ℝ) = (b : ℝ) / (N_pts : ℝ) :=
      mul_left_cancel₀ hρ_pos.ne' hab
    have hcast : (a : ℝ) = (b : ℝ) := (div_left_inj₀ hN_pos.ne').mp hdiv
    exact Nat.cast_injective hcast
  let U_idx : Finset ℕ := Finset.range N_pts
  let B : R3 × R3 → Finset ℕ := fun e =>
    U_idx.filter fun k => parabolaPt3D (s_fn k) ∈ chordSet3D e.1 e.2
  have hB_card : ∀ e ∈ S, (B e).card ≤ 2 := fun e _ => by
    by_contra hgt
    have h2lt : 2 < (B e).card := Nat.lt_of_not_ge hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h2lt
    have ha_mem := (Finset.mem_filter.mp ha).2
    have hb_mem := (Finset.mem_filter.mp hb).2
    have hc_mem := (Finset.mem_filter.mp hc).2
    rcases parabola3D_line_intersections_le_two e.1 e.2 ha_mem hb_mem hc_mem with h1 | h2 | h3
    · exact hab (hs_inj a b h1)
    · exact hac (hs_inj a c h2)
    · exact hbc (hs_inj b c h3)
  have hbi_le : (S.biUnion B).card ≤ 2 * M := by
    calc (S.biUnion B).card
        ≤ ∑ e ∈ S, (B e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ S, 2 := Finset.sum_le_sum hB_card
      _ = 2 * M := by simp [M, mul_comm]
  have hnot_sub : ¬ U_idx ⊆ S.biUnion B := by
    intro hsub
    have hle := Finset.card_le_card hsub
    have hU_card : U_idx.card = 2 * M + 1 := Finset.card_range N_pts
    omega
  obtain ⟨k_star, hk_U, hk_not⟩ := Finset.not_subset.mp hnot_sub
  let z_star : R3 := parabolaPt3D (s_fn k_star)
  have hsk_lt : s_fn k_star < ρ := by
    have hk_lt : (k_star : ℝ) < (N_pts : ℝ) := by
      exact_mod_cast Finset.mem_range.mp hk_U
    dsimp only [s_fn]
    calc ρ * ((k_star : ℝ) / (N_pts : ℝ))
        < ρ * 1 := mul_lt_mul_of_pos_left ((div_lt_one hN_pos).mpr hk_lt) hρ_pos
      _ = ρ := mul_one ρ
  have hsk_nn : 0 ≤ s_fn k_star := by dsimp only [s_fn]; positivity
  have hz_norm : ‖z_star‖ < R_0 / 2 := by
    have hz0 : z_star 0 = s_fn k_star := rfl
    have hz1 : z_star 1 = (s_fn k_star) ^ 2 := rfl
    have hz2 : z_star 2 = 0 := rfl
    have hnsq : ‖z_star‖ ^ 2 ≤ 2 * ρ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hz0, hz1, hz2]
      simp only [Real.norm_eq_abs, sq_abs]
      have hle1 : s_fn k_star ≤ 1 := hsk_lt.le.trans (hρ_le_half.trans (by norm_num))
      have hs2_le1 : (s_fn k_star) ^ 2 ≤ 1 := by nlinarith [hsk_nn, hle1]
      have h4 : ((s_fn k_star) ^ 2) ^ 2 ≤ (s_fn k_star) ^ 2 := by
        nlinarith [sq_nonneg (s_fn k_star), hs2_le1]
      have h2 : (s_fn k_star) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hsk_nn hsk_lt.le 2
      linarith
    have hlt_sq : ‖z_star‖ ^ 2 < (R_0 / 2) ^ 2 := by
      have : 2 * ρ ^ 2 ≤ 2 * (R_0 / 4) ^ 2 := by nlinarith [hρ_pos, hρ_le_R]
      nlinarith [hR0_pos]
    nlinarith [norm_nonneg z_star, hR0_pos]
  -- Closed union of finite compact chords:
  let K_all : Set R3 := ⋃ e ∈ (S : Set (R3 × R3)), chordSet3D e.1 e.2
  have hK_closed : IsClosed K_all := by
    refine S.finite_toSet.isClosed_biUnion fun e _ => ?_
    have hc_chord : Continuous (straightChordCurve3D e.1 e.2) :=
      (contDiff_one_iff_deriv.mp
        (admissibleCurve_straightChordCurve3D convex_univ
          (Set.mem_univ e.1) (Set.mem_univ e.2)).2.2.2).1.continuous
    exact (isCompact_Icc.image hc_chord).isClosed
  have hz_not_K : z_star ∉ K_all := by
    intro hmem
    rw [Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨e, heS, he_ch⟩
    apply hk_not
    rw [Finset.mem_biUnion]
    exact ⟨e, heS, Finset.mem_filter.mpr ⟨hk_U, he_ch⟩⟩
  obtain ⟨δ_sep, hδ_pos, hball_disj⟩ :=
    Metric.isOpen_iff.mp hK_closed.isOpen_compl z_star hz_not_K
  let r_star : ℝ := min (R_0 / 4) (δ_sep / 2)
  have hr_pos : 0 < r_star := lt_min (by positivity) (by positivity)
  have hr_le_R : r_star ≤ R_0 / 4 := min_le_left _ _
  have hr_lt_δ : r_star < δ_sep := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨z_star, r_star, hr_pos, ?_, ?_⟩
  · intro z hz
    have htri := norm_le_norm_sub_add z z_star
    linarith [hz_norm, hr_le_R]
  · intro e heS t ht
    by_contra hle
    have hle' : ‖straightChordCurve3D e.1 e.2 t - z_star‖ ≤ r_star := not_lt.mp hle
    have hmem_ball : straightChordCurve3D e.1 e.2 t ∈ Metric.ball z_star δ_sep := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hle'.trans_lt hr_lt_δ
    have hnot := hball_disj hmem_ball
    apply hnot
    rw [Set.mem_iUnion₂]
    exact ⟨e, heS, t, ht, rfl⟩

/-- **Sharp Universal Finite-Sensor Under-Sampling Non-Uniqueness Theorem (`δ = 0` Exact
Invisibility on Any Fixed Finite Transceiver Set `S : Finset (R3 × R3)`):**
For **every** core radius `0 < R_0`, domain radius `3 * R_0 ≤ R_Ω`, near-flat threshold
`0 < ε ≤ 1 / 4`, and **arbitrary finite set of boundary/interior transceiver pairs**
`S : Finset (R3 × R3)` (`∀ e ∈ S, e.1 ∈ closedBall 0 R_Ω ∧ e.2 ∈ closedBall 0 R_Ω` — regardless of
how large `S.card` is!), there exists a smooth `C^∞_c(B(0, R_0))` nonnegative conformal metric
perturbation `c_alias : R3 → ℝ` (`h_alias = conformalAniso3D c_alias`) such that:
1. `c_alias` is strictly non-zero (`∃ z_star, c_alias z_star = ε / 2 > 0`) and has strictly
   non-zero gauge-invariant Saint-Venant curvature (`∃ y, saintVenantSol3D h_alias y ≠ 0`),
2. `0 ≤ c_alias z ≤ ε` everywhere and `c_alias z = 0` for `R_0 < ‖z‖`,
3. Yet for **every** transceiver pair `(p, q) ∈ S`, **both** the exact nonlinear Riemannian
   boundary distance `riemDist` AND the exact nonlinear Randers–Finsler distance
   `randersBoundaryDist3D` (`A = 0`) agree **with zero error (`δ = 0`)** with flat Euclidean space
   `‖q - p‖`! -/
theorem finite_sensor_array_exact_invisibility_obstruction_3D
    {R_0 R_Ω ε : ℝ} (hR0_pos : 0 < R_0) (_hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_pos : 0 < ε) (_hε_le : ε ≤ 1 / 4)
    (S : Finset (R3 × R3))
    (hS_in : ∀ e ∈ S,
      e.1 ∈ Metric.closedBall (0 : R3) R_Ω ∧ e.2 ∈ Metric.closedBall (0 : R3) R_Ω) :
    ∃ (c_alias : R3 → ℝ) (z_star : R3),
      (∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) c_alias) ∧
      (∀ z : R3, R_0 < ‖z‖ → c_alias z = 0) ∧
      (∀ z : R3, 0 ≤ c_alias z ∧ c_alias z ≤ ε) ∧
      c_alias z_star = ε / 2 ∧
      (∃ y : R3, saintVenantSol3D (conformalAniso3D c_alias) y ≠ 0) ∧
      (∀ e ∈ S,
        let Ω := Metric.closedBall (0 : R3) R_Ω
        let g_alias : AnisoMatR 3 :=
          fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c_alias z
        let g_flat : AnisoMatR 3 := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)
        riemDist Ω g_alias e.1 e.2 = ‖e.2 - e.1‖ ∧
        riemDist Ω g_flat e.1 e.2 = ‖e.2 - e.1‖ ∧
        randersBoundaryDist3D Ω g_alias 0 e.1 e.2 = ‖e.2 - e.1‖ ∧
        randersBoundaryDist3D Ω g_flat 0 e.1 e.2 = ‖e.2 - e.1‖) := by
  classical
  obtain ⟨z_star, r_star, hr_pos, hout_R0, hout_S⟩ :=
    exists_interior_ball_disjoint_finite_chords_3D hR0_pos S
  let c_alias : R3 → ℝ := fun z => (ε / 2) * airyCutoff3D r_star (z - z_star)
  have hcut_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) (airyCutoff3D r_star) := fun m => by
    have hproj : ∀ k : Fin 3, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun w : R3 => w k) := fun k =>
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff
    have hsum := contDiff_finsetSum3D Finset.univ fun k _ => (hproj k).pow 2
    unfold airyCutoff3D
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsum).div_const _)
  have hc_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) c_alias := fun m =>
    contDiff_const.mul ((hcut_cd m).comp (contDiff_id.sub contDiff_const))
  have hcut_zero : ∀ w : R3, r_star < ‖w‖ → airyCutoff3D r_star w = 0 := fun w hw => by
    unfold airyCutoff3D
    apply Real.smoothTransition.zero_of_nonpos
    rw [← norm_sq_R3_eq_sum, div_nonpos_iff]
    right; refine ⟨?_, by positivity⟩
    have hsq := pow_lt_pow_left₀ hw hr_pos.le two_ne_zero
    nlinarith [hr_pos, hsq]
  have hc_supp : ∀ z : R3, R_0 < ‖z‖ → c_alias z = 0 := fun z hz => by
    dsimp only [c_alias]
    rw [hcut_zero (z - z_star) (hout_R0 z hz), mul_zero]
  have hc_bds : ∀ z : R3, 0 ≤ c_alias z ∧ c_alias z ≤ ε := fun z => by
    dsimp only [c_alias]
    have h0 : 0 ≤ airyCutoff3D r_star (z - z_star) := by
      unfold airyCutoff3D; exact Real.smoothTransition.nonneg _
    have h1 : airyCutoff3D r_star (z - z_star) ≤ 1 := by
      unfold airyCutoff3D; exact Real.smoothTransition.le_one _
    refine ⟨mul_nonneg (by positivity) h0, ?_⟩
    nlinarith
  have hc_zstar : c_alias z_star = ε / 2 := by
    dsimp only [c_alias]
    rw [sub_self]
    have h1 : airyCutoff3D r_star 0 = 1 := by
      unfold airyCutoff3D
      apply Real.smoothTransition.one_of_one_le
      rw [← norm_sq_R3_eq_sum, norm_zero, one_le_div (by positivity)]
      linarith [sq_pos_of_pos hr_pos]
    rw [h1, mul_one]
  -- Non-vanishing Saint-Venant curvature via biharmonic_coercivity_L2_3D:
  have hSV_ne : ∃ y : R3, saintVenantSol3D (conformalAniso3D c_alias) y ≠ 0 := by
    by_contra hall0
    have hSV0 : ∀ y : R3, saintVenantSol3D (conformalAniso3D c_alias) y = 0 :=
      fun y => Classical.not_not.mp fun hne => hall0 ⟨y, hne⟩
    have hbih0 : ∀ y : R3, lapAnisoScalar3D (lapAnisoScalar3D c_alias) y = 0 := fun y => by
      have htr := trace_saintVenantSol3D_conformalAniso3D (hc_cd 4) y
      simp_rw [hSV0 y, Matrix.zero_apply, Finset.sum_const_zero] at htr
      linarith
    have hcoerc := biharmonic_coercivity_L2_3D hR0_pos (hc_cd 4) hc_supp
    simp_rw [hbih0, zero_pow two_ne_zero, integral_zero, mul_zero] at hcoerc
    have hint_eq0 : ∫ z : R3, (c_alias z) ^ 2 = 0 :=
      le_antisymm hcoerc (integral_nonneg fun _ => sq_nonneg _)
    have hcs : HasCompactSupport (fun z : R3 => (c_alias z) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (by
            change (c_alias z) ^ 2 = 0
            rw [hc_supp z (not_le.mp hgt), zero_pow two_ne_zero])
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _)
      (((hc_cd 0).continuous.pow 2).integrable_of_hasCompactSupport hcs)).mp hint_eq0
    have hpt := ((hc_cd 0).continuous.pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
    have hz0 : c_alias z_star = 0 := sq_eq_zero_iff.mp (congrFun hpt z_star)
    linarith [hc_zstar, hε_pos]
  -- General exact Euclidean chord distance lemma when g ≥ I₃ everywhere and g = I₃ on chord(p, q):
  let Ω := Metric.closedBall (0 : R3) R_Ω
  have hΩ_conv : Convex ℝ Ω := convex_closedBall (0 : R3) R_Ω
  have hexact_dist : ∀ (g : AnisoMatR 3) (p q : R3),
      p ∈ Ω → q ∈ Ω →
      (∀ i j : Fin 3, Continuous (fun z => g z i j)) →
      (∀ z v : R3, ‖v‖ ≤ riemSpeed g z v) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, g (straightChordCurve3D p q t) = 1) →
      riemDist Ω g p q = ‖q - p‖ ∧ randersBoundaryDist3D Ω g 0 p q = ‖q - p‖ := by
    intro g p q hp hq hg_cont hge hchord_one
    have hlen_ge : ∀ γ : ℝ → R3, AdmissibleCurve Ω p q γ → ‖q - p‖ ≤ riemCurveLen g γ 0 1 := by
      intro γ hγ
      by_cases hpq : q = p
      · subst hpq; rw [sub_self, norm_zero]
        exact intervalIntegral.integral_nonneg zero_le_one fun t _ =>
          (norm_nonneg _).trans (hge (γ t) (deriv γ t))
      · have hnqp : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
        let u_dir : R3 := (‖q - p‖⁻¹) • (q - p)
        have hu_norm : ‖u_dir‖ = 1 := by
          dsimp only [u_dir]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnqp),
            inv_mul_cancel₀ hnqp.ne']
        have hu_qp : ⟪u_dir, q - p⟫ = ‖q - p‖ := by
          dsimp only [u_dir]
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
          field_simp [hnqp.ne']
        have hftc : (∫ t in (0 : ℝ)..1, ⟪u_dir, deriv γ t⟫) = ⟪u_dir, q - p⟫ := by
          have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ⟪u_dir, γ s⟫) ⟪u_dir, deriv γ t⟫ t :=
            fun t => by
              have hd0 := (hasDerivAt_const t u_dir).inner ℝ
                (((contDiff_one_iff_deriv.mp hγ.2.2.2).1 t).hasDerivAt)
              rwa [inner_zero_left, add_zero] at hd0
          have hcont_in : Continuous (fun t : ℝ => ⟪u_dir, deriv γ t⟫) :=
            continuous_const.inner (contDiff_one_iff_deriv.mp hγ.2.2.2).2
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
            (hcont_in.intervalIntegrable 0 1), hγ.2.1, hγ.1, ← inner_sub_right]
        have hcont_spd : Continuous (fun t : ℝ => riemSpeed g (γ t) (deriv γ t)) := by
          have hc0 := continuous_randersSpeed3D_along_curve (A := 0) hg_cont
            (fun _ => continuous_const) hγ.2.2.2
          have heq : (fun t : ℝ => randersSpeed3D g 0 (γ t) (deriv γ t)) =
              fun t => riemSpeed g (γ t) (deriv γ t) := by
            funext t; unfold randersSpeed3D; simp
          rwa [heq] at hc0
        rw [← hu_qp, ← hftc]
        refine intervalIntegral.integral_mono_on zero_le_one
          ((continuous_const.inner (contDiff_one_iff_deriv.mp hγ.2.2.2).2).intervalIntegrable 0 1)
          (hcont_spd.intervalIntegrable 0 1) fun t _ => ?_
        calc ⟪u_dir, deriv γ t⟫
            ≤ |⟪u_dir, deriv γ t⟫| := le_abs_self _
          _ ≤ ‖u_dir‖ * ‖deriv γ t‖ := abs_real_inner_le_norm _ _
          _ = ‖deriv γ t‖ := by rw [hu_norm, one_mul]
          _ ≤ riemSpeed g (γ t) (deriv γ t) := hge (γ t) (deriv γ t)
    have hadm_ch := admissibleCurve_straightChordCurve3D hΩ_conv hp hq
    have hlen_ch : riemCurveLen g (straightChordCurve3D p q) 0 1 = ‖q - p‖ := by
      unfold riemCurveLen
      have hcongr : Set.EqOn
          (fun t : ℝ =>
            riemSpeed g (straightChordCurve3D p q t) (deriv (straightChordCurve3D p q) t))
          (fun _ : ℝ => ‖q - p‖) (Set.uIcc (0 : ℝ) 1) := by
        intro t ht
        dsimp only
        rw [Set.uIcc_of_le zero_le_one] at ht
        rw [(hasDerivAt_straightChordCurve3D p q t).deriv]
        unfold riemSpeed
        rw [hchord_one t ht, Matrix.one_mulVec, dotProduct_self_eq_norm_sq_3D,
          Real.sqrt_sq (norm_nonneg _)]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
        sub_zero, one_smul]
    have hact_eq : ∀ γ : ℝ → R3, randersCurveAction3D g 0 γ 0 1 = riemCurveLen g γ 0 1 := by
      intro γ
      unfold randersCurveAction3D riemCurveLen randersSpeed3D
      simp
    have hriem : riemDist Ω g p q = ‖q - p‖ := by
      apply le_antisymm
      · calc riemDist Ω g p q
            ≤ riemCurveLen g (straightChordCurve3D p q) 0 1 :=
              csInf_le ⟨0, fun _ hL => by
                rcases hL with ⟨γ, hγ, rfl⟩
                exact (norm_nonneg _).trans (hlen_ge γ hγ)⟩
                ⟨straightChordCurve3D p q, hadm_ch, rfl⟩
          _ = ‖q - p‖ := hlen_ch
      · exact le_csInf ⟨_, straightChordCurve3D p q, hadm_ch, rfl⟩ fun _ hL => by
          rcases hL with ⟨γ, hγ, rfl⟩; exact hlen_ge γ hγ
    have hrand : randersBoundaryDist3D Ω g 0 p q = ‖q - p‖ := by
      have hset : {L : ℝ | ∃ γ : ℝ → R3,
          AdmissibleCurve Ω p q γ ∧ L = randersCurveAction3D g 0 γ 0 1} =
          (fun γ => riemCurveLen g γ 0 1) '' {γ | AdmissibleCurve Ω p q γ} := by
        ext L
        change (∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ ∧ L = randersCurveAction3D g 0 γ 0 1) ↔
          ∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ ∧ riemCurveLen g γ 0 1 = L
        constructor
        · rintro ⟨γ, hγ, rfl⟩; exact ⟨γ, hγ, (hact_eq γ).symm⟩
        · rintro ⟨γ, hγ, rfl⟩; exact ⟨γ, hγ, (hact_eq γ).symm⟩
      unfold randersBoundaryDist3D riemDist at *
      rwa [hset]
    exact ⟨hriem, hrand⟩
  refine ⟨c_alias, z_star, hc_cd, hc_supp, hc_bds, hc_zstar, hSV_ne, ?_⟩
  intro e heS
  obtain ⟨he1, he2⟩ := hS_in e heS
  let g_alias : AnisoMatR 3 :=
    fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c_alias z
  let g_flat : AnisoMatR 3 := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hga_cont : ∀ i j : Fin 3, Continuous (fun z => g_alias z i j) := fun i j =>
    continuous_const.add ((contDiff_conformalAniso3D (hc_cd 0) i j).continuous)
  have hga_ge : ∀ z v : R3, ‖v‖ ≤ riemSpeed g_alias z v := fun z v => by
    unfold riemSpeed
    have hdot : ‖v‖ ^ 2 ≤ dotProduct v.ofLp ((g_alias z).mulVec v.ofLp) := by
      dsimp only [g_alias, conformalAniso3D]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_self_eq_norm_sq_3D, smul_eq_mul]
      nlinarith [(hc_bds z).1, sq_nonneg ‖v‖]
    calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
      _ ≤ Real.sqrt (dotProduct v.ofLp ((g_alias z).mulVec v.ofLp)) := Real.sqrt_le_sqrt hdot
  have hga_ch : ∀ t ∈ Set.Icc (0 : ℝ) 1, g_alias (straightChordCurve3D e.1 e.2 t) = 1 := by
    intro t ht
    have hc0 : c_alias (straightChordCurve3D e.1 e.2 t) = 0 := by
      dsimp only [c_alias]
      rw [hcut_zero _ (hout_S e heS t ht), mul_zero]
    dsimp only [g_alias, conformalAniso3D]
    rw [hc0, zero_smul, add_zero]
  have hgf_ge : ∀ z v : R3, ‖v‖ ≤ riemSpeed g_flat z v := fun z v => by
    unfold riemSpeed
    dsimp only [g_flat]
    rw [Matrix.one_mulVec, dotProduct_self_eq_norm_sq_3D, Real.sqrt_sq (norm_nonneg v)]
  obtain ⟨hr_ga, hf_ga⟩ := hexact_dist g_alias e.1 e.2 he1 he2 hga_cont hga_ge hga_ch
  obtain ⟨hr_gf, hf_gf⟩ := hexact_dist g_flat e.1 e.2 he1 he2
    (fun _ _ => continuous_const) hgf_ge (fun _ _ => rfl)
  exact ⟨hr_ga, hr_gf, hf_ga, hf_gf⟩

/-- **Non-Vacuous Joint 9-Parameter + Finite Transceiver-Array Witness:**
For every core radius `0 < R_0`, domain radius `3 * R_0 ≤ R_Ω`, direction aperture `0 < η_dir`,
cap radius `2 * R_0 + R_Ω * η_dir ≤ η_cap ≤ R_Ω`, unit axis `‖θ₀‖ = 1`, and near-flat threshold
`0 < ε ≤ 1 / 4`, there exist non-empty antipodal boundary transceivers `p_minus ∈ Γ_-` and
`q_plus ∈ Γ_+` (`Γ_- ∩ Γ_+ = ∅`) together with the 9-component `C^∞_c(B(0, R_0))`
Transverse-Traceless full-shear metric + solenoidal vortex drift witness `(h_wit, A_wit)`
satisfying `IsKappaHarmonicCoulombGauge3D κ h_wit A_wit` for all `κ ∈ ℝ`! -/
theorem concrete_finite_sensor_array_9param_witness_3D
    {R_0 R_Ω η_dir η_cap ε : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hη_dir_pos : 0 < η_dir) (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap)
    (hcap_le : η_cap ≤ R_Ω) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    ∃ (P_minus Q_plus : Fin 1 → R3)
      (h_wit : AnisoMatR 3) (A_wit : R3 → R3)
      (L_grad L_A M_SV0 M_SV1 M_F0 M_F1 : ℝ),
      Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
      (∀ i : Fin 1, P_minus i ∈ bdryCap3D R_Ω (-θ₀) η_cap ∧
        P_minus i ∈ Metric.closedBall (0 : R3) R_Ω) ∧
      (∀ j : Fin 1, Q_plus j ∈ bdryCap3D R_Ω θ₀ η_cap ∧
        Q_plus j ∈ Metric.closedBall (0 : R3) R_Ω) ∧
      (∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∃ i : Fin 1, ‖p - P_minus i‖ ≤ η_cap) ∧
      (∀ q ∈ bdryCap3D R_Ω θ₀ η_cap, ∃ j : Fin 1, ‖q - Q_plus j‖ ≤ η_cap) ∧
      0 ≤ L_grad ∧ 0 ≤ L_A ∧
      (R_Ω * (L_grad + 2 * L_A) + 1) * ε ≤ 1 / 2 ∧
      0 ≤ M_SV0 ∧ 0 ≤ M_SV1 ∧ 0 ≤ M_F0 ∧ 0 ≤ M_F1 ∧
      (∀ (m : ℕ) (i j : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => h_wit z i j)) ∧
      (∀ (m : ℕ) (k : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => A_wit z k)) ∧
      (∀ z : R3, (h_wit z).IsSymm) ∧
      (∀ z : R3, R_0 < ‖z‖ → h_wit z = 0 ∧ A_wit z = 0) ∧
      (∀ κ : ℝ, IsKappaHarmonicCoulombGauge3D κ h_wit A_wit) ∧
      (∃ z : R3, h_wit z 2 2 ≠ 0) ∧
      (∃ z : R3, h_wit z 0 2 ≠ 0) ∧
      curl3D A_wit 0 0 1 ≠ 0 := by
  have hRΩ_pos : 0 < R_Ω := by linarith
  have hRΩ_nn : 0 ≤ R_Ω := hRΩ_pos.le
  have hcap_pos : 0 < η_cap := by nlinarith
  have hdisj := bdryCap3D_disjoint_antipodal hRΩ_pos hcap_le hθ₀
  let P_minus : Fin 1 → R3 := fun _ => (-R_Ω) • θ₀
  let Q_plus : Fin 1 → R3 := fun _ => R_Ω • θ₀
  have hPm_cap : (-R_Ω) • θ₀ ∈ bdryCap3D R_Ω (-θ₀) η_cap := by
    refine ⟨?_, ?_⟩
    · rw [norm_smul, hθ₀, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg hRΩ_nn]
    · have hsub : (-R_Ω) • θ₀ - R_Ω • (-θ₀) = 0 := by
        rw [smul_neg, neg_smul, sub_self]
      rw [hsub, norm_zero]; exact hcap_pos
  have hQp_cap : R_Ω • θ₀ ∈ bdryCap3D R_Ω θ₀ η_cap := by
    refine ⟨?_, ?_⟩
    · rw [norm_smul, hθ₀, mul_one, Real.norm_eq_abs, abs_of_nonneg hRΩ_nn]
    · rw [sub_self, norm_zero]; exact hcap_pos
  obtain ⟨h_wit, A_wit, L_grad, L_A, M_SV0, M_SV1, M_F0, M_F1,
      hLg_nn, hLA_nn, hMw_le, hMSV0_nn, hMSV1_nn, hMF0_nn, hMF1_nn,
      hh_cd, hA_cd, hh_symm, hsupp, _, hgauge, hz22, hz02, hcurl_ne, _, _, _, _, _, _, _⟩ :=
    concrete_full_randers_9param_harmonic_coulomb_witness_3D hR0_pos hR0_core hε_pos hε_le
  refine ⟨P_minus, Q_plus, h_wit, A_wit, L_grad, L_A, M_SV0, M_SV1, M_F0, M_F1,
    hdisj,
    fun _ => ⟨hPm_cap, by rw [Metric.mem_closedBall, dist_zero_right, hPm_cap.1]⟩,
    fun _ => ⟨hQp_cap, by rw [Metric.mem_closedBall, dist_zero_right, hQp_cap.1]⟩,
    fun p hp => ⟨0, by
      dsimp only [P_minus]
      have h1 : (-R_Ω) • θ₀ = R_Ω • (-θ₀) := by rw [smul_neg, neg_smul]
      rw [h1]; exact hp.2.le⟩,
    fun q hq => ⟨0, by dsimp only [Q_plus]; exact hq.2.le⟩,
    hLg_nn, hLA_nn, hMw_le, hMSV0_nn, hMSV1_nn, hMF0_nn, hMF1_nn,
    hh_cd, hA_cd, hh_symm, hsupp, hgauge, hz22, hz02, hcurl_ne⟩

end MathlibExt.Analysis.Scattering.DiscreteSensorArrayRandersBoundaryRigidity3D
