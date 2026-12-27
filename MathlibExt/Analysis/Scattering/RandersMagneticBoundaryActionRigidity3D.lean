/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.ConformalWaveSpeedBoundaryRigidity3D

/-!
# 3D Disjoint-Patch Randers / Magnetic-Riemannian Boundary Action Rigidity & Simultaneous
  `U(1) × Diff` Gauge-Invariant Log-Stability

Rung 5 Capstone of `BDRY-RIGIDITY-3D-PARTIAL`: extends 3D near-flat disjoint-patch Riemannian
boundary rigidity (`Rungs 1–4`) to **non-reversible Finsler / Randers / Mañé magnetic-Riemannian
boundary action** (`ds = √(vᵀ (I + h(y)) v) + ⟪A(y), v⟫`) measured strictly between two **disjoint
antipodal boundary caps** `Γ_-` and `Γ_+` (`Γ_- ∩ Γ_+ = ∅`) on `∂B(0, R_Ω)`:

1. **True Nonlinear Variational Randers / Mañé Boundary Distance & Sub-Eikonal Calibration
   (`Section 1`):**
   - `randersSpeed3D`, `randersCurveAction3D`, and `randersBoundaryDist3D` (`sInf` over **all** `C¹`
     `AdmissibleCurve Ω p q γ` of `∫_0^1 (riemSpeed g (γ t) (γ' t) + ⟪A (γ t), γ' t⟫) dt`).
   - `randers_near_flat_quadratic_linearization_3D`: calibrates `randersBoundaryDist3D` via
     `rayPrimitiveCalib3D θ R_Ω (h + conformalAniso3D (2 ⟪θ, A ·⟫))`, cancelling the longitudinal
     `O(ε)` magnetic work `⟪θ, v⟫ ⟪θ, A(y)⟫` identically and absorbing the transverse residual
     `D u(y)(v_⊥) - ⟪A(y), v_⊥⟫` into `(1/2) ‖v_⊥‖²` with purely `O(ε²)` defect:
     `|randersBoundaryDist3D Ω (1 + h) A (x - T • θ) (x + T • θ) - 2 T - (1/2) I₂ h (x, θ) -
       I₁ A (x, θ)| ≤ C_randers * ε²`!
2. **Time-Reversal Parity Separation on `Γ_- × Γ_+` / `Γ_+ × Γ_-` & 1-Form Magnetic Curl (`dA`)
   Equatorial Belt Inversion (`Section 2`):**
   - `disjoint_patch_randers_parity_separation_3D`: using ONLY measurements between the two
     strictly disjoint caps `Γ_-` and `Γ_+` (`Γ_- ∩ Γ_+ = ∅`, forward `Γ_- → Γ_+` and time-reversed
     `Γ_+ → Γ_-`), separates the time-even metric `rayTransform2 (h₁ - h₂)` AND the time-odd
     Doppler / magnetic 1-form `rayTransform1 (A₁ - A₂)` across the open direction cap
     `‖θ - θ₀‖ < η_dir`!
   - `curl3D` (`(dA)_{ij} = ∂_i A_j - ∂_j A_i`), `grad3D`, `curl3D_grad3D_eq_zero` (exact pointwise
     `U(1)` gauge annihilation), and `equatorial_belt_curl3D_fourier_bound_3D` (2-angle great-circle
     wedge inversion where the longitudinal `U(1)` gauge mode `⟪Â(ζ), b 2⟫` drops out identically!).
3. **Simultaneous Disjoint-Patch `U(1) × Diff` Gauge-Invariant Quantitative `O((log(1/η))^{-2})`
   `L²` Stability & Quotient Uniqueness (`Section 3`):**
   - `randers_disjoint_patch_simultaneous_log_stability_3D`: proves simultaneous closed-form
     logarithmic `L²(ℝ³)` stability of **both** `curl3D A₁ - curl3D A₂` **and**
     `saintVenantSol3D h₁ - saintVenantSol3D h₂` from `randersBoundaryDist3D` on `Γ_- ⇄ Γ_+`!
   - `randers_disjoint_patch_quotient_uniqueness_3D`: proves `curl3D A₁ = curl3D A₂` and
     `saintVenantSol3D h₁ = saintVenantSol3D h₂` pointwise on `ℝ³` + exact `U(1) × Diff` Fourier
     potential-gauge characterization!
4. **Non-Vacuous Joint `U(1) × Diff` Gauge Invisibility vs Electromagnetic-Gravitational Curvature
   Visibility Witness (`Section 4`):**
   - `concrete_randers_gauge_vs_field_dichotomy_witness_3D`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Real Matrix FourierTransform
open scoped Topology BigOperators RealInnerProductSpace ENNReal Matrix

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
open MathlibExt.Analysis.Scattering.NearFlatBoundaryRigidityCalibration3D
open MathlibExt.Analysis.Scattering.DisjointPatchBoundaryRigidityStability3D
open MathlibExt.Analysis.Scattering.GaugeFreeSaintVenantBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.ConformalWaveSpeedBoundaryRigidity3D

namespace MathlibExt.Analysis.Scattering.RandersMagneticBoundaryActionRigidity3D

/-! ## Section 1: True Nonlinear Variational Randers / Mañé Boundary Distance & Calibration -/

/-- Randers / Mañé magnetic-Riemannian Finsler Lagrangian
`F_{g, A}(y, v) = √(vᵀ g(y) v) + ⟪A(y), v⟫` on `ℝ³ × ℝ³`. -/
noncomputable def randersSpeed3D (g : AnisoMatR 3) (A : R3 → R3) (y v : R3) : ℝ :=
  riemSpeed g y v + ⟪A y, v⟫

/-- Nonlinear Randers / Mañé action `∫_a^b (riemSpeed g (γ t) (γ' t) + ⟪A (γ t), γ' t⟫) dt` along a
curve `γ : ℝ → R3`. -/
noncomputable def randersCurveAction3D (g : AnisoMatR 3) (A : R3 → R3) (γ : ℝ → R3)
    (a b : ℝ) : ℝ :=
  ∫ t in a..b, randersSpeed3D g A (γ t) (deriv γ t)

/-- **True Nonlinear Variational Randers / Mañé Boundary Distance `randersBoundaryDist3D`:**
Infimum of `randersCurveAction3D g A γ 0 1` over **all** `C¹` `AdmissibleCurve Ω p q γ` contained in
`Ω` connecting `p` to `q`. -/
noncomputable def randersBoundaryDist3D (Ω : Set R3) (g : AnisoMatR 3) (A : R3 → R3)
    (p q : R3) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ ∧ L = randersCurveAction3D g A γ 0 1}

/-- Near-flat strict positivity & metric comparability of `randersSpeed3D`:
when `|u₁ᵀ h(y) u₂| ≤ ε ‖u₁‖ ‖u₂‖`, `‖A y‖ ≤ ε`, and `0 ≤ ε ≤ 1 / 4`, we have
`(3 / 4) ‖v‖ ≤ riemSpeed (1 + h) y v` and
`(2 / 3) riemSpeed (1 + h) y v ≤ randersSpeed3D (1 + h) A y v ≤ (4 / 3) riemSpeed (1 + h) y v`! -/
lemma randersSpeed3D_near_flat_comparability {ε : ℝ} (_hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {h : AnisoMatR 3} {A : R3 → R3}
    (hh_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hA_bd : ∀ z : R3, ‖A z‖ ≤ ε) (y v : R3) :
    let g : AnisoMatR 3 := fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h z
    (3 / 4 : ℝ) * ‖v‖ ≤ riemSpeed g y v ∧
    (2 / 3 : ℝ) * riemSpeed g y v ≤ randersSpeed3D g A y v ∧
    randersSpeed3D g A y v ≤ (4 / 3 : ℝ) * riemSpeed g y v := by
  intro g
  have hspd_ge : (3 / 4 : ℝ) * ‖v‖ ≤ riemSpeed g y v := by
    unfold riemSpeed
    have hdot : ((3 / 4 : ℝ) * ‖v‖) ^ 2 ≤ dotProduct v.ofLp ((g y).mulVec v.ofLp) := by
      dsimp only [g]
      rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_self_eq_norm_sq_3D]
      have hlo := (abs_le.mp (hh_op y v v)).1
      have h1 : ε * ‖v‖ * ‖v‖ ≤ (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
        have : ε * ‖v‖ * ‖v‖ = ε * ‖v‖ ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hε_le (sq_nonneg _)
      have h2 : ((3 / 4 : ℝ) * ‖v‖) ^ 2 ≤ (3 / 4 : ℝ) * ‖v‖ ^ 2 := by
        nlinarith only [sq_nonneg ‖v‖]
      linarith
    have hrt := Real.sqrt_le_sqrt hdot
    rwa [Real.sqrt_sq (by positivity)] at hrt
  have hAv_abs : |⟪A y, v⟫| ≤ (1 / 3 : ℝ) * riemSpeed g y v := by
    calc |⟪A y, v⟫| ≤ ‖A y‖ * ‖v‖ := abs_real_inner_le_norm (A y) v
      _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right (hA_bd y) (norm_nonneg v)
      _ ≤ (1 / 4 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hε_le (norm_nonneg v)
      _ = (1 / 3 : ℝ) * ((3 / 4 : ℝ) * ‖v‖) := by ring
      _ ≤ (1 / 3 : ℝ) * riemSpeed g y v :=
          mul_le_mul_of_nonneg_left hspd_ge (by norm_num)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hAv_abs
  refine ⟨hspd_ge, ?_, ?_⟩
  · unfold randersSpeed3D; linarith
  · unfold randersSpeed3D; linarith

lemma continuous_randersSpeed3D_along_curve {g : AnisoMatR 3} {A : R3 → R3}
    (hg_cont : ∀ i j : Fin 3, Continuous (fun y => g y i j))
    (hA_cont : ∀ k : Fin 3, Continuous (fun y => A y k))
    {γ : ℝ → R3} (hγ : ContDiff ℝ 1 γ) :
    Continuous (fun t : ℝ => randersSpeed3D g A (γ t) (deriv γ t)) := by
  have hd_cont : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hγ).2
  have hcont_spd : Continuous (fun t : ℝ => riemSpeed g (γ t) (deriv γ t)) := by
    unfold riemSpeed
    refine Real.continuous_sqrt.comp ?_
    have heq : (fun t : ℝ =>
        dotProduct (deriv γ t).ofLp ((g (γ t)).mulVec (deriv γ t).ofLp)) =
        fun t => ∑ i : Fin 3, ∑ j : Fin 3,
          deriv γ t i * (g (γ t) i j * deriv γ t j) := by
      funext t; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [heq]
    refine continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ => ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hd_cont).mul
      (((hg_cont i j).comp hγ.continuous).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hd_cont))
  have hcont_mag : Continuous (fun t : ℝ => ⟪A (γ t), deriv γ t⟫) := by
    have heq : (fun t : ℝ => ⟪A (γ t), deriv γ t⟫) =
        fun t => ∑ k : Fin 3, A (γ t) k * deriv γ t k :=
      funext fun t => inner_R3_eq_sum (A (γ t)) (deriv γ t)
    rw [heq]
    exact continuous_finsetSum3D Finset.univ fun k _ =>
      ((hA_cont k).comp hγ.continuous).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hd_cont)
  exact hcont_spd.add hcont_mag

/-- **General `C¹` Sub-Eikonal Calibration Lower Bound on `randersBoundaryDist3D`:**
If `0 ≤ randersSpeed3D g A y v` on `Ω` and `fderiv ℝ u y v ≤ K * randersSpeed3D g A y v` (`0 < K`),
then `u q - u p ≤ K * randersBoundaryDist3D Ω g A p q` across the infimum over **all** `C¹`
`AdmissibleCurve Ω p q γ`! -/
theorem subEikonal_lower_bound_randersBoundaryDist3D {Ω : Set R3}
    {g : AnisoMatR 3} {A : R3 → R3}
    (hg_cont : ∀ i j : Fin 3, Continuous (fun y => g y i j))
    (hA_cont : ∀ k : Fin 3, Continuous (fun y => A y k))
    (_hF_nn : ∀ y ∈ Ω, ∀ v : R3, 0 ≤ randersSpeed3D g A y v)
    {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) {K : ℝ} (hK : 0 < K)
    (hsub : ∀ y ∈ Ω, ∀ v : R3, fderiv ℝ u y v ≤ K * randersSpeed3D g A y v)
    {p q : R3} (hne : ∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ) :
    u q - u p ≤ K * randersBoundaryDist3D Ω g A p q := by
  let S : Set ℝ :=
    {L : ℝ | ∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ ∧ L = randersCurveAction3D g A γ 0 1}
  obtain ⟨γ₀, hγ₀⟩ := hne
  have hS_ne : S.Nonempty := ⟨randersCurveAction3D g A γ₀ 0 1, γ₀, hγ₀, rfl⟩
  have hcurve : ∀ γ : ℝ → R3, AdmissibleCurve Ω p q γ →
      u q - u p ≤ K * randersCurveAction3D g A γ 0 1 := fun γ ⟨h0, h1, hmem, hγ⟩ => by
    have hderiv : ∀ t : ℝ, HasDerivAt (u ∘ γ) (fderiv ℝ u (γ t) (deriv γ t)) t := fun t =>
      ((hu.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t
        (hγ.differentiable one_ne_zero t).hasDerivAt)
    have hcont_lhs : Continuous (fun t : ℝ => fderiv ℝ u (γ t) (deriv γ t)) := by
      have h1' : Continuous (fun t : ℝ => (fderiv ℝ u (γ t), deriv γ t)) :=
        ((hu.continuous_fderiv one_ne_zero).comp hγ.continuous).prodMk
          (contDiff_one_iff_deriv.mp hγ).2
      exact isBoundedBilinearMap_apply.continuous.comp h1'
    have hcont_F := continuous_randersSpeed3D_along_curve hg_cont hA_cont hγ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hderiv t) (hcont_lhs.intervalIntegrable 0 1)
    simp only [Function.comp_apply, h0, h1] at hftc
    rw [← hftc]
    unfold randersCurveAction3D
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont_lhs.intervalIntegrable 0 1) ((hcont_F.const_mul K).intervalIntegrable 0 1)
      fun t ht => hsub (γ t) (hmem t ht) (deriv γ t)
  have hdiv_le : (u q - u p) / K ≤ sInf S := by
    refine le_csInf hS_ne ?_
    rintro L ⟨γ, hγ, rfl⟩
    rw [div_le_iff₀ hK]
    linarith [hcurve γ hγ, mul_comm K (randersCurveAction3D g A γ 0 1)]
  have hmul := (div_le_iff₀ hK).mp hdiv_le
  unfold randersBoundaryDist3D
  linarith [mul_comm K (sInf S)]

/-- Straight-chord upper bound on `randersBoundaryDist3D` over a convex domain `Ω`:
`randersBoundaryDist3D Ω g A (x - T • θ) (x + T • θ) ≤
  riemCurveLen g (fun s => x + s • θ) (-T) T + ∫ s in (-T)..T, ⟪A (x + s • θ), θ⟫`. -/
lemma randersBoundaryDist3D_le_symmChord_action {Ω : Set R3} (hconv : Convex ℝ Ω)
    {g : AnisoMatR 3} {A : R3 → R3}
    (hg_cont : ∀ i j : Fin 3, Continuous (fun y => g y i j))
    (hA_cont : ∀ k : Fin 3, Continuous (fun y => A y k))
    (hF_nn : ∀ y ∈ Ω, ∀ v : R3, 0 ≤ randersSpeed3D g A y v)
    {x θ : R3} {T : ℝ} (hT_pos : 0 < T)
    (hp_mem : x - T • θ ∈ Ω) (hq_mem : x + T • θ ∈ Ω) :
    randersBoundaryDist3D Ω g A (x - T • θ) (x + T • θ) ≤
      riemCurveLen g (fun s => x + s • θ) (-T) T +
        ∫ s in (-T)..T, ⟪A (x + s • θ), θ⟫ := by
  set p := x - T • θ
  set q := x + T • θ
  let S : Set ℝ :=
    {L : ℝ | ∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ ∧ L = randersCurveAction3D g A γ 0 1}
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro L ⟨γ, ⟨_, _, hmem, hγ⟩, rfl⟩
    unfold randersCurveAction3D
    exact intervalIntegral.integral_nonneg zero_le_one fun t ht =>
      hF_nn (γ t) (hmem t ht) (deriv γ t)
  let γ₀ : ℝ → R3 := straightChordCurve p q
  have hγ₀_adm : AdmissibleCurve Ω p q γ₀ :=
    admissibleCurve_straightChord_of_convex hconv hp_mem hq_mem
  have hle_γ₀ : randersBoundaryDist3D Ω g A p q ≤ randersCurveAction3D g A γ₀ 0 1 :=
    csInf_le hS_bdd ⟨γ₀, hγ₀_adm, rfl⟩
  -- Evaluate randersCurveAction3D along straightChordCurve p q via s = (2 T) t - T:
  have hγ₀_eq : ∀ t : ℝ, γ₀ t = x + ((2 * T) * t + (-T)) • θ := fun t => by
    dsimp only [γ₀, straightChordCurve, p, q]
    ext k
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hγ₀_deriv : ∀ t : ℝ, deriv γ₀ t = (2 * T) • θ := fun t => by
    have hfun : γ₀ = fun s : ℝ => x + ((2 * T) * s + (-T)) • θ := funext hγ₀_eq
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ => (2 * T) * s + (-T)) (2 * T) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * T)).add_const (-T)
    exact ((hlin.smul_const θ).const_add x).deriv
  have hspd_homog : ∀ y : R3, randersSpeed3D g A y ((2 * T) • θ) =
      (2 * T) * (riemSpeed g y θ + ⟪A y, θ⟫) := fun y => by
    unfold randersSpeed3D riemSpeed
    have hdot : dotProduct ((2 * T) • θ).ofLp ((g y).mulVec ((2 * T) • θ).ofLp) =
        (2 * T) ^ 2 * dotProduct θ.ofLp ((g y).mulVec θ.ofLp) := by
      change dotProduct ((2 * T) • θ.ofLp) ((g y).mulVec ((2 * T) • θ.ofLp)) = _
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hdot, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), real_inner_smul_right]
    ring
  let φ : ℝ → ℝ := fun s => riemSpeed g (x + s • θ) θ + ⟪A (x + s • θ), θ⟫
  have hact_eq : randersCurveAction3D g A γ₀ 0 1 = ∫ s in (-T)..T, φ s := by
    unfold randersCurveAction3D
    have hpt : ∀ t : ℝ, randersSpeed3D g A (γ₀ t) (deriv γ₀ t) =
        (2 * T) * φ ((2 * T) * t + (-T)) := fun t => by
      rw [hγ₀_deriv t, hspd_homog (γ₀ t), hγ₀_eq t]
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_add (f := φ) (by positivity : 2 * T ≠ 0)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (-T)
    have ha : (2 * T) * 0 + (-T) = -T := by ring
    have hb : (2 * T) * 1 + (-T) = T := by ring
    rw [ha, hb] at hcomp
    rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * T ≠ 0), one_mul]
  have hline_cd : ContDiff ℝ 1 (fun s : ℝ => x + s • θ) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hspd_c : Continuous (fun s : ℝ => riemSpeed g (x + s • θ) θ) := by
    unfold riemSpeed
    refine Real.continuous_sqrt.comp ?_
    have heq : (fun s : ℝ => dotProduct θ.ofLp ((g (x + s • θ)).mulVec θ.ofLp)) =
        fun s => ∑ i : Fin 3, ∑ j : Fin 3, θ i * (g (x + s • θ) i j * θ j) := by
      funext s; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [heq]
    exact continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ =>
        continuous_const.mul (((hg_cont i j).comp hline_cd.continuous).mul continuous_const)
  have hmag_c : Continuous (fun s : ℝ => ⟪A (x + s • θ), θ⟫) := by
    have heq : (fun s : ℝ => ⟪A (x + s • θ), θ⟫) =
        fun s => ∑ k : Fin 3, A (x + s • θ) k * θ k :=
      funext fun s => inner_R3_eq_sum _ _
    rw [heq]
    exact continuous_finsetSum3D Finset.univ fun k _ =>
      ((hA_cont k).comp hline_cd.continuous).mul continuous_const
  have hsplit_int : (∫ s in (-T)..T, φ s) =
      riemCurveLen g (fun s => x + s • θ) (-T) T +
        ∫ s in (-T)..T, ⟪A (x + s • θ), θ⟫ := by
    dsimp only [φ]
    rw [intervalIntegral.integral_add (hspd_c.intervalIntegrable (-T) T)
      (hmag_c.intervalIntegrable (-T) T)]
    congr 1
    unfold riemCurveLen
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hd : deriv (fun u : ℝ => x + u • θ) s = θ := by
      simpa using (((hasDerivAt_id s).smul_const θ).const_add x).deriv
    rw [hd]
  exact hle_γ₀.trans_eq (hact_eq.trans hsplit_int)

/-- **True Nonlinear `randersBoundaryDist3D` (`sInf` over All `C¹` Curves) Near-Flat Quadratic
Taylor Linearization:**
For any near-flat `C¹` metric perturbation `h` and `C¹` magnetic 1-form `A` supported in
`closedBall 0 R_0 ⊂ closedBall 0 R_Ω` (`0 ≤ ε ≤ 1 / 4`,
`(R_Ω * (L_grad + 2 * L_A) + 1) * ε ≤ 1 / 2`), every symmetric chord `(x - T • θ, x + T • θ)`
(`0 < T ≤ R_Ω`, `‖x‖ + R_0 ≤ T`, `⟪θ, x⟫ = 0`, `‖θ‖ = 1`) satisfies:
`|randersBoundaryDist3D Ω (1 + h) A (x - T • θ) (x + T • θ) - 2 T -
    (1 / 2) ∫_{ℝ} θᵀ h(x + s θ) θ ds - ∫_{ℝ} ⟪A(x + s θ), θ⟫ ds|
  ≤ 6 * R_Ω * (5 + 9 * (R_Ω * (L_grad + 2 * L_A) + 1) ^ 2) * ε²`! -/
theorem randers_near_flat_quadratic_linearization_3D
    {R_0 R_Ω T ε L_grad L_A : ℝ} (hT_pos : 0 < T) (hT_le : T ≤ R_Ω)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hLA_nn : 0 ≤ L_A)
    (hMw_le : (R_Ω * (L_grad + 2 * L_A) + 1) * ε ≤ 1 / 2)
    {x θ : R3} (hθ : ‖θ‖ = 1) (hx_orth : ⟪θ, x⟫ = 0) (hTR : ‖x‖ + R_0 ≤ T)
    (hp_mem : x - T • θ ∈ Metric.closedBall (0 : R3) R_Ω)
    (hq_mem : x + T • θ ∈ Metric.closedBall (0 : R3) R_Ω)
    {h : AnisoMatR 3} {A : R3 → R3}
    (hh_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h z i j))
    (hh_symm : ∀ z : R3, (h z).IsSymm)
    (hsupp_h : ∀ z : R3, R_0 < ‖z‖ → h z = 0)
    (hh_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ_lip : ∀ z w : R3, |fderiv ℝ (rayDirQuad θ h) z w| ≤ (L_grad * ε) * ‖w‖)
    (hA_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A z k))
    (hsupp_A : ∀ z : R3, R_0 < ‖z‖ → A z = 0)
    (hA_bd : ∀ z : R3, ‖A z‖ ≤ ε)
    (hA_lip : ∀ z w : R3, |fderiv ℝ (fun y => ⟪θ, A y⟫) z w| ≤ (L_A * ε) * ‖w‖) :
    let Ω := Metric.closedBall (0 : R3) R_Ω
    let M_w := R_Ω * (L_grad + 2 * L_A) + 1
    let C_cal := 5 + 9 * M_w ^ 2
    |randersBoundaryDist3D Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h z) A
        (x - T • θ) (x + T • θ) -
      2 * T - (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad θ h (x + s • θ)) -
      (∫ s : ℝ, ⟪A (x + s • θ), θ⟫)| ≤
      6 * R_Ω * C_cal * ε ^ 2 := by
  intro Ω M_w C_cal
  have hR_pos : 0 < R_Ω := hT_pos.trans_le hT_le
  have hMw_nn : 0 ≤ M_w := by dsimp only [M_w]; positivity
  have hC_ge5 : (5 : ℝ) ≤ C_cal := by
    dsimp only [C_cal]
    have hnn : 0 ≤ 9 * M_w ^ 2 := by positivity
    linarith
  set p := x - T • θ
  set q := x + T • θ
  set g : AnisoMatR 3 := fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h z
  set D_R := randersBoundaryDist3D Ω g A p q
  set I_h := ∫ s : ℝ, rayDirQuad θ h (x + s • θ)
  set I_A := ∫ s : ℝ, ⟪A (x + s • θ), θ⟫
  have hh_cont : ∀ i j : Fin 3, Continuous (fun z => h z i j) := fun i j => (hh_cd i j).continuous
  have hg_cont : ∀ i j : Fin 3, Continuous (fun z => g z i j) := fun i j =>
    continuous_const.add (hh_cont i j)
  have hA_cont : ∀ k : Fin 3, Continuous (fun z => A z k) := fun k => (hA_cd k).continuous
  have hcomp_F := fun y v =>
    randersSpeed3D_near_flat_comparability hε_nn hε_le hh_op hA_bd y v
  have hF_nn : ∀ y ∈ Ω, ∀ v : R3, 0 ≤ randersSpeed3D g A y v := fun y _ v => by
    have h1 := (hcomp_F y v).1
    have h2 := (hcomp_F y v).2.1
    have hv_nn : 0 ≤ (3 / 4 : ℝ) * ‖v‖ := by positivity
    linarith
  -- Helper: outside [-T, T], x + s • θ has norm > R_0:
  have hout_T : ∀ {s : ℝ}, s ∉ Set.Icc (-T) T → R_0 < ‖x + s • θ‖ := fun {s} hs => by
    have hgt : T < |s| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hs
      rcases hs with hlt | hgt'
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have h1 : ‖s • θ‖ ≤ ‖x + s • θ‖ + ‖x‖ := by simpa using norm_add_le (x + s • θ) (-x)
    rw [norm_smul, Real.norm_eq_abs, hθ, mul_one] at h1
    linarith
  have hIh_eq : I_h = ∫ s in (-T)..T, dotProduct θ.ofLp ((h (x + s • θ)).mulVec θ.ofLp) := by
    dsimp only [I_h, rayDirQuad]
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-T) T)
      fun s hs => ?_).symm
    simp [hsupp_h _ (hout_T hs)]
  have hIA_eq : I_A = ∫ s in (-T)..T, ⟪A (x + s • θ), θ⟫ := by
    dsimp only [I_A]
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-T) T)
      fun s hs => ?_).symm
    simp [hsupp_A _ (hout_T hs)]
  -- 1. Upper bound via straight chord:
  have hconv : Convex ℝ Ω := convex_closedBall (0 : R3) R_Ω
  have hD_le := randersBoundaryDist3D_le_symmChord_action hconv hg_cont hA_cont hF_nn
    hT_pos hp_mem hq_mem
  have hlin_len := nonlinear_chord_len_linearization_3D hh_cont hθ hT_pos.le
    (hε_le.trans (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))
    (fun s _ => by have hb := hh_op (x + s • θ) θ θ; rwa [hθ, mul_one, mul_one] at hb)
  rw [← hIh_eq] at hlin_len
  rw [← hIA_eq] at hD_le
  have hup1 : D_R - 2 * T - (1 / 2 : ℝ) * I_h - I_A ≤ (T / 2) * ε ^ 2 := by
    linarith [(abs_le.mp hlin_len).2, hD_le]
  have hup : D_R - 2 * T - (1 / 2 : ℝ) * I_h - I_A ≤ 6 * R_Ω * C_cal * ε ^ 2 := by
    have hT_bound : T / 2 ≤ 6 * R_Ω * C_cal := by nlinarith only [hT_le, hR_pos, hC_ge5]
    exact hup1.trans (mul_le_mul_of_nonneg_right hT_bound (sq_nonneg ε))
  -- 2. Sub-eikonal lower bound via H_eff = h + conformalAniso3D (fun z => 2 * ⟪θ, A z⟫):
  let c_A : R3 → ℝ := fun z => 2 * ⟪θ, A z⟫
  have hcA_cd : ContDiff ℝ (1 : ℕ∞) c_A := by
    have heq : c_A = fun z => 2 * ∑ k : Fin 3, θ k * A z k :=
      funext fun z => by dsimp only [c_A]; rw [inner_R3_eq_sum]
    rw [heq]
    exact contDiff_const.mul
      (contDiff_finsetSum3D Finset.univ fun k _ => contDiff_const.mul (hA_cd k))
  let H_eff : AnisoMatR 3 := fun z => h z + conformalAniso3D c_A z
  have hHeff_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => H_eff z i j) := fun i j =>
    (hh_cd i j).add (contDiff_conformalAniso3D hcA_cd i j)
  have hHeff_supp : ∀ z : R3, R_0 < ‖z‖ → H_eff z = 0 := fun z hz => by
    have hc0 : c_A z = 0 := by dsimp only [c_A]; rw [hsupp_A z hz, inner_zero_right, mul_zero]
    ext i j
    simp [H_eff, hsupp_h z hz, conformalAniso3D_apply, hc0]
  have hQ_eff_eq : rayDirQuad θ H_eff = fun z => rayDirQuad θ h z + c_A z := by
    funext z
    have h1 : rayDirQuad θ H_eff z =
        rayDirQuad θ h z + rayDirQuad θ (conformalAniso3D c_A) z := by
      unfold rayDirQuad H_eff
      simp [Matrix.add_mulVec, dotProduct_add]
    rw [h1, rayDirQuad_conformalAniso3D_eq hθ c_A]
  have hQ_eff_lip : ∀ z w : R3,
      |fderiv ℝ (rayDirQuad θ H_eff) z w| ≤ ((L_grad + 2 * L_A) * ε) * ‖w‖ := fun z w => by
    rw [hQ_eff_eq]
    have hd_h : DifferentiableAt ℝ (rayDirQuad θ h) z :=
      (contDiff_rayDirQuad (θ := θ) hh_cd).differentiable one_ne_zero z
    have hd_cA : DifferentiableAt ℝ c_A z := hcA_cd.differentiable one_ne_zero z
    have hθA_d : DifferentiableAt ℝ (fun y => ⟪θ, A y⟫) z := by
      have heq : (fun y : R3 => ⟪θ, A y⟫) = fun y => (1 / 2 : ℝ) * c_A y :=
        funext fun y => by dsimp only [c_A]; ring
      rw [heq]; exact hd_cA.const_mul (1 / 2)
    change |fderiv ℝ (rayDirQuad θ h + c_A) z w| ≤ _
    rw [fderiv_add hd_h hd_cA, add_apply]
    have hcA_fd : fderiv ℝ c_A z w = 2 * fderiv ℝ (fun y => ⟪θ, A y⟫) z w := by
      dsimp only [c_A]
      rw [fderiv_const_mul hθA_d, smul_apply, smul_eq_mul]
    rw [hcA_fd]
    calc |fderiv ℝ (rayDirQuad θ h) z w + 2 * fderiv ℝ (fun y => ⟪θ, A y⟫) z w|
        ≤ |fderiv ℝ (rayDirQuad θ h) z w| + |2 * fderiv ℝ (fun y => ⟪θ, A y⟫) z w| :=
          abs_add_le _ _
      _ = |fderiv ℝ (rayDirQuad θ h) z w| + 2 * |fderiv ℝ (fun y => ⟪θ, A y⟫) z w| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (L_grad * ε) * ‖w‖ + 2 * ((L_A * ε) * ‖w‖) :=
          add_le_add (hQ_lip z w) (mul_le_mul_of_nonneg_left (hA_lip z w) (by norm_num))
      _ = ((L_grad + 2 * L_A) * ε) * ‖w‖ := by ring
  set u := rayPrimitiveCalib3D θ R_Ω H_eff
  set K : ℝ := 1 + (3 / 2 : ℝ) * C_cal * ε ^ 2
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hu_sub : ∀ y ∈ Ω, ∀ v : R3, fderiv ℝ u y v ≤ K * randersSpeed3D g A y v :=
    fun y hy v => by
      set grad_u : R3 := (InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ u y)
      have hriesz : ∀ w : R3, ⟪grad_u, w⟫ = fderiv ℝ u y w := fun _ =>
        InnerProductSpace.toDual_symm_apply
      set g_y : R3 := grad_u - A y
      set q_h : ℝ := rayDirQuad θ h y
      set w_perp : R3 := g_y - (1 + q_h / 2) • θ
      have hθ_sq : ⟪θ, θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
      have horth_w : ⟪θ, w_perp⟫ = 0 := by
        dsimp only [w_perp, g_y]
        rw [inner_sub_right, inner_sub_right, inner_smul_right, hθ_sq, mul_one,
          real_inner_comm grad_u θ, hriesz θ,
          fderiv_rayPrimitiveCalib3D_along hθ R_Ω hHeff_cd y, hQ_eff_eq]
        dsimp only [q_h, c_A]
        ring
      have hy_abs : |⟪θ, y⟫| ≤ R_Ω := by
        have hnorm : ‖y‖ ≤ R_Ω := by simpa [Ω, Metric.mem_closedBall, dist_zero_right] using hy
        calc |⟪θ, y⟫| ≤ ‖θ‖ * ‖y‖ := abs_real_inner_le_norm θ y
          _ = ‖y‖ := by rw [hθ, one_mul]
          _ ≤ R_Ω := hnorm
      have hw_norm : ‖w_perp‖ ≤ M_w * ε := by
        by_cases hw0 : ‖w_perp‖ = 0
        · rw [hw0]; positivity
        · have hw_pos : 0 < ‖w_perp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
          have hsq : ‖w_perp‖ ^ 2 = fderiv ℝ u y w_perp - ⟪A y, w_perp⟫ := by
            rw [← real_inner_self_eq_norm_sq]
            conv_lhs => lhs; dsimp only [w_perp, g_y]
            rw [inner_sub_left, inner_sub_left, inner_smul_left, horth_w]
            simp only [conj_trivial, mul_zero, sub_zero, hriesz w_perp]
          have habs_u := abs_fderiv_rayPrimitiveCalib3D_perp_le hR_pos.le
            (by positivity) hHeff_cd hQ_eff_lip hy_abs horth_w
          have habs_A : |⟪A y, w_perp⟫| ≤ ε * ‖w_perp‖ :=
            (abs_real_inner_le_norm (A y) w_perp).trans
              (mul_le_mul_of_nonneg_right (hA_bd y) (norm_nonneg _))
          have hle : ‖w_perp‖ ^ 2 ≤ (M_w * ε) * ‖w_perp‖ := by
            rw [hsq]
            calc fderiv ℝ u y w_perp - ⟪A y, w_perp⟫
                ≤ |fderiv ℝ u y w_perp| + |⟪A y, w_perp⟫| := by
                  linarith [le_abs_self (fderiv ℝ u y w_perp), neg_abs_le ⟪A y, w_perp⟫]
              _ ≤ (R_Ω * ((L_grad + 2 * L_A) * ε)) * ‖w_perp‖ + ε * ‖w_perp‖ :=
                  add_le_add habs_u habs_A
              _ = (M_w * ε) * ‖w_perp‖ := by dsimp only [M_w]; ring
          have hmul : ‖w_perp‖ * ‖w_perp‖ ≤ (M_w * ε) * ‖w_perp‖ := by
            simpa only [sq] using hle
          exact le_of_mul_le_mul_right hmul hw_pos
      have hdecomp : g_y = (1 + q_h / 2) • θ + w_perp := by dsimp only [w_perp]; abel
      have hspd := calibration_orthogonal_speed_bound_3D hθ horth_w (hh_symm y)
        hε_nn hε_le hMw_nn hMw_le hw_norm (hh_op y) y v
      dsimp only at hspd
      have hdiff_le : fderiv ℝ u y v - ⟪A y, v⟫ ≤
          (1 + C_cal * ε ^ 2) * riemSpeed g y v := by
        have h1 : fderiv ℝ u y v - ⟪A y, v⟫ = ⟪g_y, v⟫ := by
          dsimp only [g_y]; rw [inner_sub_left, hriesz v]
        rw [h1, hdecomp]
        exact (le_abs_self _).trans
          (by simpa only [C_cal, q_h, rayDirQuad, g, riemSpeed] using hspd)
      have hspd_le_F : riemSpeed g y v ≤ (3 / 2 : ℝ) * randersSpeed3D g A y v := by
        linarith [(hcomp_F y v).2.1]
      have herr : (C_cal * ε ^ 2) * riemSpeed g y v ≤
          ((3 / 2 : ℝ) * C_cal * ε ^ 2) * randersSpeed3D g A y v := by
        calc (C_cal * ε ^ 2) * riemSpeed g y v
            ≤ (C_cal * ε ^ 2) * ((3 / 2 : ℝ) * randersSpeed3D g A y v) :=
              mul_le_mul_of_nonneg_left hspd_le_F (by positivity)
          _ = ((3 / 2 : ℝ) * C_cal * ε ^ 2) * randersSpeed3D g A y v := by ring
      unfold randersSpeed3D at herr ⊢
      dsimp only [K]
      linarith
  have hadm : ∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ :=
    ⟨straightChordCurve p q, admissibleCurve_straightChord_of_convex hconv hp_mem hq_mem⟩
  have hsub_cal := subEikonal_lower_bound_randersBoundaryDist3D hg_cont hA_cont hF_nn
    (contDiff_rayPrimitiveCalib3D θ R_Ω hHeff_cd) hK_pos hu_sub hadm
  have hu_diff : u q - u p = 2 * T + (1 / 2 : ℝ) * I_h + I_A := by
    dsimp only [u, p, q]
    rw [rayPrimitiveCalib3D_symmChord_diff_eq hθ hx_orth hT_pos.le hTR
      (fun i j => (hHeff_cd i j).continuous) hHeff_supp]
    have hint_h : Integrable (fun s : ℝ => rayDirQuad θ h (x + s • θ)) volume := by
      have hcs : HasCompactSupport (fun s : ℝ => rayDirQuad θ h (x + s • θ)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T))
          fun s hs => by
            by_contra hout
            exact hs (by simp [rayDirQuad, hsupp_h _ (hout_T hout)])
      exact ((contDiff_rayDirQuad (θ := θ) hh_cd).continuous.comp
        (continuous_const.add
          (continuous_id.smul continuous_const))).integrable_of_hasCompactSupport hcs
    have hint_cA : Integrable (fun s : ℝ => c_A (x + s • θ)) volume := by
      have hcs : HasCompactSupport (fun s : ℝ => c_A (x + s • θ)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T))
          fun s hs => by
            by_contra hout
            exact hs (by simp [c_A, hsupp_A _ (hout_T hout)])
      exact (hcA_cd.continuous.comp
        (continuous_const.add
          (continuous_id.smul continuous_const))).integrable_of_hasCompactSupport hcs
    rw [hQ_eff_eq, integral_add hint_h hint_cA]
    have hcA_int : (∫ s : ℝ, c_A (x + s • θ)) = 2 * I_A := by
      have hpt : (fun s : ℝ => c_A (x + s • θ)) = fun s => 2 * ⟪A (x + s • θ), θ⟫ :=
        funext fun s => by dsimp only [c_A]; rw [real_inner_comm]
      rw [hpt, integral_const_mul]
    rw [hcA_int]
    dsimp only [I_h]; ring
  rw [hu_diff] at hsub_cal
  change 2 * T + (1 / 2 : ℝ) * I_h + I_A ≤ K * D_R at hsub_cal
  -- Bound D_R ≤ 4 * R_Ω to convert (K - 1) * D_R ≤ 6 * R_Ω * C_cal * ε²:
  have hIh_hi : (1 / 2 : ℝ) * I_h ≤ T * ε := by
    rw [hIh_eq]
    have huc : Continuous (fun s : ℝ => dotProduct θ.ofLp ((h (x + s • θ)).mulVec θ.ofLp)) :=
      (contDiff_rayDirQuad (θ := θ) hh_cd).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have h1 : (∫ s in (-T)..T, dotProduct θ.ofLp ((h (x + s • θ)).mulVec θ.ofLp)) ≤
        ∫ _s in (-T)..T, ε :=
      intervalIntegral.integral_mono_on (by linarith)
        (huc.intervalIntegrable (-T) T) intervalIntegrable_const
        fun s _ => (le_abs_self _).trans (by
          have hb := hh_op (x + s • θ) θ θ; rwa [hθ, mul_one, mul_one] at hb)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hIA_hi : I_A ≤ 2 * T * ε := by
    rw [hIA_eq]
    have huc : Continuous (fun s : ℝ => ⟪A (x + s • θ), θ⟫) := by
      have heq : (fun s : ℝ => ⟪A (x + s • θ), θ⟫) =
          fun s => ∑ k : Fin 3, A (x + s • θ) k * θ k :=
        funext fun s => inner_R3_eq_sum _ _
      rw [heq]
      exact continuous_finsetSum3D Finset.univ fun k _ =>
        ((hA_cont k).comp (continuous_const.add (continuous_id.smul continuous_const))).mul
          continuous_const
    have h1 : (∫ s in (-T)..T, ⟪A (x + s • θ), θ⟫) ≤ ∫ _s in (-T)..T, ε :=
      intervalIntegral.integral_mono_on (by linarith)
        (huc.intervalIntegrable (-T) T) intervalIntegrable_const
        fun s _ => (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by
          rw [hθ, mul_one]; exact hA_bd _))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hDR_le_4R : D_R ≤ 4 * R_Ω := by
    have hε2_le : ε ^ 2 ≤ 1 / 16 := by nlinarith only [hε_nn, hε_le]
    have hsum_up : D_R ≤ 2 * T + 3 * T * ε + (T / 2) * ε ^ 2 := by
      linarith [hup1, hIh_hi, hIA_hi]
    nlinarith only [hsum_up, hT_pos, hT_le, hR_pos, hε_nn, hε_le, hε2_le]
  have hlo : -(6 * R_Ω * C_cal * ε ^ 2) ≤ D_R - 2 * T - (1 / 2 : ℝ) * I_h - I_A := by
    have h1 : 2 * T + (1 / 2 : ℝ) * I_h + I_A - D_R ≤ ((3 / 2 : ℝ) * C_cal * ε ^ 2) * D_R := by
      dsimp only [K] at hsub_cal; linarith
    have h2 : ((3 / 2 : ℝ) * C_cal * ε ^ 2) * D_R ≤
        ((3 / 2 : ℝ) * C_cal * ε ^ 2) * (4 * R_Ω) :=
      mul_le_mul_of_nonneg_left hDR_le_4R (by positivity)
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

/-! ## Section 2: Time-Reversal Parity Separation Across Disjoint Caps & 1-Form `curl3D`
    Equatorial Belt Inversion -/

/-- Complex-valued 1-form Doppler / magnetic X-ray transform
`I₁ A (x, θ) = ((∫_{ℝ} ⟪A(x + s • θ), θ⟫ ds : ℝ) : ℂ)`. -/
noncomputable def rayTransform1 (A : R3 → R3) (x θ : R3) : ℂ :=
  ((∫ s : ℝ, ⟪A (x + s • θ), θ⟫ : ℝ) : ℂ)

/-- Exterior derivative / magnetic field 2-form `(curl3D A z)_{ij} = ∂_i A_j(z) - ∂_j A_i(z)`. -/
noncomputable def curl3D (A : R3 → R3) (z : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => dR3 i (fun y => A y j) z - dR3 j (fun y => A y i) z

/-- Scalar gradient vector field `(grad3D φ z)_k = ∂_k φ(z)` (`U(1)` magnetic potential gauge). -/
noncomputable def grad3D (φ : R3 → ℝ) (z : R3) : R3 :=
  ∑ k : Fin 3, (dR3 k φ z) • e3 k

lemma grad3D_apply (φ : R3 → ℝ) (z : R3) (k : Fin 3) :
    grad3D φ z k = dR3 k φ z := by
  unfold grad3D
  rw [Fin.sum_univ_three]
  fin_cases k <;> simp [e3]

/-- **Exact Pointwise `U(1)` Gauge Annihilation (`curl3D (grad3D φ) z = 0` Everywhere on `ℝ³`):** -/
theorem curl3D_grad3D_eq_zero {φ : R3 → ℝ} (hφ : ContDiff ℝ (2 : ℕ∞) φ) (z : R3) :
    curl3D (grad3D φ) z = 0 := by
  ext i j
  change curl3D (grad3D φ) z i j = 0
  unfold curl3D
  have hgi : (fun y => grad3D φ y j) = dR3 j φ := funext fun y => grad3D_apply φ y j
  have hgj : (fun y => grad3D φ y i) = dR3 i φ := funext fun y => grad3D_apply φ y i
  rw [hgi, hgj, dR3_comm_of_contDiff_two hφ i j z, sub_self]

private lemma integral_real_comp_neg_of_supp {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hsupp : ∀ s : ℝ, R < |s| → f s = 0) :
    (∫ s : ℝ, f (-s)) = ∫ s : ℝ, f s := by
  have habs_gt : ∀ {s : ℝ}, s ∉ Set.Icc (-R) R → R < |s| := fun {s} hs => by
    simp only [Set.mem_Icc, not_and_or, not_le] at hs
    rcases hs with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hl : (∫ s : ℝ, f (-s)) = ∫ s in (-R)..R, f (-s) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_).symm
    exact hsupp (-s) (by rw [abs_neg]; exact habs_gt hs)
  have hr : (∫ s : ℝ, f s) = ∫ s in (-R)..R, f s := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => hsupp s (habs_gt hs)).symm
  have hcomp := intervalIntegral.integral_comp_neg (a := -R) (b := R) (f := f)
  rw [neg_neg] at hcomp
  rw [hl, hr, hcomp]

private lemma norm_orth_ray_gt_of_abs_gt {R_0 : ℝ} (hR0 : 0 < R_0)
    {x θ : R3} (hθ : ‖θ‖ = 1) (hx_orth : ⟪θ, x⟫ = 0)
    {s : ℝ} (hs : R_0 < |s|) : R_0 < ‖x + s • θ‖ := by
  have hs2 : R_0 ^ 2 < s ^ 2 := by
    have htmp := pow_lt_pow_left₀ hs hR0.le two_ne_zero
    rwa [sq_abs] at htmp
  have hnsq : R_0 ^ 2 < ‖x + s • θ‖ ^ 2 := by
    rw [norm_add_smul_orth_sq hθ hx_orth s]; nlinarith only [hs2, sq_nonneg ‖x‖]
  nlinarith only [norm_nonneg (x + s • θ), hR0, hnsq]

/-- **Time-Reversal Parity Separation Across Strictly Disjoint Boundary Caps (`Γ_- ∩ Γ_+ = ∅`):**
Measuring `randersBoundaryDist3D` ONLY between the two strictly disjoint caps
`Γ_- = bdryCap3D R_Ω (-θ₀) η_cap` and `Γ_+ = bdryCap3D R_Ω θ₀ η_cap` (forward `(p, q) ∈ Γ_- × Γ_+`
and reversed `(q, p) ∈ Γ_+ × Γ_-`) simultaneously bounds **both** `rayTransform2 (h₁ - h₂)` **and**
`rayTransform1 (A₁ - A₂)` across the entire open direction cap `‖θ - θ₀‖ < η_dir`! -/
theorem disjoint_patch_randers_parity_separation_3D
    {R_0 R_Ω η_dir η_cap ε L_grad L_A δ : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hLA_nn : 0 ≤ L_A)
    (hMw_le : (R_Ω * (L_grad + 2 * L_A) + 1) * ε ≤ 1 / 2)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3} {A₁ A₂ : R3 → R3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp_h₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0) (hsupp_h₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 → |fderiv ℝ (rayDirQuad θ h₁) z w| ≤ (L_grad * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 → |fderiv ℝ (rayDirQuad θ h₂) z w| ≤ (L_grad * ε) * ‖w‖)
    (hA₁_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A₁ z k))
    (hA₂_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A₂ z k))
    (hsupp_A₁ : ∀ z : R3, R_0 < ‖z‖ → A₁ z = 0) (hsupp_A₂ : ∀ z : R3, R_0 < ‖z‖ → A₂ z = 0)
    (hA₁_bd : ∀ z : R3, ‖A₁ z‖ ≤ ε) (hA₂_bd : ∀ z : R3, ‖A₂ z‖ ≤ ε)
    (hA₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₁ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hA₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₂ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hfwd_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ p q -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ p q| ≤ δ)
    (hrev_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ q p -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ q p| ≤ δ) :
    let M_w := R_Ω * (L_grad + 2 * L_A) + 1
    let C_cal := 5 + 9 * M_w ^ 2
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    (∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform2 (realAnisoToSymTensor2 (fun z => h₁ z - h₂ z)) x θ‖ ≤
        2 * δ + 24 * R_Ω * C_cal * ε ^ 2) ∧
    (∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform1 (fun z => A₁ z - A₂ z) x θ‖ ≤
        δ + 12 * R_Ω * C_cal * ε ^ 2) := by
  intro M_w C_cal
  have hR_pos : 0 < R_Ω := by linarith
  have hboth : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform2 (realAnisoToSymTensor2 (fun z => h₁ z - h₂ z)) x θ‖ ≤
        2 * δ + 24 * R_Ω * C_cal * ε ^ 2 ∧
      ‖rayTransform1 (fun z => A₁ z - A₂ z) x θ‖ ≤
        δ + 12 * R_Ω * C_cal * ε ^ 2 := by
    intro θ x hθ hdir hx_orth
    by_cases hx_out : R_0 < ‖x‖
    · have hout_ray : ∀ s : ℝ, R_0 < ‖x + s • θ‖ := fun s => by
        have hx2 := pow_lt_pow_left₀ hx_out hR0_pos.le two_ne_zero
        have hnsq : R_0 ^ 2 < ‖x + s • θ‖ ^ 2 := by
          rw [norm_add_smul_orth_sq hθ hx_orth s]; nlinarith only [hx2, sq_nonneg s]
        nlinarith only [norm_nonneg (x + s • θ), hR0_pos, hnsq]
      have hz2 : rayTransform2 (realAnisoToSymTensor2 (fun z => h₁ z - h₂ z)) x θ = 0 := by
        rw [rayTransform2_realAniso_eq]
        have hfn0 : (fun s : ℝ => rayDirQuad θ (fun z => h₁ z - h₂ z) (x + s • θ)) =
            fun _ => 0 := funext fun s => by
          simp [rayDirQuad, hsupp_h₁ _ (hout_ray s), hsupp_h₂ _ (hout_ray s)]
        rw [hfn0, integral_zero, Complex.ofReal_zero]
      have hz1 : rayTransform1 (fun z => A₁ z - A₂ z) x θ = 0 := by
        unfold rayTransform1
        have hfn0 : (fun s : ℝ => ⟪A₁ (x + s • θ) - A₂ (x + s • θ), θ⟫) = fun _ => 0 :=
          funext fun s => by simp [hsupp_A₁ _ (hout_ray s), hsupp_A₂ _ (hout_ray s)]
        rw [hfn0, integral_zero, Complex.ofReal_zero]
      refine ⟨?_, ?_⟩
      · rw [hz2, norm_zero]; positivity
      · rw [hz1, norm_zero]; positivity
    · replace hx_out := not_lt.mp hx_out
      have hch : ∃ T : ℝ, 0 < T ∧ T ≤ R_Ω ∧ ‖x‖ + R_0 ≤ T ∧
          (x - T • θ) ∈ bdryCap3D R_Ω (-θ₀) η_cap ∧
          (x + T • θ) ∈ bdryCap3D R_Ω θ₀ η_cap := by
        obtain ⟨hT_pos, hT_le, -, hp_cap, hq_cap⟩ :=
          chordEndpoints_mem_disjoint_bdryCaps_3D hR0_pos (by linarith) hcap_ap hθ₀ hθ hx_orth
            hx_out hdir
        let T₀ := Real.sqrt (R_Ω ^ 2 - ‖x‖ ^ 2)
        have hTR : ‖x‖ + R_0 ≤ T₀ := by
          have hx2 : ‖x‖ ^ 2 ≤ R_0 ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_out 2
          have hT_sq : T₀ ^ 2 = R_Ω ^ 2 - ‖x‖ ^ 2 := Real.sq_sqrt (by nlinarith [hR0_pos, hR0_core])
          have h2R0_sq : (2 * R_0) ^ 2 ≤ T₀ ^ 2 := by rw [hT_sq]; nlinarith [hR0_pos, hR0_core]
          nlinarith [hT_pos, hR0_pos, h2R0_sq]
        exact ⟨T₀, hT_pos, hT_le, hTR, hp_cap, hq_cap⟩
      obtain ⟨T, hT_pos, hT_le, hTR, hp_cap, hq_cap⟩ := hch
      have hp_ball : x - T • θ ∈ Metric.closedBall (0 : R3) R_Ω := by
        rw [Metric.mem_closedBall, dist_zero_right, hp_cap.1]
      have hq_ball : x + T • θ ∈ Metric.closedBall (0 : R3) R_Ω := by
        rw [Metric.mem_closedBall, dist_zero_right, hq_cap.1]
      have h_negθ : ‖-θ‖ = 1 := by rw [norm_neg, hθ]
      have hx_neg_orth : ⟪-θ, x⟫ = 0 := by rw [inner_neg_left, hx_orth, neg_zero]
      have hp_eq_rev : x + T • (-θ) = x - T • θ := by rw [smul_neg, ← sub_eq_add_neg]
      have hq_eq_rev : x - T • (-θ) = x + T • θ := by rw [smul_neg, sub_neg_eq_add]
      have hQ_even : ∀ (m : AnisoMatR 3), rayDirQuad (-θ) m = rayDirQuad θ m := fun m => by
        funext z; unfold rayDirQuad
        change dotProduct (-θ.ofLp) ((m z).mulVec (-θ.ofLp)) = _
        rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
      have h1_fwd := randers_near_flat_quadratic_linearization_3D hT_pos hT_le hε_nn hε_le
        hLg_nn hLA_nn hMw_le hθ hx_orth hTR hp_ball hq_ball hh₁_cd hh₁_symm hsupp_h₁ hh₁_op
        (hQ₁_lip θ · · hθ) hA₁_cd hsupp_A₁ hA₁_bd (hA₁_lip θ · · hθ)
      have h2_fwd := randers_near_flat_quadratic_linearization_3D hT_pos hT_le hε_nn hε_le
        hLg_nn hLA_nn hMw_le hθ hx_orth hTR hp_ball hq_ball hh₂_cd hh₂_symm hsupp_h₂ hh₂_op
        (hQ₂_lip θ · · hθ) hA₂_cd hsupp_A₂ hA₂_bd (hA₂_lip θ · · hθ)
      have h1_rev := randers_near_flat_quadratic_linearization_3D hT_pos hT_le hε_nn hε_le
        hLg_nn hLA_nn hMw_le h_negθ hx_neg_orth hTR
        (by rw [hq_eq_rev]; exact hq_ball) (by rw [hp_eq_rev]; exact hp_ball)
        hh₁_cd hh₁_symm hsupp_h₁ hh₁_op
        (by rw [hQ_even]; exact (hQ₁_lip θ · · hθ))
        hA₁_cd hsupp_A₁ hA₁_bd (hA₁_lip (-θ) · · h_negθ)
      have h2_rev := randers_near_flat_quadratic_linearization_3D hT_pos hT_le hε_nn hε_le
        hLg_nn hLA_nn hMw_le h_negθ hx_neg_orth hTR
        (by rw [hq_eq_rev]; exact hq_ball) (by rw [hp_eq_rev]; exact hp_ball)
        hh₂_cd hh₂_symm hsupp_h₂ hh₂_op
        (by rw [hQ_even]; exact (hQ₂_lip θ · · hθ))
        hA₂_cd hsupp_A₂ hA₂_bd (hA₂_lip (-θ) · · h_negθ)
      dsimp only at h1_fwd h2_fwd h1_rev h2_rev
      rw [hq_eq_rev, hp_eq_rev] at h1_rev h2_rev
      have hIh_rev : ∀ {m : AnisoMatR 3}, (∀ z : R3, R_0 < ‖z‖ → m z = 0) →
          (∫ s : ℝ, rayDirQuad (-θ) m (x + s • (-θ))) =
            ∫ s : ℝ, rayDirQuad θ m (x + s • θ) := fun {m} hm_s => by
        rw [hQ_even]
        have hpt : (fun s : ℝ => rayDirQuad θ m (x + s • (-θ))) =
            fun s => rayDirQuad θ m (x + (-s) • θ) :=
          funext fun s => by rw [smul_neg, ← neg_smul]
        rw [hpt]
        exact integral_real_comp_neg_of_supp hR0_pos.le (f := fun u => rayDirQuad θ m (x + u • θ))
          fun u hu => by
            simp [rayDirQuad, hm_s _ (norm_orth_ray_gt_of_abs_gt hR0_pos hθ hx_orth hu)]
      have hIA_rev : ∀ {B : R3 → R3}, (∀ z : R3, R_0 < ‖z‖ → B z = 0) →
          (∫ s : ℝ, ⟪B (x + s • (-θ)), -θ⟫) = -∫ s : ℝ, ⟪B (x + s • θ), θ⟫ := fun {B} hB_s => by
        have hpt : (fun s : ℝ => ⟪B (x + s • (-θ)), -θ⟫) =
            fun s => -(⟪B (x + (-s) • θ), θ⟫) :=
          funext fun s => by rw [smul_neg, ← neg_smul, inner_neg_right]
        rw [hpt, integral_neg]
        refine congrArg Neg.neg ?_
        exact integral_real_comp_neg_of_supp hR0_pos.le (f := fun u => ⟪B (x + u • θ), θ⟫)
          fun u hu => by simp [hB_s _ (norm_orth_ray_gt_of_abs_gt hR0_pos hθ hx_orth hu)]
      rw [hIh_rev hsupp_h₁, hIA_rev hsupp_A₁] at h1_rev
      rw [hIh_rev hsupp_h₂, hIA_rev hsupp_A₂] at h2_rev
      have hdf := hfwd_data _ hp_cap _ hq_cap
      have hdr := hrev_data _ hp_cap _ hq_cap
      have hint_Q : ∀ {m : AnisoMatR 3},
          (∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => m z i j)) →
          (∀ z : R3, R_0 < ‖z‖ → m z = 0) →
          Integrable (fun s : ℝ => rayDirQuad θ m (x + s • θ)) volume :=
        fun {m} hm_cd hm_s => by
          have hcs : HasCompactSupport (fun s : ℝ => rayDirQuad θ m (x + s • θ)) :=
            HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R_0) (b := R_0))
              fun s hs => by
                rw [Set.mem_Icc]; by_contra hout
                simp only [not_and_or, not_le] at hout
                have hgt_s : R_0 < |s| := by
                  rcases hout with h1 | h2
                  · rw [abs_of_neg (by linarith)]; linarith
                  · rw [abs_of_pos (by linarith)]; linarith
                exact hs (by simp [rayDirQuad,
                  hm_s _ (norm_orth_ray_gt_of_abs_gt hR0_pos hθ hx_orth hgt_s)])
          exact ((contDiff_rayDirQuad (θ := θ) hm_cd).continuous.comp
            (continuous_const.add
              (continuous_id.smul continuous_const))).integrable_of_hasCompactSupport hcs
      have hint_A : ∀ {B : R3 → R3},
          (∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => B z k)) →
          (∀ z : R3, R_0 < ‖z‖ → B z = 0) →
          Integrable (fun s : ℝ => ⟪B (x + s • θ), θ⟫) volume :=
        fun {B} hB_cd hB_s => by
          have hcs : HasCompactSupport (fun s : ℝ => ⟪B (x + s • θ), θ⟫) :=
            HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R_0) (b := R_0))
              fun s hs => by
                rw [Set.mem_Icc]; by_contra hout
                simp only [not_and_or, not_le] at hout
                have hgt_s : R_0 < |s| := by
                  rcases hout with h1 | h2
                  · rw [abs_of_neg (by linarith)]; linarith
                  · rw [abs_of_pos (by linarith)]; linarith
                exact hs (by simp [hB_s _ (norm_orth_ray_gt_of_abs_gt hR0_pos hθ hx_orth hgt_s)])
          have huc : Continuous (fun s : ℝ => ⟪B (x + s • θ), θ⟫) := by
            have heq : (fun s : ℝ => ⟪B (x + s • θ), θ⟫) =
                fun s => ∑ k : Fin 3, B (x + s • θ) k * θ k :=
              funext fun s => inner_R3_eq_sum _ _
            rw [heq]
            exact continuous_finsetSum3D Finset.univ fun k _ =>
              (((hB_cd k).continuous.comp
                (continuous_const.add (continuous_id.smul continuous_const))).mul
                continuous_const)
          exact huc.integrable_of_hasCompactSupport hcs
      refine ⟨?_, ?_⟩
      · rw [rayTransform2_realAniso_eq, Complex.norm_real, Real.norm_eq_abs]
        have hsub_Q : (∫ s : ℝ, rayDirQuad θ (fun z => h₁ z - h₂ z) (x + s • θ)) =
            (∫ s : ℝ, rayDirQuad θ h₁ (x + s • θ)) -
              (∫ s : ℝ, rayDirQuad θ h₂ (x + s • θ)) := by
          have hpt : (fun s : ℝ => rayDirQuad θ (fun z => h₁ z - h₂ z) (x + s • θ)) =
              fun s => rayDirQuad θ h₁ (x + s • θ) - rayDirQuad θ h₂ (x + s • θ) :=
            funext fun s => by unfold rayDirQuad; simp [Matrix.sub_mulVec, dotProduct_sub]
          rw [hpt, integral_sub (hint_Q hh₁_cd hsupp_h₁) (hint_Q hh₂_cd hsupp_h₂)]
        rw [hsub_Q]
        exact abs_le.mpr
          ⟨by linarith [(abs_le.mp h1_fwd).1, (abs_le.mp h1_fwd).2,
                (abs_le.mp h2_fwd).1, (abs_le.mp h2_fwd).2,
                (abs_le.mp h1_rev).1, (abs_le.mp h1_rev).2,
                (abs_le.mp h2_rev).1, (abs_le.mp h2_rev).2,
                (abs_le.mp hdf).1, (abs_le.mp hdf).2,
                (abs_le.mp hdr).1, (abs_le.mp hdr).2],
           by linarith [(abs_le.mp h1_fwd).1, (abs_le.mp h1_fwd).2,
                (abs_le.mp h2_fwd).1, (abs_le.mp h2_fwd).2,
                (abs_le.mp h1_rev).1, (abs_le.mp h1_rev).2,
                (abs_le.mp h2_rev).1, (abs_le.mp h2_rev).2,
                (abs_le.mp hdf).1, (abs_le.mp hdf).2,
                (abs_le.mp hdr).1, (abs_le.mp hdr).2]⟩
      · unfold rayTransform1
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hsub_A : (∫ s : ℝ, ⟪A₁ (x + s • θ) - A₂ (x + s • θ), θ⟫) =
            (∫ s : ℝ, ⟪A₁ (x + s • θ), θ⟫) - (∫ s : ℝ, ⟪A₂ (x + s • θ), θ⟫) := by
          have hpt : (fun s : ℝ => ⟪A₁ (x + s • θ) - A₂ (x + s • θ), θ⟫) =
              fun s => ⟪A₁ (x + s • θ), θ⟫ - ⟪A₂ (x + s • θ), θ⟫ :=
            funext fun s => inner_sub_left _ _ _
          rw [hpt, integral_sub (hint_A hA₁_cd hsupp_A₁) (hint_A hA₂_cd hsupp_A₂)]
        rw [hsub_A]
        exact abs_le.mpr
          ⟨by linarith [(abs_le.mp h1_fwd).1, (abs_le.mp h1_fwd).2,
                (abs_le.mp h2_fwd).1, (abs_le.mp h2_fwd).2,
                (abs_le.mp h1_rev).1, (abs_le.mp h1_rev).2,
                (abs_le.mp h2_rev).1, (abs_le.mp h2_rev).2,
                (abs_le.mp hdf).1, (abs_le.mp hdf).2,
                (abs_le.mp hdr).1, (abs_le.mp hdr).2],
           by linarith [(abs_le.mp h1_fwd).1, (abs_le.mp h1_fwd).2,
                (abs_le.mp h2_fwd).1, (abs_le.mp h2_fwd).2,
                (abs_le.mp h1_rev).1, (abs_le.mp h1_rev).2,
                (abs_le.mp h2_rev).1, (abs_le.mp h2_rev).2,
                (abs_le.mp hdf).1, (abs_le.mp hdf).2,
                (abs_le.mp hdr).1, (abs_le.mp hdr).2]⟩
  exact ⟨bdryCap3D_disjoint_antipodal hR_pos hcap_le hθ₀,
    fun θ x hθ hdir hx => (hboth θ x hθ hdir hx).1,
    fun θ x hθ hdir hx => (hboth θ x hθ hdir hx).2⟩

/-! ## Section 3: 1-Form Magnetic Curl (`curl3D`) Equatorial Belt Inversion & Simultaneous
    `U(1) × Diff` Gauge-Invariant Logarithmic `L²` Stability -/

lemma fourier_ofReal_const_mul (a : ℝ) (g : R3 → ℝ) (ζ : R3) :
    𝓕 (fun z => ((a * g z : ℝ) : ℂ)) ζ = (a : ℂ) * 𝓕 (fun z => (g z : ℂ)) ζ := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Circle.smul_def, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- **1-Form Doppler / Magnetic Fourier Slice Bound (`‖∑_k 𝓕(B_k)(ζ) θ_k‖ ≤ 4 R_0² δ_mag`):**
Whenever `‖θ‖ = 1`, `⟪ζ, θ⟫ = 0`, `B : R3 → R3` is continuous and supported in `closedBall 0 R_0`,
and `‖rayTransform1 B x θ‖ ≤ δ_mag` for all `x ⊥ θ`, we have
`‖∑ k : Fin 3, 𝓕 (fun z => ((B z k : ℝ) : ℂ)) ζ * (θ k : ℂ)‖ ≤ 4 * R_0 ^ 2 * δ_mag`! -/
theorem fourier_slice_oneForm_le_of_rayTransform1_le
    {R_0 δ_mag : ℝ} (hR0 : 0 < R_0) (hδ_nn : 0 ≤ δ_mag)
    {B : R3 → R3} (hB_c : ∀ k : Fin 3, Continuous (fun z => B z k))
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → B z = 0)
    {θ ζ : R3} (hθ : ‖θ‖ = 1) (horth : ⟪ζ, θ⟫ = 0)
    (hray : ∀ x : R3, ⟪θ, x⟫ = 0 → ‖rayTransform1 B x θ‖ ≤ δ_mag) :
    ‖∑ k : Fin 3, 𝓕 (fun z => ((B z k : ℝ) : ℂ)) ζ * (θ k : ℂ)‖ ≤
      4 * R_0 ^ 2 * δ_mag := by
  have hθ_sum : ∑ i : Fin 3, (θ i : ℂ) * (θ i : ℂ) = 1 := by
    have h1 : ‖θ‖ ^ 2 = ∑ i : Fin 3, (θ i) ^ 2 := norm_sq_R3_eq_sum θ
    rw [hθ, one_pow] at h1
    have h2 := congrArg Complex.ofReal h1.symm
    push_cast at h2
    simpa only [sq] using h2
  have hθ_sum3 : (θ 0 : ℂ) * (θ 0 : ℂ) + (θ 1 : ℂ) * (θ 1 : ℂ) +
      (θ 2 : ℂ) * (θ 2 : ℂ) = 1 := by
    simpa only [Fin.sum_univ_three] using hθ_sum
  let g_B : R3 → ℝ := fun z => ⟪B z, θ⟫
  have hgB_c : Continuous g_B := by
    have heq : g_B = fun z => ∑ k : Fin 3, B z k * θ k :=
      funext fun z => inner_R3_eq_sum (B z) θ
    rw [heq]
    exact continuous_finsetSum3D Finset.univ fun k _ => (hB_c k).mul continuous_const
  let f_B : SymTensor2 3 := fun z i j => if i = j then ((g_B z : ℝ) : ℂ) else 0
  have hf_c : ∀ i j : Fin 3, Continuous (fun z => f_B z i j) := fun i j => by
    by_cases hij : i = j
    · subst hij
      have hf : (fun z => f_B z i i) = fun z => ((g_B z : ℝ) : ℂ) :=
        funext fun z => by simp [f_B]
      rw [hf]; exact Complex.continuous_ofReal.comp hgB_c
    · have hf : (fun z => f_B z i j) = fun _ => 0 :=
        funext fun z => by simp [f_B, hij]
      rw [hf]; exact continuous_const
  have hf_supp : ∀ z : R3, R_0 < ‖z‖ → f_B z = 0 := fun z hz => by
    ext i j
    simp [f_B, g_B, hsupp z hz]
  have hray_eq : ∀ x : R3, rayTransform2 f_B x θ = rayTransform1 B x θ := fun x => by
    unfold rayTransform2 rayTransform1
    have hofR : ((∫ s : ℝ, ⟪B (x + s • θ), θ⟫ : ℝ) : ℂ) =
        ∫ s : ℝ, ((⟪B (x + s • θ), θ⟫ : ℝ) : ℂ) := integral_ofReal.symm
    rw [hofR]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only [f_B, g_B]
    simp only [Fin.sum_univ_three, ↓reduceIte]
    have hneq01 : (0 : Fin 3) ≠ 1 := by decide
    have hneq02 : (0 : Fin 3) ≠ 2 := by decide
    have hneq10 : (1 : Fin 3) ≠ 0 := by decide
    have hneq12 : (1 : Fin 3) ≠ 2 := by decide
    have hneq20 : (2 : Fin 3) ≠ 0 := by decide
    have hneq21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [hneq01, hneq02, hneq10, hneq12, hneq20, hneq21, ↓reduceIte]
    linear_combination ((⟪B (x + s • θ), θ⟫ : ℝ) : ℂ) * hθ_sum3
  have hslice := fourier_slice_quadFormC_le_of_rayTransform2_le hR0 hδ_nn hf_c hf_supp
    hθ horth (fun x hx => by rw [hray_eq x]; exact hray x hx)
  have hF0 : 𝓕 (fun _ : R3 => (0 : ℂ)) ζ = 0 := by rw [Real.fourier_eq]; simp
  have hquad_eq : quadFormC (fun i j => 𝓕 (fun z => f_B z i j) ζ) θ θ =
      ∑ k : Fin 3, 𝓕 (fun z => ((B z k : ℝ) : ℂ)) ζ * (θ k : ℂ) := by
    have hdiag_F : ∀ i j : Fin 3,
        𝓕 (fun z => f_B z i j) ζ =
          if i = j then 𝓕 (fun z => ((g_B z : ℝ) : ℂ)) ζ else 0 := fun i j => by
      by_cases hij : i = j
      · subst hij; simp [f_B]
      · simp [f_B, hij, hF0]
    unfold quadFormC
    simp_rw [hdiag_F]
    simp only [Fin.sum_univ_three, ↓reduceIte]
    have hneq01 : (0 : Fin 3) ≠ 1 := by decide
    have hneq02 : (0 : Fin 3) ≠ 2 := by decide
    have hneq10 : (1 : Fin 3) ≠ 0 := by decide
    have hneq12 : (1 : Fin 3) ≠ 2 := by decide
    have hneq20 : (2 : Fin 3) ≠ 0 := by decide
    have hneq21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [hneq01, hneq02, hneq10, hneq12, hneq20, hneq21, ↓reduceIte]
    have h1 : 𝓕 (fun z => ((g_B z : ℝ) : ℂ)) ζ * (θ 0 : ℂ) * (θ 0 : ℂ) + 0 * (θ 0 : ℂ) * (θ 1 : ℂ) +
        0 * (θ 0 : ℂ) * (θ 2 : ℂ) +
        (0 * (θ 1 : ℂ) * (θ 0 : ℂ) + 𝓕 (fun z => ((g_B z : ℝ) : ℂ)) ζ * (θ 1 : ℂ) * (θ 1 : ℂ) +
          0 * (θ 1 : ℂ) * (θ 2 : ℂ)) +
        (0 * (θ 2 : ℂ) * (θ 0 : ℂ) + 0 * (θ 2 : ℂ) * (θ 1 : ℂ) +
          𝓕 (fun z => ((g_B z : ℝ) : ℂ)) ζ * (θ 2 : ℂ) * (θ 2 : ℂ)) =
        𝓕 (fun z => ((g_B z : ℝ) : ℂ)) ζ := by
      linear_combination 𝓕 (fun z => ((g_B z : ℝ) : ℂ)) ζ * hθ_sum3
    rw [h1]
    have hgB_sum : (fun z : R3 => ((g_B z : ℝ) : ℂ)) =
        fun z => ((∑ k : Fin 3, θ k * B z k : ℝ) : ℂ) :=
      funext fun z => congrArg Complex.ofReal (by
        dsimp only [g_B]; rw [inner_R3_eq_sum]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _)
    rw [hgB_sum,
      fourier_ofReal_finsetSum Finset.univ (R_0 := R_0) (g := fun k z => θ k * B z k)
        (fun k _ => continuous_const.mul (hB_c k))
        (fun k _ z hz => by simp [hsupp z hz])]
    simp only [Fin.sum_univ_three]
    rw [fourier_ofReal_const_mul, fourier_ofReal_const_mul, fourier_ofReal_const_mul]
    ring
  rwa [hquad_eq] at hslice

/-- Exact Fourier symbol of `curl3D B`:
`𝓕 (curl3D B · i j) ζ = (2π i) * (ζ_i 𝓕(B_j)(ζ) - ζ_j 𝓕(B_i)(ζ))`. -/
theorem fourier_curl3D_eq {R_0 : ℝ} {B : R3 → R3}
    (hB_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => B z k))
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → B z = 0) (ζ : R3) (i j : Fin 3) :
    𝓕 (fun z => ((curl3D B z i j : ℝ) : ℂ)) ζ =
      (2 * Real.pi * Complex.I) *
        ((ζ i : ℂ) * 𝓕 (fun z => ((B z j : ℝ) : ℂ)) ζ -
          (ζ j : ℂ) * 𝓕 (fun z => ((B z i : ℝ) : ℂ)) ζ) := by
  have hBs : ∀ (k : Fin 3) (z : R3), R_0 < ‖z‖ → B z k = 0 :=
    fun k z hz => by simp [hsupp z hz]
  let d1 : R3 → ℝ := dR3 i (fun y => B y j)
  let d2 : R3 → ℝ := dR3 j (fun y => B y i)
  have hd1_c : Continuous d1 :=
    (contDiff_nat_dR3 (m := 0) i (hB_cd j : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous
  have hd2_c : Continuous d2 :=
    (contDiff_nat_dR3 (m := 0) j (hB_cd i : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous
  have hd1_s : ∀ z : R3, R_0 < ‖z‖ → d1 z = 0 :=
    fun z hz => dR3_eq_zero_of_outside (hBs j) i hz
  have hd2_s : ∀ z : R3, R_0 < ‖z‖ → d2 z = 0 :=
    fun z hz => dR3_eq_zero_of_outside (hBs i) j hz
  have hsub : (fun z => ((curl3D B z i j : ℝ) : ℂ)) =
      fun z => (((d1 z - d2 z) : ℝ) : ℂ) := rfl
  rw [hsub, fourier_ofReal_sub (g₁ := d1) (g₂ := d2) hd1_c hd2_c hd1_s hd2_s]
  dsimp only [d1, d2]
  rw [fourier_dR3_ofReal (hB_cd j) (hBs j) i ζ,
    fourier_dR3_ofReal (hB_cd i) (hBs i) j ζ]
  ring

/-- Orthonormal completeness identity `∑ m : Fin 3, b m j * b m l = if j = l then 1 else 0`
for any `b : OrthonormalBasis (Fin 3) ℝ R3`. -/
lemma orthonormalBasis_coord_completeness_3D (b : OrthonormalBasis (Fin 3) ℝ R3)
    (j l : Fin 3) :
    ∑ m : Fin 3, (b m j : ℂ) * (b m l : ℂ) = if j = l then 1 else 0 := by
  have hsum := b.sum_repr (e3 j)
  rw [Fin.sum_univ_three] at hsum
  have hl := congrArg (fun v : R3 => v l) hsum
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, OrthonormalBasis.repr_apply_apply] at hl
  have hinn : ∀ m : Fin 3, ⟪b m, e3 j⟫ = b m j := fun m => inner_e3_left (b m) j
  rw [hinn 0, hinn 1, hinn 2] at hl
  have he3_jl : e3 j l = if j = l then (1 : ℝ) else 0 := by
    fin_cases j <;> fin_cases l <;> simp [e3]
  rw [he3_jl] at hl
  have hC := congrArg Complex.ofReal hl
  rw [Fin.sum_univ_three]
  push_cast at hC
  split_ifs at hC ⊢ <;> simpa using hC

/-- **Equatorial Belt Fourier Bound for 1-Form Magnetic Curl (`curl3D B`):**
2-angle great-circle polarization (`b 0` and `cos α • b 0 + sin α • b 1`) bounds
`‖𝓕(curl3D B · i j)(ζ)‖ ≤ (40 * R_0² / α) * (2π ‖ζ‖) * δ_mag` across the entire equatorial belt
`|⟪ζ, θ₀⟫| ≤ α * ‖ζ‖`, with the longitudinal `U(1)` gauge component `⟪𝓕 B(ζ), b 2⟫` cancelling
identically! -/
theorem equatorial_belt_curl3D_fourier_bound_3D {R_0 η_dir δ_mag : ℝ}
    (hR0 : 0 < R_0) (hη_pos : 0 < η_dir) (hδ_nn : 0 ≤ δ_mag)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {B : R3 → R3} (hB_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => B z k))
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → B z = 0)
    (hcap_ray : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform1 B x θ‖ ≤ δ_mag)
    {ζ : R3} (hζ0 : ζ ≠ 0)
    (hbelt : |⟪ζ, θ₀⟫| ≤ min (1 / 2 : ℝ) (η_dir / 4) * ‖ζ‖) (i j : Fin 3) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    ‖𝓕 (fun z => ((curl3D B z i j : ℝ) : ℂ)) ζ‖ ≤
      (40 * R_0 ^ 2 / α) * (2 * Real.pi * ‖ζ‖) * δ_mag := by
  intro α
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le : α ≤ 1 / 2 := min_le_left _ _
  obtain ⟨b, hζ_eq, hcap0, -, hcapp, -, hθp_norm, -⟩ :=
    belt_orthonormalBasis_three_probes_3D hη_pos hθ₀ hζ0 hbelt
  set θ_p : R3 := Real.cos α • b 0 + Real.sin α • b 1
  have hζ_b0 : ⟪ζ, b 0⟫ = 0 := by
    rw [hζ_eq, real_inner_smul_left, b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0), mul_zero]
  have hζ_b1 : ⟪ζ, b 1⟫ = 0 := by
    rw [hζ_eq, real_inner_smul_left, b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1), mul_zero]
  have hζ_θp : ⟪ζ, θ_p⟫ = 0 := by
    dsimp only [θ_p]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hζ_b0, hζ_b1]; ring
  let u : Fin 3 → ℂ := fun k => 𝓕 (fun z => ((B z k : ℝ) : ℂ)) ζ
  set B_1 : ℝ := 4 * R_0 ^ 2 * δ_mag
  have hB1_nn : 0 ≤ B_1 := by dsimp only [B_1]; positivity
  let c : Fin 3 → ℂ := fun m => ∑ l : Fin 3, u l * (b m l : ℂ)
  have hc0_le : ‖c 0‖ ≤ B_1 :=
    fourier_slice_oneForm_le_of_rayTransform1_le hR0 hδ_nn
      (fun k => (hB_cd k).continuous) hsupp (b.orthonormal.1 0) hζ_b0
      (fun x hx => hcap_ray (b 0) x (b.orthonormal.1 0) hcap0 hx)
  have hcp_le : ‖∑ l : Fin 3, u l * (θ_p l : ℂ)‖ ≤ B_1 :=
    fourier_slice_oneForm_le_of_rayTransform1_le hR0 hδ_nn
      (fun k => (hB_cd k).continuous) hsupp hθp_norm hζ_θp
      (fun x hx => hcap_ray θ_p x hθp_norm hcapp hx)
  have hcp_decomp : (∑ l : Fin 3, u l * (θ_p l : ℂ)) =
      (Real.cos α : ℂ) * c 0 + (Real.sin α : ℂ) * c 1 := by
    dsimp only [c, θ_p]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, Fin.sum_univ_three]
    ring
  have hsin_ge : α / 2 ≤ Real.sin α := half_le_sin_of_le_half hα_pos.le hα_le
  have hc1_le : ‖c 1‖ ≤ (4 / α) * B_1 := by
    have hsin_pos : 0 < Real.sin α := by linarith
    have hsin_c1 : (Real.sin α : ℂ) * c 1 =
        (∑ l : Fin 3, u l * (θ_p l : ℂ)) - (Real.cos α : ℂ) * c 0 := by
      rw [hcp_decomp]; ring
    have hnorm_prod : Real.sin α * ‖c 1‖ ≤ 2 * B_1 := by
      have h1 : ‖(Real.sin α : ℂ) * c 1‖ = Real.sin α * ‖c 1‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsin_pos]
      rw [← h1, hsin_c1]
      have hcos_le1 : ‖(Real.cos α : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one α
      calc ‖(∑ l : Fin 3, u l * (θ_p l : ℂ)) - (Real.cos α : ℂ) * c 0‖
          ≤ ‖∑ l : Fin 3, u l * (θ_p l : ℂ)‖ + ‖(Real.cos α : ℂ) * c 0‖ := norm_sub_le _ _
        _ ≤ B_1 + 1 * B_1 := by
            refine add_le_add hcp_le ?_
            rw [norm_mul]
            exact mul_le_mul hcos_le1 hc0_le (norm_nonneg _) zero_le_one
        _ = 2 * B_1 := by ring
    have hmul : (α / 2) * ‖c 1‖ ≤ 2 * B_1 :=
      (mul_le_mul_of_nonneg_right hsin_ge (norm_nonneg _)).trans hnorm_prod
    rw [div_mul_eq_mul_div, le_div_iff₀ hα_pos]
    nlinarith only [hmul, hα_pos]
  -- Orthonormal expansion of u_r in basis b, showing c 2 cancels identically in ζ_i u_j - ζ_j u_i:
  have hu_exp : ∀ r : Fin 3, u r = ∑ m : Fin 3, c m * (b m r : ℂ) := fun r => by
    dsimp only [c]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hper : ∀ l : Fin 3,
        ∑ m : Fin 3, u l * (b m l : ℂ) * (b m r : ℂ) =
          u l * (if r = l then 1 else 0) := fun l => by
      have h1 : (∑ m : Fin 3, u l * (b m l : ℂ) * (b m r : ℂ)) =
          u l * ∑ m : Fin 3, (b m r : ℂ) * (b m l : ℂ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [h1, orthonormalBasis_coord_completeness_3D b r l]
    simp_rw [hper]
    rw [Finset.sum_eq_single r]
    · simp
    · intro l _ hlr; simp [Ne.symm hlr]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hwedge : (ζ i : ℂ) * u j - (ζ j : ℂ) * u i =
      (‖ζ‖ : ℂ) *
        (c 0 * ((b 2 i : ℂ) * (b 0 j : ℂ) - (b 2 j : ℂ) * (b 0 i : ℂ)) +
          c 1 * ((b 2 i : ℂ) * (b 1 j : ℂ) - (b 2 j : ℂ) * (b 1 i : ℂ))) := by
    have hζ_c : ∀ r : Fin 3, (ζ r : ℂ) = (‖ζ‖ : ℂ) * (b 2 r : ℂ) := fun r => by
      have h1 := congrArg (fun v : R3 => v r) hζ_eq
      simp only [PiLp.smul_apply, smul_eq_mul] at h1
      rw [h1, Complex.ofReal_mul]
    rw [hζ_c i, hζ_c j, hu_exp j, hu_exp i]
    simp only [Fin.sum_univ_three]
    ring
  have hdet_le : ∀ m : Fin 3,
      ‖(b 2 i : ℂ) * (b m j : ℂ) - (b 2 j : ℂ) * (b m i : ℂ)‖ ≤ 2 := fun m => by
    have hb_le1 : ∀ (a k : Fin 3), ‖(b a k : ℂ)‖ ≤ 1 := fun a k => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_apply_le_norm_R3 (b a) k).trans_eq (b.orthonormal.1 a)
    calc ‖(b 2 i : ℂ) * (b m j : ℂ) - (b 2 j : ℂ) * (b m i : ℂ)‖
        ≤ ‖(b 2 i : ℂ) * (b m j : ℂ)‖ + ‖(b 2 j : ℂ) * (b m i : ℂ)‖ := norm_sub_le _ _
      _ = ‖(b 2 i : ℂ)‖ * ‖(b m j : ℂ)‖ + ‖(b 2 j : ℂ)‖ * ‖(b m i : ℂ)‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ 1 * 1 + 1 * 1 := add_le_add
          (mul_le_mul (hb_le1 2 i) (hb_le1 m j) (norm_nonneg _) zero_le_one)
          (mul_le_mul (hb_le1 2 j) (hb_le1 m i) (norm_nonneg _) zero_le_one)
      _ = 2 := by norm_num
  rw [fourier_curl3D_eq hB_cd hsupp ζ i j, norm_mul]
  have h2piI : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one]
    have hc : (2 * Real.pi : ℂ) = (((2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h2piI]
  change 2 * Real.pi * ‖(ζ i : ℂ) * u j - (ζ j : ℂ) * u i‖ ≤ _
  rw [hwedge, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg ζ)]
  have hsum_wedge : ‖c 0 * ((b 2 i : ℂ) * (b 0 j : ℂ) - (b 2 j : ℂ) * (b 0 i : ℂ)) +
      c 1 * ((b 2 i : ℂ) * (b 1 j : ℂ) - (b 2 j : ℂ) * (b 1 i : ℂ))‖ ≤
      (10 / α) * B_1 := by
    have h2_le_inv : (2 : ℝ) ≤ 2 / α := by
      rw [le_div_iff₀ hα_pos]; linarith
    calc ‖c 0 * ((b 2 i : ℂ) * (b 0 j : ℂ) - (b 2 j : ℂ) * (b 0 i : ℂ)) +
            c 1 * ((b 2 i : ℂ) * (b 1 j : ℂ) - (b 2 j : ℂ) * (b 1 i : ℂ))‖
        ≤ ‖c 0‖ * ‖(b 2 i : ℂ) * (b 0 j : ℂ) - (b 2 j : ℂ) * (b 0 i : ℂ)‖ +
            ‖c 1‖ * ‖(b 2 i : ℂ) * (b 1 j : ℂ) - (b 2 j : ℂ) * (b 1 i : ℂ)‖ := by
          simpa only [norm_mul] using norm_add_le
            (c 0 * ((b 2 i : ℂ) * (b 0 j : ℂ) - (b 2 j : ℂ) * (b 0 i : ℂ)))
            (c 1 * ((b 2 i : ℂ) * (b 1 j : ℂ) - (b 2 j : ℂ) * (b 1 i : ℂ)))
      _ ≤ B_1 * 2 + ((4 / α) * B_1) * 2 := add_le_add
          (mul_le_mul hc0_le (hdet_le 0) (norm_nonneg _) hB1_nn)
          (mul_le_mul hc1_le (hdet_le 1) (norm_nonneg _) (by positivity))
      _ = 2 * B_1 + (8 / α) * B_1 := by ring
      _ ≤ (2 / α) * B_1 + (8 / α) * B_1 :=
          add_le_add (mul_le_mul_of_nonneg_right h2_le_inv hB1_nn) le_rfl
      _ = (10 / α) * B_1 := by ring
  calc 2 * Real.pi * (‖ζ‖ *
        ‖c 0 * ((b 2 i : ℂ) * (b 0 j : ℂ) - (b 2 j : ℂ) * (b 0 i : ℂ)) +
          c 1 * ((b 2 i : ℂ) * (b 1 j : ℂ) - (b 2 j : ℂ) * (b 1 i : ℂ))‖)
      ≤ 2 * Real.pi * (‖ζ‖ * ((10 / α) * B_1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_wedge (norm_nonneg ζ)) (by positivity)
    _ = (40 * R_0 ^ 2 / α) * (2 * Real.pi * ‖ζ‖) * δ_mag := by dsimp only [B_1]; ring

lemma contDiff_curl3D {m : ℕ} {B : R3 → R3}
    (hB : ∀ k : Fin 3, ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) (fun z => B z k)) (i j : Fin 3) :
    ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => curl3D B z i j) := by
  unfold curl3D
  exact (contDiff_nat_dR3 (m := m) i (hB j)).sub (contDiff_nat_dR3 (m := m) j (hB i))

lemma curl3D_eq_zero_of_outside {R_0 : ℝ} {B : R3 → R3}
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → B z = 0) {z : R3} (hz : R_0 < ‖z‖) :
    curl3D B z = 0 := by
  have hBs : ∀ (k : Fin 3) (w : R3), R_0 < ‖w‖ → B w k = 0 := fun k w hw => by simp [hsupp w hw]
  ext i j
  change curl3D B z i j = 0
  unfold curl3D
  rw [dR3_eq_zero_of_outside (hBs j) i hz, dR3_eq_zero_of_outside (hBs i) j hz, sub_self]

lemma curl3D_sub {A₁ A₂ : R3 → R3}
    (hA₁ : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A₁ z k))
    (hA₂ : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A₂ z k)) (z : R3) (i j : Fin 3) :
    curl3D (fun y => A₁ y - A₂ y) z i j = curl3D A₁ z i j - curl3D A₂ z i j := by
  unfold curl3D
  have h1 : (fun y => (A₁ y - A₂ y) j) = fun y => A₁ y j - A₂ y j := rfl
  have h2 : (fun y => (A₁ y - A₂ y) i) = fun y => A₁ y i - A₂ y i := rfl
  rw [h1, h2,
    dR3_sub_apply ((hA₁ j).differentiable one_ne_zero)
      ((hA₂ j).differentiable one_ne_zero) i z,
    dR3_sub_apply ((hA₁ i).differentiable one_ne_zero)
      ((hA₂ i).differentiable one_ne_zero) j z]
  ring

/-- **Two-Scale 1-Form Magnetic Curl (`curl3D`) Direction-Cap `L²` Stability Bound:** -/
theorem disjoint_patch_curl3D_two_scale_3D
    {R_0 η_dir M_F0 M_F1 δ_mag R' : ℝ}
    (hR0_pos : 0 < R_0) (hη_dir_pos : 0 < η_dir) (hδ_nn : 0 ≤ δ_mag)
    (hMF0_nn : 0 ≤ M_F0) (_hMF1_nn : 0 ≤ M_F1) (hR'_pos : 0 < R')
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {A₁ A₂ : R3 → R3}
    (hA₁_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₁ z k))
    (hA₂_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₂ z k))
    (hsupp₁ : ∀ z : R3, R_0 < ‖z‖ → A₁ z = 0)
    (hsupp₂ : ∀ z : R3, R_0 < ‖z‖ → A₂ z = 0)
    (hF₁_bd : ∀ (z : R3) (i j : Fin 3), |curl3D A₁ z i j| ≤ M_F0)
    (hF₂_bd : ∀ (z : R3) (i j : Fin 3), |curl3D A₂ z i j| ≤ M_F0)
    (hF₁_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D A₁ y i j) z| ≤ M_F1)
    (hF₂_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D A₂ y i j) z| ≤ M_F1)
    (hcap_mag : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform1 (fun z => A₁ z - A₂ z) x θ‖ ≤ δ_mag) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let N := Nat.ceil (32 / α)
    let L := 3 * R_0
    let η_F := (80 * R_0 ^ 2 / α) * R' * δ_mag
    let ε_R' := η_F ^ ((1 / (2 : ℝ)) ^ N) *
      ((2 * M_F0 + 1) * L ^ 3 * Real.exp (L * R')) ^ (1 - (1 / (2 : ℝ)) ^ N)
    ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2 ≤
      9 * ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_F1 ^ 2) / R' ^ 2) := by
  intro α N L η_F ε_R'
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le : α ≤ 1 / 2 := min_le_left _ _
  have hηF_nn : 0 ≤ η_F := by dsimp only [η_F]; positivity
  let Bd : R3 → R3 := fun z => A₁ z - A₂ z
  have hBd_cd2 : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => Bd z k) := fun k =>
    (hA₁_cd k).sub (hA₂_cd k)
  have hBd_cd1 : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => Bd z k) := fun k =>
    (hBd_cd2 k).of_le (by norm_num)
  have hBd_supp : ∀ z : R3, R_0 < ‖z‖ → Bd z = 0 := fun z hz => by
    simp [Bd, hsupp₁ z hz, hsupp₂ z hz]
  have hcurl_sub : ∀ (z : R3) (i j : Fin 3),
      curl3D Bd z i j = curl3D A₁ z i j - curl3D A₂ z i j :=
    curl3D_sub (fun k => (hA₁_cd k).of_le (by norm_num))
      (fun k => (hA₂_cd k).of_le (by norm_num))
  obtain ⟨e_perp, he_norm, he_orth⟩ := exists_unit_orth_vec_3D hθ₀
  set M_g : ℝ := 2 * M_F0 + 1
  have hMg_nn : 0 ≤ M_g := by dsimp only [M_g]; linarith
  have hcomp : ∀ i j : Fin 3,
      ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2 ≤
        (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_F1 ^ 2) / R' ^ 2 := fun i j => by
    let g : R3 → ℂ := fun z => ((curl3D Bd z i j : ℝ) : ℂ)
    have hF_c1 : ContDiff ℝ ((1 : ℕ) : ℕ∞) (fun z => curl3D Bd z i j) :=
      contDiff_curl3D (m := 1) (fun k => (hBd_cd2 k : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)) i j
    have hg_cd : ContDiff ℝ 1 g := Complex.ofRealCLM.contDiff.comp hF_c1
    have hg_box_supp : ∀ x : R3, x ∉ boxSetND e3 L → g x = 0 := fun x hx => by
      simp [g, curl3D_eq_zero_of_outside hBd_supp (norm_gt_of_notMem_three_box_3D hR0_pos hx)]
    have hg_bd : ∀ x ∈ boxSetND e3 L, ‖g x‖ ≤ M_g := fun x _ => by
      dsimp only [g]
      rw [Complex.norm_real, Real.norm_eq_abs, hcurl_sub x i j]
      have htri := abs_sub (curl3D A₁ x i j) (curl3D A₂ x i j)
      have h1 := hF₁_bd x i j
      have h2 := hF₂_bd x i j
      dsimp only [M_g]; linarith
    set M_exp : ℝ := M_g * L ^ 3 * Real.exp (L * R')
    set δ_belt : ℝ := min η_F M_exp
    have hδb_nn : 0 ≤ δ_belt := le_min hηF_nn (by dsimp only [M_exp]; positivity)
    have hδb_le : δ_belt ≤ M_exp := min_le_right _ _
    have hball : ∀ ξ ∈ Metric.closedBall (R' • e_perp) ((α / 2) * R'),
        ‖boxFourier3D L g ξ‖ ≤ δ_belt := fun ξ hξ => by
      refine le_min ?_ ?_
      · obtain ⟨hξ_ne, hξ_belt⟩ :=
          equatorial_ball_subset_belt_3D hR'_pos hα_pos hα_le hθ₀ he_norm he_orth hξ
        rw [boxFourier3D_eq_fourier_rescaled hg_box_supp ξ]
        set c_pi : ℝ := -(2 * Real.pi)⁻¹
        have hc_abs : |c_pi| = (2 * Real.pi)⁻¹ := by
          dsimp only [c_pi]; rw [abs_neg, abs_of_pos (by positivity)]
        have hc_ne : c_pi ≠ 0 :=
          neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
        have hζ_ne : c_pi • ξ ≠ 0 := smul_ne_zero hc_ne hξ_ne
        have hζ_belt : |⟪c_pi • ξ, θ₀⟫| ≤ α * ‖c_pi • ξ‖ := by
          rw [real_inner_smul_left, abs_mul, norm_smul, Real.norm_eq_abs, hc_abs]
          calc (2 * Real.pi)⁻¹ * |⟪ξ, θ₀⟫|
              ≤ (2 * Real.pi)⁻¹ * (α * ‖ξ‖) :=
                mul_le_mul_of_nonneg_left hξ_belt (by positivity)
            _ = α * ((2 * Real.pi)⁻¹ * ‖ξ‖) := by ring
        have hbelt_bd := equatorial_belt_curl3D_fourier_bound_3D hR0_pos hη_dir_pos hδ_nn
          hθ₀ hBd_cd1 hBd_supp hcap_mag hζ_ne hζ_belt i j
        have h2pi_norm : 2 * Real.pi * ‖c_pi • ξ‖ = ‖ξ‖ := by
          rw [norm_smul, Real.norm_eq_abs, hc_abs, ← mul_assoc,
            mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_mul]
        have hξ_le_2R : ‖ξ‖ ≤ 2 * R' := by
          have hd : ‖ξ - R' • e_perp‖ ≤ (α / 2) * R' := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hξ
          have hc_norm : ‖R' • e_perp‖ = R' := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR'_pos, he_norm, mul_one]
          have htri := norm_le_norm_add_norm_sub' ξ (R' • e_perp)
          rw [hc_norm] at htri
          nlinarith only [htri, hd, hα_le, hR'_pos]
        rw [h2pi_norm] at hbelt_bd
        calc ‖𝓕 g (c_pi • ξ)‖
            ≤ (40 * R_0 ^ 2 / α) * ‖ξ‖ * δ_mag := hbelt_bd
          _ ≤ (40 * R_0 ^ 2 / α) * (2 * R') * δ_mag :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hξ_le_2R (by positivity)) hδ_nn
          _ = η_F := by dsimp only [η_F]; ring
      · calc ‖boxFourier3D L g ξ‖
            ≤ M_g * L ^ 3 := norm_boxFourier3D_le_vol hL_pos hMg_nn hg_cd.continuous hg_bd ξ
          _ ≤ M_g * L ^ 3 * Real.exp (L * R') :=
              le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
    have hprop := equatorial_hadamard_boxFourier_propagation_3D hL_pos hMg_nn hR'_pos
      hα_pos hα_le hδb_nn hδb_le he_norm hg_cd.continuous hg_bd hball
    have hεR_nn : 0 ≤ ε_R' := by dsimp only [ε_R']; positivity
    have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R' → ‖boxFourier3D L g ξ‖ ≤ ε_R' := fun ξ hξ => by
      have h1 := hprop ξ hξ
      have hrpow : δ_belt ^ ((1 / (2 : ℝ)) ^ N) ≤ η_F ^ ((1 / (2 : ℝ)) ^ N) :=
        Real.rpow_le_rpow hδb_nn (min_le_left _ _) (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right hrpow (by positivity))
    have hplan := plancherel_box_fourier_split_3D hL_pos hR'_pos hεR_nn hg_cd hg_box_supp hlow
    have hint_eq : (∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2) =
        ∫ x in boxSetND e3 L, ‖g x‖ ^ 2 := by
      have hpt : ∀ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2 = ‖g z‖ ^ 2 := fun z => by
        dsimp only [g]
        rw [hcurl_sub z i j, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hpt]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hg_box_supp x hx, norm_zero, zero_pow two_ne_zero]).symm
    have htail : ∑ k : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2 ≤
        12 * L ^ 3 * M_F1 ^ 2 := by
      have hvol : (volume (boxSetND e3 L)).toReal = L ^ 3 := by
        have hmp := measurePreserving_boxCoordEquiv e3
        have hpre : volume (boxSetND e3 L) = volume (boxCube 3 L) := by
          rw [← preimage_boxCoordEquiv_boxSetND e3 L]
          exact (hmp.measure_preimage (measurableSet_boxSetND e3 L).nullMeasurableSet).symm
        rw [hpre, volume_boxCube 3 hL_pos.le, ENNReal.toReal_ofReal (by positivity)]
      have hper_k : ∀ k : Fin 3,
          ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2 ≤ 4 * L ^ 3 * M_F1 ^ 2 := fun k => by
        have hdj_c : Continuous (fun x : R3 => ‖dirDeriv e3 k g x‖ ^ 2) :=
          (((ContinuousLinearMap.apply ℝ ℂ (e3 k)).continuous.comp
            (hg_cd.continuous_fderiv one_ne_zero)).norm).pow 2
        have hconst : ∫ _x in boxSetND e3 L, (4 * M_F1 ^ 2) = 4 * L ^ 3 * M_F1 ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol]; ring
        rw [← hconst]
        refine setIntegral_mono_on (integrableOn_boxSet3DR_3D L hdj_c)
          (integrableOn_boxSet3DR_3D L continuous_const) (measurableSet_boxSetND e3 L) fun x _ => ?_
        have hF1_c1 := contDiff_curl3D (m := 1)
          (fun r => (hA₁_cd r : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)) i j
        have hF2_c1 := contDiff_curl3D (m := 1)
          (fun r => (hA₂_cd r : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)) i j
        have hd_eq : dirDeriv e3 k g x =
            ((dR3 k (fun y => curl3D A₁ y i j) x -
              dR3 k (fun y => curl3D A₂ y i j) x : ℝ) : ℂ) := by
          have h1 := dirDeriv_ofReal_eq_dR3 (hF_c1.differentiable one_ne_zero) k x
          have hfun_sub : (fun y => curl3D Bd y i j) =
              fun y => curl3D A₁ y i j - curl3D A₂ y i j :=
            funext fun y => hcurl_sub y i j
          dsimp only [g]
          rw [h1, hfun_sub, dR3_sub_apply (hF1_c1.differentiable one_ne_zero)
            (hF2_c1.differentiable one_ne_zero) k x]
        rw [hd_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have habs : |dR3 k (fun y => curl3D A₁ y i j) x -
            dR3 k (fun y => curl3D A₂ y i j) x| ≤ 2 * M_F1 := by
          calc _ ≤ |dR3 k (fun y => curl3D A₁ y i j) x| +
                |dR3 k (fun y => curl3D A₂ y i j) x| := abs_sub _ _
            _ ≤ M_F1 + M_F1 := add_le_add (hF₁_d x i j k) (hF₂_d x i j k)
            _ = 2 * M_F1 := by ring
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs] at hsq
        linarith [show (2 * M_F1) ^ 2 = 4 * M_F1 ^ 2 by ring]
      calc ∑ k : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2
          ≤ ∑ _k : Fin 3, (4 * L ^ 3 * M_F1 ^ 2) := Finset.sum_le_sum fun k _ => hper_k k
        _ = 12 * L ^ 3 * M_F1 ^ 2 := by simp; ring
    rw [hint_eq]
    calc ∫ x in boxSetND e3 L, ‖g x‖ ^ 2
        ≤ (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 +
            (1 / R' ^ 2) * ∑ k : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2 := hplan
      _ ≤ (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (1 / R' ^ 2) * (12 * L ^ 3 * M_F1 ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (by positivity))
      _ = (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_F1 ^ 2) / R' ^ 2 := by ring
  calc ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2
      ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
          ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_F1 ^ 2) / R' ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcomp i j
    _ = 9 * ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_F1 ^ 2) / R' ^ 2) := by
        simp; ring

/-- **Headline Simultaneous Disjoint-Patch (`Γ_- ∩ Γ_+ = ∅`) Randers / Magnetic-Riemannian
`U(1) × Diff` Gauge-Invariant Quantitative Logarithmic `L²(ℝ³)` Stability Theorem:**
From true nonlinear Randers / Mañé boundary distance discrepancy `≤ δ` measured ONLY between the
two strictly disjoint antipodal caps `Γ_-` and `Γ_+` (`(p, q) ∈ Γ_- × Γ_+` and
`(q, p) ∈ Γ_+ × Γ_-`), **both** the gauge-invariant metric Saint-Venant curvature
`saintVenantSol3D h₁ - saintVenantSol3D h₂` **and** the gauge-invariant magnetic field
`curl3D A₁ - curl3D A₂` obey closed-form `O((log(1/η))^{-2})` `L²(ℝ³)` stability! -/
theorem randers_disjoint_patch_simultaneous_log_stability_3D
    {R_0 R_Ω η_dir η_cap ε L_grad L_A M_SV0 M_SV1 M_F0 M_F1 δ : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hLA_nn : 0 ≤ L_A)
    (hMw_le : (R_Ω * (L_grad + 2 * L_A) + 1) * ε ≤ 1 / 2)
    (hMSV0_nn : 0 ≤ M_SV0) (_hMSV1_nn : 0 ≤ M_SV1)
    (hMF0_nn : 0 ≤ M_F0) (hMF1_nn : 0 ≤ M_F1)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3} {A₁ A₂ : R3 → R3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp_h₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0) (hsupp_h₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 → |fderiv ℝ (rayDirQuad θ h₁) z w| ≤ (L_grad * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 → |fderiv ℝ (rayDirQuad θ h₂) z w| ≤ (L_grad * ε) * ‖w‖)
    (hSV₁_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₁ z i j| ≤ M_SV0)
    (hSV₂_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₂ z i j| ≤ M_SV0)
    (hSV₁_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₁ y i j) z| ≤ M_SV1)
    (hSV₂_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₂ y i j) z| ≤ M_SV1)
    (hA₁_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₁ z k))
    (hA₂_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₂ z k))
    (hsupp_A₁ : ∀ z : R3, R_0 < ‖z‖ → A₁ z = 0) (hsupp_A₂ : ∀ z : R3, R_0 < ‖z‖ → A₂ z = 0)
    (hA₁_bd : ∀ z : R3, ‖A₁ z‖ ≤ ε) (hA₂_bd : ∀ z : R3, ‖A₂ z‖ ≤ ε)
    (hA₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₁ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hA₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₂ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hF₁_bd : ∀ (z : R3) (i j : Fin 3), |curl3D A₁ z i j| ≤ M_F0)
    (hF₂_bd : ∀ (z : R3) (i j : Fin 3), |curl3D A₂ z i j| ≤ M_F0)
    (hF₁_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D A₁ y i j) z| ≤ M_F1)
    (hF₂_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D A₂ y i j) z| ≤ M_F1)
    (hfwd_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ p q -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ p q| ≤ δ)
    (hrev_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ q p -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ q p| ≤ δ)
    (hη_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 24 * R_Ω * (5 + 9 * (R_Ω * (L_grad + 2 * L_A) + 1) ^ 2) * ε ^ 2))
    (hη_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 24 * R_Ω * (5 + 9 * (R_Ω * (L_grad + 2 * L_A) + 1) ^ 2) * ε ^ 2) < 1) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let N := Nat.ceil (32 / α)
    let θ_α := (1 / (2 : ℝ)) ^ N
    let L := 3 * R_0
    let C_cal := 5 + 9 * (R_Ω * (L_grad + 2 * L_A) + 1) ^ 2
    let η_eff := (2048 * R_0 ^ 2 / α ^ 2) * (2 * δ + 24 * R_Ω * C_cal * ε ^ 2)
    let A_SV := (1 + (2 * M_SV0 + 1) * L ^ 3) * (1 + (θ_α / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_SV ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13) +
      (192 * L ^ 5 * M_SV1 ^ 2) / θ_α ^ 2)
    let A_F := (1 + (2 * M_F0 + 1) * L ^ 3) * (1 + (θ_α / (4 * L)))
    let C_F := 9 * (((A_F ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (14 / (3 * θ_α)) ^ 7) +
      (192 * L ^ 5 * M_F1 ^ 2) / θ_α ^ 2)
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    (∑ i : Fin 3, ∑ j : Fin 3,
        ∫ z : R3, (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j) ^ 2 ≤
      C_SV / (Real.log (1 / η_eff)) ^ 2) ∧
    (∑ i : Fin 3, ∑ j : Fin 3,
        ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2 ≤
      C_F / (Real.log (1 / η_eff)) ^ 2) := by
  intro α N θ_α L C_cal η_eff A_SV C_SV A_F C_F
  have hR_pos : 0 < R_Ω := by linarith
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le : α ≤ 1 / 2 := min_le_left _ _
  have hθ_pos : 0 < θ_α := by dsimp only [θ_α]; positivity
  have hθ_le1 : θ_α ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨hdisj, hcap_ray2, hcap_ray1⟩ := disjoint_patch_randers_parity_separation_3D
    hR0_pos hR0_core hcap_ap hcap_le hδ_nn hε_nn hε_le hLg_nn hLA_nn hMw_le hθ₀
    (fun i j => (hh₁_cd i j).of_le (by norm_num))
    (fun i j => (hh₂_cd i j).of_le (by norm_num))
    hh₁_symm hh₂_symm hsupp_h₁ hsupp_h₂ hh₁_op hh₂_op hQ₁_lip hQ₂_lip
    (fun k => (hA₁_cd k).of_le (by norm_num))
    (fun k => (hA₂_cd k).of_le (by norm_num))
    hsupp_A₁ hsupp_A₂ hA₁_bd hA₂_bd hA₁_lip hA₂_lip hfwd_data hrev_data
  set s : ℝ := Real.log (1 / η_eff)
  have hs_pos : 0 < s := Real.log_pos (one_lt_one_div hη_pos hη_lt1)
  set R' : ℝ := (θ_α / (4 * L)) * s
  have hR'_pos : 0 < R' := by dsimp only [R']; positivity
  have hLR' : L * R' = (θ_α / 4) * s := by dsimp only [R']; field_simp [hL_pos.ne']
  have hη_eq : η_eff = Real.exp (-s) := by
    dsimp only [s]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hη_pos]
  set δ_even : ℝ := 2 * δ + 24 * R_Ω * C_cal * ε ^ 2
  set δ_odd : ℝ := δ + 12 * R_Ω * C_cal * ε ^ 2
  have hδeven_nn : 0 ≤ δ_even := by dsimp only [δ_even, C_cal]; positivity
  have hδodd_nn : 0 ≤ δ_odd := by dsimp only [δ_odd, C_cal]; positivity
  refine ⟨hdisj, ?_, ?_⟩
  · -- Part 1: Saint-Venant metric curvature log-stability at bandwidth R'
    -- Re-run the 2-scale Saint-Venant bound directly from hcap_ray2:
    let hd : AnisoMatR 3 := fun z => h₁ z - h₂ z
    have hhd_cd5 : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => hd z i j) := fun i j =>
      (hh₁_cd i j).sub (hh₂_cd i j)
    have hhd_cd4 : ∀ i j : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun z => hd z i j) := fun i j =>
      (hhd_cd5 i j).of_le (by norm_num)
    have hhd_symm : ∀ z : R3, (hd z).IsSymm := fun z => by
      ext r s2
      have h1 : h₁ z s2 r = h₁ z r s2 := congrFun (congrFun (hh₁_symm z).eq r) s2
      have h2 : h₂ z s2 r = h₂ z r s2 := congrFun (congrFun (hh₂_symm z).eq r) s2
      change h₁ z s2 r - h₂ z s2 r = h₁ z r s2 - h₂ z r s2; rw [h1, h2]
    have hhd_supp : ∀ z : R3, R_0 < ‖z‖ → hd z = 0 := fun z hz => by
      simp [hd, hsupp_h₁ z hz, hsupp_h₂ z hz]
    have hSV_sub : ∀ z : R3, saintVenantSol3D hd z =
        saintVenantSol3D h₁ z - saintVenantSol3D h₂ z :=
      saintVenantSol3D_sub
        (fun i j => (hh₁_cd i j).of_le (by norm_num))
        (fun i j => (hh₂_cd i j).of_le (by norm_num))
    obtain ⟨e_perp, he_norm, he_orth⟩ := exists_unit_orth_vec_3D hθ₀
    set M_g : ℝ := 2 * M_SV0 + 1
    have hMg_nn : 0 ≤ M_g := by dsimp only [M_g]; linarith
    set η_SV : ℝ := R' ^ 4 * η_eff
    set ε_R' : ℝ := η_SV ^ θ_α * (M_g * L ^ 3 * Real.exp (L * R')) ^ (1 - θ_α)
    have hcomp : ∀ i j : Fin 3,
        ∫ z : R3, (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j) ^ 2 ≤
          (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2 := fun i j => by
      let g : R3 → ℂ := fun z => ((saintVenantSol3D hd z i j : ℝ) : ℂ)
      have hSV_c1 := contDiff_saintVenantSol3D (m := 1)
        (fun r s2 => (hhd_cd5 r s2 : ContDiff ℝ ((1 + 4 : ℕ) : ℕ∞) _)) i j
      have hg_cd : ContDiff ℝ 1 g := Complex.ofRealCLM.contDiff.comp hSV_c1
      have hg_box_supp : ∀ x : R3, x ∉ boxSetND e3 L → g x = 0 := fun x hx => by
        simp [g, saintVenantSol3D_eq_zero_of_outside hhd_supp
          (norm_gt_of_notMem_three_box_3D hR0_pos hx)]
      have hg_bd : ∀ x ∈ boxSetND e3 L, ‖g x‖ ≤ M_g := fun x _ => by
        dsimp only [g]
        rw [Complex.norm_real, Real.norm_eq_abs, hSV_sub x]
        change |saintVenantSol3D h₁ x i j - saintVenantSol3D h₂ x i j| ≤ M_g
        linarith [abs_sub (saintVenantSol3D h₁ x i j) (saintVenantSol3D h₂ x i j),
          hSV₁_bd x i j, hSV₂_bd x i j]
      set M_exp : ℝ := M_g * L ^ 3 * Real.exp (L * R')
      set δ_belt : ℝ := min η_SV M_exp
      have hδb_nn : 0 ≤ δ_belt := le_min (by dsimp only [η_SV]; positivity)
        (by dsimp only [M_exp]; positivity)
      have hball : ∀ ξ ∈ Metric.closedBall (R' • e_perp) ((α / 2) * R'),
          ‖boxFourier3D L g ξ‖ ≤ δ_belt := fun ξ hξ => by
        refine le_min ?_ ?_
        · obtain ⟨hξ_ne, hξ_belt⟩ :=
            equatorial_ball_subset_belt_3D hR'_pos hα_pos hα_le hθ₀ he_norm he_orth hξ
          rw [boxFourier3D_eq_fourier_rescaled hg_box_supp ξ]
          set c_pi : ℝ := -(2 * Real.pi)⁻¹
          have hc_abs : |c_pi| = (2 * Real.pi)⁻¹ := by
            dsimp only [c_pi]; rw [abs_neg, abs_of_pos (by positivity)]
          have hc_ne : c_pi ≠ 0 :=
            neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
          have hζ_belt : |⟪c_pi • ξ, θ₀⟫| ≤ α * ‖c_pi • ξ‖ := by
            rw [real_inner_smul_left, abs_mul, norm_smul, Real.norm_eq_abs, hc_abs]
            calc (2 * Real.pi)⁻¹ * |⟪ξ, θ₀⟫|
                ≤ (2 * Real.pi)⁻¹ * (α * ‖ξ‖) :=
                  mul_le_mul_of_nonneg_left hξ_belt (by positivity)
              _ = α * ((2 * Real.pi)⁻¹ * ‖ξ‖) := by ring
          have hbelt_bd := ungauged_equatorial_belt_saintVenant_bound_3D hR0_pos hη_dir_pos
            hδeven_nn hθ₀ hhd_cd4 hhd_symm hhd_supp hcap_ray2
            (smul_ne_zero hc_ne hξ_ne) hζ_belt i j
          have h2pi_norm : 2 * Real.pi * ‖c_pi • ξ‖ = ‖ξ‖ := by
            rw [norm_smul, Real.norm_eq_abs, hc_abs, ← mul_assoc,
              mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_mul]
          have hξ_le_2R : ‖ξ‖ ≤ 2 * R' := by
            have hd' : ‖ξ - R' • e_perp‖ ≤ (α / 2) * R' := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hξ
            have hc_norm : ‖R' • e_perp‖ = R' := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR'_pos, he_norm, mul_one]
            have htri := norm_le_norm_add_norm_sub' ξ (R' • e_perp)
            rw [hc_norm] at htri
            nlinarith only [htri, hd', hα_le, hR'_pos]
          have hξ4 : ‖ξ‖ ^ 4 ≤ 16 * R' ^ 4 := by
            calc ‖ξ‖ ^ 4 ≤ (2 * R') ^ 4 := pow_le_pow_left₀ (norm_nonneg ξ) hξ_le_2R 4
              _ = 16 * R' ^ 4 := by ring
          rw [h2pi_norm] at hbelt_bd
          calc ‖𝓕 g (c_pi • ξ)‖
              ≤ (128 * R_0 ^ 2 / α ^ 2) * ‖ξ‖ ^ 4 * δ_even := hbelt_bd
            _ ≤ (128 * R_0 ^ 2 / α ^ 2) * (16 * R' ^ 4) * δ_even :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hξ4 (by positivity)) hδeven_nn
            _ = η_SV := by dsimp only [η_SV, η_eff, δ_even]; ring
        · calc ‖boxFourier3D L g ξ‖
              ≤ M_g * L ^ 3 := norm_boxFourier3D_le_vol hL_pos hMg_nn hg_cd.continuous hg_bd ξ
            _ ≤ M_exp := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
      have hprop := equatorial_hadamard_boxFourier_propagation_3D hL_pos hMg_nn hR'_pos
        hα_pos hα_le hδb_nn (min_le_right _ _) he_norm hg_cd.continuous hg_bd hball
      have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R' → ‖boxFourier3D L g ξ‖ ≤ ε_R' := fun ξ hξ => by
        have h1 := hprop ξ hξ
        have hrpow : δ_belt ^ θ_α ≤ η_SV ^ θ_α :=
          Real.rpow_le_rpow hδb_nn (min_le_left _ _) hθ_pos.le
        exact h1.trans (mul_le_mul_of_nonneg_right hrpow (by positivity))
      have hplan := plancherel_box_fourier_split_3D hL_pos hR'_pos
        (by dsimp only [ε_R', η_SV]; positivity) hg_cd hg_box_supp hlow
      have hint_eq : (∫ z : R3, (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j) ^ 2) =
          ∫ x in boxSetND e3 L, ‖g x‖ ^ 2 := by
        have hpt : ∀ z : R3,
            (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j) ^ 2 = ‖g z‖ ^ 2 := fun z => by
          dsimp only [g]; rw [hSV_sub z]
          change (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j) ^ 2 =
            ‖((saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j : ℝ) : ℂ)‖ ^ 2
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simp_rw [hpt]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hg_box_supp x hx, norm_zero, zero_pow two_ne_zero]).symm
      have htail : ∑ k : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2 ≤
          12 * L ^ 3 * M_SV1 ^ 2 := by
        have hvol : (volume (boxSetND e3 L)).toReal = L ^ 3 := by
          have hmp := measurePreserving_boxCoordEquiv e3
          have hpre : volume (boxSetND e3 L) = volume (boxCube 3 L) := by
            rw [← preimage_boxCoordEquiv_boxSetND e3 L]
            exact (hmp.measure_preimage (measurableSet_boxSetND e3 L).nullMeasurableSet).symm
          rw [hpre, volume_boxCube 3 hL_pos.le, ENNReal.toReal_ofReal (by positivity)]
        have hper_k : ∀ k : Fin 3,
            ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2 ≤ 4 * L ^ 3 * M_SV1 ^ 2 := fun k => by
          have hdj_c : Continuous (fun x : R3 => ‖dirDeriv e3 k g x‖ ^ 2) :=
            (((ContinuousLinearMap.apply ℝ ℂ (e3 k)).continuous.comp
              (hg_cd.continuous_fderiv one_ne_zero)).norm).pow 2
          have hconst : ∫ _x in boxSetND e3 L, (4 * M_SV1 ^ 2) = 4 * L ^ 3 * M_SV1 ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol]; ring
          rw [← hconst]
          refine setIntegral_mono_on (integrableOn_boxSet3DR_3D L hdj_c)
            (integrableOn_boxSet3DR_3D L continuous_const)
            (measurableSet_boxSetND e3 L) fun x _ => ?_
          have hSV1_c1 := contDiff_saintVenantSol3D (m := 1)
            (fun r s2 => (hh₁_cd r s2 : ContDiff ℝ ((1 + 4 : ℕ) : ℕ∞) _)) i j
          have hSV2_c1 := contDiff_saintVenantSol3D (m := 1)
            (fun r s2 => (hh₂_cd r s2 : ContDiff ℝ ((1 + 4 : ℕ) : ℕ∞) _)) i j
          have hd_eq : dirDeriv e3 k g x =
              ((dR3 k (fun y => saintVenantSol3D h₁ y i j) x -
                dR3 k (fun y => saintVenantSol3D h₂ y i j) x : ℝ) : ℂ) := by
            have h1 := dirDeriv_ofReal_eq_dR3 (hSV_c1.differentiable one_ne_zero) k x
            have hfun_sub : (fun y => saintVenantSol3D hd y i j) =
                fun y => saintVenantSol3D h₁ y i j - saintVenantSol3D h₂ y i j :=
              funext fun y => by rw [hSV_sub y]; rfl
            dsimp only [g]
            rw [h1, hfun_sub, dR3_sub_apply (hSV1_c1.differentiable one_ne_zero)
              (hSV2_c1.differentiable one_ne_zero) k x]
          rw [hd_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have habs : |dR3 k (fun y => saintVenantSol3D h₁ y i j) x -
              dR3 k (fun y => saintVenantSol3D h₂ y i j) x| ≤ 2 * M_SV1 :=
            (abs_sub _ _).trans
              ((add_le_add (hSV₁_d x i j k) (hSV₂_d x i j k)).trans_eq (by ring))
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rw [sq_abs] at hsq
          linarith [show (2 * M_SV1) ^ 2 = 4 * M_SV1 ^ 2 by ring]
        calc ∑ k : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2
            ≤ ∑ _k : Fin 3, (4 * L ^ 3 * M_SV1 ^ 2) := Finset.sum_le_sum fun k _ => hper_k k
          _ = 12 * L ^ 3 * M_SV1 ^ 2 := by simp; ring
      rw [hint_eq]
      calc ∫ x in boxSetND e3 L, ‖g x‖ ^ 2
          ≤ (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 +
              (1 / R' ^ 2) * ∑ k : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2 := hplan
        _ ≤ (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (1 / R' ^ 2) * (12 * L ^ 3 * M_SV1 ^ 2) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (by positivity))
        _ = (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2 := by ring
    have htwo : ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ z : R3, (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j) ^ 2 ≤
        9 * ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2) := by
      calc _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
            ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcomp i j
        _ = _ := by simp; ring
    have hR4_rpow : (R' ^ 4) ^ θ_α ≤ (1 + (θ_α / (4 * L)) ^ 4) * (1 + s ^ 4) := by
      have h1 : (R' ^ 4) ^ θ_α ≤ (1 + R' ^ 4) ^ θ_α :=
        Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left zero_le_one) hθ_pos.le
      have h2 : (1 + R' ^ 4) ^ θ_α ≤ 1 + R' ^ 4 := by
        simpa using Real.rpow_le_rpow_of_exponent_le
          (by linarith [show (0 : ℝ) < R' ^ 4 by positivity]) hθ_le1
      have h3 : 1 + R' ^ 4 ≤ (1 + (θ_α / (4 * L)) ^ 4) * (1 + s ^ 4) := by
        dsimp only [R']; rw [mul_pow]
        nlinarith only [show 0 ≤ (θ_α / (4 * L)) ^ 4 by positivity,
          show 0 ≤ s ^ 4 by positivity]
      exact (h1.trans h2).trans h3
    have hMgL_rpow : (M_g * L ^ 3) ^ (1 - θ_α) ≤ 1 + M_g * L ^ 3 := by
      have hMg_nn : 0 ≤ M_g * L ^ 3 := by dsimp only [M_g]; positivity
      have h1 : (M_g * L ^ 3) ^ (1 - θ_α) ≤ (1 + M_g * L ^ 3) ^ (1 - θ_α) :=
        Real.rpow_le_rpow hMg_nn (le_add_of_nonneg_left zero_le_one) (by linarith [hθ_le1])
      have h2 : (1 + M_g * L ^ 3) ^ (1 - θ_α) ≤ 1 + M_g * L ^ 3 := by
        calc (1 + M_g * L ^ 3) ^ (1 - θ_α)
            ≤ (1 + M_g * L ^ 3) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [hMg_nn]) (by linarith [hθ_pos])
          _ = 1 + M_g * L ^ 3 := Real.rpow_one _
      exact h1.trans h2
    have hexp_rpow : (Real.exp (L * R')) ^ (1 - θ_α) ≤ Real.exp ((θ_α / 4) * s) := by
      calc (Real.exp (L * R')) ^ (1 - θ_α)
          ≤ (Real.exp (L * R')) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (by positivity)) (by linarith)
        _ = Real.exp ((θ_α / 4) * s) := by rw [Real.rpow_one, hLR']
    have hε_le : ε_R' ≤ A_SV * (1 + s ^ 4) * Real.exp (-(3 * θ_α / 4) * s) := by
      dsimp only [ε_R', η_SV]
      rw [Real.mul_rpow (by positivity) hη_pos.le,
        Real.mul_rpow (by positivity) (Real.exp_pos _).le]
      have hη_pow : η_eff ^ θ_α = Real.exp (-θ_α * s) := by
        rw [hη_eq, ← Real.exp_mul]; congr 1; ring
      rw [hη_pow]
      calc ((R' ^ 4) ^ θ_α * Real.exp (-θ_α * s)) *
              ((M_g * L ^ 3) ^ (1 - θ_α) * (Real.exp (L * R')) ^ (1 - θ_α))
          ≤ (((1 + (θ_α / (4 * L)) ^ 4) * (1 + s ^ 4)) * Real.exp (-θ_α * s)) *
              ((1 + M_g * L ^ 3) * Real.exp ((θ_α / 4) * s)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hR4_rpow (Real.exp_pos _).le)
              (mul_le_mul hMgL_rpow hexp_rpow (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = A_SV * (1 + s ^ 4) * (Real.exp (-θ_α * s) * Real.exp ((θ_α / 4) * s)) := by
            dsimp only [A_SV, M_g]; ring
        _ = A_SV * (1 + s ^ 4) * Real.exp (-(3 * θ_α / 4) * s) := by
            rw [← Real.exp_add]; congr 2; ring
    have h1s4_sq : (1 + s ^ 4) ^ 2 ≤ 2 + 2 * s ^ 8 := by nlinarith only [sq_nonneg (1 - s ^ 4)]
    have hε2_le : ε_R' ^ 2 ≤ A_SV ^ 2 * (2 + 2 * s ^ 8) * Real.exp (-(3 * θ_α / 2) * s) := by
      have h1 := pow_le_pow_left₀ (by dsimp only [ε_R', η_SV]; positivity) hε_le 2
      have hexp2 : (Real.exp (-(3 * θ_α / 4) * s)) ^ 2 = Real.exp (-(3 * θ_α / 2) * s) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      calc ε_R' ^ 2 ≤ (A_SV * (1 + s ^ 4) * Real.exp (-(3 * θ_α / 4) * s)) ^ 2 := h1
        _ = A_SV ^ 2 * (1 + s ^ 4) ^ 2 * (Real.exp (-(3 * θ_α / 4) * s)) ^ 2 := by ring
        _ = A_SV ^ 2 * (1 + s ^ 4) ^ 2 * Real.exp (-(3 * θ_α / 2) * s) := by rw [hexp2]
        _ ≤ A_SV ^ 2 * (2 + 2 * s ^ 8) * Real.exp (-(3 * θ_α / 2) * s) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1s4_sq (sq_nonneg A_SV)) (Real.exp_pos _).le
    have hdom3 := pow_mul_exp_neg_le_inv_sq 3 hs_pos (c := 3 * θ_α / 2) (by positivity)
    have hdom11 := pow_mul_exp_neg_le_inv_sq 11 hs_pos (c := 3 * θ_α / 2) (by positivity)
    have h5c : ((3 + 2 : ℕ) : ℝ) / (3 * θ_α / 2) = 10 / (3 * θ_α) := by
      push_cast; field_simp [hθ_pos.ne']; ring
    have h13c : ((11 + 2 : ℕ) : ℝ) / (3 * θ_α / 2) = 26 / (3 * θ_α) := by
      push_cast; field_simp [hθ_pos.ne']; ring
    rw [h5c] at hdom3; rw [h13c] at hdom11
    have hlow_term : (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 ≤
        (((A_SV ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
          (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13)) / s ^ 2 := by
      have hR3 : R' ^ 3 / Real.pi ^ 3 = (θ_α ^ 3 / (64 * L ^ 3 * Real.pi ^ 3)) * s ^ 3 := by
        dsimp only [R']; field_simp [hL_pos.ne', Real.pi_ne_zero]; ring
      calc (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2
          ≤ ((θ_α ^ 3 / (64 * L ^ 3 * Real.pi ^ 3)) * s ^ 3) *
              (A_SV ^ 2 * (2 + 2 * s ^ 8) * Real.exp (-(3 * θ_α / 2) * s)) := by
            rw [hR3]; exact mul_le_mul_of_nonneg_left hε2_le (by positivity)
        _ = ((A_SV ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
              (2 * (s ^ 3 * Real.exp (-(3 * θ_α / 2) * s)) +
                2 * (s ^ 11 * Real.exp (-(3 * θ_α / 2) * s))) := by ring
        _ ≤ ((A_SV ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
              (2 * ((10 / (3 * θ_α)) ^ 5 / s ^ 2) +
                2 * ((26 / (3 * θ_α)) ^ 13 / s ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hdom3 (by norm_num))
                (mul_le_mul_of_nonneg_left hdom11 (by norm_num)))
              (by positivity)
        _ = (((A_SV ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
              (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13)) / s ^ 2 := by ring
    have hhigh_term : (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2 =
        ((192 * L ^ 5 * M_SV1 ^ 2) / θ_α ^ 2) / s ^ 2 := by
      dsimp only [R']; field_simp [hL_pos.ne', hθ_pos.ne', hs_pos.ne']; ring
    calc ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ z : R3, (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j) ^ 2
        ≤ 9 * ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2) := htwo
      _ ≤ 9 * ((((A_SV ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
            (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13)) / s ^ 2 +
            ((192 * L ^ 5 * M_SV1 ^ 2) / θ_α ^ 2) / s ^ 2) := by
          rw [hhigh_term]
          exact mul_le_mul_of_nonneg_left (add_le_add hlow_term le_rfl) (by norm_num)
      _ = C_SV / s ^ 2 := by dsimp only [C_SV]; ring
  · -- Part 2: Magnetic curl (`curl3D`) log-stability at the same bandwidth R'
    have htwo_F := disjoint_patch_curl3D_two_scale_3D hR0_pos hη_dir_pos hδodd_nn
      hMF0_nn hMF1_nn hR'_pos hθ₀ hA₁_cd hA₂_cd hsupp_A₁ hsupp_A₂
      hF₁_bd hF₂_bd hF₁_d hF₂_d hcap_ray1
    dsimp only at htwo_F
    -- Note (80 R_0^2 / α) * R' * δ_odd ≤ R' * η_eff since 1/α ≤ 1/(2 α^2) and 2 δ_odd = δ_even!
    have hηF_le : (80 * R_0 ^ 2 / α) * R' * δ_odd ≤ R' * η_eff := by
      have h2odd : 2 * δ_odd = δ_even := by dsimp only [δ_odd, δ_even]; ring
      have hcoeff : 40 * R_0 ^ 2 / α ≤ 2048 * R_0 ^ 2 / α ^ 2 := by
        rw [div_le_div_iff₀ hα_pos (sq_pos_of_pos hα_pos)]
        calc 40 * R_0 ^ 2 * α ^ 2
            = (R_0 ^ 2 * α) * (40 * α) := by ring
          _ ≤ (R_0 ^ 2 * α) * 2048 :=
              mul_le_mul_of_nonneg_left (by linarith [hα_le]) (by positivity)
          _ = 2048 * R_0 ^ 2 * α := by ring
      calc (80 * R_0 ^ 2 / α) * R' * δ_odd
          = R' * ((40 * R_0 ^ 2 / α) * (2 * δ_odd)) := by ring
        _ = R' * ((40 * R_0 ^ 2 / α) * δ_even) := by rw [h2odd]
        _ ≤ R' * ((2048 * R_0 ^ 2 / α ^ 2) * δ_even) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcoeff hδeven_nn) hR'_pos.le
        _ = R' * η_eff := by dsimp only [η_eff, δ_even]
    set M_gF : ℝ := 2 * M_F0 + 1
    set ε_F : ℝ := (R' * η_eff) ^ θ_α * (M_gF * L ^ 3 * Real.exp (L * R')) ^ (1 - θ_α)
    have htwo_F' : ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2 ≤
        9 * ((R' ^ 3 / Real.pi ^ 3) * ε_F ^ 2 + (12 * L ^ 3 * M_F1 ^ 2) / R' ^ 2) := by
      refine htwo_F.trans ?_
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ (by dsimp only [L]; exact le_rfl))
        (by norm_num)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have hrp : ((80 * R_0 ^ 2 / α) * R' * δ_odd) ^ θ_α ≤ (R' * η_eff) ^ θ_α :=
        Real.rpow_le_rpow (by positivity) hηF_le hθ_pos.le
      have htail_eq : ((2 * M_F0 + 1) * (3 * R_0) ^ 3 * Real.exp (3 * R_0 * R')) ^
          (1 - (1 / (2 : ℝ)) ^ Nat.ceil (32 / min (1 / 2 : ℝ) (η_dir / 4))) =
          (M_gF * L ^ 3 * Real.exp (L * R')) ^ (1 - θ_α) := by
        dsimp only [M_gF, L, θ_α, N, α]
      rw [htail_eq]
      exact mul_le_mul_of_nonneg_right hrp (by positivity)
    have hR1_rpow : R' ^ θ_α ≤ (1 + (θ_α / (4 * L))) * (1 + s) := by
      have h1 : R' ^ θ_α ≤ (1 + R') ^ θ_α :=
        Real.rpow_le_rpow hR'_pos.le (le_add_of_nonneg_left zero_le_one) hθ_pos.le
      have h2 : (1 + R') ^ θ_α ≤ 1 + R' := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hθ_le1
      have h3 : 1 + R' ≤ (1 + (θ_α / (4 * L))) * (1 + s) := by
        dsimp only [R']
        nlinarith only [show 0 ≤ θ_α / (4 * L) by positivity, hs_pos]
      exact (h1.trans h2).trans h3
    have hMgF_rpow : (M_gF * L ^ 3) ^ (1 - θ_α) ≤ 1 + M_gF * L ^ 3 := by
      have hMgF_nn : 0 ≤ M_gF * L ^ 3 := by dsimp only [M_gF]; positivity
      have h1 : (M_gF * L ^ 3) ^ (1 - θ_α) ≤ (1 + M_gF * L ^ 3) ^ (1 - θ_α) :=
        Real.rpow_le_rpow hMgF_nn (le_add_of_nonneg_left zero_le_one) (by linarith [hθ_le1])
      have h2 : (1 + M_gF * L ^ 3) ^ (1 - θ_α) ≤ 1 + M_gF * L ^ 3 := by
        calc (1 + M_gF * L ^ 3) ^ (1 - θ_α)
            ≤ (1 + M_gF * L ^ 3) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [hMgF_nn]) (by linarith [hθ_pos])
          _ = 1 + M_gF * L ^ 3 := Real.rpow_one _
      exact h1.trans h2
    have hexp_rpow : (Real.exp (L * R')) ^ (1 - θ_α) ≤ Real.exp ((θ_α / 4) * s) := by
      calc (Real.exp (L * R')) ^ (1 - θ_α)
          ≤ (Real.exp (L * R')) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (by positivity)) (by linarith)
        _ = Real.exp ((θ_α / 4) * s) := by rw [Real.rpow_one, hLR']
    have hεF_le : ε_F ≤ A_F * (1 + s) * Real.exp (-(3 * θ_α / 4) * s) := by
      dsimp only [ε_F]
      rw [Real.mul_rpow hR'_pos.le hη_pos.le,
        Real.mul_rpow (by dsimp only [M_gF]; positivity) (Real.exp_pos _).le]
      have hη_pow : η_eff ^ θ_α = Real.exp (-θ_α * s) := by
        rw [hη_eq, ← Real.exp_mul]; congr 1; ring
      rw [hη_pow]
      calc (R' ^ θ_α * Real.exp (-θ_α * s)) *
              ((M_gF * L ^ 3) ^ (1 - θ_α) * (Real.exp (L * R')) ^ (1 - θ_α))
          ≤ (((1 + (θ_α / (4 * L))) * (1 + s)) * Real.exp (-θ_α * s)) *
              ((1 + M_gF * L ^ 3) * Real.exp ((θ_α / 4) * s)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hR1_rpow (Real.exp_pos _).le)
              (mul_le_mul hMgF_rpow hexp_rpow (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = A_F * (1 + s) * (Real.exp (-θ_α * s) * Real.exp ((θ_α / 4) * s)) := by
            dsimp only [A_F, M_gF]; ring
        _ = A_F * (1 + s) * Real.exp (-(3 * θ_α / 4) * s) := by
            rw [← Real.exp_add]; congr 2; ring
    have h1s_sq : (1 + s) ^ 2 ≤ 2 + 2 * s ^ 2 := by nlinarith only [sq_nonneg (1 - s)]
    have hεF2_le : ε_F ^ 2 ≤ A_F ^ 2 * (2 + 2 * s ^ 2) * Real.exp (-(3 * θ_α / 2) * s) := by
      have h1 := pow_le_pow_left₀ (by dsimp only [ε_F, M_gF]; positivity) hεF_le 2
      have hexp2 : (Real.exp (-(3 * θ_α / 4) * s)) ^ 2 = Real.exp (-(3 * θ_α / 2) * s) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      calc ε_F ^ 2 ≤ (A_F * (1 + s) * Real.exp (-(3 * θ_α / 4) * s)) ^ 2 := h1
        _ = A_F ^ 2 * (1 + s) ^ 2 * (Real.exp (-(3 * θ_α / 4) * s)) ^ 2 := by ring
        _ = A_F ^ 2 * (1 + s) ^ 2 * Real.exp (-(3 * θ_α / 2) * s) := by rw [hexp2]
        _ ≤ A_F ^ 2 * (2 + 2 * s ^ 2) * Real.exp (-(3 * θ_α / 2) * s) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1s_sq (sq_nonneg A_F)) (Real.exp_pos _).le
    have hdom3 := pow_mul_exp_neg_le_inv_sq 3 hs_pos (c := 3 * θ_α / 2) (by positivity)
    have hdom5 := pow_mul_exp_neg_le_inv_sq 5 hs_pos (c := 3 * θ_α / 2) (by positivity)
    have h5c : ((3 + 2 : ℕ) : ℝ) / (3 * θ_α / 2) = 10 / (3 * θ_α) := by
      push_cast; field_simp [hθ_pos.ne']; ring
    have h7c : ((5 + 2 : ℕ) : ℝ) / (3 * θ_α / 2) = 14 / (3 * θ_α) := by
      push_cast; field_simp [hθ_pos.ne']; ring
    rw [h5c] at hdom3; rw [h7c] at hdom5
    have hlow_F : (R' ^ 3 / Real.pi ^ 3) * ε_F ^ 2 ≤
        (((A_F ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
          (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (14 / (3 * θ_α)) ^ 7)) / s ^ 2 := by
      have hR3 : R' ^ 3 / Real.pi ^ 3 = (θ_α ^ 3 / (64 * L ^ 3 * Real.pi ^ 3)) * s ^ 3 := by
        dsimp only [R']; field_simp [hL_pos.ne', Real.pi_ne_zero]; ring
      calc (R' ^ 3 / Real.pi ^ 3) * ε_F ^ 2
          ≤ ((θ_α ^ 3 / (64 * L ^ 3 * Real.pi ^ 3)) * s ^ 3) *
              (A_F ^ 2 * (2 + 2 * s ^ 2) * Real.exp (-(3 * θ_α / 2) * s)) := by
            rw [hR3]; exact mul_le_mul_of_nonneg_left hεF2_le (by positivity)
        _ = ((A_F ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
              (2 * (s ^ 3 * Real.exp (-(3 * θ_α / 2) * s)) +
                2 * (s ^ 5 * Real.exp (-(3 * θ_α / 2) * s))) := by ring
        _ ≤ ((A_F ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
              (2 * ((10 / (3 * θ_α)) ^ 5 / s ^ 2) +
                2 * ((14 / (3 * θ_α)) ^ 7 / s ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hdom3 (by norm_num))
                (mul_le_mul_of_nonneg_left hdom5 (by norm_num)))
              (by dsimp only [A_F]; positivity)
        _ = (((A_F ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
              (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (14 / (3 * θ_α)) ^ 7)) / s ^ 2 := by ring
    have hhigh_F : (12 * L ^ 3 * M_F1 ^ 2) / R' ^ 2 =
        ((192 * L ^ 5 * M_F1 ^ 2) / θ_α ^ 2) / s ^ 2 := by
      dsimp only [R']; field_simp [hL_pos.ne', hθ_pos.ne', hs_pos.ne']; ring
    calc ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2
        ≤ 9 * ((R' ^ 3 / Real.pi ^ 3) * ε_F ^ 2 + (12 * L ^ 3 * M_F1 ^ 2) / R' ^ 2) := htwo_F'
      _ ≤ 9 * ((((A_F ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
            (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (14 / (3 * θ_α)) ^ 7)) / s ^ 2 +
            ((192 * L ^ 5 * M_F1 ^ 2) / θ_α ^ 2) / s ^ 2) := by
          rw [hhigh_F]
          exact mul_le_mul_of_nonneg_left (add_le_add hlow_F le_rfl) (by norm_num)
      _ = C_F / s ^ 2 := by dsimp only [C_F]; ring

/-- **Joint `U(1) × Diff` Direction-Cap Gauge-Quotient Uniqueness:**
Equal `rayTransform2` and `rayTransform1` on ANY open direction cap `‖θ - θ₀‖ < η_dir` force:
1. `saintVenantSol3D h₁ z = saintVenantSol3D h₂ z` and `curl3D A₁ z = curl3D A₂ z` for **all**
   `z ∈ ℝ³`,
2. Exact Fourier potential gauges `𝓕(A₁ - A₂)(ζ)_k = ψ_hat(ζ) * ζ_k` AND
   `𝓕(h₁ - h₂)(ζ)_{ij} = ζ_i W_j(ζ) + ζ_j W_i(ζ)` at every `ζ ≠ 0`! -/
theorem randers_disjoint_patch_quotient_uniqueness_3D
    {R_0 η_dir : ℝ} (hR0_pos : 0 < R_0) (hη_dir_pos : 0 < η_dir)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3} {A₁ A₂ : R3 → R3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp_h₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0) (hsupp_h₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hA₁_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₁ z k))
    (hA₂_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₂ z k))
    (hsupp_A₁ : ∀ z : R3, R_0 < ‖z‖ → A₁ z = 0) (hsupp_A₂ : ∀ z : R3, R_0 < ‖z‖ → A₂ z = 0)
    (hcap_eq2 : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform2 (realAnisoToSymTensor2 h₁) x θ =
        rayTransform2 (realAnisoToSymTensor2 h₂) x θ)
    (hcap_eq1 : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform1 A₁ x θ = rayTransform1 A₂ x θ) :
    (∀ z : R3, saintVenantSol3D h₁ z = saintVenantSol3D h₂ z) ∧
    (∀ z : R3, curl3D A₁ z = curl3D A₂ z) ∧
    (∀ ζ : R3, ζ ≠ 0 →
      (∃ W : Fin 3 → ℂ, ∀ i j : Fin 3,
        𝓕 (fun z => ((h₁ z i j - h₂ z i j : ℝ) : ℂ)) ζ =
          (ζ i : ℂ) * W j + (ζ j : ℂ) * W i) ∧
      (∃ ψ : ℂ, ∀ k : Fin 3,
        𝓕 (fun z => ((A₁ z k - A₂ z k : ℝ) : ℂ)) ζ = ψ * (ζ k : ℂ))) := by
  obtain ⟨hSV_eq, hW_four⟩ := ungauged_disjoint_patch_rayTransform2_quotient_uniqueness_3D
    hR0_pos hη_dir_pos hθ₀ hh₁_cd hh₂_cd hh₁_symm hh₂_symm hsupp_h₁ hsupp_h₂ hcap_eq2
  -- Prove curl3D A₁ = curl3D A₂ via disjoint_patch_curl3D_two_scale_3D with δ_mag = 0 and R' → ∞:
  have hcap_mag0 : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform1 (fun z => A₁ z - A₂ z) x θ‖ ≤ 0 := fun θ x hθ hdir hx => by
    have hint : ∀ {B : R3 → R3},
        (∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => B z k)) →
        (∀ z : R3, R_0 < ‖z‖ → B z = 0) →
        Integrable (fun s : ℝ => ⟪B (x + s • θ), θ⟫) volume := fun {B} hB_cd hB_s => by
      have hcs : HasCompactSupport (fun s : ℝ => ⟪B (x + s • θ), θ⟫) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R_0) (b := R_0))
          fun s hs => by
            rw [Set.mem_Icc]; by_contra hout
            have hgt_s : R_0 < |s| := by
              simp only [not_and_or, not_le] at hout
              rcases hout with h1 | h2
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            have hs2 : R_0 ^ 2 < s ^ 2 := by
              have htmp := pow_lt_pow_left₀ hgt_s hR0_pos.le two_ne_zero
              rwa [sq_abs] at htmp
            have hnsq : R_0 ^ 2 < ‖x + s • θ‖ ^ 2 := by
              rw [norm_add_smul_orth_sq hθ hx s]; nlinarith only [hs2, sq_nonneg ‖x‖]
            have hnorm : R_0 < ‖x + s • θ‖ := by
              nlinarith only [norm_nonneg (x + s • θ), hR0_pos, hnsq]
            exact hs (by simp [hB_s _ hnorm])
      have huc : Continuous (fun s : ℝ => ⟪B (x + s • θ), θ⟫) := by
        have heq : (fun s : ℝ => ⟪B (x + s • θ), θ⟫) =
            fun s => ∑ k : Fin 3, B (x + s • θ) k * θ k := funext fun s => inner_R3_eq_sum _ _
        rw [heq]
        exact continuous_finsetSum3D Finset.univ fun k _ =>
          (((hB_cd k).continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const))).mul continuous_const)
      exact huc.integrable_of_hasCompactSupport hcs
    have hdiff : rayTransform1 (fun z => A₁ z - A₂ z) x θ =
        rayTransform1 A₁ x θ - rayTransform1 A₂ x θ := by
      unfold rayTransform1
      have hpt : (fun s : ℝ => ⟪A₁ (x + s • θ) - A₂ (x + s • θ), θ⟫) =
          fun s => ⟪A₁ (x + s • θ), θ⟫ - ⟪A₂ (x + s • θ), θ⟫ :=
        funext fun s => inner_sub_left _ _ _
      rw [hpt, integral_sub (hint hA₁_cd hsupp_A₁) (hint hA₂_cd hsupp_A₂), Complex.ofReal_sub]
    rw [hdiff, hcap_eq1 θ x hθ hdir hx, sub_self, norm_zero]
  -- Global bounds M_F0, M_F1 for curl3D A₁, curl3D A₂ on closedBall 0 (2 * R_0):
  let G0 : R3 → ℝ := fun z => ∑ i : Fin 3, ∑ j : Fin 3, (|curl3D A₁ z i j| + |curl3D A₂ z i j|)
  let G1 : R3 → ℝ := fun z => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    (|dR3 k (fun y => curl3D A₁ y i j) z| + |dR3 k (fun y => curl3D A₂ y i j) z|)
  have hG0_c : Continuous G0 :=
    continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ =>
        ((contDiff_curl3D (m := 0)
          (fun k => (hA₁_cd k).of_le (by norm_num)) i j).continuous.abs).add
          ((contDiff_curl3D (m := 0)
            (fun k => (hA₂_cd k).of_le (by norm_num)) i j).continuous.abs)
  have hG1_c : Continuous G1 :=
    continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ =>
        continuous_finsetSum3D Finset.univ fun k _ =>
          ((contDiff_nat_dR3 (m := 0) k
            (contDiff_curl3D (m := 1) hA₁_cd i j)).continuous.abs).add
            ((contDiff_nat_dR3 (m := 0) k
              (contDiff_curl3D (m := 1) hA₂_cd i j)).continuous.abs)
  -- Expand B(0, R_0) to 2 * R_0 so ∂_k (curl3D A_m) = 0 outside closedBall 0 (2 * R_0):
  obtain ⟨mf0', hmf0'⟩ := (isCompact_closedBall (0 : R3) (2 * R_0)).exists_bound_of_continuousOn
    hG0_c.continuousOn
  obtain ⟨mf1', hmf1'⟩ := (isCompact_closedBall (0 : R3) (2 * R_0)).exists_bound_of_continuousOn
    hG1_c.continuousOn
  set M_F0 : ℝ := max mf0' 0 + 1
  set M_F1 : ℝ := max mf1' 0 + 1
  have hF_bd1 : ∀ (z : R3) (i j : Fin 3), |curl3D A₁ z i j| ≤ M_F0 := fun z i j => by
    by_cases hz : ‖z‖ ≤ 2 * R_0
    · have hle : |curl3D A₁ z i j| ≤ G0 z :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans
          ((Finset.single_le_sum (f := fun j' : Fin 3 => |curl3D A₁ z i j'| + |curl3D A₂ z i j'|)
            (fun _ _ => by positivity) (Finset.mem_univ j)).trans
          (Finset.single_le_sum
            (f := fun i' : Fin 3 => ∑ j' : Fin 3, (|curl3D A₁ z i' j'| + |curl3D A₂ z i' j'|))
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)))
      have h1 := hmf0' z (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by positivity)] at h1
      dsimp only [M_F0]; linarith [hle, h1, le_max_left mf0' 0]
    · rw [curl3D_eq_zero_of_outside hsupp_A₁ (by linarith [not_le.mp hz]),
        Matrix.zero_apply, abs_zero]
      dsimp only [M_F0]; positivity
  have hF_bd2 : ∀ (z : R3) (i j : Fin 3), |curl3D A₂ z i j| ≤ M_F0 := fun z i j => by
    by_cases hz : ‖z‖ ≤ 2 * R_0
    · have hle : |curl3D A₂ z i j| ≤ G0 z :=
        (le_add_of_nonneg_left (abs_nonneg _)).trans
          ((Finset.single_le_sum (f := fun j' : Fin 3 => |curl3D A₁ z i j'| + |curl3D A₂ z i j'|)
            (fun _ _ => by positivity) (Finset.mem_univ j)).trans
          (Finset.single_le_sum
            (f := fun i' : Fin 3 => ∑ j' : Fin 3, (|curl3D A₁ z i' j'| + |curl3D A₂ z i' j'|))
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)))
      have h1 := hmf0' z (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by positivity)] at h1
      dsimp only [M_F0]; linarith [hle, h1, le_max_left mf0' 0]
    · rw [curl3D_eq_zero_of_outside hsupp_A₂ (by linarith [not_le.mp hz]),
        Matrix.zero_apply, abs_zero]
      dsimp only [M_F0]; positivity
  have hF_d1 : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => curl3D A₁ y i j) z| ≤ M_F1 := fun z i j k => by
    by_cases hz : ‖z‖ ≤ 2 * R_0
    · have hle : |dR3 k (fun y => curl3D A₁ y i j) z| ≤ G1 z :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans
          (((Finset.single_le_sum
            (f := fun k' : Fin 3 =>
              |dR3 k' (fun y => curl3D A₁ y i j) z| + |dR3 k' (fun y => curl3D A₂ y i j) z|)
            (fun _ _ => by positivity) (Finset.mem_univ k)).trans
          (Finset.single_le_sum
            (f := fun j' : Fin 3 => ∑ k' : Fin 3,
              (|dR3 k' (fun y => curl3D A₁ y i j') z| + |dR3 k' (fun y => curl3D A₂ y i j') z|))
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ j))).trans
          (Finset.single_le_sum
            (f := fun i' : Fin 3 => ∑ j' : Fin 3, ∑ k' : Fin 3,
              (|dR3 k' (fun y => curl3D A₁ y i' j') z| +
                |dR3 k' (fun y => curl3D A₂ y i' j') z|))
            (fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)))
      have h1 := hmf1' z (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)] at h1
      dsimp only [M_F1]; linarith [hle, h1, le_max_left mf1' 0]
    · have hd0 : dR3 k (fun y => curl3D A₁ y i j) z = 0 :=
        dR3_eq_zero_of_outside (R_0 := R_0)
          (fun w hw => by rw [curl3D_eq_zero_of_outside hsupp_A₁ hw]; rfl) k
          (by linarith [not_le.mp hz])
      rw [hd0, abs_zero]; dsimp only [M_F1]; positivity
  have hF_d2 : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => curl3D A₂ y i j) z| ≤ M_F1 := fun z i j k => by
    by_cases hz : ‖z‖ ≤ 2 * R_0
    · have hle : |dR3 k (fun y => curl3D A₂ y i j) z| ≤ G1 z :=
        (le_add_of_nonneg_left (abs_nonneg _)).trans
          (((Finset.single_le_sum
            (f := fun k' : Fin 3 =>
              |dR3 k' (fun y => curl3D A₁ y i j) z| + |dR3 k' (fun y => curl3D A₂ y i j) z|)
            (fun _ _ => by positivity) (Finset.mem_univ k)).trans
          (Finset.single_le_sum
            (f := fun j' : Fin 3 => ∑ k' : Fin 3,
              (|dR3 k' (fun y => curl3D A₁ y i j') z| + |dR3 k' (fun y => curl3D A₂ y i j') z|))
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ j))).trans
          (Finset.single_le_sum
            (f := fun i' : Fin 3 => ∑ j' : Fin 3, ∑ k' : Fin 3,
              (|dR3 k' (fun y => curl3D A₁ y i' j') z| +
                |dR3 k' (fun y => curl3D A₂ y i' j') z|))
            (fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)))
      have h1 := hmf1' z (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)] at h1
      dsimp only [M_F1]; linarith [hle, h1, le_max_left mf1' 0]
    · have hd0 : dR3 k (fun y => curl3D A₂ y i j) z = 0 :=
        dR3_eq_zero_of_outside (R_0 := R_0)
          (fun w hw => by rw [curl3D_eq_zero_of_outside hsupp_A₂ hw]; rfl) k
          (by linarith [not_le.mp hz])
      rw [hd0, abs_zero]; dsimp only [M_F1]; positivity
  have hcurl_eq : ∀ z : R3, curl3D A₁ z = curl3D A₂ z := by
    have hsum0 : ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2 =
        0 := by
      set I_sum := ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2
      have hI_nn : 0 ≤ I_sum :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          integral_nonneg fun _ => sq_nonneg _
      by_contra hne
      have hI_pos : 0 < I_sum := lt_of_le_of_ne hI_nn (Ne.symm hne)
      set C_num : ℝ := 9 * (12 * (3 * R_0) ^ 3 * M_F1 ^ 2)
      have hC_nn : 0 ≤ C_num := by dsimp only [C_num, M_F1]; positivity
      set R' : ℝ := Real.sqrt (C_num / I_sum) + 1
      have hR'_pos : 0 < R' := by dsimp only [R']; positivity
      have htwo0 := disjoint_patch_curl3D_two_scale_3D hR0_pos hη_dir_pos le_rfl
        (by dsimp only [M_F0]; positivity) (by dsimp only [M_F1]; positivity) hR'_pos hθ₀
        hA₁_cd hA₂_cd hsupp_A₁ hsupp_A₂ hF_bd1 hF_bd2 hF_d1 hF_d2 hcap_mag0
      dsimp only at htwo0
      have hθ_ne : ((1 / (2 : ℝ)) ^ Nat.ceil (32 / min (1 / 2 : ℝ) (η_dir / 4))) ≠ 0 := by
        positivity
      simp only [mul_zero, Real.zero_rpow hθ_ne, zero_mul, zero_pow two_ne_zero, zero_add] at htwo0
      have hrew : 9 * ((12 * (3 * R_0) ^ 3 * M_F1 ^ 2) / R' ^ 2) = C_num / R' ^ 2 := by
        dsimp only [C_num]; ring
      rw [hrew] at htwo0
      have hR'2_gt : C_num / I_sum < R' ^ 2 := by
        have h1 : Real.sqrt (C_num / I_sum) < R' := by dsimp only [R']; linarith
        calc C_num / I_sum = (Real.sqrt (C_num / I_sum)) ^ 2 :=
              (Real.sq_sqrt (div_nonneg hC_nn hI_pos.le)).symm
          _ < R' ^ 2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
      have hlt : C_num / R' ^ 2 < I_sum := by
        rw [div_lt_iff₀ (by positivity)]
        have hmul := (div_lt_iff₀ hI_pos).mp hR'2_gt
        linarith [mul_comm I_sum (R' ^ 2)]
      linarith
    intro z; ext i j
    have hij_int : ∀ a b : Fin 3,
        Integrable (fun w : R3 => (curl3D A₁ w a b - curl3D A₂ w a b) ^ 2) volume :=
      fun a b => by
        have hc1 := (contDiff_curl3D (m := 0)
          (fun k => (hA₁_cd k).of_le (by norm_num)) a b).continuous
        have hc2 := (contDiff_curl3D (m := 0)
          (fun k => (hA₂_cd k).of_le (by norm_num)) a b).continuous
        have hcs : HasCompactSupport
            (fun w : R3 => (curl3D A₁ w a b - curl3D A₂ w a b) ^ 2) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
            fun w hw => by
              rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
              exact hw (by simp [curl3D_eq_zero_of_outside hsupp_A₁ (not_le.mp hgt),
                curl3D_eq_zero_of_outside hsupp_A₂ (not_le.mp hgt)])
        exact ((hc1.sub hc2).pow 2).integrable_of_hasCompactSupport hcs
    have hle_sum : (∫ w : R3, (curl3D A₁ w i j - curl3D A₂ w i j) ^ 2) ≤
        ∑ a : Fin 3, ∑ b : Fin 3, ∫ w : R3, (curl3D A₁ w a b - curl3D A₂ w a b) ^ 2 :=
      (Finset.single_le_sum
        (f := fun b : Fin 3 => ∫ w : R3, (curl3D A₁ w i b - curl3D A₂ w i b) ^ 2)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum
        (f := fun a : Fin 3 => ∑ b : Fin 3, ∫ w : R3, (curl3D A₁ w a b - curl3D A₂ w a b) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
        (Finset.mem_univ i))
    have hint0 : ∫ w : R3, (curl3D A₁ w i j - curl3D A₂ w i j) ^ 2 = 0 :=
      le_antisymm (hle_sum.trans_eq hsum0) (integral_nonneg fun _ => sq_nonneg _)
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _) (hij_int i j)).mp hint0
    have hc_diff : Continuous (fun w : R3 => (curl3D A₁ w i j - curl3D A₂ w i j) ^ 2) :=
      (((contDiff_curl3D (m := 0) (fun k => (hA₁_cd k).of_le (by norm_num)) i j).continuous.sub
        (contDiff_curl3D (m := 0) (fun k => (hA₂_cd k).of_le (by norm_num)) i j).continuous).pow 2)
    have hpt := hc_diff.ae_eq_iff_eq volume continuous_const |>.mp hae
    have hz0 : (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2 = 0 := congrFun hpt z
    linarith [sq_eq_zero_iff.mp hz0]
  refine ⟨hSV_eq, hcurl_eq, fun ζ hζ0 => ⟨hW_four ζ hζ0, ?_⟩⟩
  -- Deduce ∃ ψ : ℂ, 𝓕(A₁ - A₂)(ζ)_k = ψ * ζ_k from 𝓕(curl3D (A₁ - A₂))(ζ) = 0 and ζ ≠ 0:
  let Bd : R3 → R3 := fun z => A₁ z - A₂ z
  have hBd_cd1 : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => Bd z k) := fun k =>
    ((hA₁_cd k).sub (hA₂_cd k)).of_le (by norm_num)
  have hBd_supp : ∀ z : R3, R_0 < ‖z‖ → Bd z = 0 := fun z hz => by
    simp [Bd, hsupp_A₁ z hz, hsupp_A₂ z hz]
  let u : Fin 3 → ℂ := fun k => 𝓕 (fun z => ((A₁ z k - A₂ z k : ℝ) : ℂ)) ζ
  have hwedge0 : ∀ i j : Fin 3, (ζ i : ℂ) * u j - (ζ j : ℂ) * u i = 0 := fun i j => by
    have hfc := fourier_curl3D_eq hBd_cd1 hBd_supp ζ i j
    have hcurl_Bd0 : (fun z : R3 => ((curl3D Bd z i j : ℝ) : ℂ)) = fun _ => 0 :=
      funext fun z => by
        rw [curl3D_sub (fun k => (hA₁_cd k).of_le (by norm_num))
          (fun k => (hA₂_cd k).of_le (by norm_num)), hcurl_eq z, sub_self, Complex.ofReal_zero]
    have h0 : 𝓕 (fun z => ((curl3D Bd z i j : ℝ) : ℂ)) ζ = 0 := by
      rw [hcurl_Bd0, Real.fourier_eq]; simp
    rw [h0] at hfc
    have h2piI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    exact (mul_eq_zero.mp hfc.symm).resolve_left h2piI_ne
  have hS_ne : ((‖ζ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_pos_iff.mpr hζ0).ne')
  have hS_sum : ((‖ζ‖ ^ 2 : ℝ) : ℂ) = ∑ m : Fin 3, (ζ m : ℂ) ^ 2 := by
    rw [norm_sq_R3_eq_sum]; push_cast; rfl
  let ψ : ℂ := (∑ m : Fin 3, u m * (ζ m : ℂ)) / ((‖ζ‖ ^ 2 : ℝ) : ℂ)
  refine ⟨ψ, fun k => ?_⟩
  have hmul : ((‖ζ‖ ^ 2 : ℝ) : ℂ) * (u k - ψ * (ζ k : ℂ)) = 0 := by
    dsimp only [ψ]
    rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hS_ne, hS_sum]
    have hw0 := hwedge0 0 k
    have hw1 := hwedge0 1 k
    have hw2 := hwedge0 2 k
    simp only [Fin.sum_univ_three]
    linear_combination (ζ 0 : ℂ) * hw0 + (ζ 1 : ℂ) * hw1 + (ζ 2 : ℂ) * hw2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hS_ne)

/-! ## Section 4: Non-Vacuous `U(1)` Magnetic Gauge Invisibility vs Curl Field Visibility Witness -/

/-- Explicit `C^∞_c(B(0, R_0))` magnetic vector potential
`A_field(z) = (z_0 * airyCutoff3D R_0 z) • e_1`
whose curl at the origin satisfies `curl3D (magDipoleField3D R_0) 0 0 1 = 1 ≠ 0`! -/
noncomputable def magDipoleField3D (R_0 : ℝ) (z : R3) : R3 :=
  (z 0 * airyCutoff3D R_0 z) • e3 1

/-- **Pure `U(1)` Magnetic Gauge Invisibility vs Non-Zero Magnetic Curl Visibility Dichotomy:**
For every core radius `0 < R_0`, there exist TWO explicit `C^∞` vector potentials
`A_gauge, A_field : R3 → R3` supported strictly inside `closedBall 0 R_0` such that:
1. **Pure `U(1)` Gauge Invisibility (`A_gauge = grad3D (fun z => z 0 * airyCutoff3D R_0 z)`):**
   - `A_gauge 0 0 = 1 ≠ 0`,
   - `∀ z, curl3D A_gauge z = 0`, AND
   - `∀ θ x, ‖θ‖ = 1 → ⟪θ, x⟫ = 0 → rayTransform1 A_gauge x θ = 0`!
2. **Non-Zero Magnetic Field Visibility (`A_field = magDipoleField3D R_0`):**
   - `curl3D A_field 0 0 1 = 1 ≠ 0`! -/
theorem concrete_randers_gauge_vs_field_dichotomy_witness_3D {R_0 : ℝ} (hR0_pos : 0 < R_0) :
    let φ_gauge : R3 → ℝ := fun z => z 0 * airyCutoff3D R_0 z
    let A_gauge : R3 → R3 := grad3D φ_gauge
    let A_field : R3 → R3 := magDipoleField3D R_0
    (∀ (m : ℕ) (k : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => A_gauge z k)) ∧
    (∀ z : R3, R_0 < ‖z‖ → A_gauge z = 0) ∧
    A_gauge 0 0 = 1 ∧
    (∀ z : R3, curl3D A_gauge z = 0) ∧
    (∀ (θ x : R3), ‖θ‖ = 1 → ⟪θ, x⟫ = 0 → rayTransform1 A_gauge x θ = 0) ∧
    (∀ (m : ℕ) (k : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => A_field z k)) ∧
    (∀ z : R3, R_0 < ‖z‖ → A_field z = 0) ∧
    curl3D A_field 0 0 1 = 1 := by
  intro φ_gauge A_gauge A_field
  have hcut_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) (airyCutoff3D R_0) := fun m => by
    have hproj : ∀ k : Fin 3, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z : R3 => z k) := fun k =>
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff
    have hsum := contDiff_finsetSum3D Finset.univ fun k _ => (hproj k).pow 2
    unfold airyCutoff3D
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsum).div_const _)
  have hcut_zero : ∀ w : R3, 3 * R_0 / 4 < ‖w‖ → airyCutoff3D R_0 w = 0 := fun w hw => by
    unfold airyCutoff3D
    apply Real.smoothTransition.zero_of_nonpos
    rw [← norm_sq_R3_eq_sum, div_nonpos_iff]
    right; refine ⟨?_, by positivity⟩
    have hsq := pow_lt_pow_left₀ hw (by positivity) two_ne_zero
    linarith
  have hcut_one : ∀ w : R3, ‖w‖ < R_0 / 4 → airyCutoff3D R_0 w = 1 := fun w hw => by
    unfold airyCutoff3D
    apply Real.smoothTransition.one_of_one_le
    rw [← norm_sq_R3_eq_sum, one_le_div (by positivity)]
    have hsq := pow_le_pow_left₀ (norm_nonneg w) hw.le 2
    linarith
  have hφ_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) φ_gauge := fun m =>
    ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).mul (hcut_cd m)
  have hφ_zero : ∀ w : R3, 3 * R_0 / 4 < ‖w‖ → φ_gauge w = 0 := fun w hw => by
    simp [φ_gauge, hcut_zero w hw]
  have hAg_cd : ∀ (m : ℕ) (k : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => A_gauge z k) :=
    fun m k => by
      have hf : (fun z => A_gauge z k) = dR3 k φ_gauge := funext fun z => grad3D_apply φ_gauge z k
      rw [hf]; exact contDiff_nat_dR3 (m := m) k (hφ_cd (m + 1))
  have hAg_supp : ∀ z : R3, R_0 < ‖z‖ → A_gauge z = 0 := fun z hz => by
    let U : Set R3 := {w : R3 | 3 * R_0 / 4 < ‖w‖}
    have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
    have hzU : z ∈ U := by change 3 * R_0 / 4 < ‖z‖; linarith
    ext k
    rw [grad3D_apply]
    have hev : φ_gauge =ᶠ[𝓝 z] (fun _ : R3 => (0 : ℝ)) :=
      Filter.eventually_of_mem (hU.mem_nhds hzU) hφ_zero
    change fderiv ℝ φ_gauge z (e3 k) = 0
    rw [hev.fderiv_eq]; simp
  let π₀ : R3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  have h0V : (0 : R3) ∈ Metric.ball (0 : R3) (R_0 / 4) := Metric.mem_ball_self (by positivity)
  have hev_φ0 : φ_gauge =ᶠ[𝓝 (0 : R3)] π₀ :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds h0V) fun w hw => by
      have hnw : ‖w‖ < R_0 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      simp [φ_gauge, hcut_one w hnw, π₀, EuclideanSpace.proj]
  have hd0_φ : dR3 0 φ_gauge 0 = 1 := by
    change fderiv ℝ φ_gauge 0 (e3 0) = 1
    rw [hev_φ0.fderiv_eq, π₀.fderiv]
    simp [π₀, EuclideanSpace.proj, e3]
  have hAg_00 : A_gauge 0 0 = 1 := by
    dsimp only [A_gauge]; rw [grad3D_apply, hd0_φ]
  have hAg_ray0 : ∀ (θ x : R3), ‖θ‖ = 1 → ⟪θ, x⟫ = 0 → rayTransform1 A_gauge x θ = 0 :=
    fun θ x hθ hx => by
      unfold rayTransform1
      let ψ : ℝ → ℝ := fun s => φ_gauge (x + s • θ)
      have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ ⟪A_gauge (x + s • θ), θ⟫ s := fun s => by
        have hline : HasDerivAt (fun t : ℝ => x + t • θ) θ s := by
          simpa using ((hasDerivAt_id s).smul_const θ).const_add x
        have hfd := ((hφ_cd 1).differentiable one_ne_zero (x + s • θ)).hasFDerivAt
        have h1d := hfd.comp_hasDerivAt s hline
        have hθ_decomp : θ = ∑ k : Fin 3, (θ k) • e3 k := by
          rw [Fin.sum_univ_three]; ext l; fin_cases l <;> simp [e3]
        have happ := congrArg (fderiv ℝ φ_gauge (x + s • θ)) hθ_decomp
        have hval : fderiv ℝ φ_gauge (x + s • θ) θ = ⟪A_gauge (x + s • θ), θ⟫ := by
          rw [happ, map_sum, inner_R3_eq_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [A_gauge]
          rw [map_smul, smul_eq_mul, grad3D_apply]
          dsimp only [dR3]; ring
        rwa [hval] at h1d
      have hint_eq : (∫ s : ℝ, ⟪A_gauge (x + s • θ), θ⟫) =
          ∫ s in (-2 * R_0)..(2 * R_0), ⟪A_gauge (x + s • θ), θ⟫ := by
        have h1 : (∫ s : ℝ, ⟪A_gauge (x + s • θ), θ⟫) =
            ∫ s in Set.Ioc (-2 * R_0) (2 * R_0), ⟪A_gauge (x + s • θ), θ⟫ := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_).symm
          have hgt_s : R_0 < |s| := by
            simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
            rcases hs with hle | hgt
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have hs2 : R_0 ^ 2 < s ^ 2 := by
            have htmp := pow_lt_pow_left₀ hgt_s hR0_pos.le two_ne_zero
            rwa [sq_abs] at htmp
          have hnsq : R_0 ^ 2 < ‖x + s • θ‖ ^ 2 := by
            rw [norm_add_smul_orth_sq hθ hx s]; nlinarith only [hs2, sq_nonneg ‖x‖]
          have hnorm : R_0 < ‖x + s • θ‖ := by
            nlinarith only [norm_nonneg (x + s • θ), hR0_pos, hnsq]
          simp [hAg_supp _ hnorm]
        rw [h1, ← intervalIntegral.integral_of_le (by linarith)]
      have hcont : Continuous (fun s : ℝ => ⟪A_gauge (x + s • θ), θ⟫) := by
        have heq : (fun s : ℝ => ⟪A_gauge (x + s • θ), θ⟫) =
            fun s => ∑ k : Fin 3, A_gauge (x + s • θ) k * θ k :=
          funext fun s => inner_R3_eq_sum _ _
        rw [heq]
        exact continuous_finsetSum3D Finset.univ fun k _ =>
          (((hAg_cd 0 k).continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const))).mul continuous_const)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hψ_deriv s) (hcont.intervalIntegrable (-2 * R_0) (2 * R_0))
      have hend : ∀ s : ℝ, |s| = 2 * R_0 → ψ s = 0 := fun s hs => by
        have hnsq : (2 * R_0) ^ 2 ≤ ‖x + s • θ‖ ^ 2 := by
          rw [norm_add_smul_orth_sq hθ hx s, ← sq_abs s, hs]; nlinarith only [sq_nonneg ‖x‖]
        have hge : 2 * R_0 ≤ ‖x + s • θ‖ := by
          nlinarith only [norm_nonneg (x + s • θ), hR0_pos, hnsq]
        exact hφ_zero _ (by linarith)
      rw [hint_eq, hftc, hend (2 * R_0) (abs_of_pos (by positivity)),
        hend (-2 * R_0)
          (by rw [show (-2 * R_0 : ℝ) = -(2 * R_0) by ring, abs_neg, abs_of_pos (by positivity)]),
        sub_self, Complex.ofReal_zero]
  -- Field witness A_field = magDipoleField3D R_0:
  have hAf_cd : ∀ (m : ℕ) (k : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => A_field z k) :=
    fun m k => by
      have hmul : ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z : R3 => φ_gauge z * e3 1 k) :=
        (hφ_cd m).mul contDiff_const
      simpa [A_field, magDipoleField3D, φ_gauge] using hmul
  have hAf_supp : ∀ z : R3, R_0 < ‖z‖ → A_field z = 0 := fun z hz => by
    simp [A_field, magDipoleField3D, hcut_zero z (by linarith)]
  have hAf_curl : curl3D A_field 0 0 1 = 1 := by
    unfold curl3D
    have hf1 : (fun y : R3 => A_field y 1) = φ_gauge :=
      funext fun y => by simp [A_field, magDipoleField3D, φ_gauge, e3]
    have hf0 : (fun y : R3 => A_field y 0) = fun _ => 0 :=
      funext fun y => by simp [A_field, magDipoleField3D, e3]
    rw [hf1, hf0, hd0_φ]
    have hd0 : dR3 1 (fun _ : R3 => (0 : ℝ)) 0 = 0 := by unfold dR3; simp
    rw [hd0, sub_zero]
  exact ⟨hAg_cd, hAg_supp, hAg_00, fun z => curl3D_grad3D_eq_zero (hφ_cd 2) z, hAg_ray0,
    hAf_cd, hAf_supp, hAf_curl⟩

end MathlibExt.Analysis.Scattering.RandersMagneticBoundaryActionRigidity3D
