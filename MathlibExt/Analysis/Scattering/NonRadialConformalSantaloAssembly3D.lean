/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonRadialConformalGlobalFlowBox3D
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Barrier Track B / `B2g-assembly`: 3D Non-Radial Conformal Santaló Equal-Volume Theorem
(flow-box hypotheses discharged; simplicity still assumed)

This module wires together `#1504` (`NonRadialConformalGeodesicShooting3D`), `#1506`
(`NonRadialConformalHerglotzBackground3D`), `#1507` (`NonRadialConformalLiouvilleSantalo3D`),
`#1509` (`NonRadialConformalFlowExitRegularity3D`), and `#1511`
(`NonRadialConformalGlobalFlowBox3D`) to construct all flow-box derivatives, exit-time maps,
backward escape coverage, and Fermat–Gauss boundary variations internally, proving the **fully
discharged 3D non-radial conformal equal-volume theorem**:
`riemVol3D (fun z => (1 + f z) * n ‖z‖ ^ 2) R = riemVol3D (fun z => n ‖z‖ ^ 2) R`
with **zero** intermediate flow-box hypotheses (`DΨ`, `τ`, `hΨ_d`, `hΨ_inj`, `hdet`, `hcov`,
`hτ_meas`, `hτ_eq`, `htan`, `C_lip`) in the final theorem signature.

## Main Results

1. **Section 1 — Flow Semigroup, Homogeneous Scaling, Automatic Grönwall `C¹` Regularity & Exact
   `stereoFlowBoxMap` Determinant:**
   - `conformalHamiltonianVF_lipschitzOn_closedBall`, `conformal_hamiltonian_ode_unique_Icc`:
     local Lipschitzness on every closed ball and ODE uniqueness for `C²` positive `λ`.
   - `conformal_hamiltonian_flow_semigroup`, `conformal_hamiltonian_flow_time_reversal`,
     `conformal_hamiltonian_flow_momentum_scale`: autonomous semigroup, global time-reversal
     symmetry, and exact homogeneous momentum scaling.
   - `conformal_hamiltonian_flow_local_lipschitz_and_C1`: automatic Grönwall bootstrap (no `C_lip`
     hypothesis!) + `#1509` variational ODE yielding `HasFDerivAt`, `det J = 1`, joint `(q, t)`
     differentiability, and `J t (X q₀) = X (Φ q₀ t)`.
   - `stereoSphere_coord_hasFDerivAt`, `stereoSphere_hasDerivAt_u`, `stereoSphere_hasDerivAt_v`,
     `stereoFlowBoxMap_hasFDerivAt_and_det_3D`: exact Fréchet derivative of `stereoFlowBoxMap R Φ`
     matching `phaseMat6D J * stereoFlowBoxInitMatrix` and exact Jacobian determinant
     `stereoFluxWeight R lam (splitPhase3D z).1` (discharging `hΨ_d` and `hdet`).
2. **Section 2 — Concrete Exit Time, Global Measurability, Backward Escape & Assembled Santaló
   Volume Formula (`Crown Jewel 1`):**
   - `nonradialExitTime`, `nonradialExitTime_spec_3D`, `nonradialExitTime_measurable_3D`:
     concrete exit-time map on `isInwardPhase R lam`, existence, uniqueness, strict interior
     convexity, strict outward transversality, continuity on `stereoInwardBase R lam`, and global
     measurability on `StereoBase5D` (discharging `hτ_meas` and `hΨ_inj`).
   - `nonradial_conformal_backward_escape_3D`: backward Morawetz non-trapping + time-reversal
     covering every `q ∈ openUnitCoball lam R` (discharging `hcov`).
   - `nonradial_conformal_assembled_santalo_volume_3D` (**Crown Jewel 1**): exact 6D Santaló
     volume identity directly from `C²` positive Herglotz-convex `λ` and global flow `Φ`.
3. **Section 3 — Admissible Boundary Variation, Cauchy–Schwarz / Fermat Gauss-Lemma Discharge,
   Equal Exit Times & Assembled Non-Radial Equal-Volume Master Theorem (`Crown Jewel 2`):**
   - `boundary_variation_curve_in_ball`, `hamiltonian_fermat_gauss_lemma_3D`: explicit admissible
     curve `c_s(t) = γ(τ t) + (1 - t)² • (sphereArc R x u s - x)` + Cauchy–Schwarz energy upper
     bound + Hamiltonian FTC + Fermat's theorem discharging tangential inner-product matching.
   - `nonradial_conformal_equal_exitTime_3D`: proves `nonradialExitTime` agrees identically for
     `g₁ = (1 + f) g₀` and `g₀` on `stereoInwardBase R lam₀` (discharging `hτ_eq`).
   - `nonradial_conformal_assembled_equal_volume_3D` (**Crown Jewel 2**): proves
     `riemVol3D (fun z => (1 + f z) * n ‖z‖ ^ 2) R = riemVol3D (fun z => n ‖z‖ ^ 2) R`
     which is the hypothesis of `#1510`'s `conformalPerturb_eq_zero_of_riemVol3D_le`, under
     simplicity of both metrics and hypotheses on the factors over all of `ℝ³`.
4. **Section 4 — Concrete Large-Amplitude 3D Witness (`quadIndex 1 10` on `B_1 ⊂ ℝ³`).**

## References

The Santaló / equal-volume route is that of Mukhometov and of Croke.

* R. G. Mukhometov, *On a problem of reconstructing Riemannian metrics*, Siberian Math. J. 22
  (1981), 420–433.
* C. B. Croke, *Rigidity and the distance between boundary points*, J. Differential Geom. 33
  (1991), 445–464.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology InnerProductGeometry Matrix
open scoped NNReal ENNReal
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D
open MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D
open MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D
open MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D
open MathlibExt.Analysis.Scattering.NonRadialConformalGlobalFlowBox3D

namespace MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D

/-- Coordinate projection `x ↦ x i` on 3D Euclidean space as a continuous linear functional. -/
noncomputable def coordProj3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i

theorem coordProj3_apply (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    coordProj3 i x = x i := rfl

private theorem hasDerivAt_phase_fst {f : ℝ → Phase3D} {v : Phase3D} {t : ℝ}
    (hf : HasDerivAt f v t) :
    HasDerivAt (fun s => (f s).1) v.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
    (F := EuclideanSpace ℝ (Fin 3))).comp_hasDerivAt t hf

private theorem hasDerivAt_phase_snd {f : ℝ → Phase3D} {v : Phase3D} {t : ℝ}
    (hf : HasDerivAt f v t) :
    HasDerivAt (fun s => (f s).2) v.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
    (F := EuclideanSpace ℝ (Fin 3))).comp_hasDerivAt t hf

/-! ## Section 1: Flow Semigroup, Homogeneous Scaling, Automatic Grönwall `C¹` & Exact Jacobian -/

/-- Local Lipschitz regularity of `conformalHamiltonianVF lam gradLam` on every closed ball
`Metric.closedBall z r` in `Phase3D`, directly from `C²` regularity of `λ`. -/
theorem conformalHamiltonianVF_lipschitzOn_closedBall
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {hessLam : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    (hlam_pos : ∀ x, 0 < lam x)
    (hlam_d : ∀ x, HasFDerivAt lam (innerSL ℝ (gradLam x)) x)
    (hgrad_d : ∀ x, HasFDerivAt gradLam (hessLam x) x)
    (hDX_cont : Continuous (conformalHamiltonianJacobian lam gradLam hessLam))
    (z : Phase3D) (r : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (conformalHamiltonianVF lam gradLam) (Metric.closedBall z r) := by
  let DX := conformalHamiltonianJacobian lam gradLam hessLam
  obtain ⟨M, hM⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn hDX_cont.continuousOn
  refine ⟨⟨max 0 M, le_max_left 0 M⟩, ?_⟩
  refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := DX)
    (fun q _ => (conformalHamiltonianVF_hasFDerivAt (hlam_pos q.1) (hlam_d q.1)
      (hgrad_d q.1)).hasFDerivWithinAt)
    (fun q hq => by
      change (‖DX q‖₊ : ℝ) ≤ max 0 M
      exact (hM q hq).trans (le_max_right 0 M))
    (convex_closedBall z r)

/-- Uniqueness of solutions to `conformalHamiltonianVF lam gradLam` on any closed interval `[a, b]`
matching at the left endpoint `a`. -/
theorem conformal_hamiltonian_ode_unique_Icc
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {hessLam : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    {q₁ q₂ : ℝ → Phase3D} {a b : ℝ} (_hab : a ≤ b)
    (hlam_pos : ∀ x, 0 < lam x)
    (hlam_d : ∀ x, HasFDerivAt lam (innerSL ℝ (gradLam x)) x)
    (hgrad_d : ∀ x, HasFDerivAt gradLam (hessLam x) x)
    (hDX_cont : Continuous (conformalHamiltonianJacobian lam gradLam hessLam))
    (hq₁ : ∀ t ∈ Icc a b,
      HasDerivWithinAt q₁ (conformalHamiltonianVF lam gradLam (q₁ t)) (Icc a b) t)
    (hq₂ : ∀ t ∈ Icc a b,
      HasDerivWithinAt q₂ (conformalHamiltonianVF lam gradLam (q₂ t)) (Icc a b) t)
    (hinit : q₁ a = q₂ a) :
    ∀ t ∈ Icc a b, q₁ t = q₂ t := by
  have hc₁ : ContinuousOn q₁ (Icc a b) := fun t ht => (hq₁ t ht).continuousWithinAt
  have hc₂ : ContinuousOn q₂ (Icc a b) := fun t ht => (hq₂ t ht).continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂
  let R_big : ℝ := max (max 0 M₁) M₂ + 1
  obtain ⟨K, hK⟩ := conformalHamiltonianVF_lipschitzOn_closedBall hlam_pos hlam_d hgrad_d hDX_cont
    (0 : Phase3D) R_big
  have hmem₁ : ∀ t ∈ Ico a b, q₁ t ∈ Metric.closedBall (0 : Phase3D) R_big := fun t ht => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hM₁ t (Ico_subset_Icc_self ht)
    dsimp only [R_big]; linarith [le_max_right 0 M₁, le_max_left (max 0 M₁) M₂]
  have hmem₂ : ∀ t ∈ Ico a b, q₂ t ∈ Metric.closedBall (0 : Phase3D) R_big := fun t ht => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h2 := hM₂ t (Ico_subset_Icc_self ht)
    dsimp only [R_big]; linarith [le_max_right (max 0 M₁) M₂]
  have hder₁ : ∀ t ∈ Ico a b,
      HasDerivWithinAt q₁ (conformalHamiltonianVF lam gradLam (q₁ t)) (Ici t) t := fun t ht =>
    ((hq₁ t (Ico_subset_Icc_self ht)).mono
      (fun s (hs : s ∈ Icc t b) => ⟨ht.1.trans hs.1, hs.2⟩)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE ht.2)
  have hder₂ : ∀ t ∈ Ico a b,
      HasDerivWithinAt q₂ (conformalHamiltonianVF lam gradLam (q₂ t)) (Ici t) t := fun t ht =>
    ((hq₂ t (Ico_subset_Icc_self ht)).mono
      (fun s (hs : s ∈ Icc t b) => ⟨ht.1.trans hs.1, hs.2⟩)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE ht.2)
  have hdist := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ => conformalHamiltonianVF lam gradLam)
    (s := fun _ => Metric.closedBall (0 : Phase3D) R_big) (δ := 0)
    (fun _ _ => hK) hc₁ hder₁ hmem₁ hc₂ hder₂ hmem₂ (by rw [hinit, dist_self])
  intro t ht
  have hd0 : dist (q₁ t) (q₂ t) ≤ 0 := by simpa using hdist t ht
  exact dist_le_zero.1 hd0

/-- Autonomous flow semigroup `Φ (Φ q t₁) t₂ = Φ q (t₁ + t₂)` for any global conformal Hamiltonian
flow `Φ` of a `C²` positive `λ`. -/
theorem conformal_hamiltonian_flow_semigroup
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {hessLam : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    {Φ : Phase3D → ℝ → Phase3D}
    (hlam_pos : ∀ x, 0 < lam x)
    (hlam_d : ∀ x, HasFDerivAt lam (innerSL ℝ (gradLam x)) x)
    (hgrad_d : ∀ x, HasFDerivAt gradLam (hessLam x) x)
    (hDX_cont : Continuous (conformalHamiltonianJacobian lam gradLam hessLam))
    (hΦ_init : ∀ q : Phase3D, Φ q 0 = q)
    (hΦ_ode : ∀ q : Phase3D, ∀ t : ℝ,
      HasDerivAt (Φ q) (conformalHamiltonianVF lam gradLam (Φ q t)) t)
    (q : Phase3D) (t₁ t₂ : ℝ) :
    Φ (Φ q t₁) t₂ = Φ q (t₁ + t₂) := by
  have hpos : ∀ (q' : Phase3D) (s₁ s₂ : ℝ), 0 ≤ s₂ → Φ (Φ q' s₁) s₂ = Φ q' (s₁ + s₂) := by
    intro q' s₁ s₂ hs₂
    have h1 : ∀ t ∈ Icc (0 : ℝ) s₂,
        HasDerivWithinAt (Φ (Φ q' s₁))
          (conformalHamiltonianVF lam gradLam (Φ (Φ q' s₁) t)) (Icc 0 s₂) t :=
      fun t _ => (hΦ_ode (Φ q' s₁) t).hasDerivWithinAt
    have h2 : ∀ t ∈ Icc (0 : ℝ) s₂,
        HasDerivWithinAt (fun s => Φ q' (s₁ + s))
          (conformalHamiltonianVF lam gradLam (Φ q' (s₁ + t))) (Icc 0 s₂) t := by
      intro t _
      have hshift : HasDerivAt (fun s : ℝ => s₁ + s) 1 t :=
        ((hasDerivAt_const t s₁).add (hasDerivAt_id' t)).congr_deriv (zero_add 1)
      have hcomp := (hΦ_ode q' (s₁ + t)).scomp t hshift
      rw [one_smul] at hcomp
      exact hcomp.hasDerivWithinAt
    exact conformal_hamiltonian_ode_unique_Icc hs₂ hlam_pos hlam_d hgrad_d hDX_cont h1 h2
      (by simp [hΦ_init]) s₂ ⟨hs₂, le_rfl⟩
  rcases le_or_gt 0 t₂ with hge | hlt
  · exact hpos q t₁ t₂ hge
  · have hneg_pos : 0 ≤ -t₂ := by linarith
    have hq1_ode : ∀ t ∈ Icc (0 : ℝ) (-t₂),
        HasDerivWithinAt (fun u => ((Φ (Φ q t₁) (-u)).1, -(Φ (Φ q t₁) (-u)).2))
          (conformalHamiltonianVF lam gradLam
            ((Φ (Φ q t₁) (-t)).1, -(Φ (Φ q t₁) (-t)).2)) (Icc 0 (-t₂)) t := by
      intro t ht
      have htr := conformal_hamiltonian_time_reversal (a := t₂) (b := 0)
        (γ := fun u => (Φ (Φ q t₁) u).1) (p := fun u => (Φ (Φ q t₁) u).2)
        (fun s _ => (hΦ_ode (Φ q t₁) s).hasDerivWithinAt)
      simpa [neg_zero] using htr t (by simpa [neg_zero] using ht)
    have hq2_ode : ∀ t ∈ Icc (0 : ℝ) (-t₂),
        HasDerivWithinAt (fun u => ((Φ q (t₁ - u)).1, -(Φ q (t₁ - u)).2))
          (conformalHamiltonianVF lam gradLam
            ((Φ q (t₁ - t)).1, -(Φ q (t₁ - t)).2)) (Icc 0 (-t₂)) t := by
      intro t ht
      have htr := conformal_hamiltonian_time_reversal (a := t₁ + t₂) (b := t₁)
        (γ := fun u => (Φ q u).1) (p := fun u => (Φ q u).2)
        (fun s _ => (hΦ_ode q s).hasDerivWithinAt)
      have hshift : HasDerivWithinAt (fun u : ℝ => u - t₁) 1 (Icc 0 (-t₂)) t :=
        (((hasDerivAt_id' t).sub (hasDerivAt_const t t₁)).congr_deriv (sub_zero 1)).hasDerivWithinAt
      have hmaps : MapsTo (fun u : ℝ => u - t₁) (Icc 0 (-t₂)) (Icc (-t₁) (-(t₁ + t₂))) :=
        fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hcomp := (htr (t - t₁) (hmaps ht)).scomp t hshift hmaps
      rw [one_smul] at hcomp
      have hfun : (fun u => ((Φ q (-(u - t₁))).1, -(Φ q (-(u - t₁))).2)) =
          (fun u => ((Φ q (t₁ - u)).1, -(Φ q (t₁ - u)).2)) := by
        funext u; rw [neg_sub]
      rw [neg_sub] at hcomp
      exact hfun ▸ hcomp
    have hu := conformal_hamiltonian_ode_unique_Icc hneg_pos hlam_pos hlam_d hgrad_d hDX_cont
      hq1_ode hq2_ode (by simp [hΦ_init]) (-t₂) ⟨hneg_pos, le_rfl⟩
    simp only [neg_neg, sub_neg_eq_add] at hu
    exact Prod.ext (Prod.mk.inj hu).1 (neg_inj.1 (Prod.mk.inj hu).2)

/-- Exact global time-reversal identity `Φ (q.1, -q.2) t = ((Φ q (-t)).1, -(Φ q (-t)).2)` for
ALL `t : ℝ`. -/
theorem conformal_hamiltonian_flow_time_reversal
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {hessLam : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    {Φ : Phase3D → ℝ → Phase3D}
    (hlam_pos : ∀ x, 0 < lam x)
    (hlam_d : ∀ x, HasFDerivAt lam (innerSL ℝ (gradLam x)) x)
    (hgrad_d : ∀ x, HasFDerivAt gradLam (hessLam x) x)
    (hDX_cont : Continuous (conformalHamiltonianJacobian lam gradLam hessLam))
    (hΦ_init : ∀ q : Phase3D, Φ q 0 = q)
    (hΦ_ode : ∀ q : Phase3D, ∀ t : ℝ,
      HasDerivAt (Φ q) (conformalHamiltonianVF lam gradLam (Φ q t)) t)
    (q : Phase3D) (t : ℝ) :
    Φ (q.1, -q.2) t = ((Φ q (-t)).1, -(Φ q (-t)).2) := by
  have hpos : ∀ (q' : Phase3D) (s : ℝ), 0 ≤ s →
      Φ (q'.1, -q'.2) s = ((Φ q' (-s)).1, -(Φ q' (-s)).2) := by
    intro q' s hs
    have htr := conformal_hamiltonian_time_reversal (a := -s) (b := 0)
      (γ := fun u => (Φ q' u).1) (p := fun u => (Φ q' u).2)
      (fun u _ => (hΦ_ode q' u).hasDerivWithinAt)
    have h1 : ∀ u ∈ Icc (0 : ℝ) s,
        HasDerivWithinAt (Φ (q'.1, -q'.2))
          (conformalHamiltonianVF lam gradLam (Φ (q'.1, -q'.2) u)) (Icc 0 s) u :=
      fun u _ => (hΦ_ode (q'.1, -q'.2) u).hasDerivWithinAt
    have h2 : ∀ u ∈ Icc (0 : ℝ) s,
        HasDerivWithinAt (fun v => ((Φ q' (-v)).1, -(Φ q' (-v)).2))
          (conformalHamiltonianVF lam gradLam ((Φ q' (-u)).1, -(Φ q' (-u)).2)) (Icc 0 s) u := by
      intro u hu
      simpa [neg_zero, neg_neg] using htr u (by simpa [neg_zero, neg_neg] using hu)
    exact conformal_hamiltonian_ode_unique_Icc hs hlam_pos hlam_d hgrad_d hDX_cont h1 h2
      (by simp [hΦ_init]) s ⟨hs, le_rfl⟩
  rcases le_or_gt 0 t with hge | hlt
  · exact hpos q t hge
  · have hsemi := conformal_hamiltonian_flow_semigroup hlam_pos hlam_d hgrad_d hDX_cont
      hΦ_init hΦ_ode
    let r : Phase3D := Φ q (-t)
    have hback : Φ (r.1, -r.2) (-t) = (q.1, -q.2) := by
      have h1 := hpos r (-t) (by linarith)
      rw [neg_neg] at h1
      have hr : Φ r t = q := by
        dsimp only [r]; rw [hsemi q (-t) t, neg_add_cancel, hΦ_init]
      rw [hr] at h1
      exact h1
    have hinv := congrArg (fun z : Phase3D => Φ z t) hback
    rw [hsemi (r.1, -r.2) (-t) t, neg_add_cancel, hΦ_init] at hinv
    exact hinv.symm

/-- Exact homogeneous momentum scaling of the conformal Hamiltonian flow:
`Φ (q.1, α • q.2) t = ((Φ q (α * t)).1, α • (Φ q (α * t)).2)` for all `α > 0` and `t ≥ 0`. -/
theorem conformal_hamiltonian_flow_momentum_scale
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {hessLam : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    {Φ : Phase3D → ℝ → Phase3D}
    (hlam_pos : ∀ x, 0 < lam x)
    (hlam_d : ∀ x, HasFDerivAt lam (innerSL ℝ (gradLam x)) x)
    (hgrad_d : ∀ x, HasFDerivAt gradLam (hessLam x) x)
    (hDX_cont : Continuous (conformalHamiltonianJacobian lam gradLam hessLam))
    (hΦ_init : ∀ q : Phase3D, Φ q 0 = q)
    (hΦ_ode : ∀ q : Phase3D, ∀ t : ℝ,
      HasDerivAt (Φ q) (conformalHamiltonianVF lam gradLam (Φ q t)) t)
    (q : Phase3D) {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    Φ (q.1, α • q.2) t = ((Φ q (α * t)).1, α • (Φ q (α * t)).2) := by
  have h1 : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt (Φ (q.1, α • q.2))
        (conformalHamiltonianVF lam gradLam (Φ (q.1, α • q.2) s)) (Icc 0 t) s :=
    fun s _ => (hΦ_ode (q.1, α • q.2) s).hasDerivWithinAt
  have h2 : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt (fun u => ((Φ q (α * u)).1, α • (Φ q (α * u)).2))
        (conformalHamiltonianVF lam gradLam ((Φ q (α * s)).1, α • (Φ q (α * s)).2))
        (Icc 0 t) s := by
    intro s _
    have hmul : HasDerivAt (fun u : ℝ => α * u) α s :=
      ((hasDerivAt_id' s).const_mul α).congr_deriv (mul_one α)
    have hcomp := (hΦ_ode q (α * s)).scomp s hmul
    have hγ_d : HasDerivAt (fun u => (Φ q (α * u)).1)
        ((1 / lam (Φ q (α * s)).1) • (α • (Φ q (α * s)).2)) s := by
      have h := hasDerivAt_phase_fst hcomp
      refine h.congr_deriv ?_
      simp only [conformalHamiltonianVF, Prod.smul_fst, smul_smul, mul_comm]
    have hp_d : HasDerivAt (fun u => α • (Φ q (α * u)).2)
        ((‖α • (Φ q (α * s)).2‖ ^ 2 / (2 * lam (Φ q (α * s)).1 ^ 2)) •
          gradLam (Φ q (α * s)).1) s := by
      have h := (hasDerivAt_phase_snd hcomp).const_smul α
      refine h.congr_deriv ?_
      simp only [conformalHamiltonianVF, Prod.smul_snd, smul_smul, norm_smul,
        Real.norm_of_nonneg hα.le, mul_pow]
      congr 1; ring
    exact (hγ_d.prodMk hp_d).hasDerivWithinAt
  exact conformal_hamiltonian_ode_unique_Icc ht hlam_pos hlam_d hgrad_d hDX_cont h1 h2
    (by simp [hΦ_init]) t ⟨ht, le_rfl⟩

/-- Private forward Grönwall local-Lipschitz bootstrap on `[0, T]`. -/
private theorem conformal_hamiltonian_flow_gronwall_fwd
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {hessLam : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    {Φ : Phase3D → ℝ → Phase3D}
    (hlam_pos : ∀ x, 0 < lam x)
    (hlam_d : ∀ x, HasFDerivAt lam (innerSL ℝ (gradLam x)) x)
    (hgrad_d : ∀ x, HasFDerivAt gradLam (hessLam x) x)
    (hDX_cont : Continuous (conformalHamiltonianJacobian lam gradLam hessLam))
    (hΦ_init : ∀ q : Phase3D, Φ q 0 = q)
    (hΦ_ode : ∀ q : Phase3D, ∀ t : ℝ,
      HasDerivAt (Φ q) (conformalHamiltonianVF lam gradLam (Φ q t)) t)
    (q₀ : Phase3D) {T : ℝ} (hT : 0 ≤ T) :
    ∃ r > 0, ∃ C_lip ≥ 0, ∀ q ∈ Metric.closedBall q₀ r, ∀ t ∈ Icc (0 : ℝ) T,
      ‖Φ q t - Φ q₀ t‖ ≤ C_lip * ‖q - q₀‖ := by
  have hΦ₀_c : ContinuousOn (Φ q₀) (Icc 0 T) :=
    fun t _ => (hΦ_ode q₀ t).continuousAt.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ₀_c
  let R_big : ℝ := max 0 M₀ + 2
  obtain ⟨K, hK⟩ := conformalHamiltonianVF_lipschitzOn_closedBall hlam_pos hlam_d hgrad_d hDX_cont
    (0 : Phase3D) R_big
  let C_lip : ℝ := Real.exp ((K : ℝ) * T)
  have hClip_pos : 0 < C_lip := Real.exp_pos _
  let r : ℝ := 1 / (2 * C_lip)
  have hr_pos : 0 < r := div_pos one_pos (by positivity)
  have hΦ₀_in : ∀ t ∈ Icc (0 : ℝ) T, ‖Φ q₀ t‖ ≤ max 0 M₀ := fun t ht =>
    (hM₀ t ht).trans (le_max_right 0 M₀)
  refine ⟨r, hr_pos, C_lip, hClip_pos.le, fun q hq => ?_⟩
  have hqr : ‖q - q₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq
  have hstay : ∀ t ∈ Icc (0 : ℝ) T, ‖Φ q t - Φ q₀ t‖ ≤ 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁I, ht₁⟩ := hnot
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) T | 1 ≤ ‖Φ q t - Φ q₀ t‖}
    have hdiff_c : ContinuousOn (fun s => ‖Φ q s - Φ q₀ s‖) (Icc 0 T) :=
      continuous_norm.continuousOn.comp
        (fun s _ => ((hΦ_ode q s).continuousAt.sub (hΦ_ode q₀ s).continuousAt).continuousWithinAt)
        (mapsTo_univ _ _)
    have hS_cpt : IsCompact S := isCompact_Icc.of_isClosed_subset
      (hdiff_c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) (fun _ h => h.1)
    obtain ⟨t₀, ht₀S, ht₀_min⟩ := hS_cpt.exists_isMinOn ⟨t₁, ht₁I, ht₁.le⟩
      (f := fun s : ℝ => s) continuousOn_id
    have ht₀I : t₀ ∈ Icc (0 : ℝ) T := ht₀S.1
    have ht₀_ge : 1 ≤ ‖Φ q t₀ - Φ q₀ t₀‖ := ht₀S.2
    have ht₀_pos : 0 < t₀ := by
      rcases eq_or_lt_of_le ht₀I.1 with h0 | hp
      · exfalso
        rw [← h0, hΦ_init, hΦ_init] at ht₀_ge
        have h1 : 1 ≤ C_lip := Real.one_le_exp (mul_nonneg K.coe_nonneg hT)
        have : r ≤ 1 / 2 := by
          dsimp only [r]; rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
        linarith
      · exact hp
    have hmem_q : ∀ s ∈ Ico (0 : ℝ) t₀, Φ q s ∈ Metric.closedBall (0 : Phase3D) R_big := by
      intro s hs
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖Φ q s - Φ q₀ s‖ ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hle : t₀ ≤ s := ht₀_min ⟨⟨hs.1, hs.2.le.trans ht₀I.2⟩, hgt.le⟩
        linarith [hs.2]
      have h2 := hΦ₀_in s ⟨hs.1, hs.2.le.trans ht₀I.2⟩
      have htri := norm_le_norm_sub_add (Φ q s) (Φ q₀ s)
      dsimp only [R_big]; linarith
    have hmem_q₀ : ∀ s ∈ Ico (0 : ℝ) t₀, Φ q₀ s ∈ Metric.closedBall (0 : Phase3D) R_big := by
      intro s hs
      rw [Metric.mem_closedBall, dist_zero_right]
      have h2 := hΦ₀_in s ⟨hs.1, hs.2.le.trans ht₀I.2⟩
      dsimp only [R_big]; linarith
    have hgron := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ => conformalHamiltonianVF lam gradLam)
      (s := fun _ => Metric.closedBall (0 : Phase3D) R_big) (δ := ‖q - q₀‖)
      (fun _ _ => hK)
      (fun s _ => (hΦ_ode q s).continuousAt.continuousWithinAt)
      (fun s _ => (hΦ_ode q s).hasDerivWithinAt) hmem_q
      (fun s _ => (hΦ_ode q₀ s).continuousAt.continuousWithinAt)
      (fun s _ => (hΦ_ode q₀ s).hasDerivWithinAt) hmem_q₀
      (by rw [hΦ_init, hΦ_init, dist_eq_norm])
      t₀ ⟨ht₀I.1, le_rfl⟩
    rw [dist_eq_norm, sub_zero] at hgron
    have hexp : Real.exp ((K : ℝ) * t₀) ≤ C_lip :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht₀I.2 K.coe_nonneg)
    have hhalf : ‖Φ q t₀ - Φ q₀ t₀‖ ≤ 1 / 2 := by
      calc ‖Φ q t₀ - Φ q₀ t₀‖ ≤ ‖q - q₀‖ * Real.exp ((K : ℝ) * t₀) := hgron
        _ ≤ r * C_lip := mul_le_mul hqr hexp (Real.exp_pos _).le hr_pos.le
        _ = 1 / 2 := by dsimp only [r]; field_simp [hClip_pos.ne']
    linarith
  intro t ht
  have hmem_q : ∀ s ∈ Ico (0 : ℝ) T, Φ q s ∈ Metric.closedBall (0 : Phase3D) R_big := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri := norm_le_norm_sub_add (Φ q s) (Φ q₀ s)
    have h1 := hstay s (Ico_subset_Icc_self hs)
    have h2 := hΦ₀_in s (Ico_subset_Icc_self hs)
    dsimp only [R_big]; linarith
  have hmem_q₀ : ∀ s ∈ Ico (0 : ℝ) T, Φ q₀ s ∈ Metric.closedBall (0 : Phase3D) R_big := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    have h2 := hΦ₀_in s (Ico_subset_Icc_self hs)
    dsimp only [R_big]; linarith
  have hgron := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ => conformalHamiltonianVF lam gradLam)
    (s := fun _ => Metric.closedBall (0 : Phase3D) R_big) (δ := ‖q - q₀‖)
    (fun _ _ => hK)
    (fun s _ => (hΦ_ode q s).continuousAt.continuousWithinAt)
    (fun s _ => (hΦ_ode q s).hasDerivWithinAt) hmem_q
    (fun s _ => (hΦ_ode q₀ s).continuousAt.continuousWithinAt)
    (fun s _ => (hΦ_ode q₀ s).hasDerivWithinAt) hmem_q₀
    (by rw [hΦ_init, hΦ_init, dist_eq_norm])
    t ht
  rw [dist_eq_norm, sub_zero] at hgron
  have hexp : Real.exp ((K : ℝ) * t) ≤ C_lip :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)
  calc ‖Φ q t - Φ q₀ t‖ ≤ ‖q - q₀‖ * Real.exp ((K : ℝ) * t) := hgron
    _ ≤ ‖q - q₀‖ * C_lip := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
    _ = C_lip * ‖q - q₀‖ := mul_comm _ _

/-- **Automatic Grönwall Local-Lipschitz Bootstrap + `C¹` Flow Dependence + Liouville Unimodularity
+ Autonomous Tangency `J₀ (X q₀) = X (Φ q₀ t₀)`:**
Requires ZERO `C_lip` hypothesis — derives local Lipschitz dependence directly from `C²` regularity
of `λ` via `conformal_hamiltonian_flow_gronwall_fwd`, then invokes `#1509` for `HasFDerivAt`,
`det J₀ = 1`, and joint `(q, t)` differentiability! -/
theorem conformal_hamiltonian_flow_local_lipschitz_and_C1
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {hessLam : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    {Φ : Phase3D → ℝ → Phase3D}
    (hlam_pos : ∀ x, 0 < lam x)
    (hlam_d : ∀ x, HasFDerivAt lam (innerSL ℝ (gradLam x)) x)
    (hgrad_d : ∀ x, HasFDerivAt gradLam (hessLam x) x)
    (hDX_cont : Continuous (conformalHamiltonianJacobian lam gradLam hessLam))
    (hΦ_init : ∀ q : Phase3D, Φ q 0 = q)
    (hΦ_ode : ∀ q : Phase3D, ∀ t : ℝ,
      HasDerivAt (Φ q) (conformalHamiltonianVF lam gradLam (Φ q t)) t)
    (q₀ : Phase3D) {T : ℝ} (hT : 0 ≤ T) :
    (∃ r > 0, ∃ C_lip ≥ 0, ∀ q ∈ Metric.closedBall q₀ r, ∀ t ∈ Icc (0 : ℝ) T,
      ‖Φ q t - Φ q₀ t‖ ≤ C_lip * ‖q - q₀‖) ∧
    (∃ J : ℝ → (Phase3D →L[ℝ] Phase3D),
      ∀ t ∈ Icc (0 : ℝ) T,
        HasFDerivAt (fun p => Φ p t) (J t) q₀ ∧
        LinearMap.det (J t).toLinearMap = 1 ∧
        (J t) (conformalHamiltonianVF lam gradLam q₀) =
          conformalHamiltonianVF lam gradLam (Φ q₀ t) ∧
        HasFDerivAt (fun z : Phase3D × ℝ => Φ z.1 z.2)
          ((J t).comp (ContinuousLinearMap.fst ℝ Phase3D ℝ) +
            (ContinuousLinearMap.snd ℝ Phase3D ℝ).smulRight
              (conformalHamiltonianVF lam gradLam (Φ q₀ t))) (q₀, t)) := by
  obtain ⟨r, hr_pos, C_lip, hClip_nn, hlip⟩ := conformal_hamiltonian_flow_gronwall_fwd
    hlam_pos hlam_d hgrad_d hDX_cont hΦ_init hΦ_ode q₀ hT
  refine ⟨⟨r, hr_pos, C_lip, hClip_nn, hlip⟩, ?_⟩
  have hsingle := nonradial_conformal_hamiltonian_flow_C1_and_liouville_3D
    (s := ({q₀} : Set Phase3D)) (measurableSet_singleton q₀) hT hClip_nn
    hlam_pos hlam_d hgrad_d hDX_cont
    (fun q hq => by
      rw [Set.mem_singleton_iff.1 hq]
      exact ⟨r, hr_pos, fun p _ => hΦ_init p,
        fun p _ t _ => (hΦ_ode p t).hasDerivWithinAt, hlip⟩)
    (fun _ _ => Set.injOn_singleton _ q₀)
  obtain ⟨Jall, hJ_spec, _⟩ := hsingle
  have hsemi := conformal_hamiltonian_flow_semigroup hlam_pos hlam_d hgrad_d hDX_cont hΦ_init hΦ_ode
  have htrev := conformal_hamiltonian_flow_time_reversal hlam_pos hlam_d hgrad_d hDX_cont
    hΦ_init hΦ_ode
  have hX_cont : Continuous (conformalHamiltonianVF lam gradLam) :=
    continuous_iff_continuousAt.2 fun q =>
      (conformalHamiltonianVF_hasFDerivAt (hlam_pos q.1) (hlam_d q.1) (hgrad_d q.1)).continuousAt
  -- Joint continuity near `(q₀, t)` via forward + backward Grönwall bootstrap on `[-1, T + 1]`
  obtain ⟨rf, hrf_pos, Cf, hCf_nn, hfwd⟩ := conformal_hamiltonian_flow_gronwall_fwd
    hlam_pos hlam_d hgrad_d hDX_cont hΦ_init hΦ_ode q₀ (by linarith : (0 : ℝ) ≤ T + 1)
  obtain ⟨rb, hrb_pos, Cb, hCb_nn, hbwd_raw⟩ := conformal_hamiltonian_flow_gronwall_fwd
    hlam_pos hlam_d hgrad_d hDX_cont hΦ_init hΦ_ode (q₀.1, -q₀.2) zero_le_one
  let ρ : ℝ := min rf rb
  let C_loc : ℝ := max Cf Cb
  have hρ_pos : 0 < ρ := lt_min hrf_pos hrb_pos
  have hCloc_nn : 0 ≤ C_loc := le_trans hCf_nn (le_max_left _ _)
  have hnorm_neg : ∀ z₁ z₂ : Phase3D, ‖(z₁.1, -z₁.2) - (z₂.1, -z₂.2)‖ = ‖z₁ - z₂‖ := by
    intro z₁ z₂
    rw [Prod.norm_def, Prod.norm_def]
    have h2 : ‖-z₁.2 - -z₂.2‖ = ‖z₁.2 - z₂.2‖ := by
      rw [show -z₁.2 - -z₂.2 = -(z₁.2 - z₂.2) by abel, norm_neg]
    exact congrArg (max ‖z₁.1 - z₂.1‖) h2
  have hCloc : ∀ q ∈ Metric.closedBall q₀ ρ, ∀ s ∈ Icc (-1 : ℝ) (T + 1),
      ‖Φ q s - Φ q₀ s‖ ≤ C_loc * ‖q - q₀‖ := by
    intro q hq s hs
    rcases le_or_gt 0 s with hs0 | hs0
    · have h1 := hfwd q (Metric.closedBall_subset_closedBall (min_le_left _ _) hq) s ⟨hs0, hs.2⟩
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · have hq_rev : (q.1, -q.2) ∈ Metric.closedBall (q₀.1, -q₀.2) rb := by
        rw [Metric.mem_closedBall, dist_eq_norm, hnorm_neg]
        exact (Metric.mem_closedBall.1
          (Metric.closedBall_subset_closedBall (min_le_right _ _) hq))
      have h1 := hbwd_raw (q.1, -q.2) hq_rev (-s) ⟨by linarith, by linarith [hs.1]⟩
      rw [htrev q (-s), htrev q₀ (-s), neg_neg, hnorm_neg, hnorm_neg] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  refine ⟨Jall q₀, fun t ht => ?_⟩
  have hJt := hJ_spec q₀ (Set.mem_singleton q₀) t ht
  have htang : (Jall q₀ t) (conformalHamiltonianVF lam gradLam q₀) =
      conformalHamiltonianVF lam gradLam (Φ q₀ t) := by
    have hcomp_l : HasDerivAt (fun s => Φ (Φ q₀ s) t)
        ((Jall q₀ t) (conformalHamiltonianVF lam gradLam q₀)) 0 := by
      have h0 := hΦ_ode q₀ 0
      rw [hΦ_init] at h0
      have hfd0 : HasFDerivAt (fun p => Φ p t) (Jall q₀ t) (Φ q₀ 0) := by
        simpa [hΦ_init] using hJt.1
      exact hfd0.comp_hasDerivAt 0 h0
    have hcomp_r : HasDerivAt (fun s => Φ q₀ (s + t))
        (conformalHamiltonianVF lam gradLam (Φ q₀ t)) 0 := by
      have hsh : HasDerivAt (fun s : ℝ => s + t) 1 0 :=
        ((hasDerivAt_id' (0 : ℝ)).add (hasDerivAt_const (0 : ℝ) t)).congr_deriv (add_zero 1)
      have hc := (hΦ_ode q₀ (0 + t)).scomp 0 hsh
      rw [one_smul, zero_add] at hc
      exact hc
    have hfun : (fun s => Φ (Φ q₀ s) t) = (fun s => Φ q₀ (s + t)) :=
      funext fun s => hsemi q₀ s t
    rw [hfun] at hcomp_l
    exact hcomp_l.unique hcomp_r
  have hcont_at : ContinuousAt (fun z : Phase3D × ℝ => Φ z.1 z.2) (q₀, t) := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δt, hδt_pos, hδt⟩ := Metric.continuousAt_iff.1 (hΦ_ode q₀ t).continuousAt (ε / 2)
      (half_pos hε)
    let δ : ℝ := min (min ρ 1) (min δt (ε / (2 * (C_loc + 1))))
    refine ⟨δ, lt_min (lt_min hρ_pos one_pos) (lt_min hδt_pos (div_pos hε (by positivity))), ?_⟩
    intro z hz
    rw [Prod.dist_eq, max_lt_iff] at hz
    have hzq : z.1 ∈ Metric.closedBall q₀ ρ := by
      rw [Metric.mem_closedBall]
      exact hz.1.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hzs : z.2 ∈ Icc (-1 : ℝ) (T + 1) := by
      have h1 : |z.2 - t| < 1 := by
        simpa [Real.dist_eq] using hz.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      rw [abs_lt] at h1
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 : ‖Φ z.1 z.2 - Φ q₀ z.2‖ ≤ C_loc * ‖z.1 - q₀‖ := hCloc z.1 hzq z.2 hzs
    have h2 : ‖Φ q₀ z.2 - Φ q₀ t‖ < ε / 2 := by
      simpa [dist_eq_norm] using hδt (hz.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have h3 : C_loc * ‖z.1 - q₀‖ < ε / 2 := by
      have hzq_lt : ‖z.1 - q₀‖ < ε / (2 * (C_loc + 1)) := by
        simpa [dist_eq_norm] using hz.1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hlt : (C_loc + 1) * ‖z.1 - q₀‖ < ε / 2 := by
        calc (C_loc + 1) * ‖z.1 - q₀‖
            < (C_loc + 1) * (ε / (2 * (C_loc + 1))) :=
              mul_lt_mul_of_pos_left hzq_lt (by positivity)
          _ = ε / 2 := by field_simp [(by positivity : C_loc + 1 ≠ 0)]
      nlinarith [norm_nonneg (z.1 - q₀)]
    rw [dist_eq_norm]
    calc ‖Φ z.1 z.2 - Φ q₀ t‖
        = ‖(Φ z.1 z.2 - Φ q₀ z.2) + (Φ q₀ z.2 - Φ q₀ t)‖ := by abel_nf
      _ ≤ ‖Φ z.1 z.2 - Φ q₀ z.2‖ + ‖Φ q₀ z.2 - Φ q₀ t‖ := norm_add_le _ _
      _ < ε := by linarith
  -- Shift time by +1 so `t + 1 ∈ Ioo 0 (T + 2)` for `#1509` `ode_flow_hasFDerivAt_joint`.
  let Φ_sh : Phase3D → ℝ → Phase3D := fun q s => Φ q (s - 1)
  have hsh_ode : ∀ q ∈ Metric.closedBall q₀ ρ, ∀ s ∈ Icc (0 : ℝ) (T + 2),
      HasDerivWithinAt (Φ_sh q) (conformalHamiltonianVF lam gradLam (Φ_sh q s))
        (Icc 0 (T + 2)) s := by
    intro q _ s _
    have hsub : HasDerivAt (fun u : ℝ => u - 1) 1 s :=
      ((hasDerivAt_id' s).sub (hasDerivAt_const s (1 : ℝ))).congr_deriv (sub_zero 1)
    have hc := (hΦ_ode q (s - 1)).scomp s hsub
    rw [one_smul] at hc
    exact hc.hasDerivWithinAt
  have hsh_cont : ContinuousAt (fun z : Phase3D × ℝ =>
      conformalHamiltonianVF lam gradLam (Φ_sh z.1 z.2)) (q₀, t + 1) := by
    have hmap : ContinuousAt (fun z : Phase3D × ℝ => (z.1, z.2 - 1)) (q₀, t + 1) :=
      (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousAt
    have hcomp_Φ : ContinuousAt (fun z : Phase3D × ℝ => Φ_sh z.1 z.2) (q₀, t + 1) :=
      ContinuousAt.comp (g := fun z : Phase3D × ℝ => Φ z.1 z.2)
        (by simpa [add_sub_cancel_right] using hcont_at) hmap
    exact ContinuousAt.comp hX_cont.continuousAt hcomp_Φ
  have hsh_space : HasFDerivAt (fun p => Φ_sh p (t + 1)) (Jall q₀ t) q₀ := by
    simpa [Φ_sh, add_sub_cancel_right] using hJt.1
  have hjoint_sh := ode_flow_hasFDerivAt_joint (T := T + 2) (t₀ := t + 1) hρ_pos
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ hsh_ode hsh_space hsh_cont
  have hadd1 : HasFDerivAt (fun z : Phase3D × ℝ => (z.1, z.2 + 1))
      (ContinuousLinearMap.id ℝ (Phase3D × ℝ)) (q₀, t) := by
    have h1 := hasFDerivAt_fst (𝕜 := ℝ) (E := Phase3D) (F := ℝ) (p := (q₀, t))
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := Phase3D) (F := ℝ) (p := (q₀, t))).add_const (1 : ℝ)
    convert h1.prodMk h2 using 1
    refine ContinuousLinearMap.ext fun z => ?_
    rfl
  have hjoint : HasFDerivAt (fun z : Phase3D × ℝ => Φ z.1 z.2)
      ((Jall q₀ t).comp (ContinuousLinearMap.fst ℝ Phase3D ℝ) +
        (ContinuousLinearMap.snd ℝ Phase3D ℝ).smulRight
          (conformalHamiltonianVF lam gradLam (Φ q₀ t))) (q₀, t) := by
    have h1 := hjoint_sh.comp (q₀, t) hadd1
    rw [ContinuousLinearMap.comp_id] at h1
    simp only [Φ_sh, add_sub_cancel_right] at h1
    convert h1 using 1
    funext ⟨q, s⟩; simp
  exact ⟨hJt.1, hJt.2, htang, hjoint⟩

/-- Exact Fréchet derivative of `x : EuclideanSpace ℝ (Fin 3) ↦ stereoSphere R (x 0) (x 1)`. -/
theorem stereoSphere_coord_hasFDerivAt (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    let s : ℝ := 2 * R / stereoDenom (x 0) (x 1)
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (coordProj3 0).smulRight (s • stereoU₁ (x 0) (x 1)) +
        (coordProj3 1).smulRight (s • stereoU₂ (x 0) (x 1))
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => stereoSphere R (y 0) (y 1)) L x := by
  intro s L
  have hD_ne : stereoDenom (x 0) (x 1) ≠ 0 := (stereoDenom_pos (x 0) (x 1)).ne'
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y 0) (coordProj3 0) x :=
    (coordProj3 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y 1) (coordProj3 1) x :=
    (coordProj3 1).hasFDerivAt
  have hD_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => stereoDenom (y 0) (y 1))
      ((2 * x 0) • coordProj3 0 + (2 * x 1) • coordProj3 1) x := by
    unfold stereoDenom
    have h0sq := hp0.pow 2
    have h1sq := hp1.pow 2
    convert ((hasFDerivAt_const (1 : ℝ) x).add h0sq).add h1sq using 1
    ext v; simp [coordProj3_apply, smul_eq_mul]
  have hD_inv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => (stereoDenom (y 0) (y 1))⁻¹)
      ((-((stereoDenom (x 0) (x 1)) ^ 2)⁻¹) •
        ((2 * x 0) • coordProj3 0 + (2 * x 1) • coordProj3 1)) x :=
    (hasDerivAt_inv hD_ne).comp_hasFDerivAt x hD_fd
  have hcoord : ∀ i : Fin 3,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => (stereoSphere R (y 0) (y 1)) i)
        ((coordProj3 i).comp L) x := by
    intro i
    fin_cases i
    · have hnum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => R * (2 * y 0))
          ((2 * R) • coordProj3 0) x := by
        convert (hp0.const_mul 2).const_mul R using 1
        ext v; simp [coordProj3_apply, smul_eq_mul]; ring
      have hdiv := hnum.mul hD_inv
      convert hdiv using 1
      · funext y
        simp [stereoSphere, stereoNormal, div_eq_mul_inv]; ring
      · refine ContinuousLinearMap.ext fun v => ?_
        simp [L, s, stereoU₁, stereoU₂, coordProj3_apply]
        dsimp only [stereoDenom] at hD_ne ⊢
        field_simp [hD_ne]; ring
    · have hnum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => R * (2 * y 1))
          ((2 * R) • coordProj3 1) x := by
        convert (hp1.const_mul 2).const_mul R using 1
        ext v; simp [coordProj3_apply, smul_eq_mul]; ring
      have hdiv := hnum.mul hD_inv
      convert hdiv using 1
      · funext y
        simp [stereoSphere, stereoNormal, div_eq_mul_inv]; ring
      · refine ContinuousLinearMap.ext fun v => ?_
        simp [L, s, stereoU₁, stereoU₂, coordProj3_apply]
        dsimp only [stereoDenom] at hD_ne ⊢
        field_simp [hD_ne]; ring
    · have hnum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => R * (y 0 ^ 2 + y 1 ^ 2 - 1))
          ((2 * R * x 0) • coordProj3 0 + (2 * R * x 1) • coordProj3 1) x := by
        convert (((hp0.pow 2).add (hp1.pow 2)).sub (hasFDerivAt_const (1 : ℝ) x)).const_mul R
          using 1
        ext v; simp [coordProj3_apply, smul_eq_mul]; ring
      have hdiv := hnum.mul hD_inv
      convert hdiv using 1
      · funext y
        simp [stereoSphere, stereoNormal, div_eq_mul_inv]; ring
      · refine ContinuousLinearMap.ext fun v => ?_
        simp [L, s, stereoU₁, stereoU₂, coordProj3_apply]
        dsimp only [stereoDenom] at hD_ne ⊢
        field_simp [hD_ne]; ring
  have hpi := hasFDerivAt_pi.2 hcoord
  have hcomp := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  convert hcomp using 1
  · funext y; ext i; rfl
  · refine ContinuousLinearMap.ext fun v => ?_
    ext i; rfl

/-- Exact partial derivative of `u ↦ stereoSphere R u v`:
`(2 * R / stereoDenom u v) • stereoU₁ u v`. -/
theorem stereoSphere_hasDerivAt_u (R u v : ℝ) :
    HasDerivAt (fun u' => stereoSphere R u' v)
      ((2 * R / stereoDenom u v) • stereoU₁ u v) u := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![u, v, 0]
  have hline : HasDerivAt
      (fun u' : ℝ => x₀ + (u' - u) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) u := by
    have hsub : HasDerivAt (fun u' : ℝ => u' - u) 1 u :=
      ((hasDerivAt_id' u).sub (hasDerivAt_const u u)).congr_deriv (sub_zero 1)
    have h := (hasDerivAt_const u x₀).add
      (hsub.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
    rw [zero_add, one_smul] at h
    exact h
  have hfd := stereoSphere_coord_hasFDerivAt R x₀
  have hpt : x₀ + (u - u) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = x₀ := by simp
  rw [← hpt] at hfd
  have hcomp := hfd.comp_hasDerivAt u hline
  convert hcomp using 1
  · funext u'
    dsimp only [Function.comp_apply]
    have h0 : (x₀ + (u' - u) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = u' := by
      simp [x₀]
    have h1 : (x₀ + (u' - u) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = v := by
      simp [x₀]
    rw [h0, h1]
  · simp [x₀, coordProj3_apply]

/-- Exact partial derivative of `v ↦ stereoSphere R u v`:
`(2 * R / stereoDenom u v) • stereoU₂ u v`. -/
theorem stereoSphere_hasDerivAt_v (R u v : ℝ) :
    HasDerivAt (fun v' => stereoSphere R u v')
      ((2 * R / stereoDenom u v) • stereoU₂ u v) v := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![u, v, 0]
  have hline : HasDerivAt
      (fun v' : ℝ => x₀ + (v' - v) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) v := by
    have hsub : HasDerivAt (fun v' : ℝ => v' - v) 1 v :=
      ((hasDerivAt_id' v).sub (hasDerivAt_const v v)).congr_deriv (sub_zero 1)
    have h := (hasDerivAt_const v x₀).add
      (hsub.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
    rw [zero_add, one_smul] at h
    exact h
  have hfd := stereoSphere_coord_hasFDerivAt R x₀
  have hpt : x₀ + (v - v) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = x₀ := by simp
  rw [← hpt] at hfd
  have hcomp := hfd.comp_hasDerivAt v hline
  convert hcomp using 1
  · funext v'
    dsimp only [Function.comp_apply]
    have h0 : (x₀ + (v' - v) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = u := by
      simp [x₀]
    have h1 : (x₀ + (v' - v) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = v' := by
      simp [x₀]
    rw [h0, h1]
  · simp [x₀, coordProj3_apply]

/-- **Exact `stereoFlowBoxMap` Fréchet Derivative & Discharged `6 × 6` Jacobian Determinant:**
For any `C²` positive `λ` and global conformal Hamiltonian flow `Φ`, at EVERY `z : Phase3D` with
`0 ≤ z.1 2`, `stereoFlowBoxMap R Φ` is Fréchet differentiable at `z` with derivative `DΨ z`
whose determinant satisfies:
`|LinearMap.det (DΨ z).toLinearMap| = stereoFluxWeight R lam (splitPhase3D z).1`!
(Completely discharges `hΨ_d` and `hdet` in `#1511`!) -/
theorem stereoFlowBoxMap_hasFDerivAt_and_det_3D
    {R : ℝ} {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {hessLam : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    {Φ : Phase3D → ℝ → Phase3D} (hR : 0 < R)
    (hlam_pos : ∀ x, 0 < lam x)
    (hlam_d : ∀ x, HasFDerivAt lam (innerSL ℝ (gradLam x)) x)
    (hgrad_d : ∀ x, HasFDerivAt gradLam (hessLam x) x)
    (hDX_cont : Continuous (conformalHamiltonianJacobian lam gradLam hessLam))
    (hΦ_init : ∀ q : Phase3D, Φ q 0 = q)
    (hΦ_ode : ∀ q : Phase3D, ∀ t : ℝ,
      HasDerivAt (Φ q) (conformalHamiltonianVF lam gradLam (Φ q t)) t)
    (z : Phase3D) (ht : 0 ≤ z.1 2) :
    ∃ DΨz : Phase3D →L[ℝ] Phase3D,
      HasFDerivAt (stereoFlowBoxMap R Φ) DΨz z ∧
      |LinearMap.det DΨz.toLinearMap| = stereoFluxWeight R lam (splitPhase3D z).1 := by
  let u : ℝ := z.1 0
  let v : ℝ := z.1 1
  let t : ℝ := z.1 2
  let x₀ : EuclideanSpace ℝ (Fin 3) := stereoSphere R u v
  let q₀ : Phase3D := (x₀, z.2)
  obtain ⟨_, hJ⟩ := conformal_hamiltonian_flow_local_lipschitz_and_C1 hlam_pos hlam_d hgrad_d
    hDX_cont hΦ_init hΦ_ode q₀ ht
  obtain ⟨J, hJ_spec⟩ := hJ
  obtain ⟨_, hJ_det, hJ_tang, hΦ_joint⟩ := hJ_spec t ⟨ht, le_rfl⟩
  let s : ℝ := 2 * R / stereoDenom u v
  let Lx : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (coordProj3 0).smulRight (s • stereoU₁ u v) + (coordProj3 1).smulRight (s • stereoU₂ u v)
  have hLx_d : HasFDerivAt (fun w : Phase3D => stereoSphere R (w.1 0) (w.1 1))
      (Lx.comp (ContinuousLinearMap.fst ℝ _ _)) z :=
    (stereoSphere_coord_hasFDerivAt R z.1).comp z (hasFDerivAt_fst (𝕜 := ℝ))
  have hq_d : HasFDerivAt (fun w : Phase3D => (stereoSphere R (w.1 0) (w.1 1), w.2))
      ((Lx.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)) z :=
    hLx_d.prodMk (hasFDerivAt_snd (𝕜 := ℝ))
  have ht_d : HasFDerivAt (fun w : Phase3D => w.1 2)
      ((coordProj3 2).comp (ContinuousLinearMap.fst ℝ _ _)) z :=
    (coordProj3 2).hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ))
  have hcomp := hΦ_joint.comp z (hq_d.prodMk ht_d)
  let X₀ : Phase3D := conformalHamiltonianVF lam gradLam q₀
  let B_init : Phase3D →L[ℝ] Phase3D :=
    ((Lx.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)) +
      ((coordProj3 2).comp (ContinuousLinearMap.fst ℝ _ _)).smulRight X₀
  have hD_eq :
      ((J t).comp (ContinuousLinearMap.fst ℝ Phase3D ℝ) +
        (ContinuousLinearMap.snd ℝ Phase3D ℝ).smulRight
          (conformalHamiltonianVF lam gradLam (Φ q₀ t))).comp
        (((Lx.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)).prod
          ((coordProj3 2).comp (ContinuousLinearMap.fst ℝ _ _))) =
      (J t).comp B_init := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [B_init, X₀, ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, hJ_tang]
  rw [hD_eq] at hcomp
  refine ⟨(J t).comp B_init, hcomp, ?_⟩
  let C_t : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => if j = 2 then X₀.2 i else 0
  have hB_mat : phaseMat6D B_init = stereoFlowBoxInitMatrix R u v z.2 (lam x₀) C_t := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [B_init, Lx, s, X₀, C_t, phaseMat6D_apply, phaseCoord6D, phaseSpaceBasis6D,
        stereoFlowBoxInitMatrix, flowBoxSpatialBlock, conformalHamiltonianVF,
        Matrix.fromBlocks, coordProj3_apply, PiLp.smul_apply, smul_eq_mul,
        x₀, u, v, q₀]
  have hM_det : |(phaseMat6D (J t)).det| = 1 := by
    rw [phaseMat6D_det, hJ_det, abs_one]
  rw [← phaseMat6D_det, phaseMat6D_comp, hB_mat]
  have hdet := det_stereoFlowBox_jacobian_3D (u := u) (v := v) (p := z.2) (C := C_t)
    hR (hlam_pos x₀) hM_det
  rw [hdet, splitPhase3D_apply]
  simp only [stereoFluxWeight, x₀, u, v]
  rfl

/-! ## Section 2: Concrete Exit Time, Global Measurability, Backward Escape & Assembled Santaló -/

/-- Open inward boundary phase-space predicate for a `C²` conformal metric `λ` on `B_R`. -/
def isInwardPhase (R : ℝ) (lam : EuclideanSpace ℝ (Fin 3) → ℝ) (q : Phase3D) : Prop :=
  ‖q.1‖ = R ∧ inner ℝ q.2 q.1 < 0 ∧ 0 < ‖q.2‖ ∧ ‖q.2‖ < √(lam q.1)

open Classical in
/-- Concrete non-radial boundary exit time `τ(q)` on `isInwardPhase R lam` (requiring the trajectory
to stay in `closedBall 0 R` on `[0, τ]` and hit `sphere 0 R` at `τ`, and returning `0` outside
`isInwardPhase R lam` so `w ↦ nonradialExitTime R lam Φ (stereoSphere R (w.1 0) (w.1 1), w.2)` is
globally measurable on `StereoBase5D`). -/
noncomputable def nonradialExitTime (R : ℝ) (lam : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Φ : Phase3D → ℝ → Phase3D) (q : Phase3D) : ℝ :=
  if h : isInwardPhase R lam q ∧
      ∃ τ > 0, (∀ t ∈ Icc (0 : ℝ) τ, ‖(Φ q t).1‖ ≤ R) ∧ ‖(Φ q τ).1‖ = R
  then h.2.choose else 0

/-- **Existence, Uniqueness, Strict Interior Convexity & Strict Outward Transversality of
`nonradialExitTime`:**
Under non-radial Herglotz convexity `c_H ≤ nonradialHerglotzFactor lam gradLam x` on `B_R`,
EVERY inward point `q ∈ isInwardPhase R lam` has a unique positive exit time `τ = nonradialExitTime`
with `‖(Φ q t).1‖ < R` on `(0, τ)` and `0 < ⟨(Φ q τ).1, (Φ q τ).2⟩`! -/
theorem nonradialExitTime_spec_3D
    {R c_H : ℝ} {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Φ : Phase3D → ℝ → Phase3D}
    (hR : 0 < R) (hcH : 0 < c_H)
    (hlam_pos : ∀ x, 0 < lam x)
    (hlam_d : ∀ x, HasFDerivAt lam (innerSL ℝ (gradLam x)) x)
    (hherg : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      c_H ≤ nonradialHerglotzFactor lam gradLam x)
    (hΦ_init : ∀ q : Phase3D, Φ q 0 = q)
    (hΦ_ode : ∀ q : Phase3D, ∀ t : ℝ,
      HasDerivAt (Φ q) (conformalHamiltonianVF lam gradLam (Φ q t)) t)
    {q : Phase3D} (hq : isInwardPhase R lam q) :
    let τ := nonradialExitTime R lam Φ q
    0 < τ ∧
    ‖(Φ q τ).1‖ = R ∧
    (∀ t ∈ Ioo (0 : ℝ) τ, ‖(Φ q t).1‖ < R) ∧
    0 < inner ℝ (Φ q τ).1 (Φ q τ).2 ∧
    (∀ τ' > 0, (∀ t ∈ Icc (0 : ℝ) τ', ‖(Φ q t).1‖ ≤ R) → ‖(Φ q τ').1‖ = R → τ' = τ) := by
  have hlam_c : Continuous lam :=
    continuous_iff_continuousAt.2 fun x => (hlam_d x).continuousAt
  obtain ⟨Λ₀, hΛ₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
    |>.exists_bound_of_continuousOn hlam_c.continuousOn
  let Λ_max : ℝ := max 1 Λ₀
  have hΛ_pos : 0 < Λ_max := by positivity
  have hlam_hi : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, lam x ≤ Λ_max :=
    fun x hx => (le_abs_self _).trans ((hΛ₀ x hx).trans (le_max_right 1 Λ₀))
  have hE₀_pos : 0 < conformalHamiltonian lam (Φ q 0) := by
    rw [hΦ_init, conformalHamiltonian]
    exact mul_pos (div_pos one_pos (mul_pos two_pos (hlam_pos q.1))) (sq_pos_of_pos hq.2.2.1)
  have hlam_along : ∀ (T : ℝ), ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s => lam (Φ q s).1)
        (inner ℝ (gradLam (Φ q t).1) ((1 / lam (Φ q t).1) • (Φ q t).2)) (Icc 0 T) t := by
    intro T t _
    have hγ_d : HasDerivAt (fun s => (Φ q s).1) ((1 / lam (Φ q t).1) • (Φ q t).2) t :=
      hasDerivAt_phase_fst (hΦ_ode q t)
    exact ((hlam_d (Φ q t).1).comp_hasDerivAt t hγ_d).hasDerivWithinAt
  have hρ_d0 : HasDerivAt (fun s => ‖(Φ q s).1‖ ^ 2)
      ((2 / lam q.1) * inner ℝ q.1 q.2) 0 := by
    have hγ_d : HasDerivAt (fun s => (Φ q s).1) ((1 / lam q.1) • q.2) 0 := by
      have h := hasDerivAt_phase_fst (hΦ_ode q 0)
      rw [hΦ_init] at h; exact h
    have h := hγ_d.inner ℝ hγ_d
    have heq : (fun s => inner ℝ (Φ q s).1 (Φ q s).1) = (fun s => ‖(Φ q s).1‖ ^ 2) :=
      funext fun s => real_inner_self_eq_norm_sq _
    rw [heq, hΦ_init] at h
    convert h using 1
    rw [inner_smul_left, inner_smul_right, real_inner_comm q.2 q.1]
    simp only [starRingEnd_apply, star_trivial]; ring
  have hslope_neg : (2 / lam q.1) * inner ℝ q.1 q.2 < 0 := by
    rw [real_inner_comm]
    exact mul_neg_of_pos_of_neg (div_pos two_pos (hlam_pos q.1)) hq.2.1
  have hl := (hasDerivAt_iff_tendsto_slope.1 hρ_d0).eventually (Iio_mem_nhds hslope_neg)
  obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhdsWithin_iff.1 hl
  let E₀ : ℝ := conformalHamiltonian lam (Φ q 0)
  let T_esc : ℝ := (2 * R / c_H) * √(2 * Λ_max / E₀) + 1
  have hTesc_pos : 0 < T_esc := by positivity
  have hex_out : ∃ t₁ ∈ Icc (0 : ℝ) T_esc, R < ‖(Φ q t₁).1‖ := by
    by_contra hstay; push Not at hstay
    have hbd := (nonradial_conformal_nontrapping_time_bound_3D hR.le hTesc_pos.le hcH hΛ_pos
      (γ := fun s => (Φ q s).1) (p := fun s => (Φ q s).2)
      hstay (fun t _ => hlam_pos _)
      (fun t ht => hlam_hi _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hstay t ht))
      (fun t ht => hherg _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hstay t ht))
      (fun t _ => (hΦ_ode q t).hasDerivWithinAt)
      (hlam_along T_esc) hE₀_pos).2
    dsimp only [T_esc, E₀] at hbd
    linarith
  obtain ⟨t₁, ht₁I, ht₁_gt⟩ := hex_out
  have ht₁_pos : 0 < t₁ := by
    rcases eq_or_lt_of_le ht₁I.1 with h0 | hp
    · rw [← h0, hΦ_init, hq.1] at ht₁_gt; linarith
    · exact hp
  let t_lo : ℝ := min (η / 2) (t₁ / 2)
  have ht_lo_pos : 0 < t_lo := lt_min (half_pos hη_pos) (half_pos ht₁_pos)
  have hlt_lo : ‖(Φ q t_lo).1‖ < R := by
    have hmem : t_lo ∈ Metric.ball (0 : ℝ) η := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_lo_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hη_pos)
    have hs : slope (fun s => ‖(Φ q s).1‖ ^ 2) 0 t_lo < 0 := hη ⟨hmem, ht_lo_pos.ne'⟩
    rw [slope_def_field, sub_zero, hΦ_init, hq.1] at hs
    have hnum_neg := (div_neg_iff.1 hs).resolve_left fun h => by linarith [h.2]
    have hsq : ‖(Φ q t_lo).1‖ ^ 2 < R ^ 2 := by linarith [hnum_neg.1]
    by_contra hge; push Not at hge
    have : R ^ 2 ≤ ‖(Φ q t_lo).1‖ ^ 2 := sq_le_sq' (by linarith) hge
    linarith
  let S_hit : Set ℝ := {t ∈ Icc t_lo t₁ | R ≤ ‖(Φ q t).1‖}
  have ht_lo_le : t_lo ≤ t₁ := (min_le_right _ _).trans (by linarith)
  have hnorm_c : ContinuousOn (fun s => ‖(Φ q s).1‖) (Icc t_lo t₁) :=
    continuous_norm.continuousOn.comp
      (fun s _ => (hasDerivAt_phase_fst (hΦ_ode q s)).continuousAt.continuousWithinAt)
      (mapsTo_univ _ _)
  have hShit_cpt : IsCompact S_hit := isCompact_Icc.of_isClosed_subset
    (hnorm_c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) (fun _ h => h.1)
  obtain ⟨τ₀, hτ₀S, hτ₀_min⟩ := hShit_cpt.exists_isMinOn ⟨t₁, ⟨ht_lo_le, le_rfl⟩, ht₁_gt.le⟩
    (f := fun s : ℝ => s) continuousOn_id
  have hτ₀_pos : 0 < τ₀ := lt_of_lt_of_le ht_lo_pos hτ₀S.1.1
  have hτ₀_gt_lo : t_lo < τ₀ := by
    rcases eq_or_lt_of_le hτ₀S.1.1 with heq | hlt
    · rw [← heq] at hτ₀S; linarith [hτ₀S.2, hlt_lo]
    · exact hlt
  have hτ₀_eq : ‖(Φ q τ₀).1‖ = R := by
    apply le_antisymm _ hτ₀S.2
    have htend : Tendsto (fun s => ‖(Φ q s).1‖) (𝓝[<] τ₀) (𝓝 ‖(Φ q τ₀).1‖) :=
      ((continuous_norm.continuousAt.comp
        (hasDerivAt_phase_fst (hΦ_ode q τ₀)).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds)
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hτ₀_gt_lo] with s hs
    by_contra hgt; push Not at hgt
    have hle : τ₀ ≤ s := hτ₀_min ⟨⟨hs.1.le, hs.2.le.trans hτ₀S.1.2⟩, hgt.le⟩
    linarith [hs.2]
  have hstay₀ : ∀ t ∈ Icc (0 : ℝ) τ₀, ‖(Φ q t).1‖ ≤ R := by
    intro t ht
    rcases lt_or_ge t t_lo with hlt | hge
    · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [hΦ_init, hq.1]
      · have hmem : t ∈ Metric.ball (0 : ℝ) η := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          exact hlt.trans_le ((min_le_left _ _).trans (by linarith))
        have hs : slope (fun s => ‖(Φ q s).1‖ ^ 2) 0 t < 0 := hη ⟨hmem, ht_pos.ne'⟩
        rw [slope_def_field, sub_zero, hΦ_init, hq.1] at hs
        have hnum_neg := (div_neg_iff.1 hs).resolve_left fun h => by linarith [h.2]
        have hsq : ‖(Φ q t).1‖ ^ 2 ≤ R ^ 2 := by linarith [hnum_neg.1]
        by_contra hgt; push Not at hgt
        have : R ^ 2 < ‖(Φ q t).1‖ ^ 2 := by nlinarith
        linarith
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt2
      · exact hτ₀_eq.le
      · by_contra hgt; push Not at hgt
        have hle : τ₀ ≤ t := hτ₀_min ⟨⟨hge, ht.2.trans hτ₀S.1.2⟩, hgt.le⟩
        linarith
  have huniq : ∀ τ' > 0, (∀ t ∈ Icc (0 : ℝ) τ', ‖(Φ q t).1‖ ≤ R) → ‖(Φ q τ').1‖ = R → τ' = τ₀ := by
    intro τ' hτ'_pos hstay' hhit'
    have hstay_max : ∀ t ∈ Icc (0 : ℝ) (max τ' τ₀), ‖(Φ q t).1‖ ≤ R := by
      intro t ht
      rcases le_total τ' τ₀ with hle | hle
      · rw [max_eq_right hle] at ht; exact hstay₀ t ht
      · rw [max_eq_left hle] at ht; exact hstay' t ht
    exact nonradial_conformal_exitTime_unique_3D hR.le hτ'_pos hτ₀_pos
      (γ := fun s => (Φ q s).1) (p := fun s => (Φ q s).2)
      (fun t _ => hlam_pos _)
      (fun t ht => lt_of_lt_of_le hcH
        (hherg _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hstay_max t ht)))
      (fun t _ => (hΦ_ode q t).hasDerivWithinAt)
      (hlam_along (max τ' τ₀)) hE₀_pos
      (by rw [hΦ_init, hq.1]) hhit' hτ₀_eq
  have hex : isInwardPhase R lam q ∧
      ∃ τ > 0, (∀ t ∈ Icc (0 : ℝ) τ, ‖(Φ q t).1‖ ≤ R) ∧ ‖(Φ q τ).1‖ = R :=
    ⟨hq, τ₀, hτ₀_pos, hstay₀, hτ₀_eq⟩
  have hτ_eq : nonradialExitTime R lam Φ q = τ₀ := by
    simp only [nonradialExitTime, dite_eq_left hex]
    have hspec := hex.2.choose_spec
    exact huniq _ hspec.1 hspec.2.1 hspec.2.2
  have hconv₀ := nonradial_conformal_strict_convexity_and_transversal_exit_3D hR.le hτ₀_pos
    (γ := fun s => (Φ q s).1) (p := fun s => (Φ q s).2)
    (fun t _ => hlam_pos _)
    (fun t ht => lt_of_lt_of_le hcH
      (hherg _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hstay₀ t ht)))
    (fun t _ => (hΦ_ode q t).hasDerivWithinAt)
    (hlam_along τ₀) hE₀_pos
  rw [hτ_eq]
  refine ⟨hτ₀_pos, hτ₀_eq,
    hconv₀.2.1 (by rw [hΦ_init, hq.1]) hτ₀_eq.le,
    (hconv₀.2.2 (by rw [hΦ_init, hq.1]) hτ₀_eq).1,
    huniq⟩

/-- Continuity of `w ↦ nonradialExitTime R lam Φ (stereoSphere R (w.1 0) (w.1 1), w.2)` on the
open set `stereoInwardBase R lam`, hence **global measurability** on `StereoBase5D`!
(Completely discharges `hτ_meas` in `#1511`!) -/
theorem nonradialExitTime_measurable_3D
    {R c_H : ℝ} {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {hessLam : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    {Φ : Phase3D → ℝ → Phase3D}
    (hR : 0 < R) (hcH : 0 < c_H)
    (hlam_pos : ∀ x, 0 < lam x)
    (hlam_d : ∀ x, HasFDerivAt lam (innerSL ℝ (gradLam x)) x)
    (hgrad_d : ∀ x, HasFDerivAt gradLam (hessLam x) x)
    (hDX_cont : Continuous (conformalHamiltonianJacobian lam gradLam hessLam))
    (hherg : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      c_H ≤ nonradialHerglotzFactor lam gradLam x)
    (hΦ_init : ∀ q : Phase3D, Φ q 0 = q)
    (hΦ_ode : ∀ q : Phase3D, ∀ t : ℝ,
      HasDerivAt (Φ q) (conformalHamiltonianVF lam gradLam (Φ q t)) t) :
    ContinuousOn (fun w : StereoBase5D =>
        nonradialExitTime R lam Φ (stereoSphere R (w.1 0) (w.1 1), w.2))
      (stereoInwardBase R lam) ∧
    Measurable (fun w : StereoBase5D =>
      nonradialExitTime R lam Φ (stereoSphere R (w.1 0) (w.1 1), w.2)) := by
  classical
  have hlam_c : Continuous lam :=
    continuous_iff_continuousAt.2 fun x => (hlam_d x).continuousAt
  have hW_open : IsOpen (stereoInwardBase R lam) :=
    stereoInwardBase_isOpen hR.le hlam_c.continuousOn
  have hq_in : ∀ w ∈ stereoInwardBase R lam,
      isInwardPhase R lam (stereoSphere R (w.1 0) (w.1 1), w.2) := by
    intro w hw
    refine ⟨stereoSphere_norm hR.le _ _, ?_, hw.2.1, hw.2.2⟩
    rw [stereoSphere, inner_smul_right]
    exact mul_neg_of_pos_of_neg hR hw.1
  let mapW : StereoBase5D → Phase3D := fun w => (stereoSphere R (w.1 0) (w.1 1), w.2)
  have hmapW_c : Continuous mapW :=
    ((stereoSphere_continuous R).comp continuous_fst).prodMk continuous_snd
  have hcont_on : ContinuousOn (fun w : StereoBase5D => nonradialExitTime R lam Φ (mapW w))
      (stereoInwardBase R lam) := by
    intro w₀ hw₀
    have hq₀ : isInwardPhase R lam (mapW w₀) := hq_in w₀ hw₀
    have hspec₀ := nonradialExitTime_spec_3D hR hcH hlam_pos hlam_d hherg hΦ_init hΦ_ode hq₀
    set τ₀ := nonradialExitTime R lam Φ (mapW w₀)
    have hτ₀_pos : 0 < τ₀ := hspec₀.1
    have hτ₀_hit : ‖(Φ (mapW w₀) τ₀).1‖ = R := hspec₀.2.1
    have hτ₀_int : ∀ t ∈ Ioo (0 : ℝ) τ₀, ‖(Φ (mapW w₀) t).1‖ < R := hspec₀.2.2.1
    have hτ₀_tr : 0 < inner ℝ (Φ (mapW w₀) τ₀).1 (Φ (mapW w₀) τ₀).2 := hspec₀.2.2.2.1
    obtain ⟨r₀, hr₀_pos, C_lip, hClip_nn, hlip⟩ := conformal_hamiltonian_flow_gronwall_fwd
      hlam_pos hlam_d hgrad_d hDX_cont hΦ_init hΦ_ode (mapW w₀) (by linarith : (0 : ℝ) ≤ τ₀ + 1)
    have hΦ_cont_box : ContinuousOn (fun z : Phase3D × ℝ => Φ z.1 z.2)
        (Metric.ball (mapW w₀) r₀ ×ˢ Icc (0 : ℝ) (τ₀ + 1)) := by
      intro ⟨q, s⟩ hqs
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δt, hδt_pos, hδt⟩ := Metric.continuousAt_iff.1 (hΦ_ode q s).continuousAt (ε / 2)
        (half_pos hε)
      obtain ⟨rq, hrq_pos, Cq, hCq_nn, hlipq⟩ := conformal_hamiltonian_flow_gronwall_fwd
        hlam_pos hlam_d hgrad_d hDX_cont hΦ_init hΦ_ode q (by linarith : (0 : ℝ) ≤ τ₀ + 1)
      let δ : ℝ := min rq (min δt (ε / (2 * (Cq + 1))))
      refine ⟨δ, lt_min hrq_pos (lt_min hδt_pos (div_pos hε (by positivity))), ?_⟩
      intro ⟨q', s'⟩ hq's' hdist
      rw [Prod.dist_eq, max_lt_iff] at hdist
      have h1 : ‖Φ q' s' - Φ q s'‖ ≤ Cq * ‖q' - q‖ :=
        hlipq q' (by rw [Metric.mem_closedBall]; exact hdist.1.le.trans (min_le_left _ _))
          s' hq's'.2
      have h2 : ‖Φ q s' - Φ q s‖ < ε / 2 := by
        simpa [dist_eq_norm] using
          hδt (hdist.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have h3 : Cq * ‖q' - q‖ < ε / 2 := by
        have hlt : ‖q' - q‖ < ε / (2 * (Cq + 1)) := by
          simpa [dist_eq_norm] using
            hdist.1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hmul : (Cq + 1) * ‖q' - q‖ < ε / 2 := by
          calc (Cq + 1) * ‖q' - q‖
              < (Cq + 1) * (ε / (2 * (Cq + 1))) := mul_lt_mul_of_pos_left hlt (by positivity)
            _ = ε / 2 := by field_simp [(by positivity : Cq + 1 ≠ 0)]
        nlinarith [norm_nonneg (q' - q)]
      rw [dist_eq_norm]
      calc ‖Φ q' s' - Φ q s‖
          = ‖(Φ q' s' - Φ q s') + (Φ q s' - Φ q s)‖ := by abel_nf
        _ ≤ ‖Φ q' s' - Φ q s'‖ + ‖Φ q s' - Φ q s‖ := norm_add_le _ _
        _ < ε := by linarith
    refine (Metric.continuousAt_iff.2 fun ε hε => ?_).continuousWithinAt
    let ε' : ℝ := min (ε / 2) (min (τ₀ / 3) (min r₀ 1 / 2))
    have hε'_pos : 0 < ε' :=
      lt_min (half_pos hε) (lt_min (by positivity) (half_pos (lt_min hr₀_pos one_pos)))
    let r_box : ℝ := min r₀ (min (τ₀ / 2) 1)
    have hr_box_pos : 0 < r_box := lt_min hr₀_pos (lt_min (half_pos hτ₀_pos) one_pos)
    have hr_le_r0 : r_box ≤ r₀ := min_le_left _ _
    have hr_le_half : r_box ≤ τ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr_le_one : r_box ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    have hΦ1_cont : ContinuousOn (fun z : Phase3D × ℝ => (Φ z.1 z.2).1)
        (Metric.ball (mapW w₀) r_box ×ˢ Icc (τ₀ - r_box) (τ₀ + r_box)) :=
      continuous_fst.comp_continuousOn (hΦ_cont_box.mono fun z hz =>
        ⟨Metric.ball_subset_ball hr_le_r0 hz.1,
          ⟨by linarith [hz.2.1, hr_le_half], by linarith [hz.2.2, hr_le_one]⟩⟩)
    have hΦ1_d : HasDerivAt (fun s => (Φ (mapW w₀) s).1)
        ((1 / lam (Φ (mapW w₀) τ₀).1) • (Φ (mapW w₀) τ₀).2) τ₀ :=
      hasDerivAt_phase_fst (hΦ_ode (mapW w₀) τ₀)
    have htrans_v : 0 < inner ℝ (Φ (mapW w₀) τ₀).1
        ((1 / lam (Φ (mapW w₀) τ₀).1) • (Φ (mapW w₀) τ₀).2) := by
      rw [inner_smul_right]
      exact mul_pos (div_pos one_pos (hlam_pos _)) hτ₀_tr
    obtain ⟨δ_tr, hδtr_pos, hcross⟩ := exists_transversal_crossing_near
      (Φ := fun q s => (Φ q s).1) hR.le hr_box_pos hτ₀_hit hΦ1_cont hΦ1_d htrans_v ε' hε'_pos
    have hW_cont : ContinuousOn (fun z : Phase3D × ℝ => inner ℝ (Φ z.1 z.2).1 (Φ z.1 z.2).2)
        (Metric.ball (mapW w₀) r₀ ×ˢ Icc (0 : ℝ) (τ₀ + 1)) :=
      (continuous_fst.comp_continuousOn hΦ_cont_box).inner
        (continuous_snd.comp_continuousOn hΦ_cont_box)
    have hW0_neg : inner ℝ (Φ (mapW w₀) 0).1 (Φ (mapW w₀) 0).2 < 0 := by
      rw [hΦ_init, real_inner_comm]; exact hq₀.2.1
    have hW_at0 := hW_cont (mapW w₀, 0) ⟨Metric.mem_ball_self hr₀_pos, ⟨le_rfl, by linarith⟩⟩
    obtain ⟨δ_in, hδin_pos, hWin⟩ := Metric.continuousWithinAt_iff.1 hW_at0
      (-inner ℝ (Φ (mapW w₀) 0).1 (Φ (mapW w₀) 0).2 / 2) (by linarith)
    let δ_s : ℝ := min (δ_in / 2) (τ₀ / 3)
    have hδs_pos : 0 < δ_s := lt_min (half_pos hδin_pos) (by positivity)
    have hδs_lt : δ_s < τ₀ - ε' := by
      have h1 : δ_s ≤ τ₀ / 3 := min_le_right _ _
      have h2 : ε' ≤ τ₀ / 3 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hmid_c : ContinuousOn (fun s => ‖(Φ (mapW w₀) s).1‖) (Icc δ_s (τ₀ - ε')) :=
      continuous_norm.continuousOn.comp
        (fun s _ => (hasDerivAt_phase_fst (hΦ_ode (mapW w₀) s)).continuousAt.continuousWithinAt)
        (mapsTo_univ _ _)
    obtain ⟨s_max, hs_maxI, hs_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨δ_s, ⟨le_rfl, hδs_lt.le⟩⟩ hmid_c
    have hgap_pos : 0 < R - ‖(Φ (mapW w₀) s_max).1‖ := by
      have hlt := hτ₀_int s_max ⟨lt_of_lt_of_le hδs_pos hs_maxI.1,
        lt_of_le_of_lt hs_maxI.2 (by linarith)⟩
      linarith
    let δ_q : ℝ := min (min r₀ (min δ_tr (δ_in / 2)))
      ((R - ‖(Φ (mapW w₀) s_max).1‖) / (2 * (C_lip + 1)))
    have hδq_pos : 0 < δ_q := lt_min
      (lt_min hr₀_pos (lt_min hδtr_pos (half_pos hδin_pos)))
      (div_pos hgap_pos (by positivity))
    obtain ⟨δ_w0, hδw0_pos, hδw0⟩ := Metric.isOpen_iff.1 hW_open w₀ hw₀
    obtain ⟨δ_w1, hδw1_pos, hδw1⟩ := Metric.continuousAt_iff.1 hmapW_c.continuousAt δ_q hδq_pos
    refine ⟨min δ_w0 δ_w1, lt_min hδw0_pos hδw1_pos, fun w hw => ?_⟩
    have hw_W : w ∈ stereoInwardBase R lam := hδw0 (Metric.ball_subset_ball (min_le_left _ _) hw)
    have hq_ball : dist (mapW w) (mapW w₀) < δ_q :=
      hδw1 (Metric.ball_subset_ball (min_le_right _ _) hw)
    have hq_inw : isInwardPhase R lam (mapW w) := hq_in w hw_W
    have hspec_w := nonradialExitTime_spec_3D hR hcH hlam_pos hlam_d hherg hΦ_init hΦ_ode hq_inw
    set τ_w := nonradialExitTime R lam Φ (mapW w)
    have hlt_all : ∀ s ∈ Ioc (0 : ℝ) (τ₀ - ε'), ‖(Φ (mapW w) s).1‖ < R := by
      intro s hs
      rcases le_or_gt s δ_s with hs_le | hs_gt
      · have hWneg_seg : ∀ u ∈ Icc (0 : ℝ) s, inner ℝ (Φ (mapW w) u).1 (Φ (mapW w) u).2 < 0 := by
          intro u hu
          have hdist_u : dist (mapW w, u) (mapW w₀, 0) < δ_in := by
            rw [Prod.dist_eq, max_lt_iff]
            refine ⟨hq_ball.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (half_lt_self hδin_pos).le))), ?_⟩
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
            exact (hu.2.trans hs_le).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδin_pos))
          have hmem_box : (mapW w, u) ∈ Metric.ball (mapW w₀) r₀ ×ˢ Icc (0 : ℝ) (τ₀ + 1) :=
            ⟨hq_ball.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
             ⟨hu.1, (hu.2.trans hs.2).trans (by linarith)⟩⟩
          have hclose := hWin hmem_box hdist_u
          rw [Real.dist_eq, abs_lt] at hclose
          linarith
        have hρ_d : ∀ u ∈ Icc (0 : ℝ) s,
            HasDerivWithinAt (fun t => ‖(Φ (mapW w) t).1‖ ^ 2)
              ((2 / lam (Φ (mapW w) u).1) * inner ℝ (Φ (mapW w) u).1 (Φ (mapW w) u).2)
              (Icc 0 s) u := by
          intro u _
          have hγ_d := hasDerivAt_phase_fst (hΦ_ode (mapW w) u)
          have h := hγ_d.inner ℝ hγ_d
          have heq : (fun t => inner ℝ (Φ (mapW w) t).1 (Φ (mapW w) t).1) =
              (fun t => ‖(Φ (mapW w) t).1‖ ^ 2) := funext fun t => real_inner_self_eq_norm_sq _
          rw [heq] at h
          refine (h.hasDerivWithinAt).congr_deriv ?_
          simp only [conformalHamiltonianVF]
          rw [inner_smul_left, inner_smul_right, real_inner_comm]
          simp only [starRingEnd_apply, star_trivial]; ring
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => ‖(Φ (mapW w) t).1‖ ^ 2)
          (fun u => (2 / lam (Φ (mapW w) u).1) * inner ℝ (Φ (mapW w) u).1 (Φ (mapW w) u).2) hs.1
          (fun u hu => (hρ_d u hu).continuousWithinAt)
          (fun u hu => (hρ_d u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
        have hneg_sl : (‖(Φ (mapW w) s).1‖ ^ 2 - ‖(Φ (mapW w) 0).1‖ ^ 2) / (s - 0) < 0 := by
          rw [← hslope]
          exact mul_neg_of_pos_of_neg (div_pos two_pos (hlam_pos _))
            (hWneg_seg c (Ioo_subset_Icc_self hc))
        rw [sub_zero, hΦ_init, hq_inw.1] at hneg_sl
        have hnum := (div_neg_iff.1 hneg_sl).resolve_left fun h => by linarith [h.2, hs.1]
        by_contra hge; push Not at hge
        have : R ^ 2 ≤ ‖(Φ (mapW w) s).1‖ ^ 2 := sq_le_sq' (by linarith) hge
        linarith [hnum.1]
      · have hs_mid : s ∈ Icc δ_s (τ₀ - ε') := ⟨hs_gt.le, hs.2⟩
        have h1 : ‖(Φ (mapW w₀) s).1‖ ≤ ‖(Φ (mapW w₀) s_max).1‖ := hs_max hs_mid
        have h2 : ‖(Φ (mapW w) s).1 - (Φ (mapW w₀) s).1‖ ≤ C_lip * ‖mapW w - mapW w₀‖ := by
          have hpair := hlip (mapW w)
            (by rw [Metric.mem_closedBall]
                exact hq_ball.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
            s ⟨hs.1.le, by linarith [hs.2]⟩
          exact (norm_fst_le (Φ (mapW w) s - Φ (mapW w₀) s)).trans hpair
        have h3 : C_lip * ‖mapW w - mapW w₀‖ < R - ‖(Φ (mapW w₀) s_max).1‖ := by
          have hlt : ‖mapW w - mapW w₀‖ < (R - ‖(Φ (mapW w₀) s_max).1‖) / (2 * (C_lip + 1)) := by
            simpa [dist_eq_norm] using hq_ball.trans_le (min_le_right _ _)
          have hmul : (C_lip + 1) * ‖mapW w - mapW w₀‖ < (R - ‖(Φ (mapW w₀) s_max).1‖) / 2 := by
            calc (C_lip + 1) * ‖mapW w - mapW w₀‖
                < (C_lip + 1) * ((R - ‖(Φ (mapW w₀) s_max).1‖) / (2 * (C_lip + 1))) :=
                  mul_lt_mul_of_pos_left hlt (by positivity)
              _ = (R - ‖(Φ (mapW w₀) s_max).1‖) / 2 := by
                  field_simp [(by positivity : C_lip + 1 ≠ 0)]
          nlinarith [norm_nonneg (mapW w - mapW w₀), hgap_pos]
        have htri := norm_le_norm_sub_add (Φ (mapW w) s).1 (Φ (mapW w₀) s).1
        linarith
    have hτw_gt : τ₀ - ε' < τ_w := by
      by_contra hle; push Not at hle
      have hlt := hlt_all τ_w ⟨hspec_w.1, hle⟩
      linarith [hspec_w.2.1]
    obtain ⟨t_hit, ht_hitI, ht_hit_eq⟩ := hcross (mapW w)
      (hq_ball.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hε'_tau : ε' ≤ τ₀ / 3 := (min_le_right _ _).trans (min_le_left _ _)
    have hτw_le : τ_w ≤ t_hit := by
      by_contra hgt; push Not at hgt
      have hlt := hspec_w.2.2.1 t_hit ⟨by linarith [ht_hitI.1, hε'_tau], hgt⟩
      linarith
    rw [Real.dist_eq, abs_lt]
    have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith [ht_hitI.2]⟩
  refine ⟨hcont_on, measurable_of_isOpen fun U hU => ?_⟩
  let g : StereoBase5D → ℝ := fun w => nonradialExitTime R lam Φ (mapW w)
  have hg_zero : ∀ w ∉ stereoInwardBase R lam, g w = 0 := by
    intro w hw
    have hnot : ¬ isInwardPhase R lam (mapW w) := by
      intro hin
      apply hw
      refine ⟨?_, hin.2.2.1, hin.2.2.2⟩
      have h1 := hin.2.1
      dsimp only [mapW] at h1
      rw [stereoSphere, inner_smul_right] at h1
      exact (mul_neg_iff.1 h1).resolve_right (fun h => by linarith [h.1]) |>.2
    simp only [g, nonradialExitTime]
    exact dite_eq_right fun h => hnot h.1
  have hpre : g ⁻¹' U =
      (stereoInwardBase R lam ∩ g ⁻¹' U) ∪
        ((stereoInwardBase R lam)ᶜ ∩ if (0 : ℝ) ∈ U then Set.univ else ∅) := by
    ext w
    by_cases hw : w ∈ stereoInwardBase R lam
    · simp [hw]
    · simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, hw,
        false_and, false_or, hg_zero w hw]
      split_ifs with h0 <;> simp [h0]
  rw [hpre]
  refine (hcont_on.isOpen_inter_preimage hW_open hU).measurableSet.union ?_
  refine hW_open.measurableSet.compl.inter ?_
  split_ifs <;> simp

/-- **Backward Non-Trapping Escape Coverage (`hcov` Discharger):**
Under non-radial Herglotz convexity `c_H ≤ nonradialHerglotzFactor lam gradLam x` on `B_R`,
EVERY point `q ∈ openUnitCoball lam R` is reached in finite positive time
`0 < s < nonradialExitTime` from an inward boundary point `q_in ∈ isInwardPhase R lam`! -/
theorem nonradial_conformal_backward_escape_3D
    {R c_H : ℝ} {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {hessLam : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    {Φ : Phase3D → ℝ → Phase3D}
    (hR : 0 < R) (hcH : 0 < c_H)
    (hlam_pos : ∀ x, 0 < lam x)
    (hlam_d : ∀ x, HasFDerivAt lam (innerSL ℝ (gradLam x)) x)
    (hgrad_d : ∀ x, HasFDerivAt gradLam (hessLam x) x)
    (hDX_cont : Continuous (conformalHamiltonianJacobian lam gradLam hessLam))
    (hherg : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      c_H ≤ nonradialHerglotzFactor lam gradLam x)
    (hΦ_init : ∀ q : Phase3D, Φ q 0 = q)
    (hΦ_ode : ∀ q : Phase3D, ∀ t : ℝ,
      HasDerivAt (Φ q) (conformalHamiltonianVF lam gradLam (Φ q t)) t)
    {q : Phase3D} (hq : q ∈ openUnitCoball lam R) :
    ∃ q_in : Phase3D, ∃ s > 0,
      isInwardPhase R lam q_in ∧
      s < nonradialExitTime R lam Φ q_in ∧
      Φ q_in s = q := by
  have hlam_c : Continuous lam :=
    continuous_iff_continuousAt.2 fun x => (hlam_d x).continuousAt
  obtain ⟨Λ₀, hΛ₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
    |>.exists_bound_of_continuousOn hlam_c.continuousOn
  let Λ_max : ℝ := max 1 Λ₀
  have hΛ_pos : 0 < Λ_max := by positivity
  have hlam_hi : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, lam x ≤ Λ_max :=
    fun x hx => (le_abs_self _).trans ((hΛ₀ x hx).trans (le_max_right 1 Λ₀))
  let q_rev : Phase3D := (q.1, -q.2)
  have hE₀_pos : 0 < conformalHamiltonian lam (Φ q_rev 0) := by
    rw [hΦ_init, conformalHamiltonian]
    simp only [q_rev, norm_neg]
    exact mul_pos (div_pos one_pos (mul_pos two_pos (hlam_pos q.1))) (sq_pos_of_pos hq.2.1)
  have hlam_along : ∀ (T : ℝ), ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s => lam (Φ q_rev s).1)
        (inner ℝ (gradLam (Φ q_rev t).1) ((1 / lam (Φ q_rev t).1) • (Φ q_rev t).2))
        (Icc 0 T) t := by
    intro T t _
    have hγ_d := hasDerivAt_phase_fst (hΦ_ode q_rev t)
    exact ((hlam_d (Φ q_rev t).1).comp_hasDerivAt t hγ_d).hasDerivWithinAt
  let E₀ : ℝ := conformalHamiltonian lam (Φ q_rev 0)
  let T_esc : ℝ := (2 * R / c_H) * √(2 * Λ_max / E₀) + 1
  have hTesc_pos : 0 < T_esc := by positivity
  have hex_out : ∃ t₁ ∈ Icc (0 : ℝ) T_esc, R < ‖(Φ q_rev t₁).1‖ := by
    by_contra hstay; push Not at hstay
    have hbd := (nonradial_conformal_nontrapping_time_bound_3D hR.le hTesc_pos.le hcH hΛ_pos
      (γ := fun s => (Φ q_rev s).1) (p := fun s => (Φ q_rev s).2)
      hstay (fun t _ => hlam_pos _)
      (fun t ht => hlam_hi _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hstay t ht))
      (fun t ht => hherg _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hstay t ht))
      (fun t _ => (hΦ_ode q_rev t).hasDerivWithinAt)
      (hlam_along T_esc) hE₀_pos).2
    dsimp only [T_esc, E₀] at hbd; linarith
  obtain ⟨t₁, ht₁I, ht₁_gt⟩ := hex_out
  let S_hit : Set ℝ := {t ∈ Icc (0 : ℝ) t₁ | R ≤ ‖(Φ q_rev t).1‖}
  have hnorm_c : ContinuousOn (fun s => ‖(Φ q_rev s).1‖) (Icc 0 t₁) :=
    continuous_norm.continuousOn.comp
      (fun s _ => (hasDerivAt_phase_fst (hΦ_ode q_rev s)).continuousAt.continuousWithinAt)
      (mapsTo_univ _ _)
  have hShit_cpt : IsCompact S_hit := isCompact_Icc.of_isClosed_subset
    (hnorm_c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) (fun _ h => h.1)
  obtain ⟨s₀, hs₀S, hs₀_min⟩ := hShit_cpt.exists_isMinOn ⟨t₁, ⟨ht₁I.1, le_rfl⟩, ht₁_gt.le⟩
    (f := fun s : ℝ => s) continuousOn_id
  have hs₀_pos : 0 < s₀ := by
    rcases eq_or_lt_of_le hs₀S.1.1 with h0 | hp
    · have hge : R ≤ ‖(Φ q_rev s₀).1‖ := hs₀S.2
      rw [← h0, hΦ_init] at hge
      linarith [hq.1]
    · exact hp
  have hs₀_eq : ‖(Φ q_rev s₀).1‖ = R := by
    apply le_antisymm _ hs₀S.2
    have htend : Tendsto (fun s => ‖(Φ q_rev s).1‖) (𝓝[<] s₀) (𝓝 ‖(Φ q_rev s₀).1‖) :=
      ((continuous_norm.continuousAt.comp
        (hasDerivAt_phase_fst (hΦ_ode q_rev s₀)).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds)
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hs₀_pos] with s hs
    by_contra hgt; push Not at hgt
    have hle : s₀ ≤ s := hs₀_min ⟨⟨hs.1.le, hs.2.le.trans hs₀S.1.2⟩, hgt.le⟩
    linarith [hs.2]
  have hstay₀ : ∀ t ∈ Icc (0 : ℝ) s₀, ‖(Φ q_rev t).1‖ ≤ R := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hs₀_eq.le
    · by_contra hgt; push Not at hgt
      have hle : s₀ ≤ t := hs₀_min ⟨⟨ht.1, ht.2.trans hs₀S.1.2⟩, hgt.le⟩
      linarith
  have hconv := nonradial_conformal_strict_convexity_and_transversal_exit_3D hR.le hs₀_pos
    (γ := fun s => (Φ q_rev s).1) (p := fun s => (Φ q_rev s).2)
    (fun t _ => hlam_pos _)
    (fun t ht => lt_of_lt_of_le hcH
      (hherg _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hstay₀ t ht)))
    (fun t _ => (hΦ_ode q_rev t).hasDerivWithinAt)
    (hlam_along s₀) hE₀_pos
  have htr_rev : 0 < inner ℝ (Φ q_rev s₀).1 (Φ q_rev s₀).2 :=
    (hconv.2.2 (by rw [hΦ_init]; exact hq.1.le) hs₀_eq).1
  have hH_const := conformal_hamiltonian_const_Icc hs₀_pos.le
    (γ := fun s => (Φ q_rev s).1) (p := fun s => (Φ q_rev s).2)
    (fun t _ => hlam_pos _) (fun t _ => (hΦ_ode q_rev t).hasDerivWithinAt)
    (hlam_along s₀) s₀ ⟨hs₀_pos.le, le_rfl⟩
  have htrev := conformal_hamiltonian_flow_time_reversal hlam_pos hlam_d hgrad_d hDX_cont
    hΦ_init hΦ_ode q s₀
  have hsemi := conformal_hamiltonian_flow_semigroup hlam_pos hlam_d hgrad_d hDX_cont
    hΦ_init hΦ_ode
  let q_in : Phase3D := Φ q (-s₀)
  have hqin_eq : Φ q_rev s₀ = (q_in.1, -q_in.2) := htrev
  have hqin_norm : ‖q_in.1‖ = R := by
    have := congrArg Prod.fst hqin_eq
    dsimp only at this; rw [← this, hs₀_eq]
  have hqin_inw : inner ℝ q_in.2 q_in.1 < 0 := by
    rw [hqin_eq, inner_neg_right, real_inner_comm] at htr_rev
    linarith
  have hH_in : conformalHamiltonian lam q_in = conformalHamiltonian lam q := by
    have h1 : conformalHamiltonian lam (q_in.1, -q_in.2) = conformalHamiltonian lam q_rev := by
      rw [← hqin_eq, hH_const, hΦ_init]
    simpa [conformalHamiltonian, q_rev, norm_neg] using h1
  have hqin_p_pos : 0 < ‖q_in.2‖ := by
    have hH_pos : 0 < conformalHamiltonian lam q_in := by
      rw [hH_in, conformalHamiltonian]
      exact mul_pos (div_pos one_pos (mul_pos two_pos (hlam_pos q.1))) (sq_pos_of_pos hq.2.1)
    by_contra hle; push Not at hle
    have hp0 : ‖q_in.2‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [conformalHamiltonian, hp0] at hH_pos; simp at hH_pos
  have hqin_p_lt : ‖q_in.2‖ < √(lam q_in.1) := by
    have hH_lt : conformalHamiltonian lam q < 1 / 2 := by
      rw [conformalHamiltonian]
      have hsq : ‖q.2‖ ^ 2 < lam q.1 := by
        have := sq_lt_sq' (by linarith [norm_nonneg q.2, Real.sqrt_pos.2 (hlam_pos q.1)]) hq.2.2
        rwa [Real.sq_sqrt (hlam_pos q.1).le] at this
      have hlt : 1 / (2 * lam q.1) * ‖q.2‖ ^ 2 < 1 / (2 * lam q.1) * lam q.1 :=
        mul_lt_mul_of_pos_left hsq (div_pos one_pos (mul_pos two_pos (hlam_pos q.1)))
      have heq : 1 / (2 * lam q.1) * lam q.1 = 1 / 2 := by
        field_simp [(hlam_pos q.1).ne']
      linarith
    rw [← hH_in, conformalHamiltonian] at hH_lt
    have hsq : ‖q_in.2‖ ^ 2 < (√(lam q_in.1)) ^ 2 := by
      rw [Real.sq_sqrt (hlam_pos q_in.1).le]
      have hpos_m := mul_pos two_pos (hlam_pos q_in.1)
      have hmul := mul_lt_mul_of_pos_left hH_lt hpos_m
      have hL : 2 * lam q_in.1 * (1 / (2 * lam q_in.1) * ‖q_in.2‖ ^ 2) = ‖q_in.2‖ ^ 2 := by
        field_simp [(hlam_pos q_in.1).ne']
      have hR' : 2 * lam q_in.1 * (1 / 2) = lam q_in.1 := by ring
      linarith
    by_contra hge; push Not at hge
    have : (√(lam q_in.1)) ^ 2 ≤ ‖q_in.2‖ ^ 2 :=
      sq_le_sq' (by linarith [Real.sqrt_nonneg (lam q_in.1)]) hge
    linarith
  have hqin_phase : isInwardPhase R lam q_in := ⟨hqin_norm, hqin_inw, hqin_p_pos, hqin_p_lt⟩
  have hreach : Φ q_in s₀ = q := by
    dsimp only [q_in]; rw [hsemi q (-s₀) s₀, neg_add_cancel, hΦ_init]
  have hspec := nonradialExitTime_spec_3D hR hcH hlam_pos hlam_d hherg hΦ_init hΦ_ode hqin_phase
  have hs₀_lt_τ : s₀ < nonradialExitTime R lam Φ q_in := by
    by_contra hge; push Not at hge
    set τ := nonradialExitTime R lam Φ q_in
    rcases eq_or_lt_of_le hge with heq | hlt
    · have : ‖q.1‖ = R := by rw [← hreach, ← heq, hspec.2.1]
      linarith [hq.1]
    · have hback_t : Φ q_rev (s₀ - τ) = ((Φ q_in τ).1, -(Φ q_in τ).2) := by
        have h1 := conformal_hamiltonian_flow_time_reversal hlam_pos hlam_d hgrad_d hDX_cont
          hΦ_init hΦ_ode q (s₀ - τ)
        have h2 : Φ q (-(s₀ - τ)) = Φ q_in τ := by
          dsimp only [q_in]; rw [hsemi q (-s₀) τ]; congr 1; ring
        rw [h2] at h1; exact h1
      have hmem : s₀ - τ ∈ Ioo (0 : ℝ) s₀ := ⟨sub_pos.2 hlt, by linarith [hspec.1]⟩
      have hlt_R : ‖(Φ q_rev (s₀ - τ)).1‖ < R :=
        hconv.2.1 (by rw [hΦ_init]; exact hq.1.le) hs₀_eq.le (s₀ - τ) hmem
      have heq_R : ‖(Φ q_rev (s₀ - τ)).1‖ = R := by
        rw [hback_t]; exact hspec.2.1
      linarith
  exact ⟨q_in, s₀, hs₀_pos, hqin_phase, hs₀_lt_τ, hreach⟩

/-- **CROWN JEWEL 1 — Fully Assembled 6D Non-Radial Conformal Santaló Volume Identity:**
For ANY `C²` positive non-radial Herglotz-convex conformal factor `λ` on `B_R ⊂ ℝ³` with global
conformal Hamiltonian flow `Φ`, constructs ALL flow-box derivatives, exit times, injectivity,
and a.e. coverage internally to prove:
`ENNReal.ofReal ((4 / 3) * π * riemVol3D lam R) = ∫⁻ w in stereoInwardBase R lam,
  ENNReal.ofReal (stereoFluxWeight R lam w) * ENNReal.ofReal (nonradialExitTime R lam Φ (x_st, p))`
with **ZERO** intermediate flow-box hypotheses! -/
theorem nonradial_conformal_assembled_santalo_volume_3D
    {R c_H : ℝ} {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {hessLam : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    {Φ : Phase3D → ℝ → Phase3D}
    (hR : 0 < R) (hcH : 0 < c_H)
    (hlam_pos : ∀ x, 0 < lam x)
    (hlam_d : ∀ x, HasFDerivAt lam (innerSL ℝ (gradLam x)) x)
    (hgrad_d : ∀ x, HasFDerivAt gradLam (hessLam x) x)
    (hDX_cont : Continuous (conformalHamiltonianJacobian lam gradLam hessLam))
    (hherg : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      c_H ≤ nonradialHerglotzFactor lam gradLam x)
    (hΦ_init : ∀ q : Phase3D, Φ q 0 = q)
    (hΦ_ode : ∀ q : Phase3D, ∀ t : ℝ,
      HasDerivAt (Φ q) (conformalHamiltonianVF lam gradLam (Φ q t)) t) :
    ENNReal.ofReal ((4 / 3) * π * riemVol3D lam R) =
      ∫⁻ w in stereoInwardBase R lam,
        ENNReal.ofReal (stereoFluxWeight R lam w) *
          ENNReal.ofReal (nonradialExitTime R lam Φ (stereoSphere R (w.1 0) (w.1 1), w.2)) := by
  classical
  have hlam_c : Continuous lam :=
    continuous_iff_continuousAt.2 fun x => (hlam_d x).continuousAt
  let τ : Phase3D → ℝ := nonradialExitTime R lam Φ
  have hτ_meas : Measurable (fun w : StereoBase5D => τ (stereoSphere R (w.1 0) (w.1 1), w.2)) :=
    (nonradialExitTime_measurable_3D hR hcH hlam_pos hlam_d hgrad_d hDX_cont hherg hΦ_init hΦ_ode).2
  have hex_DΨ : ∀ z : Phase3D, 0 ≤ z.1 2 →
      ∃ DΨz : Phase3D →L[ℝ] Phase3D,
        HasFDerivAt (stereoFlowBoxMap R Φ) DΨz z ∧
        |LinearMap.det DΨz.toLinearMap| = stereoFluxWeight R lam (splitPhase3D z).1 :=
    fun z hz => stereoFlowBoxMap_hasFDerivAt_and_det_3D hR hlam_pos hlam_d hgrad_d hDX_cont
      hΦ_init hΦ_ode z hz
  let DΨ : Phase3D → (Phase3D →L[ℝ] Phase3D) :=
    fun z => if hz : 0 ≤ z.1 2 then (hex_DΨ z hz).choose else ContinuousLinearMap.id ℝ Phase3D
  have hΨ_d : ∀ z ∈ stereoTube R lam τ,
      HasFDerivWithinAt (stereoFlowBoxMap R Φ) (DΨ z) (stereoTube R lam τ) z := by
    intro z hz
    simp only [DΨ, dite_eq_left hz.1.le]
    exact (hex_DΨ z hz.1.le).choose_spec.1.hasFDerivWithinAt
  have hdet : ∀ z ∈ stereoTube R lam τ,
      |LinearMap.det (DΨ z).toLinearMap| = stereoFluxWeight R lam (splitPhase3D z).1 := by
    intro z hz
    simp only [DΨ, dite_eq_left hz.1.le]
    exact (hex_DΨ z hz.1.le).choose_spec.2
  have hsemi := conformal_hamiltonian_flow_semigroup hlam_pos hlam_d hgrad_d hDX_cont hΦ_init hΦ_ode
  have hz_inw : ∀ z ∈ stereoTube R lam τ,
      isInwardPhase R lam (stereoSphere R (z.1 0) (z.1 1), z.2) := by
    intro z hz
    refine ⟨stereoSphere_norm hR.le _ _, ?_, hz.2.2.2.1, hz.2.2.2.2⟩
    rw [stereoSphere, inner_smul_right]
    exact mul_neg_of_pos_of_neg hR hz.2.2.1
  have hΨ_inj : Set.InjOn (stereoFlowBoxMap R Φ) (stereoTube R lam τ) := by
    refine nonradial_conformal_stereoFlowBox_injOn_3D hR
      (fun z₁ _ z₂ _ heq _ => by
        have h1 := congrArg (fun q : Phase3D => Φ q (-(z₁.1 2))) heq
        dsimp only at h1
        rw [hsemi, hsemi, add_neg_cancel, hΦ_init, ← sub_eq_add_neg] at h1
        exact h1.symm)
      hΦ_init
      (fun z hz s hs => by
        have hspec := nonradialExitTime_spec_3D hR hcH hlam_pos hlam_d hherg hΦ_init hΦ_ode
          (hz_inw z hz)
        exact hspec.2.2.1 s hs)
  have hcov : stereoFlowBoxMap R Φ '' stereoTube R lam τ =ᵐ[volume] unitCoball lam R := by
    have hpole_ex : ∀ z : Phase3D, 0 ≤ z.1 2 →
        ∃ Dfz : Phase3D →L[ℝ] Phase3D,
          HasFDerivAt (fun w : Phase3D => Φ (EuclideanSpace.single 2 R, w.2) (w.1 2)) Dfz z ∧
          Dfz (EuclideanSpace.single 0 1, 0) = 0 := by
      intro z hz
      let qN : Phase3D := (EuclideanSpace.single 2 R, z.2)
      obtain ⟨_, J, hJ_spec⟩ := conformal_hamiltonian_flow_local_lipschitz_and_C1 hlam_pos hlam_d
        hgrad_d hDX_cont hΦ_init hΦ_ode qN hz
      obtain ⟨_, _, _, hjoint⟩ := hJ_spec (z.1 2) ⟨hz, le_rfl⟩
      have hq_d : HasFDerivAt (fun w : Phase3D => (EuclideanSpace.single 2 R, w.2))
          ((0 : Phase3D →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod (ContinuousLinearMap.snd ℝ _ _)) z :=
        (hasFDerivAt_const (EuclideanSpace.single 2 R) z).prodMk (hasFDerivAt_snd (𝕜 := ℝ))
      have ht_d : HasFDerivAt (fun w : Phase3D => w.1 2)
          ((coordProj3 2).comp (ContinuousLinearMap.fst ℝ _ _)) z :=
        (coordProj3 2).hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ))
      have hcomp := hjoint.comp z (hq_d.prodMk ht_d)
      refine ⟨_, hcomp, ?_⟩
      suffices (J (z.1 2)) (0, 0) = 0 by simpa [coordProj3_apply] using this
      exact map_zero _
    let S_pole : Set Phase3D := {z : Phase3D | 0 ≤ z.1 2}
    let Df_pole : Phase3D → (Phase3D →L[ℝ] Phase3D) :=
      fun z => if hz : 0 ≤ z.1 2 then (hpole_ex z hz).choose else 0
    have hpole_null : volume ((fun w : Phase3D =>
        Φ (EuclideanSpace.single 2 R, w.2) (w.1 2)) '' S_pole) = 0 :=
      northPole_rays_measure_zero_6D (S_pole := S_pole) (Df := Df_pole)
        (fun z hz => by
          have hz' : 0 ≤ z.1 2 := hz
          change HasFDerivWithinAt _ (if h : 0 ≤ z.1 2 then (hpole_ex z h).choose else 0)
            S_pole z
          rw [dite_eq_left hz']
          exact (hpole_ex z hz').choose_spec.1.hasFDerivWithinAt)
        (fun z hz => by
          have hz' : 0 ≤ z.1 2 := hz
          change (if h : 0 ≤ z.1 2 then (hpole_ex z h).choose else 0)
            (EuclideanSpace.single 0 1, 0) = 0
          rw [dite_eq_left hz']
          exact (hpole_ex z hz').choose_spec.2)
    have hN_null : volume {q : Phase3D | ∃ (p_in : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
        0 < t ∧ t < τ (EuclideanSpace.single 2 R, p_in) ∧
        Φ (EuclideanSpace.single 2 R, p_in) t = q} = 0 := by
      refine measure_mono_null (fun q ⟨p_in, t, ht_pos, _, heq⟩ => ?_) hpole_null
      refine ⟨(WithLp.toLp 2 ![0, 0, t], p_in), ?_, ?_⟩
      · simp [S_pole, ht_pos.le]
      · simpa using heq
    refine nonradial_conformal_stereoFlowBox_ae_eq_unitCoball_3D hR hlam_c.continuousOn
      (fun z hz => ?_) (fun q hq => ?_) hN_null
    · have hspec := nonradialExitTime_spec_3D hR hcH hlam_pos hlam_d hherg hΦ_init hΦ_ode
        (hz_inw z hz)
      have hlt_R : ‖(stereoFlowBoxMap R Φ z).1‖ < R :=
        hspec.2.2.1 (z.1 2) ⟨hz.1, hz.2.1⟩
      have hH_c := conformal_hamiltonian_const_Icc hz.1.le
        (γ := fun s => (Φ (stereoSphere R (z.1 0) (z.1 1), z.2) s).1)
        (p := fun s => (Φ (stereoSphere R (z.1 0) (z.1 1), z.2) s).2)
        (fun t _ => hlam_pos _)
        (fun t _ => (hΦ_ode _ t).hasDerivWithinAt)
        (fun t _ => ((hlam_d _).comp_hasDerivAt t
          (hasDerivAt_phase_fst (hΦ_ode _ t))).hasDerivWithinAt)
        (z.1 2) ⟨hz.1.le, le_rfl⟩
      rw [hΦ_init] at hH_c
      refine ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hlt_R.le, ?_⟩
      have hH_le : conformalHamiltonian lam (stereoFlowBoxMap R Φ z) ≤ 1 / 2 := by
        change conformalHamiltonian lam (Φ (stereoSphere R (z.1 0) (z.1 1), z.2) (z.1 2)) ≤ 1 / 2
        rw [hH_c, conformalHamiltonian]
        have hsq : ‖z.2‖ ^ 2 ≤ lam (stereoSphere R (z.1 0) (z.1 1)) := by
          have := sq_le_sq'
            (by linarith [norm_nonneg z.2, Real.sqrt_nonneg (lam (stereoSphere R (z.1 0) (z.1 1)))])
            hz.2.2.2.2.le
          rwa [Real.sq_sqrt (hlam_pos _).le] at this
        have hle := mul_le_mul_of_nonneg_left hsq
          (div_pos one_pos (mul_pos two_pos (hlam_pos (stereoSphere R (z.1 0) (z.1 1))))).le
        have heq : 1 / (2 * lam (stereoSphere R (z.1 0) (z.1 1))) *
            lam (stereoSphere R (z.1 0) (z.1 1)) = 1 / 2 := by
          field_simp [(hlam_pos _).ne']
        linarith
      rw [conformalHamiltonian] at hH_le
      have hsq : ‖(stereoFlowBoxMap R Φ z).2‖ ^ 2 ≤ (√(lam (stereoFlowBoxMap R Φ z).1)) ^ 2 := by
        rw [Real.sq_sqrt (hlam_pos _).le]
        have hmul := mul_le_mul_of_nonneg_left hH_le
          (mul_pos two_pos (hlam_pos (stereoFlowBoxMap R Φ z).1)).le
        have hL : 2 * lam (stereoFlowBoxMap R Φ z).1 *
            (1 / (2 * lam (stereoFlowBoxMap R Φ z).1) * ‖(stereoFlowBoxMap R Φ z).2‖ ^ 2) =
            ‖(stereoFlowBoxMap R Φ z).2‖ ^ 2 := by
          field_simp [(hlam_pos _).ne']
        have hR' : 2 * lam (stereoFlowBoxMap R Φ z).1 * (1 / 2) = lam (stereoFlowBoxMap R Φ z).1 :=
          by ring
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 hsq
    · obtain ⟨q_in, s, hs_pos, hqin_phase, hs_lt, hreach⟩ :=
        nonradial_conformal_backward_escape_3D hR hcH hlam_pos hlam_d hgrad_d hDX_cont hherg
          hΦ_init hΦ_ode hq
      exact ⟨q_in.1, q_in.2, s, hqin_phase.1, hqin_phase.2.1, hqin_phase.2.2.1, hqin_phase.2.2.2,
        hs_pos, hs_lt, hreach⟩
  exact nonradial_conformal_stereo_santalo_volume_3D hR.le hlam_c.continuousOn
    (fun x _ => (hlam_pos x).ne') hτ_meas hΨ_d hΨ_inj hdet hcov

/-! ## Section 3: Admissible Boundary Variation, Fermat Gauss-Lemma Discharge & Equal Volume -/

/-- Explicit great-circle boundary arc `α_u(s) = cos s • x + sin s • (R • u)` on `S²_R` passing
through `x` at `s = 0` with tangent velocity `R • u`. -/
noncomputable def sphereArc (R : ℝ) (x u : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  Real.cos s • x + Real.sin s • (R • u)

theorem sphereArc_zero (R : ℝ) (x u : EuclideanSpace ℝ (Fin 3)) :
    sphereArc R x u 0 = x := by
  simp [sphereArc]

theorem sphereArc_norm {R : ℝ} {x u : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 ≤ R) (hx : ‖x‖ = R) (hu : ‖u‖ = 1) (horth : inner ℝ u x = 0) (s : ℝ) :
    ‖sphereArc R x u s‖ = R := by
  have hsq : ‖sphereArc R x u s‖ ^ 2 = R ^ 2 := by
    rw [sphereArc, norm_add_sq_real, inner_smul_left, inner_smul_right, inner_smul_right,
      real_inner_comm u x, horth, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_of_nonneg hR, hx, hu, mul_one, mul_pow, mul_pow, sq_abs, sq_abs]
    have htrig := Real.cos_sq_add_sin_sq s
    simp only [mul_zero, add_zero]
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) hR).1 hsq

theorem sphereArc_hasDerivAt (R : ℝ) (x u : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    HasDerivAt (sphereArc R x u)
      ((-Real.sin s) • x + Real.cos s • (R • u)) s :=
  ((Real.hasDerivAt_cos s).smul_const x).add ((Real.hasDerivAt_sin s).smul_const (R • u))

private theorem boundary_variation_norm_sq_bound
    {R : ℝ} {x u v : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 ≤ R) (hx : ‖x‖ = R) (hu : ‖u‖ = 1) (horth : inner ℝ u x = 0)
    (s φ : ℝ) (hφ : φ ∈ Icc (0 : ℝ) 1) :
    ‖v + φ • (sphereArc R x u s - x)‖ ^ 2 ≤
      ‖v‖ ^ 2 + 2 * φ * ‖v - x‖ * ‖sphereArc R x u s - x‖ := by
  let w : EuclideanSpace ℝ (Fin 3) := sphereArc R x u s - x
  have hw_orth : 2 * inner ℝ x w = -(‖w‖ ^ 2) := by
    have hα_sq : ‖x + w‖ ^ 2 = R ^ 2 := by
      have : x + w = sphereArc R x u s := by dsimp only [w]; abel
      rw [this, sphereArc_norm hR hx hu horth s]
    rw [norm_add_sq_real, hx] at hα_sq
    linarith
  have hdecomp : inner ℝ v w = inner ℝ (v - x) w + inner ℝ x w := by
    rw [inner_sub_left]; ring
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hφ.1, mul_pow, inner_smul_right, hdecomp]
  have hcs : inner ℝ (v - x) w ≤ ‖v - x‖ * ‖w‖ := real_inner_le_norm _ _
  have hnonpos : φ ^ 2 * ‖w‖ ^ 2 + 2 * φ * inner ℝ x w ≤ 0 := by
    have h1 : 2 * φ * inner ℝ x w = -(φ * ‖w‖ ^ 2) := by linear_combination φ * hw_orth
    have h2 : (φ ^ 2 - φ) * ‖w‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hφ.1, hφ.2]) (sq_nonneg _)
    linarith
  have hmul_cs : 2 * φ * inner ℝ (v - x) w ≤ 2 * φ * (‖v - x‖ * ‖w‖) :=
    mul_le_mul_of_nonneg_left hcs (by linarith [hφ.1])
  linarith

/-- **Admissible Boundary-Variation Curve stays inside `closedBall 0 R`:**
For any inward-entering, strictly-interior-convex, outward-exiting Hamiltonian trajectory
`(γ, p) = Φ (x, p₀)` on `[0, τ]`, the explicit quadratically damped variation
`c_s(t) = γ(τ t) + (1 - t)² • (sphereArc R x u s - x)` stays inside `Metric.closedBall 0 R`
for ALL `t ∈ [0, 1]` and ALL sufficiently small `|s| < s₀`! -/
theorem boundary_variation_curve_in_ball
    {R τ : ℝ} {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Φ : Phase3D → ℝ → Phase3D} {x p₀ u : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hτ : 0 < τ)
    (hlam_pos : ∀ z, 0 < lam z)
    (hlam_c : Continuous lam)
    (hΦ_init : Φ (x, p₀) 0 = (x, p₀))
    (hΦ_ode : ∀ t : ℝ, HasDerivAt (Φ (x, p₀)) (conformalHamiltonianVF lam gradLam (Φ (x, p₀) t)) t)
    (hx : ‖x‖ = R) (hu : ‖u‖ = 1) (horth : inner ℝ u x = 0)
    (hin : inner ℝ p₀ x < 0)
    (hstay : ∀ t ∈ Ioo (0 : ℝ) τ, ‖(Φ (x, p₀) t).1‖ < R)
    (hbdry : ‖(Φ (x, p₀) τ).1‖ = R)
    (hout : 0 < inner ℝ (Φ (x, p₀) τ).1 (Φ (x, p₀) τ).2) :
    ∃ s₀ > 0, ∀ s, |s| < s₀ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(Φ (x, p₀) (τ * t)).1 + (1 - t) ^ 2 • (sphereArc R x u s - x)‖ ≤ R := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => (Φ (x, p₀) (τ * t)).1
  have hγ0 : γ 0 = x := by simp [γ, hΦ_init]
  have hγ_d : ∀ t : ℝ, HasDerivAt γ
      ((τ / lam (Φ (x, p₀) (τ * t)).1) • (Φ (x, p₀) (τ * t)).2) t := by
    intro t
    have hmul : HasDerivAt (fun s : ℝ => τ * s) τ t :=
      ((hasDerivAt_id' t).const_mul τ).congr_deriv (mul_one τ)
    have h1 := hasDerivAt_phase_fst ((hΦ_ode (τ * t)).scomp t hmul)
    refine h1.congr_deriv ?_
    simp only [conformalHamiltonianVF, Prod.smul_fst, smul_smul]; congr 1; ring
  have hρ_d : ∀ t : ℝ, HasDerivAt (fun s => ‖γ s‖ ^ 2)
      ((2 * τ / lam (Φ (x, p₀) (τ * t)).1) *
        inner ℝ (Φ (x, p₀) (τ * t)).1 (Φ (x, p₀) (τ * t)).2) t := by
    intro t
    have h := (hγ_d t).inner ℝ (hγ_d t)
    have heq : (fun s => inner ℝ (γ s) (γ s)) = (fun s => ‖γ s‖ ^ 2) :=
      funext fun s => real_inner_self_eq_norm_sq _
    rw [heq] at h
    convert h using 1
    simp only [γ]
    rw [inner_smul_left, inner_smul_right, real_inner_comm]
    simp only [starRingEnd_apply, star_trivial]; ring
  let c₁ : ℝ := -(τ / lam x) * inner ℝ p₀ x
  have hc₁_pos : 0 < c₁ := by
    have h := mul_pos (div_pos hτ (hlam_pos x)) (neg_pos.2 hin)
    dsimp only [c₁]; linarith
  have hρ_d0_val : (2 * τ / lam (Φ (x, p₀) (τ * 0)).1) *
      inner ℝ (Φ (x, p₀) (τ * 0)).1 (Φ (x, p₀) (τ * 0)).2 = -2 * c₁ := by
    rw [mul_zero, hΦ_init, real_inner_comm]; dsimp only [c₁]; ring
  have hρ_d0 := hρ_d 0
  rw [hρ_d0_val] at hρ_d0
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.mem_nhdsWithin_iff.1
    ((hasDerivAt_iff_tendsto_slope.1 hρ_d0).eventually (Iio_mem_nhds (by linarith : -2 * c₁ < -c₁)))
  let δ₁ : ℝ := min (η₁ / 2) (1 / 3)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hη₁_pos) (by norm_num)
  have hzone1_sq : ∀ t ∈ Icc (0 : ℝ) δ₁, ‖γ t‖ ^ 2 ≤ R ^ 2 - c₁ * t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hγ0, hx]; simp
    · have hmem : t ∈ Metric.ball (0 : ℝ) η₁ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη₁_pos))
      have hs : slope (fun s => ‖γ s‖ ^ 2) 0 t < -c₁ := hη₁ ⟨hmem, ht_pos.ne'⟩
      rw [slope_def_field, sub_zero, hγ0, hx, div_lt_iff₀ ht_pos] at hs
      linarith
  have hγ'_c : ContinuousOn (fun t => (τ / lam (Φ (x, p₀) (τ * t)).1) • (Φ (x, p₀) (τ * t)).2)
      (Icc 0 1) := by
    have hΦ_c : Continuous (fun t => Φ (x, p₀) (τ * t)) :=
      (continuous_iff_continuousAt.2 fun t => (hΦ_ode t).continuousAt).comp
        (continuous_const.mul continuous_id)
    have hlam_comp : Continuous (fun t => lam (Φ (x, p₀) (τ * t)).1) :=
      hlam_c.comp (continuous_fst.comp hΦ_c)
    exact (continuousOn_const.div hlam_comp.continuousOn fun t _ => (hlam_pos _).ne').smul
      (continuous_snd.comp hΦ_c).continuousOn
  obtain ⟨L_γ0, hLγ0⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ'_c
  let L_γ : ℝ := max 0 L_γ0
  have hγ_lip : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - x‖ ≤ L_γ * t := by
    intro t ht
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := γ) (f' := fun s => (τ / lam (Φ (x, p₀) (τ * s)).1) • (Φ (x, p₀) (τ * s)).2)
      (fun s _ => (hγ_d s).hasDerivWithinAt)
      (fun s hs => (hLγ0 s hs).trans (le_max_right 0 L_γ0))
      (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ht
    rw [hγ0, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h1
    exact h1
  let c₂ : ℝ := (τ / lam (Φ (x, p₀) τ).1) * inner ℝ (Φ (x, p₀) τ).1 (Φ (x, p₀) τ).2
  have hc₂_pos : 0 < c₂ := mul_pos (div_pos hτ (hlam_pos _)) hout
  have hρ_d1 := hρ_d 1
  have hρ_d1_val : (2 * τ / lam (Φ (x, p₀) (τ * 1)).1) *
      inner ℝ (Φ (x, p₀) (τ * 1)).1 (Φ (x, p₀) (τ * 1)).2 = 2 * c₂ := by
    rw [mul_one]; dsimp only [c₂]; ring
  rw [hρ_d1_val] at hρ_d1
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.mem_nhdsWithin_iff.1
    ((hasDerivAt_iff_tendsto_slope.1 hρ_d1).eventually (Ioi_mem_nhds (by linarith : c₂ < 2 * c₂)))
  let δ₂ : ℝ := min (η₂ / 2) (1 / 3)
  have hδ₂_pos : 0 < δ₂ := lt_min (half_pos hη₂_pos) (by norm_num)
  have hzone2_sq : ∀ t ∈ Icc (1 - δ₂) 1, ‖γ t‖ ^ 2 ≤ R ^ 2 - c₂ * (1 - t) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · simp [γ, hbdry]
    · have hmem : t ∈ Metric.ball (1 : ℝ) η₂ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 ht_lt), neg_sub]
        have : 1 - t ≤ δ₂ := by linarith [ht.1]
        exact this.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη₂_pos))
      have hs : c₂ < slope (fun s => ‖γ s‖ ^ 2) 1 t := hη₂ ⟨hmem, ht_lt.ne⟩
      rw [slope_def_field] at hs
      have hγ1 : ‖γ 1‖ = R := by simp [γ, hbdry]
      rw [hγ1] at hs
      have hneg : t - 1 < 0 := sub_neg.2 ht_lt
      have hmul := (lt_div_iff_of_neg hneg).1 hs
      linarith
  have hmid_le : δ₁ ≤ 1 - δ₂ := by
    have h1 : δ₁ ≤ 1 / 3 := min_le_right _ _
    have h2 : δ₂ ≤ 1 / 3 := min_le_right _ _
    linarith
  have hγ_norm_c : ContinuousOn (fun t => ‖γ t‖) (Icc δ₁ (1 - δ₂)) :=
    continuous_norm.continuousOn.comp
      (fun t _ => (hγ_d t).continuousAt.continuousWithinAt) (mapsTo_univ _ _)
  obtain ⟨t_mid, ht_midI, ht_mid⟩ := isCompact_Icc.exists_isMaxOn ⟨δ₁, ⟨le_rfl, hmid_le⟩⟩ hγ_norm_c
  have hRmid_lt : ‖γ t_mid‖ < R := by
    have ht_lt1 : t_mid < 1 := by linarith [ht_midI.2, hδ₂_pos]
    have ht_ioo : τ * t_mid ∈ Ioo (0 : ℝ) τ :=
      ⟨mul_pos hτ (lt_of_lt_of_le hδ₁_pos ht_midI.1), (mul_lt_iff_lt_one_right hτ).2 ht_lt1⟩
    exact hstay (τ * t_mid) ht_ioo
  let ε_arc : ℝ := min (c₁ / (2 * L_γ + 1)) (min (c₂ / (4 * R + 1)) (R - ‖γ t_mid‖))
  have hε_pos : 0 < ε_arc :=
    lt_min (div_pos hc₁_pos (by positivity))
      (lt_min (div_pos hc₂_pos (by positivity)) (by linarith))
  have harc_c : ContinuousAt (fun s => sphereArc R x u s) 0 :=
    (sphereArc_hasDerivAt R x u 0).continuousAt
  obtain ⟨s₀, hs₀_pos, hs₀⟩ := Metric.continuousAt_iff.1 harc_c ε_arc hε_pos
  refine ⟨s₀, hs₀_pos, fun s hs t ht => ?_⟩
  have hchord : ‖sphereArc R x u s - x‖ ≤ ε_arc := by
    have hlt := hs₀ (by simpa [Real.dist_eq] using hs)
    rw [sphereArc_zero, dist_eq_norm] at hlt
    exact hlt.le
  have h1mt_nn : 0 ≤ 1 - t := by linarith [ht.2]
  have h1mt_le1 : 1 - t ≤ 1 := by linarith [ht.1]
  have hφ_in : (1 - t) ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by rw [sq]; exact (mul_le_of_le_one_left h1mt_nn h1mt_le1).trans h1mt_le1⟩
  rcases le_or_gt t δ₁ with ht1 | ht1
  · have hsq1 := hzone1_sq t ⟨ht.1, ht1⟩
    have hlip1 := hγ_lip t ht
    have hbd := boundary_variation_norm_sq_bound (v := γ t) hR.le hx hu horth s ((1 - t) ^ 2) hφ_in
    have hch1 : ‖sphereArc R x u s - x‖ ≤ c₁ / (2 * L_γ + 1) := hchord.trans (min_le_left _ _)
    have hLγ_nn : 0 ≤ L_γ := le_max_left 0 L_γ0
    have hprod : 2 * (1 - t) ^ 2 * ‖γ t - x‖ * ‖sphereArc R x u s - x‖ ≤ c₁ * t := by
      have h2 : 2 * (1 - t) ^ 2 * ‖γ t - x‖ * ‖sphereArc R x u s - x‖ ≤
          2 * 1 * (L_γ * t) * (c₁ / (2 * L_γ + 1)) := by
        have ha : 2 * (1 - t) ^ 2 * ‖γ t - x‖ ≤ 2 * 1 * (L_γ * t) := by
          have hm := mul_le_mul hφ_in.2 hlip1 (norm_nonneg _) zero_le_one
          have hm2 := mul_le_mul_of_nonneg_left hm zero_le_two
          linarith
        exact mul_le_mul ha hch1 (norm_nonneg _)
          (mul_nonneg (mul_nonneg zero_le_two zero_le_one) (mul_nonneg hLγ_nn ht.1))
      have h3 : (2 * L_γ) * (c₁ / (2 * L_γ + 1)) ≤ c₁ := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < 2 * L_γ + 1)]
        calc (2 * L_γ) * c₁ ≤ (2 * L_γ) * c₁ + c₁ := le_add_of_nonneg_right hc₁_pos.le
          _ = c₁ * (2 * L_γ + 1) := by ring
      have h4 : 2 * 1 * (L_γ * t) * (c₁ / (2 * L_γ + 1)) =
          ((2 * L_γ) * (c₁ / (2 * L_γ + 1))) * t := by ring
      rw [h4] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right h3 ht.1)
    have hsq_le : ‖γ t + (1 - t) ^ 2 • (sphereArc R x u s - x)‖ ^ 2 ≤ R ^ 2 := by linarith
    exact (sq_le_sq₀ (norm_nonneg _) hR.le).1 hsq_le
  · rcases le_or_gt (1 - δ₂) t with ht2 | ht2
    · have hsq2 := hzone2_sq t ⟨ht2, ht.2⟩
      have hbd := boundary_variation_norm_sq_bound (v := γ t) hR.le hx hu horth s
        ((1 - t) ^ 2) hφ_in
      have hγ_le_R : ‖γ t‖ ≤ R := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · simp [γ, hbdry]
        · exact (hstay (τ * t) ⟨mul_pos hτ (lt_trans hδ₁_pos ht1),
            (mul_lt_iff_lt_one_right hτ).2 hlt⟩).le
      have hdiff_le : ‖γ t - x‖ ≤ 2 * R := by
        calc ‖γ t - x‖ ≤ ‖γ t‖ + ‖x‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add hγ_le_R hx.le
          _ = 2 * R := by ring
      have hch2 : ‖sphereArc R x u s - x‖ ≤ c₂ / (4 * R + 1) :=
        hchord.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hsq_1mt : (1 - t) ^ 2 ≤ 1 - t := by
        rw [sq]; exact mul_le_of_le_one_left h1mt_nn h1mt_le1
      have hprod : 2 * (1 - t) ^ 2 * ‖γ t - x‖ * ‖sphereArc R x u s - x‖ ≤ c₂ * (1 - t) := by
        have h2 : 2 * (1 - t) ^ 2 * ‖γ t - x‖ * ‖sphereArc R x u s - x‖ ≤
            2 * (1 - t) * (2 * R) * (c₂ / (4 * R + 1)) := by
          have ha : 2 * (1 - t) ^ 2 * ‖γ t - x‖ ≤ 2 * (1 - t) * (2 * R) := by
            have hm := mul_le_mul hsq_1mt hdiff_le (norm_nonneg _) h1mt_nn
            have hm2 := mul_le_mul_of_nonneg_left hm zero_le_two
            linarith
          exact mul_le_mul ha hch2 (norm_nonneg _)
            (mul_nonneg (mul_nonneg zero_le_two h1mt_nn) (by linarith [hR]))
        have h3 : (4 * R) * (c₂ / (4 * R + 1)) ≤ c₂ := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < 4 * R + 1)]
          calc (4 * R) * c₂ ≤ (4 * R) * c₂ + c₂ := le_add_of_nonneg_right hc₂_pos.le
            _ = c₂ * (4 * R + 1) := by ring
        have h4 : 2 * (1 - t) * (2 * R) * (c₂ / (4 * R + 1)) =
            ((4 * R) * (c₂ / (4 * R + 1))) * (1 - t) := by ring
        rw [h4] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right h3 h1mt_nn)
      have hsq_le : ‖γ t + (1 - t) ^ 2 • (sphereArc R x u s - x)‖ ^ 2 ≤ R ^ 2 := by linarith
      exact (sq_le_sq₀ (norm_nonneg _) hR.le).1 hsq_le
    · have hmid_bd : ‖γ t‖ ≤ ‖γ t_mid‖ := ht_mid ⟨ht1.le, ht2.le⟩
      have hch3 : ‖sphereArc R x u s - x‖ ≤ R - ‖γ t_mid‖ :=
        hchord.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc ‖γ t + (1 - t) ^ 2 • (sphereArc R x u s - x)‖
          ≤ ‖γ t‖ + ‖(1 - t) ^ 2 • (sphereArc R x u s - x)‖ := norm_add_le _ _
        _ = ‖γ t‖ + (1 - t) ^ 2 * ‖sphereArc R x u s - x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
        _ ≤ ‖γ t_mid‖ + 1 * (R - ‖γ t_mid‖) :=
            add_le_add hmid_bd (mul_le_mul hφ_in.2 hch3 (norm_nonneg _) zero_le_one)
        _ = R := by ring

/-- **Cauchy–Schwarz Energy Upper Bound + Hamiltonian First Variation + Fermat Gauss Lemma:**
Given ANY minimizing conformal Hamiltonian trajectory `(γ, p) = Φ (x, p₀)` on `[0, τ]` for a `C¹`
positive conformal metric `g(z)(v, w) = lam z * ⟨v, w⟩`, entering strictly inward at `x ∈ S²_R`,
staying strictly inside `B_R` on `(0, τ)`, and exiting transversally at `y = γ τ ∈ S²_R`, if the
boundary distance function `d(·, y)` satisfies `d(sphereArc R x u s, y) ≤ riemLen g c_s c_s'` with
equality at `s = 0` and has derivative `D₀` along `sphereArc R x u` at `s = 0`, then **Fermat's
Theorem** forces:
`D₀ = -(√(lam x) * inner ℝ p₀ (R • u) / ‖p₀‖)`! -/
theorem hamiltonian_fermat_gauss_lemma_3D
    {R τ D₀ : ℝ} {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Φ : Phase3D → ℝ → Phase3D}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {d_bdry : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {x p₀ u : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hτ : 0 < τ)
    (hlam_pos : ∀ z, 0 < lam z)
    (hlam_d : ∀ z, HasFDerivAt lam (innerSL ℝ (gradLam z)) z)
    (hgrad_c : Continuous gradLam)
    (hg_eq : ∀ z v : EuclideanSpace ℝ (Fin 3), g z v v = lam z * ‖v‖ ^ 2)
    (hΦ_init : Φ (x, p₀) 0 = (x, p₀))
    (hΦ_ode : ∀ t : ℝ, HasDerivAt (Φ (x, p₀)) (conformalHamiltonianVF lam gradLam (Φ (x, p₀) t)) t)
    (hx : ‖x‖ = R) (hu : ‖u‖ = 1) (horth : inner ℝ u x = 0)
    (hp0 : 0 < ‖p₀‖) (hin : inner ℝ p₀ x < 0)
    (hstay : ∀ t ∈ Ioo (0 : ℝ) τ, ‖(Φ (x, p₀) t).1‖ < R)
    (hbdry : ‖(Φ (x, p₀) τ).1‖ = R)
    (hout : 0 < inner ℝ (Φ (x, p₀) τ).1 (Φ (x, p₀) τ).2)
    (hd_le : ∀ (s : ℝ) (c : AdmissibleRadialCurve R (sphereArc R x u s) (Φ (x, p₀) τ).1),
      d_bdry (sphereArc R x u s) (Φ (x, p₀) τ).1 ≤ riemLen g c.γ c.γ')
    (hd_eq0 : d_bdry x (Φ (x, p₀) τ).1 = τ * ‖p₀‖ / √(lam x))
    (hd_deriv : HasDerivAt (fun s => d_bdry (sphereArc R x u s) (Φ (x, p₀) τ).1) D₀ 0) :
    D₀ = -(√(lam x) * inner ℝ p₀ (R • u) / ‖p₀‖) := by
  have hlam_c : Continuous lam :=
    continuous_iff_continuousAt.2 fun z => (hlam_d z).continuousAt
  obtain ⟨s₀, hs₀_pos, hvar_ball⟩ := boundary_variation_curve_in_ball hR hτ hlam_pos hlam_c
    hΦ_init hΦ_ode hx hu horth hin hstay hbdry hout
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => (Φ (x, p₀) (τ * t)).1
  let P : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => τ • (Φ (x, p₀) (τ * t)).2
  let γ' : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => (1 / lam (γ t)) • P t
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (γ' t) t := by
    intro t
    have hmul : HasDerivAt (fun s : ℝ => τ * s) τ t :=
      ((hasDerivAt_id' t).const_mul τ).congr_deriv (mul_one τ)
    have h1 := hasDerivAt_phase_fst ((hΦ_ode (τ * t)).scomp t hmul)
    refine h1.congr_deriv ?_
    simp only [γ', γ, P, conformalHamiltonianVF, Prod.smul_fst, smul_smul]; congr 1; ring
  have hP_d : ∀ t : ℝ, HasDerivAt P (((1 / 2) * ‖γ' t‖ ^ 2) • gradLam (γ t)) t := by
    intro t
    have hmul : HasDerivAt (fun s : ℝ => τ * s) τ t :=
      ((hasDerivAt_id' t).const_mul τ).congr_deriv (mul_one τ)
    have h1 := (hasDerivAt_phase_snd ((hΦ_ode (τ * t)).scomp t hmul)).const_smul τ
    refine h1.congr_deriv ?_
    simp only [γ', γ, P, conformalHamiltonianVF, Prod.smul_snd, smul_smul, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    congr 1; field_simp [(hlam_pos _).ne']
  let c_s : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s t => γ t + (1 - t) ^ 2 • (sphereArc R x u s - x)
  let c_s' : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s t => γ' t + (-2 * (1 - t)) • (sphereArc R x u s - x)
  let α' : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s => (-Real.sin s) • x + Real.cos s • (R • u)
  let F : ℝ → ℝ → ℝ := fun s t => lam (c_s s t) * ‖c_s' s t‖ ^ 2
  let F' : ℝ → ℝ → ℝ := fun s t =>
    inner ℝ (gradLam (c_s s t)) ((1 - t) ^ 2 • α' s) * ‖c_s' s t‖ ^ 2 +
      lam (c_s s t) * (2 * inner ℝ (c_s' s t) ((-2 * (1 - t)) • α' s))
  let E : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..1, F s t
  have hΦ_cont : Continuous (fun t => Φ (x, p₀) (τ * t)) :=
    (continuous_iff_continuousAt.2 fun t => (hΦ_ode t).continuousAt).comp
      (continuous_const.mul continuous_id)
  have hγ_cont : Continuous γ := continuous_fst.comp hΦ_cont
  have hP_cont : Continuous P := (continuous_const (y := τ)).smul (continuous_snd.comp hΦ_cont)
  have hγ'_cont : Continuous γ' :=
    (continuous_const.div (hlam_c.comp hγ_cont) fun t => (hlam_pos _).ne').smul hP_cont
  have harc_cont : Continuous (sphereArc R x u) :=
    ((Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const))
  have harc'_cont : Continuous α' :=
    ((Real.continuous_sin.neg.smul continuous_const).add
      (Real.continuous_cos.smul continuous_const))
  have hcs_cont : Continuous (fun p : ℝ × ℝ => c_s p.1 p.2) :=
    (hγ_cont.comp continuous_snd).add
      ((((continuous_const.sub continuous_snd).pow 2).smul
        ((harc_cont.comp continuous_fst).sub continuous_const)))
  have hcs'_cont : Continuous (fun p : ℝ × ℝ => c_s' p.1 p.2) :=
    (hγ'_cont.comp continuous_snd).add
      ((((continuous_const.mul (continuous_const.sub continuous_snd)).smul
        ((harc_cont.comp continuous_fst).sub continuous_const))))
  have hF_cont : Continuous (fun p : ℝ × ℝ => F p.1 p.2) :=
    (hlam_c.comp hcs_cont).mul ((continuous_norm.comp hcs'_cont).pow 2)
  have hF'_cont : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) := by
    dsimp only [F']
    have h1 : Continuous (fun p : ℝ × ℝ => (1 - p.2) ^ 2 • α' p.1) :=
      ((continuous_const.sub continuous_snd).pow 2).smul (harc'_cont.comp continuous_fst)
    have h2 : Continuous (fun p : ℝ × ℝ => (-2 * (1 - p.2)) • α' p.1) :=
      (continuous_const.mul (continuous_const.sub continuous_snd)).smul
        (harc'_cont.comp continuous_fst)
    exact ((hgrad_c.comp hcs_cont).inner h1).mul ((continuous_norm.comp hcs'_cont).pow 2) |>.add
      ((hlam_c.comp hcs_cont).mul (continuous_const.mul (hcs'_cont.inner h2)))
  have hH_const := conformal_hamiltonian_const_Icc hτ.le
    (γ := fun s => (Φ (x, p₀) s).1) (p := fun s => (Φ (x, p₀) s).2)
    (fun t _ => hlam_pos _) (fun t _ => (hΦ_ode t).hasDerivWithinAt)
    (fun t _ => ((hlam_d _).comp_hasDerivAt t
      (hasDerivAt_phase_fst (hΦ_ode t))).hasDerivWithinAt)
  let L : ℝ := τ * ‖p₀‖ / √(lam x)
  have hL_pos : 0 < L := div_pos (mul_pos hτ hp0) (Real.sqrt_pos.2 (hlam_pos x))
  have hF0_const : ∀ t ∈ Icc (0 : ℝ) 1, F 0 t = L ^ 2 := by
    intro t ht
    have hτt : τ * t ∈ Icc (0 : ℝ) τ := ⟨mul_nonneg hτ.le ht.1, by nlinarith [ht.2]⟩
    have hH := hH_const (τ * t) hτt
    rw [hΦ_init, conformalHamiltonian, conformalHamiltonian] at hH
    have h1 : c_s 0 t = γ t := by simp [c_s, sphereArc_zero]
    have h2 : c_s' 0 t = γ' t := by simp [c_s', sphereArc_zero]
    dsimp only [F]
    rw [h1, h2]
    have hnorm_γ' : ‖γ' t‖ ^ 2 = τ ^ 2 * ‖(Φ (x, p₀) (τ * t)).2‖ ^ 2 / lam (γ t) ^ 2 := by
      simp only [γ', P, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (hlam_pos _)),
        abs_of_pos hτ, mul_pow, div_pow, one_pow]
      ring
    rw [hnorm_γ']
    have hlam_t : lam (γ t) ≠ 0 := (hlam_pos _).ne'
    have hlam_x : lam x ≠ 0 := (hlam_pos x).ne'
    have hH' : ‖(Φ (x, p₀) (τ * t)).2‖ ^ 2 / lam (γ t) = ‖p₀‖ ^ 2 / lam x := by
      dsimp only [γ]; field_simp [hlam_t, hlam_x] at hH ⊢; linarith
    dsimp only [L]
    rw [div_pow, mul_pow, Real.sq_sqrt (hlam_pos x).le]
    calc lam (γ t) * (τ ^ 2 * ‖(Φ (x, p₀) (τ * t)).2‖ ^ 2 / lam (γ t) ^ 2)
        = τ ^ 2 * (‖(Φ (x, p₀) (τ * t)).2‖ ^ 2 / lam (γ t)) := by field_simp [hlam_t]
      _ = τ ^ 2 * (‖p₀‖ ^ 2 / lam x) := by rw [hH']
      _ = τ ^ 2 * ‖p₀‖ ^ 2 / lam x := by ring
  have hE0_eq : E 0 = L ^ 2 := by
    dsimp only [E]
    have hc : ∫ t in (0 : ℝ)..1, F 0 t = ∫ _ in (0 : ℝ)..1, L ^ 2 :=
      intervalIntegral.integral_congr fun t ht =>
        hF0_const t (by simpa [Set.uIcc_of_le zero_le_one] using ht)
    rw [hc, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  -- Dominated differentiation of `E(s)` at `s = 0`
  obtain ⟨M_bd, hM_bd⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hF'_cont.continuousOn (s := Icc (-s₀ / 2) (s₀ / 2) ×ˢ Icc (0 : ℝ) 1))
  have hF_deriv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, HasDerivAt (fun s' => F s' t) (F' s t) s := by
    intro t _ s
    have hcs_d : HasDerivAt (fun s' => c_s s' t) ((1 - t) ^ 2 • α' s) s := by
      have h1 := ((sphereArc_hasDerivAt R x u s).sub_const x).const_smul ((1 - t) ^ 2)
      exact ((hasDerivAt_const s (γ t)).add h1).congr_deriv (zero_add _)
    have hcs'_d : HasDerivAt (fun s' => c_s' s' t) ((-2 * (1 - t)) • α' s) s := by
      have h1 := ((sphereArc_hasDerivAt R x u s).sub_const x).const_smul (-2 * (1 - t))
      exact ((hasDerivAt_const s (γ' t)).add h1).congr_deriv (zero_add _)
    have hlam_d' : HasDerivAt (fun s' => lam (c_s s' t))
        (inner ℝ (gradLam (c_s s t)) ((1 - t) ^ 2 • α' s)) s := by
      have h := (hlam_d (c_s s t)).comp_hasDerivAt s hcs_d
      exact h
    have hnorm_d : HasDerivAt (fun s' => ‖c_s' s' t‖ ^ 2)
        (2 * inner ℝ (c_s' s t) ((-2 * (1 - t)) • α' s)) s := by
      have h := hcs'_d.inner ℝ hcs'_d
      have heq : (fun s' => inner ℝ (c_s' s' t) (c_s' s' t)) = (fun s' => ‖c_s' s' t‖ ^ 2) :=
        funext fun s' => real_inner_self_eq_norm_sq _
      rw [heq] at h
      convert h using 1
      rw [real_inner_comm (c_s' s t)]; ring
    exact hlam_d'.mul hnorm_d
  have hE_deriv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (x₀ := (0 : ℝ)) (s := Icc (-s₀ / 2) (s₀ / 2)) (bound := fun _ => max 0 M_bd)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun s =>
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ht s hs => by
      have htI : t ∈ Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
      exact (hM_bd (s, t) ⟨hs, htI⟩).trans (le_max_right 0 M_bd))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht s _ => by
      have htI : t ∈ Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
      exact hF_deriv t htI s)).2
  let η : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => (1 - t) ^ 2 • (R • u)
  let η' : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => (-2 * (1 - t)) • (R • u)
  have hη_d : ∀ t : ℝ, HasDerivAt η (η' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2 * (1 - t)) t := by
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (zero_sub 1)
      have hsq := hsub.pow 2
      convert hsq using 1; ring
    exact h1.smul_const (R • u)
  have hftc_d : ∀ t : ℝ, HasDerivAt (fun s => 2 * inner ℝ (P s) (η s)) (F' 0 t) t := by
    intro t
    have h := ((hP_d t).inner ℝ (hη_d t)).const_mul 2
    convert h using 1
    have hcs0 : c_s 0 t = γ t := by simp [c_s, sphereArc_zero]
    have hcs'0 : c_s' 0 t = γ' t := by simp [c_s', sphereArc_zero]
    have hα0 : α' 0 = R • u := by simp [α']
    dsimp only [F', η, η']
    rw [hcs0, hcs'0, hα0]
    have h1 : lam (γ t) * inner ℝ (γ' t) ((-2 * (1 - t)) • R • u) =
        inner ℝ (P t) ((-2 * (1 - t)) • R • u) := by
      dsimp only [γ']; rw [real_inner_smul_left]; field_simp [(hlam_pos (γ t)).ne']
    have h2 : inner ℝ ((1 / 2 * ‖γ' t‖ ^ 2) • gradLam (γ t)) ((1 - t) ^ 2 • R • u) =
        (1 / 2 * ‖γ' t‖ ^ 2) * inner ℝ (gradLam (γ t)) ((1 - t) ^ 2 • R • u) :=
      real_inner_smul_left _ _ _
    rw [h2]
    linear_combination 2 * h1
  have hE'_val : ∫ t in (0 : ℝ)..1, F' 0 t = -2 * τ * inner ℝ p₀ (R • u) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hftc_d t)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
    rw [hftc]
    have hη1 : η 1 = 0 := by simp [η]
    have hη0 : η 0 = R • u := by simp [η]
    have hP0 : P 0 = τ • p₀ := by simp [P, hΦ_init]
    rw [hη1, inner_zero_right, mul_zero, zero_sub, hη0, hP0, real_inner_smul_left]
    ring
  rw [hE'_val] at hE_deriv
  have hE_d : HasDerivAt E (-2 * τ * inner ℝ p₀ (R • u)) 0 := hE_deriv
  have hsqrtE_d : HasDerivAt (fun s => √(E s))
      (-(√(lam x) * inner ℝ p₀ (R • u) / ‖p₀‖)) 0 := by
    have h := hE_d.sqrt (by rw [hE0_eq]; exact (sq_pos_of_pos hL_pos).ne')
    convert h using 1
    rw [hE0_eq, Real.sqrt_sq hL_pos.le]
    dsimp only [L]
    field_simp [hτ.ne', hp0.ne', (Real.sqrt_pos.2 (hlam_pos x)).ne']
  -- Cauchy–Schwarz upper bound: `d_bdry (α s) y ≤ riemLen g c c' ≤ √(E s)` for `|s| < s₀`
  have hupper : ∀ s, |s| < s₀ → d_bdry (sphereArc R x u s) (Φ (x, p₀) τ).1 ≤ √(E s) := by
    intro s hs
    let c : AdmissibleRadialCurve R (sphereArc R x u s) (Φ (x, p₀) τ).1 :=
      { γ := c_s s
        γ' := c_s' s
        hasDeriv := fun t _ => by
          have hφ : HasDerivAt (fun u' : ℝ => (1 - u') ^ 2) (-2 * (1 - t)) t := by
            have hsub : HasDerivAt (fun u' : ℝ => 1 - u') (-1) t :=
              ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (zero_sub 1)
            convert hsub.pow 2 using 1; ring
          exact ((hγ_d t).add (hφ.smul_const (sphereArc R x u s - x))).hasDerivWithinAt
        cont_deriv := (hcs'_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        in_ball := fun t ht => hvar_ball s hs t ht
        start_eq := by simp [c_s, γ, hΦ_init]
        end_eq := by simp [c_s, γ] }
    have h1 := hd_le s c
    have hcs_sq : riemLen g c.γ c.γ' ≤ √(E s) := by
      have hlen_eq : riemLen g c.γ c.γ' = ∫ t in (0 : ℝ)..1, √(F s t) := by
        rw [riemLen]
        refine intervalIntegral.integral_congr fun t _ => ?_
        dsimp only [c, F]; rw [hg_eq]
      rw [hlen_eq]
      have hF_nn : ∀ t, 0 ≤ F s t := fun t => mul_nonneg (hlam_pos _).le (sq_nonneg _)
      have hF_int : IntervalIntegrable (fun t => F s t) volume 0 1 :=
        (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
      have hsqrt_int : IntervalIntegrable (fun t => √(F s t)) volume 0 1 :=
        (Real.continuous_sqrt.comp
          (hF_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
      have hE_nn : 0 ≤ E s := intervalIntegral.integral_nonneg zero_le_one fun t _ => hF_nn t
      rcases eq_or_lt_of_le hE_nn with hE0 | hEpos
      · have hzero : ∫ t in (0 : ℝ)..1, √(F s t) ≤ 0 := by
          refine le_of_forall_pos_le_add fun ε hε => ?_
          have hpt : ∀ t, √(F s t) ≤ F s t / (2 * ε) + ε / 2 := fun t => by
            have h1 : 0 ≤ (√(F s t) - ε) ^ 2 := sq_nonneg _
            rw [sub_sq, Real.sq_sqrt (hF_nn t)] at h1
            have : 2 * ε * √(F s t) ≤ F s t + ε ^ 2 := by linarith
            rw [show F s t / (2 * ε) + ε / 2 = (F s t + ε ^ 2) / (2 * ε) by
              field_simp [hε.ne']]
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ε)]
            linarith
          have hint_r : IntervalIntegrable (fun t => F s t / (2 * ε) + ε / 2) volume 0 1 :=
            (hF_int.div_const (2 * ε)).add intervalIntegrable_const
          calc ∫ t in (0 : ℝ)..1, √(F s t)
              ≤ ∫ t in (0 : ℝ)..1, (F s t / (2 * ε) + ε / 2) :=
                intervalIntegral.integral_mono_on zero_le_one hsqrt_int hint_r fun t _ => hpt t
            _ = E s / (2 * ε) + ε / 2 := by
                rw [intervalIntegral.integral_add (hF_int.div_const _) intervalIntegrable_const,
                  intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul,
                  sub_zero, one_mul]
            _ ≤ 0 + ε := by rw [← hE0, zero_div]; linarith
        rw [← hE0, Real.sqrt_zero]; exact hzero
      · set M : ℝ := √(E s)
        have hM_pos : 0 < M := Real.sqrt_pos.2 hEpos
        have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (√(F s t) - M) ^ 2 :=
          intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
        have hexp : ∫ t in (0 : ℝ)..1, (√(F s t) - M) ^ 2 =
            E s - 2 * M * (∫ t in (0 : ℝ)..1, √(F s t)) + M ^ 2 := by
          have hcongr : ∫ t in (0 : ℝ)..1, (√(F s t) - M) ^ 2 =
              ∫ t in (0 : ℝ)..1, ((F s t - 2 * M * √(F s t)) + M ^ 2) :=
            intervalIntegral.integral_congr fun t _ => by
              rw [sub_sq, Real.sq_sqrt (hF_nn t)]; ring
          rw [hcongr,
            intervalIntegral.integral_add (hF_int.sub (hsqrt_int.const_mul (2 * M)))
              intervalIntegrable_const,
            intervalIntegral.integral_sub hF_int (hsqrt_int.const_mul (2 * M)),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
            sub_zero, one_mul]
        have hM_sq : E s = M ^ 2 := (Real.sq_sqrt hE_nn).symm
        rw [hexp, hM_sq] at hnn
        nlinarith
    exact h1.trans hcs_sq
  have hmin : IsLocalMin (fun s => √(E s) - d_bdry (sphereArc R x u s) (Φ (x, p₀) τ).1) 0 := by
    refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) hs₀_pos) fun s hs => ?_
    have hs_lt : |s| < s₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have h0 : √(E 0) - d_bdry (sphereArc R x u 0) (Φ (x, p₀) τ).1 = 0 := by
      rw [sphereArc_zero, hE0_eq, Real.sqrt_sq hL_pos.le, hd_eq0]; dsimp only [L]; ring
    dsimp only
    rw [h0]
    linarith [hupper s hs_lt]
  have hzero := hmin.hasDerivAt_eq_zero (hsqrtE_d.sub hd_deriv)
  linarith

/-- **Equal Exit Times `nonradialExitTime R lam₁ Φ₁ = nonradialExitTime R lam₀ Φ₀` on
`stereoInwardBase R lam₀` (Completely Discharges `hτ_eq` and `htan` in `#1511`!):**
Combines `#1504`'s `f|_{S²_R} = 0`, `hamiltonian_fermat_gauss_lemma_3D` for BOTH `g₁` and `g₀`,
`equal_speed_tan_inward_implies_eq` (`#1504`), homogeneous momentum scaling (Section 1), and
exit-time uniqueness (Section 2)! -/
theorem nonradial_conformal_equal_exitTime_3D
    {R c_H : ℝ} {n : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam₁ gradLam₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {hessLam₁ hessLam₀ : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    {Φ₁ Φ₀ : Phase3D → ℝ → Phase3D}
    (hR : 0 < R) (hcH : 0 < c_H)
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hf_c : ContinuousOn f (Metric.closedBall 0 R))
    (hlam₁_pos : ∀ x, 0 < (1 + f x) * n ‖x‖ ^ 2)
    (hlam₀_pos : ∀ x : EuclideanSpace ℝ (Fin 3), 0 < n ‖x‖ ^ 2)
    (hlam₁_d : ∀ x, HasFDerivAt (fun z => (1 + f z) * n ‖z‖ ^ 2) (innerSL ℝ (gradLam₁ x)) x)
    (hlam₀_d : ∀ x, HasFDerivAt (fun z => n ‖z‖ ^ 2) (innerSL ℝ (gradLam₀ x)) x)
    (hgrad₁_d : ∀ x, HasFDerivAt gradLam₁ (hessLam₁ x) x)
    (hgrad₀_d : ∀ x, HasFDerivAt gradLam₀ (hessLam₀ x) x)
    (hDX₀_cont : Continuous (conformalHamiltonianJacobian (fun z => n ‖z‖ ^ 2) gradLam₀ hessLam₀))
    (hherg₁ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      c_H ≤ nonradialHerglotzFactor (fun z => (1 + f z) * n ‖z‖ ^ 2) gradLam₁ x)
    (hherg₀ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      c_H ≤ nonradialHerglotzFactor (fun z => n ‖z‖ ^ 2) gradLam₀ x)
    (hΦ₁_init : ∀ q : Phase3D, Φ₁ q 0 = q)
    (hΦ₁_ode : ∀ q : Phase3D, ∀ t : ℝ,
      HasDerivAt (Φ₁ q)
        (conformalHamiltonianVF (fun z => (1 + f z) * n ‖z‖ ^ 2) gradLam₁ (Φ₁ q t)) t)
    (hΦ₀_init : ∀ q : Phase3D, Φ₀ q 0 = q)
    (hΦ₀_ode : ∀ q : Phase3D, ∀ t : ℝ,
      HasDerivAt (Φ₀ q) (conformalHamiltonianVF (fun z => n ‖z‖ ^ 2) gradLam₀ (Φ₀ q t)) t)
    (hdist : ∀ a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist (conformalPerturbMetric n f) R a b = radialBdryDist n R a b)
    (hsimple₁ : ∀ q : Phase3D, isInwardPhase R (fun z => (1 + f z) * n ‖z‖ ^ 2) q →
      let τ₁ := nonradialExitTime R (fun z => (1 + f z) * n ‖z‖ ^ 2) Φ₁ q
      riemBdryDist (conformalPerturbMetric n f) R q.1 (Φ₁ q τ₁).1 =
        τ₁ * ‖q.2‖ / √((1 + f q.1) * n ‖q.1‖ ^ 2))
    (hsimple₀ : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, x ≠ y →
        ∃ q₀ : EuclideanSpace ℝ (Fin 3), ∃ τ₀' > 0,
          0 < ‖q₀‖ ∧ inner ℝ q₀ x < 0 ∧
          (∀ t ∈ Ioo (0 : ℝ) τ₀', ‖(Φ₀ (x, q₀) t).1‖ < R) ∧
          (Φ₀ (x, q₀) τ₀').1 = y ∧
          0 < inner ℝ (Φ₀ (x, q₀) τ₀').1 (Φ₀ (x, q₀) τ₀').2 ∧
          radialBdryDist n R x y = τ₀' * ‖q₀‖ / √(n ‖x‖ ^ 2))
    (hbdry_diff : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, x ≠ y →
      ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → inner ℝ u x = 0 →
        DifferentiableAt ℝ (fun s => radialBdryDist n R (sphereArc R x u s) y) 0) :
    ∀ w ∈ stereoInwardBase R (fun z => n ‖z‖ ^ 2),
      nonradialExitTime R (fun z => (1 + f z) * n ‖z‖ ^ 2) Φ₁
          (stereoSphere R (w.1 0) (w.1 1), w.2) =
        nonradialExitTime R (fun z => n ‖z‖ ^ 2) Φ₀
          (stereoSphere R (w.1 0) (w.1 1), w.2) := by
  let lam₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => (1 + f z) * n ‖z‖ ^ 2
  let lam₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => n ‖z‖ ^ 2
  have hgrad₁_c : Continuous gradLam₁ :=
    continuous_iff_continuousAt.2 fun x => (hgrad₁_d x).continuousAt
  have hgrad₀_c : Continuous gradLam₀ :=
    continuous_iff_continuousAt.2 fun x => (hgrad₀_d x).continuousAt
  have hf_nn : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, 0 ≤ 1 + f z := fun z _ =>
    ((mul_pos_iff_of_pos_right (hlam₀_pos z)).1 (hlam₁_pos z)).le
  intro w hw
  let x : EuclideanSpace ℝ (Fin 3) := stereoSphere R (w.1 0) (w.1 1)
  let p : EuclideanSpace ℝ (Fin 3) := w.2
  have hx_norm : ‖x‖ = R := stereoSphere_norm hR.le _ _
  have hx_sph : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R :=
    stereoSphere_mem_sphere hR.le _ _
  have hfx : f x = 0 :=
    nonradial_conformal_boundary_determination_3D hR hn_c hn_pos hf_c hf_nn hdist x hx_sph
  have hlam_eq_x : lam₁ x = lam₀ x := by simp [lam₁, lam₀, hfx]
  have hin_p : inner ℝ p x < 0 := by
    dsimp only [x]; rw [stereoSphere, inner_smul_right]
    exact mul_neg_of_pos_of_neg hR hw.1
  have hq_inw₀ : isInwardPhase R lam₀ (x, p) := ⟨hx_norm, hin_p, hw.2.1, hw.2.2⟩
  have hq_inw₁ : isInwardPhase R lam₁ (x, p) :=
    ⟨hx_norm, hin_p, hw.2.1, by rw [hlam_eq_x]; exact hw.2.2⟩
  have hspec₁ := nonradialExitTime_spec_3D hR hcH hlam₁_pos hlam₁_d hherg₁ hΦ₁_init hΦ₁_ode hq_inw₁
  have hspec₀ := nonradialExitTime_spec_3D hR hcH hlam₀_pos hlam₀_d hherg₀ hΦ₀_init hΦ₀_ode hq_inw₀
  set τ₁ := nonradialExitTime R lam₁ Φ₁ (x, p)
  set τ₀ := nonradialExitTime R lam₀ Φ₀ (x, p)
  let y₁ : EuclideanSpace ℝ (Fin 3) := (Φ₁ (x, p) τ₁).1
  have hy₁_sph : y₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
    rw [Metric.mem_sphere, dist_zero_right]; exact hspec₁.2.1
  have hd_val : radialBdryDist n R x y₁ = τ₁ * ‖p‖ / √(lam₀ x) := by
    rw [← hdist x hx_sph y₁ hy₁_sph, ← hlam_eq_x]
    exact hsimple₁ (x, p) hq_inw₁
  have hxy_ne : x ≠ y₁ := by
    intro heq
    have h0 : radialBdryDist n R x y₁ = 0 := by
      rw [heq]
      have hle : radialBdryDist n R y₁ y₁ ≤ 0 := by
        rw [← riemBdryDist_conformalMetric (fun r hr => (hn_pos r hr).le)]
        let c0 : AdmissibleRadialCurve R y₁ y₁ :=
          { γ := fun _ => y₁
            γ' := fun _ => 0
            hasDeriv := fun t _ => (hasDerivAt_const t y₁).hasDerivWithinAt
            cont_deriv := continuousOn_const
            in_ball := fun _ _ => hspec₁.2.1.le
            start_eq := rfl
            end_eq := rfl }
        have h := riemBdryDist_le (conformalMetric n) c0
        have hz : riemLen (conformalMetric n) c0.γ c0.γ' = 0 := by
          simp [riemLen, c0]
        linarith
      exact le_antisymm hle (by
        rw [← riemBdryDist_conformalMetric (fun r hr => (hn_pos r hr).le)]
        exact riemBdryDist_nonneg (conformalMetric n) hspec₁.2.1.le hspec₁.2.1.le)
    have hpos : 0 < τ₁ * ‖p‖ / √(lam₀ x) :=
      div_pos (mul_pos hspec₁.1 hw.2.1) (Real.sqrt_pos.2 (hlam₀_pos x))
    linarith
  obtain ⟨q₀, τ₀', hτ₀'_pos, hq₀_pos, hq₀_in, hq₀_int, hq₀_end, hq₀_out, hq₀_min⟩ :=
    hsimple₀ x hx_sph y₁ hy₁_sph hxy_ne
  let α : ℝ := ‖p‖ / ‖q₀‖
  have hα_pos : 0 < α := div_pos hw.2.1 hq₀_pos
  let q₀_s : EuclideanSpace ℝ (Fin 3) := α • q₀
  let τ₀_s : ℝ := τ₀' / α
  have hτ₀s_pos : 0 < τ₀_s := div_pos hτ₀'_pos hα_pos
  have hq₀s_norm : ‖q₀_s‖ = ‖p‖ := by
    rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
    dsimp only [α]; field_simp [hq₀_pos.ne']
  have hq₀s_in : inner ℝ q₀_s x < 0 := by
    rw [inner_smul_left]; simp only [starRingEnd_apply, star_trivial]
    exact mul_neg_of_pos_of_neg hα_pos hq₀_in
  have hscale : ∀ t ≥ 0, Φ₀ (x, q₀_s) t = ((Φ₀ (x, q₀) (α * t)).1, α • (Φ₀ (x, q₀) (α * t)).2) :=
    fun t ht => conformal_hamiltonian_flow_momentum_scale hlam₀_pos hlam₀_d hgrad₀_d hDX₀_cont
      hΦ₀_init hΦ₀_ode (x, q₀) hα_pos ht
  have hq₀s_end : (Φ₀ (x, q₀_s) τ₀_s).1 = y₁ := by
    rw [hscale τ₀_s hτ₀s_pos.le]
    have : α * τ₀_s = τ₀' := by dsimp only [τ₀_s]; field_simp [hα_pos.ne']
    rw [this]; exact hq₀_end
  have hq₀s_int : ∀ t ∈ Ioo (0 : ℝ) τ₀_s, ‖(Φ₀ (x, q₀_s) t).1‖ < R := by
    intro t ht
    rw [hscale t ht.1.le]
    exact hq₀_int (α * t) ⟨mul_pos hα_pos ht.1, by
      have : α * τ₀_s = τ₀' := by dsimp only [τ₀_s]; field_simp [hα_pos.ne']
      nlinarith [ht.2]⟩
  have hq₀s_out : 0 < inner ℝ (Φ₀ (x, q₀_s) τ₀_s).1 (Φ₀ (x, q₀_s) τ₀_s).2 := by
    rw [hscale τ₀_s hτ₀s_pos.le]
    have : α * τ₀_s = τ₀' := by dsimp only [τ₀_s]; field_simp [hα_pos.ne']
    rw [this, inner_smul_right]
    exact mul_pos hα_pos hq₀_out
  have hq₀s_min : radialBdryDist n R x y₁ = τ₀_s * ‖q₀_s‖ / √(lam₀ x) := by
    rw [hq₀_min, hq₀s_norm]
    dsimp only [τ₀_s, α, lam₀]
    field_simp [hq₀_pos.ne', hw.2.1.ne', (Real.sqrt_pos.2 (hlam₀_pos x)).ne']
    rw [div_self hw.2.1.ne']
  -- Prove `⟨p, u⟩ = ⟨q₀_s, u⟩` for every tangent `u ⊥ x` via Fermat Gauss Lemma
  have htan_eq : ∀ u : EuclideanSpace ℝ (Fin 3), inner ℝ u x = 0 →
      inner ℝ p u = inner ℝ q₀_s u := by
    intro u horth
    by_cases hu0 : ‖u‖ = 0
    · have : u = 0 := norm_eq_zero.1 hu0; simp [this]
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
      let û : EuclideanSpace ℝ (Fin 3) := (1 / ‖u‖) • u
      have hû_norm : ‖û‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hu_pos.ne']
      have hû_orth : inner ℝ û x = 0 := by
        rw [inner_smul_left, horth]; simp
      have hdiff := hbdry_diff x hx_sph y₁ hy₁_sph hxy_ne û hû_norm hû_orth
      set D₀ := deriv (fun s => radialBdryDist n R (sphereArc R x û s) y₁) 0
      have hd_d : HasDerivAt (fun s => radialBdryDist n R (sphereArc R x û s) y₁) D₀ 0 :=
        hdiff.hasDerivAt
      have hD₁ : D₀ = -(√(lam₁ x) * inner ℝ p (R • û) / ‖p‖) :=
        hamiltonian_fermat_gauss_lemma_3D (g := conformalPerturbMetric n f)
          (d_bdry := radialBdryDist n R) hR hspec₁.1 hlam₁_pos hlam₁_d hgrad₁_c
          (fun z v => by rw [conformalPerturbMetric_apply, real_inner_self_eq_norm_sq])
          (hΦ₁_init (x, p)) (hΦ₁_ode (x, p)) hx_norm hû_norm hû_orth hw.2.1 hin_p
          hspec₁.2.2.1 hspec₁.2.1 hspec₁.2.2.2.1
          (fun s c => by
            have hα_sph : sphereArc R x û s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
              rw [Metric.mem_sphere, dist_zero_right]
              exact sphereArc_norm hR.le hx_norm hû_norm hû_orth s
            rw [← hdist _ hα_sph y₁ hy₁_sph]
            exact riemBdryDist_le (conformalPerturbMetric n f) c)
          (by rw [hd_val, hlam_eq_x]) hd_d
      have hD₀ : D₀ = -(√(lam₀ x) * inner ℝ q₀_s (R • û) / ‖q₀_s‖) :=
        hamiltonian_fermat_gauss_lemma_3D (g := conformalMetric n)
          (d_bdry := radialBdryDist n R) hR hτ₀s_pos hlam₀_pos hlam₀_d hgrad₀_c
          (fun z v => by rw [conformalMetric_apply, real_inner_self_eq_norm_sq])
          (hΦ₀_init (x, q₀_s)) (hΦ₀_ode (x, q₀_s)) hx_norm hû_norm hû_orth
          (by rw [hq₀s_norm]; exact hw.2.1) hq₀s_in hq₀s_int
          (by rw [hq₀s_end]; exact hspec₁.2.1) hq₀s_out
          (fun s c => by
            rw [← riemBdryDist_conformalMetric (fun r hr => (hn_pos r hr).le)]
            exact riemBdryDist_le (conformalMetric n) c)
          (by rw [hq₀s_end]; exact hq₀s_min)
          (by simpa [hq₀s_end] using hd_d)
      rw [hlam_eq_x] at hD₁
      rw [hq₀s_norm] at hD₀
      have hcancel : inner ℝ p (R • û) = inner ℝ q₀_s (R • û) := by
        have heq : √(lam₀ x) * inner ℝ p (R • û) / ‖p‖ =
            √(lam₀ x) * inner ℝ q₀_s (R • û) / ‖p‖ := by linarith
        have hs_pos : 0 < √(lam₀ x) := Real.sqrt_pos.2 (hlam₀_pos x)
        have h1 : √(lam₀ x) * inner ℝ p (R • û) = √(lam₀ x) * inner ℝ q₀_s (R • û) :=
          (div_left_inj₀ hw.2.1.ne').1 heq
        exact mul_left_cancel₀ hs_pos.ne' h1
      rw [inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right] at hcancel
      have h2 := mul_left_cancel₀ hR.ne' hcancel
      exact mul_left_cancel₀ (one_div_ne_zero hu_pos.ne') h2
  have hq₀s_eq_p : q₀_s = p :=
    equal_speed_tan_inward_implies_eq hR hx_norm hq₀s_norm
      (fun u horth => (htan_eq u horth).symm) hin_p.le hq₀s_in.le
  have hτ₀_eq_s : τ₀_s = τ₀ := by
    refine hspec₀.2.2.2.2 τ₀_s hτ₀s_pos (fun t ht => ?_) ?_
    · rw [← hq₀s_eq_p]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [hΦ₀_init]; exact hx_norm.le
      · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
        · rw [hq₀s_end]; exact hspec₁.2.1.le
        · exact (hq₀s_int t ⟨ht_pos, ht_lt⟩).le
    · rw [← hq₀s_eq_p, hq₀s_end]; exact hspec₁.2.1
  have hτ₁_eq_s : τ₁ = τ₀_s := by
    have heq : τ₁ * ‖p‖ / √(lam₀ x) = τ₀_s * ‖p‖ / √(lam₀ x) := by
      rw [← hd_val, hq₀s_min, hq₀s_norm]
    have h1 := (div_left_inj₀ (Real.sqrt_pos.2 (hlam₀_pos x)).ne').1 heq
    exact mul_right_cancel₀ hw.2.1.ne' h1
  exact hτ₁_eq_s.trans hτ₀_eq_s

/-- **CROWN JEWEL 2 — 3D Non-Radial Conformal Equal-Volume Theorem, flow-box hypotheses
discharged (its conclusion is the hypothesis of `#1510`'s
`conformalPerturb_eq_zero_of_riemVol3D_le`):**
For ANY `C²` positive non-radial Herglotz-convex conformal perturbation `g₁ = (1 + f) g₀` around an
arbitrary-amplitude `C²` curved Herglotz radial metric `g₀ = n(‖x‖)² |dx|²` on `B_R ⊂ ℝ³`, under
equal boundary distances `riemBdryDist (conformalPerturbMetric n f) R = radialBdryDist n R`,
simplicity, and boundary-arc differentiability of `radialBdryDist`, proves:
`riemVol3D (fun z => (1 + f z) * n ‖z‖ ^ 2) R = riemVol3D (fun z => n ‖z‖ ^ 2) R`
with none of the intermediate flow-box hypotheses (`DΨ`, `τ`, `hΨ_d`, `hΨ_inj`, `hdet`, `hcov`,
`hτ_meas`, `hτ_eq`, `htan`, `C_lip`). Still assumed: simplicity of both metrics (`hsimple₁`,
`hsimple₀`, `hbdry_diff`), where `hsimple₁` is a minimizing property of the unknown metric; and
the positivity and regularity hypotheses `hlam₁_pos`, `hlam₁_d`, `hgrad₁_d`, `hDX₁_cont` are
asked on all of `ℝ³`, not only on `B_R`, so `f` and `n` need positive `C²` extensions to all of
space. The conclusion is equal volume, not `f = 0`. -/
theorem nonradial_conformal_assembled_equal_volume_3D
    {R c_H : ℝ} {n : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam₁ gradLam₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {hessLam₁ hessLam₀ : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    {Φ₁ Φ₀ : Phase3D → ℝ → Phase3D}
    (hR : 0 < R) (hcH : 0 < c_H)
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hf_c : ContinuousOn f (Metric.closedBall 0 R))
    (hlam₁_pos : ∀ x, 0 < (1 + f x) * n ‖x‖ ^ 2)
    (hlam₀_pos : ∀ x : EuclideanSpace ℝ (Fin 3), 0 < n ‖x‖ ^ 2)
    (hlam₁_d : ∀ x, HasFDerivAt (fun z => (1 + f z) * n ‖z‖ ^ 2) (innerSL ℝ (gradLam₁ x)) x)
    (hlam₀_d : ∀ x, HasFDerivAt (fun z => n ‖z‖ ^ 2) (innerSL ℝ (gradLam₀ x)) x)
    (hgrad₁_d : ∀ x, HasFDerivAt gradLam₁ (hessLam₁ x) x)
    (hgrad₀_d : ∀ x, HasFDerivAt gradLam₀ (hessLam₀ x) x)
    (hDX₁_cont : Continuous (conformalHamiltonianJacobian
      (fun z => (1 + f z) * n ‖z‖ ^ 2) gradLam₁ hessLam₁))
    (hDX₀_cont : Continuous (conformalHamiltonianJacobian (fun z => n ‖z‖ ^ 2) gradLam₀ hessLam₀))
    (hherg₁ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      c_H ≤ nonradialHerglotzFactor (fun z => (1 + f z) * n ‖z‖ ^ 2) gradLam₁ x)
    (hherg₀ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      c_H ≤ nonradialHerglotzFactor (fun z => n ‖z‖ ^ 2) gradLam₀ x)
    (hΦ₁_init : ∀ q : Phase3D, Φ₁ q 0 = q)
    (hΦ₁_ode : ∀ q : Phase3D, ∀ t : ℝ,
      HasDerivAt (Φ₁ q)
        (conformalHamiltonianVF (fun z => (1 + f z) * n ‖z‖ ^ 2) gradLam₁ (Φ₁ q t)) t)
    (hΦ₀_init : ∀ q : Phase3D, Φ₀ q 0 = q)
    (hΦ₀_ode : ∀ q : Phase3D, ∀ t : ℝ,
      HasDerivAt (Φ₀ q) (conformalHamiltonianVF (fun z => n ‖z‖ ^ 2) gradLam₀ (Φ₀ q t)) t)
    (hdist : ∀ a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist (conformalPerturbMetric n f) R a b = radialBdryDist n R a b)
    (hsimple₁ : ∀ q : Phase3D, isInwardPhase R (fun z => (1 + f z) * n ‖z‖ ^ 2) q →
      let τ₁ := nonradialExitTime R (fun z => (1 + f z) * n ‖z‖ ^ 2) Φ₁ q
      riemBdryDist (conformalPerturbMetric n f) R q.1 (Φ₁ q τ₁).1 =
        τ₁ * ‖q.2‖ / √((1 + f q.1) * n ‖q.1‖ ^ 2))
    (hsimple₀ : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, x ≠ y →
        ∃ q₀ : EuclideanSpace ℝ (Fin 3), ∃ τ₀' > 0,
          0 < ‖q₀‖ ∧ inner ℝ q₀ x < 0 ∧
          (∀ t ∈ Ioo (0 : ℝ) τ₀', ‖(Φ₀ (x, q₀) t).1‖ < R) ∧
          (Φ₀ (x, q₀) τ₀').1 = y ∧
          0 < inner ℝ (Φ₀ (x, q₀) τ₀').1 (Φ₀ (x, q₀) τ₀').2 ∧
          radialBdryDist n R x y = τ₀' * ‖q₀‖ / √(n ‖x‖ ^ 2))
    (hbdry_diff : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, x ≠ y →
      ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → inner ℝ u x = 0 →
        DifferentiableAt ℝ (fun s => radialBdryDist n R (sphereArc R x u s) y) 0) :
    riemVol3D (fun z => (1 + f z) * n ‖z‖ ^ 2) R = riemVol3D (fun z => n ‖z‖ ^ 2) R := by
  let lam₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => (1 + f z) * n ‖z‖ ^ 2
  let lam₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => n ‖z‖ ^ 2
  have hf_nn : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, 0 ≤ 1 + f z := fun z _ =>
    ((mul_pos_iff_of_pos_right (hlam₀_pos z)).1 (hlam₁_pos z)).le
  have hlam₀_c : Continuous lam₀ :=
    continuous_iff_continuousAt.2 fun x => (hlam₀_d x).continuousAt
  have hvol₁ := nonradial_conformal_assembled_santalo_volume_3D hR hcH hlam₁_pos hlam₁_d hgrad₁_d
    hDX₁_cont hherg₁ hΦ₁_init hΦ₁_ode
  have hvol₀ := nonradial_conformal_assembled_santalo_volume_3D hR hcH hlam₀_pos hlam₀_d hgrad₀_d
    hDX₀_cont hherg₀ hΦ₀_init hΦ₀_ode
  have hτ_eq := nonradial_conformal_equal_exitTime_3D hR hcH hn_c hn_pos hf_c hlam₁_pos hlam₀_pos
    hlam₁_d hlam₀_d hgrad₁_d hgrad₀_d hDX₀_cont hherg₁ hherg₀ hΦ₁_init hΦ₁_ode hΦ₀_init hΦ₀_ode
    hdist hsimple₁ hsimple₀ hbdry_diff
  have hlam_bdry : ∀ u v : ℝ, lam₁ (stereoSphere R u v) = lam₀ (stereoSphere R u v) := by
    intro u v
    have hfx := nonradial_conformal_boundary_determination_3D hR hn_c hn_pos hf_c hf_nn hdist
      (stereoSphere R u v) (stereoSphere_mem_sphere hR.le u v)
    simp [lam₁, lam₀, hfx]
  have hbase_eq : stereoInwardBase R lam₁ = stereoInwardBase R lam₀ := by
    ext w; simp only [stereoInwardBase, Set.mem_ofPred_eq, hlam_bdry]
  have hflux_eq : ∀ w : StereoBase5D, stereoFluxWeight R lam₁ w = stereoFluxWeight R lam₀ w :=
    fun w => by simp only [stereoFluxWeight, hlam_bdry]
  have hW_meas : MeasurableSet (stereoInwardBase R lam₀) :=
    (stereoInwardBase_isOpen hR.le hlam₀_c.continuousOn).measurableSet
  have hint_eq :
      ∫⁻ w in stereoInwardBase R lam₁,
        ENNReal.ofReal (stereoFluxWeight R lam₁ w) *
          ENNReal.ofReal (nonradialExitTime R lam₁ Φ₁ (stereoSphere R (w.1 0) (w.1 1), w.2)) =
      ∫⁻ w in stereoInwardBase R lam₀,
        ENNReal.ofReal (stereoFluxWeight R lam₀ w) *
          ENNReal.ofReal (nonradialExitTime R lam₀ Φ₀ (stereoSphere R (w.1 0) (w.1 1), w.2)) := by
    rw [hbase_eq]
    refine setLIntegral_congr_fun hW_meas fun w hw => ?_
    rw [hflux_eq w, hτ_eq w hw]
  have hofReal : ENNReal.ofReal ((4 / 3) * π * riemVol3D lam₁ R) =
      ENNReal.ofReal ((4 / 3) * π * riemVol3D lam₀ R) := by
    rw [hvol₁, hint_eq, ← hvol₀]
  have hmul : (4 / 3) * π * riemVol3D lam₁ R = (4 / 3) * π * riemVol3D lam₀ R :=
    (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (by positivity) (riemVol3D_nonneg lam₁ R))
      (mul_nonneg (by positivity) (riemVol3D_nonneg lam₀ R))).1 hofReal
  exact mul_left_cancel₀ (by positivity) hmul

/-- Simplicity of a conformal metric with global Hamiltonian flow `Φ` on `B_R`:
every inward boundary trajectory minimizes `d_bdry` between its entry and exit points, with length
`τ * ‖q.2‖ / √(lam q.1)`. -/
def IsSimpleInwardFlow (R : ℝ) (lam : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Φ : Phase3D → ℝ → Phase3D)
    (d_bdry : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ q : Phase3D, isInwardPhase R lam q →
    let τ := nonradialExitTime R lam Φ q
    d_bdry q.1 (Φ q τ).1 = τ * ‖q.2‖ / √(lam q.1)

/-- Simplicity of a radial background metric `g₀ = n(‖x‖)² |dx|²` with global Hamiltonian flow `Φ₀`
on `B_R`: every pair of distinct boundary points `x ≠ y ∈ S²_R` is joined by a strictly interior,
transversally exiting minimizing trajectory of `Φ₀`, and `radialBdryDist n R (·) y` is
differentiable along boundary great-circle arcs at `s = 0`. -/
def IsSimpleBackgroundFlow (R : ℝ) (n : ℝ → ℝ) (Φ₀ : Phase3D → ℝ → Phase3D) : Prop :=
  (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
    ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, x ≠ y →
      ∃ q₀ : EuclideanSpace ℝ (Fin 3), ∃ τ₀' > 0,
        0 < ‖q₀‖ ∧ inner ℝ q₀ x < 0 ∧
        (∀ t ∈ Ioo (0 : ℝ) τ₀', ‖(Φ₀ (x, q₀) t).1‖ < R) ∧
        (Φ₀ (x, q₀) τ₀').1 = y ∧
        0 < inner ℝ (Φ₀ (x, q₀) τ₀').1 (Φ₀ (x, q₀) τ₀').2 ∧
        radialBdryDist n R x y = τ₀' * ‖q₀‖ / √(n ‖x‖ ^ 2)) ∧
  (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
    ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, x ≠ y →
    ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → inner ℝ u x = 0 →
      DifferentiableAt ℝ (fun s => radialBdryDist n R (sphereArc R x u s) y) 0)

/-- **Clean Interface Wrapper (`0 < 1 + f` + Named Simplicity Hypotheses):**
States `nonradial_conformal_assembled_equal_volume_3D` with explicit `0 < 1 + f x` and the named
simplicity predicates `IsSimpleInwardFlow` and `IsSimpleBackgroundFlow`.
(Here `C²` regularity of `λ₁ = (1 + f) n²` and `λ₀ = n²` is given directly via `hlam_d`, `hgrad_d`,
and `hDX_cont`, which follow from `ContDiff ℝ 2` of `f` and `n`.) -/
theorem nonradial_conformal_equal_volume_of_simple_3D
    {R c_H : ℝ} {n : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam₁ gradLam₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {hessLam₁ hessLam₀ : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    {Φ₁ Φ₀ : Phase3D → ℝ → Phase3D}
    (hR : 0 < R) (hcH : 0 < c_H)
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hf_c : ContinuousOn f (Metric.closedBall 0 R))
    (hf_pos : ∀ x : EuclideanSpace ℝ (Fin 3), 0 < 1 + f x)
    (hlam₀_pos : ∀ x : EuclideanSpace ℝ (Fin 3), 0 < n ‖x‖ ^ 2)
    (hlam₁_d : ∀ x, HasFDerivAt (fun z => (1 + f z) * n ‖z‖ ^ 2) (innerSL ℝ (gradLam₁ x)) x)
    (hlam₀_d : ∀ x, HasFDerivAt (fun z => n ‖z‖ ^ 2) (innerSL ℝ (gradLam₀ x)) x)
    (hgrad₁_d : ∀ x, HasFDerivAt gradLam₁ (hessLam₁ x) x)
    (hgrad₀_d : ∀ x, HasFDerivAt gradLam₀ (hessLam₀ x) x)
    (hDX₁_cont : Continuous (conformalHamiltonianJacobian
      (fun z => (1 + f z) * n ‖z‖ ^ 2) gradLam₁ hessLam₁))
    (hDX₀_cont : Continuous (conformalHamiltonianJacobian (fun z => n ‖z‖ ^ 2) gradLam₀ hessLam₀))
    (hherg₁ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      c_H ≤ nonradialHerglotzFactor (fun z => (1 + f z) * n ‖z‖ ^ 2) gradLam₁ x)
    (hherg₀ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      c_H ≤ nonradialHerglotzFactor (fun z => n ‖z‖ ^ 2) gradLam₀ x)
    (hΦ₁_init : ∀ q : Phase3D, Φ₁ q 0 = q)
    (hΦ₁_ode : ∀ q : Phase3D, ∀ t : ℝ,
      HasDerivAt (Φ₁ q)
        (conformalHamiltonianVF (fun z => (1 + f z) * n ‖z‖ ^ 2) gradLam₁ (Φ₁ q t)) t)
    (hΦ₀_init : ∀ q : Phase3D, Φ₀ q 0 = q)
    (hΦ₀_ode : ∀ q : Phase3D, ∀ t : ℝ,
      HasDerivAt (Φ₀ q) (conformalHamiltonianVF (fun z => n ‖z‖ ^ 2) gradLam₀ (Φ₀ q t)) t)
    (hdist : ∀ a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist (conformalPerturbMetric n f) R a b = radialBdryDist n R a b)
    (hsimple₁ : IsSimpleInwardFlow R (fun z => (1 + f z) * n ‖z‖ ^ 2) Φ₁
      (riemBdryDist (conformalPerturbMetric n f) R))
    (hsimple₀ : IsSimpleBackgroundFlow R n Φ₀) :
    riemVol3D (fun z => (1 + f z) * n ‖z‖ ^ 2) R = riemVol3D (fun z => n ‖z‖ ^ 2) R :=
  nonradial_conformal_assembled_equal_volume_3D hR hcH hn_c hn_pos hf_c
    (fun x => mul_pos (hf_pos x) (hlam₀_pos x)) hlam₀_pos hlam₁_d hlam₀_d hgrad₁_d hgrad₀_d
    hDX₁_cont hDX₀_cont hherg₁ hherg₀ hΦ₁_init hΦ₁_ode hΦ₀_init hΦ₀_ode hdist
    hsimple₁ hsimple₀.1 hsimple₀.2

/-! ## Section 4: Concrete 3D Witnesses (`quadIndex 1 10` & Euclidean `f = 0` Non-Vacuity) -/

/-- Concrete local Lipschitz regularity of the conformal Hamiltonian vector field for the strongly
curved large-amplitude Herglotz background `quadIndex 1 10` (`n(r) = 1 + 10 r²`) on ANY closed
ball `Metric.closedBall z r` in 6D phase space `T^* ℝ³`. -/
theorem quadIndex_conformalHamiltonianVF_lipschitzOn_closedBall
    (z : Phase3D) (r : ℝ) :
    ∃ K : ℝ≥0,
      LipschitzOnWith K
        (conformalHamiltonianVF
          (fun x : EuclideanSpace ℝ (Fin 3) => quadIndex 1 10 ‖x‖ ^ 2)
          (fun x : EuclideanSpace ℝ (Fin 3) => (4 * 10 * quadIndex 1 10 ‖x‖) • x))
        (Metric.closedBall z r) := by
  have hlam_pos : ∀ x : EuclideanSpace ℝ (Fin 3), 0 < quadIndex 1 10 ‖x‖ ^ 2 := fun x =>
    sq_pos_of_pos (by dsimp only [quadIndex]; positivity)
  have hlam_d : ∀ x : EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => quadIndex 1 10 ‖y‖ ^ 2)
        (innerSL ℝ ((4 * 10 * quadIndex 1 10 ‖x‖) • x)) x := fun x => by
    have h := quadIndex_sq_hasFDerivAt (V := EuclideanSpace ℝ (Fin 3)) 1 10 x
    convert h using 1
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [innerSL_apply_apply, smul_apply, smul_eq_mul, real_inner_smul_left]
  have hgrad_d : ∀ x : EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => (4 * 10 * quadIndex 1 10 ‖y‖) • y)
        (quadIndexHessLam 1 10 x) x := fun x => by
    have hsc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => 4 * 10 * quadIndex 1 10 ‖y‖)
        ((8 * 10 ^ 2) • innerSL ℝ x) x := by
      unfold quadIndex
      have hsq := hasFDerivAt_norm_sq_real x
      have h1 := ((hasFDerivAt_const (1 : ℝ) x).add (hsq.const_mul 10)).const_mul (4 * 10)
      convert h1 using 1
      refine ContinuousLinearMap.ext fun v => ?_
      simp [smul_eq_mul]; ring
    have hid : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => z)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x := hasFDerivAt_id x
    have hprod := (hsc.smul hid).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hderiv :
        (4 * 10 * quadIndex 1 10 ‖x‖) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
          ((8 * 10 ^ 2) • innerSL ℝ x).smulRight x = quadIndexHessLam 1 10 x := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp [quadIndexHessLam]
      congr 1; ring
    rw [hderiv] at hprod
    exact hprod
  have hDX_cont : Continuous (conformalHamiltonianJacobian
      (fun x : EuclideanSpace ℝ (Fin 3) => quadIndex 1 10 ‖x‖ ^ 2)
      (fun x : EuclideanSpace ℝ (Fin 3) => (4 * 10 * quadIndex 1 10 ‖x‖) • x)
      (quadIndexHessLam 1 10)) := by
    let E3 := EuclideanSpace ℝ (Fin 3)
    have hsmulR_E : ∀ {f : Phase3D → (E3 →L[ℝ] ℝ)} {g : Phase3D → E3},
        Continuous f → Continuous g → Continuous (fun q => (f q).smulRight (g q)) :=
      fun hf hg => ((ContinuousLinearMap.smulRightL ℝ E3 E3).continuous.comp hf).clm_apply hg
    have hsmulR_P : ∀ {f : Phase3D → (Phase3D →L[ℝ] ℝ)} {g : Phase3D → E3},
        Continuous f → Continuous g → Continuous (fun q => (f q).smulRight (g q)) :=
      fun hf hg => ((ContinuousLinearMap.smulRightL ℝ Phase3D E3).continuous.comp hf).clm_apply hg
    have hcomp_R : ∀ {f : Phase3D → (E3 →L[ℝ] ℝ)} (P : Phase3D →L[ℝ] E3),
        Continuous f → Continuous (fun q => (f q).comp P) :=
      fun P hf => ((ContinuousLinearMap.compL ℝ Phase3D E3 ℝ).continuous.comp hf).clm_apply
        continuous_const
    have hcomp_E : ∀ {f : Phase3D → (E3 →L[ℝ] E3)} (P : Phase3D →L[ℝ] E3),
        Continuous f → Continuous (fun q => (f q).comp P) :=
      fun P hf => ((ContinuousLinearMap.compL ℝ Phase3D E3 E3).continuous.comp hf).clm_apply
        continuous_const
    have hprod_c : ∀ {A B : Phase3D → (Phase3D →L[ℝ] E3)},
        Continuous A → Continuous B → Continuous (fun q => (A q).prod (B q)) := by
      intro A B hA hB
      have heq : (fun q => (A q).prod (B q)) =
          (fun q => (ContinuousLinearMap.inl ℝ E3 E3).comp (A q) +
            (ContinuousLinearMap.inr ℝ E3 E3).comp (B q)) := by
        funext q; apply ContinuousLinearMap.ext; intro v; simp
      rw [heq]
      exact (((ContinuousLinearMap.compL ℝ Phase3D E3 Phase3D)
          (ContinuousLinearMap.inl ℝ E3 E3)).continuous.comp hA).add
        (((ContinuousLinearMap.compL ℝ Phase3D E3 Phase3D)
          (ContinuousLinearMap.inr ℝ E3 E3)).continuous.comp hB)
    unfold conformalHamiltonianJacobian
    have hlam_c : Continuous (fun q : Phase3D => quadIndex 1 10 ‖q.1‖ ^ 2) := by
      unfold quadIndex; fun_prop
    have hgrad_c : Continuous (fun q : Phase3D => (4 * 10 * quadIndex 1 10 ‖q.1‖) • q.1) := by
      unfold quadIndex; fun_prop
    have hhess_c : Continuous (fun q : Phase3D => quadIndexHessLam 1 10 q.1) := by
      unfold quadIndexHessLam quadIndex
      have h1 : Continuous (fun q : Phase3D =>
          (4 * 10 * (1 + 10 * ‖q.1‖ ^ 2)) • ContinuousLinearMap.id ℝ E3) := by fun_prop
      have hlin : Continuous (fun q : Phase3D => (8 * 10 ^ 2 : ℝ) • innerSL ℝ q.1) :=
        (continuous_const (y := (8 * 10 ^ 2 : ℝ))).smul
          ((innerSL ℝ).continuous.comp continuous_fst)
      exact h1.add (hsmulR_E hlin continuous_fst)
    have hne : ∀ q : Phase3D, quadIndex 1 10 ‖q.1‖ ^ 2 ≠ 0 := fun q => (hlam_pos q.1).ne'
    have hdX1 : Continuous (fun q : Phase3D =>
        (-((1 / (quadIndex 1 10 ‖q.1‖ ^ 2) ^ 2) •
          ((innerSL ℝ ((4 * 10 * quadIndex 1 10 ‖q.1‖) • q.1)).comp
            (ContinuousLinearMap.fst ℝ E3 E3)))).smulRight q.2 +
          (1 / quadIndex 1 10 ‖q.1‖ ^ 2) • ContinuousLinearMap.snd ℝ E3 E3) := by
      have hsc1 : Continuous (fun q : Phase3D => 1 / (quadIndex 1 10 ‖q.1‖ ^ 2) ^ 2) :=
        continuous_const.div (hlam_c.pow 2) fun q => pow_ne_zero 2 (hne q)
      have hlin1 := (hsc1.smul (hcomp_R (ContinuousLinearMap.fst ℝ E3 E3)
        ((innerSL ℝ).continuous.comp hgrad_c))).neg
      exact (hsmulR_P hlin1 continuous_snd).add
        ((continuous_const.div hlam_c hne).smul continuous_const)
    have hdX2 : Continuous (fun q : Phase3D =>
        (((1 / (quadIndex 1 10 ‖q.1‖ ^ 2) ^ 2) •
            ((innerSL ℝ q.2).comp (ContinuousLinearMap.snd ℝ E3 E3))) -
          ((‖q.2‖ ^ 2 / (quadIndex 1 10 ‖q.1‖ ^ 2) ^ 3) •
            ((innerSL ℝ ((4 * 10 * quadIndex 1 10 ‖q.1‖) • q.1)).comp
              (ContinuousLinearMap.fst ℝ E3 E3)))).smulRight
            ((4 * 10 * quadIndex 1 10 ‖q.1‖) • q.1) +
          (‖q.2‖ ^ 2 / (2 * (quadIndex 1 10 ‖q.1‖ ^ 2) ^ 2)) •
            ((quadIndexHessLam 1 10 q.1).comp (ContinuousLinearMap.fst ℝ E3 E3))) := by
      have hsc1 : Continuous (fun q : Phase3D => 1 / (quadIndex 1 10 ‖q.1‖ ^ 2) ^ 2) :=
        continuous_const.div (hlam_c.pow 2) fun q => pow_ne_zero 2 (hne q)
      have hsc2 : Continuous (fun q : Phase3D => ‖q.2‖ ^ 2 / (quadIndex 1 10 ‖q.1‖ ^ 2) ^ 3) :=
        ((continuous_norm.comp continuous_snd).pow 2).div (hlam_c.pow 3)
          fun q => pow_ne_zero 3 (hne q)
      have hsc3 : Continuous (fun q : Phase3D =>
          ‖q.2‖ ^ 2 / (2 * (quadIndex 1 10 ‖q.1‖ ^ 2) ^ 2)) :=
        ((continuous_norm.comp continuous_snd).pow 2).div
          (continuous_const.mul (hlam_c.pow 2))
          fun q => mul_ne_zero two_ne_zero (pow_ne_zero 2 (hne q))
      have hlin := (hsc1.smul (hcomp_R (ContinuousLinearMap.snd ℝ E3 E3)
        ((innerSL ℝ).continuous.comp continuous_snd))).sub
        (hsc2.smul (hcomp_R (ContinuousLinearMap.fst ℝ E3 E3)
          ((innerSL ℝ).continuous.comp hgrad_c)))
      exact (hsmulR_P hlin hgrad_c).add
        (hsc3.smul (hcomp_E (ContinuousLinearMap.fst ℝ E3 E3) hhess_c))
    exact hprod_c hdX1 hdX2
  exact conformalHamiltonianVF_lipschitzOn_closedBall hlam_pos hlam_d hgrad_d hDX_cont z r

/-- Exact Euclidean boundary distance on `B_1 ⊂ ℝ³`: `radialBdryDist (fun _ => 1) 1 x y = ‖x - y‖`
for all `x, y ∈ closedBall 0 1`. -/
theorem radialBdryDist_one_eq_norm {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    radialBdryDist (fun _ => (1 : ℝ)) 1 x y = ‖x - y‖ := by
  rw [← riemBdryDist_conformalMetric (fun _ _ => zero_le_one)]
  apply le_antisymm
  · have h0 := riemBdryDist_conformalPerturb_le_chord
      (n := fun _ => (1 : ℝ)) (f := fun _ => (0 : ℝ)) (M := 1) hx hy
      continuousOn_const (fun _ _ => zero_le_one) continuousOn_const
      (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    have hmet : conformalPerturbMetric (V := EuclideanSpace ℝ (Fin 3))
        (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) =
        conformalMetric (V := EuclideanSpace ℝ (Fin 3)) (fun _ => (1 : ℝ)) :=
      funext fun z => conformalPerturbMetric_zero_eq _ z
    rw [hmet, one_mul, norm_sub_rev] at h0
    exact h0
  · refine le_riemBdryDist (conformalMetric (fun _ => (1 : ℝ))) hx hy fun c => ?_
    have hcont_γ : ContinuousOn c.γ (Icc 0 1) :=
      fun t ht => (c.hasDeriv t ht).continuousWithinAt
    have hftc : ∫ t in (0 : ℝ)..1, c.γ' t = c.γ 1 - c.γ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont_γ
        (fun t ht => (c.hasDeriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
        (c.cont_deriv.intervalIntegrable_of_Icc zero_le_one)
    rw [c.start_eq, c.end_eq] at hftc
    have hnorm : ‖y - x‖ ≤ ∫ t in (0 : ℝ)..1, ‖c.γ' t‖ := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    have hlen : riemLen (conformalMetric (fun _ => (1 : ℝ))) c.γ c.γ' =
        ∫ t in (0 : ℝ)..1, ‖c.γ' t‖ :=
      intervalIntegral.integral_congr fun t _ => by
        simp [conformalMetric_self, Real.sqrt_sq (norm_nonneg _)]
    rw [hlen, norm_sub_rev]
    exact hnorm

/-- **Concrete `f = 0` Non-Vacuity Witness with a Real Global ODE Flow
(`Φ_e (x, p) t = (x + t • p, p)`):**
Verifies simultaneously that EVERY SINGLE HYPOTHESIS of
`nonradial_conformal_equal_volume_of_simple_3D` holds for the concrete Euclidean flow `Φ_e` on
`B_1 ⊂ ℝ³` (`n ≡ 1`, `f ≡ 0`, `c_H = 1`), confirming non-vacuity of the entire theorem stack! -/
theorem eucl_nonvacuity_equal_volume_witness_3D :
    riemVol3D (fun _ : EuclideanSpace ℝ (Fin 3) => (1 + (0 : ℝ)) * (1 : ℝ) ^ 2) 1 =
      riemVol3D (fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℝ) ^ 2) 1 := by
  let Φ_e : Phase3D → ℝ → Phase3D := fun q t => (q.1 + t • q.2, q.2)
  have hlam₀_pos : ∀ _ : EuclideanSpace ℝ (Fin 3), 0 < (1 : ℝ) ^ 2 := fun _ => by norm_num
  have hlam₁_pos : ∀ _ : EuclideanSpace ℝ (Fin 3), 0 < (1 + (0 : ℝ)) * (1 : ℝ) ^ 2 :=
    fun _ => by norm_num
  have hlam₁_d : ∀ x : EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 3) => (1 + (0 : ℝ)) * (1 : ℝ) ^ 2)
        (innerSL ℝ (0 : EuclideanSpace ℝ (Fin 3))) x := fun x => by
    rw [map_zero]; exact hasFDerivAt_const _ x
  have hlam₀_d : ∀ x : EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℝ) ^ 2)
        (innerSL ℝ (0 : EuclideanSpace ℝ (Fin 3))) x := fun x => by
    rw [map_zero]; exact hasFDerivAt_const _ x
  have hgrad_d : ∀ x : EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 3) => (0 : EuclideanSpace ℝ (Fin 3)))
        (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) x :=
    fun x => hasFDerivAt_const _ x
  have hDX₁_cont : Continuous (conformalHamiltonianJacobian
      (fun _ : EuclideanSpace ℝ (Fin 3) => (1 + (0 : ℝ)) * (1 : ℝ) ^ 2)
      (fun _ => 0) (fun _ => 0)) := by
    have heq : conformalHamiltonianJacobian
        (fun _ : EuclideanSpace ℝ (Fin 3) => (1 + (0 : ℝ)) * (1 : ℝ) ^ 2)
        (fun _ => 0) (fun _ => 0) =
        fun _ => (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3))).prod 0 := by
      funext q; refine ContinuousLinearMap.ext fun v => ?_; simp [conformalHamiltonianJacobian]
    rw [heq]; exact continuous_const
  have hDX₀_cont : Continuous (conformalHamiltonianJacobian
      (fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℝ) ^ 2)
      (fun _ => 0) (fun _ => 0)) := by
    have heq : conformalHamiltonianJacobian
        (fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℝ) ^ 2)
        (fun _ => 0) (fun _ => 0) =
        fun _ => (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3))).prod 0 := by
      funext q; refine ContinuousLinearMap.ext fun v => ?_; simp [conformalHamiltonianJacobian]
    rw [heq]; exact continuous_const
  have hherg₁ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (1 : ℝ) ≤ nonradialHerglotzFactor
        (fun _ : EuclideanSpace ℝ (Fin 3) => (1 + (0 : ℝ)) * (1 : ℝ) ^ 2) (fun _ => 0) x := by
    intro x _; unfold nonradialHerglotzFactor; simp
  have hherg₀ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (1 : ℝ) ≤ nonradialHerglotzFactor
        (fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℝ) ^ 2) (fun _ => 0) x := by
    intro x _; unfold nonradialHerglotzFactor; simp
  have hΦ_init : ∀ q : Phase3D, Φ_e q 0 = q := fun q => by simp [Φ_e]
  have hΦ_ode₁ : ∀ q : Phase3D, ∀ t : ℝ,
      HasDerivAt (Φ_e q)
        (conformalHamiltonianVF
          (fun _ : EuclideanSpace ℝ (Fin 3) => (1 + (0 : ℝ)) * (1 : ℝ) ^ 2)
          (fun _ => 0) (Φ_e q t)) t := by
    intro q t
    have h1 : HasDerivAt (fun s : ℝ => q.1 + s • q.2) q.2 t := by
      have h := (hasDerivAt_const t q.1).add ((hasDerivAt_id' t).smul_const q.2)
      rw [zero_add, one_smul] at h; exact h
    have hp := h1.prodMk (hasDerivAt_const t q.2)
    convert hp using 1
    simp [conformalHamiltonianVF, Φ_e]
  have hΦ_ode₀ : ∀ q : Phase3D, ∀ t : ℝ,
      HasDerivAt (Φ_e q)
        (conformalHamiltonianVF (fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℝ) ^ 2)
          (fun _ => 0) (Φ_e q t)) t := by
    intro q t
    convert hΦ_ode₁ q t using 1
    simp [conformalHamiltonianVF]
  have hmet : conformalPerturbMetric (fun _ => (1 : ℝ)) (fun _ : EuclideanSpace ℝ (Fin 3) => 0) =
      conformalMetric (fun _ => (1 : ℝ)) :=
    funext fun z => conformalPerturbMetric_zero_eq _ z
  have hdist : ∀ a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        riemBdryDist (conformalPerturbMetric (fun _ => (1 : ℝ)) (fun _ => 0)) 1 a b =
          radialBdryDist (fun _ => (1 : ℝ)) 1 a b := by
    intro a _ b _
    rw [hmet, riemBdryDist_conformalMetric (fun _ _ => zero_le_one)]
  have hsimple₁ : IsSimpleInwardFlow 1
      (fun _ : EuclideanSpace ℝ (Fin 3) => (1 + (0 : ℝ)) * (1 : ℝ) ^ 2) Φ_e
      (riemBdryDist (conformalPerturbMetric (fun _ => (1 : ℝ)) (fun _ => 0)) 1) := by
    intro q hq
    have hspec := nonradialExitTime_spec_3D one_pos one_pos hlam₁_pos hlam₁_d hherg₁
      hΦ_init hΦ_ode₁ hq
    set τ := nonradialExitTime 1
      (fun _ : EuclideanSpace ℝ (Fin 3) => (1 + (0 : ℝ)) * (1 : ℝ) ^ 2) Φ_e q
    dsimp only
    rw [hmet, riemBdryDist_conformalMetric (fun _ _ => zero_le_one),
      radialBdryDist_one_eq_norm hq.1.le hspec.2.1.le]
    have hdiff : q.1 - (Φ_e q τ).1 = -(τ • q.2) := by dsimp only [Φ_e]; abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hspec.1.le]
    norm_num
  have hsimple₀ : IsSimpleBackgroundFlow 1 (fun _ => (1 : ℝ)) Φ_e := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      have hy1 : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy
      have hne_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy.symm)
      have hsq : ‖y - x‖ ^ 2 = 2 - 2 * inner ℝ y x := by
        rw [norm_sub_sq_real, hx1, hy1]; ring
      have hlt1 : inner ℝ y x < 1 := by nlinarith [sq_pos_of_pos hne_pos]
      refine ⟨y - x, 1, one_pos, hne_pos, ?_, ?_, ?_, ?_, ?_⟩
      · rw [inner_sub_left, real_inner_self_eq_norm_sq, hx1]; linarith
      · intro t ht
        have hsqt : ‖(Φ_e (x, y - x) t).1‖ ^ 2 < 1 ^ 2 := by
          dsimp only [Φ_e]
          rw [norm_add_sq_real, hx1, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
            hx1, real_inner_comm y x, norm_smul, Real.norm_of_nonneg ht.1.le, mul_pow, hsq]
          have hpos : 0 < 2 * t * (1 - t) * (1 - inner ℝ y x) := by
            have h1 : 0 < 2 * t := by linarith [ht.1]
            have h2 : 0 < 1 - t := by linarith [ht.2]
            have h3 : 0 < 1 - inner ℝ y x := by linarith
            exact mul_pos (mul_pos h1 h2) h3
          linarith
        exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 hsqt
      · simp [Φ_e]
      · simp only [Φ_e, one_smul, add_sub_cancel]
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hy1]; linarith
      · rw [radialBdryDist_one_eq_norm hx1.le hy1.le, norm_sub_rev]
        norm_num
    · intro x hx y hy hxy u hu horth
      have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      have hy1 : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy
      have hfun : (fun s => radialBdryDist (fun _ => (1 : ℝ)) 1 (sphereArc 1 x u s) y) =
          (fun s => √(‖sphereArc 1 x u s - y‖ ^ 2)) := by
        funext s
        rw [radialBdryDist_one_eq_norm (sphereArc_norm zero_le_one hx1 hu horth s).le hy1.le,
          Real.sqrt_sq (norm_nonneg _)]
      rw [hfun]
      have hdiff_d := (sphereArc_hasDerivAt 1 x u 0).sub_const y
      have hsq_d : HasDerivAt (fun s => ‖sphereArc 1 x u s - y‖ ^ 2)
          (inner ℝ (sphereArc 1 x u 0 - y)
              ((-Real.sin 0) • x + Real.cos 0 • ((1 : ℝ) • u)) +
            inner ℝ ((-Real.sin 0) • x + Real.cos 0 • ((1 : ℝ) • u))
              (sphereArc 1 x u 0 - y)) 0 := by
        have h := hdiff_d.inner ℝ hdiff_d
        have heq : (fun s => inner ℝ (sphereArc 1 x u s - y) (sphereArc 1 x u s - y)) =
            (fun s => ‖sphereArc 1 x u s - y‖ ^ 2) :=
          funext fun s => real_inner_self_eq_norm_sq _
        rwa [heq] at h
      have hpos : 0 < ‖sphereArc 1 x u 0 - y‖ ^ 2 := by
        rw [sphereArc_zero]
        exact sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy))
      exact (hsq_d.sqrt hpos.ne').differentiableAt
  exact nonradial_conformal_equal_volume_of_simple_3D (c_H := 1)
    one_pos one_pos continuousOn_const (fun _ _ => one_pos) continuousOn_const
    (fun _ => by norm_num) hlam₀_pos hlam₁_d hlam₀_d hgrad_d hgrad_d hDX₁_cont hDX₀_cont
    hherg₁ hherg₀ hΦ_init hΦ_ode₁ hΦ_init hΦ_ode₀ hdist hsimple₁ hsimple₀

end MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D
