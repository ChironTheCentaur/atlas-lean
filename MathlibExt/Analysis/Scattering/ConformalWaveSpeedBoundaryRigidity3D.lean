/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.GaugeFreeSaintVenantBoundaryRigidity3D

/-!
# Direct Gauge-Free 3D Conformal Wave-Speed Disjoint-Patch Boundary Rigidity & Log-Stability

Rung 4 of `BDRY-RIGIDITY-3D-PARTIAL` (**Mukhometov–Romanov / Kinematic Seismic Travel-Time
Tomography from Disjoint Antipodal Boundary Caps `Γ_- × Γ_+`, `Γ_- ∩ Γ_+ = ∅`**):

While general anisotropic Riemannian metrics `g = I + h` admit an infinite-dimensional
diffeomorphism gauge kernel `h = symGrad3D v` (`Rung 3`), **conformal / isotropic acoustic
wave-speed metrics** `g(z) = (1 + c(z)) I₃ = I₃ + conformalAniso3D c z` have **zero gauge
ambiguity** for compactly supported perturbations `supp c ⊂ closedBall 0 R_0`! This module proves
both **exact disjoint-patch uniqueness `c₁ = c₂`** and **direct gauge-free quantitative logarithmic
`L²(ℝ³)` stability** from nonlinear Riemannian travel times `riemDist` across strictly disjoint
source/receiver caps `Γ_- × Γ_+`:

1. **Exact Conformal Saint-Venant Trace Collapse (`Section 1`):**
   - `conformalAniso3D`: `conformalAniso3D c z = c z • (1 : Matrix (Fin 3) (Fin 3) ℝ)`.
   - `divAniso3D_conformalAniso3D` (`= ∂_j c`), `doubleDivAniso3D_conformalAniso3D` (`= Δ c`), and
     `saintVenantSol3D_conformalAniso3D_entry`:
     `(D_SV (c • I))_{ij} = δ_{ij} Δ² c - ∂_i ∂_j (Δ c)`.
   - `trace_saintVenantSol3D_conformalAniso3D`: proves the matrix trace collapses all longitudinal
     Hessian terms into pure biharmonic curvature:
     `∑_{i : Fin 3} saintVenantSol3D (conformalAniso3D c) z i i = 2 * Δ² c(z)`!
   - `biharmonic_sq_le_saintVenantSol3D_conformal_sub`: pointwise bound
     `(Δ²(c₁ - c₂)(z))² ≤ (3 / 4) * ∑_{i, j} (D_SV(c₁ I)_{ij}(z) - D_SV(c₂ I)_{ij}(z))²`.
2. **First-Principles 3D Compact-Support Biharmonic Friedrichs–Poincaré Coercivity (`Section 2`):**
   - `interval_integral_sq_le_length_mul_integral_sq`: elementary completing-the-square 1D
     Cauchy–Schwarz `(∫_A^B ψ(s) ds)² ≤ (B - A) * ∫_A^B (ψ(s))² ds`.
   - `poincare_L2_le_grad_L2_3D`: `∫ f² ≤ 9 R_0² ∑_k ∫ (∂_k f)²` on `C¹_c(B(0, R_0))`.
   - `ibp_grad_sq_eq_neg_mul_lap_3D`: `∑_k ∫ (∂_k f)² = -∫ f (Δ f)` on `C²_c(B(0, R_0))`.
   - `laplacian_coercivity_L2_3D` (`∫ f² ≤ 81 R_0⁴ ∫ (Δ f)²`) and
     `biharmonic_coercivity_L2_3D` (`∫ u² ≤ 6561 R_0⁸ ∫ (Δ² u)²` on `C⁴_c(B(0, R_0))`).
3. **Direct Gauge-Free Conformal Wave-Speed Disjoint-Patch Log-Stability & Uniqueness
   (`Section 3`):**
   - `conformal_disjoint_patch_boundary_rigidity_log_stability_3D`: proves
     `∫ (c₁ - c₂)² ≤ ((19683 / 4) * R_0⁸ * C_SV) / (log(1 / η_0))²` directly from
     `|riemDist Ω ((1 + c₁) I) p q - riemDist Ω ((1 + c₂) I) p q| ≤ δ` on `Γ_- × Γ_+`!
   - `conformal_disjoint_patch_rayTransform2_uniqueness_3D`: proves `c₁ z = c₂ z` **everywhere on
     `ℝ³`** without any gauge quotient!
4. **Non-Vacuous `C^∞_c(B(0, R_0))` Conformal Sound-Speed Perturbation Witness (`Section 4`):**
   - `concrete_conformal_wave_speed_witness_3D`: explicit radial `C^∞_c` sound-speed profile
     satisfying all near-flat calibration, Lipschitz, and Saint-Venant hypotheses with `c_wit 0 ≠ 0`
     and `trace (D_SV (c_wit I)) 0 ≠ 0`.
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

namespace MathlibExt.Analysis.Scattering.ConformalWaveSpeedBoundaryRigidity3D

/-! ## Section 1: Conformal Near-Flat Metric Perturbations & Exact Saint-Venant Trace Collapse -/

/-- Conformal / isotropic metric perturbation `h(z) = c(z) • I₃` corresponding to acoustic wave
speed metric `g(z) = (1 + c(z)) I₃`. -/
noncomputable def conformalAniso3D (c : R3 → ℝ) : AnisoMatR 3 :=
  fun z => c z • (1 : Matrix (Fin 3) (Fin 3) ℝ)

lemma conformalAniso3D_apply (c : R3 → ℝ) (z : R3) (i j : Fin 3) :
    conformalAniso3D c z i j = if i = j then c z else 0 := by
  unfold conformalAniso3D
  simp [Matrix.one_apply]

lemma conformalAniso3D_isSymm (c : R3 → ℝ) (z : R3) :
    (conformalAniso3D c z).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, conformalAniso3D_apply]
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := Ne.symm h
    simp [h, hji]

lemma conformalAniso3D_sub (c₁ c₂ : R3 → ℝ) (z : R3) :
    conformalAniso3D (fun y => c₁ y - c₂ y) z =
      conformalAniso3D c₁ z - conformalAniso3D c₂ z := by
  ext i j
  simp only [Matrix.sub_apply, conformalAniso3D_apply]
  split_ifs <;> ring

/-- Row divergence of a conformal tensor `c • I₃` is simply the gradient `∂_j c`. -/
lemma divAniso3D_conformalAniso3D (c : R3 → ℝ) (z : R3) (j : Fin 3) :
    divAniso3D (conformalAniso3D c) z j = dR3 j c z := by
  unfold divAniso3D
  rw [Finset.sum_eq_single j]
  · have hfun : (fun y => conformalAniso3D c y j j) = c :=
      funext fun y => by simp [conformalAniso3D_apply]
    rw [hfun]
  · intro k _ hkj
    have hjk : j ≠ k := Ne.symm hkj
    have hfun : (fun y => conformalAniso3D c y j k) = fun _ => 0 :=
      funext fun y => by simp [conformalAniso3D_apply, hjk]
    rw [hfun]; unfold dR3; simp
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Double divergence of a conformal tensor `c • I₃` is the scalar Laplacian `Δ c`. -/
lemma doubleDivAniso3D_conformalAniso3D (c : R3 → ℝ) (z : R3) :
    doubleDivAniso3D (conformalAniso3D c) z = lapAnisoScalar3D c z := by
  unfold doubleDivAniso3D lapAnisoScalar3D
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · have hfun : (fun y => conformalAniso3D c y k k) = c :=
      funext fun y => by simp [conformalAniso3D_apply]
    rw [hfun]
  · intro l _ hlk
    have hkl : k ≠ l := Ne.symm hlk
    have hfun : (fun y => conformalAniso3D c y k l) = fun _ => 0 :=
      funext fun y => by simp [conformalAniso3D_apply, hkl]
    have hd0 : dR3 l (fun _ : R3 => (0 : ℝ)) = fun _ => 0 := by
      funext y; unfold dR3; simp
    rw [hfun, hd0]; unfold dR3; simp
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Entrywise evaluation of `saintVenantSol3D (conformalAniso3D c)`:
`(D_SV (c • I₃))_{ij} = δ_{ij} Δ² c - ∂_i ∂_j (Δ c)` for every `C⁴` function `c : R3 → ℝ`. -/
theorem saintVenantSol3D_conformalAniso3D_entry {c : R3 → ℝ}
    (hc : ContDiff ℝ (4 : ℕ∞) c) (z : R3) (i j : Fin 3) :
    saintVenantSol3D (conformalAniso3D c) z i j =
      (if i = j then 1 else 0) * lapAnisoScalar3D (lapAnisoScalar3D c) z -
        dR3 i (dR3 j (lapAnisoScalar3D c)) z := by
  have hc3 : ContDiff ℝ (3 : ℕ∞) c := hc.of_le (by norm_num)
  have hlap_c2 : ContDiff ℝ (2 : ℕ∞) (lapAnisoScalar3D c) :=
    contDiff_lapAnisoScalar3D (m := 2) (hc : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) c)
  have hT1 : lapAnisoScalar3D (lapAnisoScalar3D (fun y => conformalAniso3D c y i j)) z =
      (if i = j then 1 else 0) * lapAnisoScalar3D (lapAnisoScalar3D c) z := by
    by_cases hij : i = j
    · subst hij
      have hfun : (fun y => conformalAniso3D c y i i) = c :=
        funext fun y => by simp [conformalAniso3D_apply]
      rw [hfun]; simp
    · have hfun : (fun y => conformalAniso3D c y i j) = fun _ => 0 :=
        funext fun y => by simp [conformalAniso3D_apply, hij]
      have hlap0 : lapAnisoScalar3D (fun _ : R3 => (0 : ℝ)) = fun _ => 0 := by
        funext y; unfold lapAnisoScalar3D dR3; simp
      rw [hfun, hlap0, hlap0]; simp [hij]
  have hdiv_fun : ∀ r : Fin 3,
      (fun y => divAniso3D (conformalAniso3D c) y r) = dR3 r c :=
    fun r => funext fun y => divAniso3D_conformalAniso3D c y r
  have hlap_dr : ∀ r : Fin 3,
      lapAnisoScalar3D (dR3 r c) = dR3 r (lapAnisoScalar3D c) :=
    fun r => funext fun y => (dR3_lapAnisoScalar3D_comm hc3 r y).symm
  have hdd_fun : doubleDivAniso3D (conformalAniso3D c) = lapAnisoScalar3D c :=
    funext fun y => doubleDivAniso3D_conformalAniso3D c y
  unfold saintVenantSol3D
  rw [hT1, hdiv_fun j, hdiv_fun i, hlap_dr j, hlap_dr i, hdd_fun,
    dR3_comm_of_contDiff_two hlap_c2 j i z]
  ring

/-- **Exact Gauge-Free Conformal Saint-Venant Trace Identity (`trace (D_SV (c • I₃)) = 2 Δ² c`):**
In dimension `d = 3`, summing `(D_SV (c • I₃))_{ii} = Δ² c - ∂_i² (Δ c)` over `i ∈ Fin 3` leaves
`(3 - 1) Δ² c = 2 Δ² c` with zero gauge ambiguity! -/
theorem trace_saintVenantSol3D_conformalAniso3D {c : R3 → ℝ}
    (hc : ContDiff ℝ (4 : ℕ∞) c) (z : R3) :
    ∑ i : Fin 3, saintVenantSol3D (conformalAniso3D c) z i i =
      2 * lapAnisoScalar3D (lapAnisoScalar3D c) z := by
  have hdiag : ∀ i : Fin 3,
      saintVenantSol3D (conformalAniso3D c) z i i =
        lapAnisoScalar3D (lapAnisoScalar3D c) z - dR3 i (dR3 i (lapAnisoScalar3D c)) z :=
    fun i => by simpa using saintVenantSol3D_conformalAniso3D_entry hc z i i
  simp_rw [hdiag]
  rw [Finset.sum_sub_distrib]
  have hconst : ∑ _i : Fin 3, lapAnisoScalar3D (lapAnisoScalar3D c) z =
      3 * lapAnisoScalar3D (lapAnisoScalar3D c) z := by simp
  rw [hconst]
  unfold lapAnisoScalar3D
  ring

/-- Pointwise trace-to-Frobenius bound:
`(Δ²(c₁ - c₂)(z))² ≤ (3 / 4) * ∑_{i, j} (D_SV(c₁ I)_{ij}(z) - D_SV(c₂ I)_{ij}(z))²`. -/
lemma biharmonic_sq_le_saintVenantSol3D_conformal_sub {c₁ c₂ : R3 → ℝ}
    (hc₁ : ContDiff ℝ (4 : ℕ∞) c₁) (hc₂ : ContDiff ℝ (4 : ℕ∞) c₂) (z : R3) :
    (lapAnisoScalar3D (lapAnisoScalar3D (fun y => c₁ y - c₂ y)) z) ^ 2 ≤
      (3 / 4 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        (saintVenantSol3D (conformalAniso3D c₁) z i j -
          saintVenantSol3D (conformalAniso3D c₂) z i j) ^ 2 := by
  let cd : R3 → ℝ := fun y => c₁ y - c₂ y
  have hcd4 : ContDiff ℝ (4 : ℕ∞) cd := hc₁.sub hc₂
  have htr := trace_saintVenantSol3D_conformalAniso3D hcd4 z
  have hconf_eq : conformalAniso3D cd =
      fun y => conformalAniso3D c₁ y - conformalAniso3D c₂ y :=
    funext fun y => conformalAniso3D_sub c₁ c₂ y
  have hc1_mat : ∀ i j : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun y => conformalAniso3D c₁ y i j) :=
    fun i j => by
      by_cases hij : i = j
      · subst hij
        have hf : (fun y => conformalAniso3D c₁ y i i) = c₁ :=
          funext fun y => by simp [conformalAniso3D_apply]
        rw [hf]; exact hc₁
      · have hf : (fun y => conformalAniso3D c₁ y i j) = fun _ => 0 :=
          funext fun y => by simp [conformalAniso3D_apply, hij]
        rw [hf]; exact contDiff_const
  have hc2_mat : ∀ i j : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun y => conformalAniso3D c₂ y i j) :=
    fun i j => by
      by_cases hij : i = j
      · subst hij
        have hf : (fun y => conformalAniso3D c₂ y i i) = c₂ :=
          funext fun y => by simp [conformalAniso3D_apply]
        rw [hf]; exact hc₂
      · have hf : (fun y => conformalAniso3D c₂ y i j) = fun _ => 0 :=
          funext fun y => by simp [conformalAniso3D_apply, hij]
        rw [hf]; exact contDiff_const
  have hSV_sub : ∀ i j : Fin 3,
      saintVenantSol3D (conformalAniso3D cd) z i j =
        saintVenantSol3D (conformalAniso3D c₁) z i j -
          saintVenantSol3D (conformalAniso3D c₂) z i j := fun i j => by
    rw [hconf_eq, saintVenantSol3D_sub hc1_mat hc2_mat z]
    rfl
  let M : Fin 3 → Fin 3 → ℝ := fun i j =>
    saintVenantSol3D (conformalAniso3D c₁) z i j -
      saintVenantSol3D (conformalAniso3D c₂) z i j
  have htr_M : 2 * lapAnisoScalar3D (lapAnisoScalar3D cd) z = ∑ i : Fin 3, M i i := by
    rw [← htr]
    exact Finset.sum_congr rfl fun i _ => hSV_sub i i
  have hcs_diag : (∑ i : Fin 3, M i i) ^ 2 ≤ 3 * ∑ i : Fin 3, (M i i) ^ 2 := by
    simp only [Fin.sum_univ_three]
    nlinarith only [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 1 1 - M 2 2),
      sq_nonneg (M 2 2 - M 0 0)]
  have hdiag_le_frob : ∑ i : Fin 3, (M i i) ^ 2 ≤
      ∑ i : Fin 3, ∑ j : Fin 3, (M i j) ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun j : Fin 3 => (M i j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h4 : 4 * (lapAnisoScalar3D (lapAnisoScalar3D cd) z) ^ 2 ≤
      3 * ∑ i : Fin 3, ∑ j : Fin 3, (M i j) ^ 2 := by
    calc 4 * (lapAnisoScalar3D (lapAnisoScalar3D cd) z) ^ 2
        = (2 * lapAnisoScalar3D (lapAnisoScalar3D cd) z) ^ 2 := by ring
      _ = (∑ i : Fin 3, M i i) ^ 2 := by rw [htr_M]
      _ ≤ 3 * ∑ i : Fin 3, (M i i) ^ 2 := hcs_diag
      _ ≤ 3 * ∑ i : Fin 3, ∑ j : Fin 3, (M i j) ^ 2 :=
          mul_le_mul_of_nonneg_left hdiag_le_frob (by norm_num)
  dsimp only [cd, M] at h4 ⊢
  linarith

/-! ## Section 2: First-Principles 3D Compact-Support Biharmonic Friedrichs–Poincaré Coercivity -/

lemma conf_integrable_finset_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma conf_integral_finset_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (conf_integrable_finset_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Real-valued axis-aligned Fubini identity on `boxSetND e3 L` deduced directly from
`BoxGreensAlessandriniDtN.integral_boxSetND_eq_iterated` via `Complex.ofReal` real parts. -/
lemma integral_boxSet3DR_eq_iterated {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {f : R3 → ℝ} (hf : Continuous f) :
    ∫ x in boxSetND e3 L, f x =
      ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint e3 j t y) := by
  have hre_ofReal : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ),
      (∫ a, (g a : ℂ) ∂μ).re = ∫ a, g a ∂μ := fun μ g => by
    have h1 : ∫ a, (g a : ℂ) ∂μ = ((∫ a, g a ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [h1, Complex.ofReal_re]
  have hfc : Continuous (fun x : Rd (2 + 1) => ((f x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp hf
  have hC := integral_boxSetND_eq_iterated (m := 2) e3 hL j hfc
  have hre := congrArg Complex.re hC
  have hlhs : (∫ x : Rd (2 + 1) in boxSetND e3 L, ((f x : ℝ) : ℂ)).re =
      ∫ x : R3 in boxSetND e3 L, f x :=
    hre_ofReal _ _
  have hrhs : (∫ y in boxCube 2 L,
      ∫ t in (-L / 2)..(L / 2), ((f (boxPoint e3 j t y) : ℝ) : ℂ)).re =
      ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint e3 j t y) := by
    have hinner : ∀ y : Fin 2 → ℝ,
        (∫ t in (-L / 2)..(L / 2), ((f (boxPoint e3 j t y) : ℝ) : ℂ)) =
          ((∫ t in (-L / 2)..(L / 2), f (boxPoint e3 j t y) : ℝ) : ℂ) :=
      fun _ => intervalIntegral.integral_ofReal
    simp_rw [hinner]
    exact hre_ofReal _ _
  rwa [hlhs, hrhs] at hre

/-- Elementary completing-the-square 1D Cauchy–Schwarz inequality on `[A, B]`:
`(∫ s in A..B, ψ s)² ≤ (B - A) * ∫ s in A..B, (ψ s)²` for any continuous `ψ : ℝ → ℝ` and `A ≤ B`. -/
lemma interval_integral_sq_le_length_mul_integral_sq {A B : ℝ} (hAB : A ≤ B)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    (∫ s in A..B, ψ s) ^ 2 ≤ (B - A) * ∫ s in A..B, (ψ s) ^ 2 := by
  rcases eq_or_lt_of_le hAB with rfl | hlt
  · simp
  · have hlen_pos : 0 < B - A := sub_pos.mpr hlt
    set I₁ : ℝ := ∫ s in A..B, ψ s
    set μ : ℝ := I₁ / (B - A)
    have h_int1 : IntervalIntegrable ψ volume A B := hψ.intervalIntegrable A B
    have h_int2 : IntervalIntegrable (fun s => (ψ s) ^ 2) volume A B :=
      (hψ.pow 2).intervalIntegrable A B
    have h_int_lin : IntervalIntegrable (fun s => 2 * μ * ψ s) volume A B :=
      h_int1.const_mul (2 * μ)
    have h_int_c : IntervalIntegrable (fun _ : ℝ => μ ^ 2) volume A B :=
      intervalIntegrable_const
    have hnn : 0 ≤ ∫ s in A..B, (ψ s - μ) ^ 2 :=
      intervalIntegral.integral_nonneg hAB fun s _ => sq_nonneg _
    have hexp : (fun s : ℝ => (ψ s - μ) ^ 2) =
        fun s => ((ψ s) ^ 2 - 2 * μ * ψ s) + μ ^ 2 :=
      funext fun s => by ring
    rw [hexp, intervalIntegral.integral_add (h_int2.sub h_int_lin) h_int_c,
      intervalIntegral.integral_sub h_int2 h_int_lin,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul] at hnn
    have hsimp : (∫ s in A..B, (ψ s) ^ 2) - 2 * μ * I₁ + (B - A) * μ ^ 2 =
        (∫ s in A..B, (ψ s) ^ 2) - I₁ ^ 2 / (B - A) := by
      dsimp only [μ]
      field_simp [hlen_pos.ne']
      ring
    change 0 ≤ (∫ s in A..B, (ψ s) ^ 2) - 2 * μ * I₁ + (B - A) * μ ^ 2 at hnn
    rw [hsimp, sub_nonneg, div_le_iff₀ hlen_pos] at hnn
    linarith [mul_comm (∫ s in A..B, (ψ s) ^ 2) (B - A)]

/-- Every point on the `± L / 2` face (`L = 3 * R_0`) of `boxSetND e3 L` lies strictly outside
`closedBall 0 R_0` (`R_0 < ‖boxPoint e3 j (± (3 * R_0) / 2) y‖`). -/
lemma norm_gt_boxPoint_face_three_R0 {R_0 : ℝ} (hR0 : 0 < R_0) (j : Fin 3)
    (y : Fin 2 → ℝ) {t : ℝ} (ht : |t| = (3 * R_0) / 2) :
    R_0 < ‖boxPoint e3 j t y‖ := by
  have hinn : |⟪e3 j, boxPoint e3 j t y⟫| = |t| := by
    rw [boxPoint_inner_same]
  have hle : |⟪e3 j, boxPoint e3 j t y⟫| ≤ ‖e3 j‖ * ‖boxPoint e3 j t y‖ :=
    abs_real_inner_le_norm _ _
  rw [hinn, ht, e3.orthonormal.1 j, one_mul] at hle
  linarith

/-- Real 1D chain rule along `s ↦ boxPoint e3 j s y`:
`HasDerivAt (fun s => f (boxPoint e3 j s y)) (dR3 j f (boxPoint e3 j t y)) t` for `C¹` `f`. -/
lemma hasDerivAt_real_comp_boxPoint3D (j : Fin 3) {f : R3 → ℝ}
    (hf : ContDiff ℝ (1 : ℕ∞) f) (y : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (boxPoint e3 j s y)) (dR3 j f (boxPoint e3 j t y)) t := by
  have hd : HasFDerivAt f (fderiv ℝ f (boxPoint e3 j t y)) (boxPoint e3 j t y) :=
    (hf.differentiable one_ne_zero _).hasFDerivAt
  exact hd.comp_hasDerivAt t (hasDerivAt_boxPoint (m := 2) e3 j y t)

lemma integrableOn_boxCube2_real_of_continuous (L : ℝ) {g : (Fin 2 → ℝ) → ℝ}
    (hg : Continuous g) :
    IntegrableOn g (boxCube 2 L) volume := by
  have hsub : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
    fun y hy k _ => Set.Ioc_subset_Icc_self (hy k (Set.mem_univ k))
  exact (hg.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub

/-- **3D Compact-Support Friedrichs–Poincaré Inequality (`∫ f² ≤ 9 R_0² ∑_k ∫ (∂_k f)²`):**
For every `C¹` function `f : R3 → ℝ` vanishing outside `closedBall 0 R_0` (`0 < R_0`),
integrating along axis `0` across `boxSetND e3 (3 * R_0)` yields
`∫ z : R3, (f z)² ≤ 9 * R_0² * ∑ k : Fin 3, ∫ z : R3, (dR3 k f z)²`! -/
theorem poincare_L2_le_grad_L2_3D {R_0 : ℝ} (hR0 : 0 < R_0) {f : R3 → ℝ}
    (hf_cd : ContDiff ℝ (1 : ℕ∞) f) (hsupp : ∀ z : R3, R_0 < ‖z‖ → f z = 0) :
    ∫ z : R3, (f z) ^ 2 ≤ (9 * R_0 ^ 2) * ∑ k : Fin 3, ∫ z : R3, (dR3 k f z) ^ 2 := by
  set L : ℝ := 3 * R_0
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hdf_c : ∀ k : Fin 3, Continuous (dR3 k f) := fun k =>
    (contDiff_nat_dR3 (m := 0) k (hf_cd : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) f)).continuous
  have hf_box : ∀ z : R3, z ∉ boxSetND e3 L → f z = 0 :=
    fun z hz => hsupp z (norm_gt_of_notMem_three_box_3D hR0 hz)
  have hdf_box : ∀ (k : Fin 3) (z : R3), z ∉ boxSetND e3 L → dR3 k f z = 0 :=
    fun k z hz => dR3_eq_zero_of_outside hsupp k (norm_gt_of_notMem_three_box_3D hR0 hz)
  have hint_f : ∫ z : R3, (f z) ^ 2 = ∫ x in boxSetND e3 L, (f x) ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hf_box x hx, zero_pow two_ne_zero]).symm
  have hint_d0 : ∫ z : R3, (dR3 0 f z) ^ 2 = ∫ x in boxSetND e3 L, (dR3 0 f x) ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hdf_box 0 x hx, zero_pow two_ne_zero]).symm
  -- 1D slice Poincaré bound along axis 0 for every transverse y ∈ boxCube 2 L:
  have hslice : ∀ y : Fin 2 → ℝ,
      (∫ t in (-L / 2)..(L / 2), (f (boxPoint e3 0 t y)) ^ 2) ≤
        L ^ 2 * ∫ s in (-L / 2)..(L / 2), (dR3 0 f (boxPoint e3 0 s y)) ^ 2 := fun y => by
    let ψ : ℝ → ℝ := fun s => dR3 0 f (boxPoint e3 0 s y)
    have hbox_t_c : Continuous (fun s : ℝ => boxPoint e3 0 s y) := by
      have hfun : (fun s : ℝ => boxPoint e3 0 s y) =
          fun s => boxPoint e3 0 0 y + s • e3 0 :=
        funext fun s => boxPoint_eq_add_smul (m := 2) e3 0 s y
      rw [hfun]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hψ_c : Continuous ψ := (hdf_c 0).comp hbox_t_c
    have hpt_le : ∀ t ∈ Set.Icc (-L / 2) (L / 2),
        (f (boxPoint e3 0 t y)) ^ 2 ≤ L * ∫ s in (-L / 2)..(L / 2), (ψ s) ^ 2 :=
      fun t ht => by
        have ht_lo : -L / 2 ≤ t := ht.1
        have ht_hi : t ≤ L / 2 := ht.2
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hasDerivAt_real_comp_boxPoint3D 0 hf_cd y s)
          (hψ_c.intervalIntegrable (-L / 2) t)
        have hface0 : f (boxPoint e3 0 (-L / 2) y) = 0 := by
          apply hsupp
          refine norm_gt_boxPoint_face_three_R0 hR0 0 y ?_
          dsimp only [L]; rw [neg_div, abs_neg, abs_of_pos (by positivity)]
        rw [hface0, sub_zero] at hftc
        have hcs := interval_integral_sq_le_length_mul_integral_sq ht_lo hψ_c
        have hlen_le : t - (-L / 2) ≤ L := by linarith
        have hmono_int : (∫ s in (-L / 2)..t, (ψ s) ^ 2) ≤
            ∫ s in (-L / 2)..(L / 2), (ψ s) ^ 2 :=
          intervalIntegral.integral_mono_interval le_rfl ht_lo ht_hi
            (Eventually.of_forall fun s => sq_nonneg (ψ s))
            ((hψ_c.pow 2).intervalIntegrable (-L / 2) (L / 2))
        have hnn_int : 0 ≤ ∫ s in (-L / 2)..t, (ψ s) ^ 2 :=
          intervalIntegral.integral_nonneg ht_lo fun s _ => sq_nonneg (ψ s)
        rw [← hftc]
        calc (∫ s in (-L / 2)..t, ψ s) ^ 2
            ≤ (t - (-L / 2)) * ∫ s in (-L / 2)..t, (ψ s) ^ 2 := hcs
          _ ≤ L * ∫ s in (-L / 2)..(L / 2), (ψ s) ^ 2 :=
              mul_le_mul hlen_le hmono_int hnn_int hL_pos.le
    set C_y : ℝ := L * ∫ s in (-L / 2)..(L / 2), (ψ s) ^ 2
    have hconst_int : (∫ _t in (-L / 2)..(L / 2), C_y) =
        L ^ 2 * ∫ s in (-L / 2)..(L / 2), (ψ s) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [C_y]; ring
    rw [← hconst_int]
    exact intervalIntegral.integral_mono_on (by linarith)
      (((hf_cd.continuous.comp hbox_t_c).pow 2).intervalIntegrable (-L / 2) (L / 2))
      intervalIntegrable_const fun t ht => hpt_le t ht
  -- Integrate hslice over y ∈ boxCube 2 L via Fubini:
  have hcont_y_lhs : Continuous
      (fun y : Fin 2 → ℝ => ∫ t in (-L / 2)..(L / 2), (f (boxPoint e3 0 t y)) ^ 2) := by
    have hjoint : Continuous
        (Function.uncurry fun (y : Fin 2 → ℝ) (t : ℝ) => (f (boxPoint e3 0 t y)) ^ 2) := by
      have hbp : Continuous (fun p : (Fin 2 → ℝ) × ℝ => boxPoint e3 0 p.2 p.1) := by
        have hfun : (fun p : (Fin 2 → ℝ) × ℝ => boxPoint e3 0 p.2 p.1) =
            fun p => boxPoint e3 0 0 p.1 + p.2 • e3 0 :=
          funext fun p => boxPoint_eq_add_smul (m := 2) e3 0 p.2 p.1
        rw [hfun]
        exact ((continuous_boxPoint (m := 2) e3 0 0).comp continuous_fst).add
          (continuous_snd.smul continuous_const)
      exact (hf_cd.continuous.comp hbp).pow 2
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hjoint (-L / 2) (L / 2)
  have hcont_y_rhs : Continuous
      (fun y : Fin 2 → ℝ =>
        L ^ 2 * ∫ s in (-L / 2)..(L / 2), (dR3 0 f (boxPoint e3 0 s y)) ^ 2) := by
    have hjoint : Continuous
        (Function.uncurry fun (y : Fin 2 → ℝ) (s : ℝ) => (dR3 0 f (boxPoint e3 0 s y)) ^ 2) := by
      have hbp : Continuous (fun p : (Fin 2 → ℝ) × ℝ => boxPoint e3 0 p.2 p.1) := by
        have hfun : (fun p : (Fin 2 → ℝ) × ℝ => boxPoint e3 0 p.2 p.1) =
            fun p => boxPoint e3 0 0 p.1 + p.2 • e3 0 :=
          funext fun p => boxPoint_eq_add_smul (m := 2) e3 0 p.2 p.1
        rw [hfun]
        exact ((continuous_boxPoint (m := 2) e3 0 0).comp continuous_fst).add
          (continuous_snd.smul continuous_const)
      exact ((hdf_c 0).comp hbp).pow 2
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hjoint (-L / 2) (L / 2))
  have h0_bound : ∫ z : R3, (f z) ^ 2 ≤ L ^ 2 * ∫ z : R3, (dR3 0 f z) ^ 2 := by
    rw [hint_f, hint_d0,
      integral_boxSet3DR_eq_iterated hL_pos 0 (f := fun x => (f x) ^ 2)
        (hf_cd.continuous.pow 2),
      integral_boxSet3DR_eq_iterated hL_pos 0 (f := fun x => (dR3 0 f x) ^ 2)
        ((hdf_c 0).pow 2),
      ← integral_const_mul]
    exact setIntegral_mono_on (integrableOn_boxCube2_real_of_continuous L hcont_y_lhs)
      (integrableOn_boxCube2_real_of_continuous L hcont_y_rhs)
      (measurableSet_boxCube 2 L) fun y _ => hslice y
  have h0_le_sum : ∫ z : R3, (dR3 0 f z) ^ 2 ≤ ∑ k : Fin 3, ∫ z : R3, (dR3 k f z) ^ 2 :=
    Finset.single_le_sum (f := fun k : Fin 3 => ∫ z : R3, (dR3 k f z) ^ 2)
      (fun k _ => integral_nonneg fun z => sq_nonneg _) (Finset.mem_univ 0)
  have hL2 : L ^ 2 = 9 * R_0 ^ 2 := by dsimp only [L]; ring
  calc ∫ z : R3, (f z) ^ 2
      ≤ L ^ 2 * ∫ z : R3, (dR3 0 f z) ^ 2 := h0_bound
    _ ≤ L ^ 2 * ∑ k : Fin 3, ∫ z : R3, (dR3 k f z) ^ 2 :=
        mul_le_mul_of_nonneg_left h0_le_sum (sq_nonneg L)
    _ = (9 * R_0 ^ 2) * ∑ k : Fin 3, ∫ z : R3, (dR3 k f z) ^ 2 := by rw [hL2]

/-- **3D Compact-Support Integration by Parts (`∑_k ∫ (∂_k f)² = -∫ f (Δ f)`):**
For every `C²` function `f : R3 → ℝ` vanishing outside `closedBall 0 R_0` (`0 < R_0`),
integrating `∂_k(f · ∂_k f) = (∂_k f)² + f · ∂_k² f` along each axis `k ∈ Fin 3` over
`boxSetND e3 (3 * R_0)` gives `∑_k ∫ (dR3 k f)² = -∫ f * lapAnisoScalar3D f`! -/
theorem ibp_grad_sq_eq_neg_mul_lap_3D {R_0 : ℝ} (hR0 : 0 < R_0) {f : R3 → ℝ}
    (hf_cd : ContDiff ℝ (2 : ℕ∞) f) (hsupp : ∀ z : R3, R_0 < ‖z‖ → f z = 0) :
    ∑ k : Fin 3, ∫ z : R3, (dR3 k f z) ^ 2 =
      -∫ z : R3, f z * lapAnisoScalar3D f z := by
  set L : ℝ := 3 * R_0
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hdf1 : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (dR3 k f) := fun k =>
    contDiff_nat_dR3 (m := 1) k (hf_cd : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) f)
  have hdf2_c : ∀ k : Fin 3, Continuous (dR3 k (dR3 k f)) := fun k =>
    (contDiff_nat_dR3 (m := 0) k (hdf1 k : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous
  have hf_box : ∀ z : R3, z ∉ boxSetND e3 L → f z = 0 :=
    fun z hz => hsupp z (norm_gt_of_notMem_three_box_3D hR0 hz)
  have hdf_box : ∀ (k : Fin 3) (z : R3), z ∉ boxSetND e3 L → dR3 k f z = 0 :=
    fun k z hz => dR3_eq_zero_of_outside hsupp k (norm_gt_of_notMem_three_box_3D hR0 hz)
  have hper_k : ∀ k : Fin 3,
      ∫ z : R3, (dR3 k f z) ^ 2 = -∫ z : R3, f z * dR3 k (dR3 k f) z := fun k => by
    have h1 : ∫ z : R3, (dR3 k f z) ^ 2 = ∫ x in boxSetND e3 L, (dR3 k f x) ^ 2 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hdf_box k x hx, zero_pow two_ne_zero]).symm
    have h2 : ∫ z : R3, f z * dR3 k (dR3 k f) z =
        ∫ x in boxSetND e3 L, f x * dR3 k (dR3 k f) x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hf_box x hx, zero_mul]).symm
    have hsum_zero : ∫ x in boxSetND e3 L,
        ((dR3 k f x) ^ 2 + f x * dR3 k (dR3 k f) x) = 0 := by
      have hcont : Continuous (fun x : R3 => (dR3 k f x) ^ 2 + f x * dR3 k (dR3 k f) x) :=
        ((hdf1 k).continuous.pow 2).add (hf_cd.continuous.mul (hdf2_c k))
      rw [integral_boxSet3DR_eq_iterated hL_pos k hcont]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
      have hbox_t_c : Continuous (fun s : ℝ => boxPoint e3 k s y) := by
        have hfun : (fun s : ℝ => boxPoint e3 k s y) =
            fun s => boxPoint e3 k 0 y + s • e3 k :=
          funext fun s => boxPoint_eq_add_smul (m := 2) e3 k s y
        rw [hfun]
        exact continuous_const.add (continuous_id.smul continuous_const)
      let Φ : ℝ → ℝ := fun s => f (boxPoint e3 k s y) * dR3 k f (boxPoint e3 k s y)
      have hΦ_deriv : ∀ s : ℝ,
          HasDerivAt Φ
            ((dR3 k f (boxPoint e3 k s y)) ^ 2 +
              f (boxPoint e3 k s y) * dR3 k (dR3 k f) (boxPoint e3 k s y)) s := fun s => by
        have hd_f := hasDerivAt_real_comp_boxPoint3D k (hf_cd.of_le (by norm_num)) y s
        have hd_df := hasDerivAt_real_comp_boxPoint3D k (hdf1 k) y s
        have hmul := hd_f.mul hd_df
        convert hmul using 1
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hΦ_deriv s)
        ((hcont.comp hbox_t_c).intervalIntegrable (-L / 2) (L / 2))
      have hface_hi : f (boxPoint e3 k (L / 2) y) = 0 :=
        hsupp _ (norm_gt_boxPoint_face_three_R0 hR0 k y
          (by dsimp only [L]; rw [abs_of_pos (by positivity)]))
      have hface_lo : f (boxPoint e3 k (-L / 2) y) = 0 :=
        hsupp _ (norm_gt_boxPoint_face_three_R0 hR0 k y
          (by dsimp only [L]; rw [neg_div, abs_neg, abs_of_pos (by positivity)]))
      rw [hftc]; dsimp only [Φ]; rw [hface_hi, hface_lo, zero_mul, zero_mul, sub_self]
    have hi1 : IntegrableOn (fun x : R3 => (dR3 k f x) ^ 2) (boxSetND e3 L) volume :=
      integrableOn_boxSet3DR_3D L ((hdf1 k).continuous.pow 2)
    have hi2 : IntegrableOn (fun x : R3 => f x * dR3 k (dR3 k f) x) (boxSetND e3 L) volume :=
      integrableOn_boxSet3DR_3D L (hf_cd.continuous.mul (hdf2_c k))
    rw [integral_add hi1 hi2] at hsum_zero
    rw [h1, h2]
    linarith
  simp_rw [hper_k]
  rw [Finset.sum_neg_distrib]
  have hint_prod : ∀ k : Fin 3,
      Integrable (fun z : R3 => f z * dR3 k (dR3 k f) z) volume := fun k => by
    have hcs : HasCompactSupport (fun z : R3 => f z * dR3 k (dR3 k f) z) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hgt
          exact hz (by simp [hsupp z (not_le.mp hgt)])
    exact (hf_cd.continuous.mul (hdf2_c k)).integrable_of_hasCompactSupport hcs
  have hsum_int : ∑ k : Fin 3, ∫ z : R3, f z * dR3 k (dR3 k f) z =
      ∫ z : R3, f z * lapAnisoScalar3D f z := by
    rw [← conf_integral_finset_sum Finset.univ fun k _ => hint_prod k]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    unfold lapAnisoScalar3D
    rw [Finset.mul_sum]
  linarith

/-- **3D Compact-Support Laplacian `L²` Coercivity (`∫ f² ≤ 81 R_0⁴ ∫ (Δ f)²`):** -/
theorem laplacian_coercivity_L2_3D {R_0 : ℝ} (hR0 : 0 < R_0) {f : R3 → ℝ}
    (hf_cd : ContDiff ℝ (2 : ℕ∞) f) (hsupp : ∀ z : R3, R_0 < ‖z‖ → f z = 0) :
    ∫ z : R3, (f z) ^ 2 ≤ 81 * R_0 ^ 4 * ∫ z : R3, (lapAnisoScalar3D f z) ^ 2 := by
  have hpoinc := poincare_L2_le_grad_L2_3D hR0 (hf_cd.of_le (by norm_num)) hsupp
  have hibp := ibp_grad_sq_eq_neg_mul_lap_3D hR0 hf_cd hsupp
  rw [hibp] at hpoinc
  have hlap_c : Continuous (lapAnisoScalar3D f) :=
    (contDiff_lapAnisoScalar3D (m := 0) (hf_cd : ContDiff ℝ ((0 + 2 : ℕ) : ℕ∞) f)).continuous
  have hf2_int : Integrable (fun z : R3 => (f z) ^ 2) volume := by
    have hcs : HasCompactSupport (fun z : R3 => (f z) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hgt; exact hz (by simp [hsupp z (not_le.mp hgt)])
    exact (hf_cd.continuous.pow 2).integrable_of_hasCompactSupport hcs
  have hlap2_int : Integrable (fun z : R3 => (lapAnisoScalar3D f z) ^ 2) volume := by
    have hcs : HasCompactSupport (fun z : R3 => (lapAnisoScalar3D f z) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hgt
          exact hz (by simp [lapAnisoScalar3D_eq_zero_of_outside hsupp (not_le.mp hgt)])
    exact (hlap_c.pow 2).integrable_of_hasCompactSupport hcs
  have hprod_int : Integrable (fun z : R3 => -(f z * lapAnisoScalar3D f z)) volume := by
    have hcs : HasCompactSupport (fun z : R3 => -(f z * lapAnisoScalar3D f z)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hgt; exact hz (by simp [hsupp z (not_le.mp hgt)])
    exact (hf_cd.continuous.mul hlap_c).neg.integrable_of_hasCompactSupport hcs
  -- Pointwise Young inequality: -(9 R_0^2) f Δf ≤ (1 / 2) f^2 + (81 / 2) R_0^4 (Δf)^2
  have hyoung : ∫ z : R3, -(f z * lapAnisoScalar3D f z) ≤
      (1 / (18 * R_0 ^ 2)) * (∫ z : R3, (f z) ^ 2) +
        ((9 / 2) * R_0 ^ 2) * (∫ z : R3, (lapAnisoScalar3D f z) ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hf2_int.const_mul _) (hlap2_int.const_mul _)]
    refine integral_mono_ae hprod_int
      ((hf2_int.const_mul _).add (hlap2_int.const_mul _))
      (Eventually.of_forall fun z => ?_)
    have hR2_pos : 0 < R_0 ^ 2 := sq_pos_of_pos hR0
    have hsq : 0 ≤ (f z + (9 * R_0 ^ 2) * lapAnisoScalar3D f z) ^ 2 := sq_nonneg _
    have hdiv : -(f z * lapAnisoScalar3D f z) ≤
        ((f z) ^ 2 + (81 * R_0 ^ 4) * (lapAnisoScalar3D f z) ^ 2) / (18 * R_0 ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hsq]
    have hsplit : ((f z) ^ 2 + (81 * R_0 ^ 4) * (lapAnisoScalar3D f z) ^ 2) / (18 * R_0 ^ 2) =
        (1 / (18 * R_0 ^ 2)) * (f z) ^ 2 +
          ((9 / 2) * R_0 ^ 2) * (lapAnisoScalar3D f z) ^ 2 := by
      field_simp [hR2_pos.ne']
      ring
    linarith
  rw [← integral_neg] at hpoinc
  have hmul := mul_le_mul_of_nonneg_left hyoung (show 0 ≤ 9 * R_0 ^ 2 by positivity)
  have hrew : (9 * R_0 ^ 2) *
      ((1 / (18 * R_0 ^ 2)) * (∫ z : R3, (f z) ^ 2) +
        ((9 / 2) * R_0 ^ 2) * (∫ z : R3, (lapAnisoScalar3D f z) ^ 2)) =
      (1 / 2) * (∫ z : R3, (f z) ^ 2) +
        ((81 / 2) * R_0 ^ 4) * (∫ z : R3, (lapAnisoScalar3D f z) ^ 2) := by
    have hR2_ne : R_0 ^ 2 ≠ 0 := (sq_pos_of_pos hR0).ne'
    field_simp [hR2_ne]
    ring
  rw [hrew] at hmul
  linarith

/-- **3D Compact-Support Biharmonic `L²` Coercivity (`∫ u² ≤ 6561 R_0⁸ ∫ (Δ² u)²`):**
Iterating `laplacian_coercivity_L2_3D` on `u` and `Δ u` yields closed-form biharmonic `L²`
coercivity for every `C⁴` function `u : R3 → ℝ` vanishing outside `closedBall 0 R_0`! -/
theorem biharmonic_coercivity_L2_3D {R_0 : ℝ} (hR0 : 0 < R_0) {u : R3 → ℝ}
    (hu_cd : ContDiff ℝ (4 : ℕ∞) u) (hsupp : ∀ z : R3, R_0 < ‖z‖ → u z = 0) :
    ∫ z : R3, (u z) ^ 2 ≤
      6561 * R_0 ^ 8 * ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D u) z) ^ 2 := by
  have hu2 : ContDiff ℝ (2 : ℕ∞) u := hu_cd.of_le (by norm_num)
  have hlap_cd2 : ContDiff ℝ (2 : ℕ∞) (lapAnisoScalar3D u) :=
    contDiff_lapAnisoScalar3D (m := 2) (hu_cd : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) u)
  have hlap_supp : ∀ z : R3, R_0 < ‖z‖ → lapAnisoScalar3D u z = 0 :=
    fun z hz => lapAnisoScalar3D_eq_zero_of_outside hsupp hz
  have h1 := laplacian_coercivity_L2_3D hR0 hu2 hsupp
  have h2 := laplacian_coercivity_L2_3D hR0 hlap_cd2 hlap_supp
  calc ∫ z : R3, (u z) ^ 2
      ≤ 81 * R_0 ^ 4 * ∫ z : R3, (lapAnisoScalar3D u z) ^ 2 := h1
    _ ≤ 81 * R_0 ^ 4 *
          (81 * R_0 ^ 4 * ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D u) z) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 6561 * R_0 ^ 8 * ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D u) z) ^ 2 := by ring

/-! ## Section 3: Direct Gauge-Free Conformal Wave-Speed Disjoint-Patch Log-Stability &
    Uniqueness -/

lemma contDiff_conformalAniso3D {n : ℕ∞} {c : R3 → ℝ} (hc : ContDiff ℝ n c)
    (i j : Fin 3) :
    ContDiff ℝ n (fun z => conformalAniso3D c z i j) := by
  by_cases hij : i = j
  · subst hij
    have hf : (fun z => conformalAniso3D c z i i) = c :=
      funext fun z => by simp [conformalAniso3D_apply]
    rw [hf]; exact hc
  · have hf : (fun z => conformalAniso3D c z i j) = fun _ => 0 :=
      funext fun z => by simp [conformalAniso3D_apply, hij]
    rw [hf]; exact contDiff_const

lemma conformalAniso3D_eq_zero_of_outside {R_0 : ℝ} {c : R3 → ℝ}
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → c z = 0) {z : R3} (hz : R_0 < ‖z‖) :
    conformalAniso3D c z = 0 := by
  ext i j
  simp [conformalAniso3D_apply, hsupp z hz]

lemma one_add_conformalAniso3D_eq (c : R3 → ℝ) (z : R3) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c z =
      (1 + c z) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, conformalAniso3D_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> ring

lemma conformalAniso3D_op_le {ε : ℝ} {c : R3 → ℝ}
    (hc_bd : ∀ z : R3, |c z| ≤ ε) (z u₁ u₂ : R3) :
    |dotProduct u₁.ofLp ((conformalAniso3D c z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖ := by
  have hinner : dotProduct u₁.ofLp u₂.ofLp = ⟪u₁, u₂⟫ := by
    rw [inner_R3_eq_sum]
    simp only [dotProduct]
  have hval : dotProduct u₁.ofLp ((conformalAniso3D c z).mulVec u₂.ofLp) =
      c z * ⟪u₁, u₂⟫ := by
    unfold conformalAniso3D
    rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul, hinner]
  rw [hval, abs_mul]
  calc |c z| * |⟪u₁, u₂⟫|
      ≤ ε * (‖u₁‖ * ‖u₂‖) :=
        mul_le_mul (hc_bd z) (abs_real_inner_le_norm u₁ u₂) (abs_nonneg _)
          ((abs_nonneg (c z)).trans (hc_bd z))
    _ = ε * ‖u₁‖ * ‖u₂‖ := by ring

lemma rayDirQuad_conformalAniso3D_eq {θ : R3} (hθ : ‖θ‖ = 1) (c : R3 → ℝ) :
    rayDirQuad θ (conformalAniso3D c) = c := by
  funext z
  unfold rayDirQuad conformalAniso3D
  rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul,
    dotProduct_self_eq_norm_sq_3D, hθ, one_pow, mul_one]

/-- **Headline Direct Gauge-Free 3D Conformal Wave-Speed Disjoint-Patch (`Γ_- × Γ_+`,
`Γ_- ∩ Γ_+ = ∅`) Boundary Rigidity Quantitative Logarithmic `L²` Stability Theorem:**
For **any** two near-flat `C⁵` conformal sound-speed profiles `c₁, c₂ : R3 → ℝ` supported in
`closedBall 0 R_0` (`g_m(z) = (1 + c_m(z)) I₃`), travel-time discrepancy
`|riemDist Ω ((1 + c₁) I₃) p q - riemDist Ω ((1 + c₂) I₃) p q| ≤ δ` across strictly disjoint
antipodal source/receiver boundary caps `Γ_- × Γ_+` (`Γ_- ∩ Γ_+ = ∅`) directly controls the true
scalar sound-speed difference in `L²(ℝ³)` **with zero gauge fixing and zero quotient ambiguity**:
`∫ z : R3, (c₁ z - c₂ z)² ≤ ((19683 / 4) * R_0⁸ * C_SV) / (log(1 / η_0))²`! -/
theorem conformal_disjoint_patch_boundary_rigidity_log_stability_3D
    {R_0 R_Ω η_dir η_cap ε L_grad M_SV0 M_SV1 δ : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hMw_le : (R_Ω * L_grad) * ε ≤ 1 / 2)
    (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {c₁ c₂ : R3 → ℝ}
    (hc₁_cd : ContDiff ℝ (5 : ℕ∞) c₁) (hc₂_cd : ContDiff ℝ (5 : ℕ∞) c₂)
    (hsupp₁ : ∀ z : R3, R_0 < ‖z‖ → c₁ z = 0)
    (hsupp₂ : ∀ z : R3, R_0 < ‖z‖ → c₂ z = 0)
    (hc₁_bd : ∀ z : R3, |c₁ z| ≤ ε) (hc₂_bd : ∀ z : R3, |c₂ z| ≤ ε)
    (hc₁_lip : ∀ z w : R3, |fderiv ℝ c₁ z w| ≤ (L_grad * ε) * ‖w‖)
    (hc₂_lip : ∀ z w : R3, |fderiv ℝ c₂ z w| ≤ (L_grad * ε) * ‖w‖)
    (hSV₁_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (conformalAniso3D c₁) z i j| ≤ M_SV0)
    (hSV₂_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (conformalAniso3D c₂) z i j| ≤ M_SV0)
    (hSV₁_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D (conformalAniso3D c₁) y i j) z| ≤ M_SV1)
    (hSV₂_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D (conformalAniso3D c₂) y i j) z| ≤ M_SV1)
    (hpatch_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 + c₁ z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) p q -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 + c₂ z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) p q| ≤ δ)
    (hη_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_grad) ^ 2) * ε ^ 2))
    (hη_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_grad) ^ 2) * ε ^ 2) < 1) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let N := Nat.ceil (32 / α)
    let θ_α := (1 / (2 : ℝ)) ^ N
    let L := 3 * R_0
    let η_0 := (2048 * R_0 ^ 2 / α ^ 2) *
      (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_grad) ^ 2) * ε ^ 2)
    let A_base := (1 + (2 * M_SV0 + 1) * L ^ 3) * (1 + (θ_α / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_base ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13) +
      (192 * L ^ 5 * M_SV1 ^ 2) / θ_α ^ 2)
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ∫ z : R3, (c₁ z - c₂ z) ^ 2 ≤
      ((19683 / 4 : ℝ) * R_0 ^ 8 * C_SV) / (Real.log (1 / η_0)) ^ 2 := by
  intro α N θ_α L η_0 A_base C_SV
  have hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (conformalAniso3D c₁)) z w| ≤ (L_grad * ε) * ‖w‖ :=
    fun θ z w hθ => by rw [rayDirQuad_conformalAniso3D_eq hθ c₁]; exact hc₁_lip z w
  have hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (conformalAniso3D c₂)) z w| ≤ (L_grad * ε) * ‖w‖ :=
    fun θ z w hθ => by rw [rayDirQuad_conformalAniso3D_eq hθ c₂]; exact hc₂_lip z w
  have hpatch' : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c₁ z) p q -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c₂ z) p q| ≤ δ := by
    intro p hp q hq
    simp_rw [one_add_conformalAniso3D_eq]
    exact hpatch_data p hp q hq
  obtain ⟨hdisj, hSV_L2⟩ := ungauged_disjoint_patch_saintVenant_log_stability_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hδ_nn hε_nn hε_le hLg_nn hMw_le
    hMSV0_nn hMSV1_nn hθ₀
    (contDiff_conformalAniso3D hc₁_cd) (contDiff_conformalAniso3D hc₂_cd)
    (conformalAniso3D_isSymm c₁) (conformalAniso3D_isSymm c₂)
    (fun _ hz => conformalAniso3D_eq_zero_of_outside hsupp₁ hz)
    (fun _ hz => conformalAniso3D_eq_zero_of_outside hsupp₂ hz)
    (conformalAniso3D_op_le hc₁_bd) (conformalAniso3D_op_le hc₂_bd)
    hQ₁_lip hQ₂_lip hSV₁_bd hSV₂_bd hSV₁_d hSV₂_d hpatch' hη_pos hη_lt1
  refine ⟨hdisj, ?_⟩
  let cd : R3 → ℝ := fun z => c₁ z - c₂ z
  have hcd4 : ContDiff ℝ (4 : ℕ∞) cd := (hc₁_cd.sub hc₂_cd).of_le (by norm_num)
  have hcd_supp : ∀ z : R3, R_0 < ‖z‖ → cd z = 0 :=
    fun z hz => by simp [cd, hsupp₁ z hz, hsupp₂ z hz]
  have hbiharm := biharmonic_coercivity_L2_3D hR0_pos hcd4 hcd_supp
  -- Integrate biharmonic_sq_le_saintVenantSol3D_conformal_sub over R3:
  have hbih2_int : Integrable
      (fun z : R3 => (lapAnisoScalar3D (lapAnisoScalar3D cd) z) ^ 2) volume := by
    have hc_lap2 : Continuous (lapAnisoScalar3D (lapAnisoScalar3D cd)) :=
      (contDiff_lapAnisoScalar3D (m := 0)
        (contDiff_lapAnisoScalar3D (m := 2)
          (hcd4 : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) cd))).continuous
    have hcs : HasCompactSupport
        (fun z : R3 => (lapAnisoScalar3D (lapAnisoScalar3D cd) z) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          have hs1 : ∀ w : R3, R_0 < ‖w‖ → lapAnisoScalar3D cd w = 0 :=
            fun _ hw => lapAnisoScalar3D_eq_zero_of_outside hcd_supp hw
          exact hz (by simp [lapAnisoScalar3D_eq_zero_of_outside hs1 (not_le.mp hgt)])
    exact (hc_lap2.pow 2).integrable_of_hasCompactSupport hcs
  have hSV_entry_int : ∀ i j : Fin 3, Integrable
      (fun z : R3 =>
        (saintVenantSol3D (conformalAniso3D c₁) z i j -
          saintVenantSol3D (conformalAniso3D c₂) z i j) ^ 2) volume := fun i j => by
    have hc1 := (contDiff_saintVenantSol3D (m := 0)
      (fun r s => contDiff_conformalAniso3D (hc₁_cd.of_le (by norm_num)) r s) i j).continuous
    have hc2 := (contDiff_saintVenantSol3D (m := 0)
      (fun r s => contDiff_conformalAniso3D (hc₂_cd.of_le (by norm_num)) r s) i j).continuous
    have hcs : HasCompactSupport (fun z : R3 =>
        (saintVenantSol3D (conformalAniso3D c₁) z i j -
          saintVenantSol3D (conformalAniso3D c₂) z i j) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          have h1 := saintVenantSol3D_eq_zero_of_outside
            (fun _ hw => conformalAniso3D_eq_zero_of_outside hsupp₁ hw) (not_le.mp hgt)
          have h2 := saintVenantSol3D_eq_zero_of_outside
            (fun _ hw => conformalAniso3D_eq_zero_of_outside hsupp₂ hw) (not_le.mp hgt)
          exact hz (by simp [h1, h2])
    exact ((hc1.sub hc2).pow 2).integrable_of_hasCompactSupport hcs
  have hSV_sum_int : Integrable (fun z : R3 =>
      ∑ i : Fin 3, ∑ j : Fin 3,
        (saintVenantSol3D (conformalAniso3D c₁) z i j -
          saintVenantSol3D (conformalAniso3D c₂) z i j) ^ 2) volume :=
    conf_integrable_finset_sum Finset.univ fun i _ =>
      conf_integrable_finset_sum Finset.univ fun j _ => hSV_entry_int i j
  have htrace_L2 : ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D cd) z) ^ 2 ≤
      (3 / 4 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ z : R3,
          (saintVenantSol3D (conformalAniso3D c₁) z i j -
            saintVenantSol3D (conformalAniso3D c₂) z i j) ^ 2 := by
    have h1 : ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D cd) z) ^ 2 ≤
        ∫ z : R3, (3 / 4 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
          (saintVenantSol3D (conformalAniso3D c₁) z i j -
            saintVenantSol3D (conformalAniso3D c₂) z i j) ^ 2 :=
      integral_mono_ae hbih2_int (hSV_sum_int.const_mul (3 / 4))
        (Eventually.of_forall fun z =>
          biharmonic_sq_le_saintVenantSol3D_conformal_sub
            (hc₁_cd.of_le (by norm_num)) (hc₂_cd.of_le (by norm_num)) z)
    have hswap : (∫ z : R3, ∑ i : Fin 3, ∑ j : Fin 3,
          (saintVenantSol3D (conformalAniso3D c₁) z i j -
            saintVenantSol3D (conformalAniso3D c₂) z i j) ^ 2) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ z : R3,
            (saintVenantSol3D (conformalAniso3D c₁) z i j -
              saintVenantSol3D (conformalAniso3D c₂) z i j) ^ 2 := by
      rw [conf_integral_finset_sum Finset.univ fun i _ =>
        conf_integrable_finset_sum Finset.univ fun j _ => hSV_entry_int i j]
      exact Finset.sum_congr rfl fun i _ =>
        conf_integral_finset_sum Finset.univ fun j _ => hSV_entry_int i j
    rw [integral_const_mul, hswap] at h1
    exact h1
  calc ∫ z : R3, (c₁ z - c₂ z) ^ 2
      ≤ 6561 * R_0 ^ 8 * ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D cd) z) ^ 2 := hbiharm
    _ ≤ 6561 * R_0 ^ 8 *
          ((3 / 4 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ z : R3,
              (saintVenantSol3D (conformalAniso3D c₁) z i j -
                saintVenantSol3D (conformalAniso3D c₂) z i j) ^ 2) :=
        mul_le_mul_of_nonneg_left htrace_L2 (by positivity)
    _ ≤ 6561 * R_0 ^ 8 * ((3 / 4 : ℝ) * (C_SV / (Real.log (1 / η_0)) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hSV_L2 (by norm_num)) (by positivity)
    _ = ((19683 / 4 : ℝ) * R_0 ^ 8 * C_SV) / (Real.log (1 / η_0)) ^ 2 := by ring

/-- **Exact Gauge-Free Conformal Wave-Speed Direction-Cap Uniqueness:**
If two `C⁵` conformal sound-speed profiles `c₁, c₂ : R3 → ℝ` supported in `closedBall 0 R_0` have
equal `rayTransform2` along any arbitrarily small open direction cap `‖θ - θ₀‖ < η_dir`
(`0 < η_dir`), then **`c₁ z = c₂ z` for every `z ∈ ℝ³`** (zero gauge ambiguity)! -/
theorem conformal_disjoint_patch_rayTransform2_uniqueness_3D
    {R_0 η_dir : ℝ} (hR0_pos : 0 < R_0) (hη_dir_pos : 0 < η_dir)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {c₁ c₂ : R3 → ℝ}
    (hc₁_cd : ContDiff ℝ (5 : ℕ∞) c₁) (hc₂_cd : ContDiff ℝ (5 : ℕ∞) c₂)
    (hsupp₁ : ∀ z : R3, R_0 < ‖z‖ → c₁ z = 0)
    (hsupp₂ : ∀ z : R3, R_0 < ‖z‖ → c₂ z = 0)
    (hcap_eq : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform2 (realAnisoToSymTensor2 (conformalAniso3D c₁)) x θ =
        rayTransform2 (realAnisoToSymTensor2 (conformalAniso3D c₂)) x θ) :
    ∀ z : R3, c₁ z = c₂ z := by
  obtain ⟨hSV_eq, -⟩ := ungauged_disjoint_patch_rayTransform2_quotient_uniqueness_3D
    hR0_pos hη_dir_pos hθ₀
    (contDiff_conformalAniso3D hc₁_cd) (contDiff_conformalAniso3D hc₂_cd)
    (conformalAniso3D_isSymm c₁) (conformalAniso3D_isSymm c₂)
    (fun _ hz => conformalAniso3D_eq_zero_of_outside hsupp₁ hz)
    (fun _ hz => conformalAniso3D_eq_zero_of_outside hsupp₂ hz) hcap_eq
  let cd : R3 → ℝ := fun z => c₁ z - c₂ z
  have hcd4 : ContDiff ℝ (4 : ℕ∞) cd := (hc₁_cd.sub hc₂_cd).of_le (by norm_num)
  have hcd_supp : ∀ z : R3, R_0 < ‖z‖ → cd z = 0 :=
    fun z hz => by simp [cd, hsupp₁ z hz, hsupp₂ z hz]
  have hbih_zero : ∀ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D cd) z) ^ 2 = 0 := fun z => by
    have hle := biharmonic_sq_le_saintVenantSol3D_conformal_sub
      (hc₁_cd.of_le (by norm_num)) (hc₂_cd.of_le (by norm_num)) z
    simp only [hSV_eq z, sub_self, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero] at hle
    exact le_antisymm hle (sq_nonneg _)
  have hint_le := biharmonic_coercivity_L2_3D hR0_pos hcd4 hcd_supp
  simp_rw [hbih_zero, integral_zero, mul_zero] at hint_le
  have hcd2_int : Integrable (fun z : R3 => (cd z) ^ 2) volume := by
    have hcs : HasCompactSupport (fun z : R3 => (cd z) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (by simp [hcd_supp z (not_le.mp hgt)])
    exact (hcd4.continuous.pow 2).integrable_of_hasCompactSupport hcs
  have hint0 : ∫ z : R3, (cd z) ^ 2 = 0 :=
    le_antisymm hint_le (integral_nonneg fun z => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun z => sq_nonneg (cd z)) hcd2_int).mp hint0
  have hpt : (fun z : R3 => (cd z) ^ 2) = fun _ => (0 : ℝ) :=
    (hcd4.continuous.pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
  intro z
  have hz0 : (c₁ z - c₂ z) ^ 2 = 0 := congrFun hpt z
  linarith [sq_eq_zero_iff.mp hz0]

/-! ## Section 4: Non-Vacuous `C^∞_c(B(0, R_0))` Conformal Sound-Speed Perturbation Witness -/

/-- Unscaled `C^∞_c(B(0, R_0))` conformal sound-speed bump `(1 + z_1⁴) * airyCutoff3D R_0 z`,
satisfying `c_raw 0 = 1` and `Δ² c_raw 0 = 24` (`trace(D_SV(c_raw I)) 0 = 48 ≠ 0`). -/
noncomputable def conformalBumpRaw3D (R_0 : ℝ) (z : R3) : ℝ :=
  (1 + (z 1) ^ 4) * airyCutoff3D R_0 z

/-- **Non-Vacuous `C^∞_c(B(0, R_0))` Conformal Wave-Speed Perturbation Witness:**
For every core radius `0 < R_0`, domain radius `3 * R_0 ≤ R_Ω`, and near-flat threshold
`0 < ε ≤ 1 / 4`, there exists an explicit `C^∞` non-zero (`c_wit 0 ≠ 0`) conformal wave-speed
perturbation `c_wit : R3 → ℝ` supported in `closedBall 0 R_0` together with constants
`L_grad, M_SV0, M_SV1 ≥ 0` satisfying **every** hypothesis of
`conformal_disjoint_patch_boundary_rigidity_log_stability_3D`, and with non-vanishing Saint-Venant
trace `∑ i, saintVenantSol3D (conformalAniso3D c_wit) 0 i i ≠ 0`! -/
theorem concrete_conformal_wave_speed_witness_3D
    {R_0 R_Ω ε : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_pos : 0 < ε) (_hε_le : ε ≤ 1 / 4) :
    ∃ (c_wit : R3 → ℝ) (L_grad M_SV0 M_SV1 : ℝ),
      0 ≤ L_grad ∧
      (R_Ω * L_grad) * ε ≤ 1 / 2 ∧
      0 ≤ M_SV0 ∧
      0 ≤ M_SV1 ∧
      (∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) c_wit) ∧
      (∀ z : R3, R_0 < ‖z‖ → c_wit z = 0) ∧
      c_wit 0 ≠ 0 ∧
      (∑ i : Fin 3, saintVenantSol3D (conformalAniso3D c_wit) 0 i i) ≠ 0 ∧
      (∀ z : R3, |c_wit z| ≤ ε) ∧
      (∀ z w : R3, |fderiv ℝ c_wit z w| ≤ (L_grad * ε) * ‖w‖) ∧
      (∀ (z : R3) (i j : Fin 3),
        |saintVenantSol3D (conformalAniso3D c_wit) z i j| ≤ M_SV0) ∧
      (∀ (z : R3) (i j k : Fin 3),
        |dR3 k (fun y => saintVenantSol3D (conformalAniso3D c_wit) y i j) z| ≤ M_SV1) := by
  have hR_pos : 0 < R_Ω := by linarith
  let C₀ : R3 → ℝ := conformalBumpRaw3D R_0
  have hcut_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) (airyCutoff3D R_0) := fun m => by
    have hproj : ∀ k : Fin 3, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z : R3 => z k) := fun k =>
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff
    have hsum := contDiff_finsetSum3D Finset.univ fun k _ => (hproj k).pow 2
    unfold airyCutoff3D
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsum).div_const _)
  have hC₀_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) C₀ := fun m => by
    have hp1 : ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z : R3 => z 1) :=
      (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff
    unfold C₀ conformalBumpRaw3D
    exact (contDiff_const.add (hp1.pow 4)).mul (hcut_cd m)
  have hC₀_zero : ∀ w : R3, 3 * R_0 / 4 < ‖w‖ → C₀ w = 0 := fun w hw => by
    have hcut0 : airyCutoff3D R_0 w = 0 := by
      unfold airyCutoff3D
      apply Real.smoothTransition.zero_of_nonpos
      rw [← norm_sq_R3_eq_sum, div_nonpos_iff]
      right; refine ⟨?_, by positivity⟩
      have hsq := pow_lt_pow_left₀ hw (by positivity) two_ne_zero
      linarith
    simp [C₀, conformalBumpRaw3D, hcut0]
  have hC₀_fd_zero : ∀ z : R3, R_0 < ‖z‖ → fderiv ℝ C₀ z = 0 := fun z hz => by
    let U : Set R3 := {w : R3 | 3 * R_0 / 4 < ‖w‖}
    have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
    have hzU : z ∈ U := by change 3 * R_0 / 4 < ‖z‖; linarith
    have hev : C₀ =ᶠ[𝓝 z] (fun _ : R3 => (0 : ℝ)) :=
      Filter.eventually_of_mem (hU.mem_nhds hzU) hC₀_zero
    rw [hev.fderiv_eq]; simp
  -- Origin values C₀ 0 = 1 and Δ² C₀ 0 = 24:
  have hcut_one : ∀ w : R3, ‖w‖ < R_0 / 4 → airyCutoff3D R_0 w = 1 := fun w hw => by
    unfold airyCutoff3D
    apply Real.smoothTransition.one_of_one_le
    rw [← norm_sq_R3_eq_sum, one_le_div (by positivity)]
    have hsq := pow_le_pow_left₀ (norm_nonneg w) hw.le 2
    linarith
  have hC₀_0 : C₀ 0 = 1 := by
    have h1 := hcut_one 0 (by rw [norm_zero]; positivity)
    simp [C₀, conformalBumpRaw3D, h1]
  have hbih_C₀_0 : lapAnisoScalar3D (lapAnisoScalar3D C₀) 0 = 24 := by
    let π₁ : R3 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
    have hπ1_e : ∀ k : Fin 3, π₁ (e3 k) = if k = 1 then 1 else 0 := fun k => by
      fin_cases k <;> simp [π₁, EuclideanSpace.proj, e3]
    have hd_pow : ∀ (a : ℝ) (n : ℕ) (k : Fin 3) (w : R3),
        dR3 k (fun y : R3 => a * (π₁ y) ^ (n + 1)) w =
          (if k = 1 then a * ((n + 1 : ℕ) : ℝ) else 0) * (π₁ w) ^ n := fun a n k w => by
      have hp : HasFDerivAt (fun y : R3 => (π₁ y) ^ (n + 1))
          ((((n + 1 : ℕ) : ℝ) * (π₁ w) ^ n) • π₁) w := by
        simpa [Nat.add_sub_cancel] using (π₁.hasFDerivAt (x := w)).pow (n + 1)
      have hap : HasFDerivAt (fun y : R3 => a * (π₁ y) ^ (n + 1))
          (a • ((((n + 1 : ℕ) : ℝ) * (π₁ w) ^ n) • π₁)) w := hp.const_smul a
      unfold dR3; rw [hap.fderiv]
      simp only [smul_apply, hπ1_e k, smul_eq_mul]
      split_ifs <;> ring
    let V : Set R3 := Metric.ball (0 : R3) (R_0 / 4)
    have hV : IsOpen V := Metric.isOpen_ball
    have hC₀_V : ∀ w ∈ V, C₀ w = 1 + 1 * (π₁ w) ^ 4 := fun w hw => by
      have hnw : ‖w‖ < R_0 / 4 := by simpa [V, Metric.mem_ball, dist_zero_right] using hw
      simp [C₀, conformalBumpRaw3D, hcut_one w hnw, π₁, EuclideanSpace.proj]
    have hd1_V : ∀ (k : Fin 3), ∀ w ∈ V,
        dR3 k C₀ w = (if k = 1 then 4 else 0) * (π₁ w) ^ 3 := fun k w hw => by
      have hev : C₀ =ᶠ[𝓝 w] (fun y : R3 => (1 : ℝ) + 1 * (π₁ y) ^ 4) :=
        Filter.eventually_of_mem (hV.mem_nhds hw) hC₀_V
      change fderiv ℝ C₀ w (e3 k) = _
      rw [hev.fderiv_eq]
      have hd_add : dR3 k (fun y : R3 => (1 : ℝ) + 1 * (π₁ y) ^ 4) w =
          dR3 k (fun _ => (1 : ℝ)) w + dR3 k (fun y => 1 * (π₁ y) ^ 4) w :=
        dR3_add_apply (contDiff_const.differentiable one_ne_zero)
          ((contDiff_const.mul (π₁.contDiff.pow 4)).differentiable one_ne_zero) k w
      have hd_c0 : dR3 k (fun _ : R3 => (1 : ℝ)) w = 0 := by unfold dR3; simp
      change dR3 k (fun y : R3 => (1 : ℝ) + 1 * (π₁ y) ^ 4) w = _
      rw [hd_add, hd_c0, zero_add]
      have hp := hd_pow 1 3 k w
      push_cast at hp
      split_ifs at hp ⊢ <;> linear_combination hp
    have hlap1_V : ∀ w ∈ V, lapAnisoScalar3D C₀ w = 12 * (π₁ w) ^ 2 := fun w hw => by
      unfold lapAnisoScalar3D
      rw [Fin.sum_univ_three]
      have hk : ∀ k : Fin 3, dR3 k (dR3 k C₀) w =
          (if k = 1 then (if k = 1 then (4 : ℝ) else 0) * 3 else 0) * (π₁ w) ^ 2 := fun k => by
        have hev : dR3 k C₀ =ᶠ[𝓝 w]
            (fun y : R3 => (if k = 1 then (4 : ℝ) else 0) * (π₁ y) ^ 3) :=
          Filter.eventually_of_mem (hV.mem_nhds hw) (hd1_V k)
        change fderiv ℝ (dR3 k C₀) w (e3 k) = _
        rw [hev.fderiv_eq]
        have hp := hd_pow (if k = 1 then 4 else 0) 2 k w
        unfold dR3 at hp
        push_cast at hp
        linear_combination hp
      rw [hk 0, hk 1, hk 2]; norm_num
    have hd1_lap_V : ∀ (k : Fin 3), ∀ w ∈ V,
        dR3 k (lapAnisoScalar3D C₀) w = (if k = 1 then 24 else 0) * (π₁ w) ^ 1 := fun k w hw => by
      have hev : lapAnisoScalar3D C₀ =ᶠ[𝓝 w] (fun y : R3 => 12 * (π₁ y) ^ 2) :=
        Filter.eventually_of_mem (hV.mem_nhds hw) hlap1_V
      change fderiv ℝ (lapAnisoScalar3D C₀) w (e3 k) = _
      rw [hev.fderiv_eq]
      have hp := hd_pow 12 1 k w
      unfold dR3 at hp
      push_cast at hp
      split_ifs at hp ⊢ <;> linear_combination hp
    have h0V : (0 : R3) ∈ V := Metric.mem_ball_self (by positivity)
    change (∑ k : Fin 3, dR3 k (dR3 k (lapAnisoScalar3D C₀)) 0) = 24
    rw [Fin.sum_univ_three]
    have hk2 : ∀ k : Fin 3, dR3 k (dR3 k (lapAnisoScalar3D C₀)) 0 =
        (if k = 1 then (if k = 1 then (24 : ℝ) else 0) * 1 else 0) * (π₁ 0) ^ 0 := fun k => by
      have hev : dR3 k (lapAnisoScalar3D C₀) =ᶠ[𝓝 (0 : R3)]
          (fun y : R3 => (if k = 1 then (24 : ℝ) else 0) * (π₁ y) ^ 1) :=
        Filter.eventually_of_mem (hV.mem_nhds h0V) (hd1_lap_V k)
      change fderiv ℝ (dR3 k (lapAnisoScalar3D C₀)) 0 (e3 k) = _
      rw [hev.fderiv_eq]
      have hp := hd_pow (if k = 1 then 24 else 0) 0 k 0
      unfold dR3 at hp
      push_cast at hp
      linear_combination hp
    rw [hk2 0, hk2 1, hk2 2]; simp
  -- Global bounds B_0, B_1, B_SV0, B_SV1 on C₀ via compactness of closedBall 0 R_0:
  let H₀ : AnisoMatR 3 := conformalAniso3D C₀
  have hSV₀_cd : ∀ (m : ℕ) (i j : Fin 3),
      ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => saintVenantSol3D H₀ z i j) :=
    fun m i j => contDiff_saintVenantSol3D (m := m)
      (fun r s => contDiff_conformalAniso3D (hC₀_cd (m + 4)) r s) i j
  have hSV₀_zero : ∀ z : R3, 7 * R_0 / 8 ≤ ‖z‖ → saintVenantSol3D H₀ z = 0 := fun z hz =>
    saintVenantSol3D_eq_zero_of_outside (R_0 := 3 * R_0 / 4)
      (fun w hw => conformalAniso3D_eq_zero_of_outside hC₀_zero hw) (by linarith)
  obtain ⟨m0, hm0⟩ := (isCompact_closedBall (0 : R3) R_0).exists_bound_of_continuousOn
    (hC₀_cd 0).continuous.abs.continuousOn
  obtain ⟨m1, hm1⟩ := (isCompact_closedBall (0 : R3) R_0).exists_bound_of_continuousOn
    ((hC₀_cd 1).continuous_fderiv one_ne_zero).norm.continuousOn
  let F_SV0 : R3 → ℝ := fun z => ∑ i : Fin 3, ∑ j : Fin 3, |saintVenantSol3D H₀ z i j|
  let F_SV1 : R3 → ℝ := fun z =>
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, |dR3 k (fun y => saintVenantSol3D H₀ y i j) z|
  have hF0_c : Continuous F_SV0 :=
    continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ => (hSV₀_cd 0 i j).continuous.abs
  have hF1_c : Continuous F_SV1 :=
    continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ =>
        continuous_finsetSum3D Finset.univ fun k _ =>
          (contDiff_nat_dR3 (m := 0) k (hSV₀_cd 1 i j)).continuous.abs
  obtain ⟨msv0, hmsv0⟩ := (isCompact_closedBall (0 : R3) R_0).exists_bound_of_continuousOn
    hF0_c.continuousOn
  obtain ⟨msv1, hmsv1⟩ := (isCompact_closedBall (0 : R3) R_0).exists_bound_of_continuousOn
    hF1_c.continuousOn
  set B₀ : ℝ := max m0 0 + 1
  set B₁ : ℝ := max m1 0 + 1
  set B_SV0 : ℝ := max msv0 0 + 1
  set B_SV1 : ℝ := max msv1 0 + 1
  have hB₀_pos : 0 < B₀ := by dsimp only [B₀]; positivity
  have hB₁_pos : 0 < B₁ := by dsimp only [B₁]; positivity
  have hC₀_le : ∀ z : R3, |C₀ z| ≤ B₀ := fun z => by
    by_cases hz : ‖z‖ ≤ R_0
    · have h1 := hm0 z (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_eq_abs, abs_abs] at h1
      dsimp only [B₀]; linarith [le_max_left m0 0]
    · rw [hC₀_zero z (by linarith [not_le.mp hz]), abs_zero]; exact hB₀_pos.le
  have hfd_le : ∀ z : R3, ‖fderiv ℝ C₀ z‖ ≤ B₁ := fun z => by
    by_cases hz : ‖z‖ ≤ R_0
    · have h1 := hm1 z (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      dsimp only [B₁]; linarith [le_max_left m1 0]
    · rw [hC₀_fd_zero z (not_le.mp hz), norm_zero]; exact hB₁_pos.le
  have hF0_le : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D H₀ z i j| ≤ B_SV0 := fun z i j => by
    by_cases hz : ‖z‖ ≤ R_0
    · have hle_sum : |saintVenantSol3D H₀ z i j| ≤ F_SV0 z :=
        (Finset.single_le_sum (f := fun j' : Fin 3 => |saintVenantSol3D H₀ z i j'|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum
          (f := fun i' : Fin 3 => ∑ j' : Fin 3, |saintVenantSol3D H₀ z i' j'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
      have h1 := hmsv0 z (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h1
      dsimp only [B_SV0]; linarith [hle_sum, h1, le_max_left msv0 0]
    · have h0 := hSV₀_zero z (by linarith [not_le.mp hz])
      rw [h0, Matrix.zero_apply, abs_zero]; dsimp only [B_SV0]; positivity
  have hF1_le : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D H₀ y i j) z| ≤ B_SV1 := fun z i j k => by
    by_cases hz : ‖z‖ ≤ R_0
    · have hle_sum : |dR3 k (fun y => saintVenantSol3D H₀ y i j) z| ≤ F_SV1 z :=
        ((Finset.single_le_sum
          (f := fun k' : Fin 3 => |dR3 k' (fun y => saintVenantSol3D H₀ y i j) z|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans
        (Finset.single_le_sum
          (f := fun j' : Fin 3 =>
            ∑ k' : Fin 3, |dR3 k' (fun y => saintVenantSol3D H₀ y i j') z|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))).trans
        (Finset.single_le_sum
          (f := fun i' : Fin 3 => ∑ j' : Fin 3,
            ∑ k' : Fin 3, |dR3 k' (fun y => saintVenantSol3D H₀ y i' j') z|)
          (fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
      have h1 := hmsv1 z (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h1
      dsimp only [B_SV1]; linarith [hle_sum, h1, le_max_left msv1 0]
    · replace hz := not_le.mp hz
      have hd0 : dR3 k (fun y => saintVenantSol3D H₀ y i j) z = 0 :=
        dR3_eq_zero_of_outside (R_0 := 7 * R_0 / 8)
          (fun w hw => by rw [hSV₀_zero w hw.le]; rfl) k (by linarith)
      rw [hd0, abs_zero]; dsimp only [B_SV1]; positivity
  -- Choose scale κ > 0:
  set κ : ℝ := min (ε / B₀) (1 / (2 * (R_Ω + 1) * B₁))
  have hκ_pos : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ_B₀ : κ * B₀ ≤ ε := by
    calc κ * B₀ ≤ (ε / B₀) * B₀ := mul_le_mul_of_nonneg_right (min_le_left _ _) hB₀_pos.le
      _ = ε := div_mul_cancel₀ ε hB₀_pos.ne'
  have hκ_B₁ : R_Ω * (κ * B₁) ≤ 1 / 2 := by
    have h1 : κ * B₁ ≤ 1 / (2 * (R_Ω + 1)) := by
      calc κ * B₁ ≤ (1 / (2 * (R_Ω + 1) * B₁)) * B₁ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hB₁_pos.le
        _ = 1 / (2 * (R_Ω + 1)) := by
            field_simp [hB₁_pos.ne', (by positivity : 0 < R_Ω + 1).ne']
    calc R_Ω * (κ * B₁) ≤ R_Ω * (1 / (2 * (R_Ω + 1))) :=
          mul_le_mul_of_nonneg_left h1 hR_pos.le
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let c_wit : R3 → ℝ := fun z => κ * C₀ z
  set L_grad : ℝ := (κ * B₁) / ε
  set M_SV0 : ℝ := κ * B_SV0
  set M_SV1 : ℝ := κ * B_SV1
  have hLg_ε : L_grad * ε = κ * B₁ := div_mul_cancel₀ (κ * B₁) hε_pos.ne'
  have hSV_scale : ∀ (z : R3) (i j : Fin 3),
      saintVenantSol3D (conformalAniso3D c_wit) z i j =
        κ * saintVenantSol3D H₀ z i j := fun z i j => by
    have hC4 : ContDiff ℝ (4 : ℕ∞) C₀ := hC₀_cd 4
    have hcw4 : ContDiff ℝ (4 : ℕ∞) c_wit := contDiff_const.mul hC4
    rw [saintVenantSol3D_conformalAniso3D_entry hcw4 z i j,
      saintVenantSol3D_conformalAniso3D_entry hC4 z i j]
    have hlap1 : lapAnisoScalar3D c_wit = fun y => κ * lapAnisoScalar3D C₀ y :=
      funext fun y => lapAnisoScalar3D_const_mul κ (hC₀_cd 2) y
    have hlap2 : lapAnisoScalar3D (lapAnisoScalar3D c_wit) z =
        κ * lapAnisoScalar3D (lapAnisoScalar3D C₀) z := by
      rw [hlap1]
      exact lapAnisoScalar3D_const_mul κ
        (contDiff_lapAnisoScalar3D (m := 2) (hC4 : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) C₀)) z
    have hd_lap : dR3 i (dR3 j (lapAnisoScalar3D c_wit)) z =
        κ * dR3 i (dR3 j (lapAnisoScalar3D C₀)) z := by
      have hlap_cd2 : ContDiff ℝ (2 : ℕ∞) (lapAnisoScalar3D C₀) :=
        contDiff_lapAnisoScalar3D (m := 2) (hC4 : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) C₀)
      have h1 : dR3 j (lapAnisoScalar3D c_wit) =
          fun y => κ * dR3 j (lapAnisoScalar3D C₀) y := by
        funext y; rw [hlap1]
        exact dR3_const_mul_apply κ (hlap_cd2.differentiable (by norm_num)) j y
      rw [h1]
      exact dR3_const_mul_apply κ
        ((contDiff_nat_dR3 (m := 1) j
          (hlap_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable one_ne_zero) i z
    rw [hlap2, hd_lap]; ring
  refine ⟨c_wit, L_grad, M_SV0, M_SV1, by dsimp only [L_grad]; positivity, ?_,
    by dsimp only [M_SV0, B_SV0]; positivity, by dsimp only [M_SV1, B_SV1]; positivity,
    fun m => contDiff_const.mul (hC₀_cd m), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (R_Ω * L_grad) * ε = R_Ω * (L_grad * ε) := mul_assoc _ _ _
      _ = R_Ω * (κ * B₁) := by rw [hLg_ε]
      _ ≤ 1 / 2 := hκ_B₁
  · intro z hz
    dsimp only [c_wit]; rw [hC₀_zero z (by linarith), mul_zero]
  · dsimp only [c_wit]; rw [hC₀_0, mul_one]; exact hκ_pos.ne'
  · rw [trace_saintVenantSol3D_conformalAniso3D (contDiff_const.mul (hC₀_cd 4)) 0]
    have hlap1 : lapAnisoScalar3D c_wit = fun y => κ * lapAnisoScalar3D C₀ y :=
      funext fun y => lapAnisoScalar3D_const_mul κ (hC₀_cd 2) y
    rw [hlap1, lapAnisoScalar3D_const_mul κ
      (contDiff_lapAnisoScalar3D (m := 2) (hC₀_cd 4)) 0, hbih_C₀_0]
    linarith
  · intro z
    dsimp only [c_wit]
    rw [abs_mul, abs_of_pos hκ_pos]
    exact (mul_le_mul_of_nonneg_left (hC₀_le z) hκ_pos.le).trans hκ_B₀
  · intro z w
    dsimp only [c_wit]
    rw [fderiv_const_mul ((hC₀_cd 1).differentiable one_ne_zero z), smul_apply, smul_eq_mul,
      abs_mul, abs_of_pos hκ_pos, hLg_ε]
    have hop : |fderiv ℝ C₀ z w| ≤ ‖fderiv ℝ C₀ z‖ * ‖w‖ := by
      simpa [Real.norm_eq_abs] using (fderiv ℝ C₀ z).le_opNorm w
    calc κ * |fderiv ℝ C₀ z w|
        ≤ κ * (‖fderiv ℝ C₀ z‖ * ‖w‖) := mul_le_mul_of_nonneg_left hop hκ_pos.le
      _ ≤ κ * (B₁ * ‖w‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hfd_le z) (norm_nonneg w)) hκ_pos.le
      _ = (κ * B₁) * ‖w‖ := by ring
  · intro z i j
    rw [hSV_scale z i j, abs_mul, abs_of_pos hκ_pos]
    dsimp only [M_SV0]
    exact mul_le_mul_of_nonneg_left (hF0_le z i j) hκ_pos.le
  · intro z i j k
    have hfun : (fun y => saintVenantSol3D (conformalAniso3D c_wit) y i j) =
        fun y => κ * saintVenantSol3D H₀ y i j :=
      funext fun y => hSV_scale y i j
    rw [hfun, dR3_const_mul_apply κ ((hSV₀_cd 1 i j).differentiable one_ne_zero) k z,
      abs_mul, abs_of_pos hκ_pos]
    dsimp only [M_SV1]
    exact mul_le_mul_of_nonneg_left (hF1_le z i j k) hκ_pos.le

end MathlibExt.Analysis.Scattering.ConformalWaveSpeedBoundaryRigidity3D
