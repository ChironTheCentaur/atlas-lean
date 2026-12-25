/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pestov estimates with some positive curvature: Riccati absorption (TENSOR-TOMO-POS-3D, rung 1)

The AH84 line (`CurvedPestovTensorTomography3D` and its sequels) uses `K ≤ 0`
(`curvForm ≤ 0` on `ξ`-orthogonal pairs) to drop the curvature term of the Pestov identity.
This file replaces that sign condition by a quantitative one that allows `K > 0`.

**Riccati absorption.** For a `C¹` function `a` on the phase space and a `C¹` field `Z ⊥ ξ`,
compactly supported and vanishing on `∂Ω × ℝ³` (`Ω` open convex), integrating
`|𝐗 Z − a Z|² ≥ 0` against the Liouville weight `e^{3μ}` and using `⟨𝐗 Z, Z⟩ = ½ X|Z|²` gives
`∫ e^{3μ} |𝐗 Z|² ≥ − ∫ e^{3μ} (X a + a²) |Z|²`.
So if `curvForm(x, ξ, Y) ≤ (1 − α) · (−(X a + a²)) · |Y|²` over `Ω`, the curvature is
`α`-controlled in the sense of Paternain–Salo–Uhlmann (Math. Ann. 2015, arXiv:1404.7009, §4):
`∫ e^{3μ} curvForm(Z) ≤ (1 − α) ∫ e^{3μ} |𝐗 Z|²`.

## Main results
* `setIntegral_weighted_geoX_eq_zero`: `∫_{Ω×ℝ³} e^{3μ} X F = 0` for `F ∈ C¹` compactly supported,
  `F = 0` on `∂Ω × ℝ³` (Liouville invariance with boundary, cone form).
* `riccati_absorb`: `∫ e^{3μ}(|𝐗 Z|² + (X a + a²)|Z|²) = ∫ e^{3μ} |𝐗 Z − a Z|² ≥ 0`.
* `AlphaControlledOn` and `alphaControlledOn_of_riccati`: PSU's `α`-controlled curvature
  (cone form, with boundary) from a pointwise Riccati bound.
* `geoX_eq_zero_of_pestov_convex_riccati`: the `m = 0` Pestov uniqueness of
  `geoX_eq_zero_of_pestov_convex` with `K ≤ 0` replaced by the Riccati bound
  `curvForm ≤ −(X a + a²)|Y|²` over `Ω`.
* The cap `μ = −ε|x|²` (`capFactor`): `curvForm_cap_origin` (`= 4ε|ξ|²|Y|² > 0` at `x = 0`,
  so `K = 4ε > 0` there), `not_curvForm_cap_nonpos` (the AH84 hypothesis fails),
  `cap_riccati_bound` (`a = −⟨ξ, x⟩/2`, `Ω ⊆ B(0,1)`, `0 ≤ ε ≤ 1/400`),
  `alphaControlledOn_cap` (`α = 1/2`) and `geoX_eq_zero_of_pestov_cap`.

## Not covered here
The degree-two mode estimates under `α`-control (PSU §11), the X-ray/transport wiring and the
tensor gauge for the cap are later rungs (`/mnt/project-files/tensor-tomo-pos-3d/PLAN.md`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

open MeasureTheory Set

section PositiveCurvature

variable {μ : Ed 3 → ℝ}

lemma hasCompactSupport_of_vanish' {β γ : Type*} [Zero β] [Zero γ] {Z : Phase 3 → β}
    {F : Phase 3 → γ}
    (hc : HasCompactSupport Z) (hF : ∀ p, p ∉ tsupport Z → F p = 0) : HasCompactSupport F :=
  hc.mono' (fun p hp => by_contra fun h => hp (hF p h))

lemma tsupport_comp_apply_subset {Z : Phase 3 → Fin 3 → ℝ} (i : Fin 3) :
    tsupport (fun p => Z p i) ⊆ tsupport Z :=
  closure_mono fun p hp => fun h => hp (by simp [h])

/-- **Liouville invariance with boundary** (cone form): `∫_{Ω×ℝ³} e^{3μ} X F = 0` for `Ω` open
convex and `F ∈ C¹` compactly supported with `F = 0` on `∂Ω × ℝ³`. -/
theorem setIntegral_weighted_geoX_eq_zero (hμ : ContDiff ℝ 2 μ) {Ω : Set (Ed 3)}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {F : Phase 3 → ℝ} (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) (hb : ∀ x ∈ frontier Ω, ∀ ξ, F (x, ξ) = 0) :
    Integrable (fun p => Real.exp (3 * μ p.1) * geoX μ F p) (volume.restrict (Ω ×ˢ univ)) ∧
      ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * geoX μ F p = 0 := by
  have c2 := contDiff_dμ_fst hμ
  have c3 := contDiff_mu_fst hμ
  have cE : ContDiff ℝ 1 (fun p : Phase 3 => Real.exp (2 * μ p.1)) :=
    ContDiff.exp (contDiff_const.mul c3)
  let A1 : Fin 3 → Phase 3 → ℝ := fun k p => Real.exp (2 * μ p.1) * p.2 k * F p
  let A2 : Fin 3 → Phase 3 → ℝ := fun k p => Real.exp (2 * μ p.1) *
    (nsq p.2 * dμ μ k p.1 - dotμ μ p.1 p.2 * p.2 k) * F p
  have hpt : ∀ p, Real.exp (3 * μ p.1) * geoX μ F p =
      ∑ k, dd (ex k) (A1 k) p + ∑ k, dd (eξ k) (A2 k) p := fun p =>
    weighted_geoX hμ ((hF.differentiable one_ne_zero) p)
  have vA1 : ∀ k, HasCompactSupport (A1 k) := fun k => hc.mul_left
  have vA2 : ∀ k, HasCompactSupport (A2 k) := fun k => hc.mul_left
  have bA1 : ∀ k, ∀ x ∈ frontier Ω, ∀ ξ, A1 k (x, ξ) = 0 := fun k x hx ξ => by
    simp [A1, hb x hx ξ]
  have IA1 := setIntegral_sum_dd_ex hΩo hΩc (fun k => by simp only [A1]; fun_prop) vA1 bA1
  have IA2 := setIntegral_sum_dd_eξ Ω
    (fun k => by simp only [A2, nsq, dotμ, Fin.sum_univ_three]; fun_prop) vA2
  simp only [hpt]
  exact ⟨IA1.1.add IA2.1, by rw [integral_add IA1.1 IA2.1, IA1.2, IA2.2, add_zero]⟩

/-- Regularity package for a field `Z` used in the absorption lemma. -/
structure AdmissibleField (Ω : Set (Ed 3)) (Z : Phase 3 → Fin 3 → ℝ) : Prop where
  contDiff : ∀ i, ContDiff ℝ 1 (fun p => Z p i)
  compact : HasCompactSupport Z
  boundary : ∀ x ∈ frontier Ω, ∀ ξ i, Z (x, ξ) i = 0
  orth : ∀ p : Phase 3, ∑ i, p.2 i * Z p i = 0

lemma vanish_of_notMem_tsupport {Z : Phase 3 → Fin 3 → ℝ} {p : Phase 3}
    (hp : p ∉ tsupport Z) (i : Fin 3) : Z p i = 0 ∧ geoX μ (fun q => Z q i) p = 0 := by
  have hpi : p ∉ tsupport (fun q => Z q i) := fun h => hp (tsupport_comp_apply_subset i h)
  refine ⟨image_eq_zero_of_notMem_tsupport (f := fun q => Z q i) hpi, ?_⟩
  simp [geoX, sprayZ, dd_eq_zero_of_notMem_tsupport hpi]

lemma continuous_covX (hμ : ContDiff ℝ 2 μ) {Z : Phase 3 → Fin 3 → ℝ}
    (hZ : ∀ i, ContDiff ℝ 1 (fun p => Z p i)) (i : Fin 3) :
    Continuous (fun p => covX μ Z p i) := by
  have h2 : ∀ j, Continuous (fun p : Phase 3 => dμ μ j p.1) :=
    fun j => (contDiff_dμ_fst hμ j).continuous
  have h3 : Continuous (fun p : Phase 3 => μ p.1) := (contDiff_mu_fst hμ).continuous
  have h4 : ∀ i, Continuous (fun p : Phase 3 => p.2 i) :=
    fun i => (contDiff_snd_apply' i (n := 0)).continuous
  have hX := continuous_geoX_of_C1 hμ (hZ i)
  have hZc : ∀ j, Continuous (fun p => Z p j) := fun j => (hZ j).continuous
  unfold covX; simp only [Fin.sum_univ_three]
  exact hX.add (((Real.continuous_exp.comp h3.neg).mul ((((hZc 0).mul (h2 0)).add
    ((hZc 1).mul (h2 1))).add ((hZc 2).mul (h2 2)))).mul (h4 i))

/-- **Riccati absorption** (cone form, with boundary). For `a ∈ C¹` and an admissible field `Z`
(`C¹`, compactly supported, `0` on `∂Ω × ℝ³`, `⊥ ξ`), with `Ω` open convex:
`∫ e^{3μ}(|𝐗Z|² + (Xa + a²)|Z|²) = ∫ e^{3μ}|𝐗Z − aZ|²`, both integrable, hence `≥ 0`. -/
theorem riccati_absorb (hμ : ContDiff ℝ 2 μ) {Ω : Set (Ed 3)} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) {a : Phase 3 → ℝ} (ha : ContDiff ℝ 1 a) {Z : Phase 3 → Fin 3 → ℝ}
    (hZ : AdmissibleField Ω Z) :
    Integrable (fun p => Real.exp (3 * μ p.1) * (∑ i, covX μ Z p i ^ 2 +
        (geoX μ a p + a p ^ 2) * ∑ i, Z p i ^ 2)) (volume.restrict (Ω ×ˢ univ)) ∧
      ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * (∑ i, covX μ Z p i ^ 2 +
        (geoX μ a p + a p ^ 2) * ∑ i, Z p i ^ 2) =
      ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * ∑ i, (covX μ Z p i - a p * Z p i) ^ 2 := by
  have hZd : ∀ i q, DifferentiableAt ℝ (fun p => Z p i) q :=
    fun i q => ((hZ.contDiff i).differentiable one_ne_zero) q
  have had : ∀ q, DifferentiableAt ℝ a q := fun q => (ha.differentiable one_ne_zero) q
  set F : Phase 3 → ℝ := fun p => a p * ∑ i, Z p i * Z p i with hFdef
  have cZ := hZ.contDiff
  have cF : ContDiff ℝ 1 F := by simp only [hFdef, Fin.sum_univ_three]; fun_prop
  have vF : HasCompactSupport F := hasCompactSupport_of_vanish' hZ.compact fun p hp => by
    simp [hFdef, (vanish_of_notMem_tsupport (μ := μ) hp _).1]
  have bF : ∀ x ∈ frontier Ω, ∀ ξ, F (x, ξ) = 0 := fun x hx ξ => by
    simp [hFdef, hZ.boundary x hx ξ]
  have IF := setIntegral_weighted_geoX_eq_zero hμ hΩo hΩc cF vF bF
  -- pointwise: e^{3μ}(|𝐗Z|² + (Xa+a²)|Z|²) = e^{3μ}|𝐗Z − aZ|² + e^{3μ} X F
  have hpt : ∀ p, Real.exp (3 * μ p.1) * (∑ i, covX μ Z p i ^ 2 +
      (geoX μ a p + a p ^ 2) * ∑ i, Z p i ^ 2) =
      Real.exp (3 * μ p.1) * ∑ i, (covX μ Z p i - a p * Z p i) ^ 2 +
        Real.exp (3 * μ p.1) * geoX μ F p := by
    intro p
    have hS : DifferentiableAt ℝ (fun q => ∑ i, Z q i * Z q i) p := by
      simp only [Fin.sum_univ_three]
      exact (((hZd 0 p).mul (hZd 0 p)).add ((hZd 1 p).mul (hZd 1 p))).add
        ((hZd 2 p).mul (hZd 2 p))
    have hX : geoX μ F p = geoX μ a p * ∑ i, Z p i * Z p i +
        a p * (∑ i, covX μ Z p i * Z p i + ∑ i, Z p i * covX μ Z p i) := by
      rw [hFdef, geoX_mul (had p) hS,
        geoX_inner (fun i => hZd i p) (fun i => hZd i p) (hZ.orth p) (hZ.orth p)]
    rw [hX]
    simp only [Fin.sum_univ_three]
    ring
  -- integrability of the square term
  have hRc : Continuous (fun p => Real.exp (3 * μ p.1) *
      ∑ i, (covX μ Z p i - a p * Z p i) ^ 2) := by
    have h3 : Continuous (fun p : Phase 3 => μ p.1) := (contDiff_mu_fst hμ).continuous
    have hC := continuous_covX hμ cZ
    have hZc : ∀ j, Continuous (fun p => Z p j) := fun j => (cZ j).continuous
    have hac := ha.continuous
    simp only [Fin.sum_univ_three]
    exact (Real.continuous_exp.comp (continuous_const.mul h3)).mul (by fun_prop)
  have hRs : HasCompactSupport (fun p => Real.exp (3 * μ p.1) *
      ∑ i, (covX μ Z p i - a p * Z p i) ^ 2) :=
    hasCompactSupport_of_vanish' hZ.compact fun p hp => by
      have hv := fun i => vanish_of_notMem_tsupport (μ := μ) hp i
      simp [covX, (hv _).1, (hv _).2]
  have IR : Integrable (fun p => Real.exp (3 * μ p.1) *
      ∑ i, (covX μ Z p i - a p * Z p i) ^ 2) (volume.restrict (Ω ×ˢ univ)) :=
    (hRc.integrable_of_hasCompactSupport hRs).restrict
  simp only [hpt]
  exact ⟨IR.add IF.1, by rw [integral_add IR IF.1, IF.2, add_zero]⟩

theorem riccati_absorb_nonneg (hμ : ContDiff ℝ 2 μ) {Ω : Set (Ed 3)} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) {a : Phase 3 → ℝ} (ha : ContDiff ℝ 1 a) {Z : Phase 3 → Fin 3 → ℝ}
    (hZ : AdmissibleField Ω Z) :
    0 ≤ ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * (∑ i, covX μ Z p i ^ 2 +
        (geoX μ a p + a p ^ 2) * ∑ i, Z p i ^ 2) := by
  rw [(riccati_absorb hμ hΩo hΩc ha hZ).2]
  exact integral_nonneg fun p => mul_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- **`α`-controlled curvature** (PSU 2015 Def. 4.1, cone form with boundary):
`∫ e^{3μ} curvForm(Z) ≤ (1 − α) ∫ e^{3μ} |𝐗 Z|²` for every admissible field `Z`. -/
def AlphaControlledOn (μ : Ed 3 → ℝ) (Ω : Set (Ed 3)) (α : ℝ) : Prop :=
  ∀ Z : Phase 3 → Fin 3 → ℝ, AdmissibleField Ω Z →
    ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * curvForm μ p.1 p.2 (Z p) ≤
      (1 - α) * ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * ∑ i, covX μ Z p i ^ 2

lemma continuous_curvForm (hμ : ContDiff ℝ 2 μ) {Z : Phase 3 → Fin 3 → ℝ}
    (hZc : ∀ j, Continuous (fun p => Z p j)) :
    Continuous (fun p : Phase 3 => curvForm μ p.1 p.2 (Z p)) := by
  have h3 : Continuous (fun p : Phase 3 => μ p.1) := (contDiff_mu_fst hμ).continuous
  have h2 : ∀ j, Continuous (fun p : Phase 3 => dμ μ j p.1) :=
    fun j => (contDiff_dμ_fst hμ j).continuous
  have hd2 : ∀ i j, Continuous (fun p : Phase 3 => d2μ μ i j p.1) := fun i j =>
    ((((hμ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
      one_ne_zero).clm_apply continuous_const).comp continuous_fst
  have h4 : ∀ i, Continuous (fun p : Phase 3 => p.2 i) :=
    fun i => (contDiff_snd_apply' i (n := 0)).continuous
  have hEm : Continuous (fun p : Phase 3 => Real.exp (-μ p.1)) :=
    Real.continuous_exp.comp h3.neg
  simp only [curvForm, nsq, dotμ, Fin.sum_univ_three]
  fun_prop

/-- **`α`-control from a Riccati bound.** If `curvForm(x,ξ,Y) ≤ (1 − α)(−(Xa + a²))|Y|²` for
`x ∈ Ω` and `ξ ⊥ Y`, with `α ≤ 1` and `a ∈ C¹`, then the curvature is `α`-controlled on `Ω`. -/
theorem alphaControlledOn_of_riccati (hμ : ContDiff ℝ 2 μ) {Ω : Set (Ed 3)} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) {a : Phase 3 → ℝ} (ha : ContDiff ℝ 1 a) {α : ℝ} (hα : α ≤ 1)
    (hK : ∀ x ∈ Ω, ∀ (ξ : Ed 3) (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 →
      curvForm μ x ξ Y ≤ (1 - α) * (-(geoX μ a (x, ξ) + a (x, ξ) ^ 2)) * ∑ i, Y i ^ 2) :
    AlphaControlledOn μ Ω α := by
  intro Z hZ
  have hU : MeasurableSet (Ω ×ˢ (univ : Set (Ed 3))) := (hΩo.prod isOpen_univ).measurableSet
  have hZc : ∀ j, Continuous (fun p => Z p j) := fun j => (hZ.contDiff j).continuous
  have h3 : Continuous (fun p : Phase 3 => μ p.1) := (contDiff_mu_fst hμ).continuous
  have hE : Continuous (fun p : Phase 3 => Real.exp (3 * μ p.1)) :=
    Real.continuous_exp.comp (continuous_const.mul h3)
  have hXa := continuous_geoX_of_C1 hμ ha
  have hac := ha.continuous
  have hCv := continuous_covX hμ hZ.contDiff
  have hv := fun p (hp : p ∉ tsupport Z) i => vanish_of_notMem_tsupport (μ := μ) hp i
  have hcurv0 : ∀ p, p ∉ tsupport Z → curvForm μ p.1 p.2 (Z p) = 0 := fun p hp => by
    simp [curvForm, (hv p hp _).1]
  -- the three integrands
  set C : Phase 3 → ℝ := fun p => Real.exp (3 * μ p.1) * curvForm μ p.1 p.2 (Z p) with hC
  set D : Phase 3 → ℝ := fun p => Real.exp (3 * μ p.1) *
    ((-(geoX μ a p + a p ^ 2)) * ∑ i, Z p i ^ 2) with hD
  set Q : Phase 3 → ℝ := fun p => Real.exp (3 * μ p.1) * ∑ i, covX μ Z p i ^ 2 with hQ
  have IC : Integrable C (volume.restrict (Ω ×ˢ univ)) :=
    ((hE.mul (continuous_curvForm hμ hZc)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish' hZ.compact fun p hp => by simp [hcurv0 p hp])).restrict
  have ID : Integrable D (volume.restrict (Ω ×ˢ univ)) := by
    refine (Continuous.integrable_of_hasCompactSupport ?_ ?_).restrict
    · simp only [hD, Fin.sum_univ_three]; exact hE.mul (by fun_prop)
    · exact hasCompactSupport_of_vanish' hZ.compact fun p hp => by simp [hD, (hv p hp _).1]
  have IQ : Integrable Q (volume.restrict (Ω ×ˢ univ)) := by
    refine (Continuous.integrable_of_hasCompactSupport ?_ ?_).restrict
    · simp only [hQ, Fin.sum_univ_three]; exact hE.mul (by fun_prop)
    · exact hasCompactSupport_of_vanish' hZ.compact fun p hp => by
        simp [hQ, covX, (hv p hp _).1, (hv p hp _).2]
  -- ∫ C ≤ (1-α) ∫ D
  have h1 : ∫ p in Ω ×ˢ univ, C p ≤ ∫ p in Ω ×ˢ univ, (1 - α) * D p := by
    refine setIntegral_mono_on IC (ID.const_mul _) hU fun p hp => ?_
    have := hK p.1 hp.1 p.2 (Z p) (hZ.orth p)
    simp only [hC, hD]
    have hEp := (Real.exp_pos (3 * μ p.1)).le
    nlinarith [mul_le_mul_of_nonneg_left this hEp]
  -- ∫ D ≤ ∫ Q (Riccati absorption)
  have h2 : ∫ p in Ω ×ˢ univ, D p ≤ ∫ p in Ω ×ˢ univ, Q p := by
    have hR := riccati_absorb_nonneg hμ hΩo hΩc ha hZ
    have hsplit : ∀ p, Real.exp (3 * μ p.1) * (∑ i, covX μ Z p i ^ 2 +
        (geoX μ a p + a p ^ 2) * ∑ i, Z p i ^ 2) = Q p - D p := fun p => by
      simp only [hQ, hD]; ring
    simp only [hsplit] at hR
    rw [integral_sub IQ ID] at hR
    linarith
  rw [integral_const_mul] at h1
  have : (1 - α) * ∫ p in Ω ×ˢ univ, D p ≤ (1 - α) * ∫ p in Ω ×ˢ univ, Q p :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  exact h1.trans this

lemma admissibleField_vgrad {Ω : Set (Ed 3)} {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u)
    (hc : HasCompactSupport u) (hb : ∀ x ∈ frontier Ω, ∀ ξ, u (x, ξ) = 0) :
    AdmissibleField Ω (vgrad u) where
  contDiff := contDiff_vgrad hu
  compact := hc.mono' fun p hp => by_contra fun h => hp (by
    funext i; exact (geoX_vgrad_hgrad_eq_zero (μ := fun _ => 0) h).2.1 i)
  boundary := fun x hx ξ i =>
    vgrad_eq_zero_of_slice (hu.differentiable (by norm_num)) (hb x hx) ξ i
  orth := sum_xi_vgrad u

/-- **`m = 0` Pestov uniqueness with a Riccati curvature bound** (allows `K > 0`): the conclusion
of `geoX_eq_zero_of_pestov_convex` with `K ≤ 0` replaced by
`curvForm(x, ξ, Y) ≤ −(X a + a²)(x, ξ) · |Y|²` for `x ∈ Ω`, `ξ ⊥ Y`, some `a ∈ C¹`. -/
theorem geoX_eq_zero_of_pestov_convex_riccati (hμ : ContDiff ℝ 2 μ) {Ω : Set (Ed 3)}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {a : Phase 3 → ℝ} (ha : ContDiff ℝ 1 a)
    (hK : ∀ x ∈ Ω, ∀ (ξ : Ed 3) (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 →
      curvForm μ x ξ Y ≤ (-(geoX μ a (x, ξ) + a (x, ξ) ^ 2)) * ∑ i, Y i ^ 2)
    {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u)
    (hb : ∀ x ∈ frontier Ω, ∀ ξ, u (x, ξ) = 0)
    (hf : ∀ q : Phase 3, q.1 ∈ Ω → ∀ i, vgrad (geoX μ u) q i = 0) :
    ∀ q : Phase 3, q.1 ∈ Ω → geoX μ u q = 0 := by
  have hU : IsOpen (Ω ×ˢ (univ : Set (Ed 3))) := hΩo.prod isOpen_univ
  have hZ := admissibleField_vgrad hu hc hb
  have hI := pestov_integrated_convex hμ hΩo hΩc hu hc hb
  have h3 : Continuous (fun p : Phase 3 => μ p.1) := (contDiff_mu_fst hμ).continuous
  have hE : Continuous (fun p : Phase 3 => Real.exp (3 * μ p.1)) :=
    Real.continuous_exp.comp (continuous_const.mul h3)
  have hZc : ∀ j, Continuous (fun p => vgrad u p j) := fun j => (hZ.contDiff j).continuous
  have hXa := continuous_geoX_of_C1 hμ ha
  have hac := ha.continuous
  have hXu : Continuous (geoX μ u) := (contDiff_geoX hμ hu).continuous
  have h4 : ∀ i, Continuous (fun p : Phase 3 => p.2 i) :=
    fun i => (contDiff_snd_apply' i (n := 0)).continuous
  have hv := fun p (hp : p ∉ tsupport (vgrad u)) i => vanish_of_notMem_tsupport (μ := μ) hp i
  set R : Phase 3 → ℝ := fun p => Real.exp (3 * μ p.1) * (∑ i, covX μ (vgrad u) p i ^ 2 +
    (geoX μ a p + a p ^ 2) * ∑ i, vgrad u p i ^ 2) with hR
  set D : Phase 3 → ℝ := fun p => Real.exp (3 * μ p.1) *
    ((-(geoX μ a p + a p ^ 2)) * ∑ i, vgrad u p i ^ 2 - curvForm μ p.1 p.2 (vgrad u p)) with hD
  set W : Phase 3 → ℝ := fun p => Real.exp (3 * μ p.1) * (2 * nsq p.2 * geoX μ u p ^ 2) with hW
  have IR : Integrable R (volume.restrict (Ω ×ˢ univ)) := (riccati_absorb hμ hΩo hΩc ha hZ).1
  have hR0 : 0 ≤ ∫ p in Ω ×ˢ univ, R p := riccati_absorb_nonneg hμ hΩo hΩc ha hZ
  have ID : Integrable D (volume.restrict (Ω ×ˢ univ)) := by
    refine (Continuous.integrable_of_hasCompactSupport ?_ ?_).restrict
    · simp only [hD, Fin.sum_univ_three]
      exact hE.mul ((by fun_prop : Continuous fun p => (-(geoX μ a p + a p ^ 2)) *
        (vgrad u p 0 ^ 2 + vgrad u p 1 ^ 2 + vgrad u p 2 ^ 2)).sub
        (continuous_curvForm hμ hZc))
    · exact hasCompactSupport_of_vanish' hZ.compact fun p hp => by
        simp [hD, curvForm, (hv p hp _).1]
  have IW : Integrable W (volume.restrict (Ω ×ˢ univ)) := by
    refine (Continuous.integrable_of_hasCompactSupport ?_ ?_).restrict
    · simp only [hW, nsq, Fin.sum_univ_three]; exact hE.mul (by fun_prop)
    · exact hasCompactSupport_of_vanish' hc fun p hp => by
        simp [hW, (geoX_vgrad_hgrad_eq_zero (μ := μ) hp).1]
  have hD0 : 0 ≤ ∫ p in Ω ×ˢ univ, D p := by
    refine setIntegral_nonneg hU.measurableSet fun p hp => ?_
    have := hK p.1 hp.1 p.2 (vgrad u p) (sum_xi_vgrad u p)
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  -- the Pestov identity, with `∇ᵥ X u = 0` on `Ω`, reads `∫ (R + D + W) = 0`
  have hEq : EqOn (fun p : Phase 3 => Real.exp (3 * μ p.1) * (∑ i, vgrad (geoX μ u) p i ^ 2 -
      ∑ i, covX μ (vgrad u) p i ^ 2 + curvForm μ p.1 p.2 (vgrad u p) -
      2 * nsq p.2 * geoX μ u p ^ 2)) (fun p => -(R p + D p + W p)) (Ω ×ˢ univ) := by
    intro p hp
    simp only [hR, hD, hW, hf p hp.1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    ring
  rw [setIntegral_congr_fun hU.measurableSet hEq, integral_neg,
    integral_add (f := fun p => R p + D p) (IR.add ID) IW, integral_add IR ID] at hI
  have hW0 : ∫ p in Ω ×ˢ univ, W p = 0 := by
    have : 0 ≤ ∫ p in Ω ×ˢ univ, W p := integral_nonneg fun p => by
      have hn : 0 ≤ nsq p.2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      simp only [hW]; positivity
    linarith
  have hWc : Continuous W := by simp only [hW, nsq, Fin.sum_univ_three]; exact hE.mul (by fun_prop)
  have hWnn : ∀ p, 0 ≤ W p := fun p => by
    have hn : 0 ≤ nsq p.2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    simp only [hW]; positivity
  have hae : W =ᵐ[volume.restrict (Ω ×ˢ univ)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hWnn) IW).1 hW0
  have hW00 : EqOn W 0 (Ω ×ˢ univ) :=
    Measure.eqOn_open_of_ae_eq hae hU hWc.continuousOn continuousOn_const
  intro q hqΩ
  have hq : W q = 0 := hW00 ⟨hqΩ, mem_univ _⟩
  have hz : nsq q.2 * geoX μ u q ^ 2 = 0 := by
    have h3 := (mul_eq_zero.mp hq).resolve_left (Real.exp_pos _).ne'
    linarith
  rcases mul_eq_zero.mp hz with h | h
  · have h0 : ∀ i, q.2 i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (q.2 i))).mp h i
        (Finset.mem_univ _)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp [geoX, sprayZ, dotμ, h, h0]
  · exact pow_eq_zero_iff two_ne_zero |>.mp h

/-! ### The cap `μ = −ε|x|²`: positive curvature at the origin -/

/-- The cap conformal factor `μ(x) = −ε ‖x‖²` (`K = 4ε > 0` at the origin for `ε > 0`). -/
def capFactor (ε : ℝ) : Ed 3 → ℝ := fun x => -ε * ‖x‖ ^ 2

lemma contDiff_capFactor (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (capFactor ε) :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

lemma fderiv_capFactor (ε : ℝ) (x v : Ed 3) :
    fderiv ℝ (capFactor ε) x v = 2 * (-ε) * inner ℝ x v := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-ε)).fderiv
  rw [show capFactor ε = fun x => -ε * ‖x‖ ^ 2 from rfl, h]
  simp only [FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    Pi.mul_apply, Pi.ofNat_apply]
  rw [innerSL_apply_apply]
  ring

lemma dμ_cap (ε : ℝ) (i : Fin 3) (x : Ed 3) : dμ (capFactor ε) i x = 2 * (-ε) * x i := by
  simp only [dμ, fderiv_capFactor, EuclideanSpace.inner_single_right]
  simp

lemma d2μ_cap (ε : ℝ) (i j : Fin 3) (x : Ed 3) :
    d2μ (capFactor ε) i j x = if i = j then 2 * (-ε) else 0 := by
  have : dμ (capFactor ε) j = ⇑((2 * (-ε)) • (EuclideanSpace.proj j : Ed 3 →L[ℝ] ℝ)) := by
    funext y; rw [dμ_cap]; simp
  simp only [d2μ, this, ContinuousLinearMap.fderiv]
  by_cases h : i = j
  · subst h; simp
  · simp [h, EuclideanSpace.single, Ne.symm h]

lemma capFactor_apply (ε : ℝ) (x : Ed 3) : capFactor ε x = -ε * ∑ i, x i ^ 2 := by
  simp [capFactor, EuclideanSpace.norm_sq_eq]

/-- Closed form of the cap curvature on orthogonal pairs:
`curvForm = e^{−2μ} (4ε|ξ|²|Y|² − ⟨∇μ, ξ × Y⟩²)`. -/
theorem curvForm_cap_eq (ε : ℝ) (x ξ : Ed 3) (Y : Fin 3 → ℝ) (hξY : ∑ i, ξ i * Y i = 0) :
    curvForm (capFactor ε) x ξ Y = Real.exp (-capFactor ε x) ^ 2 *
      (4 * ε * (∑ i, ξ i ^ 2) * (∑ i, Y i ^ 2) -
        ((2 * (-ε) * x 0) * (ξ 1 * Y 2 - ξ 2 * Y 1) + (2 * (-ε) * x 1) * (ξ 2 * Y 0 - ξ 0 * Y 2) +
          (2 * (-ε) * x 2) * (ξ 0 * Y 1 - ξ 1 * Y 0)) ^ 2) := by
  set E := Real.exp (-capFactor ε x)
  simp only [curvForm, dotμ, nsq, dμ_cap, d2μ_cap, Fin.sum_univ_three] at hξY ⊢
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add]
  linear_combination (E ^ 2 * (4 * ε ^ 2 * (Y 0 * ξ 0 * x 0 ^ 2 - Y 0 * ξ 0 * x 1 ^ 2 -
    Y 0 * ξ 0 * x 2 ^ 2 + 2 * Y 0 * ξ 1 * x 0 * x 1 + 2 * Y 0 * ξ 2 * x 0 * x 2 +
    2 * Y 1 * ξ 0 * x 0 * x 1 - Y 1 * ξ 1 * x 0 ^ 2 + Y 1 * ξ 1 * x 1 ^ 2 - Y 1 * ξ 1 * x 2 ^ 2 +
    2 * Y 1 * ξ 2 * x 1 * x 2 + 2 * Y 2 * ξ 0 * x 0 * x 2 + 2 * Y 2 * ξ 1 * x 1 * x 2 -
    Y 2 * ξ 2 * x 0 ^ 2 - Y 2 * ξ 2 * x 1 ^ 2 + Y 2 * ξ 2 * x 2 ^ 2))) * hξY

/-- **Positive curvature at the origin**: `curvForm (capFactor ε) 0 ξ Y = 4ε|ξ|²|Y|²`
for `ξ ⊥ Y`, i.e. the sectional curvature of `e^{−2ε|x|²}δ` at `0` is `4ε`. -/
theorem curvForm_cap_origin (ε : ℝ) (ξ : Ed 3) (Y : Fin 3 → ℝ) (hξY : ∑ i, ξ i * Y i = 0) :
    curvForm (capFactor ε) 0 ξ Y = 4 * ε * (∑ i, ξ i ^ 2) * (∑ i, Y i ^ 2) := by
  rw [curvForm_cap_eq ε 0 ξ Y hξY]
  simp [capFactor]

/-- The cap with `ε > 0` violates the AH84 hypothesis `K ≤ 0`. -/
theorem not_curvForm_cap_nonpos {ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ (x ξ : Ed 3) (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm (capFactor ε) x ξ Y ≤ 0 := by
  intro h
  have hξY : ∑ i, (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Ed 3) i * (![0, 1, 0] : Fin 3 → ℝ) i
      = 0 := by simp
  have := h 0 _ _ hξY
  rw [curvForm_cap_origin ε _ _ hξY] at this
  simp [Fin.sum_univ_three] at this
  linarith

/-- The Riccati function `a(x, ξ) = −⟨ξ, x⟩ / 2` used for the cap. -/
def capA : Phase 3 → ℝ := fun p => -(1 / 2) * ∑ i, p.2 i * p.1 i

lemma contDiff_capA : ContDiff ℝ 1 capA := by
  unfold capA; simp only [Fin.sum_univ_three]
  have h1 : ∀ i, ContDiff ℝ 1 (fun p : Phase 3 => p.1 i) := fun i =>
    ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp (ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3))).contDiff
  have h2 : ∀ i, ContDiff ℝ 1 (fun p : Phase 3 => p.2 i) := fun i => contDiff_snd_apply' i
  fun_prop

lemma dd_capA (q : Phase 3) (k : Fin 3) :
    dd (ex k) capA q = -(1 / 2) * q.2 k ∧ dd (eξ k) capA q = -(1 / 2) * q.1 k := by
  unfold dd capA
  simp only [Fin.sum_univ_three]
  constructor <;>
  · simp (disch := fun_prop) only [fderiv_fun_add, fderiv_fun_mul,
      fderiv_fst_apply, fderiv_snd_apply, add_apply, smul_apply, smul_eq_mul]
    fin_cases k <;> simp [ex, eξ]

lemma geoX_capA (ε : ℝ) (q : Phase 3) :
    geoX (capFactor ε) capA q = Real.exp (-capFactor ε q.1) * (-(1 / 2)) *
      ((∑ i, q.2 i ^ 2) * (1 - 2 * ε * ∑ i, q.1 i ^ 2) + 2 * ε * (∑ i, q.2 i * q.1 i) ^ 2) := by
  simp only [geoX, sprayZ, nsq, dotμ, dμ_cap, (dd_capA q _).1, (dd_capA q _).2,
    Fin.sum_univ_three]
  ring

/-- **The cap Riccati bound.** For `0 ≤ ε ≤ 1/400` and `‖x‖ < 1`, with `D = −(X a + a²)` for
`a = capA`: `D ≥ 0` and `curvForm(x, ξ, Y) ≤ (1 − 1/2) · D · |Y|²` on `ξ ⊥ Y`. -/
theorem cap_riccati {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 400) {x : Ed 3} (hx : ‖x‖ < 1)
    (ξ : Ed 3) (Y : Fin 3 → ℝ) (hξY : ∑ i, ξ i * Y i = 0) :
    0 ≤ -(geoX (capFactor ε) capA (x, ξ) + capA (x, ξ) ^ 2) ∧
    curvForm (capFactor ε) x ξ Y ≤
      (1 - 1 / 2) * (-(geoX (capFactor ε) capA (x, ξ) + capA (x, ξ) ^ 2)) * ∑ i, Y i ^ 2 := by
  rw [geoX_capA, curvForm_cap_eq ε x ξ Y hξY]
  simp only [capA]
  set E := Real.exp (-capFactor ε (x, ξ).1) with hE
  set S := ∑ i, ξ i ^ 2 with hS
  set T := ∑ i, Y i ^ 2 with hT
  set R := ∑ i, x i ^ 2 with hR
  set P := ∑ i, ξ i * x i with hP
  have hR1 : R < 1 := by
    have : ‖x‖ ^ 2 = R := by simp [hR, EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg x]
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hPSR : P ^ 2 ≤ S * R := by
    simp only [hP, hS, hR, Fin.sum_univ_three]
    nlinarith [sq_nonneg (ξ 0 * x 1 - ξ 1 * x 0), sq_nonneg (ξ 0 * x 2 - ξ 2 * x 0),
      sq_nonneg (ξ 1 * x 2 - ξ 2 * x 1)]
  have hP' : P ^ 2 ≤ S := by nlinarith
  have hE1 : 1 ≤ E := by
    rw [hE]; apply Real.one_le_exp
    simp only [capFactor]; nlinarith [sq_nonneg ‖x‖]
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hEe : E ≤ Real.exp 1 := by
    rw [hE]; apply Real.exp_le_exp.mpr
    simp only [capFactor]; nlinarith [mul_le_mul_of_nonneg_left hx2 hε0]
  have he := Real.exp_one_lt_d9
  have hE3 : E < 3 := by linarith
  -- the Riccati term
  set M := S * (1 - 2 * ε * R) + 2 * ε * P ^ 2 with hM
  have hM1 : S * (1 - 2 * ε) ≤ M := by
    have : 0 ≤ 2 * ε * P ^ 2 := by positivity
    nlinarith [mul_nonneg hS0 hε0]
  have hM0 : 0 ≤ S * (1 - 2 * ε) := mul_nonneg hS0 (by linarith)
  have hEM : M ≤ E * M := by nlinarith
  have hDdef : -(E * (-(1 / 2)) * M + (-(1 / 2) * P) ^ 2) = (1 / 2) * E * M - (1 / 4) * P ^ 2 := by
    ring
  have hD : (1 / 4 - ε) * S ≤ (1 / 2) * E * M - (1 / 4) * P ^ 2 := by nlinarith
  set Cr := (2 * (-ε) * x 0) * (ξ 1 * Y 2 - ξ 2 * Y 1) +
      (2 * (-ε) * x 1) * (ξ 2 * Y 0 - ξ 0 * Y 2) + (2 * (-ε) * x 2) * (ξ 0 * Y 1 - ξ 1 * Y 0)
    with hCr
  have hE2 : E ^ 2 ≤ 9 := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [hDdef]; nlinarith
  · rw [hDdef]
    have hST : 0 ≤ S * T := mul_nonneg hS0 hT0
    have hexp : E ^ 2 * (4 * ε * S * T - Cr ^ 2) = E ^ 2 * (4 * ε * (S * T)) - E ^ 2 * Cr ^ 2 := by
      ring
    have hc0 : 0 ≤ E ^ 2 * Cr ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h1 : E ^ 2 * (4 * ε * (S * T)) ≤ 9 * (4 * ε * (S * T)) :=
      mul_le_mul_of_nonneg_right hE2 (by positivity)
    have h2 : (1 - 1 / 2) * ((1 / 4 - ε) * S) * T ≤
        (1 - 1 / 2) * ((1 / 2) * E * M - (1 / 4) * P ^ 2) * T :=
      mul_le_mul_of_nonneg_right (by linarith) hT0
    have h3 : (1 - 1 / 2) * ((1 / 4 - ε) * S) * T =
        (1 / 8) * (S * T) - (1 / 2) * (ε * (S * T)) := by ring
    have h4 : 9 * (4 * ε * (S * T)) = 36 * (ε * (S * T)) := by ring
    have hεW : ε * (S * T) ≤ 1 / 400 * (S * T) := mul_le_mul_of_nonneg_right hε hST
    linarith

lemma capFactor_contDiff_two (ε : ℝ) : ContDiff ℝ 2 (capFactor ε) :=
  (contDiff_capFactor ε).of_le (by norm_cast)

/-- **`α`-controlled curvature for the cap** (`α = 1/2`) on every open convex `Ω ⊆ B(0, 1)`,
`0 ≤ ε ≤ 1/400`. -/
theorem alphaControlledOn_cap {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 400) {Ω : Set (Ed 3)}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩ : Ω ⊆ Metric.ball 0 1) :
    AlphaControlledOn (capFactor ε) Ω (1 / 2) :=
  alphaControlledOn_of_riccati (capFactor_contDiff_two ε) hΩo hΩc contDiff_capA (by norm_num)
    fun x hx ξ Y hξY => (cap_riccati hε0 hε (by simpa using hΩ hx) ξ Y hξY).2

/-- **`m = 0` Pestov uniqueness on the cap** `e^{−2ε|x|²}δ` (`K = 4ε > 0` at the origin):
for `0 ≤ ε ≤ 1/400`, `Ω ⊆ B(0, 1)` open convex, `u ∈ C²` compactly supported, `u = 0` on
`∂Ω × ℝ³`, and `∇ᵥ X u = 0` over `Ω`, `X u = 0` on `Ω × ℝ³`. -/
theorem geoX_eq_zero_of_pestov_cap {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 400) {Ω : Set (Ed 3)}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩ : Ω ⊆ Metric.ball 0 1)
    {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u)
    (hb : ∀ x ∈ frontier Ω, ∀ ξ, u (x, ξ) = 0)
    (hf : ∀ q : Phase 3, q.1 ∈ Ω → ∀ i, vgrad (geoX (capFactor ε) u) q i = 0) :
    ∀ q : Phase 3, q.1 ∈ Ω → geoX (capFactor ε) u q = 0 :=
  geoX_eq_zero_of_pestov_convex_riccati (capFactor_contDiff_two ε) hΩo hΩc contDiff_capA
    (fun x hx ξ Y hξY => by
      obtain ⟨h0, h1⟩ := cap_riccati hε0 hε (by simpa using hΩ hx) ξ Y hξY
      have hT : 0 ≤ ∑ i, Y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith [mul_nonneg h0 hT])
    hu hc hb hf

/-- **The witness, assembled**: `ε = 1/400`, `Ω = B(0, 1)`. Positive curvature at the origin,
the AH84 sign hypothesis fails, and the curvature is `1/2`-controlled on the ball. -/
theorem cap_witness :
    curvForm (capFactor (1 / 400)) 0 (EuclideanSpace.single 0 1) ![0, 1, 0] = 1 / 100 ∧
    (¬ ∀ (x ξ : Ed 3) (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 →
      curvForm (capFactor (1 / 400)) x ξ Y ≤ 0) ∧
    AlphaControlledOn (capFactor (1 / 400)) (Metric.ball 0 1) (1 / 2) := by
  refine ⟨?_, not_curvForm_cap_nonpos (by norm_num),
    alphaControlledOn_cap (by norm_num) le_rfl Metric.isOpen_ball (convex_ball 0 1) le_rfl⟩
  rw [curvForm_cap_origin _ _ _ (by simp)]
  simp [Fin.sum_univ_three]; norm_num

end PositiveCurvature

end

end MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
