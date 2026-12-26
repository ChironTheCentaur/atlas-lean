/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearConvectionHelmholtzIncreasingStability3D
public import MathlibExt.Analysis.Scattering.DisjointFaceNonlinearHelmholtzProp3D

/-!
# Track I Rung 3 (Part 1): Unweighted Gauge-Free Disjoint Opposite-Face (`F_+ × F_-`)
# 3D Nonlinear Convection-Reaction Helmholtz Propagating Increasing Stability

This file establishes Sections 1–4 of Track I Rung 3 for the polynomial nonlinear
convection-reaction Helmholtz equation on `Q_L = (-L/2, L/2)³`:
$$-\Delta u - k^2 u + \sum_{j=1}^N \Bigl(u^j \langle A_j(x), \nabla u \rangle
  + q_{j+1}(x)\, u^{j+1}\Bigr) = 0 \quad \text{in } Q_L, \qquad u|_{\partial Q_L} = g,$$
from **disjoint opposite single-face (`F_+ × F_-`)** weak-`H¹` Dirichlet-to-Neumann measurements:
- Dirichlet sources `g` supported exclusively on the top face `F_+ = {x 0 = +L/2}`
  (`VanishesOffTopFace L g`),
- Weak conormal Neumann tests `h` supported exclusively on the **disjoint opposite bottom face**
  `F_- = {x 0 = -L/2}` (`VanishesOffBotFace L h`).

## Architecture
- **Section 1:** Unified 3D mixed Dirichlet-sine / Neumann-cosine orthonormal basis `mixBasis3D`
  covering all 8 coordinate-wise parities `useCos : Fin 3 → Bool`, its 3D Parseval identity
  `mixBasis3D_parseval`, `H¹` derivative-duality Bessel bound, and `H⁻¹(Q_L)` cutoff bound
  `abs_boxIntegral_le_of_mixBasisCoeff_bound`.
- **Section 2:** Disjoint-face (`F_+ × F_-`) multilinear polarization
  (`dfConvHelm_multilinear_bound_of_DtN`, `dfConvHelm_multilinear_zero_of_equal_DtN`),
  top-face propagating and evanescent gradient/`H¹` bounds, and specialized propagating (`m = 1`)
  and evanescent (`∀ m ∈ Icc 1 N`) multilinear bounds.
- **Section 3:** Two-angle propagating waveguide triples (`β ∈ {26/100, 34/100}`) with exact
  phase determinant `≥ 1/2`, exact derivative trig product-to-sum isolation suppressing `q₂ - p₂`
  by `O(1/k)` and transverse cross-components by `O(1/√R_k)`, and `2×2` angle elimination
  (`det ≥ 7/100`) recovering all 3 vector components `(A₁ - B₁)_0, (A₁ - B₁)_1, (A₁ - B₁)_2`
  completely gauge-free (breaking pure-gradient gauge `A₁ = ∇φ`).
- **Section 4:** Headline Theorem 1
  (`disjointFace_nonlinear_convection_helmholtz_propagating_increasing_stability_3D`):
  100% unweighted, 100% gauge-free `O((1 + k)⁷ δ^{1/3} + k^{-1/5})` propagating increasing
  stability for all 3 components of `A₁ - B₁` on `F_+ × F_-` (requiring only `ContDiff ℝ 1` on
  `A₁, B₁` and `Continuous` on `q₂, p₂`).
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology Polynomial
open scoped BigOperators RealInnerProductSpace _root_.InnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D
open MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.NonlinearConvectionHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.DisjointFaceNonlinearHelmholtzIncreasingStability3D

namespace MathlibExt.Analysis.Scattering
namespace DisjointFaceNonlinearConvectionHelmholtzIncreasingStability3D

private abbrev R3 := Rd 3

/-! ### Section 1: Unified 3D Mixed Sine/Cosine Orthonormal Basis & `H⁻¹` Cutoff Bound -/

/-- 1D mixed basis element: `neuCos1D L n` if `isCos = true`, `dirSine1D L n` if `isCos = false`. -/
noncomputable def mixBasis1D (L : ℝ) (isCos : Bool) (n : ℕ) (t : ℝ) : ℝ :=
  if isCos then neuCos1D L n t else dirSine1D L n t

/-- 3D mixed Dirichlet-sine / Neumann-cosine tensor-product basis on `Q_L`. -/
noncomputable def mixBasis3D (L : ℝ) (useCos : Fin 3 → Bool) (n : Fin 3 → ℕ) (x : R3) : ℝ :=
  ∏ j : Fin 3, mixBasis1D L (useCos j) (n j) (x j)

/-- 3D mixed basis inner product coefficient on `Q_L`. -/
noncomputable def mixBasisCoeff (L : ℝ) (useCos : Fin 3 → Bool) (f : R3 → ℝ)
    (n : Fin 3 → ℕ) : ℝ :=
  ∫ x in boxSetND b3 L, f x * mixBasis3D L useCos n x

/-- 3D mixed Laplacian eigenvalue on `Q_L`. -/
noncomputable def mixBasisEig3D (L : ℝ) (useCos : Fin 3 → Bool) (n : Fin 3 → ℕ) : ℝ :=
  ∑ j : Fin 3, (Real.pi * (if useCos j then (n j : ℝ) else (n j : ℝ) + 1) / L) ^ 2

lemma mixBasisEig3D_nonneg (L : ℝ) (useCos : Fin 3 → Bool) (n : Fin 3 → ℕ) :
    0 ≤ mixBasisEig3D L useCos n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma mixBasis1D_contDiff (L : ℝ) (isCos : Bool) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (mixBasis1D L isCos n) := by
  unfold mixBasis1D
  cases isCos
  · simpa using dirSine1D_contDiff L n
  · simpa using neuCos1D_contDiff L n

lemma mixBasis3D_contDiff (L : ℝ) (useCos : Fin 3 → Bool) (n : Fin 3 → ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (mixBasis3D L useCos n) := by
  have h1 : ∀ j : Fin 3,
      ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => mixBasis1D L (useCos j) (n j) (x j)) :=
    fun j => (mixBasis1D_contDiff L (useCos j) (n j)).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.of_le le_top)
  have heq : mixBasis3D L useCos n = fun x : R3 =>
      mixBasis1D L (useCos 0) (n 0) (x 0) * mixBasis1D L (useCos 1) (n 1) (x 1) *
        mixBasis1D L (useCos 2) (n 2) (x 2) := funext fun x => by
    unfold mixBasis3D; rw [Fin.prod_univ_three]
  rw [heq]; exact ((h1 0).mul (h1 1)).mul (h1 2)

lemma abs_mixBasis1D_le {L : ℝ} (hL : 0 < L) (isCos : Bool) (n : ℕ) (t : ℝ) :
    |mixBasis1D L isCos n t| ≤ Real.sqrt (2 / L) := by
  unfold mixBasis1D
  cases isCos
  · simpa using abs_dirSine1D_le hL n t
  · simpa using abs_neuCos1D_le hL n t

lemma integral_mixBasis1D_mul {L : ℝ} (hL : 0 < L) (isCos : Bool) (a b : ℕ) :
    ∫ t in (-L / 2)..(L / 2), mixBasis1D L isCos a t * mixBasis1D L isCos b t =
      if a = b then 1 else 0 := by
  unfold mixBasis1D
  cases isCos
  · simpa using integral_dirSine1D_mul hL a b
  · simpa using integral_neuCos1D_mul hL a b

lemma mixBasis3D_orthonormal {L : ℝ} (hL : 0 < L) (useCos : Fin 3 → Bool)
    (n m : Fin 3 → ℕ) :
    ∫ x in boxSetND b3 L, mixBasis3D L useCos n x * mixBasis3D L useCos m x =
      if n = m then 1 else 0 := by
  have hpt : ∀ x : R3, mixBasis3D L useCos n x * mixBasis3D L useCos m x =
      (mixBasis1D L (useCos 0) (n 0) (x 0) * mixBasis1D L (useCos 0) (m 0) (x 0)) *
      (mixBasis1D L (useCos 1) (n 1) (x 1) * mixBasis1D L (useCos 1) (m 1) (x 1)) *
      (mixBasis1D L (useCos 2) (n 2) (x 2) * mixBasis1D L (useCos 2) (m 2) (x 2)) := fun x => by
    unfold mixBasis3D; rw [Fin.prod_univ_three, Fin.prod_univ_three]; ring
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
    boxIntegral_sep3 hL
      (f0 := fun t => mixBasis1D L (useCos 0) (n 0) t * mixBasis1D L (useCos 0) (m 0) t)
      (f1 := fun t => mixBasis1D L (useCos 1) (n 1) t * mixBasis1D L (useCos 1) (m 1) t)
      (f2 := fun t => mixBasis1D L (useCos 2) (n 2) t * mixBasis1D L (useCos 2) (m 2) t),
    integral_mixBasis1D_mul hL, integral_mixBasis1D_mul hL, integral_mixBasis1D_mul hL]
  by_cases hnm : n = m
  · subst hnm; simp
  · simp only [hnm, ↓reduceIte]
    have hex : ∃ j : Fin 3, n j ≠ m j := by
      by_contra hall; push Not at hall; exact hnm (funext hall)
    obtain ⟨j, hj⟩ := hex
    fin_cases j
    · have h0 : n 0 ≠ m 0 := by simpa using hj
      simp [h0]
    · have h1 : n 1 ≠ m 1 := by simpa using hj
      simp [h1]
    · have h2 : n 2 ≠ m 2 := by simpa using hj
      simp [h2]

private lemma abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa using abs_sub_le a 0 b

private lemma dfc_integral_boxSetND_eq_iterated_real {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {f : R3 → ℝ} (hf : Continuous f) :
    ∫ x in boxSetND b3 L, f x =
      ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b3 j t y) := by
  have hC := integral_boxSetND_eq_iterated b3 hL j (Complex.continuous_ofReal.comp hf)
  have hL_eq : (∫ x in boxSetND b3 L, ((f x : ℝ) : ℂ)) =
      ((∫ x in boxSetND b3 L, f x : ℝ) : ℂ) := integral_ofReal
  have hR_eq : (∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2),
        ((f (boxPoint b3 j t y) : ℝ) : ℂ)) =
      ((∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b3 j t y) : ℝ) : ℂ) := by
    have hin : ∀ y : Fin 2 → ℝ,
        (∫ t in (-L / 2)..(L / 2), ((f (boxPoint b3 j t y) : ℝ) : ℂ)) =
          ((∫ t in (-L / 2)..(L / 2), f (boxPoint b3 j t y) : ℝ) : ℂ) := fun _ =>
      intervalIntegral.integral_ofReal
    simp_rw [hin]; exact integral_ofReal
  exact Complex.ofReal_injective (hL_eq.symm.trans (hC.trans hR_eq))

private lemma dfc_continuous_boxPoint_coord (j : Fin 3) (y : Fin 2 → ℝ) :
    Continuous (fun t : ℝ => boxPoint b3 j t y) := by
  have hfun : (fun t : ℝ => boxPoint b3 j t y) = fun t => boxPoint b3 j 0 y + t • b3 j :=
    funext fun t => boxPoint_eq_add_smul b3 j t y
  rw [hfun]; exact continuous_const.add (continuous_id.smul continuous_const)

private lemma dfc_continuous_boxPoint_pair (j : Fin 3) :
    Continuous (fun p : (Fin 2 → ℝ) × ℝ => boxPoint b3 j p.2 p.1) := by
  have hfun : (fun p : (Fin 2 → ℝ) × ℝ => boxPoint b3 j p.2 p.1) =
      fun p => p.2 • b3 j + ∑ r : Fin 2, p.1 r • b3 (j.succAbove r) := funext fun p => by
    ext i
    have hcoord : (boxPoint b3 j p.2 p.1) i = ⟪b3 i, boxPoint b3 j p.2 p.1⟫_ℝ :=
      (sl_inner_b3 i _).symm
    have hrhs : (p.2 • b3 j + ∑ r : Fin 2, p.1 r • b3 (j.succAbove r)) i =
        ⟪b3 i, p.2 • b3 j + ∑ r : Fin 2, p.1 r • b3 (j.succAbove r)⟫_ℝ :=
      (sl_inner_b3 i _).symm
    rw [hcoord, hrhs, inner_add_right, inner_smul_right, inner_sum]
    by_cases hi : i = j
    · subst hi
      rw [boxPoint_inner_same b3 i p.2 p.1, b3.inner_eq_one, mul_one]
      have h0 : ∑ r : Fin 2, ⟪b3 i, p.1 r • b3 (i.succAbove r)⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun r _ => by
          rw [inner_smul_right, b3.inner_eq_zero (i.succAbove_ne r).symm, mul_zero]
      linarith
    · obtain ⟨r₀, rfl⟩ := Fin.exists_succAbove_eq hi
      rw [boxPoint_inner_succAbove b3 j p.2 p.1 r₀,
        b3.inner_eq_zero (j.succAbove_ne r₀), mul_zero, zero_add]
      rw [Finset.sum_eq_single r₀]
      · rw [inner_smul_right, b3.inner_eq_one, mul_one]
      · intro r _ hne
        rw [inner_smul_right,
          b3.inner_eq_zero (fun h => hne (j.succAbove_right_injective h.symm)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ r₀) h
  rw [hfun]
  exact (continuous_snd.smul continuous_const).add
    (sl_cont_finset_sum Finset.univ fun r _ =>
      ((continuous_apply r).comp continuous_fst).smul continuous_const)

private lemma dfc_boxPoint_mem_closedBox3 {L : ℝ} (j : Fin 3) {t : ℝ} {y : Fin 2 → ℝ}
    (ht : t ∈ Set.Icc (-L / 2) (L / 2)) (hy : y ∈ boxCube 2 L) :
    boxPoint b3 j t y ∈ closedBox3 L :=
  dfh_mem_closedBox3_of_coord fun i => by
    rw [← sl_inner_b3 i]
    by_cases hi : i = j
    · subst hi; rw [boxPoint_inner_same b3 i t y]; exact ht
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
      rw [boxPoint_inner_succAbove b3 j t y r]
      have hyr := hy r trivial; exact ⟨hyr.1.le, hyr.2⟩

private def dfcOctSign (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def dfcOctantMap (L : ℝ) (σ : Fin 3 → Bool) (x : R3) : R3 :=
  WithLp.toLp 2 (fun j : Fin 3 => dfcOctSign (σ j) * (x j + L / 2))

private noncomputable def dfcOctantMapInv (L : ℝ) (σ : Fin 3 → Bool) (y : R3) : R3 :=
  WithLp.toLp 2 (fun j : Fin 3 => dfcOctSign (σ j) * y j - L / 2)

private lemma dfcOctantMap_left_inv (L : ℝ) (σ : Fin 3 → Bool) :
    Function.LeftInverse (dfcOctantMapInv L σ) (dfcOctantMap L σ) := fun x => by
  ext j; simp only [dfcOctantMapInv, dfcOctantMap, WithLp.ofLp_toLp]
  cases σ j <;> simp [dfcOctSign]

private lemma dfcOctantMap_right_inv (L : ℝ) (σ : Fin 3 → Bool) :
    Function.RightInverse (dfcOctantMapInv L σ) (dfcOctantMap L σ) := fun y => by
  ext j; simp only [dfcOctantMapInv, dfcOctantMap, WithLp.ofLp_toLp]
  cases σ j <;> simp [dfcOctSign]

private lemma dfcOctantMap_measurePreserving (L : ℝ) (σ : Fin 3 → Bool) :
    MeasurePreserving (dfcOctantMap L σ) volume volume := by
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t j => dfcOctSign (σ j) * (t j + L / 2)
  have hg_mp : MeasurePreserving g volume volume := by
    have h1d : ∀ j : Fin 3, MeasurePreserving (fun s : ℝ => dfcOctSign (σ j) * (s + L / 2))
        volume volume := fun j => by
      have htr : MeasurePreserving (fun s : ℝ => s + L / 2) volume volume :=
        measurePreserving_add_right volume (L / 2)
      cases hσ : σ j
      · have hneg : (fun s : ℝ => dfcOctSign false * (s + L / 2)) =
            (fun s => -s) ∘ (fun s => s + L / 2) := funext fun s => by simp [dfcOctSign]
        rw [hneg]; exact (Measure.measurePreserving_neg volume).comp htr
      · have hid : (fun s : ℝ => dfcOctSign true * (s + L / 2)) = fun s => s + L / 2 :=
          funext fun s => by simp [dfcOctSign]
        rw [hid]; exact htr
    exact volume_preserving_pi h1d
  have hcomp : dfcOctantMap L σ = (WithLp.toLp 2) ∘ g ∘ (WithLp.ofLp (p := 2)) := rfl
  rw [hcomp]
  exact (PiLp.volume_preserving_toLp (Fin 3)).comp
    (hg_mp.comp (PiLp.volume_preserving_ofLp (Fin 3)))

private def dfcOpenBox3 (L : ℝ) : Set R3 :=
  {x : R3 | ∀ j : Fin 3, x j ∈ Set.Ioo (-L / 2) (L / 2)}

private def dfcOpenOctant3 (L : ℝ) (σ : Fin 3 → Bool) : Set R3 :=
  {y : R3 | ∀ j : Fin 3, y j ∈ if σ j then Set.Ioo (0 : ℝ) L else Set.Ioo (-L) 0}

private lemma measurableSet_dfcOpenBox3 (L : ℝ) : MeasurableSet (dfcOpenBox3 L) := by
  have h : dfcOpenBox3 L = ⋂ j : Fin 3, (fun x : R3 => x j) ⁻¹' Set.Ioo (-L / 2) (L / 2) := by
    ext x; simp [dfcOpenBox3]
  rw [h]
  exact MeasurableSet.iInter fun j =>
    measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable

private lemma measurableSet_dfcOpenOctant3 (L : ℝ) (σ : Fin 3 → Bool) :
    MeasurableSet (dfcOpenOctant3 L σ) := by
  have h : dfcOpenOctant3 L σ =
      ⋂ j : Fin 3, (fun y : R3 => y j) ⁻¹'
        (if σ j then Set.Ioo (0 : ℝ) L else Set.Ioo (-L) 0) := by
    ext y; simp [dfcOpenOctant3]
  rw [h]
  exact MeasurableSet.iInter fun j => by
    cases σ j <;> exact measurableSet_Ioo.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable

private lemma dfc_hyperplane_null (c : ℝ) (j : Fin 3) :
    volume {y : R3 | y j = c} = 0 := by
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 3)
  have hpre : e ⁻¹' {y : R3 | y j = c} =
      Set.univ.pi (fun i => if i = j then ({c} : Set ℝ) else Set.univ) := by
    ext t; simp [e]
  have hm : MeasurableSet {y : R3 | y j = c} :=
    (measurableSet_singleton c).preimage (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  rw [← hmp.measure_preimage hm.nullMeasurableSet, hpre, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

private lemma dfcOpenBox3_ae_eq_boxSetND {L : ℝ} (_hL : 0 < L) :
    (dfcOpenBox3 L : Set R3) =ᵐ[volume] boxSetND b3 L := by
  have hsub : dfcOpenBox3 L ⊆ boxSetND b3 L := fun x hx j => by
    rw [sl_inner_b3 j]; exact ⟨(hx j).1, (hx j).2.le⟩
  have hdiff : boxSetND b3 L \ dfcOpenBox3 L ⊆ ⋃ j : Fin 3, {x : R3 | x j = L / 2} := by
    intro x ⟨hbox, hnot⟩
    simp only [dfcOpenBox3, Set.mem_ofPred_eq, not_forall] at hnot
    obtain ⟨j, hj⟩ := hnot
    have hxj := hbox j; rw [sl_inner_b3 j] at hxj
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    simp only [Set.mem_ofPred_eq]
    have hlt : ¬ x j < L / 2 := fun h => hj ⟨hxj.1, h⟩
    linarith [hxj.2]
  exact MeasureTheory.ae_eq_set.mpr
    ⟨by rw [Set.sdiff_eq_empty.mpr hsub]; simp,
     measure_mono_null hdiff (measure_iUnion_null (dfc_hyperplane_null (L / 2)))⟩

private lemma iUnion_dfcOpenOctant3_ae_eq_box2L {L : ℝ} (_hL : 0 < L) :
    (⋃ σ : Fin 3 → Bool, dfcOpenOctant3 L σ) =ᵐ[volume] boxSet b3 (2 * L) := by
  have hsub : (⋃ σ : Fin 3 → Bool, dfcOpenOctant3 L σ) ⊆ boxSet b3 (2 * L) := by
    intro y hy j
    obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hy
    rw [sl_inner_b3 j]
    have h := hσ j
    cases hbj : σ j <;> simp only [hbj, ↓reduceIte, Bool.false_eq_true] at h <;>
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hdiff : boxSet b3 (2 * L) \ (⋃ σ : Fin 3 → Bool, dfcOpenOctant3 L σ) ⊆
      (⋃ j : Fin 3, {y : R3 | y j = 0}) ∪ (⋃ j : Fin 3, {y : R3 | y j = L}) := by
    intro y ⟨hbox, hnot⟩
    by_contra hmem
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hmem
    let σ : Fin 3 → Bool := fun j => decide (0 < y j)
    apply hnot
    refine Set.mem_iUnion.mpr ⟨σ, fun j => ?_⟩
    have hj := hbox j; rw [sl_inner_b3 j] at hj
    have hne0 := hmem.1 j; have hneL := hmem.2 j
    by_cases hpos : 0 < y j
    · simp only [σ, hpos, decide_true, ↓reduceIte]
      exact ⟨hpos, lt_of_le_of_ne (by linarith [hj.2]) hneL⟩
    · simp only [σ, hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith [hj.1], lt_of_le_of_ne (not_lt.mp hpos) hne0⟩
  have hnull : volume ((⋃ j : Fin 3, {y : R3 | y j = 0}) ∪ (⋃ j : Fin 3, {y : R3 | y j = L})) = 0 :=
    measure_union_null (measure_iUnion_null (dfc_hyperplane_null 0))
      (measure_iUnion_null (dfc_hyperplane_null L))
  exact MeasureTheory.ae_eq_set.mpr
    ⟨by rw [Set.sdiff_eq_empty.mpr hsub]; simp, measure_mono_null hdiff hnull⟩


private lemma dfc_mFourier_neg_eq_exp_torusToBox {L : ℝ} (hL : 0 < L) (k : Fin 3 → ℤ)
    (τ : UnitAddTorus (Fin 3)) :
    UnitAddTorus.mFourier (-k) τ =
      ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
        ((torusToBox b3 (2 * L) τ) j : ℂ) / (L : ℂ)) := by
  have heq_τ : ∀ j : Fin 3,
      τ j = (((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j : ℝ) :
        AddCircle (1 : ℝ)) := fun _ => by simp
  have hcoord : ∀ j : Fin 3,
      (torusToBox b3 (2 * L) τ) j =
        2 * L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j :=
          fun j => by
    unfold torusToBox
    have h1 : ⟪b3 j, b3.repr.symm (WithLp.toLp 2 (fun i =>
        2 * L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 i))⟫ =
        2 * L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j := by
      rw [← b3.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    simpa [b3, EuclideanSpace.inner_single_left] using h1
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [heq_τ j, fourier_coe_apply, hcoord j]
  congr 1
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  push_cast; field_simp [hL_ne]


private lemma dfc_setIntegral_iUnion_fintype {ι : Type*} [Fintype ι] {s : ι → Set R3}
    {f : R3 → ℂ} (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) (hf : ∀ i, IntegrableOn f (s i) volume) :
    ∫ y in ⋃ i, s i, f y = ∑ i : ι, ∫ y in s i, f y := by
  classical
  have hsub : (⋃ i : ι, s i) = ⋃ i ∈ (Finset.univ : Finset ι), s i := by simp
  rw [hsub]
  exact MeasureTheory.integral_biUnion_finset Finset.univ (fun i _ => hs i)
    (fun i _ j _ hij => hd hij) (fun i _ => hf i)

private lemma dfc_octant_disjoint (L : ℝ) :
    Pairwise (Function.onFun Disjoint (dfcOpenOctant3 L)) := by
  intro σ₁ σ₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro y h1 h2
  have hex : ∃ j : Fin 3, σ₁ j ≠ σ₂ j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hy1 := h1 j; have hy2 := h2 j
  cases hσ1 : σ₁ j <;> cases hσ2 : σ₂ j <;>
    simp only [hσ1, hσ2, Bool.false_eq_true, ↓reduceIte] at hy1 hy2 hj
  · exact absurd rfl hj
  · linarith [hy1.2, hy2.1]
  · linarith [hy1.1, hy2.2]
  · exact absurd rfl hj

private lemma dfc_octant_preimage (L : ℝ) (σ : Fin 3 → Bool) :
    dfcOctantMap L σ ⁻¹' dfcOpenOctant3 L σ = dfcOpenBox3 L := by
  ext x
  simp only [Set.mem_preimage, dfcOpenOctant3, dfcOpenBox3, Set.mem_ofPred_eq, dfcOctantMap]
  refine forall_congr' fun j => ?_
  cases σ j <;> simp only [dfcOctSign, Bool.false_eq_true, ↓reduceIte,
    Set.mem_Ioo, one_mul, neg_one_mul] <;>
    (constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩)


private noncomputable def mixExt3D (L : ℝ) (useCos : Fin 3 → Bool) (f : R3 → ℝ) (y : R3) : ℂ :=
  (((∏ j : Fin 3, if useCos j then (1 : ℝ) else if 0 ≤ y j then 1 else -1) *
    f (WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)) : ℝ) : ℂ)

private lemma measurable_mixExt3D (L : ℝ) (useCos : Fin 3 → Bool) {f : R3 → ℝ} (hf : Continuous f) :
    Measurable (mixExt3D L useCos f) := by
  unfold mixExt3D
  refine Complex.continuous_ofReal.measurable.comp (Measurable.mul ?_ ?_)
  · refine Finset.measurable_prod Finset.univ fun j _ => ?_
    cases useCos j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Measurable.ite (measurableSet_le measurable_const
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable) measurable_const measurable_const
    · simp only [↓reduceIte]; exact measurable_const
  · refine hf.measurable.comp ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun j => ?_))
    exact ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.abs).sub measurable_const

private lemma mixExt3D_octantMap (L : ℝ) (useCos : Fin 3 → Bool) (f : R3 → ℝ)
    (σ : Fin 3 → Bool) {x : R3} (hx : x ∈ dfcOpenBox3 L) :
    mixExt3D L useCos f (dfcOctantMap L σ x) =
      (((∏ j : Fin 3, if useCos j then (1 : ℝ) else dfcOctSign (σ j)) * f x : ℝ) : ℂ) := by
  unfold mixExt3D
  congr 1; congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    cases useCos j
    · simp only [Bool.false_eq_true, ↓reduceIte, dfcOctantMap, WithLp.ofLp_toLp]
      have hxpos : 0 < x j + L / 2 := by linarith [(hx j).1]
      by_cases hσ : σ j = true
      · have hsign : dfcOctSign (σ j) = 1 := by simp [dfcOctSign, hσ]
        trans (1 : ℝ)
        · exact ite_eq_left_iff.mpr fun h => absurd (by rw [hsign, one_mul]; exact hxpos.le) h
        · exact hsign.symm
      · have hsign : dfcOctSign (σ j) = -1 := by simp [dfcOctSign, hσ]
        trans (-1 : ℝ)
        · exact ite_eq_right_iff.mpr fun h => by rw [hsign, neg_one_mul] at h; linarith
        · exact hsign.symm
    · simp
  · congr 1; ext j
    simp only [dfcOctantMap, WithLp.ofLp_toLp, abs_mul]
    have h1 : |dfcOctSign (σ j)| = 1 := by cases σ j <;> simp [dfcOctSign]
    rw [h1, one_mul, abs_of_pos (by linarith [(hx j).1])]; ring

private lemma norm_mixExt3D_le_bound {L : ℝ} (_hL : 0 < L) (useCos : Fin 3 → Bool)
    {f : R3 → ℝ} (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ boxSetND b3 (2 * L), ‖mixExt3D L useCos f y‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun y hy => ?_⟩
  unfold mixExt3D
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  have hprod1 : (∏ j : Fin 3, |if useCos j then (1 : ℝ) else if 0 ≤ y j then 1 else -1|) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    cases useCos j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> norm_num
    · simp
  rw [hprod1, one_mul]
  have hmem : WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2) ∈ closedBox3 L := by
    refine dfh_mem_closedBox3_of_coord fun j => ?_
    have hyj := hy j; rw [sl_inner_b3 j] at hyj
    have habs : |y j| ≤ L := abs_le.mpr ⟨by linarith [hyj.1], by linarith [hyj.2]⟩
    exact ⟨by linarith [abs_nonneg (y j)], by linarith⟩
  have hfb := hM _ hmem
  rw [Real.norm_eq_abs] at hfb
  exact hfb.trans (le_max_right _ _)

private lemma mixExt_memLp {L : ℝ} (hL : 0 < L) (useCos : Fin 3 → Bool) (f : R3 → ℝ)
    (hf : Continuous f) :
    MeasureTheory.MemLp (fun τ : UnitAddTorus (Fin 3) =>
      mixExt3D L useCos f (torusToBox b3 (2 * L) τ)) 2 torusMeasure3 := by
  obtain ⟨M, _, hM⟩ := norm_mixExt3D_le_bound hL useCos hf
  have hmeas : Measurable (fun τ : UnitAddTorus (Fin 3) =>
      mixExt3D L useCos f (torusToBox b3 (2 * L) τ)) :=
    (measurable_mixExt3D L useCos hf).comp (measurable_torusToBox b3 (2 * L))
  have hmem_box : ∀ τ : UnitAddTorus (Fin 3), torusToBox b3 (2 * L) τ ∈ boxSetND b3 (2 * L) :=
    fun τ => torusToBox_mem_boxSet b3 (by positivity : 0 < 2 * L) τ
  exact MeasureTheory.MemLp.of_bound hmeas.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun τ => hM _ (hmem_box τ))

private noncomputable def mixExtTorusLp {L : ℝ} (hL : 0 < L) (useCos : Fin 3 → Bool)
    (f : R3 → ℝ) (hf : Continuous f) : Lp ℂ 2 torusMeasure3 :=
  (mixExt_memLp hL useCos f hf).toLp _

private def mixSign1D (isCos : Bool) (z : ℤ) : ℂ :=
  if isCos then 1 else if 0 ≤ z then -Complex.I else Complex.I

private lemma mixSign1D_mul_conj (isCos : Bool) (z : ℤ) :
    starRingEnd ℂ (mixSign1D isCos z) * mixSign1D isCos z = 1 := by
  unfold mixSign1D
  cases isCos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp
  · simp

private lemma sum_octant_exp_eq_mixBasis {L : ℝ} (useCos : Fin 3 → Bool)
    (k : Fin 3 → ℤ) (x : R3) :
    ∑ σ : Fin 3 → Bool,
        ((∏ j : Fin 3, if useCos j then (1 : ℝ) else dfcOctSign (σ j) : ℝ) : ℂ) *
        ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
          ((dfcOctSign (σ j) * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ)) =
      (8 : ℂ) * (∏ j : Fin 3, mixSign1D (useCos j) (k j)) *
        ((∏ j : Fin 3, if useCos j
            then Real.cos (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L)
            else Real.sin (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L) : ℝ) : ℂ) := by
  let g : Fin 3 → Bool → ℂ := fun j b =>
    ((if useCos j then (1 : ℝ) else dfcOctSign b : ℝ) : ℂ) *
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
        ((dfcOctSign b * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ))
  have hlhs : (∑ σ : Fin 3 → Bool,
        ((∏ j : Fin 3, if useCos j then (1 : ℝ) else dfcOctSign (σ j) : ℝ) : ℂ) *
        ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
          ((dfcOctSign (σ j) * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ))) =
      ∑ σ : Fin 3 → Bool, ∏ j : Fin 3, g j (σ j) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [hlhs, ← Fintype.prod_sum g]
  have hfac : ∀ j : Fin 3, ∑ b : Bool, g j b =
      (2 : ℂ) * mixSign1D (useCos j) (k j) *
        ((if useCos j
            then Real.cos (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L)
            else Real.sin (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L) : ℝ) : ℂ) := by
    intro j
    rw [Fintype.sum_bool]
    dsimp only [g, dfcOctSign, mixSign1D]
    set θ : ℝ := Real.pi * (k j : ℝ) * (x j + L / 2) / L
    have hθ_c : (θ : ℂ) = (Real.pi : ℂ) * (k j : ℂ) * ((x j + L / 2 : ℝ) : ℂ) / (L : ℂ) := by
      dsimp only [θ]; push_cast; rfl
    have h1 : -(Real.pi : ℂ) * Complex.I * (k j : ℂ) * ((x j + L / 2 : ℝ) : ℂ) / (L : ℂ) =
        -(θ : ℂ) * Complex.I := by rw [hθ_c]; ring
    have h2 : -(Real.pi : ℂ) * Complex.I * (k j : ℂ) * -((x j + L / 2 : ℝ) : ℂ) / (L : ℂ) =
        (θ : ℂ) * Complex.I := by rw [hθ_c]; ring
    cases huc : useCos j
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, Complex.ofReal_one,
        Complex.ofReal_neg]
      rw [h1, h2]
      have hsin_c : Complex.exp (-(θ : ℂ) * Complex.I) +
          -Complex.exp ((θ : ℂ) * Complex.I) =
          (-2 * Complex.I) * (Real.sin θ : ℂ) := by
        rw [Complex.ofReal_sin, Complex.sin]; ring_nf; simp [Complex.I_sq]; ring
      rw [hsin_c]
      by_cases hkz : 0 ≤ k j
      · simp only [hkz, ↓reduceIte]
        have hkr : (k j : ℝ) = ((k j).natAbs : ℝ) := by
          have hz := Int.natAbs_of_nonneg hkz
          exact (congrArg (Int.cast : ℤ → ℝ) hz.symm).trans (Int.cast_natCast _)
        have hθ_eq : θ = Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L := by
          dsimp only [θ]; rw [hkr]
        rw [hθ_eq]; ring
      · simp only [hkz, ↓reduceIte]
        have hkr : (k j : ℝ) = -((k j).natAbs : ℝ) := by
          rcases Int.natAbs_eq (k j) with hpos | hneg
          · have h0 : k j = 0 := by omega
            simp [h0]
          · exact (congrArg (Int.cast : ℤ → ℝ) hneg).trans (by simp)
        have hθ_eq : θ = -(Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L) := by
          dsimp only [θ]; rw [hkr]; ring
        rw [hθ_eq, Real.sin_neg, Complex.ofReal_neg]; ring
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, Complex.ofReal_one,
        Complex.ofReal_neg]
      rw [h1, h2]
      have hcos_abs : Real.cos θ =
          Real.cos (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L) := by
        rcases Int.natAbs_eq (k j) with hpos | hneg
        · have hkr : (k j : ℝ) = ((k j).natAbs : ℝ) :=
            (congrArg (Int.cast : ℤ → ℝ) hpos).trans (Int.cast_natCast _)
          dsimp only [θ]; rw [hkr]
        · have hkr : (k j : ℝ) = -((k j).natAbs : ℝ) :=
            (congrArg (Int.cast : ℤ → ℝ) hneg).trans (by simp)
          dsimp only [θ]; rw [hkr]
          have : Real.pi * -((k j).natAbs : ℝ) * (x j + L / 2) / L =
              -(Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L) := by ring
          rw [this, Real.cos_neg]
      rw [← hcos_abs, Complex.ofReal_cos, Complex.cos]; ring
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.ofReal_prod]
  norm_num

private lemma mFourierCoeff_mixExtTorusLp {L : ℝ} (hL : 0 < L) (useCos : Fin 3 → Bool)
    (f : R3 → ℝ) (hf : Continuous f) (k : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff (mixExtTorusLp hL useCos f hf) k =
      ((1 / L ^ 3 : ℝ) : ℂ) * (∏ j : Fin 3, mixSign1D (useCos j) (k j)) *
        ((∫ x in boxSetND b3 L,
          f x * ∏ j : Fin 3,
            (if useCos j
              then Real.cos (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L)
              else Real.sin (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L)) : ℝ) : ℂ) := by
  have hraw : UnitAddTorus.mFourierCoeff (mixExtTorusLp hL useCos f hf) k =
      ∫ τ, UnitAddTorus.mFourier (-k) τ *
        mixExt3D L useCos f (torusToBox b3 (2 * L) τ) ∂torusMeasure3 := by
    rw [UnitAddTorus.mFourierCoeff]
    refine integral_congr_ae ?_
    filter_upwards [(mixExt_memLp hL useCos f hf).coeFn_toLp] with τ hτ
    rw [mixExtTorusLp, hτ, smul_eq_mul]
  rw [hraw]
  let G : R3 → ℂ := fun y =>
    (∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) * (y j : ℂ) / (L : ℂ))) *
      mixExt3D L useCos f y
  have hG_eq : (fun τ => UnitAddTorus.mFourier (-k) τ *
      mixExt3D L useCos f (torusToBox b3 (2 * L) τ)) = fun τ => G (torusToBox b3 (2 * L) τ) :=
    funext fun τ => by dsimp only [G]; rw [dfc_mFourier_neg_eq_exp_torusToBox hL k τ]
  have hG_meas : Measurable G := by
    refine Measurable.mul ?_ (measurable_mixExt3D L useCos hf)
    refine Finset.measurable_prod Finset.univ fun j _ => ?_
    exact (Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).div_const _)).measurable
  obtain ⟨M, _, hM⟩ := norm_mixExt3D_le_bound hL useCos hf
  have : IsFiniteMeasure (volume.restrict (boxSetND b3 (2 * L))) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_boxSetND b3 (by positivity : 0 < 2 * L)]
        exact ENNReal.ofReal_lt_top⟩
  have hG_int_box : IntegrableOn G (boxSetND b3 (2 * L)) volume :=
    MeasureTheory.Integrable.of_bound hG_meas.aestronglyMeasurable M
      ((ae_restrict_iff' (measurableSet_boxSetND b3 (2 * L))).mpr
        (Filter.Eventually.of_forall fun y hy => by
          dsimp only [G]
          rw [norm_mul, norm_prod]
          have hexp1 : (∏ j : Fin 3, ‖Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
              (y j : ℂ) / (L : ℂ))‖) = 1 := by
            refine Finset.prod_eq_one fun j _ => ?_
            have hre : (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) * (y j : ℂ) / (L : ℂ)).re = 0 := by
              have hrew : -(Real.pi : ℂ) * Complex.I * (k j : ℂ) * (y j : ℂ) / (L : ℂ) =
                  ((-(Real.pi * (k j : ℝ) * y j / L) : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [hrew]; simp
            rw [Complex.norm_exp, hre, Real.exp_zero]
          rw [hexp1, one_mul]; exact hM y hy))
  rw [hG_eq, integral_torusToBox b3 (by positivity : 0 < 2 * L) hG_meas.aestronglyMeasurable]
  rw [← setIntegral_congr_set (iUnion_dfcOpenOctant3_ae_eq_box2L hL)]
  have hG_int : ∀ σ : Fin 3 → Bool, IntegrableOn G (dfcOpenOctant3 L σ) volume := fun σ =>
    hG_int_box.mono_set (fun y hy j => by
      rw [sl_inner_b3 j]
      have h := hy j
      cases hbj : σ j <;> simp only [hbj, ↓reduceIte, Bool.false_eq_true] at h <;>
        exact ⟨by linarith [h.1], by linarith [h.2]⟩)
  rw [dfc_setIntegral_iUnion_fintype (fun σ => measurableSet_dfcOpenOctant3 L σ)
    (dfc_octant_disjoint L) hG_int]
  have hoct_eq : ∀ σ : Fin 3 → Bool, ∫ y in dfcOpenOctant3 L σ, G y =
      ∫ x in dfcOpenBox3 L, (f x : ℂ) *
        (((∏ j : Fin 3, if useCos j then (1 : ℝ) else dfcOctSign (σ j) : ℝ) : ℂ) *
        ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
          ((dfcOctSign (σ j) * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ))) := fun σ => by
    have hmp := dfcOctantMap_measurePreserving L σ
    let eσ : R3 ≃ᵐ R3 :=
      { toFun := dfcOctantMap L σ, invFun := dfcOctantMapInv L σ
        left_inv := dfcOctantMap_left_inv L σ, right_inv := dfcOctantMap_right_inv L σ
        measurable_toFun := hmp.measurable
        measurable_invFun := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
          (measurable_pi_iff.mpr fun j =>
            (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).sub
              measurable_const) }
    have hchg := hmp.setIntegral_preimage_emb eσ.measurableEmbedding G (dfcOpenOctant3 L σ)
    rw [dfc_octant_preimage L σ] at hchg
    rw [← hchg]
    refine setIntegral_congr_fun (measurableSet_dfcOpenBox3 L) fun x hx => ?_
    dsimp only [G]
    rw [mixExt3D_octantMap L useCos f σ hx, Complex.ofReal_mul]
    simp only [dfcOctantMap, WithLp.ofLp_toLp]; ring
  simp_rw [hoct_eq]
  have hterm_int : ∀ σ : Fin 3 → Bool, IntegrableOn
      (fun x : R3 => (f x : ℂ) *
        (((∏ j : Fin 3, if useCos j then (1 : ℝ) else dfcOctSign (σ j) : ℝ) : ℂ) *
        ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
          ((dfcOctSign (σ j) * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ))))
      (dfcOpenBox3 L) volume := fun σ => by
    have hcont : Continuous (fun x : R3 => (f x : ℂ) *
        (((∏ j : Fin 3, if useCos j then (1 : ℝ) else dfcOctSign (σ j) : ℝ) : ℂ) *
        ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
          ((dfcOctSign (σ j) * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ)))) := by
      refine (Complex.continuous_ofReal.comp hf).mul (continuous_const.mul
        (continuous_finsetProd Finset.univ fun j _ => ?_))
      exact Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous).add
            continuous_const)))).div_const _)
    exact (integrableOn_boxSetND_of_continuousC b3 L hcont).mono_set (fun x hx j => by
      rw [sl_inner_b3 j]; exact ⟨(hx j).1, (hx j).2.le⟩)
  rw [← sl_integral_finset_sum Finset.univ (fun σ _ => hterm_int σ)]
  have hsum_fn : (fun x : R3 => ∑ σ : Fin 3 → Bool, (f x : ℂ) *
        (((∏ j : Fin 3, if useCos j then (1 : ℝ) else dfcOctSign (σ j) : ℝ) : ℂ) *
        ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
          ((dfcOctSign (σ j) * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ)))) =
      fun x => ((8 : ℂ) * (∏ j : Fin 3, mixSign1D (useCos j) (k j))) *
        ((f x * ∏ j : Fin 3,
          (if useCos j
            then Real.cos (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L)
            else Real.sin (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L)) : ℝ) : ℂ) :=
    funext fun x => by
      rw [← Finset.mul_sum, sum_octant_exp_eq_mixBasis useCos k x, Complex.ofReal_mul]; ring
  rw [hsum_fn, integral_const_mul, setIntegral_congr_set (dfcOpenBox3_ae_eq_boxSetND hL)]
  have hf_int : IntegrableOn (fun x : R3 => f x * ∏ j : Fin 3,
      (if useCos j
        then Real.cos (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L)
        else Real.sin (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L)))
      (boxSetND b3 L) volume := by
    refine integrableOn_boxSetND_of_continuousR b3 L
      (hf.mul (continuous_finsetProd _ fun j _ => ?_))
    cases useCos j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.add continuous_const)).div_const L)
    · simp only [↓reduceIte]
      exact Real.continuous_cos.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.add continuous_const)).div_const L)
  have hint_c : (∫ x in boxSetND b3 L,
      ((f x * ∏ j : Fin 3,
        (if useCos j
          then Real.cos (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L)
          else Real.sin (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L)) : ℝ) : ℂ)) =
      ((∫ x in boxSetND b3 L,
        f x * ∏ j : Fin 3,
          (if useCos j
            then Real.cos (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L)
            else Real.sin (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L)) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hf_int
  rw [hint_c, Complex.real_smul]
  set Ival : ℂ := ((∫ x in boxSetND b3 L, f x * ∏ j : Fin 3,
    (if useCos j then Real.cos (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L)
     else Real.sin (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L)) : ℝ) : ℂ)
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  push_cast; field_simp [hL_ne]; ring

/-- **Unified 3D Mixed Sine/Cosine Parseval Identity on `Q_L` (ALL 8 Basis Parities):**
For any `useCos : Fin 3 → Bool` and continuous `f, g : R3 → ℝ`,
`∑'_{n : Fin 3 → ℕ} mixBasisCoeff L useCos f n * mixBasisCoeff L useCos g n = ∫_{Q_L} f g`. -/
theorem mixBasis3D_parseval {L : ℝ} (hL : 0 < L) (useCos : Fin 3 → Bool) {f g : R3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun n : Fin 3 → ℕ => mixBasisCoeff L useCos f n * mixBasisCoeff L useCos g n)
      (∫ x in boxSetND b3 L, f x * g x) := by
  have hpars := UnitAddTorus.hasSum_prod_mFourierCoeff
    (mixExtTorusLp hL useCos f hf) (mixExtTorusLp hL useCos g hg)
  have hrhs : ∫ τ, starRingEnd ℂ (mixExtTorusLp hL useCos f hf τ) *
      mixExtTorusLp hL useCos g hg τ ∂torusMeasure3 =
      ((1 / L ^ 3 * ∫ x in boxSetND b3 L, f x * g x : ℝ) : ℂ) := by
    have hcongr : ∫ τ, starRingEnd ℂ (mixExtTorusLp hL useCos f hf τ) *
        mixExtTorusLp hL useCos g hg τ ∂torusMeasure3 =
        ∫ τ, starRingEnd ℂ (mixExt3D L useCos f (torusToBox b3 (2 * L) τ)) *
          mixExt3D L useCos g (torusToBox b3 (2 * L) τ) ∂torusMeasure3 := by
      refine integral_congr_ae ?_
      filter_upwards [(mixExt_memLp hL useCos f hf).coeFn_toLp,
        (mixExt_memLp hL useCos g hg).coeFn_toLp] with τ h1 h2
      rw [mixExtTorusLp, mixExtTorusLp, h1, h2]
    rw [hcongr]
    let H : R3 → ℂ := fun y => starRingEnd ℂ (mixExt3D L useCos f y) * mixExt3D L useCos g y
    have hH_val : ∀ y : R3, H y = ((f (WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)) *
        g (WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)) : ℝ) : ℂ) := fun y => by
      dsimp only [H, mixExt3D]
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      have hsq1 : (∏ j : Fin 3,
          if useCos j then (1 : ℝ) else if 0 ≤ y j then 1 else -1) ^ 2 = 1 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_eq_one fun j _ => ?_
        cases useCos j
        · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
        · simp
      set s : ℝ := ∏ j : Fin 3, if useCos j then (1 : ℝ) else if 0 ≤ y j then 1 else -1
      calc (s * f _) * (s * g _) = s ^ 2 * (f _ * g _) := by ring
        _ = f _ * g _ := by rw [hsq1, one_mul]
    have hH_cont : Continuous H := by
      have heq : H = fun y => ((f (WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)) *
          g (WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)) : ℝ) : ℂ) := funext hH_val
      rw [heq]
      have hfold : Continuous (fun y : R3 => WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
          (continuous_pi fun j =>
            ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.abs).sub continuous_const)
      exact Complex.continuous_ofReal.comp ((hf.comp hfold).mul (hg.comp hfold))
    rw [integral_torusToBox b3 (by positivity : 0 < 2 * L) hH_cont.aestronglyMeasurable]
    rw [← setIntegral_congr_set (iUnion_dfcOpenOctant3_ae_eq_box2L hL)]
    have hH_int : ∀ σ : Fin 3 → Bool, IntegrableOn H (dfcOpenOctant3 L σ) volume := fun σ =>
      (integrableOn_boxSetND_of_continuousC b3 (2 * L) hH_cont).mono_set (fun y hy j => by
        rw [sl_inner_b3 j]
        have h := hy j
        cases hbj : σ j <;> simp only [hbj, ↓reduceIte, Bool.false_eq_true] at h <;>
          exact ⟨by linarith [h.1], by linarith [h.2]⟩)
    rw [dfc_setIntegral_iUnion_fintype (fun σ => measurableSet_dfcOpenOctant3 L σ)
      (dfc_octant_disjoint L) hH_int]
    have hoct : ∀ σ : Fin 3 → Bool, ∫ y in dfcOpenOctant3 L σ, H y =
        ((∫ x in boxSetND b3 L, f x * g x : ℝ) : ℂ) := fun σ => by
      have hmp := dfcOctantMap_measurePreserving L σ
      let eσ : R3 ≃ᵐ R3 :=
        { toFun := dfcOctantMap L σ, invFun := dfcOctantMapInv L σ
          left_inv := dfcOctantMap_left_inv L σ, right_inv := dfcOctantMap_right_inv L σ
          measurable_toFun := hmp.measurable
          measurable_invFun := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
            (measurable_pi_iff.mpr fun j =>
              (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).sub
                measurable_const) }
      have hchg := hmp.setIntegral_preimage_emb eσ.measurableEmbedding H (dfcOpenOctant3 L σ)
      rw [dfc_octant_preimage L σ] at hchg
      rw [← hchg]
      have hcongr2 : ∫ x in dfcOpenBox3 L, H (dfcOctantMap L σ x) =
          ∫ x in dfcOpenBox3 L, ((f x * g x : ℝ) : ℂ) := by
        refine setIntegral_congr_fun (measurableSet_dfcOpenBox3 L) fun x hx => ?_
        rw [hH_val]
        have habs : WithLp.toLp 2 (fun j : Fin 3 => |(dfcOctantMap L σ x) j| - L / 2) = x := by
          ext j; simp only [dfcOctantMap, WithLp.ofLp_toLp, abs_mul]
          have h1 : |dfcOctSign (σ j)| = 1 := by cases σ j <;> simp [dfcOctSign]
          rw [h1, one_mul, abs_of_pos (by linarith [(hx j).1])]; ring
        rw [habs]
      rw [hcongr2, setIntegral_congr_set (dfcOpenBox3_ae_eq_boxSetND hL)]
      exact integral_ofReal
    simp_rw [hoct, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card (Fin 3 → Bool) = 8 := by decide
    rw [hcard, nsmul_eq_mul, Complex.real_smul]
    have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    push_cast; field_simp [hL_ne]; ring
  change HasSum _ (∫ τ, starRingEnd ℂ (mixExtTorusLp hL useCos f hf τ) *
    mixExtTorusLp hL useCos g hg τ ∂torusMeasure3) at hpars
  rw [hrhs] at hpars
  let rawM : (R3 → ℝ) → (Fin 3 → ℕ) → ℝ := fun h m =>
    ∫ x in boxSetND b3 L, h x * ∏ j : Fin 3,
      (if useCos j then Real.cos (Real.pi * (m j : ℝ) * (x j + L / 2) / L)
       else Real.sin (Real.pi * (m j : ℝ) * (x j + L / 2) / L))
  have hterm_re : HasSum
      (fun k : Fin 3 → ℤ => (1 / L ^ 6) * rawM f (fun j => (k j).natAbs) *
        rawM g (fun j => (k j).natAbs))
      ((1 / L ^ 3) * ∫ x in boxSetND b3 L, f x * g x) := by
    have h1 := Complex.reCLM.hasSum hpars
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at h1
    refine h1.congr_fun fun k => ?_
    rw [mFourierCoeff_mixExtTorusLp hL useCos f hf k, mFourierCoeff_mixExtTorusLp hL useCos g hg k]
    have hsign_prod : starRingEnd ℂ (∏ j : Fin 3, mixSign1D (useCos j) (k j)) *
        (∏ j : Fin 3, mixSign1D (useCos j) (k j)) = 1 := by
      rw [map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => mixSign1D_mul_conj (useCos j) (k j)
    rw [RingHom.map_mul, RingHom.map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    have hrew : ((1 / L ^ 3 : ℝ) : ℂ) * starRingEnd ℂ (∏ j : Fin 3, mixSign1D (useCos j) (k j)) *
          ((rawM f (fun j => (k j).natAbs) : ℝ) : ℂ) *
        (((1 / L ^ 3 : ℝ) : ℂ) * (∏ j : Fin 3, mixSign1D (useCos j) (k j)) *
          ((rawM g (fun j => (k j).natAbs) : ℝ) : ℂ)) =
        (starRingEnd ℂ (∏ j : Fin 3, mixSign1D (useCos j) (k j)) *
          (∏ j : Fin 3, mixSign1D (useCos j) (k j))) *
        (((1 / L ^ 6) * rawM f (fun j => (k j).natAbs) *
          rawM g (fun j => (k j).natAbs) : ℝ) : ℂ) := by
      push_cast; ring
    change _ = ((((1 / L ^ 3 : ℝ) : ℂ) * starRingEnd ℂ (∏ j : Fin 3, mixSign1D (useCos j) (k j)) *
          ((rawM f (fun j => (k j).natAbs) : ℝ) : ℂ) *
        (((1 / L ^ 3 : ℝ) : ℂ) * (∏ j : Fin 3, mixSign1D (useCos j) (k j)) *
          ((rawM g (fun j => (k j).natAbs) : ℝ) : ℂ)))).re
    rw [hrew, hsign_prod, one_mul, Complex.ofReal_re]
  let abs3 : (Fin 3 → ℤ) → (Fin 3 → ℕ) := fun k j => (k j).natAbs
  let fiber : (Fin 3 → ℕ) → Finset (Fin 3 → ℤ) := fun m =>
    Fintype.piFinset fun j => ({(m j : ℤ), -(m j : ℤ)} : Finset ℤ)
  have hmem_fiber : ∀ (m : Fin 3 → ℕ) (k : Fin 3 → ℤ), k ∈ fiber m ↔ abs3 k = m := fun m k => by
    simp only [fiber, abs3, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h; ext j; rcases h j with hj | hj <;> rw [hj] <;> simp
    · intro h j
      have hj : (k j).natAbs = m j := congrFun h j
      rcases Int.natAbs_eq (k j) with hpos | hneg
      · left; rw [hpos, hj]
      · right; rw [hneg, hj]
  have hcard_fiber : ∀ m : Fin 3 → ℕ,
      ((fiber m).card : ℝ) = neuWeight (m 0) * neuWeight (m 1) * neuWeight (m 2) := fun m => by
    have h1 : (fiber m).card = ∏ j : Fin 3, (({(m j : ℤ), -(m j : ℤ)} : Finset ℤ).card) := by
      simp [fiber, Fintype.card_piFinset]
    rw [h1, Fin.prod_univ_three]
    have hc : ∀ r : ℕ, (({(r : ℤ), -(r : ℤ)} : Finset ℤ).card : ℝ) = neuWeight r := fun r => by
      unfold neuWeight
      by_cases hr : r = 0
      · subst hr; simp
      · have hne : (r : ℤ) ≠ -(r : ℤ) := by omega
        simp [hr, Finset.card_pair hne]
    push_cast; rw [hc, hc, hc]
  let eFib : (Σ m : Fin 3 → ℕ, (fiber m)) ≃ (Fin 3 → ℤ) :=
    { toFun := fun p => p.2.1
      invFun := fun k => ⟨abs3 k, ⟨k, (hmem_fiber (abs3 k) k).mpr rfl⟩⟩
      left_inv := fun ⟨m, ⟨k, hk⟩⟩ => by
        have heq : abs3 k = m := (hmem_fiber m k).mp hk; subst heq; rfl
      right_inv := fun _ => rfl }
  have hsigma_hs : HasSum
      (fun p : Σ m : Fin 3 → ℕ, (fiber m) => (1 / L ^ 6) * rawM f p.1 * rawM g p.1)
      ((1 / L ^ 3) * ∫ x in boxSetND b3 L, f x * g x) := by
    have h1 := (eFib.hasSum_iff).mpr hterm_re
    refine h1.congr_fun fun ⟨m, ⟨k, hk⟩⟩ => ?_
    have heq : abs3 k = m := (hmem_fiber m k).mp hk
    simp only [Function.comp_apply, eFib, Equiv.coe_fn_mk]
    change _ = (1 / L ^ 6) * rawM f (abs3 k) * rawM g (abs3 k)
    rw [heq]
  have hgroup : HasSum (fun m : Fin 3 → ℕ =>
        neuWeight (m 0) * neuWeight (m 1) * neuWeight (m 2) *
          ((1 / L ^ 6) * rawM f m * rawM g m))
      ((1 / L ^ 3) * ∫ x in boxSetND b3 L, f x * g x) :=
    hsigma_hs.sigma fun m => by
      have hhs := hasSum_fintype (f := fun _k : (fiber m) => (1 / L ^ 6) * rawM f m * rawM g m)
      simpa [Finset.sum_const, nsmul_eq_mul, hcard_fiber m] using hhs
  let shiftIdx : (Fin 3 → ℕ) → (Fin 3 → ℕ) := fun n j => if useCos j then n j else n j + 1
  have hshift_inj : Function.Injective shiftIdx := fun n₁ n₂ h => by
    ext j
    have hj := congrFun h j
    dsimp only [shiftIdx] at hj
    cases huc : useCos j <;> simp only [huc, ↓reduceIte, Bool.false_eq_true] at hj
    · omega
    · exact hj
  have hzero_out : ∀ m : Fin 3 → ℕ, m ∉ Set.range shiftIdx →
      neuWeight (m 0) * neuWeight (m 1) * neuWeight (m 2) *
        ((1 / L ^ 6) * rawM f m * rawM g m) = 0 := fun m hm => by
    have hex : ∃ j : Fin 3, useCos j = false ∧ m j = 0 := by
      by_contra hall; push Not at hall
      refine hm ⟨fun j => if useCos j then m j else m j - 1, ?_⟩
      ext j; dsimp only [shiftIdx]
      cases huc : useCos j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have := hall j huc; omega
      · simp
    obtain ⟨j₀, hj_f, hj_0⟩ := hex
    have hraw0 : rawM f m = 0 := by
      dsimp only [rawM]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
      have hp0 : (∏ j : Fin 3,
          (if useCos j then Real.cos (Real.pi * (m j : ℝ) * (x j + L / 2) / L)
           else Real.sin (Real.pi * (m j : ℝ) * (x j + L / 2) / L))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj_f, hj_0])
      rw [hp0, mul_zero]
    rw [hraw0]; ring
  have hshifted : HasSum (fun n : Fin 3 → ℕ =>
        neuWeight (shiftIdx n 0) * neuWeight (shiftIdx n 1) * neuWeight (shiftIdx n 2) *
          ((1 / L ^ 6) * rawM f (shiftIdx n) * rawM g (shiftIdx n)))
      ((1 / L ^ 3) * ∫ x in boxSetND b3 L, f x * g x) :=
    (hshift_inj.hasSum_iff hzero_out).mpr hgroup
  have hmatch : ∀ n : Fin 3 → ℕ,
      neuWeight (shiftIdx n 0) * neuWeight (shiftIdx n 1) * neuWeight (shiftIdx n 2) *
          ((1 / L ^ 6) * rawM f (shiftIdx n) * rawM g (shiftIdx n)) =
        (1 / L ^ 3) * (mixBasisCoeff L useCos f n * mixBasisCoeff L useCos g n) := fun n => by
    have hcoeff : ∀ h : R3 → ℝ, mixBasisCoeff L useCos h n =
        Real.sqrt (neuWeight (shiftIdx n 0) / L) * Real.sqrt (neuWeight (shiftIdx n 1) / L) *
          Real.sqrt (neuWeight (shiftIdx n 2) / L) * rawM h (shiftIdx n) := fun h => by
      unfold mixBasisCoeff mixBasis3D
      dsimp only [rawM]
      rw [← integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have h1d : ∀ j : Fin 3, mixBasis1D L (useCos j) (n j) (x j) =
          Real.sqrt (neuWeight (shiftIdx n j) / L) *
            (if useCos j then Real.cos (Real.pi * (shiftIdx n j : ℝ) * (x j + L / 2) / L)
             else Real.sin (Real.pi * (shiftIdx n j : ℝ) * (x j + L / 2) / L)) := fun j => by
        unfold mixBasis1D; dsimp only [shiftIdx]
        cases huc : useCos j
        · simp only [Bool.false_eq_true, ↓reduceIte, dirSine1D, neuWeight, Nat.succ_ne_zero]
          push_cast; rfl
        · simp only [↓reduceIte, neuCos1D]
      dsimp only; rw [Fin.prod_univ_three, Fin.prod_univ_three, h1d 0, h1d 1, h1d 2]; ring
    rw [hcoeff f, hcoeff g]
    have hsq : ∀ r : ℕ, Real.sqrt (neuWeight r / L) * Real.sqrt (neuWeight r / L) =
        neuWeight r / L := fun r => Real.mul_self_sqrt (div_nonneg (neuWeight_pos r).le hL.le)
    have hL_ne : L ≠ 0 := hL.ne'
    calc neuWeight (shiftIdx n 0) * neuWeight (shiftIdx n 1) * neuWeight (shiftIdx n 2) *
          ((1 / L ^ 6) * rawM f (shiftIdx n) * rawM g (shiftIdx n))
        = (1 / L ^ 3) * ((neuWeight (shiftIdx n 0) / L) * (neuWeight (shiftIdx n 1) / L) *
            (neuWeight (shiftIdx n 2) / L) * rawM f (shiftIdx n) * rawM g (shiftIdx n)) := by
          field_simp [hL_ne]
      _ = (1 / L ^ 3) * ((Real.sqrt (neuWeight (shiftIdx n 0) / L) *
            Real.sqrt (neuWeight (shiftIdx n 0) / L)) *
            (Real.sqrt (neuWeight (shiftIdx n 1) / L) *
              Real.sqrt (neuWeight (shiftIdx n 1) / L)) *
            (Real.sqrt (neuWeight (shiftIdx n 2) / L) *
              Real.sqrt (neuWeight (shiftIdx n 2) / L)) *
            rawM f (shiftIdx n) * rawM g (shiftIdx n)) := by rw [hsq, hsq, hsq]
      _ = _ := by ring
  have hsh2 : HasSum (fun n : Fin 3 → ℕ =>
      (1 / L ^ 3) * (mixBasisCoeff L useCos f n * mixBasisCoeff L useCos g n))
      ((1 / L ^ 3) * ∫ x in boxSetND b3 L, f x * g x) :=
    hshifted.congr_fun fun n => (hmatch n).symm
  have hfinal := hsh2.mul_left (L ^ 3)
  have hL3_ne : L ^ 3 ≠ 0 := pow_ne_zero 3 hL.ne'
  have hL3_mul : ∀ t : ℝ, L ^ 3 * ((1 / L ^ 3) * t) = t := fun t => by field_simp [hL3_ne]
  simpa only [hL3_mul] using hfinal

/-- Continuous function with all `mixBasisCoeff L useCos W n = 0` vanishes on `closedBox3 L`. -/
lemma mixBasis3D_eq_zero_of_all_coeff_zero {L : ℝ} (hL : 0 < L) (useCos : Fin 3 → Bool)
    {W : R3 → ℝ} (hW : Continuous W)
    (hcoeff : ∀ n : Fin 3 → ℕ, mixBasisCoeff L useCos W n = 0) :
    ∀ x ∈ closedBox3 L, W x = 0 := by
  have hpars := mixBasis3D_parseval hL useCos hW hW
  have hzero : (fun n : Fin 3 → ℕ => mixBasisCoeff L useCos W n * mixBasisCoeff L useCos W n) =
      fun _ => 0 := funext fun n => by rw [hcoeff n, mul_zero]
  rw [hzero] at hpars
  have hsq_zero : ∫ x in boxSetND b3 L, W x ^ 2 = 0 := by
    have h1 := hpars.unique hasSum_zero
    simpa [sq] using h1
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (integrableOn_boxSetND_of_continuousR b3 L (hW.pow 2))).mp hsq_zero
  have hae0 : ∀ᵐ x ∂volume.restrict (boxSetND b3 L), W x = 0 :=
    hae.mono fun x hx => sq_eq_zero_iff.mp hx
  refine eq_zero_on_closedBox3_of_boxFourier_eq_zero hL hW fun ξ => ?_
  exact MeasureTheory.integral_eq_zero_of_ae (hae0.mono fun x hx => by simp [hx])

/-- Integration by parts of `mixBasisCoeff L useCos φ n` in coordinate `j : Fin 3` for `φ ∈ C¹`
vanishing on `∂Q_L`, flipping bit `j` of `useCos`. -/
lemma abs_mul_mixBasisCoeff_eq_dirDeriv {L : ℝ} (hL : 0 < L) (useCos : Fin 3 → Bool)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ)
    (n : Fin 3 → ℕ) (j : Fin 3) (hpos : useCos j = true → 1 ≤ n j) :
    |(Real.pi * (if useCos j then (n j : ℝ) else (n j : ℝ) + 1) / L) *
        mixBasisCoeff L useCos φ n| =
      |mixBasisCoeff L (Function.update useCos j (!useCos j)) (dirDerivR b3 j φ)
        (Function.update n j (if useCos j then n j - 1 else n j + 1))| := by
  set freq : ℝ := Real.pi * (if useCos j then (n j : ℝ) else (n j : ℝ) + 1) / L
  set n' : Fin 3 → ℕ := Function.update n j (if useCos j then n j - 1 else n j + 1)
  set uc' : Fin 3 → Bool := Function.update useCos j (!useCos j)
  have h1d : ∀ (ψ ψ' : ℝ → ℝ),
      (∀ t ∈ Set.uIcc (-L / 2) (L / 2), HasDerivAt ψ (ψ' t) t) →
      Continuous ψ' → ψ (-L / 2) = 0 → ψ (L / 2) = 0 →
      freq * ∫ t in (-L / 2)..(L / 2), ψ t * mixBasis1D L (useCos j) (n j) t =
        (if useCos j then (-1 : ℝ) else 1) *
          ∫ t in (-L / 2)..(L / 2), ψ' t * mixBasis1D L (uc' j) (n' j) t := by
    intro ψ ψ' hder hψ'_c hlo hhi
    have hψ_c : ContinuousOn ψ (Set.uIcc (-L / 2) (L / 2)) := fun t ht =>
      (hder t ht).continuousAt.continuousWithinAt
    have hucj : uc' j = !useCos j := Function.update_self j (!useCos j) useCos
    have hnj' : n' j = if useCos j then n j - 1 else n j + 1 := Function.update_self j _ n
    rw [hucj, hnj']
    cases huc : useCos j
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, one_mul]
      have hfreq : freq = Real.pi * ((n j : ℝ) + 1) / L := by dsimp only [freq]; simp [huc]
      have hsin_eq : ∀ t : ℝ, mixBasis1D L false (n j) t =
          Real.sqrt (2 / L) * Real.sin (freq * (t + L / 2)) := fun t => by
        simp only [mixBasis1D, Bool.false_eq_true, ↓reduceIte, dirSine1D, hfreq]; ring_nf
      have hcos_eq : ∀ t : ℝ, mixBasis1D L true (n j + 1) t =
          Real.sqrt (2 / L) * Real.cos (freq * (t + L / 2)) := fun t => by
        simp only [mixBasis1D, ↓reduceIte, neuCos1D, neuWeight, Nat.succ_ne_zero, hfreq]
        push_cast; ring_nf
      have hprod_der : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
          HasDerivAt (fun s => ψ s * mixBasis1D L true (n j + 1) s)
            (ψ' t * mixBasis1D L true (n j + 1) t - freq * (ψ t * mixBasis1D L false (n j) t)) t :=
        fun t ht => by
          have hd2 : HasDerivAt (mixBasis1D L true (n j + 1))
              (-freq * mixBasis1D L false (n j) t) t := by
            have hfun : mixBasis1D L true (n j + 1) =
                fun s => Real.sqrt (2 / L) * Real.cos (freq * (s + L / 2)) := funext hcos_eq
            rw [hfun]
            have ha : HasDerivAt (fun s => freq * (s + L / 2)) freq t := by
              simpa using (hasDerivAt_id t |>.add_const (L / 2)).const_mul freq
            exact ((ha.cos).const_mul (Real.sqrt (2 / L))).congr_deriv (by rw [hsin_eq]; ring)
          convert (hder t ht).mul hd2 using 1; ring
      have hiA : IntervalIntegrable (fun t => ψ' t * mixBasis1D L true (n j + 1) t)
          volume (-L / 2) (L / 2) :=
        (hψ'_c.mul (mixBasis1D_contDiff L true (n j + 1)).continuous).intervalIntegrable _ _
      have hiB : IntervalIntegrable (fun t => freq * (ψ t * mixBasis1D L false (n j) t))
          volume (-L / 2) (L / 2) :=
        (continuousOn_const.mul
          (hψ_c.mul (mixBasis1D_contDiff L false (n j)).continuous.continuousOn))
          |>.intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_der (hiA.sub hiB)
      rw [hhi, hlo, zero_mul, zero_mul, sub_zero,
        intervalIntegral.integral_sub hiA hiB, intervalIntegral.integral_const_mul] at hftc
      linarith
    · simp only [↓reduceIte, Bool.not_true, neg_one_mul]
      have hnj1 : 1 ≤ n j := hpos huc
      have hne0 : n j ≠ 0 := by omega
      have hfreq : freq = Real.pi * (n j : ℝ) / L := by dsimp only [freq]; simp [huc]
      have hsin_eq : ∀ t : ℝ, mixBasis1D L false (n j - 1) t =
          Real.sqrt (2 / L) * Real.sin (freq * (t + L / 2)) := fun t => by
        simp only [mixBasis1D, Bool.false_eq_true, ↓reduceIte, dirSine1D, hfreq]
        have hcast : ((n j - 1 : ℕ) : ℝ) + 1 = (n j : ℝ) := by
          rw [Nat.cast_sub hnj1]; push_cast; ring
        rw [hcast]; ring_nf
      have hcos_eq : ∀ t : ℝ, mixBasis1D L true (n j) t =
          Real.sqrt (2 / L) * Real.cos (freq * (t + L / 2)) := fun t => by
        simp only [mixBasis1D, ↓reduceIte, neuCos1D, neuWeight, hne0, hfreq]; ring_nf
      have hprod_der : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
          HasDerivAt (fun s => ψ s * mixBasis1D L false (n j - 1) s)
            (ψ' t * mixBasis1D L false (n j - 1) t + freq * (ψ t * mixBasis1D L true (n j) t)) t :=
        fun t ht => by
          have hd2 : HasDerivAt (mixBasis1D L false (n j - 1))
              (freq * mixBasis1D L true (n j) t) t := by
            have hfun : mixBasis1D L false (n j - 1) =
                fun s => Real.sqrt (2 / L) * Real.sin (freq * (s + L / 2)) := funext hsin_eq
            rw [hfun]
            have ha : HasDerivAt (fun s => freq * (s + L / 2)) freq t := by
              simpa using (hasDerivAt_id t |>.add_const (L / 2)).const_mul freq
            exact ((ha.sin).const_mul (Real.sqrt (2 / L))).congr_deriv (by rw [hcos_eq]; ring)
          convert (hder t ht).mul hd2 using 1; ring
      have hiA : IntervalIntegrable (fun t => ψ' t * mixBasis1D L false (n j - 1) t)
          volume (-L / 2) (L / 2) :=
        (hψ'_c.mul (mixBasis1D_contDiff L false (n j - 1)).continuous).intervalIntegrable _ _
      have hiB : IntervalIntegrable (fun t => freq * (ψ t * mixBasis1D L true (n j) t))
          volume (-L / 2) (L / 2) :=
        (continuousOn_const.mul
          (hψ_c.mul (mixBasis1D_contDiff L true (n j)).continuous.continuousOn))
          |>.intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_der (hiA.add hiB)
      rw [hhi, hlo, zero_mul, zero_mul, sub_zero,
        intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const_mul] at hftc
      linarith
  have hdφ_c : Continuous (dirDerivR b3 j φ) :=
    (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp (hφ.continuous_fderiv (by norm_num))
  have hL_c : Continuous (fun x : R3 => φ x * mixBasis3D L useCos n x) :=
    hφ.continuous.mul (mixBasis3D_contDiff L useCos n).continuous
  have hR_c : Continuous (fun x : R3 => dirDerivR b3 j φ x * mixBasis3D L uc' n' x) :=
    hdφ_c.mul (mixBasis3D_contDiff L uc' n').continuous
  have heq : freq * mixBasisCoeff L useCos φ n =
      (if useCos j then (-1 : ℝ) else 1) * mixBasisCoeff L uc' (dirDerivR b3 j φ) n' := by
    unfold mixBasisCoeff
    rw [dfc_integral_boxSetND_eq_iterated_real hL j hL_c,
      dfc_integral_boxSetND_eq_iterated_real hL j hR_c,
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y hy => ?_
    have hcoord_j : ∀ t : ℝ, boxPoint b3 j t y j = t := fun t => by
      rw [← sl_inner_b3 j, boxPoint_inner_same b3 j t y]
    have hcoord_ne : ∀ (i : Fin 3) (t : ℝ), i ≠ j →
        boxPoint b3 j t y i = boxPoint b3 j 0 y i := fun i t hij => by
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
      rw [← sl_inner_b3, ← sl_inner_b3, boxPoint_inner_succAbove b3 j t y k,
        boxPoint_inner_succAbove b3 j 0 y k]
    let c_y : ℝ := ∏ i ∈ Finset.univ.erase j, mixBasis1D L (useCos i) (n i) (boxPoint b3 j 0 y i)
    have hsplitL : ∀ t : ℝ, φ (boxPoint b3 j t y) * mixBasis3D L useCos n (boxPoint b3 j t y) =
        c_y * (φ (boxPoint b3 j t y) * mixBasis1D L (useCos j) (n j) t) := fun t => by
      unfold mixBasis3D
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hcoord_j t]
      have hprod_eq : (∏ i ∈ Finset.univ.erase j,
            mixBasis1D L (useCos i) (n i) (boxPoint b3 j t y i)) = c_y :=
        Finset.prod_congr rfl fun i hi => by
          rw [hcoord_ne i t (Finset.ne_of_mem_erase hi)]
      rw [hprod_eq]; ring
    have hsplitR : ∀ t : ℝ, dirDerivR b3 j φ (boxPoint b3 j t y) *
          mixBasis3D L uc' n' (boxPoint b3 j t y) =
        c_y * (dirDerivR b3 j φ (boxPoint b3 j t y) * mixBasis1D L (uc' j) (n' j) t) := fun t => by
      unfold mixBasis3D
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hcoord_j t]
      have hprod_eq : (∏ i ∈ Finset.univ.erase j,
            mixBasis1D L (uc' i) (n' i) (boxPoint b3 j t y i)) = c_y :=
        Finset.prod_congr rfl fun i hi => by
          have hij := Finset.ne_of_mem_erase hi
          dsimp only [uc', n']
          rw [Function.update_of_ne hij, Function.update_of_ne hij, hcoord_ne i t hij]
      rw [hprod_eq]; ring
    simp_rw [hsplitL, hsplitR, intervalIntegral.integral_const_mul]
    have hder : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun s => φ (boxPoint b3 j s y)) (dirDerivR b3 j φ (boxPoint b3 j t y)) t :=
      fun t _ => by
        have hbp : HasDerivAt (fun s => boxPoint b3 j s y) (b3 j) t := by
          have heq : (fun s : ℝ => boxPoint b3 j s y) = fun s => boxPoint b3 j 0 y + s • b3 j :=
            funext fun s => boxPoint_eq_add_smul b3 j s y
          rw [heq]; simpa using ((hasDerivAt_id t).smul_const (b3 j)).const_add (boxPoint b3 j 0 y)
        exact ((hφ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hbp)
    have hψ'_c : Continuous (fun t => dirDerivR b3 j φ (boxPoint b3 j t y)) :=
      hdφ_c.comp (dfc_continuous_boxPoint_coord j y)
    have hlo : φ (boxPoint b3 j (-L / 2) y) = 0 := (hφ_bdry j y hy).2
    have hhi : φ (boxPoint b3 j (L / 2) y) = 0 := (hφ_bdry j y hy).1
    have h1 := h1d _ _ hder hψ'_c hlo hhi
    calc freq * (c_y * ∫ t in (-L / 2)..(L / 2),
            φ (boxPoint b3 j t y) * mixBasis1D L (useCos j) (n j) t)
        = c_y * (freq * ∫ t in (-L / 2)..(L / 2),
            φ (boxPoint b3 j t y) * mixBasis1D L (useCos j) (n j) t) := by ring
      _ = c_y * ((if useCos j then (-1 : ℝ) else 1) * ∫ t in (-L / 2)..(L / 2),
            dirDerivR b3 j φ (boxPoint b3 j t y) * mixBasis1D L (uc' j) (n' j) t) := by rw [h1]
      _ = _ := by ring
  rw [heq, abs_mul]
  have h1 : |if useCos j then (-1 : ℝ) else 1| = 1 := by cases useCos j <;> norm_num
  rw [h1, one_mul]

/-- `H¹(Q_L)` spectral Bessel bound for ANY mixed basis `useCos : Fin 3 → Bool`. -/
lemma summable_and_tsum_one_add_mixBasisEig3D_mul_sq_le {L : ℝ} (hL : 0 < L)
    (useCos : Fin 3 → Bool) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    Summable (fun n : Fin 3 → ℕ => (1 + mixBasisEig3D L useCos n) *
        mixBasisCoeff L useCos φ n ^ 2) ∧
    (∑' n : Fin 3 → ℕ, (1 + mixBasisEig3D L useCos n) * mixBasisCoeff L useCos φ n ^ 2) ≤
      ‖embH1 L hL φ hφ‖ ^ 2 := by
  have hfin : ∀ S : Finset (Fin 3 → ℕ),
      ∑ n ∈ S, (1 + mixBasisEig3D L useCos n) * mixBasisCoeff L useCos φ n ^ 2 ≤
        ‖embH1 L hL φ hφ‖ ^ 2 := by
    intro S
    rw [norm_embH1_sq_eq hL hφ]
    have h0 : ∑ n ∈ S, mixBasisCoeff L useCos φ n ^ 2 ≤ ∫ x in boxSetND b3 L, φ x ^ 2 := by
      have hp := mixBasis3D_parseval hL useCos hφ.continuous hφ.continuous
      have hsq : (fun n : Fin 3 → ℕ => mixBasisCoeff L useCos φ n ^ 2) =
          fun n => mixBasisCoeff L useCos φ n * mixBasisCoeff L useCos φ n :=
        funext fun n => sq _
      rw [hsq]
      exact (hp.summable.sum_le_tsum S fun n _ => mul_self_nonneg _).trans_eq
        (hp.tsum_eq.trans (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x =>
          (sq (φ x)).symm)))
    have hj : ∀ j : Fin 3,
        ∑ n ∈ S, (Real.pi * (if useCos j then (n j : ℝ) else (n j : ℝ) + 1) / L) ^ 2 *
            mixBasisCoeff L useCos φ n ^ 2 ≤
          ∫ x in boxSetND b3 L, dirDerivR b3 j φ x ^ 2 := by
      intro j
      set uc' : Fin 3 → Bool := Function.update useCos j (!useCos j)
      set S_pos : Finset (Fin 3 → ℕ) := S.filter (fun n => useCos j = false ∨ 1 ≤ n j)
      have hfilt : ∑ n ∈ S,
            (Real.pi * (if useCos j then (n j : ℝ) else (n j : ℝ) + 1) / L) ^ 2 *
              mixBasisCoeff L useCos φ n ^ 2 =
          ∑ n ∈ S_pos,
            (Real.pi * (if useCos j then (n j : ℝ) else (n j : ℝ) + 1) / L) ^ 2 *
              mixBasisCoeff L useCos φ n ^ 2 := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ S) fun n hn hnot => ?_
        simp only [S_pos, Finset.mem_filter, hn, true_and, not_or] at hnot
        have huc : useCos j = true := by cases h : useCos j <;> simp_all
        have hn0 : n j = 0 := by omega
        simp [huc, hn0]
      rw [hfilt]
      let fwd : (Fin 3 → ℕ) → (Fin 3 → ℕ) :=
        fun n => Function.update n j (if useCos j then n j - 1 else n j + 1)
      have hterm : ∀ n ∈ S_pos,
          (Real.pi * (if useCos j then (n j : ℝ) else (n j : ℝ) + 1) / L) ^ 2 *
              mixBasisCoeff L useCos φ n ^ 2 =
            mixBasisCoeff L uc' (dirDerivR b3 j φ) (fwd n) ^ 2 := fun n hn => by
        simp only [S_pos, Finset.mem_filter] at hn
        have hpos : useCos j = true → 1 ≤ n j := fun ht => by
          rcases hn.2 with hf | h1
          · exact absurd (hf.symm.trans ht) (by decide)
          · exact h1
        have habs := abs_mul_mixBasisCoeff_eq_dirDeriv hL useCos hφ hφ_bdry n j hpos
        have hsq := congrArg (fun r : ℝ => r ^ 2) habs
        simpa only [sq_abs, mul_pow] using hsq
      rw [Finset.sum_congr rfl hterm]
      have hinj : Set.InjOn fwd (S_pos : Set (Fin 3 → ℕ)) := fun n₁ h₁ n₂ h₂ heq => by
        simp only [Finset.mem_coe, S_pos, Finset.mem_filter] at h₁ h₂
        ext i
        by_cases hij : i = j
        · subst hij
          have hfi := congrFun heq i
          dsimp only [fwd] at hfi
          simp only [Function.update_self] at hfi
          cases huc : useCos i <;> simp only [huc, ↓reduceIte, Bool.false_eq_true] at hfi
          · omega
          · rcases h₁.2 with hf | h1p
            · exact absurd (hf.symm.trans huc) (by decide)
            · rcases h₂.2 with hf | h2p
              · exact absurd (hf.symm.trans huc) (by decide)
              · omega
        · have hfi := congrFun heq i
          dsimp only [fwd] at hfi
          rwa [Function.update_of_ne hij, Function.update_of_ne hij] at hfi
      rw [← Finset.sum_image (f := fun m => mixBasisCoeff L uc' (dirDerivR b3 j φ) m ^ 2) hinj]
      have hdφ_c : Continuous (dirDerivR b3 j φ) :=
        (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp (hφ.continuous_fderiv (by norm_num))
      have hp := mixBasis3D_parseval hL uc' hdφ_c hdφ_c
      have hsq : (fun m : Fin 3 → ℕ => mixBasisCoeff L uc' (dirDerivR b3 j φ) m ^ 2) =
          fun m => mixBasisCoeff L uc' (dirDerivR b3 j φ) m *
            mixBasisCoeff L uc' (dirDerivR b3 j φ) m := funext fun _ => sq _
      rw [hsq]
      exact (hp.summable.sum_le_tsum (S_pos.image fwd) fun _ _ => mul_self_nonneg _).trans_eq
        (hp.tsum_eq.trans (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x =>
          (sq _).symm)))
    have hsplit : ∑ n ∈ S, (1 + mixBasisEig3D L useCos n) * mixBasisCoeff L useCos φ n ^ 2 =
        (∑ n ∈ S, mixBasisCoeff L useCos φ n ^ 2) +
        ∑ j : Fin 3, ∑ n ∈ S,
          (Real.pi * (if useCos j then (n j : ℝ) else (n j : ℝ) + 1) / L) ^ 2 *
            mixBasisCoeff L useCos φ n ^ 2 := by
      rw [Finset.sum_comm]
      have hpt : ∀ n ∈ S, (1 + mixBasisEig3D L useCos n) * mixBasisCoeff L useCos φ n ^ 2 =
          mixBasisCoeff L useCos φ n ^ 2 +
          ∑ j : Fin 3, (Real.pi * (if useCos j then (n j : ℝ) else (n j : ℝ) + 1) / L) ^ 2 *
            mixBasisCoeff L useCos φ n ^ 2 := fun n _ => by
        unfold mixBasisEig3D; rw [add_mul, one_mul, Finset.sum_mul]
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    rw [hsplit]
    exact add_le_add h0 (Finset.sum_le_sum fun j _ => hj j)
  have hnn : ∀ n : Fin 3 → ℕ, 0 ≤ (1 + mixBasisEig3D L useCos n) *
      mixBasisCoeff L useCos φ n ^ 2 := fun n =>
    mul_nonneg (by linarith [mixBasisEig3D_nonneg L useCos n]) (sq_nonneg _)
  have hsum : Summable (fun n : Fin 3 → ℕ => (1 + mixBasisEig3D L useCos n) *
      mixBasisCoeff L useCos φ n ^ 2) :=
    summable_of_sum_le hnn hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- **Unified Parseval Low-Mode + `H¹` High-Mode Cutoff Bound (ALL 8 Mixed Sine/Cosine Bases):** -/
lemma abs_boxIntegral_le_of_mixBasisCoeff_bound
    {L M_W E_low : ℝ} (hL : 0 < L) (hMW : 0 ≤ M_W) (hE : 0 ≤ E_low)
    (useCos : Fin 3 → Bool)
    {W : R3 → ℝ} (hW : Continuous W) (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (M : ℕ) (hM1 : 1 ≤ M)
    (hlow : ∀ n : Fin 3 → ℕ, (∀ j : Fin 3, n j < M) → |mixBasisCoeff L useCos W n| ≤ E_low)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    |∫ x in boxSetND b3 L, W x * φ x| ≤
      (E_low * Real.sqrt ((M : ℝ) ^ 3) +
        (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3)) *
        ‖embH1 L hL φ hφ‖ := by
  have hpars := mixBasis3D_parseval hL useCos hW hφ.continuous
  have hparsW := mixBasis3D_parseval hL useCos hW hW
  have ⟨hsum_φ, htsum_φ⟩ :=
    summable_and_tsum_one_add_mixBasisEig3D_mul_sq_le hL useCos hφ hφ_bdry
  have hW_sq_sum : Summable (fun n : Fin 3 → ℕ => mixBasisCoeff L useCos W n ^ 2) := by
    simpa [sq] using hparsW.summable
  have hW_sq_le : (∑' n : Fin 3 → ℕ, mixBasisCoeff L useCos W n ^ 2) ≤
      (M_W * Real.sqrt (L ^ 3)) ^ 2 := by
    have heq : (∑' n : Fin 3 → ℕ, mixBasisCoeff L useCos W n ^ 2) =
        ∫ x in boxSetND b3 L, W x * W x := by simpa [sq] using hparsW.tsum_eq
    rw [heq]
    have hi1 := integrableOn_boxSetND_of_continuousR b3 L (f := fun x => W x * W x) (hW.mul hW)
    have hi2 := integrableOn_boxSetND_of_continuousR b3 L (f := fun _ => M_W ^ 2) continuous_const
    refine (MeasureTheory.setIntegral_mono_on hi1 hi2 (measurableSet_boxSetND b3 L) fun x hx => by
      have h1 := hW_b x (dfh_boxSetND_subset_closedBox3 hx)
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq ?_
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
      volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity),
      mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hφ_sq_sum : Summable (fun n : Fin 3 → ℕ => mixBasisCoeff L useCos φ n ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by
      have hp := mixBasisEig3D_nonneg L useCos n
      nlinarith [sq_nonneg (mixBasisCoeff L useCos φ n)]) hsum_φ
  have hprod_sum := hpars.summable
  set S_M : Finset (Fin 3 → ℕ) := Fintype.piFinset (fun _ : Fin 3 => Finset.range M)
  have hmem_S : ∀ n : Fin 3 → ℕ, n ∈ S_M ↔ ∀ j : Fin 3, n j < M := fun n => by
    simp [S_M, Fintype.mem_piFinset, Finset.mem_range]
  have hcard_S : (S_M.card : ℝ) = (M : ℝ) ^ 3 := by
    have hc : S_M.card = M ^ 3 := by simp [S_M, Fintype.card_piFinset, Finset.card_range, pow_three]
    exact_mod_cast hc
  rw [← hpars.tsum_eq, ← hprod_sum.sum_add_tsum_compl (s := S_M)]
  have hlow_bound : |∑ n ∈ S_M, mixBasisCoeff L useCos W n * mixBasisCoeff L useCos φ n| ≤
      E_low * Real.sqrt ((M : ℝ) ^ 3) * ‖embH1 L hL φ hφ‖ := by
    have h1 : |∑ n ∈ S_M, mixBasisCoeff L useCos W n * mixBasisCoeff L useCos φ n| ≤
        E_low * ∑ n ∈ S_M, |mixBasisCoeff L useCos φ n| :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun n hn => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hlow n ((hmem_S n).mp hn)) (abs_nonneg _)).trans_eq
          (Finset.mul_sum _ _ _).symm
    have hcs : ∑ n ∈ S_M, |mixBasisCoeff L useCos φ n| ≤
        Real.sqrt (S_M.card : ℝ) * Real.sqrt (∑ n ∈ S_M, mixBasisCoeff L useCos φ n ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq S_M (fun _ => (1 : ℝ))
        (fun n => |mixBasisCoeff L useCos φ n|)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hsq
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt hsq)
    have hsum_le : ∑ n ∈ S_M, mixBasisCoeff L useCos φ n ^ 2 ≤ ‖embH1 L hL φ hφ‖ ^ 2 :=
      (Finset.sum_le_sum fun n _ => by
        have hp := mixBasisEig3D_nonneg L useCos n
        nlinarith [sq_nonneg (mixBasisCoeff L useCos φ n)]).trans
        ((hsum_φ.sum_le_tsum S_M fun n _ =>
          mul_nonneg (by linarith [mixBasisEig3D_nonneg L useCos n]) (sq_nonneg _)).trans htsum_φ)
    have hsqrt_le : Real.sqrt (∑ n ∈ S_M, mixBasisCoeff L useCos φ n ^ 2) ≤ ‖embH1 L hL φ hφ‖ :=
      (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (norm_nonneg _))
    rw [hcard_S] at hcs
    calc |∑ n ∈ S_M, mixBasisCoeff L useCos W n * mixBasisCoeff L useCos φ n|
        ≤ E_low * ∑ n ∈ S_M, |mixBasisCoeff L useCos φ n| := h1
      _ ≤ E_low * (Real.sqrt ((M : ℝ) ^ 3) * ‖embH1 L hL φ hφ‖) :=
          mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hsqrt_le
            (Real.sqrt_nonneg _))) hE
      _ = _ := by ring
  have hhigh_bound : |∑' n : {x // x ∉ S_M},
        mixBasisCoeff L useCos W n.1 * mixBasisCoeff L useCos φ n.1| ≤
      (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3) * ‖embH1 L hL φ hφ‖ := by
    have hW_sub : Summable (fun n : {x // x ∉ S_M} => |mixBasisCoeff L useCos W n.1| ^ 2) :=
      (hW_sq_sum.congr fun n => (sq_abs _).symm).subtype _
    have hφ_sub : Summable (fun n : {x // x ∉ S_M} => |mixBasisCoeff L useCos φ n.1| ^ 2) :=
      (hφ_sq_sum.congr fun n => (sq_abs _).symm).subtype _
    have ⟨habs_sub, hcs_sub⟩ := dfh_tsum_mul_le_sqrt_mul_sqrt
      (fun n : {x // x ∉ S_M} => abs_nonneg (mixBasisCoeff L useCos W n.1))
      (fun n : {x // x ∉ S_M} => abs_nonneg (mixBasisCoeff L useCos φ n.1)) hW_sub hφ_sub
    have habs_le : |∑' n : {x // x ∉ S_M},
          mixBasisCoeff L useCos W n.1 * mixBasisCoeff L useCos φ n.1| ≤
        ∑' n : {x // x ∉ S_M},
          |mixBasisCoeff L useCos W n.1| * |mixBasisCoeff L useCos φ n.1| := by
      have h1 := norm_tsum_le_tsum_norm (habs_sub.congr fun n => by rw [Real.norm_eq_abs, abs_mul])
      simpa only [Real.norm_eq_abs, abs_mul] using h1
    have hW_tail : (∑' n : {x // x ∉ S_M}, |mixBasisCoeff L useCos W n.1| ^ 2) ≤
        (M_W * Real.sqrt (L ^ 3)) ^ 2 := by
      have h1 : (∑' n : {x // x ∉ S_M}, |mixBasisCoeff L useCos W n.1| ^ 2) ≤
          ∑' n : Fin 3 → ℕ, mixBasisCoeff L useCos W n ^ 2 := by
        simp_rw [sq_abs]
        exact Summable.tsum_subtype_le _ {x | x ∉ S_M} (fun _ => sq_nonneg _) hW_sq_sum
      exact h1.trans hW_sq_le
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hfac_pos : (0 : ℝ) < (Real.pi * (M : ℝ) / L) ^ 2 := by positivity
    have hφ_tail : (∑' n : {x // x ∉ S_M}, |mixBasisCoeff L useCos φ n.1| ^ 2) ≤
        (L / (Real.pi * (M : ℝ))) ^ 2 * ‖embH1 L hL φ hφ‖ ^ 2 := by
      have hpoint : ∀ n : {x // x ∉ S_M},
          (Real.pi * (M : ℝ) / L) ^ 2 * |mixBasisCoeff L useCos φ n.1| ^ 2 ≤
            (1 + mixBasisEig3D L useCos n.1) * mixBasisCoeff L useCos φ n.1 ^ 2 := fun n => by
        rw [sq_abs]
        have hnot : ¬ ∀ j : Fin 3, n.1 j < M := fun h => n.2 ((hmem_S n.1).mpr h)
        push Not at hnot
        obtain ⟨j, hj⟩ := hnot
        have hj_r : (M : ℝ) ≤ (if useCos j then (n.1 j : ℝ) else (n.1 j : ℝ) + 1) := by
          have : (M : ℝ) ≤ (n.1 j : ℝ) := by exact_mod_cast hj
          cases useCos j <;> simp <;> linarith
        have heig : (Real.pi * (M : ℝ) / L) ^ 2 ≤ mixBasisEig3D L useCos n.1 := by
          unfold mixBasisEig3D
          have hterm : (Real.pi * (M : ℝ) / L) ^ 2 ≤
              (Real.pi * (if useCos j then (n.1 j : ℝ) else (n.1 j : ℝ) + 1) / L) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj_r Real.pi_pos.le) hL.le) 2
          exact hterm.trans (Finset.single_le_sum
            (f := fun i : Fin 3 =>
              (Real.pi * (if useCos i then (n.1 i : ℝ) else (n.1 i : ℝ) + 1) / L) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
        nlinarith [sq_nonneg (mixBasisCoeff L useCos φ n.1)]
      have hsum_sub := hsum_φ.subtype (fun x => x ∉ S_M)
      have hts := Summable.tsum_le_tsum hpoint (hφ_sub.mul_left _) hsum_sub
      rw [tsum_mul_left] at hts
      have hsub_le : (∑' n : {x // x ∉ S_M},
            (1 + mixBasisEig3D L useCos n.1) * mixBasisCoeff L useCos φ n.1 ^ 2) ≤
          ‖embH1 L hL φ hφ‖ ^ 2 :=
        (Summable.tsum_subtype_le _ {x | x ∉ S_M}
          (fun n => mul_nonneg (by linarith [mixBasisEig3D_nonneg L useCos n]) (sq_nonneg _))
          hsum_φ).trans htsum_φ
      have hcomb := hts.trans hsub_le
      have hinv : (L / (Real.pi * (M : ℝ))) ^ 2 = ((Real.pi * (M : ℝ) / L) ^ 2)⁻¹ := by
        field_simp [hL.ne', Real.pi_ne_zero, hM_pos.ne']
      rw [hinv]
      exact (le_inv_mul_iff₀ hfac_pos).mpr hcomb
    have hsqrtW : Real.sqrt (∑' n : {x // x ∉ S_M}, |mixBasisCoeff L useCos W n.1| ^ 2) ≤
        M_W * Real.sqrt (L ^ 3) :=
      (Real.sqrt_le_sqrt hW_tail).trans_eq (Real.sqrt_sq (by positivity))
    have hsqrtφ : Real.sqrt (∑' n : {x // x ∉ S_M}, |mixBasisCoeff L useCos φ n.1| ^ 2) ≤
        (L / (Real.pi * (M : ℝ))) * ‖embH1 L hL φ hφ‖ := by
      have h1 := Real.sqrt_le_sqrt hφ_tail
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
        Real.sqrt_sq (norm_nonneg _)] at h1
      exact h1
    calc |∑' n : {x // x ∉ S_M}, mixBasisCoeff L useCos W n.1 * mixBasisCoeff L useCos φ n.1|
        ≤ Real.sqrt (∑' n : {x // x ∉ S_M}, |mixBasisCoeff L useCos W n.1| ^ 2) *
          Real.sqrt (∑' n : {x // x ∉ S_M}, |mixBasisCoeff L useCos φ n.1| ^ 2) :=
          habs_le.trans hcs_sub
      _ ≤ (M_W * Real.sqrt (L ^ 3)) * ((L / (Real.pi * (M : ℝ))) * ‖embH1 L hL φ hφ‖) :=
          mul_le_mul hsqrtW hsqrtφ (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  calc |(∑ n ∈ S_M, mixBasisCoeff L useCos W n * mixBasisCoeff L useCos φ n) +
        ∑' n : {x // x ∉ S_M}, mixBasisCoeff L useCos W n.1 * mixBasisCoeff L useCos φ n.1|
      ≤ |∑ n ∈ S_M, mixBasisCoeff L useCos W n * mixBasisCoeff L useCos φ n| +
        |∑' n : {x // x ∉ S_M}, mixBasisCoeff L useCos W n.1 * mixBasisCoeff L useCos φ n.1| :=
        abs_add_le _ _
    _ ≤ _ := by linarith

private lemma dfc_continuous_gradR3 {u : R3 → ℝ} (hu : ContDiff ℝ 2 u) : Continuous (gradR3 u) := by
  have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  have hpi : Continuous (gradVec u) := continuous_pi fun d => hfd.clm_apply continuous_const
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi

private lemma dfc_h1_val_norm_le (L : ℝ) (u : H1Box3 L) : ‖h1ValLp L u‖ ≤ ‖u‖ := by
  have hsq : ‖h1ValLp L u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [h1_norm_sq_eq L u]; unfold h1ValNormSq h1GradNormSq
    linarith [sq_nonneg ‖h1GradLp L u‖]
  nlinarith [norm_nonneg (h1ValLp L u), norm_nonneg u]


private lemma dfc_contDiff_dirDerivR_one {u : R3 → ℝ} (d : Fin 3) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (dirDerivR b3 d u) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ u) := by
    have h := hu.fderiv_right (m := 1) (by norm_num)
    exact h
  exact h1.clm_apply contDiff_const

private lemma dfc_sum_ofLp_apply {ι : Type*} (s : Finset ι) (f : ι → R3) (d : Fin 3) :
    (∑ i ∈ s, f i) d = ∑ i ∈ s, f i d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]


private lemma laplacianR_const_mul {c : ℝ} {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (x : R3) :
    laplacianR (fun y => c * g y) x = c * laplacianR g x := by
  unfold laplacianR
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : dirDerivR b3 d (fun y => c * g y) = fun y => c * dirDerivR b3 d g y := by
    funext y; unfold dirDerivR
    rw [fderiv_const_mul (hg.differentiable (by norm_num) y)]; simp
  rw [h1]
  have hd := dfc_contDiff_dirDerivR_one d hg
  change (fderiv ℝ (fun y => c * dirDerivR b3 d g y) x) (b3 d) =
    c * (fderiv ℝ (dirDerivR b3 d g) x) (b3 d)
  rw [fderiv_const_mul (hd.differentiable one_ne_zero x)]; simp

private lemma dfc_helmOpR_smul_finset_sum_zero {L k ε : ℝ} {ι : Type*} (S : Finset ι)
    {gs : ι → R3 → ℝ} (hgs_cd : ∀ i, ContDiff ℝ 2 (gs i))
    (hgs_helm : ∀ i, ∀ x ∈ closedBox3 L, helmOpR k (gs i) x = 0)
    {x : R3} (hx : x ∈ closedBox3 L) :
    helmOpR k (fun y => ε * ∑ i ∈ S, gs i y) x = 0 := by
  classical
  have hsum_cd : ∀ T : Finset ι, ContDiff ℝ 2 (fun y => ∑ i ∈ T, gs i y) := fun T =>
    ContDiff.sum fun i _ => hgs_cd i
  have hhelm_fin : ∀ T : Finset ι, helmOpR k (fun y => ∑ i ∈ T, gs i y) x = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : ∀ y : R3, fderiv ℝ (fun _ : R3 => (0 : ℝ)) y = 0 := fun y =>
        (hasFDerivAt_const (0 : ℝ) y).fderiv
      unfold helmOpR laplacianR dirDerivR
      simp [h0]
    | insert a T ha ih =>
      have hfun : (fun y => ∑ i ∈ insert a T, gs i y) =
          fun y => gs a y + ∑ i ∈ T, gs i y := funext fun y => Finset.sum_insert ha
      rw [hfun]
      unfold helmOpR
      have hlap : laplacianR (fun y => gs a y + ∑ i ∈ T, gs i y) x =
          laplacianR (gs a) x + laplacianR (fun y => ∑ i ∈ T, gs i y) x := by
        unfold laplacianR
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        have h1 : dirDerivR b3 d (fun y => gs a y + ∑ i ∈ T, gs i y) =
            fun y => dirDerivR b3 d (gs a) y + dirDerivR b3 d (fun z => ∑ i ∈ T, gs i z) y := by
          funext y; unfold dirDerivR
          rw [fderiv_fun_add ((hgs_cd a).differentiable (by norm_num) y)
            ((hsum_cd T).differentiable (by norm_num) y)]
          simp
        rw [h1]
        have hd1 : ContDiff ℝ 1 (dirDerivR b3 d (gs a)) := dfc_contDiff_dirDerivR_one d (hgs_cd a)
        have hd2 : ContDiff ℝ 1 (dirDerivR b3 d (fun z => ∑ i ∈ T, gs i z)) :=
          dfc_contDiff_dirDerivR_one d (hsum_cd T)
        change (fderiv ℝ (fun y => dirDerivR b3 d (gs a) y +
            dirDerivR b3 d (fun z => ∑ i ∈ T, gs i z) y) x) (b3 d) =
          (fderiv ℝ (dirDerivR b3 d (gs a)) x) (b3 d) +
            (fderiv ℝ (dirDerivR b3 d (fun z => ∑ i ∈ T, gs i z)) x) (b3 d)
        rw [fderiv_fun_add (hd1.differentiable one_ne_zero x) (hd2.differentiable one_ne_zero x)]
        simp
      rw [hlap]
      have ha0 := hgs_helm a x hx
      unfold helmOpR at ha0 ih
      linarith
  unfold helmOpR
  rw [laplacianR_const_mul (hsum_cd S) x]
  have h0 := hhelm_fin S
  unfold helmOpR at h0
  linear_combination ε * h0


/-! ### Section 2: Disjoint-Face (`F_+ × F_-`) Multilinear Polarization & Probe `H¹` Bounds -/

private lemma dfc_h1_grad_norm_le (L : ℝ) (u : H1Box3 L) : ‖h1GradLp L u‖ ≤ ‖u‖ := by
  have hsq : ‖h1GradLp L u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [h1_norm_sq_eq L u]; unfold h1ValNormSq h1GradNormSq
    linarith [sq_nonneg ‖h1ValLp L u‖]
  nlinarith [norm_nonneg (h1GradLp L u), norm_nonneg u]

/-- **Disjoint Opposite-Face (`F_+ × F_-`) Multilinear Higher-Order Linearization Bound:**
Using ONLY top-face Dirichlet data (`VanishesOffTopFace L g`) paired against bottom-face
tests (`VanishesOffBotFace L h`), polarization isolates the exact `(m + 1)`-th order
convection + reaction pairing for every `m ∈ Finset.Icc 1 N`. -/
theorem dfConvHelm_multilinear_bound_of_DtN
    {L M_A M_q k R_g ε δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (hRg : 0 ≤ R_g) (hε : 0 < ε) (_hδ : 0 ≤ δ)
    {N m : ℕ} (hm : m ∈ Finset.Icc 1 N)
    {A B : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, A j x = B j x)
    (heqq : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
      |weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    (gs : Fin (m + 1) → R3 → ℝ)
    (hgs_cd : ∀ i : Fin (m + 1), ContDiff ℝ 2 (gs i))
    (hgs_top : ∀ i : Fin (m + 1), VanishesOffTopFace L (gs i))
    (hgs_helm : ∀ i : Fin (m + 1), ∀ x ∈ closedBox3 L, helmOpR k (gs i) x = 0)
    (hgs_norm : ∀ i : Fin (m + 1),
      (∀ x ∈ closedBox3 L, |gs i x| ≤ R_g) ∧
      ‖h1GradLp L (embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num)))‖ ≤ R_g)
    (h : R3 → ℝ) (hh_cd : ContDiff ℝ 2 h) (hh_bot : VanishesOffBotFace L h)
    (hh_helm : ∀ x ∈ closedBox3 L, helmOpR k h x = 0)
    (hsmall : ε * ((m : ℝ) + 1) * R_g ≤ convHelmRadius L M_A M_q N k) :
    let H1h := ‖embH1 L hL h (hh_cd.of_le (by norm_num))‖
    |∫ x in boxSetND b3 L,
      h x * ((∑ i : Fin (m + 1),
        (∏ j ∈ Finset.univ.erase i, gs j x) * ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ) +
        ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) * ∏ j : Fin (m + 1), gs j x)| ≤
      ((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (δ * H1h) +
      ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) * H1h) * ε := by
  intro H1h
  set gS : Finset (Fin (m + 1)) → R3 → ℝ := fun S x => ε * ∑ i ∈ S, gs i x
  have hgS_cd : ∀ S : Finset (Fin (m + 1)), ContDiff ℝ 2 (gS S) := fun S =>
    contDiff_const.mul (ContDiff.sum fun i _ => hgs_cd i)
  have hgS_top : ∀ S : Finset (Fin (m + 1)), VanishesOffTopFace L (gS S) := fun S x hx => by
    dsimp only [gS]
    rw [Finset.sum_eq_zero fun i _ => hgs_top i x hx, mul_zero]
  have hhelm_sum : ∀ S : Finset (Fin (m + 1)), ∀ x ∈ closedBox3 L, helmOpR k (gS S) x = 0 :=
    fun S _ hx => dfc_helmOpR_smul_finset_sum_zero S hgs_cd hgs_helm hx
  have hgS_grad_sum : ∀ S : Finset (Fin (m + 1)),
      h1GradLp L (embH1 L hL (gS S) ((hgS_cd S).of_le (by norm_num))) =
        ε • ∑ i ∈ S, h1GradLp L (embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num))) := by
    intro S
    rw [Lp.ext_iff]
    have hgrad_pt : ∀ x : R3, gradR3 (gS S) x = ε • ∑ i ∈ S, gradR3 (gs i) x := by
      intro x; ext d
      change gradVec (gS S) x d = ε * (∑ i ∈ S, gradR3 (gs i) x) d
      rw [dfc_sum_ofLp_apply]
      unfold gradVec gradR3
      have hfsum : fderiv ℝ (fun y => ∑ i ∈ S, gs i y) x = ∑ i ∈ S, fderiv ℝ (gs i) x :=
        fderiv_fun_sum fun i _ => (hgs_cd i).differentiable (by norm_num) x
      have hfg : fderiv ℝ (gS S) x = ε • ∑ i ∈ S, fderiv ℝ (gs i) x := by
        unfold gS
        rw [fderiv_const_mul (DifferentiableAt.fun_sum fun i _ =>
          (hgs_cd i).differentiable (by norm_num) x), hfsum]
      rw [hfg, smul_apply, sum_apply, smul_eq_mul]; rfl
    have hsum_ae : ∀ T : Finset (Fin (m + 1)),
        ((∑ i ∈ T, h1GradLp L (embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num))) :
            Lp R3 2 (μBox3 L)) : R3 → R3) =ᵐ[μBox3 L]
          fun x => ∑ i ∈ T, gradR3 (gs i) x := by
      intro T; classical
      induction T using Finset.induction_on with
      | empty => filter_upwards [Lp.coeFn_zero R3 2 (μBox3 L)] with x hx; simpa using hx
      | insert a T ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [
          Lp.coeFn_add (h1GradLp L (embH1 L hL (gs a) ((hgs_cd a).of_le (by norm_num))))
            (∑ i ∈ T, h1GradLp L (embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num)))),
          h1GradLp_embH1_coeFn L hL (gs a) ((hgs_cd a).of_le (by norm_num)), ih]
          with x h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]; rfl
    filter_upwards [
      h1GradLp_embH1_coeFn L hL (gS S) ((hgS_cd S).of_le (by norm_num)),
      Lp.coeFn_smul ε (∑ i ∈ S, h1GradLp L (embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num)))),
      hsum_ae S] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]; exact hgrad_pt x
  have hgS_norm : ∀ S : Finset (Fin (m + 1)),
      helmLiftC1Norm hL hk (gS S) (hgS_cd S) ≤ ε * ((m : ℝ) + 1) * R_g := fun S => by
    have hcard_le : (S.card : ℝ) ≤ (m : ℝ) + 1 := by
      have h1 : S.card ≤ m + 1 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      exact_mod_cast h1
    unfold helmLiftC1Norm
    refine max_le ?_ ?_
    · rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      change |weakHelmLiftC L k (gS S) x.1| ≤ ε * ((m : ℝ) + 1) * R_g
      rw [weakHelmLiftC_eq_of_helmholtz (hhelm_sum S)]
      unfold gS
      rw [abs_mul, abs_of_pos hε]
      calc ε * |∑ i ∈ S, gs i x.1|
          ≤ ε * ∑ i ∈ S, |gs i x.1| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hε.le
        _ ≤ ε * ∑ _i ∈ S, R_g :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hgs_norm i).1 x.1 x.2) hε.le
        _ = ε * (S.card : ℝ) * R_g := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ε * ((m : ℝ) + 1) * R_g :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_le hε.le) hRg
    · rw [weakHelmLiftH1_eq_of_helmholtz hL (hgS_cd S) (hhelm_sum S), hgS_grad_sum S,
        norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      calc ε * ‖∑ i ∈ S, h1GradLp L (embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num)))‖
          ≤ ε * ∑ i ∈ S, ‖h1GradLp L (embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num)))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) hε.le
        _ ≤ ε * ∑ _i ∈ S, R_g :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hgs_norm i).2) hε.le
        _ = ε * (S.card : ℝ) * R_g := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ε * ((m : ℝ) + 1) * R_g :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_le hε.le) hRg
  have hgS_sm : ∀ S : Finset (Fin (m + 1)),
      helmLiftC1Norm hL hk (gS S) (hgS_cd S) ≤ convHelmRadius L M_A M_q N k :=
    fun S => (hgS_norm S).trans hsmall
  have hH1h_val : ‖h1ValLp L (embH1 L hL h (hh_cd.of_le (by norm_num)))‖ ≤ H1h :=
    dfc_h1_val_norm_le L (embH1 L hL h (hh_cd.of_le (by norm_num)))
  let leadInt : Finset (Fin (m + 1)) → ℝ := fun S =>
    ∫ x in boxSetND b3 L,
      h x * ((gS S x) ^ m * ⟪A m x - B m x, gradR3 (gS S) x⟫_ℝ +
        (q (m + 1) x - p (m + 1) x) * (gS S x) ^ (m + 1))
  have hS_bd : ∀ S : Finset (Fin (m + 1)),
      |leadInt S| ≤ δ * H1h +
        convHelmRemConst L M_A M_q N m k * (ε * ((m : ℝ) + 1) * R_g) ^ (m + 2) * H1h := by
    intro S
    set fA := weakConvHelmSolF hL hk hMA hMq N hA_c hA_b hq_c hq_b (hgS_cd S) (hgS_sm S)
    set fB := weakConvHelmSolF hL hk hMA hMq N hB_c hB_b hp_c hp_b (hgS_cd S) (hgS_sm S)
    have hale := weakConvHelmDtN_alessandrini hL hk hMA hMq N hA_c hA_b hB_c hB_b
      hq_c hq_b hp_c hp_b (hgS_cd S) (hgS_sm S) hh_cd hh_helm
    have hdtn_S := hDtN (gS S) h (hgS_cd S) hh_cd (hgS_top S) hh_bot (hgS_sm S)
    rw [hale] at hdtn_S
    have happrox := convHelm_leading_diff_approx_L2 hL hk hMA hMq N hm hA_c hA_b hB_c hB_b
      hq_c hq_b hp_c hp_b heqA heqq (hgS_cd S) (hgS_sm S)
    set u0 := weakHelmLiftC L k (gS S)
    set hu0 := continuous_weakHelmLiftC hL hk (hgS_cd S)
    set G0 := h1GradLp L (weakHelmLiftH1 hL k (gS S) (hgS_cd S))
    set leadV : R3 → R3 := fun x => (u0 x) ^ m • (A m x - B m x)
    set leadR : R3 → ℝ := fun x => (q (m + 1) x - p (m + 1) x) * (u0 x) ^ (m + 1)
    have hleadR_mem : MeasureTheory.MemLp leadR 2 (μBox3 L) :=
      memLp_two_μBox3_of_continuous L (((hq_c m hm).sub (hp_c m hm)).mul (hu0.pow (m + 1)))
    set L_S : Lp ℝ 2 (μBox3 L) :=
      chDotLp L leadV ((hu0.pow m).smul ((hA_c m hm).sub (hB_c m hm))) G0 +
      hleadR_mem.toLp leadR
    have hinner_eq : ⟪L_S, h1ValLp L (embH1 L hL h (hh_cd.of_le (by norm_num)))⟫_ℝ = leadInt S := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      have hG0_eq : G0 = h1GradLp L (embH1 L hL (gS S) ((hgS_cd S).of_le (by norm_num))) := by
        dsimp only [G0]; rw [weakHelmLiftH1_eq_of_helmholtz hL (hgS_cd S) (hhelm_sum S)]
      have hG0_ae : (G0 : R3 → R3) =ᵐ[μBox3 L] gradR3 (gS S) := by
        rw [hG0_eq]; exact h1GradLp_embH1_coeFn L hL (gS S) ((hgS_cd S).of_le (by norm_num))
      filter_upwards [
        Lp.coeFn_add (chDotLp L leadV ((hu0.pow m).smul ((hA_c m hm).sub (hB_c m hm))) G0)
          (hleadR_mem.toLp leadR),
        chDotLp_coeFn (V := leadV) L ((hu0.pow m).smul ((hA_c m hm).sub (hB_c m hm))) G0,
        hleadR_mem.coeFn_toLp, hG0_ae,
        h1ValLp_embH1_coeFn L hL h (hh_cd.of_le (by norm_num))] with x h1 h2 h3 h4 h5
      rw [h1, Pi.add_apply, h2, h3, h4, h5, RCLike.inner_apply, conj_trivial]
      dsimp only [leadV, leadR, u0]
      rw [weakHelmLiftC_eq_of_helmholtz (hhelm_sum S), inner_smul_left]
      simp only [conj_trivial]
    have hcs : |⟪(fB - fA) - L_S, h1ValLp L (embH1 L hL h (hh_cd.of_le (by norm_num)))⟫_ℝ| ≤
        convHelmRemConst L M_A M_q N m k * (ε * ((m : ℝ) + 1) * R_g) ^ (m + 2) * H1h := by
      have h1 := abs_real_inner_le_norm ((fB - fA) - L_S)
        (h1ValLp L (embH1 L hL h (hh_cd.of_le (by norm_num))))
      have hpow : helmLiftC1Norm hL hk (gS S) (hgS_cd S) ^ (m + 2) ≤
          (ε * ((m : ℝ) + 1) * R_g) ^ (m + 2) :=
        pow_le_pow_left₀ (helmLiftC1Norm_nonneg hL hk (gS S) (hgS_cd S)) (hgS_norm S) (m + 2)
      have hrem : ‖(fB - fA) - L_S‖ ≤
          convHelmRemConst L M_A M_q N m k * (ε * ((m : ℝ) + 1) * R_g) ^ (m + 2) :=
        happrox.trans (mul_le_mul_of_nonneg_left hpow
          (convHelmRemConst_nonneg (L := L) (k := k) hMA hMq N m))
      exact h1.trans (mul_le_mul hrem hH1h_val (norm_nonneg _)
        (mul_nonneg (convHelmRemConst_nonneg (L := L) (k := k) hMA hMq N m) (by positivity)))
    rw [inner_sub_left, hinner_eq] at hcs
    have htri : |leadInt S| ≤
        |⟪fB - fA, h1ValLp L (embH1 L hL h (hh_cd.of_le (by norm_num)))⟫_ℝ| +
        |⟪fB - fA, h1ValLp L (embH1 L hL h (hh_cd.of_le (by norm_num)))⟫_ℝ - leadInt S| := by
      have hrew : leadInt S = ⟪fB - fA, h1ValLp L (embH1 L hL h (hh_cd.of_le (by norm_num)))⟫_ℝ -
          (⟪fB - fA, h1ValLp L (embH1 L hL h (hh_cd.of_le (by norm_num)))⟫_ℝ - leadInt S) := by ring
      conv_lhs => rw [hrew]
      exact abs_sub _ _
    linarith
  have hcont_S : ∀ S : Finset (Fin (m + 1)),
      Continuous (fun x => (-1 : ℝ) ^ (m + 1 - S.card) *
        (h x * ((gS S x) ^ m * ⟪A m x - B m x, gradR3 (gS S) x⟫_ℝ +
          (q (m + 1) x - p (m + 1) x) * (gS S x) ^ (m + 1)))) := fun S => by
    have hgrad_c : Continuous (gradR3 (gS S)) := dfc_continuous_gradR3 (hgS_cd S)
    exact continuous_const.mul (hh_cd.continuous.mul
      ((((hgS_cd S).continuous.pow m).mul
        (((hA_c m hm).sub (hB_c m hm)).inner hgrad_c)).add
        (((hq_c m hm).sub (hp_c m hm)).mul ((hgS_cd S).continuous.pow (m + 1)))))
  have hsum_int : ∑ S : Finset (Fin (m + 1)), (-1 : ℝ) ^ (m + 1 - S.card) * leadInt S =
      (m.factorial : ℝ) * ε ^ (m + 1) *
        ∫ x in boxSetND b3 L,
          h x * ((∑ i : Fin (m + 1),
            (∏ j ∈ Finset.univ.erase i, gs j x) * ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ) +
            ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) * ∏ j : Fin (m + 1), gs j x) := by
    have h1 : ∑ S : Finset (Fin (m + 1)), (-1 : ℝ) ^ (m + 1 - S.card) * leadInt S =
        ∫ x in boxSetND b3 L, ∑ S : Finset (Fin (m + 1)), (-1 : ℝ) ^ (m + 1 - S.card) *
          (h x * ((gS S x) ^ m * ⟪A m x - B m x, gradR3 (gS S) x⟫_ℝ +
            (q (m + 1) x - p (m + 1) x) * (gS S x) ^ (m + 1))) := by
      rw [sl_integral_finset_sum _ fun S _ => integrableOn_boxSetND_of_continuousR b3 L (hcont_S S)]
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [leadInt]; rw [← integral_const_mul]
    rw [h1, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    have hgrad_pt : ∀ S : Finset (Fin (m + 1)),
        ⟪A m x - B m x, gradR3 (gS S) x⟫_ℝ =
          ε * ∑ i ∈ S, ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ := fun S => by
      have hge : gradR3 (gS S) x = ε • ∑ i ∈ S, gradR3 (gs i) x := by
        ext d
        change gradVec (gS S) x d = ε * (∑ i ∈ S, gradR3 (gs i) x) d
        rw [dfc_sum_ofLp_apply]
        unfold gradVec gradR3 gS
        have hfsum : fderiv ℝ (fun y => ∑ i ∈ S, gs i y) x = ∑ i ∈ S, fderiv ℝ (gs i) x :=
          fderiv_fun_sum fun i _ => (hgs_cd i).differentiable (by norm_num) x
        rw [fderiv_const_mul (DifferentiableAt.fun_sum fun i _ =>
          (hgs_cd i).differentiable (by norm_num) x), hfsum,
          smul_apply, sum_apply, smul_eq_mul]; rfl
      rw [hge, inner_smul_right, inner_sum]
    have hsplit_S : ∀ S : Finset (Fin (m + 1)),
        (-1 : ℝ) ^ (m + 1 - S.card) *
          (h x * ((gS S x) ^ m * ⟪A m x - B m x, gradR3 (gS S) x⟫_ℝ +
            (q (m + 1) x - p (m + 1) x) * (gS S x) ^ (m + 1))) =
        (h x * ε ^ (m + 1)) * ((-1 : ℝ) ^ (m + 1 - S.card) *
          ((∑ j ∈ S, gs j x) ^ m * (∑ j ∈ S, ⟪A m x - B m x, gradR3 (gs j) x⟫_ℝ))) +
        (h x * (q (m + 1) x - p (m + 1) x) * ε ^ (m + 1)) *
          ((-1 : ℝ) ^ (m + 1 - S.card) * (∑ j ∈ S, gs j x) ^ (m + 1)) := fun S => by
      rw [hgrad_pt S]; dsimp only [gS]; rw [mul_pow, mul_pow, pow_succ ε m]; ring
    simp_rw [hsplit_S]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ch_fin_inclusion_exclusion_pow_mul_sum m (fun j => gs j x)
        (fun j => ⟪A m x - B m x, gradR3 (gs j) x⟫_ℝ),
      fin_inclusion_exclusion_pow (m + 1) (fun j => gs j x), Nat.factorial_succ]
    have hcomm : ∑ i : Fin (m + 1), ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ *
          ∏ j ∈ Finset.univ.erase i, gs j x =
        ∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) *
          ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]; push_cast; ring
  have hsum_bd : |∑ S : Finset (Fin (m + 1)), (-1 : ℝ) ^ (m + 1 - S.card) * leadInt S| ≤
      (2 : ℝ) ^ (m + 1) * (δ * H1h +
        convHelmRemConst L M_A M_q N m k * (ε * ((m : ℝ) + 1) * R_g) ^ (m + 2) * H1h) := by
    calc _ ≤ ∑ S : Finset (Fin (m + 1)), |(-1 : ℝ) ^ (m + 1 - S.card) * leadInt S| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S : Finset (Fin (m + 1)), (δ * H1h +
            convHelmRemConst L M_A M_q N m k * (ε * ((m : ℝ) + 1) * R_g) ^ (m + 2) * H1h) := by
          refine Finset.sum_le_sum fun S _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hS_bd S
      _ = (2 : ℝ) ^ (m + 1) * (δ * H1h +
            convHelmRemConst L M_A M_q N m k * (ε * ((m : ℝ) + 1) * R_g) ^ (m + 2) * H1h) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            nsmul_eq_mul]; push_cast; ring
  rw [hsum_int, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m.factorial : ℝ)),
    abs_of_pos (pow_pos hε (m + 1))] at hsum_bd
  have hden_pos : 0 < (m.factorial : ℝ) * ε ^ (m + 1) := by positivity
  have hdiv := (le_div_iff₀ hden_pos).mpr (by linarith only [hsum_bd] :
    |∫ x in boxSetND b3 L,
      h x * ((∑ i : Fin (m + 1),
        (∏ j ∈ Finset.univ.erase i, gs j x) * ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ) +
        ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) * ∏ j : Fin (m + 1), gs j x)| *
      ((m.factorial : ℝ) * ε ^ (m + 1)) ≤
    (2 : ℝ) ^ (m + 1) * (δ * H1h +
      convHelmRemConst L M_A M_q N m k * (ε * ((m : ℝ) + 1) * R_g) ^ (m + 2) * H1h))
  refine hdiv.trans_eq ?_
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := by positivity
  have hε_ne : ε ≠ 0 := hε.ne'
  have hpow_split : (ε * ((m : ℝ) + 1) * R_g) ^ (m + 2) =
      ε ^ (m + 1) * ε * (((m : ℝ) + 1) * R_g) ^ (m + 2) := by
    rw [mul_assoc ε, mul_pow, pow_succ]
  rw [hpow_split]; field_simp [hfac_ne, hε_ne]

/-- Exact vanishing of the `(m + 1)`-th order disjoint-face (`F_+ × F_-`) convection-reaction
pairing when the two media have identical `F_+ × F_-` weak-`H¹` DtN maps. -/
theorem dfConvHelm_multilinear_zero_of_equal_DtN
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {N m : ℕ} (hm : m ∈ Finset.Icc 1 N)
    {A B : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, A j x = B j x)
    (heqq : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
      weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))))
    (gs : Fin (m + 1) → R3 → ℝ)
    (hgs_cd : ∀ i : Fin (m + 1), ContDiff ℝ 2 (gs i))
    (hgs_top : ∀ i : Fin (m + 1), VanishesOffTopFace L (gs i))
    (hgs_helm : ∀ i : Fin (m + 1), ∀ x ∈ closedBox3 L, helmOpR k (gs i) x = 0)
    (h : R3 → ℝ) (hh_cd : ContDiff ℝ 2 h) (hh_bot : VanishesOffBotFace L h)
    (hh_helm : ∀ x ∈ closedBox3 L, helmOpR k h x = 0) :
    (∫ x in boxSetND b3 L,
      h x * ((∑ i : Fin (m + 1),
        (∏ j ∈ Finset.univ.erase i, gs j x) * ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ) +
        ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) * ∏ j : Fin (m + 1), gs j x)) = 0 := by
  have hex_b : ∀ i : Fin (m + 1), ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ closedBox3 L, |gs i x| ≤ B := fun i => by
    obtain ⟨B, hB⟩ :=
      (isCompact_closedBox3 L).exists_bound_of_continuousOn (hgs_cd i).continuous.continuousOn
    exact ⟨max 0 B, le_max_left _ _, fun x hx => by
      have := hB x hx; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_right _ _)⟩
  choose Bs hBs_nn hBs_le using hex_b
  set R_g : ℝ := max 1 (∑ i : Fin (m + 1),
    (Bs i + ‖h1GradLp L (embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num)))‖))
  have hRg_pos : 0 < R_g := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hgs_norm : ∀ i : Fin (m + 1),
      (∀ x ∈ closedBox3 L, |gs i x| ≤ R_g) ∧
      ‖h1GradLp L (embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num)))‖ ≤ R_g := fun i => by
    have hle_sum : Bs i + ‖h1GradLp L (embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num)))‖ ≤ R_g :=
      (Finset.single_le_sum
        (f := fun j : Fin (m + 1) =>
          Bs j + ‖h1GradLp L (embH1 L hL (gs j) ((hgs_cd j).of_le (by norm_num)))‖)
        (fun j _ => add_nonneg (hBs_nn j) (norm_nonneg _))
        (Finset.mem_univ i)).trans (le_max_right (1 : ℝ) _)
    exact ⟨fun x hx => (hBs_le i x hx).trans (by linarith [norm_nonneg (h1GradLp L
      (embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num))))]),
      by linarith [hBs_nn i]⟩
  set C_err : ℝ := ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
    (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) *
      ‖embH1 L hL h (hh_cd.of_le (by norm_num))‖)
  have hCerr_nn : 0 ≤ C_err := by
    have := convHelmRemConst_nonneg (L := L) (k := k) hMA hMq N m
    dsimp only [C_err]; positivity
  set r_c : ℝ := convHelmRadius L M_A M_q N k
  have hrc_pos : 0 < r_c := convHelmRadius_pos hMA hMq N
  by_contra hne
  set I : ℝ := ∫ x in boxSetND b3 L,
    h x * ((∑ i : Fin (m + 1),
      (∏ j ∈ Finset.univ.erase i, gs j x) * ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ) +
      ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) * ∏ j : Fin (m + 1), gs j x)
  have hI_pos : 0 < |I| := abs_pos.mpr hne
  set ε : ℝ := min (r_c / (((m : ℝ) + 1) * R_g)) (|I| / (2 * (C_err + 1)))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hsmall : ε * ((m : ℝ) + 1) * R_g ≤ r_c := by
    have h1 : ε ≤ r_c / (((m : ℝ) + 1) * R_g) := min_le_left _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < ((m : ℝ) + 1) * R_g)).mp h1
    linarith only [h2, show ε * ((m : ℝ) + 1) * R_g = ε * (((m : ℝ) + 1) * R_g) by ring]
  have hbd := dfConvHelm_multilinear_bound_of_DtN hL hk hMA hMq hRg_pos.le hε_pos le_rfl hm
    hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq
    (fun g h' hg hh' hgt hhb hsm => by
      rw [hDtN g h' hg hh' hgt hhb hsm, sub_self, abs_zero]; positivity)
    gs hgs_cd hgs_top hgs_helm hgs_norm h hh_cd hh_bot hh_helm hsmall
  dsimp only at hbd
  rw [zero_mul, mul_zero, zero_add] at hbd
  have hle_half : C_err * ε ≤ |I| / 2 := by
    have h1 : ε ≤ |I| / (2 * (C_err + 1)) := min_le_right _ _
    have h2 : C_err * ε ≤ C_err * (|I| / (2 * (C_err + 1))) :=
      mul_le_mul_of_nonneg_left h1 hCerr_nn
    have h3 : C_err / (C_err + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc C_err * ε ≤ C_err * (|I| / (2 * (C_err + 1))) := h2
      _ = (C_err / (C_err + 1)) * (|I| / 2) := by
        have hne : C_err + 1 ≠ 0 := by linarith
        field_simp [hne]
      _ ≤ 1 * (|I| / 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = |I| / 2 := one_mul _
  linarith only [hbd, hle_half, hI_pos]

/-- `H¹(Q_L)` norm bound for propagating top-face mode `topFaceHelmProp` (`O(1 + k)`). -/
private lemma dfc_dirDerivR_sep3 {f₀ f₁ f₂ f₀' f₁' f₂' : ℝ → ℝ}
    (hd0 : ∀ t, HasDerivAt f₀ (f₀' t) t)
    (hd1 : ∀ t, HasDerivAt f₁ (f₁' t) t)
    (hd2 : ∀ t, HasDerivAt f₂ (f₂' t) t) (j : Fin 3) (x : R3) :
    dirDerivR b3 j (fun y : R3 => f₀ (y 0) * f₁ (y 1) * f₂ (y 2)) x =
      match j with
      | 0 => f₀' (x 0) * f₁ (x 1) * f₂ (x 2)
      | 1 => f₀ (x 0) * f₁' (x 1) * f₂ (x 2)
      | 2 => f₀ (x 0) * f₁ (x 1) * f₂' (x 2) := by
  have hb3_coord : ∀ (i k : Fin 3), (b3 k) i = if i = k then 1 else 0 := fun i k => by
    rw [← sl_inner_b3 i]
    by_cases h : i = k
    · subst h; rw [b3.inner_eq_one]; simp
    · rw [b3.inner_eq_zero h]; simp [h]
  have h0 : HasFDerivAt (fun y : R3 => f₀ (y 0))
      (f₀' (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
    (hd0 (x 0)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have h1 : HasFDerivAt (fun y : R3 => f₁ (y 1))
      (f₁' (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x :=
    (hd1 (x 1)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : R3 => f₂ (y 2))
      (f₂' (x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
    (hd2 (x 2)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hprod := (h0.fun_mul h1).fun_mul h2
  unfold dirDerivR; rw [hprod.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]
  change f₀ (x 0) * f₁ (x 1) * (f₂' (x 2) * (b3 j) 2) +
      f₂ (x 2) * (f₀ (x 0) * (f₁' (x 1) * (b3 j) 1) + f₁ (x 1) * (f₀' (x 0) * (b3 j) 0)) = _
  simp only [hb3_coord]; fin_cases j <;> simp <;> ring

private lemma dfc_helmOpR_smul {k : ℝ} (c : ℝ) {g : R3 → ℝ}
    (hg : ContDiff ℝ 2 g) (x : R3) :
    helmOpR k (fun y => c * g y) x = c * helmOpR k g x := by
  unfold helmOpR; rw [laplacianR_const_mul hg x]; ring

lemma norm_embH1_topFaceHelmProp_le {L k : ℝ} (hL : 0 < L) (hk : 0 ≤ k) {n₁ n₂ : ℕ}
    (hprop : wgTransFreq L n₁ n₂ ^ 2 ≤ k ^ 2) :
    ‖embH1 L hL (topFaceHelmProp L k n₁ n₂)
      ((contDiff_topFaceHelmProp L k n₁ n₂).of_le (by norm_num))‖ ≤
      (2 * Real.sqrt L) * (1 + k) := by
  have hsq := norm_embH1_sq_eq hL ((contDiff_topFaceHelmProp L k n₁ n₂).of_le (by norm_num))
  set ω := wgPropFreq L k n₁ n₂
  set α₁ := Real.pi * ((n₁ : ℝ) + 1) / L
  set α₂ := Real.pi * ((n₂ : ℝ) + 1) / L
  have hμ2 := wgTransFreq_sq L n₁ n₂
  have hω2 : ω ^ 2 = k ^ 2 - wgTransFreq L n₁ n₂ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hprop)
  have hsum_freq : ω ^ 2 + α₁ ^ 2 + α₂ ^ 2 = k ^ 2 := by linarith
  have hd0 : ∀ t, HasDerivAt (fun s => Real.sin (ω * (s + L / 2)))
      (ω * Real.cos (ω * (t + L / 2))) t := fun t => by
    have h1 : HasDerivAt (fun s => ω * (s + L / 2)) ω t := by
      simpa using ((hasDerivAt_id t).add_const (L / 2)).const_mul ω
    exact h1.sin.congr_deriv (by ring)
  have hpt : ∀ x ∈ boxSetND b3 L,
      topFaceHelmProp L k n₁ n₂ x ^ 2 +
        ∑ j : Fin 3, dirDerivR b3 j (topFaceHelmProp L k n₁ n₂) x ^ 2 ≤
        (2 / L) ^ 2 * (1 + k ^ 2) := fun x _ => by
    rw [Fin.sum_univ_three]
    have hd_val := fun j => dfc_dirDerivR_sep3 hd0 (dirSine1D_hasDerivAt_first L n₁)
      (dirSine1D_hasDerivAt_first L n₂) j x
    change topFaceHelmProp L k n₁ n₂ x ^ 2 +
      (dirDerivR b3 0 (fun y => Real.sin (ω * (y 0 + L / 2)) * dirSine1D L n₁ (y 1) *
          dirSine1D L n₂ (y 2)) x ^ 2 +
       dirDerivR b3 1 (fun y => Real.sin (ω * (y 0 + L / 2)) * dirSine1D L n₁ (y 1) *
          dirSine1D L n₂ (y 2)) x ^ 2 +
       dirDerivR b3 2 (fun y => Real.sin (ω * (y 0 + L / 2)) * dirSine1D L n₁ (y 1) *
          dirSine1D L n₂ (y 2)) x ^ 2) ≤ _
    rw [hd_val 0, hd_val 1, hd_val 2]
    have hb0 : topFaceHelmProp L k n₁ n₂ x ^ 2 ≤ (2 / L) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_topFaceHelmProp_le hL n₁ n₂ x) 2
    have h1_le : (ω * Real.cos (ω * (x 0 + L / 2)) * dirSine1D L n₁ (x 1) *
        dirSine1D L n₂ (x 2)) ^ 2 ≤ (2 / L) ^ 2 * ω ^ 2 := by
      have ha : |ω * Real.cos (ω * (x 0 + L / 2)) * dirSine1D L n₁ (x 1) *
          dirSine1D L n₂ (x 2)| ≤ (2 / L) * ω := by
        have hω_nn : 0 ≤ ω := Real.sqrt_nonneg _
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hω_nn]
        calc ω * |Real.cos _| * |dirSine1D L n₁ (x 1)| * |dirSine1D L n₂ (x 2)|
            ≤ ω * 1 * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
                hω_nn) (abs_dirSine1D_le hL n₁ _) (abs_nonneg _) (by positivity))
                (abs_dirSine1D_le hL n₂ _) (abs_nonneg _) (by positivity)
          _ = (2 / L) * ω := by rw [mul_one, mul_assoc, Real.mul_self_sqrt (by positivity)]; ring
      rw [← sq_abs]
      calc _ ≤ ((2 / L) * ω) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
        _ = (2 / L) ^ 2 * ω ^ 2 := by ring
    have h2_le : (Real.sin (ω * (x 0 + L / 2)) * (Real.sqrt (2 / L) * α₁ *
        Real.cos (Real.pi * ((n₁ : ℝ) + 1) * (x 1 + L / 2) / L)) * dirSine1D L n₂ (x 2)) ^ 2 ≤
        (2 / L) ^ 2 * α₁ ^ 2 := by
      have ha : |Real.sin (ω * (x 0 + L / 2)) * (Real.sqrt (2 / L) * α₁ *
          Real.cos (Real.pi * ((n₁ : ℝ) + 1) * (x 1 + L / 2) / L)) * dirSine1D L n₂ (x 2)| ≤
          (2 / L) * α₁ := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (by positivity : 0 ≤ α₁)]
        calc _ ≤ 1 * (Real.sqrt (2 / L) * α₁ * 1) * Real.sqrt (2 / L) :=
              mul_le_mul (mul_le_mul (Real.abs_sin_le_one _)
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
                (by positivity) zero_le_one) (abs_dirSine1D_le hL n₂ _)
                (abs_nonneg _) (by positivity)
          _ = (2 / L) * α₁ := by
              rw [one_mul, mul_one, mul_comm (Real.sqrt (2 / L)) α₁, mul_assoc,
                Real.mul_self_sqrt (by positivity)]; ring
      rw [← sq_abs]
      calc _ ≤ ((2 / L) * α₁) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
        _ = (2 / L) ^ 2 * α₁ ^ 2 := by ring
    have h3_le : (Real.sin (ω * (x 0 + L / 2)) * dirSine1D L n₁ (x 1) * (Real.sqrt (2 / L) * α₂ *
        Real.cos (Real.pi * ((n₂ : ℝ) + 1) * (x 2 + L / 2) / L))) ^ 2 ≤
        (2 / L) ^ 2 * α₂ ^ 2 := by
      have ha : |Real.sin (ω * (x 0 + L / 2)) * dirSine1D L n₁ (x 1) * (Real.sqrt (2 / L) * α₂ *
          Real.cos (Real.pi * ((n₂ : ℝ) + 1) * (x 2 + L / 2) / L))| ≤ (2 / L) * α₂ := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (by positivity : 0 ≤ α₂)]
        calc _ ≤ 1 * Real.sqrt (2 / L) * (Real.sqrt (2 / L) * α₂ * 1) :=
              mul_le_mul (mul_le_mul (Real.abs_sin_le_one _) (abs_dirSine1D_le hL n₁ _)
                (abs_nonneg _) zero_le_one)
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
                (by positivity) (by positivity)
          _ = (2 / L) * α₂ := by
              rw [one_mul, mul_one, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
      rw [← sq_abs]
      calc _ ≤ ((2 / L) * α₂) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
        _ = (2 / L) ^ 2 * α₂ ^ 2 := by ring
    nlinarith
  have hi_f := integrableOn_boxSetND_of_continuousR b3 L
    (f := fun x => topFaceHelmProp L k n₁ n₂ x ^ 2)
    ((contDiff_topFaceHelmProp L k n₁ n₂).continuous.pow 2)
  have hi_d : ∀ j : Fin 3, IntegrableOn (fun x => dirDerivR b3 j (topFaceHelmProp L k n₁ n₂) x ^ 2)
      (boxSetND b3 L) volume := fun j =>
    integrableOn_boxSetND_of_continuousR b3 L
      (((ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
        (((contDiff_topFaceHelmProp L k n₁ n₂).of_le
          (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuous_fderiv one_ne_zero)).pow 2)
  have htot : ‖embH1 L hL (topFaceHelmProp L k n₁ n₂)
      ((contDiff_topFaceHelmProp L k n₁ n₂).of_le (by norm_num))‖ ^ 2 ≤
      ((2 * Real.sqrt L) * (1 + k)) ^ 2 := by
    rw [hsq, ← sl_integral_finset_sum Finset.univ (fun j _ => hi_d j),
      ← integral_add hi_f (sl_integrable_finset_sum Finset.univ (fun j _ => hi_d j))]
    have hi_sum : IntegrableOn (fun x => topFaceHelmProp L k n₁ n₂ x ^ 2 +
        ∑ j : Fin 3, dirDerivR b3 j (topFaceHelmProp L k n₁ n₂) x ^ 2) (boxSetND b3 L) volume :=
      hi_f.add (sl_integrable_finset_sum Finset.univ (fun j _ => hi_d j))
    refine (MeasureTheory.setIntegral_mono_on hi_sum
      (integrableOn_boxSetND_of_continuousR b3 L
        (f := fun _ => (2 / L) ^ 2 * (1 + k ^ 2)) continuous_const)
      (measurableSet_boxSetND b3 L) hpt).trans ?_
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
      volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
    have h1 : L ^ 3 * ((2 / L) ^ 2 * (1 + k ^ 2)) = 4 * L * (1 + k ^ 2) := by
      field_simp [hL.ne']; ring
    rw [h1, mul_pow, mul_pow, Real.sq_sqrt hL.le]
    nlinarith
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt htot).trans_eq (Real.sqrt_sq (by positivity)))

/-- `H¹(Q_L)` norm bound for evanescent top-face mode `topFaceHelmEvan`. -/
lemma norm_embH1_topFaceHelmEvan_le {L k : ℝ} (hL : 0 < L) {n₁ n₂ : ℕ}
    (hevan : k ^ 2 ≤ wgTransFreq L n₁ n₂ ^ 2) :
    ‖embH1 L hL (topFaceHelmEvan L k n₁ n₂)
      ((contDiff_topFaceHelmEvan L k n₁ n₂).of_le (by norm_num))‖ ≤
      (4 * Real.sqrt L) * (1 + wgTransFreq L n₁ n₂) * Real.exp (wgEvanFreq L k n₁ n₂ * L) := by
  have hsq := norm_embH1_sq_eq hL ((contDiff_topFaceHelmEvan L k n₁ n₂).of_le (by norm_num))
  set γ := wgEvanFreq L k n₁ n₂
  set μ := wgTransFreq L n₁ n₂
  set α₁ := Real.pi * ((n₁ : ℝ) + 1) / L
  set α₂ := Real.pi * ((n₂ : ℝ) + 1) / L
  have hμ_pos : 0 < μ := wgTransFreq_pos hL n₁ n₂
  have hγ2 : γ ^ 2 = μ ^ 2 - k ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hevan)
  have hμ2 := wgTransFreq_sq L n₁ n₂
  have hd0 : ∀ t, HasDerivAt (fun s => Real.sinh (γ * (s + L / 2)))
      (γ * Real.cosh (γ * (t + L / 2))) t := fun t => by
    have h1 : HasDerivAt (fun s => γ * (s + L / 2)) γ t := by
      simpa using ((hasDerivAt_id t).add_const (L / 2)).const_mul γ
    exact h1.sinh.congr_deriv (by ring)
  have hpt : ∀ x ∈ boxSetND b3 L,
      topFaceHelmEvan L k n₁ n₂ x ^ 2 +
        ∑ j : Fin 3, dirDerivR b3 j (topFaceHelmEvan L k n₁ n₂) x ^ 2 ≤
        (2 / L) ^ 2 * (1 + 2 * μ ^ 2) * Real.exp (γ * L) ^ 2 := fun x hx => by
    have hxcl := dfh_boxSetND_subset_closedBox3 hx
    have hx0 := dfh_mem_closedBox3_coord hxcl 0
    have hγ_nn : 0 ≤ γ := Real.sqrt_nonneg _
    have harg_nn : 0 ≤ γ * (x 0 + L / 2) := mul_nonneg hγ_nn (by linarith [hx0.1])
    have harg_le : γ * (x 0 + L / 2) ≤ γ * L :=
      mul_le_mul_of_nonneg_left (by linarith [hx0.2]) hγ_nn
    have hcosh : |Real.cosh (γ * (x 0 + L / 2))| ≤ Real.exp (γ * L) := by
      rw [abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
      have h1 := Real.exp_le_exp.mpr harg_le
      have h2 := Real.exp_le_exp.mpr (show -(γ * (x 0 + L / 2)) ≤ γ * L by linarith)
      linarith
    have hsinh : |Real.sinh (γ * (x 0 + L / 2))| ≤ Real.exp (γ * L) := by
      rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr harg_nn), Real.sinh_eq]
      have h1 := Real.exp_le_exp.mpr harg_le
      linarith [Real.exp_pos (γ * L), Real.exp_pos (-(γ * (x 0 + L / 2)))]
    rw [Fin.sum_univ_three]
    have hd_val := fun j => dfc_dirDerivR_sep3 hd0 (dirSine1D_hasDerivAt_first L n₁)
      (dirSine1D_hasDerivAt_first L n₂) j x
    change topFaceHelmEvan L k n₁ n₂ x ^ 2 +
      (dirDerivR b3 0 (fun y => Real.sinh (γ * (y 0 + L / 2)) * dirSine1D L n₁ (y 1) *
          dirSine1D L n₂ (y 2)) x ^ 2 +
       dirDerivR b3 1 (fun y => Real.sinh (γ * (y 0 + L / 2)) * dirSine1D L n₁ (y 1) *
          dirSine1D L n₂ (y 2)) x ^ 2 +
       dirDerivR b3 2 (fun y => Real.sinh (γ * (y 0 + L / 2)) * dirSine1D L n₁ (y 1) *
          dirSine1D L n₂ (y 2)) x ^ 2) ≤ _
    rw [hd_val 0, hd_val 1, hd_val 2]
    have hb0 : topFaceHelmEvan L k n₁ n₂ x ^ 2 ≤ (2 / L) ^ 2 * Real.exp (γ * L) ^ 2 := by
      rw [← sq_abs]
      calc _ ≤ ((2 / L) * Real.exp (γ * L)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_topFaceHelmEvan_le hL n₁ n₂ hxcl) 2
        _ = (2 / L) ^ 2 * Real.exp (γ * L) ^ 2 := by ring
    have h1_le : (γ * Real.cosh (γ * (x 0 + L / 2)) * dirSine1D L n₁ (x 1) *
        dirSine1D L n₂ (x 2)) ^ 2 ≤ (2 / L) ^ 2 * γ ^ 2 * Real.exp (γ * L) ^ 2 := by
      have ha : |γ * Real.cosh (γ * (x 0 + L / 2)) * dirSine1D L n₁ (x 1) *
          dirSine1D L n₂ (x 2)| ≤ (2 / L) * γ * Real.exp (γ * L) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hγ_nn]
        calc γ * |Real.cosh _| * |dirSine1D L n₁ (x 1)| * |dirSine1D L n₂ (x 2)|
            ≤ γ * Real.exp (γ * L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hcosh hγ_nn)
                (abs_dirSine1D_le hL n₁ _) (abs_nonneg _) (by positivity))
                (abs_dirSine1D_le hL n₂ _) (abs_nonneg _) (by positivity)
          _ = (2 / L) * γ * Real.exp (γ * L) := by
              rw [mul_assoc (γ * Real.exp (γ * L)), Real.mul_self_sqrt (by positivity)]; ring
      rw [← sq_abs]
      calc _ ≤ ((2 / L) * γ * Real.exp (γ * L)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
        _ = _ := by ring
    have h2_le : (Real.sinh (γ * (x 0 + L / 2)) * (Real.sqrt (2 / L) * α₁ *
        Real.cos (Real.pi * ((n₁ : ℝ) + 1) * (x 1 + L / 2) / L)) * dirSine1D L n₂ (x 2)) ^ 2 ≤
        (2 / L) ^ 2 * α₁ ^ 2 * Real.exp (γ * L) ^ 2 := by
      have ha : |Real.sinh (γ * (x 0 + L / 2)) * (Real.sqrt (2 / L) * α₁ *
          Real.cos (Real.pi * ((n₁ : ℝ) + 1) * (x 1 + L / 2) / L)) * dirSine1D L n₂ (x 2)| ≤
          (2 / L) * α₁ * Real.exp (γ * L) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (by positivity : 0 ≤ α₁)]
        calc _ ≤ Real.exp (γ * L) * (Real.sqrt (2 / L) * α₁ * 1) * Real.sqrt (2 / L) :=
              mul_le_mul (mul_le_mul hsinh
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
                (by positivity) (Real.exp_pos _).le) (abs_dirSine1D_le hL n₂ _)
                (abs_nonneg _) (by positivity)
          _ = (2 / L) * α₁ * Real.exp (γ * L) := by
              rw [mul_one, mul_comm (Real.sqrt (2 / L)) α₁, mul_assoc (Real.exp _),
                mul_assoc α₁, Real.mul_self_sqrt (by positivity)]; ring
      rw [← sq_abs]
      calc _ ≤ ((2 / L) * α₁ * Real.exp (γ * L)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
        _ = _ := by ring
    have h3_le : (Real.sinh (γ * (x 0 + L / 2)) * dirSine1D L n₁ (x 1) * (Real.sqrt (2 / L) * α₂ *
        Real.cos (Real.pi * ((n₂ : ℝ) + 1) * (x 2 + L / 2) / L))) ^ 2 ≤
        (2 / L) ^ 2 * α₂ ^ 2 * Real.exp (γ * L) ^ 2 := by
      have ha : |Real.sinh (γ * (x 0 + L / 2)) * dirSine1D L n₁ (x 1) * (Real.sqrt (2 / L) * α₂ *
          Real.cos (Real.pi * ((n₂ : ℝ) + 1) * (x 2 + L / 2) / L))| ≤
          (2 / L) * α₂ * Real.exp (γ * L) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (by positivity : 0 ≤ α₂)]
        calc _ ≤ Real.exp (γ * L) * Real.sqrt (2 / L) * (Real.sqrt (2 / L) * α₂ * 1) :=
              mul_le_mul (mul_le_mul hsinh (abs_dirSine1D_le hL n₁ _) (abs_nonneg _)
                (Real.exp_pos _).le)
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
                (by positivity) (by positivity)
          _ = (2 / L) * α₂ * Real.exp (γ * L) := by
              rw [mul_one, mul_assoc (Real.exp _), ← mul_assoc (Real.sqrt (2 / L)),
                Real.mul_self_sqrt (by positivity)]; ring
      rw [← sq_abs]
      calc _ ≤ ((2 / L) * α₂ * Real.exp (γ * L)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
        _ = _ := by ring
    have hγ2_le : γ ^ 2 ≤ μ ^ 2 := by linarith [sq_nonneg k]
    have hα_sum : α₁ ^ 2 + α₂ ^ 2 = μ ^ 2 := by linarith [hμ2]
    have hfac_nn : 0 ≤ (2 / L) ^ 2 * Real.exp (γ * L) ^ 2 := by positivity
    nlinarith only [hb0, h1_le, h2_le, h3_le, hγ2_le, hα_sum, hfac_nn]
  have hi_f := integrableOn_boxSetND_of_continuousR b3 L
    (f := fun x => topFaceHelmEvan L k n₁ n₂ x ^ 2)
    ((contDiff_topFaceHelmEvan L k n₁ n₂).continuous.pow 2)
  have hi_d : ∀ j : Fin 3, IntegrableOn (fun x => dirDerivR b3 j (topFaceHelmEvan L k n₁ n₂) x ^ 2)
      (boxSetND b3 L) volume := fun j =>
    integrableOn_boxSetND_of_continuousR b3 L
      (((ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
        (((contDiff_topFaceHelmEvan L k n₁ n₂).of_le
          (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuous_fderiv one_ne_zero)).pow 2)
  have htot : ‖embH1 L hL (topFaceHelmEvan L k n₁ n₂)
      ((contDiff_topFaceHelmEvan L k n₁ n₂).of_le (by norm_num))‖ ^ 2 ≤
      ((4 * Real.sqrt L) * (1 + μ) * Real.exp (γ * L)) ^ 2 := by
    rw [hsq, ← sl_integral_finset_sum Finset.univ (fun j _ => hi_d j),
      ← integral_add hi_f (sl_integrable_finset_sum Finset.univ (fun j _ => hi_d j))]
    have hi_sum : IntegrableOn (fun x => topFaceHelmEvan L k n₁ n₂ x ^ 2 +
        ∑ j : Fin 3, dirDerivR b3 j (topFaceHelmEvan L k n₁ n₂) x ^ 2) (boxSetND b3 L) volume :=
      hi_f.add (sl_integrable_finset_sum Finset.univ (fun j _ => hi_d j))
    refine (MeasureTheory.setIntegral_mono_on hi_sum
      (integrableOn_boxSetND_of_continuousR b3 L
        (f := fun _ => (2 / L) ^ 2 * (1 + 2 * μ ^ 2) * Real.exp (γ * L) ^ 2) continuous_const)
      (measurableSet_boxSetND b3 L) hpt).trans ?_
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
      volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
    have h1 : L ^ 3 * ((2 / L) ^ 2 * (1 + 2 * μ ^ 2) * Real.exp (γ * L) ^ 2) =
        4 * L * (1 + 2 * μ ^ 2) * Real.exp (γ * L) ^ 2 := by field_simp [hL.ne']; ring
    rw [h1, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hL.le]
    have hμ_nn : 0 ≤ μ := hμ_pos.le
    have hE2 : 0 ≤ L * Real.exp (γ * L) ^ 2 := by positivity
    nlinarith only [hμ_nn, hE2, sq_nonneg μ]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt htot).trans_eq (Real.sqrt_sq (by positivity)))

/-- Exact coordinate formula for `gradR3 (topFaceHelmProp L k n₁ n₂) x j`. -/
lemma gradR3_topFaceHelmProp_apply (L k : ℝ) (n₁ n₂ : ℕ) (x : R3) (j : Fin 3) :
    gradR3 (topFaceHelmProp L k n₁ n₂) x j =
      match j with
      | 0 => wgPropFreq L k n₁ n₂ * Real.cos (wgPropFreq L k n₁ n₂ * (x 0 + L / 2)) *
          dirSine1D L n₁ (x 1) * dirSine1D L n₂ (x 2)
      | 1 => Real.sin (wgPropFreq L k n₁ n₂ * (x 0 + L / 2)) *
          (Real.sqrt (2 / L) * (Real.pi * ((n₁ : ℝ) + 1) / L) *
            Real.cos (Real.pi * ((n₁ : ℝ) + 1) * (x 1 + L / 2) / L)) * dirSine1D L n₂ (x 2)
      | 2 => Real.sin (wgPropFreq L k n₁ n₂ * (x 0 + L / 2)) *
          dirSine1D L n₁ (x 1) *
          (Real.sqrt (2 / L) * (Real.pi * ((n₂ : ℝ) + 1) / L) *
            Real.cos (Real.pi * ((n₂ : ℝ) + 1) * (x 2 + L / 2) / L)) := by
  have hd0 : ∀ t, HasDerivAt (fun s => Real.sin (wgPropFreq L k n₁ n₂ * (s + L / 2)))
      (wgPropFreq L k n₁ n₂ * Real.cos (wgPropFreq L k n₁ n₂ * (t + L / 2))) t := fun t => by
    have h1 : HasDerivAt (fun s => wgPropFreq L k n₁ n₂ * (s + L / 2))
        (wgPropFreq L k n₁ n₂) t := by
      simpa using ((hasDerivAt_id t).add_const (L / 2)).const_mul (wgPropFreq L k n₁ n₂)
    exact h1.sin.congr_deriv (by ring)
  have hval := dfc_dirDerivR_sep3 hd0 (dirSine1D_hasDerivAt_first L n₁)
    (dirSine1D_hasDerivAt_first L n₂) j x
  have heq : gradR3 (topFaceHelmProp L k n₁ n₂) x j =
      dirDerivR b3 j (topFaceHelmProp L k n₁ n₂) x := by
    unfold gradR3 gradVec dirDerivR
    simp [b3, EuclideanSpace.basisFun_apply]
  rw [heq]; exact hval

/-- Exact coordinate formula for `gradR3 (topFaceHelmEvan L k n₁ n₂) x j`. -/
lemma gradR3_topFaceHelmEvan_apply (L k : ℝ) (n₁ n₂ : ℕ) (x : R3) (j : Fin 3) :
    gradR3 (topFaceHelmEvan L k n₁ n₂) x j =
      match j with
      | 0 => wgEvanFreq L k n₁ n₂ * Real.cosh (wgEvanFreq L k n₁ n₂ * (x 0 + L / 2)) *
          dirSine1D L n₁ (x 1) * dirSine1D L n₂ (x 2)
      | 1 => Real.sinh (wgEvanFreq L k n₁ n₂ * (x 0 + L / 2)) *
          (Real.sqrt (2 / L) * (Real.pi * ((n₁ : ℝ) + 1) / L) *
            Real.cos (Real.pi * ((n₁ : ℝ) + 1) * (x 1 + L / 2) / L)) * dirSine1D L n₂ (x 2)
      | 2 => Real.sinh (wgEvanFreq L k n₁ n₂ * (x 0 + L / 2)) *
          dirSine1D L n₁ (x 1) *
          (Real.sqrt (2 / L) * (Real.pi * ((n₂ : ℝ) + 1) / L) *
            Real.cos (Real.pi * ((n₂ : ℝ) + 1) * (x 2 + L / 2) / L)) := by
  have hd0 : ∀ t, HasDerivAt (fun s => Real.sinh (wgEvanFreq L k n₁ n₂ * (s + L / 2)))
      (wgEvanFreq L k n₁ n₂ * Real.cosh (wgEvanFreq L k n₁ n₂ * (t + L / 2))) t := fun t => by
    have h1 : HasDerivAt (fun s => wgEvanFreq L k n₁ n₂ * (s + L / 2))
        (wgEvanFreq L k n₁ n₂) t := by
      simpa using ((hasDerivAt_id t).add_const (L / 2)).const_mul (wgEvanFreq L k n₁ n₂)
    exact h1.sinh.congr_deriv (by ring)
  have hval := dfc_dirDerivR_sep3 hd0 (dirSine1D_hasDerivAt_first L n₁)
    (dirSine1D_hasDerivAt_first L n₂) j x
  have heq : gradR3 (topFaceHelmEvan L k n₁ n₂) x j =
      dirDerivR b3 j (topFaceHelmEvan L k n₁ n₂) x := by
    unfold gradR3 gradVec dirDerivR
    simp [b3, EuclideanSpace.basisFun_apply]
  rw [heq]; exact hval

/-- `k`-independent prefactor for propagating `m = 1` bilinear convection-Helmholtz DtN bound. -/
noncomputable def dfConvPropLinConst (L M_A M_q : ℝ) (N : ℕ) : ℝ :=
  let C_R : ℝ := max (2 / L) (2 * Real.sqrt L)
  (16 * C_R ^ 2 / (convHelmRadiusPolyCoeff L M_A M_q N) ^ 2 +
    4 * convHelmRemPolyCoeff L M_A M_q N 1 * (2 * C_R) ^ 2) * (2 * Real.sqrt L)

lemma dfConvPropLinConst_nonneg {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (N : ℕ) : 0 ≤ dfConvPropLinConst L M_A M_q N := by
  unfold dfConvPropLinConst
  have := convHelmRadiusPolyCoeff_pos (L := L) hMA hMq N
  have := convHelmRemPolyCoeff_nonneg (L := L) hMA hMq N 1
  positivity

/-- **Propagating `m = 1` Bilinear Disjoint-Face Bound (`O((1 + k)⁷ δ^{1/3})`):**
Specializes `dfConvHelm_multilinear_bound_of_DtN` at `m = 1` to two propagating top-face modes
and one propagating bottom-face test. -/
lemma dfConvHelm_bilinear_prop_bound
    {L M_A M_q k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    {N : ℕ} (hN1 : 1 ≤ N)
    {A B : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
      |weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hp1 : wgTransFreq L a₁ b₁ ^ 2 ≤ k ^ 2)
    (hp2 : wgTransFreq L a₂ b₂ ^ 2 ≤ k ^ 2)
    (hp3 : wgTransFreq L a₃ b₃ ^ 2 ≤ k ^ 2) :
    let g₁ := topFaceHelmProp L k a₁ b₁
    let g₂ := topFaceHelmProp L k a₂ b₂
    let h := botFaceHelmProp L k a₃ b₃
    |∫ x in boxSetND b3 L, h x *
        ((g₂ x * ⟪A 1 x - B 1 x, gradR3 g₁ x⟫_ℝ + g₁ x * ⟪A 1 x - B 1 x, gradR3 g₂ x⟫_ℝ) +
          2 * (q 2 x - p 2 x) * (g₁ x * g₂ x))| ≤
      dfConvPropLinConst L M_A M_q N * (1 + k) ^ 7 * δ ^ ((1 : ℝ) / 3) := by
  intro g₁ g₂ h
  have hk_nn : 0 ≤ k := hk.1.le
  have h1k : (1 : ℝ) ≤ 1 + k := by linarith
  set C_R : ℝ := max (2 / L) (2 * Real.sqrt L)
  have hCR_pos : 0 < C_R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set R_g : ℝ := C_R * (1 + k)
  have hRg_pos : 0 < R_g := by positivity
  set r_c : ℝ := convHelmRadius L M_A M_q N k
  have hrc_pos : 0 < r_c := convHelmRadius_pos hMA hMq N
  have hrc_le1 : r_c ≤ 1 := (convHelmRadius_le_one_sixteenth hMA hMq N).trans (by norm_num)
  have hδ13_pos : 0 < δ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hδ_pos _
  have hδ13_le1 : δ ^ ((1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hδ_pos.le hδ_le1 (by norm_num)
  set ε : ℝ := (r_c / (2 * R_g)) * δ ^ ((1 : ℝ) / 3)
  have hε_pos : 0 < ε := by positivity
  have hsmall : ε * ((1 : ℕ) + 1 : ℝ) * R_g ≤ r_c := by
    have heq : ε * ((1 : ℕ) + 1 : ℝ) * R_g = r_c * δ ^ ((1 : ℝ) / 3) := by
      dsimp only [ε]; push_cast; field_simp [hRg_pos.ne']; ring
    rw [heq]; exact mul_le_of_le_one_right hrc_pos.le hδ13_le1
  let gs : Fin 2 → R3 → ℝ := ![g₁, g₂]
  have hgs_cd : ∀ i : Fin 2, ContDiff ℝ 2 (gs i) := fun i => by
    fin_cases i
    · exact contDiff_topFaceHelmProp L k a₁ b₁
    · exact contDiff_topFaceHelmProp L k a₂ b₂
  have hgs_top : ∀ i : Fin 2, VanishesOffTopFace L (gs i) := fun i => by
    fin_cases i
    · exact topFaceHelmProp_vanishesOffTopFace hL a₁ b₁
    · exact topFaceHelmProp_vanishesOffTopFace hL a₂ b₂
  have hgs_helm : ∀ i : Fin 2, ∀ x ∈ closedBox3 L, helmOpR k (gs i) x = 0 := fun i x _ => by
    fin_cases i
    · exact helmOpR_topFaceHelmProp_eq_zero hp1 x
    · exact helmOpR_topFaceHelmProp_eq_zero hp2 x
  have hgs_norm : ∀ i : Fin 2,
      (∀ x ∈ closedBox3 L, |gs i x| ≤ R_g) ∧
      ‖h1GradLp L (embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num)))‖ ≤ R_g := fun i => by
    constructor
    · intro x _
      have h1 : |gs i x| ≤ 2 / L := by
        fin_cases i
        · exact abs_topFaceHelmProp_le hL a₁ b₁ x
        · exact abs_topFaceHelmProp_le hL a₂ b₂ x
      exact h1.trans ((le_max_left _ _).trans (le_mul_of_one_le_right hCR_pos.le h1k))
    · have h1 : ‖embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num))‖ ≤
          (2 * Real.sqrt L) * (1 + k) := by
        fin_cases i
        · exact norm_embH1_topFaceHelmProp_le hL hk_nn hp1
        · exact norm_embH1_topFaceHelmProp_le hL hk_nn hp2
      exact (dfc_h1_grad_norm_le L _).trans
        (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hm1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩
  have hbd := dfConvHelm_multilinear_bound_of_DtN hL hk hMA hMq hRg_pos.le hε_pos hδ_pos.le hm1
    hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b (fun _ h1 h2 => by omega) (fun _ h1 h2 => by omega)
    hDtN gs hgs_cd hgs_top hgs_helm hgs_norm h (contDiff_botFaceHelmProp L k a₃ b₃)
    (botFaceHelmProp_vanishesOffBotFace hL a₃ b₃) (fun x _ => helmOpR_botFaceHelmProp_eq_zero hp3 x)
    hsmall
  dsimp only at hbd
  have hint_eq : (∫ x in boxSetND b3 L,
      h x * ((∑ i : Fin 2,
        (∏ j ∈ Finset.univ.erase i, gs j x) * ⟪A 1 x - B 1 x, gradR3 (gs i) x⟫_ℝ) +
        ((1 : ℕ) + 1 : ℝ) * (q 2 x - p 2 x) * ∏ j : Fin 2, gs j x)) =
      ∫ x in boxSetND b3 L, h x *
        ((g₂ x * ⟪A 1 x - B 1 x, gradR3 g₁ x⟫_ℝ + g₁ x * ⟪A 1 x - B 1 x, gradR3 g₂ x⟫_ℝ) +
          2 * (q 2 x - p 2 x) * (g₁ x * g₂ x)) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [Fin.sum_univ_two, Fin.prod_univ_two]
    have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton]
    simp only [gs, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one]
    ring
  rw [hint_eq] at hbd
  refine hbd.trans ?_
  have hH1 : ‖embH1 L hL h ((contDiff_botFaceHelmProp L k a₃ b₃).of_le (by norm_num))‖ ≤
      (2 * Real.sqrt L) * (1 + k) := norm_embH1_botFaceHelmProp_le hL hk_nn hp3
  have hδ_pow : δ / (δ ^ ((1 : ℝ) / 3)) ^ 2 = δ ^ ((1 : ℝ) / 3) := by
    have h1 : (δ ^ ((1 : ℝ) / 3)) ^ 2 = δ ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]; norm_num
    calc δ / (δ ^ ((1 : ℝ) / 3)) ^ 2 = δ ^ (1 : ℝ) / δ ^ ((2 : ℝ) / 3) := by rw [h1, Real.rpow_one]
      _ = δ ^ ((1 : ℝ) - (2 : ℝ) / 3) := (Real.rpow_sub hδ_pos _ _).symm
      _ = δ ^ ((1 : ℝ) / 3) := by norm_num
  set H1h := ‖embH1 L hL h ((contDiff_botFaceHelmProp L k a₃ b₃).of_le (by norm_num))‖
  have hrc_inv : 1 / r_c ≤ (1 + k) ^ 2 / convHelmRadiusPolyCoeff L M_A M_q N := by
    have h1 := convHelmRadiusPolyCoeff_div_le hL hk_nn hMA hMq N
    have hc := convHelmRadiusPolyCoeff_pos (L := L) hMA hMq N
    rw [div_le_div_iff₀ hrc_pos hc]
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (1 + k) ^ 2)).mp h1
    linarith only [h2, show 1 * convHelmRadiusPolyCoeff L M_A M_q N =
      convHelmRadiusPolyCoeff L M_A M_q N by ring,
      show (1 + k) ^ 2 * r_c = r_c * (1 + k) ^ 2 by ring]
  have ht1 : ((2 : ℝ) ^ 2 / (((1 : ℕ).factorial : ℝ) * ε ^ 2)) * (δ * H1h) ≤
      (16 * C_R ^ 2 / (convHelmRadiusPolyCoeff L M_A M_q N) ^ 2) * (2 * Real.sqrt L) *
        (1 + k) ^ 7 * δ ^ ((1 : ℝ) / 3) := by
    have heq1 : ((2 : ℝ) ^ 2 / (((1 : ℕ).factorial : ℝ) * ε ^ 2)) * (δ * H1h) =
        16 * C_R ^ 2 * (1 + k) ^ 2 * (1 / r_c) ^ 2 * H1h * δ ^ ((1 : ℝ) / 3) := by
      have h1 : ((2 : ℝ) ^ 2 / (((1 : ℕ).factorial : ℝ) * ε ^ 2)) * (δ * H1h) =
          16 * R_g ^ 2 * (1 / r_c) ^ 2 * H1h * (δ / (δ ^ ((1 : ℝ) / 3)) ^ 2) := by
        dsimp only [ε]; simp only [Nat.factorial_one, Nat.cast_one, one_mul]
        field_simp [hrc_pos.ne', hRg_pos.ne', hδ13_pos.ne']; ring
      rw [h1, hδ_pow]; dsimp only [R_g]; ring
    rw [heq1]
    have hinv2 : (1 / r_c) ^ 2 ≤ ((1 + k) ^ 2 / convHelmRadiusPolyCoeff L M_A M_q N) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hrc_inv 2
    have hm1 := mul_le_mul hinv2 hH1 (norm_nonneg _) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ 16 * C_R ^ 2 * (1 + k) ^ 2))
      hδ13_pos.le
    have hlhs_eq : 16 * C_R ^ 2 * (1 + k) ^ 2 * (1 / r_c) ^ 2 * H1h * δ ^ ((1 : ℝ) / 3) =
        16 * C_R ^ 2 * (1 + k) ^ 2 * ((1 / r_c) ^ 2 * H1h) * δ ^ ((1 : ℝ) / 3) := by ring
    rw [hlhs_eq]; refine hm2.trans_eq ?_
    have hc_ne : convHelmRadiusPolyCoeff L M_A M_q N ≠ 0 :=
      (convHelmRadiusPolyCoeff_pos hMA hMq N).ne'
    rw [div_pow]; field_simp [hc_ne]
  have ht2 : ((2 : ℝ) ^ 2 / ((1 : ℕ).factorial : ℝ)) *
        (convHelmRemConst L M_A M_q N 1 k * (((1 : ℕ) + 1 : ℝ) * R_g) ^ 3 * H1h) * ε ≤
      (4 * convHelmRemPolyCoeff L M_A M_q N 1 * (2 * C_R) ^ 2) * (2 * Real.sqrt L) *
        (1 + k) ^ 7 * δ ^ ((1 : ℝ) / 3) := by
    have heq2 : ((2 : ℝ) ^ 2 / ((1 : ℕ).factorial : ℝ)) *
          (convHelmRemConst L M_A M_q N 1 k * (((1 : ℕ) + 1 : ℝ) * R_g) ^ 3 * H1h) * ε =
        4 * convHelmRemConst L M_A M_q N 1 k * (2 * C_R) ^ 2 * (1 + k) ^ 2 * r_c * H1h *
          δ ^ ((1 : ℝ) / 3) := by
      dsimp only [ε, R_g]; simp only [Nat.factorial_one, Nat.cast_one, div_one]
      field_simp [hCR_pos.ne', show (1 + k) ≠ 0 by linarith]; ring
    rw [heq2]
    have hrem := convHelmRemConst_le_poly hL hk_nn hMA hMq N 1
    have h1k5_7 : (1 + k) ^ 5 ≤ (1 + k) ^ 7 := pow_le_pow_right₀ h1k (by norm_num)
    have hrc_rem : convHelmRemConst L M_A M_q N 1 k * r_c ≤
        convHelmRemPolyCoeff L M_A M_q N 1 * (1 + k) ^ 2 := by
      have := convHelmRemConst_nonneg (L := L) (k := k) hMA hMq N 1
      exact (mul_le_of_le_one_right this hrc_le1).trans hrem
    have hA : 4 * convHelmRemConst L M_A M_q N 1 k * (2 * C_R) ^ 2 * (1 + k) ^ 2 * r_c * H1h ≤
        (4 * convHelmRemPolyCoeff L M_A M_q N 1 * (2 * C_R) ^ 2) * (2 * Real.sqrt L) *
          (1 + k) ^ 5 := by
      have h1 := mul_le_mul hrc_rem hH1 (norm_nonneg _)
        (mul_nonneg (convHelmRemPolyCoeff_nonneg hMA hMq N 1) (by positivity))
      have h2 := mul_le_mul_of_nonneg_left h1
        (by positivity : 0 ≤ 4 * (2 * C_R) ^ 2 * (1 + k) ^ 2)
      calc 4 * convHelmRemConst L M_A M_q N 1 k * (2 * C_R) ^ 2 * (1 + k) ^ 2 * r_c * H1h
          = 4 * (2 * C_R) ^ 2 * (1 + k) ^ 2 * (convHelmRemConst L M_A M_q N 1 k * r_c * H1h) := by
            ring
        _ ≤ 4 * (2 * C_R) ^ 2 * (1 + k) ^ 2 *
            (convHelmRemPolyCoeff L M_A M_q N 1 * (1 + k) ^ 2 * ((2 * Real.sqrt L) * (1 + k))) := h2
        _ = _ := by ring
    have hrem_nn := convHelmRemPolyCoeff_nonneg (L := L) hMA hMq N 1
    have hB : (4 * convHelmRemPolyCoeff L M_A M_q N 1 * (2 * C_R) ^ 2) * (2 * Real.sqrt L) *
          (1 + k) ^ 5 ≤
        (4 * convHelmRemPolyCoeff L M_A M_q N 1 * (2 * C_R) ^ 2) * (2 * Real.sqrt L) *
          (1 + k) ^ 7 :=
      mul_le_mul_of_nonneg_left h1k5_7 (by positivity)
    exact mul_le_mul_of_nonneg_right (hA.trans hB) hδ13_pos.le
  unfold dfConvPropLinConst
  dsimp only
  calc _ ≤ (16 * C_R ^ 2 / (convHelmRadiusPolyCoeff L M_A M_q N) ^ 2) * (2 * Real.sqrt L) *
          (1 + k) ^ 7 * δ ^ ((1 : ℝ) / 3) +
        (4 * convHelmRemPolyCoeff L M_A M_q N 1 * (2 * C_R) ^ 2) * (2 * Real.sqrt L) *
          (1 + k) ^ 7 * δ ^ ((1 : ℝ) / 3) := add_le_add ht1 ht2
    _ = _ := by ring

/-- `k`-independent prefactor for pre-scaled evanescent `(m + 1)`-linear disjoint-face bound
(valid for ALL `m ∈ Finset.Icc 1 N` and ALL `k > 0`, ready for Track I Rung 3 Part 2). -/
noncomputable def dfConvEvanLinConst (L M_A M_q : ℝ) (N m : ℕ) : ℝ :=
  let C_E : ℝ := max (2 / L) ((4 * Real.sqrt L) * (1 + 4 * (Real.pi / L)))
  let C_H : ℝ := (4 * Real.sqrt L) * (1 + 4 * ((m : ℝ) + 1) * (Real.pi / L))
  (2 : ℝ) ^ (m + 2) *
    (((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        ((((m : ℝ) + 1) * C_E) / convHelmRadiusPolyCoeff L M_A M_q N) ^ (m + 1) * C_H +
      ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * C_E) ^ (m + 1) * C_H) *
    ((m + 2).factorial : ℝ)

lemma dfConvEvanLinConst_nonneg {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (N m : ℕ) : 0 ≤ dfConvEvanLinConst L M_A M_q N m := by
  unfold dfConvEvanLinConst
  have := convHelmRadiusPolyCoeff_pos (L := L) hMA hMq N
  have := convHelmRemPolyCoeff_nonneg (L := L) hMA hMq N m
  positivity

/-- **Pre-Scaled Evanescent `(m + 1)`-Linear Disjoint-Face Bound (ALL `m ∈ Finset.Icc 1 N`,
ALL `k > 0`, Zero `k_min` Cutoff!):**
Given `m + 1` top-face evanescent modes with common decay rate `γ₁ ≤ 4 (π / L) N_idx` and a
bottom-face evanescent test with transverse frequency `≤ 4 (m + 1) (π / L) N_idx`:
$$2^{m+2} e^{-\gamma_s L} |\mathcal{I}| \le C_{\mathrm{ev}} (1 + k)^{2(m+1)}
  \exp\bigl((4\pi(m+1) + 1) N_{\mathrm{idx}}\bigr) \delta^{1/(m+2)}.$$ -/
lemma dfConvHelm_multilinear_evan_bound
    {L M_A M_q k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    {N m N_idx : ℕ} (hm : m ∈ Finset.Icc 1 N) (hN1 : 1 ≤ N_idx)
    {A B : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, A j x = B j x)
    (heqq : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
      |weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {n₁ n₂ : Fin (m + 1) → ℕ} {m₁ m₂ : ℕ} {γ₁ : ℝ}
    (hγ_i : ∀ i : Fin (m + 1), wgEvanFreq L k (n₁ i) (n₂ i) = γ₁)
    (hμ1_hi : ∀ i : Fin (m + 1), wgTransFreq L (n₁ i) (n₂ i) ≤ 4 * (N_idx : ℝ) * (Real.pi / L))
    (hγ1_hi : γ₁ ≤ 4 * (N_idx : ℝ) * (Real.pi / L))
    (hevan_f : ∀ i : Fin (m + 1), k ^ 2 ≤ wgTransFreq L (n₁ i) (n₂ i) ^ 2)
    (hevan_0 : k ^ 2 ≤ wgTransFreq L m₁ m₂ ^ 2)
    (hμ0_hi : wgTransFreq L m₁ m₂ ≤ 4 * ((m : ℝ) + 1) * (N_idx : ℝ) * (Real.pi / L)) :
    let gs := fun i : Fin (m + 1) => topFaceHelmEvan L k (n₁ i) (n₂ i)
    let h := botFaceHelmEvan L k m₁ m₂
    (2 : ℝ) ^ (m + 2) * Real.exp (-wgEvanFreq L k m₁ m₂ * L) *
      |∫ x in boxSetND b3 L,
        h x * ((∑ i : Fin (m + 1),
          (∏ j ∈ Finset.univ.erase i, gs j x) * ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ) +
          ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) * ∏ j : Fin (m + 1), gs j x)| ≤
      dfConvEvanLinConst L M_A M_q N m * (1 + k) ^ (2 * (m + 1)) *
        Real.exp ((4 * Real.pi * ((m : ℝ) + 1) + 1) * (N_idx : ℝ)) *
        δ ^ (1 / ((m : ℝ) + 2)) := by
  intro gs h
  have hk_nn : 0 ≤ k := hk.1.le
  have h1k : (1 : ℝ) ≤ 1 + k := by linarith
  have hN_ge1 : (1 : ℝ) ≤ (N_idx : ℝ) := by exact_mod_cast hN1
  set γs : ℝ := wgEvanFreq L k m₁ m₂
  set s_f : ℝ := Real.exp (-γ₁ * L)
  set s_0 : ℝ := Real.exp (-γs * L)
  have hsf_pos : 0 < s_f := Real.exp_pos _
  have hs0_pos : 0 < s_0 := Real.exp_pos _
  let fs : Fin (m + 1) → R3 → ℝ := fun i x => s_f * gs i x
  let f₀ : R3 → ℝ := fun x => s_0 * h x
  have hfs_cd : ∀ i : Fin (m + 1), ContDiff ℝ 2 (fs i) := fun i =>
    contDiff_const.mul (contDiff_topFaceHelmEvan L k (n₁ i) (n₂ i))
  have hf0_cd : ContDiff ℝ 2 f₀ := contDiff_const.mul (contDiff_botFaceHelmEvan L k m₁ m₂)
  have hfs_top : ∀ i : Fin (m + 1), VanishesOffTopFace L (fs i) := fun i x hx => by
    dsimp only [fs, gs]; rw [topFaceHelmEvan_vanishesOffTopFace hL (n₁ i) (n₂ i) x hx, mul_zero]
  have hf0_bot : VanishesOffBotFace L f₀ := fun x hx => by
    dsimp only [f₀, h]; rw [botFaceHelmEvan_vanishesOffBotFace hL m₁ m₂ x hx, mul_zero]
  have hfs_helm : ∀ i : Fin (m + 1), ∀ x ∈ closedBox3 L, helmOpR k (fs i) x = 0 := fun i x _ => by
    dsimp only [fs]
    rw [dfc_helmOpR_smul s_f (contDiff_topFaceHelmEvan L k (n₁ i) (n₂ i)) x,
      helmOpR_topFaceHelmEvan_eq_zero (hevan_f i) x, mul_zero]
  have hf0_helm : ∀ x ∈ closedBox3 L, helmOpR k f₀ x = 0 := fun x _ => by
    dsimp only [f₀]
    rw [dfc_helmOpR_smul s_0 (contDiff_botFaceHelmEvan L k m₁ m₂) x,
      helmOpR_botFaceHelmEvan_eq_zero hevan_0 x, mul_zero]
  set C_E : ℝ := max (2 / L) ((4 * Real.sqrt L) * (1 + 4 * (Real.pi / L)))
  have hCE_pos : 0 < C_E := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set R_g : ℝ := C_E * (N_idx : ℝ)
  have hRg_pos : 0 < R_g := by positivity
  set C_H : ℝ := (4 * Real.sqrt L) * (1 + 4 * ((m : ℝ) + 1) * (Real.pi / L))
  have hCH_pos : 0 < C_H := by positivity
  have hfs_norm : ∀ i : Fin (m + 1),
      (∀ x ∈ closedBox3 L, |fs i x| ≤ R_g) ∧
      ‖h1GradLp L (embH1 L hL (fs i) ((hfs_cd i).of_le (by norm_num)))‖ ≤ R_g := fun i => by
    constructor
    · intro x hx
      dsimp only [fs, gs]
      rw [abs_mul, abs_of_pos hsf_pos]
      have h1 := abs_topFaceHelmEvan_le (k := k) hL (n₁ i) (n₂ i) hx
      rw [hγ_i i] at h1
      have h2 : s_f * |topFaceHelmEvan L k (n₁ i) (n₂ i) x| ≤ 2 / L := by
        calc s_f * |topFaceHelmEvan L k (n₁ i) (n₂ i) x|
            ≤ s_f * ((2 / L) * Real.exp (γ₁ * L)) := mul_le_mul_of_nonneg_left h1 hsf_pos.le
          _ = (2 / L) * (Real.exp (-γ₁ * L) * Real.exp (γ₁ * L)) := by dsimp only [s_f]; ring
          _ = 2 / L := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
      exact h2.trans ((le_max_left _ _).trans (le_mul_of_one_le_right hCE_pos.le hN_ge1))
    · have hsc : ‖embH1 L hL (fs i) ((hfs_cd i).of_le (by norm_num))‖ =
          s_f * ‖embH1 L hL (gs i) ((contDiff_topFaceHelmEvan L k (n₁ i) (n₂ i)).of_le
            (by norm_num))‖ := by
        have hsq1 := norm_embH1_sq_eq hL ((hfs_cd i).of_le (by norm_num))
        have hsq2 := norm_embH1_sq_eq hL ((contDiff_topFaceHelmEvan L k (n₁ i) (n₂ i)).of_le
          (by norm_num))
        have hsq_eq : ‖embH1 L hL (fs i) ((hfs_cd i).of_le (by norm_num))‖ ^ 2 =
            (s_f * ‖embH1 L hL (gs i) ((contDiff_topFaceHelmEvan L k (n₁ i) (n₂ i)).of_le
              (by norm_num))‖) ^ 2 := by
          rw [mul_pow, hsq1, hsq2, mul_add, Finset.mul_sum]
          congr 1
          · rw [← integral_const_mul]
            exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
              dsimp only [fs]; ring)
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [← integral_const_mul]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            have hd : dirDerivR b3 j (fs i) x = s_f * dirDerivR b3 j (gs i) x := by
              change fderiv ℝ (fun y => s_f * gs i y) x (b3 j) = s_f * fderiv ℝ (gs i) x (b3 j)
              rw [fderiv_const_mul ((contDiff_topFaceHelmEvan L k (n₁ i) (n₂ i)).differentiable
                (by norm_num) x), smul_apply, smul_eq_mul]
            dsimp only; rw [hd]; ring
        exact (Real.sqrt_sq (norm_nonneg _)).symm.trans
          ((congrArg Real.sqrt hsq_eq).trans (Real.sqrt_sq (by positivity)))
      have hH1 := norm_embH1_topFaceHelmEvan_le hL (hevan_f i)
      rw [hγ_i i] at hH1
      have h1 : ‖embH1 L hL (fs i) ((hfs_cd i).of_le (by norm_num))‖ ≤
          (4 * Real.sqrt L) * (1 + wgTransFreq L (n₁ i) (n₂ i)) := by
        rw [hsc]
        calc s_f * ‖embH1 L hL (gs i) _‖
            ≤ s_f * ((4 * Real.sqrt L) * (1 + wgTransFreq L (n₁ i) (n₂ i)) *
                Real.exp (γ₁ * L)) := mul_le_mul_of_nonneg_left hH1 hsf_pos.le
          _ = (4 * Real.sqrt L) * (1 + wgTransFreq L (n₁ i) (n₂ i)) *
                (Real.exp (-γ₁ * L) * Real.exp (γ₁ * L)) := by dsimp only [s_f]; ring
          _ = _ := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
      have h2 : (4 * Real.sqrt L) * (1 + wgTransFreq L (n₁ i) (n₂ i)) ≤ R_g := by
        have hμN : 1 + wgTransFreq L (n₁ i) (n₂ i) ≤ (1 + 4 * (Real.pi / L)) * (N_idx : ℝ) := by
          have := hμ1_hi i; nlinarith [hN_ge1, show (0 : ℝ) ≤ Real.pi / L by positivity]
        calc (4 * Real.sqrt L) * (1 + wgTransFreq L (n₁ i) (n₂ i))
            ≤ (4 * Real.sqrt L) * ((1 + 4 * (Real.pi / L)) * (N_idx : ℝ)) :=
              mul_le_mul_of_nonneg_left hμN (by positivity)
          _ = ((4 * Real.sqrt L) * (1 + 4 * (Real.pi / L))) * (N_idx : ℝ) := by ring
          _ ≤ C_E * (N_idx : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      exact (dfc_h1_grad_norm_le L _).trans (h1.trans h2)
  have hf0_H1 : ‖embH1 L hL f₀ (hf0_cd.of_le (by norm_num))‖ ≤ C_H * (N_idx : ℝ) := by
    have hsc : ‖embH1 L hL f₀ (hf0_cd.of_le (by norm_num))‖ =
        s_0 * ‖embH1 L hL h ((contDiff_botFaceHelmEvan L k m₁ m₂).of_le (by norm_num))‖ := by
      have hsq1 := norm_embH1_sq_eq hL (hf0_cd.of_le (by norm_num))
      have hsq2 := norm_embH1_sq_eq hL ((contDiff_botFaceHelmEvan L k m₁ m₂).of_le (by norm_num))
      have hsq_eq : ‖embH1 L hL f₀ (hf0_cd.of_le (by norm_num))‖ ^ 2 =
          (s_0 * ‖embH1 L hL h
            ((contDiff_botFaceHelmEvan L k m₁ m₂).of_le (by norm_num))‖) ^ 2 := by
        rw [mul_pow, hsq1, hsq2, mul_add, Finset.mul_sum]
        congr 1
        · rw [← integral_const_mul]
          exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
            dsimp only [f₀]; ring)
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [← integral_const_mul]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          have hd : dirDerivR b3 j f₀ x = s_0 * dirDerivR b3 j h x := by
            change fderiv ℝ (fun y => s_0 * h y) x (b3 j) = s_0 * fderiv ℝ h x (b3 j)
            rw [fderiv_const_mul ((contDiff_botFaceHelmEvan L k m₁ m₂).differentiable
              (by norm_num) x), smul_apply, smul_eq_mul]
          dsimp only; rw [hd]; ring
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans
        ((congrArg Real.sqrt hsq_eq).trans (Real.sqrt_sq (by positivity)))
    have hH1 := norm_embH1_botFaceHelmEvan_le hL hevan_0
    rw [hsc]
    have hh_cd1 : ContDiff ℝ 1 h := (contDiff_botFaceHelmEvan L k m₁ m₂).of_le (by norm_num)
    have h1 : s_0 * ‖embH1 L hL h hh_cd1‖ ≤ (4 * Real.sqrt L) * (1 + wgTransFreq L m₁ m₂) := by
      calc s_0 * ‖embH1 L hL h hh_cd1‖
          ≤ s_0 * ((4 * Real.sqrt L) * (1 + wgTransFreq L m₁ m₂) * Real.exp (γs * L)) :=
            mul_le_mul_of_nonneg_left hH1 hs0_pos.le
        _ = (4 * Real.sqrt L) * (1 + wgTransFreq L m₁ m₂) *
              (Real.exp (-γs * L) * Real.exp (γs * L)) := by dsimp only [s_0, γs]; ring
        _ = _ := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    have hμN : 1 + wgTransFreq L m₁ m₂ ≤ (1 + 4 * ((m : ℝ) + 1) * (Real.pi / L)) * (N_idx : ℝ) := by
      nlinarith [hμ0_hi, hN_ge1, show (0 : ℝ) ≤ ((m : ℝ) + 1) * (Real.pi / L) by positivity]
    exact h1.trans
      ((mul_le_mul_of_nonneg_left hμN (by positivity)).trans_eq (by dsimp only [C_H]; ring))
  set r_c : ℝ := convHelmRadius L M_A M_q N k
  have hrc_pos : 0 < r_c := convHelmRadius_pos hMA hMq N
  have hrc_le1 : r_c ≤ 1 := (convHelmRadius_le_one_sixteenth hMA hMq N).trans (by norm_num)
  have hδp_pos : 0 < δ ^ (1 / ((m : ℝ) + 2)) := Real.rpow_pos_of_pos hδ_pos _
  have hδp_le1 : δ ^ (1 / ((m : ℝ) + 2)) ≤ 1 := Real.rpow_le_one hδ_pos.le hδ_le1 (by positivity)
  set ε : ℝ := (r_c / (((m : ℝ) + 1) * R_g)) * δ ^ (1 / ((m : ℝ) + 2))
  have hε_pos : 0 < ε := by positivity
  have hsmall : ε * ((m : ℝ) + 1) * R_g ≤ r_c := by
    have heq : ε * ((m : ℝ) + 1) * R_g = r_c * δ ^ (1 / ((m : ℝ) + 2)) := by
      dsimp only [ε]; field_simp [show ((m : ℝ) + 1) ≠ 0 by positivity, hRg_pos.ne']
    rw [heq]; exact mul_le_of_le_one_right hrc_pos.le hδp_le1
  have hbd := dfConvHelm_multilinear_bound_of_DtN hL hk hMA hMq hRg_pos.le hε_pos hδ_pos.le hm
    hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN
    fs hfs_cd hfs_top hfs_helm hfs_norm f₀ hf0_cd hf0_bot hf0_helm hsmall
  dsimp only at hbd
  -- Pull `s_0 * s_f ^ (m + 1)` out of the integral:
  have hpull : (∫ x in boxSetND b3 L,
      f₀ x * ((∑ i : Fin (m + 1),
        (∏ j ∈ Finset.univ.erase i, fs j x) * ⟪A m x - B m x, gradR3 (fs i) x⟫_ℝ) +
        ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) * ∏ j : Fin (m + 1), fs j x)) =
      (s_0 * s_f ^ (m + 1)) * ∫ x in boxSetND b3 L,
        h x * ((∑ i : Fin (m + 1),
          (∏ j ∈ Finset.univ.erase i, gs j x) * ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ) +
          ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) * ∏ j : Fin (m + 1), gs j x) := by
    rw [← integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hgrad_sc : ∀ i : Fin (m + 1), gradR3 (fs i) x = s_f • gradR3 (gs i) x := fun i => by
      ext d; simp only [gradR3, gradVec, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
      change fderiv ℝ (fun y => s_f * gs i y) x (EuclideanSpace.single d 1) =
        s_f * fderiv ℝ (gs i) x (EuclideanSpace.single d 1)
      rw [fderiv_const_mul ((contDiff_topFaceHelmEvan L k (n₁ i) (n₂ i)).differentiable
        (by norm_num) x), smul_apply, smul_eq_mul]
    have hprod_all : (∏ j : Fin (m + 1), fs j x) = s_f ^ (m + 1) * ∏ j : Fin (m + 1), gs j x := by
      simp only [fs, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod_er : ∀ i : Fin (m + 1),
        (∏ j ∈ Finset.univ.erase i, fs j x) * ⟪A m x - B m x, gradR3 (fs i) x⟫_ℝ =
        s_f ^ (m + 1) * ((∏ j ∈ Finset.univ.erase i, gs j x) *
          ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ) := fun i => by
      simp only [fs, Finset.prod_mul_distrib, Finset.prod_const, hgrad_sc i, inner_smul_right]
      have hcard : (Finset.univ.erase i : Finset (Fin (m + 1))).card = m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
      rw [hcard, pow_succ]; ring
    simp_rw [hprod_er, hprod_all, ← Finset.mul_sum]; dsimp only [f₀]; ring
  rw [hpull, abs_mul, abs_of_pos (mul_pos hs0_pos (pow_pos hsf_pos (m + 1)))] at hbd
  have hinv_sf : Real.exp (((m : ℝ) + 1) * γ₁ * L) * s_f ^ (m + 1) = 1 := by
    dsimp only [s_f]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have h0 : ((m : ℝ) + 1) * γ₁ * L + ((m + 1 : ℕ) : ℝ) * (-γ₁ * L) = 0 := by push_cast; ring
    rw [h0, Real.exp_zero]
  have hstep : (2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
      |∫ x in boxSetND b3 L,
        h x * ((∑ i : Fin (m + 1),
          (∏ j ∈ Finset.univ.erase i, gs j x) * ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ) +
          ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) * ∏ j : Fin (m + 1), gs j x)| ≤
      (2 : ℝ) ^ (m + 2) * Real.exp (((m : ℝ) + 1) * γ₁ * L) *
        (((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) *
            (δ * ‖embH1 L hL f₀ (hf0_cd.of_le (by norm_num))‖) +
          ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
            (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) *
              ‖embH1 L hL f₀ (hf0_cd.of_le (by norm_num))‖) * ε) := by
    have h1 := mul_le_mul_of_nonneg_left hbd
      (by positivity : 0 ≤ (2 : ℝ) ^ (m + 2) * Real.exp (((m : ℝ) + 1) * γ₁ * L))
    have hinv : Real.exp (((m : ℝ) + 1) * γ₁ * L) * (s_0 * s_f ^ (m + 1)) =
        Real.exp (-γs * L) := by
      calc Real.exp (((m : ℝ) + 1) * γ₁ * L) * (s_0 * s_f ^ (m + 1))
          = s_0 * (Real.exp (((m : ℝ) + 1) * γ₁ * L) * s_f ^ (m + 1)) := by ring
        _ = s_0 := by rw [hinv_sf, mul_one]
        _ = Real.exp (-γs * L) := rfl
    refine le_trans (le_of_eq ?_) h1
    rw [← hinv]; ring
  -- Simplify δ powers, polynomial `(1 + k)^{2(m+1)}`, and `N_idx^{m+2} ≤ (m+2)! exp(N_idx)`:
  have hδ_pow : δ / (δ ^ (1 / ((m : ℝ) + 2))) ^ (m + 1) = δ ^ (1 / ((m : ℝ) + 2)) := by
    have h1 : (δ ^ (1 / ((m : ℝ) + 2))) ^ (m + 1) = δ ^ (((m : ℝ) + 1) / ((m : ℝ) + 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]; congr 1; push_cast; ring
    calc δ / (δ ^ (1 / ((m : ℝ) + 2))) ^ (m + 1)
        = δ ^ (1 : ℝ) / δ ^ (((m : ℝ) + 1) / ((m : ℝ) + 2)) := by rw [h1, Real.rpow_one]
      _ = δ ^ ((1 : ℝ) - ((m : ℝ) + 1) / ((m : ℝ) + 2)) := (Real.rpow_sub hδ_pos _ _).symm
      _ = δ ^ (1 / ((m : ℝ) + 2)) := by
          congr 1; field_simp [show ((m : ℝ) + 2) ≠ 0 by positivity]; ring
  have hrc_inv : 1 / r_c ≤ (1 + k) ^ 2 / convHelmRadiusPolyCoeff L M_A M_q N := by
    have h1 := convHelmRadiusPolyCoeff_div_le hL hk_nn hMA hMq N
    have hc := convHelmRadiusPolyCoeff_pos (L := L) hMA hMq N
    rw [div_le_div_iff₀ hrc_pos hc]
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (1 + k) ^ 2)).mp h1
    linarith only [h2, show 1 * convHelmRadiusPolyCoeff L M_A M_q N =
      convHelmRadiusPolyCoeff L M_A M_q N by ring,
      show (1 + k) ^ 2 * r_c = r_c * (1 + k) ^ 2 by ring]
  have hN_pow_exp : (N_idx : ℝ) ^ (m + 2) ≤ ((m + 2).factorial : ℝ) * Real.exp (N_idx : ℝ) := by
    have h1 := Real.pow_div_factorial_le_exp (N_idx : ℝ) (by positivity) (m + 2)
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < ((m + 2).factorial : ℝ))).mp h1
    linarith only [h2, show Real.exp (N_idx : ℝ) * ((m + 2).factorial : ℝ) =
      ((m + 2).factorial : ℝ) * Real.exp (N_idx : ℝ) by ring]
  have hγ_exp : Real.exp (((m : ℝ) + 1) * γ₁ * L) ≤
      Real.exp (4 * Real.pi * ((m : ℝ) + 1) * (N_idx : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hγ1_hi (by positivity : 0 ≤ (m : ℝ) + 1)) hL.le
    refine h1.trans_eq ?_; field_simp [hL.ne']
  have hexp_comb : Real.exp (((m : ℝ) + 1) * γ₁ * L) * (N_idx : ℝ) ^ (m + 2) ≤
      ((m + 2).factorial : ℝ) * Real.exp ((4 * Real.pi * ((m : ℝ) + 1) + 1) * (N_idx : ℝ)) := by
    calc Real.exp (((m : ℝ) + 1) * γ₁ * L) * (N_idx : ℝ) ^ (m + 2)
        ≤ Real.exp (4 * Real.pi * ((m : ℝ) + 1) * (N_idx : ℝ)) *
            (((m + 2).factorial : ℝ) * Real.exp (N_idx : ℝ)) :=
          mul_le_mul hγ_exp hN_pow_exp (by positivity) (Real.exp_pos _).le
      _ = ((m + 2).factorial : ℝ) *
            (Real.exp (4 * Real.pi * ((m : ℝ) + 1) * (N_idx : ℝ)) * Real.exp (N_idx : ℝ)) := by
          ring
      _ = ((m + 2).factorial : ℝ) *
            Real.exp ((4 * Real.pi * ((m : ℝ) + 1) + 1) * (N_idx : ℝ)) := by
          rw [← Real.exp_add]; congr 2; ring
  set H0 := ‖embH1 L hL f₀ (hf0_cd.of_le (by norm_num))‖
  have ht1 : ((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (δ * H0) ≤
      (((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        ((((m : ℝ) + 1) * C_E) / convHelmRadiusPolyCoeff L M_A M_q N) ^ (m + 1) * C_H) *
        (1 + k) ^ (2 * (m + 1)) * (N_idx : ℝ) ^ (m + 2) * δ ^ (1 / ((m : ℝ) + 2)) := by
    have heq1 : ((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (δ * H0) =
        ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) * (((m : ℝ) + 1) * C_E) ^ (m + 1) *
          (N_idx : ℝ) ^ (m + 1) * (1 / r_c) ^ (m + 1) * H0 * δ ^ (1 / ((m : ℝ) + 2)) := by
      have h1 : ((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (δ * H0) =
          ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) * (((m : ℝ) + 1) * R_g) ^ (m + 1) *
            (1 / r_c) ^ (m + 1) * H0 * (δ / (δ ^ (1 / ((m : ℝ) + 2))) ^ (m + 1)) := by
        dsimp only [ε]
        have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
        have hfac_ne : (m.factorial : ℝ) ≠ 0 := by positivity
        rw [mul_pow, div_pow, one_div_pow]
        field_simp [hrc_pos.ne', hRg_pos.ne', hδp_pos.ne', hm1_ne, hfac_ne]
      rw [h1, hδ_pow]; dsimp only [R_g]
      rw [← mul_assoc ((m : ℝ) + 1) C_E, mul_pow]; ring
    rw [heq1]
    have hc_pos : 0 < convHelmRadiusPolyCoeff L M_A M_q N := convHelmRadiusPolyCoeff_pos hMA hMq N
    have hinv_p : (1 / r_c) ^ (m + 1) ≤
        ((1 + k) ^ 2 / convHelmRadiusPolyCoeff L M_A M_q N) ^ (m + 1) :=
      pow_le_pow_left₀ (by positivity) hrc_inv (m + 1)
    have h1 := mul_le_mul hinv_p hf0_H1 (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1
        (by positivity : 0 ≤ ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          (((m : ℝ) + 1) * C_E) ^ (m + 1) * (N_idx : ℝ) ^ (m + 1)))
      hδp_pos.le
    have h3 : ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) * (((m : ℝ) + 1) * C_E) ^ (m + 1) *
          (N_idx : ℝ) ^ (m + 1) * (1 / r_c) ^ (m + 1) * H0 * δ ^ (1 / ((m : ℝ) + 2)) =
        ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) * (((m : ℝ) + 1) * C_E) ^ (m + 1) *
          (N_idx : ℝ) ^ (m + 1) * ((1 / r_c) ^ (m + 1) * H0) * δ ^ (1 / ((m : ℝ) + 2)) := by ring
    rw [h3]; refine h2.trans_eq ?_
    rw [div_pow, div_pow, ← pow_mul, pow_succ (N_idx : ℝ) (m + 1)]
    field_simp [hc_pos.ne']
  have ht2 : ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) * H0) * ε ≤
      (((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * C_E) ^ (m + 1) * C_H) *
        (1 + k) ^ (2 * (m + 1)) * (N_idx : ℝ) ^ (m + 2) * δ ^ (1 / ((m : ℝ) + 2)) := by
    have heq2 : ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) * H0) * ε =
        ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) * (convHelmRemConst L M_A M_q N m k * r_c) *
          (((m : ℝ) + 1) * C_E) ^ (m + 1) * (N_idx : ℝ) ^ (m + 1) * H0 *
          δ ^ (1 / ((m : ℝ) + 2)) := by
      dsimp only [ε, R_g]
      have hne : ((m : ℝ) + 1) * (C_E * (N_idx : ℝ)) ≠ 0 := by positivity
      rw [pow_succ (((m : ℝ) + 1) * (C_E * (N_idx : ℝ))) (m + 1)]
      have hsplit : (((m : ℝ) + 1) * (C_E * (N_idx : ℝ))) ^ (m + 1) =
          (((m : ℝ) + 1) * C_E) ^ (m + 1) * (N_idx : ℝ) ^ (m + 1) := by
        rw [← mul_assoc, mul_pow]
      rw [hsplit]; field_simp [hne]
    rw [heq2]
    have hrem_nn := convHelmRemPolyCoeff_nonneg (L := L) hMA hMq N m
    have h1k_pow : (1 + k) ^ 2 ≤ (1 + k) ^ (2 * (m + 1)) :=
      pow_le_pow_right₀ h1k (by omega)
    have hrc_rem : convHelmRemConst L M_A M_q N m k * r_c ≤
        convHelmRemPolyCoeff L M_A M_q N m * (1 + k) ^ (2 * (m + 1)) := by
      have hnn := convHelmRemConst_nonneg (L := L) (k := k) hMA hMq N m
      exact ((mul_le_of_le_one_right hnn hrc_le1).trans
        (convHelmRemConst_le_poly hL hk_nn hMA hMq N m)).trans
        (mul_le_mul_of_nonneg_left h1k_pow hrem_nn)
    have h1 := mul_le_mul hrc_rem hf0_H1 (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1
        (by positivity : 0 ≤ ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          (((m : ℝ) + 1) * C_E) ^ (m + 1) * (N_idx : ℝ) ^ (m + 1)))
      hδp_pos.le
    calc _ = (((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) * (((m : ℝ) + 1) * C_E) ^ (m + 1) *
            (N_idx : ℝ) ^ (m + 1)) * ((convHelmRemConst L M_A M_q N m k * r_c) * H0) *
            δ ^ (1 / ((m : ℝ) + 2)) := by ring
      _ ≤ _ := h2
      _ = _ := by rw [pow_succ (N_idx : ℝ) (m + 1)]; ring
  refine hstep.trans ?_
  have hadd := add_le_add ht1 ht2
  set K_lin : ℝ := ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
      ((((m : ℝ) + 1) * C_E) / convHelmRadiusPolyCoeff L M_A M_q N) ^ (m + 1) * C_H +
    ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
      convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * C_E) ^ (m + 1) * C_H
  have hK_nn : 0 ≤ K_lin := by
    have := convHelmRadiusPolyCoeff_pos (L := L) hMA hMq N
    have := convHelmRemPolyCoeff_nonneg (L := L) hMA hMq N m
    dsimp only [K_lin]; positivity
  have hadd' : ((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (δ * H0) +
      ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) * H0) * ε ≤
      K_lin * (1 + k) ^ (2 * (m + 1)) * (N_idx : ℝ) ^ (m + 2) * δ ^ (1 / ((m : ℝ) + 2)) :=
    hadd.trans_eq (by dsimp only [K_lin]; ring)
  have h1 := mul_le_mul_of_nonneg_left hadd'
    (by positivity : 0 ≤ (2 : ℝ) ^ (m + 2) * Real.exp (((m : ℝ) + 1) * γ₁ * L))
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp_comb
      (by positivity : 0 ≤ (2 : ℝ) ^ (m + 2) * K_lin * (1 + k) ^ (2 * (m + 1))))
    hδp_pos.le
  refine h1.trans ?_
  calc (2 : ℝ) ^ (m + 2) * Real.exp (((m : ℝ) + 1) * γ₁ * L) *
        (K_lin * (1 + k) ^ (2 * (m + 1)) * (N_idx : ℝ) ^ (m + 2) * δ ^ (1 / ((m : ℝ) + 2)))
      = ((2 : ℝ) ^ (m + 2) * K_lin * (1 + k) ^ (2 * (m + 1))) *
          (Real.exp (((m : ℝ) + 1) * γ₁ * L) * (N_idx : ℝ) ^ (m + 2)) *
          δ ^ (1 / ((m : ℝ) + 2)) := by ring
    _ ≤ _ := h2
    _ = _ := by unfold dfConvEvanLinConst; dsimp only [K_lin, C_E, C_H]; ring


/-! ### Section 3: Two-Angle Propagating Waveguide Triples & Gauge-Free Mode Extraction -/

/-- Fine discrete-IVT search in `t ∈ [0, 4M]` achieving `|w₁ + w₂ - w₃ - N₀| ≤ 80 / √R_k`,
shared uniformly across both propagating angles `β ∈ {26/100, 34/100}`. -/
private lemma dfc_boxPoint_ne (j i : Fin 3) (hij : i ≠ j) (t : ℝ) (y : Fin 2 → ℝ) :
    boxPoint b3 j t y i = boxPoint b3 j 0 y i := by
  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
  rw [← sl_inner_b3, ← sl_inner_b3, boxPoint_inner_succAbove b3 j t y r,
    boxPoint_inner_succAbove b3 j 0 y r]

private lemma dfc_integral_add4 {f1 f2 f3 f4 : R3 → ℝ} {s : Set R3}
    (h1 : IntegrableOn f1 s volume) (h2 : IntegrableOn f2 s volume)
    (h3 : IntegrableOn f3 s volume) (h4 : IntegrableOn f4 s volume) :
    (∫ x in s, ((f1 x + f2 x) + f3 x) + f4 x) =
      (∫ x in s, f1 x) + (∫ x in s, f2 x) + (∫ x in s, f3 x) + (∫ x in s, f4 x) := by
  have h12 : IntegrableOn (fun x => f1 x + f2 x) s volume := h1.add h2
  have h123 : IntegrableOn (fun x => (f1 x + f2 x) + f3 x) s volume := h12.add h3
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]

private lemma convProp_fine_search {R_k : ℝ} (hRk : (200000 : ℝ) ≤ R_k)
    {N₀ M A₃ B₃ B₁ B₂ : ℕ}
    (hM_le : (M : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt R_k)
    (hM_lo : (49 / 100 : ℝ) * Real.sqrt R_k ≤ (M : ℝ))
    (hbox_t : ∀ t : ℕ, t ≤ 4 * M →
      let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
      (6 * M + t : ℝ) ^ 2 + (B₁ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      ((12 * M - t : ℕ) : ℝ) ^ 2 + (B₂ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (135 / 1000 : ℝ) * R_k ≤ w (6 * M + t) B₁ ∧ w (6 * M + t) B₁ ≤ (32 / 100 : ℝ) * R_k ∧
      (68 / 100 : ℝ) * R_k ≤ w (12 * M - t) B₂)
    (hf0_ge : (N₀ : ℝ) ≤
      Real.sqrt (R_k ^ 2 - ((6 * M : ℕ) : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
      Real.sqrt (R_k ^ 2 - ((12 * M : ℕ) : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
      Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2))
    (hf0_le :
      Real.sqrt (R_k ^ 2 - ((6 * M : ℕ) : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
      Real.sqrt (R_k ^ 2 - ((12 * M : ℕ) : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
      Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) ≤ (N₀ : ℝ) + 9) :
    ∃ t : ℕ, t ≤ 4 * M ∧
      |Real.sqrt (R_k ^ 2 - ((6 * M + t : ℕ) : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
       Real.sqrt (R_k ^ 2 - ((12 * M - t : ℕ) : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
       Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) - (N₀ : ℝ)| ≤
        80 / Real.sqrt R_k := by
  have ⟨hsq_ge, _, _, _⟩ := dfh_Rk_basic_bounds hRk
  have hRk_pos : 0 < R_k := by linarith only [hRk]
  have hsq_pos : 0 < Real.sqrt R_k := by linarith only [hsq_ge]
  have hsq2 : Real.sqrt R_k ^ 2 = R_k := Real.sq_sqrt hRk_pos.le
  let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
  let fF : ℕ → ℝ := fun t => w (6 * M + t) B₁ + w (12 * M - t) B₂ - w A₃ B₃
  have hfF_0 : (N₀ : ℝ) ≤ fF 0 := by simpa [fF, w] using hf0_ge
  have hfF_end : fF (4 * M) ≤ (N₀ : ℝ) := by
    have hb0 := hbox_t 0 (Nat.zero_le _)
    have hbE := hbox_t (4 * M) le_rfl
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    have hM2_lo : (2401 / 10000 : ℝ) * R_k ≤ (M : ℝ) ^ 2 := by
      nlinarith only [hM_lo, hsq_pos, hsq2]
    have hM2_hi : (M : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * R_k := by nlinarith only [hM_le, hM_nn, hsq2]
    have hd1 : (24 : ℝ) ≤ w (6 * M) B₁ - w (10 * M) B₁ := by
      have h10 : 6 * M + 4 * M = 10 * M := by omega
      have hpos : 0 < w (6 * M) B₁ + w (10 * M) B₁ := by
        have ha := hb0.2.2.1; have hb := hbE.2.2.1; simp only [add_zero, h10] at ha hb
        linarith only [ha, hb, hRk]
      have hhi : w (6 * M) B₁ + w (10 * M) B₁ ≤ (64 / 100 : ℝ) * R_k := by
        have ha := hb0.2.2.2.1; have hb := hbE.2.2.2.1; simp only [add_zero, h10] at ha hb
        linarith only [ha, hb]
      dsimp only [w] at hpos hhi ⊢
      rw [sqrt_sub_sqrt_eq_div
        (by have := hb0.1; push_cast at this ⊢; linarith only [this])
        (by have := hbE.1; push_cast at this ⊢; linarith only [this]) hpos, le_div_iff₀ hpos]
      have hnum : (R_k ^ 2 - ((6 * M : ℕ) : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
          (R_k ^ 2 - ((10 * M : ℕ) : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) = 64 * (M : ℝ) ^ 2 := by
        push_cast; ring
      rw [hnum]; nlinarith only [hhi, hM2_lo, hRk]
    have hd2 : w (8 * M) B₂ - w (12 * M) B₂ ≤ 15 := by
      have h8 : 12 * M - 4 * M = 8 * M := by omega
      have hpos : 0 < w (8 * M) B₂ + w (12 * M) B₂ := by
        have ha := hbE.2.2.2.2; have hb := hb0.2.2.2.2; simp only [Nat.sub_zero, h8] at ha hb
        linarith only [ha, hb, hRk]
      have hlo : (136 / 100 : ℝ) * R_k ≤ w (8 * M) B₂ + w (12 * M) B₂ := by
        have ha := hbE.2.2.2.2; have hb := hb0.2.2.2.2; simp only [Nat.sub_zero, h8] at ha hb
        linarith only [ha, hb]
      dsimp only [w] at hpos hlo ⊢
      rw [sqrt_sub_sqrt_eq_div
        (by have := hbE.2.1; rw [h8] at this; linarith only [this])
        (by have := hb0.2.1; simp only [Nat.sub_zero] at this; linarith only [this]) hpos,
        div_le_iff₀ hpos]
      have hnum : (R_k ^ 2 - ((8 * M : ℕ) : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
          (R_k ^ 2 - ((12 * M : ℕ) : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) = 80 * (M : ℝ) ^ 2 := by
        push_cast; ring
      rw [hnum]; nlinarith only [hlo, hM2_hi, hRk]
    have h4eq : fF (4 * M) = w (10 * M) B₁ + w (8 * M) B₂ - w A₃ B₃ := by
      dsimp only [fF]
      rw [show 6 * M + 4 * M = 10 * M by omega, show 12 * M - 4 * M = 8 * M by omega]
    have h0eq : fF 0 = w (6 * M) B₁ + w (12 * M) B₂ - w A₃ B₃ := by
      dsimp only [fF]; simp only [add_zero, Nat.sub_zero]
    have hf0_le' : fF 0 ≤ (N₀ : ℝ) + 9 := by simpa [fF, w] using hf0_le
    linarith only [h4eq, h0eq, hd1, hd2, hf0_le']
  have hfstep : ∀ t : ℕ, t < 4 * M → |fF (t + 1) - fF t| ≤ 80 / Real.sqrt R_k := by
    intro t ht
    have hbt := hbox_t t (le_of_lt ht)
    have hbt1 := hbox_t (t + 1) (Nat.succ_le_of_lt ht)
    have ht_r : (t : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast (le_of_lt ht)
    have hA1_r : ((6 * M + t : ℕ) : ℝ) ≤ 5 * Real.sqrt R_k := by
      push_cast; linarith only [ht_r, hM_le]
    have hA2_r : ((12 * M - t : ℕ) : ℝ) ≤ 6 * Real.sqrt R_k := by
      rw [Nat.cast_sub (by omega : t ≤ 12 * M)]; push_cast
      linarith only [hM_le, Nat.cast_nonneg (α := ℝ) t]
    have h1 : 0 ≤ w (6 * M + t) B₁ - w (6 * M + (t + 1)) B₁ ∧
        w (6 * M + t) B₁ - w (6 * M + (t + 1)) B₁ ≤ 45 / Real.sqrt R_k := by
      have ha := hbt.2.2.1; have hb := hbt1.2.2.1
      have hpos : 0 < w (6 * M + t) B₁ + w (6 * M + (t + 1)) B₁ := by linarith only [ha, hb, hRk]
      dsimp only [w] at hpos ha hb ⊢
      rw [sqrt_sub_sqrt_eq_div
        (by have := hbt.1; push_cast at this ⊢; linarith only [this])
        (by have := hbt1.1; push_cast at this ⊢; linarith only [this]) hpos]
      have hnum : (R_k ^ 2 - ((6 * M + t : ℕ) : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
          (R_k ^ 2 - ((6 * M + (t + 1) : ℕ) : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) =
          2 * ((6 * M + t : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hnum]
      refine ⟨div_nonneg (by positivity) hpos.le, ?_⟩
      rw [div_le_div_iff₀ hpos hsq_pos]
      nlinarith only [ha, hb, hA1_r, hsq_ge, hsq2]
    have h2 : 0 ≤ w (12 * M - (t + 1)) B₂ - w (12 * M - t) B₂ ∧
        w (12 * M - (t + 1)) B₂ - w (12 * M - t) B₂ ≤ 20 / Real.sqrt R_k := by
      have ha := hbt1.2.2.2.2; have hb := hbt.2.2.2.2
      have hpos : 0 < w (12 * M - (t + 1)) B₂ + w (12 * M - t) B₂ := by linarith only [ha, hb, hRk]
      dsimp only [w] at hpos ha hb ⊢
      rw [sqrt_sub_sqrt_eq_div (by linarith only [hbt1.2.1]) (by linarith only [hbt.2.1]) hpos]
      have hsucc : 12 * M - t = (12 * M - (t + 1)) + 1 := by omega
      have hnum : (R_k ^ 2 - ((12 * M - (t + 1) : ℕ) : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
          (R_k ^ 2 - ((12 * M - t : ℕ) : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) =
          2 * ((12 * M - t : ℕ) : ℝ) - 1 := by
        rw [hsucc]; push_cast; ring
      rw [hnum]
      have hge1 : (1 : ℝ) ≤ ((12 * M - t : ℕ) : ℝ) := by
        have hM_ge1 : 1 ≤ M := by
          have : (1 : ℝ) ≤ (M : ℝ) := by linarith only [hM_lo, hsq_ge]
          exact_mod_cast this
        exact_mod_cast (by omega : 1 ≤ 12 * M - t)
      refine ⟨div_nonneg (by linarith only [hge1]) hpos.le, ?_⟩
      rw [div_le_div_iff₀ hpos hsq_pos]
      nlinarith only [ha, hb, hA2_r, hsq_ge, hsq2]
    have hdiff : fF (t + 1) - fF t =
        (w (12 * M - (t + 1)) B₂ - w (12 * M - t) B₂) -
        (w (6 * M + t) B₁ - w (6 * M + (t + 1)) B₁) := by dsimp only [fF]; ring
    rw [hdiff, abs_le]
    have h80 : (45 : ℝ) / Real.sqrt R_k ≤ 80 / Real.sqrt R_k :=
      div_le_div_of_nonneg_right (by norm_num) hsq_pos.le
    have h20 : (20 : ℝ) / Real.sqrt R_k ≤ 80 / Real.sqrt R_k :=
      div_le_div_of_nonneg_right (by norm_num) hsq_pos.le
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h80, h20]
  obtain ⟨t, _, ht_le, hres⟩ := exists_near_of_discrete_ivt_rev fF (Nat.zero_le (4 * M))
    (by positivity : (0 : ℝ) ≤ 80 / Real.sqrt R_k) hfF_0 hfF_end (fun t _ ht => hfstep t ht)
  exact ⟨t, ht_le, hres⟩

/-- Box bounds for `(B1, t)` at `β = 26/100` (`B₁ ∈ [0.95 R_k, 0.975 R_k]`, arbitrary `Q ≥ 0`). -/
private lemma convProp_box_bounds_26 {R_k : ℝ} (hRk : (200000 : ℝ) ≤ R_k)
    {P Q M A₃ B₃ B1_lo B1_hi B1 t : ℕ}
    (hM_R : (M : ℝ) ≤ R_k / 800)
    (hP_lt_M : P < M) (hQ_R : (Q : ℝ) ≤ R_k / 8000)
    (hA3_c : (A₃ : ℝ) = 18 * (M : ℝ) - (P : ℝ))
    (hB3_ge : (26 / 100 : ℝ) * R_k - 1 ≤ (B₃ : ℝ))
    (hB3_le : (B₃ : ℝ) ≤ (26 / 100 : ℝ) * R_k + 1)
    (hB1lo_ge : (95 / 100 : ℝ) * R_k - 1 < (B1_lo : ℝ))
    (hB1hi_le : (B1_hi : ℝ) ≤ (975 / 1000 : ℝ) * R_k)
    (hBl : B1_lo ≤ B1) (hBh : B1 ≤ B1_hi) (ht : t ≤ 4 * M) :
    let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
    let A1 := 6 * M + t
    let A2 := 12 * M - t
    let B2 := B1 - B₃ + Q
    1 ≤ A1 ∧ 1 ≤ A2 ∧ 1 ≤ B1 ∧ 1 ≤ B2 ∧
    (A1 : ℝ) + (A2 : ℝ) - (A₃ : ℝ) = (P : ℝ) ∧
    (B1 : ℝ) - (B2 : ℝ) - (B₃ : ℝ) = -(Q : ℝ) ∧
    (A1 : ℝ) ^ 2 + (B1 : ℝ) ^ 2 ≤ R_k ^ 2 ∧
    (A2 : ℝ) ^ 2 + (B2 : ℝ) ^ 2 ≤ R_k ^ 2 ∧
    (20 / 100 : ℝ) * R_k ≤ w A1 B1 ∧ w A1 B1 ≤ (32 / 100 : ℝ) * R_k ∧
    (68 / 100 : ℝ) * R_k ≤ w A2 B2 ∧ w A2 B2 ≤ (74 / 100 : ℝ) * R_k := by
  intro w A1 A2 B2
  have hBl_r : (B1_lo : ℝ) ≤ (B1 : ℝ) := by exact_mod_cast hBl
  have hBh_r : (B1 : ℝ) ≤ (B1_hi : ℝ) := by exact_mod_cast hBh
  have ht_r : (t : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast ht
  have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  have hB1_lo_b : (95 / 100 : ℝ) * R_k - 1 < (B1 : ℝ) := by linarith only [hB1lo_ge, hBl_r]
  have hB1_hi_b : (B1 : ℝ) ≤ (975 / 1000 : ℝ) * R_k := by linarith only [hB1hi_le, hBh_r]
  have hB3_le_B1 : B₃ ≤ B1 := by
    have : (B₃ : ℝ) ≤ (B1 : ℝ) := by linarith only [hB3_le, hB1_lo_b, hRk]
    exact_mod_cast this
  have hB2_c : (B2 : ℝ) = (B1 : ℝ) - (B₃ : ℝ) + (Q : ℝ) := by
    dsimp only [B2]; rw [Nat.cast_add, Nat.cast_sub hB3_le_B1]
  have hB2_lo : (685 / 1000 : ℝ) * R_k ≤ (B2 : ℝ) := by
    linarith only [hB2_c, hB1_lo_b, hB3_le, hQ_nn, hRk]
  have hB2_hi : (B2 : ℝ) ≤ (720 / 1000 : ℝ) * R_k := by
    linarith only [hB2_c, hB1_hi_b, hB3_ge, hQ_R, hRk]
  have hA1_hi : (A1 : ℝ) ≤ (13 / 1000 : ℝ) * R_k := by
    dsimp only [A1]; push_cast; linarith only [ht_r, hM_R]
  have hA2_hi : (A2 : ℝ) ≤ (16 / 1000 : ℝ) * R_k := by
    dsimp only [A2]; rw [Nat.cast_sub (by omega : t ≤ 12 * M)]; push_cast
    linarith only [hM_R, Nat.cast_nonneg (α := ℝ) t]
  have hA1_nn : (0 : ℝ) ≤ (A1 : ℝ) := Nat.cast_nonneg _
  have hA2_nn : (0 : ℝ) ≤ (A2 : ℝ) := Nat.cast_nonneg _
  have hB1_nn : (0 : ℝ) ≤ (B1 : ℝ) := Nat.cast_nonneg _
  have hB2_nn : (0 : ℝ) ≤ (B2 : ℝ) := Nat.cast_nonneg _
  refine ⟨by dsimp only [A1]; omega, by dsimp only [A2]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · have : (1 : ℝ) ≤ (B1 : ℝ) := by linarith only [hB1_lo_b, hRk]
    exact_mod_cast this
  · have : (1 : ℝ) ≤ (B2 : ℝ) := by linarith only [hB2_lo, hRk]
    exact_mod_cast this
  · dsimp only [A1, A2]; rw [Nat.cast_sub (by omega : t ≤ 12 * M)]; push_cast
    linarith only [hA3_c]
  · linarith only [hB2_c]
  · nlinarith only [hA1_nn, hA1_hi, hB1_nn, hB1_hi_b, hRk]
  · nlinarith only [hA2_nn, hA2_hi, hB2_nn, hB2_hi, hRk]
  · dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (20 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA1_nn, hA1_hi, hB1_nn, hB1_hi_b, hRk])
  · dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (32 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hB1_lo_b, hRk, sq_nonneg (A1 : ℝ)])
  · dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (68 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA2_nn, hA2_hi, hB2_nn, hB2_hi, hRk])
  · dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (74 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hB2_lo, hRk, sq_nonneg (A2 : ℝ)])

/-- Box bounds for `(B1, t)` at `β = 34/100` (`B₁ ∈ [0.97 R_k, 0.99 R_k]`, arbitrary `Q ≥ 0`). -/
private lemma convProp_box_bounds_34 {R_k : ℝ} (hRk : (200000 : ℝ) ≤ R_k)
    {P Q M A₃ B₃ B1_lo B1_hi B1 t : ℕ}
    (hM_R : (M : ℝ) ≤ R_k / 800)
    (hP_lt_M : P < M) (hQ_R : (Q : ℝ) ≤ R_k / 8000)
    (hA3_c : (A₃ : ℝ) = 18 * (M : ℝ) - (P : ℝ))
    (hB3_ge : (34 / 100 : ℝ) * R_k - 1 ≤ (B₃ : ℝ))
    (hB3_le : (B₃ : ℝ) ≤ (34 / 100 : ℝ) * R_k + 1)
    (hB1lo_ge : (97 / 100 : ℝ) * R_k - 1 < (B1_lo : ℝ))
    (hB1hi_le : (B1_hi : ℝ) ≤ (99 / 100 : ℝ) * R_k)
    (hBl : B1_lo ≤ B1) (hBh : B1 ≤ B1_hi) (ht : t ≤ 4 * M) :
    let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
    let A1 := 6 * M + t
    let A2 := 12 * M - t
    let B2 := B1 - B₃ + Q
    1 ≤ A1 ∧ 1 ≤ A2 ∧ 1 ≤ B1 ∧ 1 ≤ B2 ∧
    (A1 : ℝ) + (A2 : ℝ) - (A₃ : ℝ) = (P : ℝ) ∧
    (B1 : ℝ) - (B2 : ℝ) - (B₃ : ℝ) = -(Q : ℝ) ∧
    (A1 : ℝ) ^ 2 + (B1 : ℝ) ^ 2 ≤ R_k ^ 2 ∧
    (A2 : ℝ) ^ 2 + (B2 : ℝ) ^ 2 ≤ R_k ^ 2 ∧
    (135 / 1000 : ℝ) * R_k ≤ w A1 B1 ∧ w A1 B1 ≤ (25 / 100 : ℝ) * R_k ∧
    (74 / 100 : ℝ) * R_k ≤ w A2 B2 ∧ w A2 B2 ≤ (79 / 100 : ℝ) * R_k := by
  intro w A1 A2 B2
  have hBl_r : (B1_lo : ℝ) ≤ (B1 : ℝ) := by exact_mod_cast hBl
  have hBh_r : (B1 : ℝ) ≤ (B1_hi : ℝ) := by exact_mod_cast hBh
  have ht_r : (t : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast ht
  have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  have hB1_lo_b : (97 / 100 : ℝ) * R_k - 1 < (B1 : ℝ) := by linarith only [hB1lo_ge, hBl_r]
  have hB1_hi_b : (B1 : ℝ) ≤ (99 / 100 : ℝ) * R_k := by linarith only [hB1hi_le, hBh_r]
  have hB3_le_B1 : B₃ ≤ B1 := by
    have : (B₃ : ℝ) ≤ (B1 : ℝ) := by linarith only [hB3_le, hB1_lo_b, hRk]
    exact_mod_cast this
  have hB2_c : (B2 : ℝ) = (B1 : ℝ) - (B₃ : ℝ) + (Q : ℝ) := by
    dsimp only [B2]; rw [Nat.cast_add, Nat.cast_sub hB3_le_B1]
  have hB2_lo : (625 / 1000 : ℝ) * R_k ≤ (B2 : ℝ) := by
    linarith only [hB2_c, hB1_lo_b, hB3_le, hQ_nn, hRk]
  have hB2_hi : (B2 : ℝ) ≤ (655 / 1000 : ℝ) * R_k := by
    linarith only [hB2_c, hB1_hi_b, hB3_ge, hQ_R, hRk]
  have hA1_hi : (A1 : ℝ) ≤ (13 / 1000 : ℝ) * R_k := by
    dsimp only [A1]; push_cast; linarith only [ht_r, hM_R]
  have hA2_hi : (A2 : ℝ) ≤ (16 / 1000 : ℝ) * R_k := by
    dsimp only [A2]; rw [Nat.cast_sub (by omega : t ≤ 12 * M)]; push_cast
    linarith only [hM_R, Nat.cast_nonneg (α := ℝ) t]
  have hA1_nn : (0 : ℝ) ≤ (A1 : ℝ) := Nat.cast_nonneg _
  have hA2_nn : (0 : ℝ) ≤ (A2 : ℝ) := Nat.cast_nonneg _
  have hB1_nn : (0 : ℝ) ≤ (B1 : ℝ) := Nat.cast_nonneg _
  have hB2_nn : (0 : ℝ) ≤ (B2 : ℝ) := Nat.cast_nonneg _
  refine ⟨by dsimp only [A1]; omega, by dsimp only [A2]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · have : (1 : ℝ) ≤ (B1 : ℝ) := by linarith only [hB1_lo_b, hRk]
    exact_mod_cast this
  · have : (1 : ℝ) ≤ (B2 : ℝ) := by linarith only [hB2_lo, hRk]
    exact_mod_cast this
  · dsimp only [A1, A2]; rw [Nat.cast_sub (by omega : t ≤ 12 * M)]; push_cast
    linarith only [hA3_c]
  · linarith only [hB2_c]
  · nlinarith only [hA1_nn, hA1_hi, hB1_nn, hB1_hi_b, hRk]
  · nlinarith only [hA2_nn, hA2_hi, hB2_nn, hB2_hi, hRk]
  · dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (135 / 1000 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA1_nn, hA1_hi, hB1_nn, hB1_hi_b, hRk])
  · dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (25 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hB1_lo_b, hRk, sq_nonneg (A1 : ℝ)])
  · dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (74 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA2_nn, hA2_hi, hB2_nn, hB2_hi, hRk])
  · dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (79 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hB2_lo, hRk, sq_nonneg (A2 : ℝ)])

/-- Angle slope `β(is34)`: `26/100` for `false`, `34/100` for `true`. -/
noncomputable def convPropBeta (is34 : Bool) : ℝ := if is34 then 34 / 100 else 26 / 100

/-- **Two-Angle Propagating Waveguide Triple (`β ∈ {26/100, 34/100}`, Arbitrary `Q ≥ 0`):**
Constructs exact integer modes `(A₁, B₁), (A₂, B₂)` matching frozen `(A₃, B₃)` with
`|w₁ + w₂ - w₃ - N₀| ≤ 80 / √R_k`, `A₁ + A₂ - A₃ = P`, `B₁ - B₂ - B₃ = -Q`, `A₁ + A₂ ≤ 9 √R_k`,
and large spurious frequency gaps in all 3 coordinates (valid including `Q = 0`). -/
private lemma convProp_exists_triple_26 {R_k : ℝ} (hRk : (200000 : ℝ) ≤ R_k)
    {N₀ P Q : ℕ} (hN1 : 1 ≤ N₀) (_hP1 : 1 ≤ P)
    (hN_le : (N₀ : ℝ) ≤ R_k ^ ((1 : ℝ) / 5))
    (hP_le : (P : ℝ) ≤ R_k ^ ((1 : ℝ) / 5))
    (hQ_le : (Q : ℝ) ≤ R_k ^ ((1 : ℝ) / 5))
    (phase : Fin 2) :
    let M : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.sqrt R_k)
    let A₃ : ℕ := 18 * M - P
    let B₃ : ℕ := Nat.floor (convPropBeta false * R_k) + phase.1
    let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
    ∃ A₁ A₂ B₁ B₂ : ℕ,
      1 ≤ A₁ ∧ 1 ≤ A₂ ∧ 1 ≤ A₃ ∧ 1 ≤ B₁ ∧ 1 ≤ B₂ ∧ 1 ≤ B₃ ∧
      (A₁ : ℝ) + (A₂ : ℝ) - (A₃ : ℝ) = (P : ℝ) ∧
      (B₁ : ℝ) - (B₂ : ℝ) - (B₃ : ℝ) = -(Q : ℝ) ∧
      (A₁ : ℝ) + (A₂ : ℝ) ≤ 9 * Real.sqrt R_k ∧
      (A₁ : ℝ) ^ 2 + (B₁ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (A₂ : ℝ) ^ 2 + (B₂ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (A₃ : ℝ) ^ 2 + (B₃ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (135 / 1000 : ℝ) * R_k ≤ w A₁ B₁ ∧
      (68 / 100 : ℝ) * R_k ≤ w A₂ B₂ ∧
      (93 / 100 : ℝ) * R_k ≤ w A₃ B₃ ∧ w A₃ B₃ ≤ (97 / 100 : ℝ) * R_k ∧
      |w A₁ B₁ + w A₂ B₂ - w A₃ B₃ - (N₀ : ℝ)| ≤ 80 / Real.sqrt R_k ∧
      (1 : ℝ) * R_k ≤ w A₁ B₁ + w A₂ B₂ + w A₃ B₃ ∧
      (20 / 100 : ℝ) * R_k ≤ |w A₁ B₁ - w A₂ B₂ - w A₃ B₃| ∧
      (20 / 100 : ℝ) * R_k ≤ |w A₁ B₁ - w A₂ B₂ + w A₃ B₃| ∧
      4 * Real.sqrt R_k ≤ |(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)| ∧
      4 * Real.sqrt R_k ≤ |(A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)| ∧
      4 * Real.sqrt R_k ≤ |(A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)| ∧
      (45 / 100 : ℝ) * R_k ≤ |(B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)| ∧
      (45 / 100 : ℝ) * R_k ≤ |(B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)| ∧
      (45 / 100 : ℝ) * R_k ≤ |(B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)| := by
  intro M A₃ B₃ w
  have ⟨hsq_ge, hsq_le, hcut_sq, hcut_R⟩ := dfh_Rk_basic_bounds hRk
  have hM_le : (M : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt R_k := Nat.floor_le (by positivity)
  have hM_lo : (49 / 100 : ℝ) * Real.sqrt R_k ≤ (M : ℝ) := by
    dsimp only [M]; have := Nat.lt_floor_add_one ((1 / 2 : ℝ) * Real.sqrt R_k)
    linarith only [this, hsq_ge]
  have hM_R : (M : ℝ) ≤ R_k / 800 := by linarith only [hM_le, hsq_le]
  have hN_R : (N₀ : ℝ) ≤ R_k / 8000 := by linarith only [hN_le, hcut_R]
  have hQ_R : (Q : ℝ) ≤ R_k / 8000 := by linarith only [hQ_le, hcut_R]
  have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  have hN1_r : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN1
  have hP_lt_M : P < M := by
    have : (P : ℝ) < (M : ℝ) := by linarith only [hP_le, hcut_sq, hM_lo, hsq_ge]
    exact_mod_cast this
  have hA3_ge1 : 1 ≤ A₃ := by dsimp only [A₃]; omega
  have hA3_cast : (A₃ : ℝ) = 18 * (M : ℝ) - (P : ℝ) := by
    dsimp only [A₃]; rw [Nat.cast_sub (by omega : P ≤ 18 * M)]; push_cast; ring
  have hA3_le : (A₃ : ℝ) ≤ (25 / 1000 : ℝ) * R_k := by
    linarith only [hA3_cast, hM_R, Nat.cast_nonneg (α := ℝ) P]
  have hA3_ge : 8 * Real.sqrt R_k ≤ (A₃ : ℝ) := by
    linarith only [hA3_cast, hM_lo, hP_le, hcut_sq]
  have hph_le : (phase.1 : ℝ) ≤ 1 := by exact_mod_cast (by omega : phase.1 ≤ 1)
  have hph_nn : (0 : ℝ) ≤ (phase.1 : ℝ) := Nat.cast_nonneg _
  have hA3_nn : (0 : ℝ) ≤ (A₃ : ℝ) := Nat.cast_nonneg _
  have hB3_nn : (0 : ℝ) ≤ (B₃ : ℝ) := Nat.cast_nonneg _
  have hB3_le : (B₃ : ℝ) ≤ (26 / 100 : ℝ) * R_k + 1 := by
    dsimp only [B₃, convPropBeta]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ (26 / 100 : ℝ) * R_k)
    linarith only [this, hph_le]
  have hB3_ge : (26 / 100 : ℝ) * R_k - 1 ≤ (B₃ : ℝ) := by
    dsimp only [B₃, convPropBeta]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast
    have := Nat.lt_floor_add_one ((26 / 100 : ℝ) * R_k)
    linarith only [this, hph_nn]
  have hB3_ge1 : 1 ≤ B₃ := by
    have : (1 : ℝ) ≤ (B₃ : ℝ) := by linarith only [hB3_ge, hRk]
    exact_mod_cast this
  have h3_sq : (A₃ : ℝ) ^ 2 + (B₃ : ℝ) ^ 2 ≤ R_k ^ 2 := by
    nlinarith only [hA3_nn, hA3_le, hB3_nn, hB3_le, hRk]
  have hw3_lo : (96 / 100 : ℝ) * R_k ≤ w A₃ B₃ := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (96 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA3_nn, hA3_le, hB3_nn, hB3_le, hRk])
  have hw3_hi : w A₃ B₃ ≤ (97 / 100 : ℝ) * R_k := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (97 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA3_nn, hB3_ge, hRk])
  obtain ⟨B1_lo, hB1lo_def⟩ : ∃ b : ℕ, b = Nat.floor ((95 / 100 : ℝ) * R_k) := ⟨_, rfl⟩
  obtain ⟨B1_hi, hB1hi_def⟩ : ∃ b : ℕ, b = Nat.floor ((975 / 1000 : ℝ) * R_k) := ⟨_, rfl⟩
  have hB1lo_le : (B1_lo : ℝ) ≤ (95 / 100 : ℝ) * R_k := by
    rw [hB1lo_def]; exact Nat.floor_le (by positivity)
  have hB1lo_ge : (95 / 100 : ℝ) * R_k - 1 < (B1_lo : ℝ) := by
    rw [hB1lo_def]; have := Nat.lt_floor_add_one ((95 / 100 : ℝ) * R_k); linarith only [this]
  have hB1hi_le : (B1_hi : ℝ) ≤ (975 / 1000 : ℝ) * R_k := by
    rw [hB1hi_def]; exact Nat.floor_le (by positivity)
  have hB1hi_ge : (975 / 1000 : ℝ) * R_k - 1 < (B1_hi : ℝ) := by
    rw [hB1hi_def]; have := Nat.lt_floor_add_one ((975 / 1000 : ℝ) * R_k); linarith only [this]
  have hB1_lt : B1_lo < B1_hi := by
    have : (B1_lo : ℝ) < (B1_hi : ℝ) := by linarith only [hB1lo_le, hB1hi_ge, hRk]
    exact_mod_cast this
  have hbox := fun (B1 t : ℕ) (hBl : B1_lo ≤ B1) (hBh : B1 ≤ B1_hi) (ht : t ≤ 4 * M) =>
    convProp_box_bounds_26 hRk hM_R hP_lt_M hQ_R hA3_cast hB3_ge hB3_le
      hB1lo_ge hB1hi_le hBl hBh ht
  let fC : ℕ → ℝ := fun B1 => w (6 * M) B1 + w (12 * M) (B1 - B₃ + Q) - w A₃ B₃
  have hfC_lo : (N₀ : ℝ) ≤ fC B1_lo := by
    dsimp only [fC, w]
    have hB3_le_lo : B₃ ≤ B1_lo := by
      have : (B₃ : ℝ) ≤ (B1_lo : ℝ) := by linarith only [hB3_le, hB1lo_ge, hRk]
      exact_mod_cast this
    have hB2_c : ((B1_lo - B₃ + Q : ℕ) : ℝ) = (B1_lo : ℝ) - (B₃ : ℝ) + (Q : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hB3_le_lo]
    have h1 : (30 / 100 : ℝ) * R_k ≤
        Real.sqrt (R_k ^ 2 - ((6 * M : ℕ) : ℝ) ^ 2 - (B1_lo : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (30 / 100 : ℝ) * R_k)]
      refine Real.sqrt_le_sqrt ?_
      have h6M : ((6 * M : ℕ) : ℝ) ≤ (1 / 100 : ℝ) * R_k := by push_cast; linarith only [hM_R]
      nlinarith only [h6M, Nat.cast_nonneg (α := ℝ) (6 * M), hB1lo_le,
        Nat.cast_nonneg (α := ℝ) B1_lo, hRk]
    have h2 : (71 / 100 : ℝ) * R_k ≤
        Real.sqrt (R_k ^ 2 - ((12 * M : ℕ) : ℝ) ^ 2 - ((B1_lo - B₃ + Q : ℕ) : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (71 / 100 : ℝ) * R_k)]
      refine Real.sqrt_le_sqrt ?_
      have h12M : ((12 * M : ℕ) : ℝ) ≤ (2 / 100 : ℝ) * R_k := by push_cast; linarith only [hM_R]
      have hB2_hi : ((B1_lo - B₃ + Q : ℕ) : ℝ) ≤ (695 / 1000 : ℝ) * R_k := by
        rw [hB2_c]; linarith only [hB1lo_le, hB3_ge, hQ_R, hRk]
      nlinarith only [h12M, Nat.cast_nonneg (α := ℝ) (12 * M), hB2_hi,
        Nat.cast_nonneg (α := ℝ) (B1_lo - B₃ + Q), hRk]
    linarith only [h1, h2, hw3_hi, hN_R, hRk]
  have hfC_hi : fC B1_hi < (N₀ : ℝ) := by
    dsimp only [fC, w]
    have hB3_le_hi : B₃ ≤ B1_hi := by
      have : (B₃ : ℝ) ≤ (B1_hi : ℝ) := by linarith only [hB3_le, hB1hi_ge, hRk]
      exact_mod_cast this
    have hB2_c : ((B1_hi - B₃ + Q : ℕ) : ℝ) = (B1_hi : ℝ) - (B₃ : ℝ) + (Q : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hB3_le_hi]
    have h1 : Real.sqrt (R_k ^ 2 - ((6 * M : ℕ) : ℝ) ^ 2 - (B1_hi : ℝ) ^ 2) ≤
        (23 / 100 : ℝ) * R_k := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (23 / 100 : ℝ) * R_k)]
      exact Real.sqrt_le_sqrt (by nlinarith only [hB1hi_ge, hRk, sq_nonneg ((6 * M : ℕ) : ℝ)])
    have h2 : Real.sqrt (R_k ^ 2 - ((12 * M : ℕ) : ℝ) ^ 2 - ((B1_hi - B₃ + Q : ℕ) : ℝ) ^ 2) ≤
        (71 / 100 : ℝ) * R_k := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (71 / 100 : ℝ) * R_k)]
      refine Real.sqrt_le_sqrt ?_
      have hB2_lo : (710 / 1000 : ℝ) * R_k ≤ ((B1_hi - B₃ + Q : ℕ) : ℝ) := by
        rw [hB2_c]; linarith only [hB1hi_ge, hB3_le, hQ_nn, hRk]
      nlinarith only [hB2_lo, hRk, sq_nonneg ((12 * M : ℕ) : ℝ)]
    linarith only [h1, h2, hw3_lo, hN1_r, hRk]
  obtain ⟨B₁, hB1_lo, hB1_lt_hi, hfC_ge, hfC_next⟩ :=
    exists_crossing_ge_lt fC hB1_lt hfC_lo hfC_hi
  have hB1_le : B₁ ≤ B1_hi := le_of_lt hB1_lt_hi
  have hB1_succ_le : B₁ + 1 ≤ B1_hi := Nat.succ_le_of_lt hB1_lt_hi
  have hcstep : fC B₁ - fC (B₁ + 1) ≤ 9 := by
    have hb0 := hbox B₁ 0 hB1_lo hB1_le (Nat.zero_le _)
    have hb1 := hbox (B₁ + 1) 0 (by omega) hB1_succ_le (Nat.zero_le _)
    have hB1_r : (B₁ : ℝ) ≤ (975 / 1000 : ℝ) * R_k := by
      have : (B₁ : ℝ) ≤ (B1_hi : ℝ) := by exact_mod_cast hB1_le
      linarith only [this, hB1hi_le]
    have hB3_le_B1 : B₃ ≤ B₁ := by
      have : (B1_lo : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast hB1_lo
      have : (B₃ : ℝ) ≤ (B₁ : ℝ) := by linarith only [this, hB1lo_ge, hB3_le, hRk]
      exact_mod_cast this
    have hB2_succ : (B₁ + 1) - B₃ + Q = (B₁ - B₃ + Q) + 1 := by omega
    have hB2_r : ((B₁ - B₃ + Q : ℕ) : ℝ) ≤ (720 / 1000 : ℝ) * R_k := by
      rw [Nat.cast_add, Nat.cast_sub hB3_le_B1]; linarith only [hB1_r, hB3_ge, hQ_R, hRk]
    have hd1 : w (6 * M) B₁ - w (6 * M) (B₁ + 1) ≤ 6 := by
      have h1 := hb0.2.2.2.2.2.2.2.2.1; have h2 := hb1.2.2.2.2.2.2.2.2.1
      simp only [add_zero] at h1 h2
      have hpos : 0 < w (6 * M) B₁ + w (6 * M) (B₁ + 1) := by linarith only [h1, h2, hRk]
      dsimp only [w] at hpos h1 h2 ⊢
      rw [sqrt_sub_sqrt_eq_div
        (by have := hb0.2.2.2.2.2.2.1; simp only [add_zero] at this; linarith only [this])
        (by have := hb1.2.2.2.2.2.2.1; simp only [add_zero] at this; linarith only [this]) hpos,
        div_le_iff₀ hpos]
      have hnum : (R_k ^ 2 - ((6 * M : ℕ) : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
          (R_k ^ 2 - ((6 * M : ℕ) : ℝ) ^ 2 - ((B₁ + 1 : ℕ) : ℝ) ^ 2) = 2 * (B₁ : ℝ) + 1 := by
        push_cast; ring
      rw [hnum]; nlinarith only [h1, h2, hB1_r, hRk]
    have hd2 : w (12 * M) (B₁ - B₃ + Q) - w (12 * M) ((B₁ + 1) - B₃ + Q) ≤ 2 := by
      rw [hB2_succ]
      set b2 := B₁ - B₃ + Q
      have h1 := hb0.2.2.2.2.2.2.2.2.2.2.1; have h2 := hb1.2.2.2.2.2.2.2.2.2.2.1
      simp only [Nat.sub_zero, hB2_succ] at h1 h2
      have hpos : 0 < w (12 * M) b2 + w (12 * M) (b2 + 1) := by linarith only [h1, h2, hRk]
      dsimp only [w] at hpos h1 h2 ⊢
      rw [sqrt_sub_sqrt_eq_div
        (by have := hb0.2.2.2.2.2.2.2.1; simp only [Nat.sub_zero] at this; linarith only [this])
        (by have := hb1.2.2.2.2.2.2.2.1; simp only [Nat.sub_zero, hB2_succ] at this
            linarith only [this]) hpos, div_le_iff₀ hpos]
      have hnum : (R_k ^ 2 - ((12 * M : ℕ) : ℝ) ^ 2 - (b2 : ℝ) ^ 2) -
          (R_k ^ 2 - ((12 * M : ℕ) : ℝ) ^ 2 - ((b2 + 1 : ℕ) : ℝ) ^ 2) = 2 * (b2 : ℝ) + 1 := by
        push_cast; ring
      rw [hnum]; nlinarith only [h1, h2, hB2_r, hRk]
    dsimp only [fC]; linarith only [hd1, hd2]
  set B₂ : ℕ := B₁ - B₃ + Q
  have hbox_t : ∀ t : ℕ, t ≤ 4 * M →
      (6 * M + t : ℝ) ^ 2 + (B₁ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      ((12 * M - t : ℕ) : ℝ) ^ 2 + (B₂ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (135 / 1000 : ℝ) * R_k ≤ w (6 * M + t) B₁ ∧ w (6 * M + t) B₁ ≤ (32 / 100 : ℝ) * R_k ∧
      (68 / 100 : ℝ) * R_k ≤ w (12 * M - t) B₂ := fun t ht => by
    have hb := hbox B₁ t hB1_lo hB1_le ht
    exact ⟨by have := hb.2.2.2.2.2.2.1; push_cast at this; exact this,
      hb.2.2.2.2.2.2.2.1, by linarith only [hb.2.2.2.2.2.2.2.2.1, hRk],
      hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨t, ht_le, hres⟩ := convProp_fine_search hRk hM_le hM_lo hbox_t hfC_ge
    (by linarith only [hfC_next, hcstep])
  have hbt := hbox B₁ t hB1_lo hB1_le ht_le
  set A₁ : ℕ := 6 * M + t
  set A₂ : ℕ := 12 * M - t
  have hA1_c : (A₁ : ℝ) = 6 * (M : ℝ) + (t : ℝ) := by dsimp only [A₁]; push_cast; ring
  have hA2_c : (A₂ : ℝ) = 12 * (M : ℝ) - (t : ℝ) := by
    dsimp only [A₂]; rw [Nat.cast_sub (by omega : t ≤ 12 * M)]; push_cast; ring
  have ht_r : (t : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast ht_le
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
  have hB1_lo_r : (95 / 100 : ℝ) * R_k - 1 < (B₁ : ℝ) := by
    have : (B1_lo : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast hB1_lo
    linarith only [this, hB1lo_ge]
  have hB1_hi_r : (B₁ : ℝ) ≤ (975 / 1000 : ℝ) * R_k := by
    have : (B₁ : ℝ) ≤ (B1_hi : ℝ) := by exact_mod_cast hB1_le
    linarith only [this, hB1hi_le]
  have hB2_lo_r : (685 / 1000 : ℝ) * R_k ≤ (B₂ : ℝ) := by
    linarith only [hbt.2.2.2.2.2.1, hB1_lo_r, hB3_le, hQ_nn, hRk]
  have hB2_hi_r : (B₂ : ℝ) ≤ (720 / 1000 : ℝ) * R_k := by
    linarith only [hbt.2.2.2.2.2.1, hB1_hi_r, hB3_ge, hQ_R, hRk]
  have hw1_lo := hbt.2.2.2.2.2.2.2.2.1
  have hw1_hi := hbt.2.2.2.2.2.2.2.2.2.1
  have hw2_lo := hbt.2.2.2.2.2.2.2.2.2.2.1
  have hw2_hi := hbt.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨A₁, A₂, B₁, B₂, hbt.1, hbt.2.1, hA3_ge1, hbt.2.2.1, hbt.2.2.2.1, hB3_ge1,
    hbt.2.2.2.2.1, hbt.2.2.2.2.2.1, ?_, hbt.2.2.2.2.2.2.1, hbt.2.2.2.2.2.2.2.1, h3_sq,
    by linarith only [hw1_lo, hRk], hw2_lo, by linarith only [hw3_lo, hRk], hw3_hi, hres,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hA1_c, hA2_c, hM_le]
  · linarith only [hw1_lo, hw2_lo, hw3_lo, hRk]
  · rw [abs_of_neg (by linarith only [hw1_hi, hw2_lo, hw3_lo, hRk])]
    linarith only [hw1_hi, hw2_lo, hw3_lo, hRk]
  · rw [abs_of_pos (by linarith only [hw1_lo, hw2_hi, hw3_lo, hRk])]
    linarith only [hw1_lo, hw2_hi, hw3_lo, hRk]
  · rw [abs_of_pos (by linarith only [hA1_c, hA2_c, hA3_ge, hM_lo, hsq_ge])]
    linarith only [hA1_c, hA2_c, hA3_ge, hM_lo, hsq_ge]
  · rw [abs_of_pos (by linarith only [hA1_c, hA2_c, hA3_ge, hM_le, ht_nn, hsq_ge])]
    linarith only [hA1_c, hA2_c, hA3_ge, hM_le, ht_nn, hsq_ge]
  · rw [abs_of_neg (by linarith only [hA1_c, hA2_c, hA3_ge, hM_le, ht_r, hsq_ge])]
    linarith only [hA1_c, hA2_c, hA3_ge, hM_le, ht_r, hsq_ge]
  · rw [abs_of_pos (by linarith only [hB1_lo_r, hB2_lo_r, hB3_ge, hRk])]
    linarith only [hB1_lo_r, hB2_lo_r, hB3_ge, hRk]
  · rw [abs_of_pos (by linarith only [hB1_lo_r, hB2_lo_r, hB3_le, hRk])]
    linarith only [hB1_lo_r, hB2_lo_r, hB3_le, hRk]
  · rw [abs_of_pos (by linarith only [hB1_lo_r, hB2_hi_r, hB3_ge, hRk])]
    linarith only [hB1_lo_r, hB2_hi_r, hB3_ge, hRk]

private lemma convProp_exists_triple_34 {R_k : ℝ} (hRk : (200000 : ℝ) ≤ R_k)
    {N₀ P Q : ℕ} (hN1 : 1 ≤ N₀) (_hP1 : 1 ≤ P)
    (hN_le : (N₀ : ℝ) ≤ R_k ^ ((1 : ℝ) / 5))
    (hP_le : (P : ℝ) ≤ R_k ^ ((1 : ℝ) / 5))
    (hQ_le : (Q : ℝ) ≤ R_k ^ ((1 : ℝ) / 5))
    (phase : Fin 2) :
    let M : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.sqrt R_k)
    let A₃ : ℕ := 18 * M - P
    let B₃ : ℕ := Nat.floor (convPropBeta true * R_k) + phase.1
    let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
    ∃ A₁ A₂ B₁ B₂ : ℕ,
      1 ≤ A₁ ∧ 1 ≤ A₂ ∧ 1 ≤ A₃ ∧ 1 ≤ B₁ ∧ 1 ≤ B₂ ∧ 1 ≤ B₃ ∧
      (A₁ : ℝ) + (A₂ : ℝ) - (A₃ : ℝ) = (P : ℝ) ∧
      (B₁ : ℝ) - (B₂ : ℝ) - (B₃ : ℝ) = -(Q : ℝ) ∧
      (A₁ : ℝ) + (A₂ : ℝ) ≤ 9 * Real.sqrt R_k ∧
      (A₁ : ℝ) ^ 2 + (B₁ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (A₂ : ℝ) ^ 2 + (B₂ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (A₃ : ℝ) ^ 2 + (B₃ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (135 / 1000 : ℝ) * R_k ≤ w A₁ B₁ ∧
      (68 / 100 : ℝ) * R_k ≤ w A₂ B₂ ∧
      (93 / 100 : ℝ) * R_k ≤ w A₃ B₃ ∧ w A₃ B₃ ≤ (97 / 100 : ℝ) * R_k ∧
      |w A₁ B₁ + w A₂ B₂ - w A₃ B₃ - (N₀ : ℝ)| ≤ 80 / Real.sqrt R_k ∧
      (1 : ℝ) * R_k ≤ w A₁ B₁ + w A₂ B₂ + w A₃ B₃ ∧
      (20 / 100 : ℝ) * R_k ≤ |w A₁ B₁ - w A₂ B₂ - w A₃ B₃| ∧
      (20 / 100 : ℝ) * R_k ≤ |w A₁ B₁ - w A₂ B₂ + w A₃ B₃| ∧
      4 * Real.sqrt R_k ≤ |(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)| ∧
      4 * Real.sqrt R_k ≤ |(A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)| ∧
      4 * Real.sqrt R_k ≤ |(A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)| ∧
      (45 / 100 : ℝ) * R_k ≤ |(B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)| ∧
      (45 / 100 : ℝ) * R_k ≤ |(B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)| ∧
      (45 / 100 : ℝ) * R_k ≤ |(B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)| := by
  intro M A₃ B₃ w
  have ⟨hsq_ge, hsq_le, hcut_sq, hcut_R⟩ := dfh_Rk_basic_bounds hRk
  have hM_le : (M : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt R_k := Nat.floor_le (by positivity)
  have hM_lo : (49 / 100 : ℝ) * Real.sqrt R_k ≤ (M : ℝ) := by
    dsimp only [M]; have := Nat.lt_floor_add_one ((1 / 2 : ℝ) * Real.sqrt R_k)
    linarith only [this, hsq_ge]
  have hM_R : (M : ℝ) ≤ R_k / 800 := by linarith only [hM_le, hsq_le]
  have hN_R : (N₀ : ℝ) ≤ R_k / 8000 := by linarith only [hN_le, hcut_R]
  have hQ_R : (Q : ℝ) ≤ R_k / 8000 := by linarith only [hQ_le, hcut_R]
  have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  have hN1_r : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN1
  have hP_lt_M : P < M := by
    have : (P : ℝ) < (M : ℝ) := by linarith only [hP_le, hcut_sq, hM_lo, hsq_ge]
    exact_mod_cast this
  have hA3_ge1 : 1 ≤ A₃ := by dsimp only [A₃]; omega
  have hA3_cast : (A₃ : ℝ) = 18 * (M : ℝ) - (P : ℝ) := by
    dsimp only [A₃]; rw [Nat.cast_sub (by omega : P ≤ 18 * M)]; push_cast; ring
  have hA3_le : (A₃ : ℝ) ≤ (25 / 1000 : ℝ) * R_k := by
    linarith only [hA3_cast, hM_R, Nat.cast_nonneg (α := ℝ) P]
  have hA3_ge : 8 * Real.sqrt R_k ≤ (A₃ : ℝ) := by
    linarith only [hA3_cast, hM_lo, hP_le, hcut_sq]
  have hph_le : (phase.1 : ℝ) ≤ 1 := by exact_mod_cast (by omega : phase.1 ≤ 1)
  have hph_nn : (0 : ℝ) ≤ (phase.1 : ℝ) := Nat.cast_nonneg _
  have hA3_nn : (0 : ℝ) ≤ (A₃ : ℝ) := Nat.cast_nonneg _
  have hB3_nn : (0 : ℝ) ≤ (B₃ : ℝ) := Nat.cast_nonneg _
  have hB3_le : (B₃ : ℝ) ≤ (34 / 100 : ℝ) * R_k + 1 := by
    dsimp only [B₃, convPropBeta]; simp only [↓reduceIte]; push_cast
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ (34 / 100 : ℝ) * R_k)
    linarith only [this, hph_le]
  have hB3_ge : (34 / 100 : ℝ) * R_k - 1 ≤ (B₃ : ℝ) := by
    dsimp only [B₃, convPropBeta]; simp only [↓reduceIte]; push_cast
    have := Nat.lt_floor_add_one ((34 / 100 : ℝ) * R_k)
    linarith only [this, hph_nn]
  have hB3_ge1 : 1 ≤ B₃ := by
    have : (1 : ℝ) ≤ (B₃ : ℝ) := by linarith only [hB3_ge, hRk]
    exact_mod_cast this
  have h3_sq : (A₃ : ℝ) ^ 2 + (B₃ : ℝ) ^ 2 ≤ R_k ^ 2 := by
    nlinarith only [hA3_nn, hA3_le, hB3_nn, hB3_le, hRk]
  have hw3_lo : (93 / 100 : ℝ) * R_k ≤ w A₃ B₃ := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (93 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA3_nn, hA3_le, hB3_nn, hB3_le, hRk])
  have hw3_hi : w A₃ B₃ ≤ (95 / 100 : ℝ) * R_k := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (95 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA3_nn, hB3_ge, hRk])
  obtain ⟨B1_lo, hB1lo_def⟩ : ∃ b : ℕ, b = Nat.floor ((97 / 100 : ℝ) * R_k) := ⟨_, rfl⟩
  obtain ⟨B1_hi, hB1hi_def⟩ : ∃ b : ℕ, b = Nat.floor ((99 / 100 : ℝ) * R_k) := ⟨_, rfl⟩
  have hB1lo_le : (B1_lo : ℝ) ≤ (97 / 100 : ℝ) * R_k := by
    rw [hB1lo_def]; exact Nat.floor_le (by positivity)
  have hB1lo_ge : (97 / 100 : ℝ) * R_k - 1 < (B1_lo : ℝ) := by
    rw [hB1lo_def]; have := Nat.lt_floor_add_one ((97 / 100 : ℝ) * R_k); linarith only [this]
  have hB1hi_le : (B1_hi : ℝ) ≤ (99 / 100 : ℝ) * R_k := by
    rw [hB1hi_def]; exact Nat.floor_le (by positivity)
  have hB1hi_ge : (99 / 100 : ℝ) * R_k - 1 < (B1_hi : ℝ) := by
    rw [hB1hi_def]; have := Nat.lt_floor_add_one ((99 / 100 : ℝ) * R_k); linarith only [this]
  have hB1_lt : B1_lo < B1_hi := by
    have : (B1_lo : ℝ) < (B1_hi : ℝ) := by linarith only [hB1lo_le, hB1hi_ge, hRk]
    exact_mod_cast this
  have hbox := fun (B1 t : ℕ) (hBl : B1_lo ≤ B1) (hBh : B1 ≤ B1_hi) (ht : t ≤ 4 * M) =>
    convProp_box_bounds_34 hRk hM_R hP_lt_M hQ_R hA3_cast hB3_ge hB3_le
      hB1lo_ge hB1hi_le hBl hBh ht
  let fC : ℕ → ℝ := fun B1 => w (6 * M) B1 + w (12 * M) (B1 - B₃ + Q) - w A₃ B₃
  have hfC_lo : (N₀ : ℝ) ≤ fC B1_lo := by
    dsimp only [fC, w]
    have hB3_le_lo : B₃ ≤ B1_lo := by
      have : (B₃ : ℝ) ≤ (B1_lo : ℝ) := by linarith only [hB3_le, hB1lo_ge, hRk]
      exact_mod_cast this
    have hB2_c : ((B1_lo - B₃ + Q : ℕ) : ℝ) = (B1_lo : ℝ) - (B₃ : ℝ) + (Q : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hB3_le_lo]
    have h1 : (23 / 100 : ℝ) * R_k ≤
        Real.sqrt (R_k ^ 2 - ((6 * M : ℕ) : ℝ) ^ 2 - (B1_lo : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (23 / 100 : ℝ) * R_k)]
      refine Real.sqrt_le_sqrt ?_
      have h6M : ((6 * M : ℕ) : ℝ) ≤ (1 / 100 : ℝ) * R_k := by push_cast; linarith only [hM_R]
      nlinarith only [h6M, Nat.cast_nonneg (α := ℝ) (6 * M), hB1lo_le,
        Nat.cast_nonneg (α := ℝ) B1_lo, hRk]
    have h2 : (76 / 100 : ℝ) * R_k ≤
        Real.sqrt (R_k ^ 2 - ((12 * M : ℕ) : ℝ) ^ 2 - ((B1_lo - B₃ + Q : ℕ) : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (76 / 100 : ℝ) * R_k)]
      refine Real.sqrt_le_sqrt ?_
      have h12M : ((12 * M : ℕ) : ℝ) ≤ (2 / 100 : ℝ) * R_k := by push_cast; linarith only [hM_R]
      have hB2_hi : ((B1_lo - B₃ + Q : ℕ) : ℝ) ≤ (635 / 1000 : ℝ) * R_k := by
        rw [hB2_c]; linarith only [hB1lo_le, hB3_ge, hQ_R, hRk]
      nlinarith only [h12M, Nat.cast_nonneg (α := ℝ) (12 * M), hB2_hi,
        Nat.cast_nonneg (α := ℝ) (B1_lo - B₃ + Q), hRk]
    linarith only [h1, h2, hw3_hi, hN_R, hRk]
  have hfC_hi : fC B1_hi < (N₀ : ℝ) := by
    dsimp only [fC, w]
    have hB3_le_hi : B₃ ≤ B1_hi := by
      have : (B₃ : ℝ) ≤ (B1_hi : ℝ) := by linarith only [hB3_le, hB1hi_ge, hRk]
      exact_mod_cast this
    have hB2_c : ((B1_hi - B₃ + Q : ℕ) : ℝ) = (B1_hi : ℝ) - (B₃ : ℝ) + (Q : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hB3_le_hi]
    have h1 : Real.sqrt (R_k ^ 2 - ((6 * M : ℕ) : ℝ) ^ 2 - (B1_hi : ℝ) ^ 2) ≤
        (15 / 100 : ℝ) * R_k := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (15 / 100 : ℝ) * R_k)]
      exact Real.sqrt_le_sqrt (by nlinarith only [hB1hi_ge, hRk, sq_nonneg ((6 * M : ℕ) : ℝ)])
    have h2 : Real.sqrt (R_k ^ 2 - ((12 * M : ℕ) : ℝ) ^ 2 - ((B1_hi - B₃ + Q : ℕ) : ℝ) ^ 2) ≤
        (765 / 1000 : ℝ) * R_k := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (765 / 1000 : ℝ) * R_k)]
      refine Real.sqrt_le_sqrt ?_
      have hB2_lo : (648 / 1000 : ℝ) * R_k ≤ ((B1_hi - B₃ + Q : ℕ) : ℝ) := by
        rw [hB2_c]; linarith only [hB1hi_ge, hB3_le, hQ_nn, hRk]
      nlinarith only [hB2_lo, hRk, sq_nonneg ((12 * M : ℕ) : ℝ)]
    linarith only [h1, h2, hw3_lo, hN1_r, hRk]
  obtain ⟨B₁, hB1_lo, hB1_lt_hi, hfC_ge, hfC_next⟩ :=
    exists_crossing_ge_lt fC hB1_lt hfC_lo hfC_hi
  have hB1_le : B₁ ≤ B1_hi := le_of_lt hB1_lt_hi
  have hB1_succ_le : B₁ + 1 ≤ B1_hi := Nat.succ_le_of_lt hB1_lt_hi
  have hcstep : fC B₁ - fC (B₁ + 1) ≤ 9 := by
    have hb0 := hbox B₁ 0 hB1_lo hB1_le (Nat.zero_le _)
    have hb1 := hbox (B₁ + 1) 0 (by omega) hB1_succ_le (Nat.zero_le _)
    have hB1_r : (B₁ : ℝ) ≤ (99 / 100 : ℝ) * R_k := by
      have : (B₁ : ℝ) ≤ (B1_hi : ℝ) := by exact_mod_cast hB1_le
      linarith only [this, hB1hi_le]
    have hB3_le_B1 : B₃ ≤ B₁ := by
      have : (B1_lo : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast hB1_lo
      have : (B₃ : ℝ) ≤ (B₁ : ℝ) := by linarith only [this, hB1lo_ge, hB3_le, hRk]
      exact_mod_cast this
    have hB2_succ : (B₁ + 1) - B₃ + Q = (B₁ - B₃ + Q) + 1 := by omega
    have hB2_r : ((B₁ - B₃ + Q : ℕ) : ℝ) ≤ (655 / 1000 : ℝ) * R_k := by
      rw [Nat.cast_add, Nat.cast_sub hB3_le_B1]; linarith only [hB1_r, hB3_ge, hQ_R, hRk]
    have hd1 : w (6 * M) B₁ - w (6 * M) (B₁ + 1) ≤ 8 := by
      have h1 := hb0.2.2.2.2.2.2.2.2.1; have h2 := hb1.2.2.2.2.2.2.2.2.1
      simp only [add_zero] at h1 h2
      have hpos : 0 < w (6 * M) B₁ + w (6 * M) (B₁ + 1) := by linarith only [h1, h2, hRk]
      dsimp only [w] at hpos h1 h2 ⊢
      rw [sqrt_sub_sqrt_eq_div
        (by have := hb0.2.2.2.2.2.2.1; simp only [add_zero] at this; linarith only [this])
        (by have := hb1.2.2.2.2.2.2.1; simp only [add_zero] at this; linarith only [this]) hpos,
        div_le_iff₀ hpos]
      have hnum : (R_k ^ 2 - ((6 * M : ℕ) : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
          (R_k ^ 2 - ((6 * M : ℕ) : ℝ) ^ 2 - ((B₁ + 1 : ℕ) : ℝ) ^ 2) = 2 * (B₁ : ℝ) + 1 := by
        push_cast; ring
      rw [hnum]; nlinarith only [h1, h2, hB1_r, hRk]
    have hd2 : w (12 * M) (B₁ - B₃ + Q) - w (12 * M) ((B₁ + 1) - B₃ + Q) ≤ 1 := by
      rw [hB2_succ]
      set b2 := B₁ - B₃ + Q
      have h1 := hb0.2.2.2.2.2.2.2.2.2.2.1; have h2 := hb1.2.2.2.2.2.2.2.2.2.2.1
      simp only [Nat.sub_zero, hB2_succ] at h1 h2
      have hpos : 0 < w (12 * M) b2 + w (12 * M) (b2 + 1) := by linarith only [h1, h2, hRk]
      dsimp only [w] at hpos h1 h2 ⊢
      rw [sqrt_sub_sqrt_eq_div
        (by have := hb0.2.2.2.2.2.2.2.1; simp only [Nat.sub_zero] at this; linarith only [this])
        (by have := hb1.2.2.2.2.2.2.2.1; simp only [Nat.sub_zero, hB2_succ] at this
            linarith only [this]) hpos, div_le_iff₀ hpos]
      have hnum : (R_k ^ 2 - ((12 * M : ℕ) : ℝ) ^ 2 - (b2 : ℝ) ^ 2) -
          (R_k ^ 2 - ((12 * M : ℕ) : ℝ) ^ 2 - ((b2 + 1 : ℕ) : ℝ) ^ 2) = 2 * (b2 : ℝ) + 1 := by
        push_cast; ring
      rw [hnum]; nlinarith only [h1, h2, hB2_r, hRk]
    dsimp only [fC]; linarith only [hd1, hd2]
  set B₂ : ℕ := B₁ - B₃ + Q
  have hbox_t : ∀ t : ℕ, t ≤ 4 * M →
      (6 * M + t : ℝ) ^ 2 + (B₁ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      ((12 * M - t : ℕ) : ℝ) ^ 2 + (B₂ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (135 / 1000 : ℝ) * R_k ≤ w (6 * M + t) B₁ ∧ w (6 * M + t) B₁ ≤ (32 / 100 : ℝ) * R_k ∧
      (68 / 100 : ℝ) * R_k ≤ w (12 * M - t) B₂ := fun t ht => by
    have hb := hbox B₁ t hB1_lo hB1_le ht
    exact ⟨by have := hb.2.2.2.2.2.2.1; push_cast at this; exact this,
      hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
      by linarith only [hb.2.2.2.2.2.2.2.2.2.1, hRk],
      by linarith only [hb.2.2.2.2.2.2.2.2.2.2.1, hRk]⟩
  obtain ⟨t, ht_le, hres⟩ := convProp_fine_search hRk hM_le hM_lo hbox_t hfC_ge
    (by linarith only [hfC_next, hcstep])
  have hbt := hbox B₁ t hB1_lo hB1_le ht_le
  set A₁ : ℕ := 6 * M + t
  set A₂ : ℕ := 12 * M - t
  have hA1_c : (A₁ : ℝ) = 6 * (M : ℝ) + (t : ℝ) := by dsimp only [A₁]; push_cast; ring
  have hA2_c : (A₂ : ℝ) = 12 * (M : ℝ) - (t : ℝ) := by
    dsimp only [A₂]; rw [Nat.cast_sub (by omega : t ≤ 12 * M)]; push_cast; ring
  have ht_r : (t : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast ht_le
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
  have hB1_lo_r : (97 / 100 : ℝ) * R_k - 1 < (B₁ : ℝ) := by
    have : (B1_lo : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast hB1_lo
    linarith only [this, hB1lo_ge]
  have hB1_hi_r : (B₁ : ℝ) ≤ (99 / 100 : ℝ) * R_k := by
    have : (B₁ : ℝ) ≤ (B1_hi : ℝ) := by exact_mod_cast hB1_le
    linarith only [this, hB1hi_le]
  have hB2_lo_r : (625 / 1000 : ℝ) * R_k ≤ (B₂ : ℝ) := by
    linarith only [hbt.2.2.2.2.2.1, hB1_lo_r, hB3_le, hQ_nn, hRk]
  have hB2_hi_r : (B₂ : ℝ) ≤ (655 / 1000 : ℝ) * R_k := by
    linarith only [hbt.2.2.2.2.2.1, hB1_hi_r, hB3_ge, hQ_R, hRk]
  have hw1_lo := hbt.2.2.2.2.2.2.2.2.1
  have hw1_hi := hbt.2.2.2.2.2.2.2.2.2.1
  have hw2_lo := hbt.2.2.2.2.2.2.2.2.2.2.1
  have hw2_hi := hbt.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨A₁, A₂, B₁, B₂, hbt.1, hbt.2.1, hA3_ge1, hbt.2.2.1, hbt.2.2.2.1, hB3_ge1,
    hbt.2.2.2.2.1, hbt.2.2.2.2.2.1, ?_, hbt.2.2.2.2.2.2.1, hbt.2.2.2.2.2.2.2.1, h3_sq,
    hw1_lo, by linarith only [hw2_lo, hRk], hw3_lo, by linarith only [hw3_hi, hRk], hres,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hA1_c, hA2_c, hM_le]
  · linarith only [hw1_lo, hw2_lo, hw3_lo, hRk]
  · rw [abs_of_neg (by linarith only [hw1_hi, hw2_lo, hw3_lo, hRk])]
    linarith only [hw1_hi, hw2_lo, hw3_lo, hRk]
  · rw [abs_of_pos (by linarith only [hw1_lo, hw2_hi, hw3_lo, hRk])]
    linarith only [hw1_lo, hw2_hi, hw3_lo, hRk]
  · rw [abs_of_pos (by linarith only [hA1_c, hA2_c, hA3_ge, hM_lo, hsq_ge])]
    linarith only [hA1_c, hA2_c, hA3_ge, hM_lo, hsq_ge]
  · rw [abs_of_pos (by linarith only [hA1_c, hA2_c, hA3_ge, hM_le, ht_nn, hsq_ge])]
    linarith only [hA1_c, hA2_c, hA3_ge, hM_le, ht_nn, hsq_ge]
  · rw [abs_of_neg (by linarith only [hA1_c, hA2_c, hA3_ge, hM_le, ht_r, hsq_ge])]
    linarith only [hA1_c, hA2_c, hA3_ge, hM_le, ht_r, hsq_ge]
  · rw [abs_of_pos (by linarith only [hB1_lo_r, hB2_lo_r, hB3_ge, hRk])]
    linarith only [hB1_lo_r, hB2_lo_r, hB3_ge, hRk]
  · rw [abs_of_pos (by linarith only [hB1_lo_r, hB2_lo_r, hB3_le, hRk])]
    linarith only [hB1_lo_r, hB2_lo_r, hB3_le, hRk]
  · rw [abs_of_pos (by linarith only [hB1_lo_r, hB2_hi_r, hB3_ge, hRk])]
    linarith only [hB1_lo_r, hB2_hi_r, hB3_ge, hRk]

lemma convProp_exists_triple (is34 : Bool) {R_k : ℝ} (hRk : (200000 : ℝ) ≤ R_k)
    {N₀ P Q : ℕ} (hN1 : 1 ≤ N₀) (_hP1 : 1 ≤ P)
    (hN_le : (N₀ : ℝ) ≤ R_k ^ ((1 : ℝ) / 5))
    (hP_le : (P : ℝ) ≤ R_k ^ ((1 : ℝ) / 5))
    (hQ_le : (Q : ℝ) ≤ R_k ^ ((1 : ℝ) / 5))
    (phase : Fin 2) :
    let M : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.sqrt R_k)
    let A₃ : ℕ := 18 * M - P
    let B₃ : ℕ := Nat.floor (convPropBeta is34 * R_k) + phase.1
    let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
    ∃ A₁ A₂ B₁ B₂ : ℕ,
      1 ≤ A₁ ∧ 1 ≤ A₂ ∧ 1 ≤ A₃ ∧ 1 ≤ B₁ ∧ 1 ≤ B₂ ∧ 1 ≤ B₃ ∧
      (A₁ : ℝ) + (A₂ : ℝ) - (A₃ : ℝ) = (P : ℝ) ∧
      (B₁ : ℝ) - (B₂ : ℝ) - (B₃ : ℝ) = -(Q : ℝ) ∧
      (A₁ : ℝ) + (A₂ : ℝ) ≤ 9 * Real.sqrt R_k ∧
      (A₁ : ℝ) ^ 2 + (B₁ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (A₂ : ℝ) ^ 2 + (B₂ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (A₃ : ℝ) ^ 2 + (B₃ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (135 / 1000 : ℝ) * R_k ≤ w A₁ B₁ ∧
      (68 / 100 : ℝ) * R_k ≤ w A₂ B₂ ∧
      (93 / 100 : ℝ) * R_k ≤ w A₃ B₃ ∧ w A₃ B₃ ≤ (97 / 100 : ℝ) * R_k ∧
      |w A₁ B₁ + w A₂ B₂ - w A₃ B₃ - (N₀ : ℝ)| ≤ 80 / Real.sqrt R_k ∧
      (1 : ℝ) * R_k ≤ w A₁ B₁ + w A₂ B₂ + w A₃ B₃ ∧
      (20 / 100 : ℝ) * R_k ≤ |w A₁ B₁ - w A₂ B₂ - w A₃ B₃| ∧
      (20 / 100 : ℝ) * R_k ≤ |w A₁ B₁ - w A₂ B₂ + w A₃ B₃| ∧
      4 * Real.sqrt R_k ≤ |(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)| ∧
      4 * Real.sqrt R_k ≤ |(A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)| ∧
      4 * Real.sqrt R_k ≤ |(A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)| ∧
      (45 / 100 : ℝ) * R_k ≤ |(B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)| ∧
      (45 / 100 : ℝ) * R_k ≤ |(B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)| ∧
      (45 / 100 : ℝ) * R_k ≤ |(B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)| := by
  cases is34
  · exact convProp_exists_triple_26 hRk hN1 _hP1 hN_le hP_le hQ_le phase
  · exact convProp_exists_triple_34 hRk hN1 _hP1 hN_le hP_le hQ_le phase

/-- Phase determinant `|sin(π Δω₃)| ≥ 1/2` and `|Δω₃| ≤ 3/4` for both `β ∈ {26/100, 34/100}`. -/
lemma convProp_phase_det (is34 : Bool) {R_k : ℝ} (hRk : (200000 : ℝ) ≤ R_k)
    {P : ℕ} (hP_le : (P : ℝ) ≤ R_k ^ ((1 : ℝ) / 5)) :
    let M : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.sqrt R_k)
    let A₃ : ℕ := 18 * M - P
    let B₃0 : ℕ := Nat.floor (convPropBeta is34 * R_k)
    let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
    (1 : ℝ) / 2 ≤ |Real.sin (Real.pi * (w A₃ B₃0 - w A₃ (B₃0 + 1)))| ∧
    |w A₃ (B₃0 + 1) - w A₃ B₃0| ≤ 3 / 4 := by
  intro M A₃ B₃0 w
  have ⟨hsq_ge, hsq_le, hcut_sq, _⟩ := dfh_Rk_basic_bounds hRk
  have hM_le : (M : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt R_k := Nat.floor_le (by positivity)
  have hM_lo : (49 / 100 : ℝ) * Real.sqrt R_k ≤ (M : ℝ) := by
    dsimp only [M]; have := Nat.lt_floor_add_one ((1 / 2 : ℝ) * Real.sqrt R_k)
    linarith only [this, hsq_ge]
  have hP_le_18M : P ≤ 18 * M := by
    have : (P : ℝ) ≤ 18 * (M : ℝ) := by linarith only [hP_le, hcut_sq, hM_lo, hsq_ge]
    exact_mod_cast this
  have hA3_le : (A₃ : ℝ) ≤ (25 / 1000 : ℝ) * R_k := by
    dsimp only [A₃]; rw [Nat.cast_sub hP_le_18M]; push_cast
    linarith only [hM_le, hsq_le, Nat.cast_nonneg (α := ℝ) P]
  have hA3_nn : (0 : ℝ) ≤ (A₃ : ℝ) := Nat.cast_nonneg _
  have hB0_nn : (0 : ℝ) ≤ (B₃0 : ℝ) := Nat.cast_nonneg _
  have hdiff_lo_hi : (1 / 4 : ℝ) ≤ w A₃ B₃0 - w A₃ (B₃0 + 1) ∧
      w A₃ B₃0 - w A₃ (B₃0 + 1) ≤ 3 / 4 := by
    cases is34
    · have hB0_le : (B₃0 : ℝ) ≤ (26 / 100 : ℝ) * R_k := by
        dsimp only [B₃0, convPropBeta]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.floor_le (by positivity)
      have hB0_ge : (26 / 100 : ℝ) * R_k - 1 < (B₃0 : ℝ) := by
        dsimp only [B₃0, convPropBeta]; simp only [Bool.false_eq_true, ↓reduceIte]
        have := Nat.lt_floor_add_one ((26 / 100 : ℝ) * R_k); linarith only [this]
      have hw0_lo : (96 / 100 : ℝ) * R_k ≤ w A₃ B₃0 := by
        dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (96 / 100 : ℝ) * R_k)]
        exact Real.sqrt_le_sqrt (by nlinarith only [hA3_nn, hA3_le, hB0_nn, hB0_le, hRk])
      have hw0_hi : w A₃ B₃0 ≤ (97 / 100 : ℝ) * R_k := by
        dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (97 / 100 : ℝ) * R_k)]
        exact Real.sqrt_le_sqrt (by nlinarith only [hA3_nn, hB0_ge, hRk])
      have hw1_lo : (96 / 100 : ℝ) * R_k ≤ w A₃ (B₃0 + 1) := by
        dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (96 / 100 : ℝ) * R_k)]
        exact Real.sqrt_le_sqrt (by push_cast; nlinarith only [hA3_nn, hA3_le, hB0_nn, hB0_le, hRk])
      have hw1_hi : w A₃ (B₃0 + 1) ≤ (97 / 100 : ℝ) * R_k := by
        dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (97 / 100 : ℝ) * R_k)]
        exact Real.sqrt_le_sqrt (by push_cast; nlinarith only [hA3_nn, hB0_ge, hRk])
      have hpos : 0 < w A₃ B₃0 + w A₃ (B₃0 + 1) := by linarith only [hw0_lo, hw1_lo, hRk]
      have hdiff : w A₃ B₃0 - w A₃ (B₃0 + 1) =
          (2 * (B₃0 : ℝ) + 1) / (w A₃ B₃0 + w A₃ (B₃0 + 1)) := by
        dsimp only [w]
        rw [sqrt_sub_sqrt_eq_div (by nlinarith only [hA3_nn, hA3_le, hB0_nn, hB0_le, hRk])
          (by push_cast; nlinarith only [hA3_nn, hA3_le, hB0_nn, hB0_le, hRk]) hpos]
        congr 1; push_cast; ring
      exact ⟨by rw [hdiff, le_div_iff₀ hpos]; linarith only [hB0_ge, hw0_hi, hw1_hi, hRk],
        by rw [hdiff, div_le_iff₀ hpos]; linarith only [hB0_le, hw0_lo, hw1_lo, hRk]⟩
    · have hB0_le : (B₃0 : ℝ) ≤ (34 / 100 : ℝ) * R_k := by
        dsimp only [B₃0, convPropBeta]; simp only [↓reduceIte]
        exact Nat.floor_le (by positivity)
      have hB0_ge : (34 / 100 : ℝ) * R_k - 1 < (B₃0 : ℝ) := by
        dsimp only [B₃0, convPropBeta]; simp only [↓reduceIte]
        have := Nat.lt_floor_add_one ((34 / 100 : ℝ) * R_k); linarith only [this]
      have hw0_lo : (93 / 100 : ℝ) * R_k ≤ w A₃ B₃0 := by
        dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (93 / 100 : ℝ) * R_k)]
        exact Real.sqrt_le_sqrt (by nlinarith only [hA3_nn, hA3_le, hB0_nn, hB0_le, hRk])
      have hw0_hi : w A₃ B₃0 ≤ (95 / 100 : ℝ) * R_k := by
        dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (95 / 100 : ℝ) * R_k)]
        exact Real.sqrt_le_sqrt (by nlinarith only [hA3_nn, hB0_ge, hRk])
      have hw1_lo : (93 / 100 : ℝ) * R_k ≤ w A₃ (B₃0 + 1) := by
        dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (93 / 100 : ℝ) * R_k)]
        exact Real.sqrt_le_sqrt (by push_cast; nlinarith only [hA3_nn, hA3_le, hB0_nn, hB0_le, hRk])
      have hw1_hi : w A₃ (B₃0 + 1) ≤ (95 / 100 : ℝ) * R_k := by
        dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (95 / 100 : ℝ) * R_k)]
        exact Real.sqrt_le_sqrt (by push_cast; nlinarith only [hA3_nn, hB0_ge, hRk])
      have hpos : 0 < w A₃ B₃0 + w A₃ (B₃0 + 1) := by linarith only [hw0_lo, hw1_lo, hRk]
      have hdiff : w A₃ B₃0 - w A₃ (B₃0 + 1) =
          (2 * (B₃0 : ℝ) + 1) / (w A₃ B₃0 + w A₃ (B₃0 + 1)) := by
        dsimp only [w]
        rw [sqrt_sub_sqrt_eq_div (by nlinarith only [hA3_nn, hA3_le, hB0_nn, hB0_le, hRk])
          (by push_cast; nlinarith only [hA3_nn, hA3_le, hB0_nn, hB0_le, hRk]) hpos]
        congr 1; push_cast; ring
      exact ⟨by rw [hdiff, le_div_iff₀ hpos]; linarith only [hB0_ge, hw0_hi, hw1_hi, hRk],
        by rw [hdiff, div_le_iff₀ hpos]; linarith only [hB0_le, hw0_lo, hw1_lo, hRk]⟩
  refine ⟨(half_le_sin_pi_mul hdiff_lo_hi.1 hdiff_lo_hi.2).trans (le_abs_self _), ?_⟩
  rw [abs_le]; constructor <;> linarith only [hdiff_lo_hi.1, hdiff_lo_hi.2]

/-- Two-angle `2×2` direction determinant:
`(w₃(26)/R_k)(B₃(34)/R_k) - (w₃(34)/R_k)(B₃(26)/R_k) ≥ 7/100`. -/
lemma convProp_angle_det {R_k : ℝ} (hRk : (200000 : ℝ) ≤ R_k)
    {P : ℕ} (hP_le : (P : ℝ) ≤ R_k ^ ((1 : ℝ) / 5)) :
    let M : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.sqrt R_k)
    let A₃ : ℕ := 18 * M - P
    let B26 : ℕ := Nat.floor (convPropBeta false * R_k)
    let B34 : ℕ := Nat.floor (convPropBeta true * R_k)
    let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
    (7 / 100 : ℝ) ≤
      (w A₃ B26 / R_k) * ((B34 : ℝ) / R_k) - (w A₃ B34 / R_k) * ((B26 : ℝ) / R_k) ∧
    |w A₃ B26 / R_k| ≤ 1 ∧ |w A₃ B34 / R_k| ≤ 1 ∧
    |(B26 : ℝ) / R_k| ≤ 1 ∧ |(B34 : ℝ) / R_k| ≤ 1 := by
  intro M A₃ B26 B34 w
  have ⟨hsq_ge, hsq_le, hcut_sq, _⟩ := dfh_Rk_basic_bounds hRk
  have hRk_pos : 0 < R_k := by linarith only [hRk]
  have hM_le : (M : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt R_k := Nat.floor_le (by positivity)
  have hM_lo : (49 / 100 : ℝ) * Real.sqrt R_k ≤ (M : ℝ) := by
    dsimp only [M]; have := Nat.lt_floor_add_one ((1 / 2 : ℝ) * Real.sqrt R_k)
    linarith only [this, hsq_ge]
  have hP_le_18M : P ≤ 18 * M := by
    have : (P : ℝ) ≤ 18 * (M : ℝ) := by linarith only [hP_le, hcut_sq, hM_lo, hsq_ge]
    exact_mod_cast this
  have hA3_le : (A₃ : ℝ) ≤ (25 / 1000 : ℝ) * R_k := by
    dsimp only [A₃]; rw [Nat.cast_sub hP_le_18M]; push_cast
    linarith only [hM_le, hsq_le, Nat.cast_nonneg (α := ℝ) P]
  have hA3_nn : (0 : ℝ) ≤ (A₃ : ℝ) := Nat.cast_nonneg _
  have hB26_le : (B26 : ℝ) ≤ (26 / 100 : ℝ) * R_k := by
    dsimp only [B26, convPropBeta]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.floor_le (by positivity)
  have hB26_nn : (0 : ℝ) ≤ (B26 : ℝ) := Nat.cast_nonneg _
  have hB34_le : (B34 : ℝ) ≤ (34 / 100 : ℝ) * R_k := by
    dsimp only [B34, convPropBeta]; simp only [↓reduceIte]
    exact Nat.floor_le (by positivity)
  have hB34_ge : (34 / 100 : ℝ) * R_k - 1 < (B34 : ℝ) := by
    dsimp only [B34, convPropBeta]; simp only [↓reduceIte]
    have := Nat.lt_floor_add_one ((34 / 100 : ℝ) * R_k); linarith only [this]
  have hB34_nn : (0 : ℝ) ≤ (B34 : ℝ) := Nat.cast_nonneg _
  have hw26_lo : (96 / 100 : ℝ) * R_k ≤ w A₃ B26 := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (96 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA3_nn, hA3_le, hB26_nn, hB26_le, hRk])
  have hw26_hi : w A₃ B26 ≤ R_k := by
    dsimp only [w]
    exact (Real.sqrt_le_sqrt (by linarith only [sq_nonneg (A₃ : ℝ), sq_nonneg (B26 : ℝ)])).trans_eq
      (Real.sqrt_sq hRk_pos.le)
  have hw34_hi : w A₃ B34 ≤ (945 / 1000 : ℝ) * R_k := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (945 / 1000 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA3_nn, hB34_ge, hRk])
  have hw26_nn : 0 ≤ w A₃ B26 := Real.sqrt_nonneg _
  have hw34_nn : 0 ≤ w A₃ B34 := Real.sqrt_nonneg _
  have hr_w26 : (96 / 100 : ℝ) ≤ w A₃ B26 / R_k := (le_div_iff₀ hRk_pos).mpr hw26_lo
  have hr_w34 : w A₃ B34 / R_k ≤ (945 / 1000 : ℝ) := (div_le_iff₀ hRk_pos).mpr hw34_hi
  have hr_B26 : (B26 : ℝ) / R_k ≤ (26 / 100 : ℝ) := (div_le_iff₀ hRk_pos).mpr hB26_le
  have hr_B34 : (339 / 1000 : ℝ) ≤ (B34 : ℝ) / R_k :=
    (le_div_iff₀ hRk_pos).mpr (by linarith only [hB34_ge, hRk])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [hr_w26, hr_w34, hr_B26, hr_B34,
      div_nonneg hw34_nn hRk_pos.le, div_nonneg hB26_nn hRk_pos.le]
  · rw [abs_of_nonneg (div_nonneg hw26_nn hRk_pos.le)]
    exact (div_le_one hRk_pos).mpr hw26_hi
  · rw [abs_of_nonneg (div_nonneg hw34_nn hRk_pos.le)]; linarith only [hr_w34]
  · rw [abs_of_nonneg (div_nonneg hB26_nn hRk_pos.le)]; linarith only [hr_B26]
  · rw [abs_of_nonneg (div_nonneg hB34_nn hRk_pos.le)]
    exact (div_le_one hRk_pos).mpr (by linarith only [hB34_le, hRk])

/-- Exact 1D axial derivative product-to-sum identity. -/
private lemma convProp_trig_d0_id (ω₁ ω₂ ω₃ L u : ℝ) :
    (ω₁ * Real.cos (ω₁ * u) * Real.sin (ω₂ * u) + ω₂ * Real.sin (ω₁ * u) * Real.cos (ω₂ * u)) *
      Real.sin (ω₃ * (L - u)) =
    (1 / 4 : ℝ) * (ω₁ + ω₂) * Real.cos ((ω₁ + ω₂ + ω₃) * u - ω₃ * L) -
    (1 / 4 : ℝ) * (ω₁ + ω₂) * Real.cos ((ω₁ + ω₂ - ω₃) * u + ω₃ * L) -
    (1 / 4 : ℝ) * (ω₁ - ω₂) * Real.cos ((ω₁ - ω₂ + ω₃) * u - ω₃ * L) +
    (1 / 4 : ℝ) * (ω₁ - ω₂) * Real.cos ((ω₁ - ω₂ - ω₃) * u + ω₃ * L) := by
  have h1 : (ω₁ + ω₂ + ω₃) * u - ω₃ * L = (ω₁ * u + ω₂ * u) - (ω₃ * L - ω₃ * u) := by ring
  have h2 : (ω₁ + ω₂ - ω₃) * u + ω₃ * L = (ω₁ * u + ω₂ * u) + (ω₃ * L - ω₃ * u) := by ring
  have h3 : (ω₁ - ω₂ + ω₃) * u - ω₃ * L = (ω₁ * u - ω₂ * u) - (ω₃ * L - ω₃ * u) := by ring
  have h4 : (ω₁ - ω₂ - ω₃) * u + ω₃ * L = (ω₁ * u - ω₂ * u) + (ω₃ * L - ω₃ * u) := by ring
  have h5 : ω₃ * (L - u) = ω₃ * L - ω₃ * u := by ring
  rw [h1, h2, h3, h4, h5]
  simp only [Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]; ring

/-- Exact 1D transverse derivative product-to-sum identity. -/
private lemma convProp_trig_d2_id (α₁ α₂ α₃ u : ℝ) :
    (α₁ * Real.cos (α₁ * u) * Real.sin (α₂ * u) + α₂ * Real.sin (α₁ * u) * Real.cos (α₂ * u)) *
      Real.sin (α₃ * u) =
    (1 / 4 : ℝ) * (α₁ + α₂) * Real.cos ((α₁ + α₂ - α₃) * u) -
    (1 / 4 : ℝ) * (α₁ + α₂) * Real.cos ((α₁ + α₂ + α₃) * u) -
    (1 / 4 : ℝ) * (α₁ - α₂) * Real.cos ((α₁ - α₂ - α₃) * u) +
    (1 / 4 : ℝ) * (α₁ - α₂) * Real.cos ((α₁ - α₂ + α₃) * u) := by
  have h1 : (α₁ + α₂ - α₃) * u = (α₁ * u + α₂ * u) - α₃ * u := by ring
  have h2 : (α₁ + α₂ + α₃) * u = (α₁ * u + α₂ * u) + α₃ * u := by ring
  have h3 : (α₁ - α₂ - α₃) * u = (α₁ * u - α₂ * u) - α₃ * u := by ring
  have h4 : (α₁ - α₂ + α₃) * u = (α₁ * u - α₂ * u) + α₃ * u := by ring
  rw [h1, h2, h3, h4]
  simp only [Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]; ring

/-- Exact 1D axial 3-sine identity for `sin(ω₁ u) sin(ω₂ u) sin(ω₃ (L - u))`. -/
private lemma convProp_trig_s0_id (ω₁ ω₂ ω₃ L u : ℝ) :
    Real.sin (ω₁ * u) * Real.sin (ω₂ * u) * Real.sin (ω₃ * (L - u)) =
    (1 / 4 : ℝ) * Real.sin ((ω₁ + ω₂ + ω₃) * u - ω₃ * L) +
    (1 / 4 : ℝ) * Real.sin ((ω₁ - ω₂ - ω₃) * u + ω₃ * L) +
    (1 / 4 : ℝ) * Real.sin ((-ω₁ + ω₂ - ω₃) * u + ω₃ * L) -
    (1 / 4 : ℝ) * Real.sin ((ω₁ + ω₂ - ω₃) * u + ω₃ * L) := by
  have h := sin_mul_three_eq (ω₁ * u) (ω₂ * u) (ω₃ * (L - u))
  have e1 : ω₁ * u + ω₂ * u - ω₃ * (L - u) = (ω₁ + ω₂ + ω₃) * u - ω₃ * L := by ring
  have e2 : ω₁ * u - ω₂ * u + ω₃ * (L - u) = (ω₁ - ω₂ - ω₃) * u + ω₃ * L := by ring
  have e3 : ω₁ * u + ω₂ * u + ω₃ * (L - u) = (ω₁ + ω₂ - ω₃) * u + ω₃ * L := by ring
  have e4 : ω₁ * u - ω₂ * u - ω₃ * (L - u) = -((-ω₁ + ω₂ - ω₃) * u + ω₃ * L) := by ring
  rw [e1, e2, e3, e4, Real.sin_neg] at h
  linarith only [h]

/-- Exact 1D 3-`dirSine1D` expansion: `dirSine1D (a-1) * dirSine1D (b-1) * dirSine1D (c-1)`. -/
private lemma convProp_dirSine_triple_eq {L : ℝ} (hL : 0 < L) {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (t : ℝ) :
    dirSine1D L (a - 1) t * dirSine1D L (b - 1) t * dirSine1D L (c - 1) t =
      (1 / (2 * L)) * Real.sqrt (2 / L) *
        (Real.sin ((Real.pi * ((a : ℝ) + (b : ℝ) - (c : ℝ)) / L) * (t + L / 2)) +
         Real.sin ((Real.pi * ((a : ℝ) - (b : ℝ) + (c : ℝ)) / L) * (t + L / 2)) +
         Real.sin ((Real.pi * (-(a : ℝ) + (b : ℝ) + (c : ℝ)) / L) * (t + L / 2)) -
         Real.sin ((Real.pi * ((a : ℝ) + (b : ℝ) + (c : ℝ)) / L) * (t + L / 2))) := by
  unfold dirSine1D
  have ha' : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by rw [Nat.cast_sub ha]; push_cast; ring
  have hb' : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by rw [Nat.cast_sub hb]; push_cast; ring
  have hc' : ((c - 1 : ℕ) : ℝ) + 1 = (c : ℝ) := by rw [Nat.cast_sub hc]; push_cast; ring
  rw [ha', hb', hc']
  have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  have h3 := sin_mul_three_eq (Real.pi * (a : ℝ) * (t + L / 2) / L)
    (Real.pi * (b : ℝ) * (t + L / 2) / L) (Real.pi * (c : ℝ) * (t + L / 2) / L)
  have hprod : (Real.sqrt (2 / L) * Real.sin (Real.pi * (a : ℝ) * (t + L / 2) / L)) *
      (Real.sqrt (2 / L) * Real.sin (Real.pi * (b : ℝ) * (t + L / 2) / L)) *
      (Real.sqrt (2 / L) * Real.sin (Real.pi * (c : ℝ) * (t + L / 2) / L)) =
      (2 / L) * Real.sqrt (2 / L) *
        (Real.sin (Real.pi * (a : ℝ) * (t + L / 2) / L) *
         Real.sin (Real.pi * (b : ℝ) * (t + L / 2) / L) *
         Real.sin (Real.pi * (c : ℝ) * (t + L / 2) / L)) := by
    calc _ = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * Real.sqrt (2 / L) *
          (Real.sin (Real.pi * (a : ℝ) * (t + L / 2) / L) *
           Real.sin (Real.pi * (b : ℝ) * (t + L / 2) / L) *
           Real.sin (Real.pi * (c : ℝ) * (t + L / 2) / L)) := by ring
      _ = _ := by rw [hsq]
  rw [hprod, h3]
  have e1 : Real.pi * (a : ℝ) * (t + L / 2) / L + Real.pi * (b : ℝ) * (t + L / 2) / L -
      Real.pi * (c : ℝ) * (t + L / 2) / L =
      (Real.pi * ((a : ℝ) + (b : ℝ) - (c : ℝ)) / L) * (t + L / 2) := by ring
  have e2 : Real.pi * (a : ℝ) * (t + L / 2) / L - Real.pi * (b : ℝ) * (t + L / 2) / L +
      Real.pi * (c : ℝ) * (t + L / 2) / L =
      (Real.pi * ((a : ℝ) - (b : ℝ) + (c : ℝ)) / L) * (t + L / 2) := by ring
  have e3 : Real.pi * (a : ℝ) * (t + L / 2) / L - Real.pi * (b : ℝ) * (t + L / 2) / L -
      Real.pi * (c : ℝ) * (t + L / 2) / L =
      -((Real.pi * (-(a : ℝ) + (b : ℝ) + (c : ℝ)) / L) * (t + L / 2)) := by ring
  have e4 : Real.pi * (a : ℝ) * (t + L / 2) / L + Real.pi * (b : ℝ) * (t + L / 2) / L +
      Real.pi * (c : ℝ) * (t + L / 2) / L =
      (Real.pi * ((a : ℝ) + (b : ℝ) + (c : ℝ)) / L) * (t + L / 2) := by ring
  rw [e1, e2, e3, e4, Real.sin_neg]; ring

/-- Simple `2×2` Cramer's-rule inversion for `|a₁ x + b₁ y| ≤ E`, `|a₂ x + b₂ y| ≤ E` with
`|aᵢ|, |bᵢ| ≤ 1` and `|a₁ b₂ - a₂ b₁| ≥ 7/100`. -/
private lemma convProp_cramer_2x2 {a₁ b₁ a₂ b₂ x y E : ℝ}
    (ha1 : |a₁| ≤ 1) (hb1 : |b₁| ≤ 1) (ha2 : |a₂| ≤ 1) (hb2 : |b₂| ≤ 1)
    (hdet : (7 / 100 : ℝ) ≤ |a₁ * b₂ - a₂ * b₁|)
    (h1 : |a₁ * x + b₁ * y| ≤ E) (h2 : |a₂ * x + b₂ * y| ≤ E) :
    |x| ≤ 30 * E ∧ |y| ≤ 30 * E := by
  have hE : 0 ≤ E := (abs_nonneg _).trans h1
  have hx : |x| * |a₁ * b₂ - a₂ * b₁| ≤ 2 * E := by
    rw [← abs_mul, show x * (a₁ * b₂ - a₂ * b₁) =
      b₂ * (a₁ * x + b₁ * y) - b₁ * (a₂ * x + b₂ * y) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 : |b₂| * |a₁ * x + b₁ * y| ≤ 1 * E :=
      mul_le_mul hb2 h1 (abs_nonneg _) zero_le_one
    have t2 : |b₁| * |a₂ * x + b₂ * y| ≤ 1 * E :=
      mul_le_mul hb1 h2 (abs_nonneg _) zero_le_one
    linarith only [t1, t2]
  have hy : |y| * |a₁ * b₂ - a₂ * b₁| ≤ 2 * E := by
    rw [← abs_mul, show y * (a₁ * b₂ - a₂ * b₁) =
      a₁ * (a₂ * x + b₂ * y) - a₂ * (a₁ * x + b₁ * y) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 : |a₁| * |a₂ * x + b₂ * y| ≤ 1 * E :=
      mul_le_mul ha1 h2 (abs_nonneg _) zero_le_one
    have t2 : |a₂| * |a₁ * x + b₁ * y| ≤ 1 * E :=
      mul_le_mul ha2 h1 (abs_nonneg _) zero_le_one
    linarith only [t1, t2]
  have hlo_x := mul_le_mul_of_nonneg_left hdet (abs_nonneg x)
  have hlo_y := mul_le_mul_of_nonneg_left hdet (abs_nonneg y)
  exact ⟨by linarith only [hlo_x, hx, hE], by linarith only [hlo_y, hy, hE]⟩

/-- Raw `V₀` and `V₂` modal integrals using `√(2/L) sin/cos(π Q (x₂ + L/2) / L)` uniformly
for all `Q : ℕ` (including `Q = 0`). -/
private noncomputable def convPropSV0 (L : ℝ) (V₀ : R3 → ℝ) (N₀ P Q : ℕ) : ℝ :=
  ∫ x in boxSetND b3 L, V₀ x *
    ((Real.sqrt (2 / L) * Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) *
     (Real.sqrt (2 / L) * Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L)) *
     (Real.sqrt (2 / L) * Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)))

private noncomputable def convPropCV0 (L : ℝ) (V₀ : R3 → ℝ) (N₀ P Q : ℕ) : ℝ :=
  ∫ x in boxSetND b3 L, V₀ x *
    ((Real.sqrt (2 / L) * Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) *
     (Real.sqrt (2 / L) * Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L)) *
     (Real.sqrt (2 / L) * Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)))

private noncomputable def convPropSV2 (L : ℝ) (V₂ : R3 → ℝ) (N₀ P Q : ℕ) : ℝ :=
  ∫ x in boxSetND b3 L, V₂ x *
    ((Real.sqrt (2 / L) * Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) *
     (Real.sqrt (2 / L) * Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L)) *
     (Real.sqrt (2 / L) * Real.cos (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)))

private noncomputable def convPropCV2 (L : ℝ) (V₂ : R3 → ℝ) (N₀ P Q : ℕ) : ℝ :=
  ∫ x in boxSetND b3 L, V₂ x *
    ((Real.sqrt (2 / L) * Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) *
     (Real.sqrt (2 / L) * Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L)) *
     (Real.sqrt (2 / L) * Real.cos (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)))

private lemma abs_convPropRaw_le {L M_V : ℝ} (hL : 0 < L) (hMV : 0 ≤ M_V)
    {V : R3 → ℝ} (hV_c : Continuous V) (hV_b : ∀ x ∈ closedBox3 L, |V x| ≤ M_V)
    (N₀ P Q : ℕ) :
    |convPropSV0 L V N₀ P Q| ≤ 2 * Real.sqrt 2 * L * Real.sqrt L * M_V ∧
    |convPropCV0 L V N₀ P Q| ≤ 2 * Real.sqrt 2 * L * Real.sqrt L * M_V ∧
    |convPropSV2 L V N₀ P Q| ≤ 2 * Real.sqrt 2 * L * Real.sqrt L * M_V ∧
    |convPropCV2 L V N₀ P Q| ≤ 2 * Real.sqrt 2 * L * Real.sqrt L * M_V := by
  have haux : ∀ (f0 f1 f2 : ℝ → ℝ), Continuous f0 → Continuous f1 → Continuous f2 →
      (∀ t, |f0 t| ≤ Real.sqrt (2 / L)) → (∀ t, |f1 t| ≤ Real.sqrt (2 / L)) →
      (∀ t, |f2 t| ≤ Real.sqrt (2 / L)) →
      |∫ x in boxSetND b3 L, V x * (f0 (x 0) * f1 (x 1) * f2 (x 2))| ≤
        2 * Real.sqrt 2 * L * Real.sqrt L * M_V := by
    intro f0 f1 f2 hf0 hf1 hf2 hb0 hb1 hb2
    have hc : Continuous (fun x : R3 => V x * (f0 (x 0) * f1 (x 1) * f2 (x 2))) :=
      hV_c.mul (((hf0.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).mul
        (hf1.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
        (hf2.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
    refine abs_integral_le_integral_abs.trans ?_
    have hi1 := (integrableOn_boxSetND_of_continuousR b3 L hc).abs
    have hi2 := integrableOn_boxSetND_of_continuousR b3 L
      (f := fun _ => M_V * Real.sqrt (2 / L) ^ 3) continuous_const
    refine (MeasureTheory.setIntegral_mono_on hi1 hi2 (measurableSet_boxSetND b3 L)
      fun x hx => ?_).trans_eq ?_
    · have hxcl := dfh_boxSetND_subset_closedBox3 hx
      rw [abs_mul, abs_mul, abs_mul]
      have h1 : |f0 (x 0)| * |f1 (x 1)| * |f2 (x 2)| ≤ Real.sqrt (2 / L) ^ 3 := by
        rw [pow_three, ← mul_assoc]
        exact mul_le_mul (mul_le_mul (hb0 _) (hb1 _) (abs_nonneg _) (Real.sqrt_nonneg _))
          (hb2 _) (abs_nonneg _) (by positivity)
      exact mul_le_mul (hV_b x hxcl) h1 (by positivity) hMV
    · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
        volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
      have hsq : Real.sqrt (2 / L) ^ 3 = (2 / L) * Real.sqrt (2 / L) := by
        rw [pow_three, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
      have hsq2L : Real.sqrt (2 / L) = Real.sqrt 2 / Real.sqrt L :=
        Real.sqrt_div (by norm_num) L
      rw [hsq, hsq2L]
      have hsqL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
      have hsqL2 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
      calc L ^ 3 * (M_V * (2 / L * (Real.sqrt 2 / Real.sqrt L)))
          = 2 * Real.sqrt 2 * L * (L / Real.sqrt L) * M_V := by
            field_simp [hL.ne', hsqL_ne]
        _ = 2 * Real.sqrt 2 * L * (Real.sqrt L * Real.sqrt L / Real.sqrt L) * M_V := by
            rw [hsqL2]
        _ = 2 * Real.sqrt 2 * L * Real.sqrt L * M_V := by
            rw [mul_div_cancel_right₀ _ hsqL_ne]
  have hs : ∀ (n : ℕ), Continuous (fun t => Real.sqrt (2 / L) * Real.sin (Real.pi * (n : ℝ) *
      (t + L / 2) / L)) ∧ ∀ t, |Real.sqrt (2 / L) * Real.sin (Real.pi * (n : ℝ) *
      (t + L / 2) / L)| ≤ Real.sqrt (2 / L) := fun n =>
    ⟨continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul (continuous_id.add continuous_const)).div_const L)),
     fun t => by
       rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
       exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)⟩
  have hc : ∀ (n : ℕ), Continuous (fun t => Real.sqrt (2 / L) * Real.cos (Real.pi * (n : ℝ) *
      (t + L / 2) / L)) ∧ ∀ t, |Real.sqrt (2 / L) * Real.cos (Real.pi * (n : ℝ) *
      (t + L / 2) / L)| ≤ Real.sqrt (2 / L) := fun n =>
    ⟨continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul (continuous_id.add continuous_const)).div_const L)),
     fun t => by
       rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
       exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)⟩
  exact ⟨haux _ _ _ (hs N₀).1 (hs P).1 (hs Q).1 (hs N₀).2 (hs P).2 (hs Q).2,
    haux _ _ _ (hc N₀).1 (hs P).1 (hs Q).1 (hc N₀).2 (hs P).2 (hs Q).2,
    haux _ _ _ (hs N₀).1 (hs P).1 (hc Q).1 (hs N₀).2 (hs P).2 (hc Q).2,
    haux _ _ _ (hc N₀).1 (hs P).1 (hc Q).1 (hc N₀).2 (hs P).2 (hc Q).2⟩

private lemma convProp_pref_mul_raw_le {L M_V : ℝ} (hL : 0 < L) (_hMV : 0 ≤ M_V) :
    (Real.sqrt (L / 2) / (16 * L ^ 2)) * (2 * Real.sqrt 2 * L * Real.sqrt L * M_V) =
      (1 / 8 : ℝ) * M_V := by
  have hsqL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqL2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
  rw [Real.sqrt_div hL.le 2]
  field_simp [hL.ne', hsqL_ne, hsq2_ne]; rw [hsqL2]; ring


/-- **Exact `V₀` Axial + Transverse Derivative IBP Isolation:**
Dividing `∫ V₀ h (g₂ ∂₀ g₁ + g₁ ∂₀ g₂)` by `k = π R_k / L` isolates
`(√(L/2) / (16 L²)) * (w₃ / R_k) * (sin(θ) * S_V0 - cos(θ) * C_V0)` up to
`((50 / π) * (2 M_V + L M_dV) + (400 π + 10) * M_V) / √R_k` (100% `L`-dimensionless!). -/
private lemma convProp_V0_iso {L k M_V M_dV : ℝ} (hL : 0 < L)
    (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV)
    (hRk : (200000 : ℝ) ≤ k * L / Real.pi)
    {V₀ : R3 → ℝ} (hV0_cd : ContDiff ℝ 1 V₀)
    (hV0_b : ∀ x ∈ closedBox3 L, |V₀ x| ≤ M_V)
    (hdV0_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j V₀ x| ≤ M_dV)
    {N₀ P Q A₁ A₂ A₃ B₁ B₂ B₃ : ℕ}
    (hA1 : 1 ≤ A₁) (hA2 : 1 ≤ A₂) (hA3 : 1 ≤ A₃)
    (hB1 : 1 ≤ B₁) (hB2 : 1 ≤ B₂) (hB3 : 1 ≤ B₃)
    (hN_le : (N₀ : ℝ) ≤ (k * L / Real.pi) ^ ((1 : ℝ) / 5))
    (hA_res : (A₁ : ℝ) + (A₂ : ℝ) - (A₃ : ℝ) = (P : ℝ))
    (hB_res : (B₁ : ℝ) - (B₂ : ℝ) - (B₃ : ℝ) = -(Q : ℝ))
    (hw_res : |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
               Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
               Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) - (N₀ : ℝ)| ≤
               80 / Real.sqrt (k * L / Real.pi))
    (hw_sum_lo : (1 : ℝ) * (k * L / Real.pi) ≤
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) +
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2))
    (hw_sp1 : (20 / 100 : ℝ) * (k * L / Real.pi) ≤
      |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2)|)
    (hw_sp2 : (20 / 100 : ℝ) * (k * L / Real.pi) ≤
      |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) +
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2)|)
    (hA_sp1 : 4 * Real.sqrt (k * L / Real.pi) ≤ |(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)|)
    (hA_sp2 : 4 * Real.sqrt (k * L / Real.pi) ≤ |(A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)|)
    (hA_sp3 : 4 * Real.sqrt (k * L / Real.pi) ≤ |(A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)|)
    (hB_sp1 : (45 / 100 : ℝ) * (k * L / Real.pi) ≤ |(B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)|)
    (hB_sp2 : (45 / 100 : ℝ) * (k * L / Real.pi) ≤ |(B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)|)
    (hB_sp3 : (45 / 100 : ℝ) * (k * L / Real.pi) ≤ |(B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)|) :
    let R_k := k * L / Real.pi
    let w₃ := Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2)
    let θ := wgPropFreq L k (A₃ - 1) (B₃ - 1) * L
    let g₁ := topFaceHelmProp L k (A₁ - 1) (B₁ - 1)
    let g₂ := topFaceHelmProp L k (A₂ - 1) (B₂ - 1)
    let h := botFaceHelmProp L k (A₃ - 1) (B₃ - 1)
    |(1 / k) * (∫ x in boxSetND b3 L, V₀ x * h x *
        (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0)) -
      (Real.sqrt (L / 2) / (16 * L ^ 2)) * (w₃ / R_k) *
        (Real.sin θ * convPropSV0 L V₀ N₀ P Q - Real.cos θ * convPropCV0 L V₀ N₀ P Q)| ≤
      ((50 / Real.pi) * (2 * M_V + L * M_dV) + (400 * Real.pi + 10) * M_V) / Real.sqrt R_k := by
  intro R_k w₃ θ g₁ g₂ h
  have ⟨hsq_ge, _, hcut_sq, _⟩ := dfh_Rk_basic_bounds hRk
  have hRk_pos : 0 < R_k := by linarith only [hRk]
  have hsq_pos : 0 < Real.sqrt R_k := by linarith only [hsq_ge]
  have hsq2 : Real.sqrt R_k ^ 2 = R_k := Real.sq_sqrt hRk_pos.le
  have hR_ge_sq : Real.sqrt R_k ≤ R_k := by nlinarith only [hsq_ge, hsq2]
  have hk_eq : k = (Real.pi / L) * R_k := by
    dsimp only [R_k]; field_simp [hL.ne', Real.pi_ne_zero]
  set w₁ := Real.sqrt (R_k ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2)
  set w₂ := Real.sqrt (R_k ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2)
  set ω₁ := wgPropFreq L k (A₁ - 1) (B₁ - 1)
  set ω₂ := wgPropFreq L k (A₂ - 1) (B₂ - 1)
  set ω₃ := wgPropFreq L k (A₃ - 1) (B₃ - 1)
  have hω1_eq : ω₁ = (Real.pi / L) * w₁ := wgPropFreq_eq_scaled hL hA1 hB1
  have hω2_eq : ω₂ = (Real.pi / L) * w₂ := wgPropFreq_eq_scaled hL hA2 hB2
  have hω3_eq : ω₃ = (Real.pi / L) * w₃ := wgPropFreq_eq_scaled hL hA3 hB3
  have hw1_le : w₁ ≤ R_k := by
    dsimp only [w₁]
    exact (Real.sqrt_le_sqrt (by linarith only [sq_nonneg (A₁ : ℝ), sq_nonneg (B₁ : ℝ)])).trans_eq
      (Real.sqrt_sq hRk_pos.le)
  have hw2_le : w₂ ≤ R_k := by
    dsimp only [w₂]
    exact (Real.sqrt_le_sqrt (by linarith only [sq_nonneg (A₂ : ℝ), sq_nonneg (B₂ : ℝ)])).trans_eq
      (Real.sqrt_sq hRk_pos.le)
  have hw3_le : w₃ ≤ R_k := by
    dsimp only [w₃]
    exact (Real.sqrt_le_sqrt (by linarith only [sq_nonneg (A₃ : ℝ), sq_nonneg (B₃ : ℝ)])).trans_eq
      (Real.sqrt_sq hRk_pos.le)
  have hw1_nn : 0 ≤ w₁ := Real.sqrt_nonneg _
  have hw2_nn : 0 ≤ w₂ := Real.sqrt_nonneg _
  have hw3_nn : 0 ≤ w₃ := Real.sqrt_nonneg _
  have hrat_sum : |(ω₁ + ω₂) / k| ≤ 2 := by
    rw [hω1_eq, hω2_eq, hk_eq, show ((Real.pi / L) * w₁ + (Real.pi / L) * w₂) /
      ((Real.pi / L) * R_k) = (w₁ + w₂) / R_k by field_simp [hL.ne', Real.pi_ne_zero]]
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hRk_pos]; linarith only [hw1_le, hw2_le]
  have hrat_diff : |(ω₁ - ω₂) / k| ≤ 1 := by
    rw [hω1_eq, hω2_eq, hk_eq, show ((Real.pi / L) * w₁ - (Real.pi / L) * w₂) /
      ((Real.pi / L) * R_k) = (w₁ - w₂) / R_k by field_simp [hL.ne', Real.pi_ne_zero]]
    rw [abs_div, abs_of_pos hRk_pos, div_le_one hRk_pos, abs_le]
    exact ⟨by linarith only [hw1_nn, hw2_le], by linarith only [hw1_le, hw2_nn]⟩
  let PA : R3 → ℝ := fun x =>
    dirSine1D L (A₁ - 1) (x 1) * dirSine1D L (A₂ - 1) (x 1) * dirSine1D L (A₃ - 1) (x 1)
  let PB : R3 → ℝ := fun x =>
    dirSine1D L (B₁ - 1) (x 2) * dirSine1D L (B₂ - 1) (x 2) * dirSine1D L (B₃ - 1) (x 2)
  have hPA_c : Continuous PA :=
    (((dirSine1D_contDiff L (A₁ - 1)).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
     ((dirSine1D_contDiff L (A₂ - 1)).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
    ((dirSine1D_contDiff L (A₃ - 1)).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)
  have hPB_c : Continuous PB :=
    (((dirSine1D_contDiff L (B₁ - 1)).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mul
     ((dirSine1D_contDiff L (B₂ - 1)).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)).mul
    ((dirSine1D_contDiff L (B₃ - 1)).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hsq2L : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  have hPA_b : ∀ x, |PA x| ≤ (2 / L) * Real.sqrt (2 / L) := fun x => by
    dsimp only [PA]; rw [abs_mul, abs_mul]
    calc _ ≤ Real.sqrt (2 / L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
          mul_le_mul (mul_le_mul (abs_dirSine1D_le hL _ _) (abs_dirSine1D_le hL _ _)
            (abs_nonneg _) (Real.sqrt_nonneg _)) (abs_dirSine1D_le hL _ _)
            (abs_nonneg _) (by positivity)
      _ = _ := by rw [hsq2L]
  have hPB_b : ∀ x, |PB x| ≤ (2 / L) * Real.sqrt (2 / L) := fun x => by
    dsimp only [PB]; rw [abs_mul, abs_mul]
    calc _ ≤ Real.sqrt (2 / L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
          mul_le_mul (mul_le_mul (abs_dirSine1D_le hL _ _) (abs_dirSine1D_le hL _ _)
            (abs_nonneg _) (Real.sqrt_nonneg _)) (abs_dirSine1D_le hL _ _)
            (abs_nonneg _) (by positivity)
      _ = _ := by rw [hsq2L]
  have hPAPB_b : ∀ x ∈ closedBox3 L, |PA x * PB x| ≤ (2 / L) ^ 3 := fun x _ => by
    rw [abs_mul]
    calc |PA x| * |PB x| ≤ ((2 / L) * Real.sqrt (2 / L)) * ((2 / L) * Real.sqrt (2 / L)) :=
          mul_le_mul (hPA_b x) (hPB_b x) (abs_nonneg _) (by positivity)
      _ = (2 / L) ^ 2 * (Real.sqrt (2 / L) * Real.sqrt (2 / L)) := by ring
      _ = (2 / L) ^ 3 := by rw [hsq2L]; ring
  -- Step 1: Axial expansion + IBP on the 3 spurious cosine modes
  let I_ax : ℝ := -(1 / 4 : ℝ) * ((ω₁ + ω₂) / k) *
    ∫ x in boxSetND b3 L, V₀ x * (PA x * PB x) *
      Real.cos ((ω₁ + ω₂ - ω₃) * (x 0 + L / 2) + θ)
  have hstep1 : |(1 / k) * (∫ x in boxSetND b3 L, V₀ x * h x *
        (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0)) - I_ax| ≤
      (40 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k := by
    have hcos_c : ∀ Ω φ : ℝ, Continuous (fun x : R3 =>
        V₀ x * (PA x * PB x) * Real.cos (Ω * (x 0 + L / 2) + φ)) := fun Ω φ =>
      (hV0_cd.continuous.mul (hPA_c.mul hPB_c)).mul (Real.continuous_cos.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
          continuous_const)).add continuous_const))
    have hpt : ∀ x : R3, (1 / k) * (V₀ x * h x *
        (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0)) =
        ((1 / 4 : ℝ) * ((ω₁ + ω₂) / k)) *
          (V₀ x * (PA x * PB x) * Real.cos ((ω₁ + ω₂ + ω₃) * (x 0 + L / 2) + (-θ))) +
        (-(1 / 4 : ℝ) * ((ω₁ + ω₂) / k)) *
          (V₀ x * (PA x * PB x) * Real.cos ((ω₁ + ω₂ - ω₃) * (x 0 + L / 2) + θ)) +
        (-(1 / 4 : ℝ) * ((ω₁ - ω₂) / k)) *
          (V₀ x * (PA x * PB x) * Real.cos ((ω₁ - ω₂ + ω₃) * (x 0 + L / 2) + (-θ))) +
        ((1 / 4 : ℝ) * ((ω₁ - ω₂) / k)) *
          (V₀ x * (PA x * PB x) * Real.cos ((ω₁ - ω₂ - ω₃) * (x 0 + L / 2) + θ)) := by
      intro x
      dsimp only [g₁, g₂, h, PA, PB, θ]
      rw [gradR3_topFaceHelmProp_apply, gradR3_topFaceHelmProp_apply]
      dsimp only [topFaceHelmProp, botFaceHelmProp]
      have hLsub : L / 2 - x 0 = L - (x 0 + L / 2) := by ring
      rw [hLsub]
      have hfactor : (1 / k) * (V₀ x *
          (Real.sin (ω₃ * (L - (x 0 + L / 2))) * dirSine1D L (A₃ - 1) (x 1) *
            dirSine1D L (B₃ - 1) (x 2)) *
          ((Real.sin (ω₂ * (x 0 + L / 2)) * dirSine1D L (A₂ - 1) (x 1) *
              dirSine1D L (B₂ - 1) (x 2)) *
            (ω₁ * Real.cos (ω₁ * (x 0 + L / 2)) * dirSine1D L (A₁ - 1) (x 1) *
              dirSine1D L (B₁ - 1) (x 2)) +
           (Real.sin (ω₁ * (x 0 + L / 2)) * dirSine1D L (A₁ - 1) (x 1) *
              dirSine1D L (B₁ - 1) (x 2)) *
            (ω₂ * Real.cos (ω₂ * (x 0 + L / 2)) * dirSine1D L (A₂ - 1) (x 1) *
              dirSine1D L (B₂ - 1) (x 2)))) =
          (1 / k) * V₀ x *
            ((dirSine1D L (A₁ - 1) (x 1) * dirSine1D L (A₂ - 1) (x 1) *
                dirSine1D L (A₃ - 1) (x 1)) *
             (dirSine1D L (B₁ - 1) (x 2) * dirSine1D L (B₂ - 1) (x 2) *
                dirSine1D L (B₃ - 1) (x 2))) *
            ((ω₁ * Real.cos (ω₁ * (x 0 + L / 2)) * Real.sin (ω₂ * (x 0 + L / 2)) +
              ω₂ * Real.sin (ω₁ * (x 0 + L / 2)) * Real.cos (ω₂ * (x 0 + L / 2))) *
              Real.sin (ω₃ * (L - (x 0 + L / 2)))) := by ring
      rw [hfactor, convProp_trig_d0_id]
      simp only [sub_eq_add_neg]; ring
    have hsplit : (1 / k) * (∫ x in boxSetND b3 L, V₀ x * h x *
        (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0)) - I_ax =
        ((1 / 4 : ℝ) * ((ω₁ + ω₂) / k)) *
          (∫ x in boxSetND b3 L, V₀ x * (PA x * PB x) *
            Real.cos ((ω₁ + ω₂ + ω₃) * (x 0 + L / 2) + (-θ))) +
        (-(1 / 4 : ℝ) * ((ω₁ - ω₂) / k)) *
          (∫ x in boxSetND b3 L, V₀ x * (PA x * PB x) *
            Real.cos ((ω₁ - ω₂ + ω₃) * (x 0 + L / 2) + (-θ))) +
        ((1 / 4 : ℝ) * ((ω₁ - ω₂) / k)) *
          (∫ x in boxSetND b3 L, V₀ x * (PA x * PB x) *
            Real.cos ((ω₁ - ω₂ - ω₃) * (x 0 + L / 2) + θ)) := by
      rw [← integral_const_mul, MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
      have i1 := (integrableOn_boxSetND_of_continuousR b3 L
        (hcos_c (ω₁ + ω₂ + ω₃) (-θ))).const_mul ((1 / 4 : ℝ) * ((ω₁ + ω₂) / k))
      have i2 := (integrableOn_boxSetND_of_continuousR b3 L
        (hcos_c (ω₁ + ω₂ - ω₃) θ)).const_mul (-(1 / 4 : ℝ) * ((ω₁ + ω₂) / k))
      have i3 := (integrableOn_boxSetND_of_continuousR b3 L
        (hcos_c (ω₁ - ω₂ + ω₃) (-θ))).const_mul (-(1 / 4 : ℝ) * ((ω₁ - ω₂) / k))
      have i4 := (integrableOn_boxSetND_of_continuousR b3 L
        (hcos_c (ω₁ - ω₂ - ω₃) θ)).const_mul ((1 / 4 : ℝ) * ((ω₁ - ω₂) / k))
      rw [dfc_integral_add4 i1 i2 i3 i4,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      dsimp only [I_ax]; ring
    rw [hsplit]
    have hH_ind : ∀ (y : Fin 2 → ℝ) (t : ℝ),
        (PA (boxPoint b3 0 t y) * PB (boxPoint b3 0 t y)) =
        (PA (boxPoint b3 0 0 y) * PB (boxPoint b3 0 0 y)) := fun y t => by
      dsimp only [PA, PB]
      rw [dfc_boxPoint_ne 0 1 (by decide) t y, dfc_boxPoint_ne 0 2 (by decide) t y,
        dfc_boxPoint_ne 0 1 (by decide) 0 y, dfc_boxPoint_ne 0 2 (by decide) 0 y]
    have hibp : ∀ (Ω φ : ℝ), (20 / 100 : ℝ) * (Real.pi / L) * R_k ≤ |Ω| →
        |∫ x in boxSetND b3 L, V₀ x * (PA x * PB x) * Real.cos (Ω * (x 0 + L / 2) + φ)| ≤
          (40 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k := by
      intro Ω φ hΩ
      have hΩ_pos : 0 < |Ω| := lt_of_lt_of_le (by positivity) hΩ
      have hb := abs_boxIntegral_mul_cos_coord_le (G := V₀) (H := fun x => PA x * PB x)
        (M_G := M_V) (M_dG := M_dV) (M_H := (2 / L) ^ 3) (Ω := Ω) (φ := φ)
        hL hMV hMdV (by positivity) (abs_pos.mp hΩ_pos) 0 hV0_cd (hPA_c.mul hPB_c)
        hH_ind hPAPB_b hV0_b (hdV0_b 0)
      refine hb.trans ?_
      have hΩ' : (20 / 100 : ℝ) * (Real.pi / L) * Real.sqrt R_k ≤ |Ω| :=
        (mul_le_mul_of_nonneg_left hR_ge_sq (by positivity)).trans hΩ
      have h1 := div_le_div_of_nonneg_left
        (by positivity : 0 ≤ L ^ 2 * (2 / L) ^ 3 * (2 * M_V + L * M_dV))
        (by positivity : 0 < (20 / 100 : ℝ) * (Real.pi / L) * Real.sqrt R_k) hΩ'
      exact h1.trans_eq (by field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']; ring)
    have hΩ1 : (20 / 100 : ℝ) * (Real.pi / L) * R_k ≤ |ω₁ + ω₂ + ω₃| := by
      rw [hω1_eq, hω2_eq, hω3_eq, show (Real.pi / L) * w₁ + (Real.pi / L) * w₂ +
        (Real.pi / L) * w₃ = (Real.pi / L) * (w₁ + w₂ + w₃) by ring, abs_mul,
        abs_of_pos (div_pos Real.pi_pos hL), abs_of_nonneg (by positivity)]
      nlinarith only [hw_sum_lo, div_pos Real.pi_pos hL, hRk]
    have hΩ2 : (20 / 100 : ℝ) * (Real.pi / L) * R_k ≤ |ω₁ - ω₂ + ω₃| := by
      rw [hω1_eq, hω2_eq, hω3_eq, show (Real.pi / L) * w₁ - (Real.pi / L) * w₂ +
        (Real.pi / L) * w₃ = (Real.pi / L) * (w₁ - w₂ + w₃) by ring, abs_mul,
        abs_of_pos (div_pos Real.pi_pos hL)]
      have := mul_le_mul_of_nonneg_left hw_sp2 (div_pos Real.pi_pos hL).le
      linarith only [this]
    have hΩ3 : (20 / 100 : ℝ) * (Real.pi / L) * R_k ≤ |ω₁ - ω₂ - ω₃| := by
      rw [hω1_eq, hω2_eq, hω3_eq, show (Real.pi / L) * w₁ - (Real.pi / L) * w₂ -
        (Real.pi / L) * w₃ = (Real.pi / L) * (w₁ - w₂ - w₃) by ring, abs_mul,
        abs_of_pos (div_pos Real.pi_pos hL)]
      have := mul_le_mul_of_nonneg_left hw_sp1 (div_pos Real.pi_pos hL).le
      linarith only [this]
    have hb_1 := hibp _ (-θ) hΩ1
    have hb_2 := hibp _ (-θ) hΩ2
    have hb_3 := hibp _ θ hΩ3
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
    have t1 : |(1 / 4 : ℝ)| * |(ω₁ + ω₂) / k| *
        |∫ x in boxSetND b3 L, V₀ x * (PA x * PB x) *
          Real.cos ((ω₁ + ω₂ + ω₃) * (x 0 + L / 2) + (-θ))| ≤
        (1 / 2 : ℝ) * ((40 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k) := by
      have hc1 : |(1 / 4 : ℝ)| * |(ω₁ + ω₂) / k| ≤ 1 / 2 := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith only [hrat_sum]
      exact mul_le_mul hc1 hb_1 (abs_nonneg _) (by norm_num)
    have t2 : |-(1 / 4 : ℝ)| * |(ω₁ - ω₂) / k| *
        |∫ x in boxSetND b3 L, V₀ x * (PA x * PB x) *
          Real.cos ((ω₁ - ω₂ + ω₃) * (x 0 + L / 2) + (-θ))| ≤
        (1 / 4 : ℝ) * ((40 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k) := by
      have hc2 : |-(1 / 4 : ℝ)| * |(ω₁ - ω₂) / k| ≤ 1 / 4 := by
        rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith only [hrat_diff]
      exact mul_le_mul hc2 hb_2 (abs_nonneg _) (by norm_num)
    have t3 : |(1 / 4 : ℝ)| * |(ω₁ - ω₂) / k| *
        |∫ x in boxSetND b3 L, V₀ x * (PA x * PB x) *
          Real.cos ((ω₁ - ω₂ - ω₃) * (x 0 + L / 2) + θ)| ≤
        (1 / 4 : ℝ) * ((40 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k) := by
      have hc3 : |(1 / 4 : ℝ)| * |(ω₁ - ω₂) / k| ≤ 1 / 4 := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith only [hrat_diff]
      exact mul_le_mul hc3 hb_3 (abs_nonneg _) (by norm_num)
    linarith only [t1, t2, t3]
  -- Step 2: Shift `(ω₁ + ω₂ - ω₃) → π N₀ / L` and `(ω₁ + ω₂) / k → w₃ / R_k`
  let I_sh : ℝ := -(1 / 4 : ℝ) * (w₃ / R_k) *
    ∫ x in boxSetND b3 L, V₀ x * (PA x * PB x) *
      Real.cos ((Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2) + θ)
  have hstep2 : |I_ax - I_sh| ≤ (400 * Real.pi + 10) * M_V / Real.sqrt R_k := by
    set J_old := ∫ x in boxSetND b3 L, V₀ x * (PA x * PB x) *
      Real.cos ((ω₁ + ω₂ - ω₃) * (x 0 + L / 2) + θ)
    set J_new := ∫ x in boxSetND b3 L, V₀ x * (PA x * PB x) *
      Real.cos ((Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2) + θ)
    have hJ_diff : |J_old - J_new| ≤ 640 * Real.pi * M_V / Real.sqrt R_k := by
      have hb := abs_boxIntegral_trig_freq_shift_cos_le (G := V₀) (H := fun x => PA x * PB x)
        (M_G := M_V) (M_H := (2 / L) ^ 3) (Ω := ω₁ + ω₂ - ω₃)
        (Ω₀ := Real.pi * (N₀ : ℝ) / L) (φ := θ) hL hMV (by positivity)
        hV0_cd.continuous (hPA_c.mul hPB_c) hV0_b hPAPB_b
      have hΔΩ : |(ω₁ + ω₂ - ω₃) - Real.pi * (N₀ : ℝ) / L| ≤
          (Real.pi / L) * (80 / Real.sqrt R_k) := by
        rw [hω1_eq, hω2_eq, hω3_eq, show (Real.pi / L) * w₁ + (Real.pi / L) * w₂ -
          (Real.pi / L) * w₃ - Real.pi * (N₀ : ℝ) / L =
          (Real.pi / L) * (w₁ + w₂ - w₃ - (N₀ : ℝ)) by ring,
          abs_mul, abs_of_pos (div_pos Real.pi_pos hL)]
        exact mul_le_mul_of_nonneg_left hw_res (div_pos Real.pi_pos hL).le
      refine hb.trans ((mul_le_mul_of_nonneg_left hΔΩ (by positivity)).trans_eq ?_)
      field_simp [hL.ne', hsq_pos.ne']; ring
    have hJ_new_b : |J_new| ≤ 8 * M_V := by
      have hc_n : Continuous (fun x : R3 => V₀ x * (PA x * PB x) *
          Real.cos ((Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2) + θ)) :=
        (hV0_cd.continuous.mul (hPA_c.mul hPB_c)).mul (Real.continuous_cos.comp
          ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
            continuous_const)).add continuous_const))
      refine abs_integral_le_integral_abs.trans ?_
      refine (MeasureTheory.setIntegral_mono_on
        (integrableOn_boxSetND_of_continuousR b3 L hc_n).abs
        (integrableOn_boxSetND_of_continuousR b3 L (f := fun _ => M_V * (2 / L) ^ 3)
          continuous_const)
        (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
      · have hxcl := dfh_boxSetND_subset_closedBox3 hx
        rw [abs_mul, abs_mul]
        calc |V₀ x| * |PA x * PB x| * |Real.cos _| ≤ (M_V * (2 / L) ^ 3) * 1 :=
              mul_le_mul (mul_le_mul (hV0_b x hxcl) (hPAPB_b x hxcl) (abs_nonneg _) hMV)
                (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
          _ = M_V * (2 / L) ^ 3 := mul_one _
      · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
          volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
        field_simp [hL.ne']; ring
    have hcoeff_diff : |(ω₁ + ω₂) / k - w₃ / R_k| ≤ 2 / Real.sqrt R_k := by
      rw [hω1_eq, hω2_eq, hk_eq, show ((Real.pi / L) * w₁ + (Real.pi / L) * w₂) /
        ((Real.pi / L) * R_k) - w₃ / R_k = ((w₁ + w₂ - w₃ - (N₀ : ℝ)) + (N₀ : ℝ)) / R_k by
        field_simp [hL.ne', Real.pi_ne_zero]; ring, abs_div, abs_of_pos hRk_pos]
      have hnum : |(w₁ + w₂ - w₃ - (N₀ : ℝ)) + (N₀ : ℝ)| ≤ 2 * Real.sqrt R_k := by
        have h1 : |w₁ + w₂ - w₃ - (N₀ : ℝ)| ≤ 1 :=
          hw_res.trans ((div_le_one hsq_pos).mpr (by linarith only [hsq_ge]))
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N₀)]
        linarith only [h1, hN_le, hcut_sq, hsq_ge]
      rw [div_le_div_iff₀ hRk_pos hsq_pos]; nlinarith only [hnum, hsq_pos, hsq2]
    have hdecomp : I_ax - I_sh =
        -(1 / 4 : ℝ) * ((ω₁ + ω₂) / k) * (J_old - J_new) -
        (1 / 4 : ℝ) * ((ω₁ + ω₂) / k - w₃ / R_k) * J_new := by
      dsimp only [I_ax, I_sh, J_old, J_new]; ring
    rw [hdecomp]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have t1 : (1 / 4 : ℝ) * |(ω₁ + ω₂) / k| * |J_old - J_new| ≤
        320 * Real.pi * M_V / Real.sqrt R_k := by
      have hc1 : (1 / 4 : ℝ) * |(ω₁ + ω₂) / k| ≤ 1 / 2 := by linarith only [hrat_sum]
      exact (mul_le_mul hc1 hJ_diff (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    have t2 : (1 / 4 : ℝ) * |(ω₁ + ω₂) / k - w₃ / R_k| * |J_new| ≤ 4 * M_V / Real.sqrt R_k := by
      have h1 := mul_le_mul hcoeff_diff hJ_new_b (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      calc (1 / 4 : ℝ) * |(ω₁ + ω₂) / k - w₃ / R_k| * |J_new|
          = (1 / 4 : ℝ) * (|(ω₁ + ω₂) / k - w₃ / R_k| * |J_new|) := by ring
        _ ≤ (1 / 4 : ℝ) * (2 / Real.sqrt R_k * (8 * M_V)) := h2
        _ = _ := by ring
    have hnn : 0 ≤ M_V / Real.sqrt R_k := by positivity
    have hpi : 0 < Real.pi := Real.pi_pos
    calc _ ≤ 320 * Real.pi * M_V / Real.sqrt R_k + 4 * M_V / Real.sqrt R_k := add_le_add t1 t2
      _ = (320 * Real.pi + 4) * (M_V / Real.sqrt R_k) := by ring
      _ ≤ (400 * Real.pi + 10) * (M_V / Real.sqrt R_k) := by nlinarith only [hnn, hpi]
      _ = _ := by ring
  -- Step 3: Transverse `x₁` isolation
  let c0 : R3 → ℝ := fun x => Real.cos ((Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2) + θ)
  let s1 : R3 → ℝ := fun x => Real.sqrt (2 / L) * Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L)
  let s2 : R3 → ℝ := fun x => Real.sqrt (2 / L) * Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)
  have hc0_c : Continuous c0 := Real.continuous_cos.comp
    ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
      continuous_const)).add continuous_const)
  have hs1_c : Continuous s1 := continuous_const.mul (Real.continuous_sin.comp
    ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
      continuous_const)).div_const L))
  have hs2_c : Continuous s2 := continuous_const.mul (Real.continuous_sin.comp
    ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
      continuous_const)).div_const L))
  let I_x1 : ℝ := -(1 / (8 * L)) * (w₃ / R_k) *
    ∫ x in boxSetND b3 L, V₀ x * (c0 x * PB x) * s1 x
  have hstep3 : |I_sh - I_x1| ≤ (5 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k := by
    have hH_b : ∀ x ∈ closedBox3 L, |c0 x * PB x| ≤ (2 / L) * Real.sqrt (2 / L) := fun x _ => by
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one _) (hPB_b x) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have hH_ind : ∀ (y : Fin 2 → ℝ) (t : ℝ),
        (c0 (boxPoint b3 1 t y) * PB (boxPoint b3 1 t y)) =
        (c0 (boxPoint b3 1 0 y) * PB (boxPoint b3 1 0 y)) := fun y t => by
      dsimp only [c0, PB]
      rw [dfc_boxPoint_ne 1 0 (by decide) t y, dfc_boxPoint_ne 1 2 (by decide) t y,
        dfc_boxPoint_ne 1 0 (by decide) 0 y, dfc_boxPoint_ne 1 2 (by decide) 0 y]
    have hsin_c : ∀ Ω : ℝ, Continuous (fun x : R3 =>
        V₀ x * (c0 x * PB x) * Real.sin (Ω * (x 1 + L / 2) + 0)) := fun Ω =>
      (hV0_cd.continuous.mul (hc0_c.mul hPB_c)).mul (Real.continuous_sin.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
          continuous_const)).add continuous_const))
    have hpt : ∀ x : R3, V₀ x * (PA x * PB x) * c0 x =
        ((1 / (2 * L)) * (V₀ x * (c0 x * PB x) * s1 x)) +
        ((1 / (2 * L)) * Real.sqrt (2 / L)) *
          (V₀ x * (c0 x * PB x) *
            Real.sin ((Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) / L) * (x 1 + L / 2) + 0)) +
        ((1 / (2 * L)) * Real.sqrt (2 / L)) *
          (V₀ x * (c0 x * PB x) *
            Real.sin ((Real.pi * (-(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) / L) * (x 1 + L / 2) + 0)) +
        (-(1 / (2 * L)) * Real.sqrt (2 / L)) *
          (V₀ x * (c0 x * PB x) *
            Real.sin ((Real.pi * ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) / L) * (x 1 + L / 2) + 0)) := by
      intro x; dsimp only [PA, s1]
      rw [convProp_dirSine_triple_eq hL hA1 hA2 hA3 (x 1), hA_res]
      simp only [add_zero]
      rw [show (Real.pi * (P : ℝ) / L) * (x 1 + L / 2) = Real.pi * (P : ℝ) * (x 1 + L / 2) / L by
        ring]; ring
    have hsplit : I_sh - I_x1 =
        (-(1 / (8 * L)) * (w₃ / R_k) * Real.sqrt (2 / L)) *
          ((∫ x in boxSetND b3 L, V₀ x * (c0 x * PB x) *
              Real.sin ((Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) / L) * (x 1 + L / 2) + 0)) +
           (∫ x in boxSetND b3 L, V₀ x * (c0 x * PB x) *
              Real.sin ((Real.pi * (-(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) / L) * (x 1 + L / 2) + 0)) -
           (∫ x in boxSetND b3 L, V₀ x * (c0 x * PB x) *
              Real.sin ((Real.pi * ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) / L) *
                (x 1 + L / 2) + 0))) := by
      dsimp only [I_sh, I_x1]
      change -(1 / 4 : ℝ) * (w₃ / R_k) * (∫ x in boxSetND b3 L, V₀ x * (PA x * PB x) * c0 x) -
        -(1 / (8 * L)) * (w₃ / R_k) * (∫ x in boxSetND b3 L, V₀ x * (c0 x * PB x) * s1 x) = _
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
      have i0 : IntegrableOn (fun x => (1 / (2 * L)) * (V₀ x * (c0 x * PB x) * s1 x))
          (boxSetND b3 L) volume :=
        (integrableOn_boxSetND_of_continuousR b3 L
          ((hV0_cd.continuous.mul (hc0_c.mul hPB_c)).mul hs1_c)).const_mul (1 / (2 * L))
      have i1 := (integrableOn_boxSetND_of_continuousR b3 L
        (hsin_c (Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) / L))).const_mul
        ((1 / (2 * L)) * Real.sqrt (2 / L))
      have i2 := (integrableOn_boxSetND_of_continuousR b3 L
        (hsin_c (Real.pi * (-(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) / L))).const_mul
        ((1 / (2 * L)) * Real.sqrt (2 / L))
      have i3 := (integrableOn_boxSetND_of_continuousR b3 L
        (hsin_c (Real.pi * ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) / L))).const_mul
        (-(1 / (2 * L)) * Real.sqrt (2 / L))
      rw [dfc_integral_add4 i0 i1 i2 i3,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]; ring
    rw [hsplit, abs_mul]
    have hibp1 : ∀ (K_f : ℝ), 4 * Real.sqrt R_k ≤ |K_f| →
        |∫ x in boxSetND b3 L, V₀ x * (c0 x * PB x) *
            Real.sin ((Real.pi * K_f / L) * (x 1 + L / 2) + 0)| ≤
          L ^ 3 * ((2 / L) * Real.sqrt (2 / L)) * (2 * M_V + L * M_dV) /
            (4 * Real.pi * Real.sqrt R_k) := by
      intro K_f hKf
      have hΩ_lo : 4 * Real.pi * Real.sqrt R_k / L ≤ |Real.pi * K_f / L| := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hL]
        exact div_le_div_of_nonneg_right (by nlinarith only [hKf, Real.pi_pos]) hL.le
      have hΩ_pos : 0 < |Real.pi * K_f / L| := lt_of_lt_of_le (by positivity) hΩ_lo
      have hb := abs_boxIntegral_mul_sin_coord_le (G := V₀) (H := fun x => c0 x * PB x)
        (M_G := M_V) (M_dG := M_dV) (M_H := (2 / L) * Real.sqrt (2 / L))
        (Ω := Real.pi * K_f / L) (φ := 0) hL hMV hMdV (by positivity) (abs_pos.mp hΩ_pos) 1
        hV0_cd (hc0_c.mul hPB_c) hH_ind hH_b hV0_b (hdV0_b 1)
      refine hb.trans
        ((div_le_div_of_nonneg_left (by positivity) (by positivity) hΩ_lo).trans_eq ?_)
      field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']
    have hb_1 := hibp1 _ hA_sp2
    have hb_2 := hibp1 (-(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) (by
      rw [show -(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ) = -((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)) by ring,
        abs_neg]; exact hA_sp3)
    have hb_3 := hibp1 _ hA_sp1
    have hcoeff_b : |-(1 / (8 * L)) * (w₃ / R_k) * Real.sqrt (2 / L)| ≤
        (1 / (8 * L)) * Real.sqrt (2 / L) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (8 * L)),
        abs_of_nonneg (div_nonneg hw3_nn hRk_pos.le), abs_of_nonneg (Real.sqrt_nonneg _)]
      have hw3_r : w₃ / R_k ≤ 1 := (div_le_one hRk_pos).mpr hw3_le
      nlinarith only [hw3_r, show (0 : ℝ) ≤ (1 / (8 * L)) * Real.sqrt (2 / L) by positivity]
    have hmul : |-(1 / (8 * L)) * (w₃ / R_k) * Real.sqrt (2 / L)| *
        |((∫ x in boxSetND b3 L, V₀ x * (c0 x * PB x) *
            Real.sin ((Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) / L) * (x 1 + L / 2) + 0)) +
          (∫ x in boxSetND b3 L, V₀ x * (c0 x * PB x) *
            Real.sin ((Real.pi * (-(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) / L) * (x 1 + L / 2) + 0))) -
          (∫ x in boxSetND b3 L, V₀ x * (c0 x * PB x) *
            Real.sin ((Real.pi * ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) / L) * (x 1 + L / 2) + 0))| ≤
        (1 / (8 * L)) * Real.sqrt (2 / L) *
          (3 * (L ^ 3 * ((2 / L) * Real.sqrt (2 / L)) * (2 * M_V + L * M_dV) /
            (4 * Real.pi * Real.sqrt R_k))) :=
      mul_le_mul hcoeff_b ((abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
        (by linarith only [hb_1, hb_2, hb_3]))) (abs_nonneg _) (by positivity)
    refine hmul.trans ?_
    have hsim : (1 / (8 * L)) * Real.sqrt (2 / L) *
        (3 * (L ^ 3 * ((2 / L) * Real.sqrt (2 / L)) * (2 * M_V + L * M_dV) /
          (4 * Real.pi * Real.sqrt R_k))) =
        (3 / (8 * Real.pi)) * (2 * M_V + L * M_dV) / Real.sqrt R_k := by
      calc _ = (3 * L ^ 3 * (2 / L) * (Real.sqrt (2 / L) * Real.sqrt (2 / L))) *
              (2 * M_V + L * M_dV) / (32 * L * Real.pi * Real.sqrt R_k) := by ring
        _ = (3 * L ^ 3 * (2 / L) * (2 / L)) * (2 * M_V + L * M_dV) /
              (32 * L * Real.pi * Real.sqrt R_k) := by rw [hsq2L]
        _ = _ := by field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']; ring
    rw [hsim]
    have hnn : 0 ≤ (2 * M_V + L * M_dV) / (Real.pi * Real.sqrt R_k) := by positivity
    calc (3 / (8 * Real.pi)) * (2 * M_V + L * M_dV) / Real.sqrt R_k
        = (3 / 8 : ℝ) * ((2 * M_V + L * M_dV) / (Real.pi * Real.sqrt R_k)) := by ring
      _ ≤ 5 * ((2 * M_V + L * M_dV) / (Real.pi * Real.sqrt R_k)) := by linarith only [hnn]
      _ = _ := by ring
  -- Step 4: Transverse `x₂` isolation (`PB → (1 / (2 L)) * s2`)
  let I_x2 : ℝ := -(1 / (16 * L ^ 2)) * (w₃ / R_k) *
    ∫ x in boxSetND b3 L, V₀ x * (c0 x * s1 x) * s2 x
  have hstep4 : |I_x1 - I_x2| ≤ (5 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k := by
    have hH_b : ∀ x ∈ closedBox3 L, |c0 x * s1 x| ≤ Real.sqrt (2 / L) := fun x _ => by
      dsimp only [s1]; rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc |c0 x| * (Real.sqrt (2 / L) * |Real.sin _|)
          ≤ 1 * (Real.sqrt (2 / L) * 1) :=
            mul_le_mul (Real.abs_cos_le_one _)
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _))
              (by positivity) zero_le_one
        _ = Real.sqrt (2 / L) := by ring
    have hH_ind : ∀ (y : Fin 2 → ℝ) (t : ℝ),
        (c0 (boxPoint b3 2 t y) * s1 (boxPoint b3 2 t y)) =
        (c0 (boxPoint b3 2 0 y) * s1 (boxPoint b3 2 0 y)) := fun y t => by
      dsimp only [c0, s1]
      rw [dfc_boxPoint_ne 2 0 (by decide) t y, dfc_boxPoint_ne 2 1 (by decide) t y,
        dfc_boxPoint_ne 2 0 (by decide) 0 y, dfc_boxPoint_ne 2 1 (by decide) 0 y]
    have hsin_c : ∀ Ω : ℝ, Continuous (fun x : R3 =>
        V₀ x * (c0 x * s1 x) * Real.sin (Ω * (x 2 + L / 2) + 0)) := fun Ω =>
      (hV0_cd.continuous.mul (hc0_c.mul hs1_c)).mul (Real.continuous_sin.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
          continuous_const)).add continuous_const))
    have hpt : ∀ x : R3, V₀ x * (c0 x * PB x) * s1 x =
        ((1 / (2 * L)) * (V₀ x * (c0 x * s1 x) * s2 x)) +
        ((1 / (2 * L)) * Real.sqrt (2 / L)) *
          (V₀ x * (c0 x * s1 x) *
            Real.sin ((Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) / L) * (x 2 + L / 2) + 0)) +
        ((1 / (2 * L)) * Real.sqrt (2 / L)) *
          (V₀ x * (c0 x * s1 x) *
            Real.sin ((Real.pi * ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) / L) * (x 2 + L / 2) + 0)) +
        (-(1 / (2 * L)) * Real.sqrt (2 / L)) *
          (V₀ x * (c0 x * s1 x) *
            Real.sin ((Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)) / L) * (x 2 + L / 2) + 0)) := by
      intro x; dsimp only [PB, s2]
      rw [convProp_dirSine_triple_eq hL hB1 hB2 hB3 (x 2)]
      have hQ : -(B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ) = (Q : ℝ) := by linarith only [hB_res]
      rw [hQ]; simp only [add_zero]
      rw [show (Real.pi * (Q : ℝ) / L) * (x 2 + L / 2) = Real.pi * (Q : ℝ) * (x 2 + L / 2) / L by
        ring]; ring
    have hsplit : I_x1 - I_x2 =
        (-(1 / (16 * L ^ 2)) * (w₃ / R_k) * Real.sqrt (2 / L)) *
          ((∫ x in boxSetND b3 L, V₀ x * (c0 x * s1 x) *
              Real.sin ((Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) / L) * (x 2 + L / 2) + 0)) +
           (∫ x in boxSetND b3 L, V₀ x * (c0 x * s1 x) *
              Real.sin ((Real.pi * ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) / L) * (x 2 + L / 2) + 0)) -
           (∫ x in boxSetND b3 L, V₀ x * (c0 x * s1 x) *
              Real.sin ((Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)) / L) *
                (x 2 + L / 2) + 0))) := by
      dsimp only [I_x1, I_x2]
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
      have i0 : IntegrableOn (fun x => (1 / (2 * L)) * (V₀ x * (c0 x * s1 x) * s2 x))
          (boxSetND b3 L) volume :=
        (integrableOn_boxSetND_of_continuousR b3 L
          ((hV0_cd.continuous.mul (hc0_c.mul hs1_c)).mul hs2_c)).const_mul (1 / (2 * L))
      have i1 := (integrableOn_boxSetND_of_continuousR b3 L
        (hsin_c (Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) / L))).const_mul
        ((1 / (2 * L)) * Real.sqrt (2 / L))
      have i2 := (integrableOn_boxSetND_of_continuousR b3 L
        (hsin_c (Real.pi * ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) / L))).const_mul
        ((1 / (2 * L)) * Real.sqrt (2 / L))
      have i3 := (integrableOn_boxSetND_of_continuousR b3 L
        (hsin_c (Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)) / L))).const_mul
        (-(1 / (2 * L)) * Real.sqrt (2 / L))
      rw [dfc_integral_add4 i0 i1 i2 i3,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]; ring
    rw [hsplit, abs_mul]
    have hibp2 : ∀ (K_f : ℝ), (45 / 100 : ℝ) * R_k ≤ |K_f| →
        |∫ x in boxSetND b3 L, V₀ x * (c0 x * s1 x) *
            Real.sin ((Real.pi * K_f / L) * (x 2 + L / 2) + 0)| ≤
          L ^ 3 * Real.sqrt (2 / L) * (2 * M_V + L * M_dV) /
            ((45 / 100 : ℝ) * Real.pi * Real.sqrt R_k) := by
      intro K_f hKf
      have hΩ_lo : (45 / 100 : ℝ) * Real.pi * Real.sqrt R_k / L ≤ |Real.pi * K_f / L| := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hL]
        exact div_le_div_of_nonneg_right
          (by nlinarith only [hKf, hR_ge_sq, Real.pi_pos]) hL.le
      have hΩ_pos : 0 < |Real.pi * K_f / L| := lt_of_lt_of_le (by positivity) hΩ_lo
      have hb := abs_boxIntegral_mul_sin_coord_le (G := V₀) (H := fun x => c0 x * s1 x)
        (M_G := M_V) (M_dG := M_dV) (M_H := Real.sqrt (2 / L))
        (Ω := Real.pi * K_f / L) (φ := 0) hL hMV hMdV (by positivity) (abs_pos.mp hΩ_pos) 2
        hV0_cd (hc0_c.mul hs1_c) hH_ind hH_b hV0_b (hdV0_b 2)
      refine hb.trans
        ((div_le_div_of_nonneg_left (by positivity) (by positivity) hΩ_lo).trans_eq ?_)
      field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']
    have hb_1 := hibp2 _ hB_sp2
    have hb_2 := hibp2 _ hB_sp3
    have hb_3 := hibp2 _ hB_sp1
    have hcoeff_b : |-(1 / (16 * L ^ 2)) * (w₃ / R_k) * Real.sqrt (2 / L)| ≤
        (1 / (16 * L ^ 2)) * Real.sqrt (2 / L) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (16 * L ^ 2)),
        abs_of_nonneg (div_nonneg hw3_nn hRk_pos.le), abs_of_nonneg (Real.sqrt_nonneg _)]
      have hw3_r : w₃ / R_k ≤ 1 := (div_le_one hRk_pos).mpr hw3_le
      nlinarith only [hw3_r, show (0 : ℝ) ≤ (1 / (16 * L ^ 2)) * Real.sqrt (2 / L) by positivity]
    set S_b : ℝ := 3 * (L ^ 3 * Real.sqrt (2 / L) * (2 * M_V + L * M_dV) /
      ((45 / 100 : ℝ) * Real.pi * Real.sqrt R_k))
    refine (mul_le_mul hcoeff_b (?_ : _ ≤ S_b) (abs_nonneg _) (by positivity)).trans ?_
    · refine (abs_sub_le_add _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      dsimp only [S_b]; linarith only [hb_1, hb_2, hb_3]
    dsimp only [S_b]
    have hsim : (1 / (16 * L ^ 2)) * Real.sqrt (2 / L) *
        (3 * (L ^ 3 * Real.sqrt (2 / L) * (2 * M_V + L * M_dV) /
          ((45 / 100 : ℝ) * Real.pi * Real.sqrt R_k))) =
        (5 / (6 * Real.pi)) * (2 * M_V + L * M_dV) / Real.sqrt R_k := by
      calc _ = (3 * L ^ 3 * (Real.sqrt (2 / L) * Real.sqrt (2 / L))) * (2 * M_V + L * M_dV) /
              (16 * L ^ 2 * (45 / 100 : ℝ) * Real.pi * Real.sqrt R_k) := by ring
        _ = (3 * L ^ 3 * (2 / L)) * (2 * M_V + L * M_dV) /
              (16 * L ^ 2 * (45 / 100 : ℝ) * Real.pi * Real.sqrt R_k) := by rw [hsq2L]
        _ = _ := by field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']; ring
    rw [hsim]
    have hnn : 0 ≤ (2 * M_V + L * M_dV) / (Real.pi * Real.sqrt R_k) := by positivity
    calc (5 / (6 * Real.pi)) * (2 * M_V + L * M_dV) / Real.sqrt R_k
        = (5 / 6 : ℝ) * ((2 * M_V + L * M_dV) / (Real.pi * Real.sqrt R_k)) := by ring
      _ ≤ 5 * ((2 * M_V + L * M_dV) / (Real.pi * Real.sqrt R_k)) := by linarith only [hnn]
      _ = _ := by ring
  -- Step 5: Exact identity `I_x2 = (√(L/2) / (16 L²)) * (w₃/R_k) * (sin θ S_V0 - cos θ C_V0)`
  have hIx2_eq : I_x2 = (Real.sqrt (L / 2) / (16 * L ^ 2)) * (w₃ / R_k) *
      (Real.sin θ * convPropSV0 L V₀ N₀ P Q - Real.cos θ * convPropCV0 L V₀ N₀ P Q) := by
    have hinv : Real.sqrt (L / 2) * Real.sqrt (2 / L) = 1 := by
      rw [← Real.sqrt_mul (by positivity), show (L / 2) * (2 / L) = 1 by field_simp [hL.ne'],
        Real.sqrt_one]
    have hpt : ∀ x : R3, V₀ x * (c0 x * s1 x) * s2 x =
        (Real.sqrt (L / 2) * Real.cos θ) *
          (V₀ x * ((Real.sqrt (2 / L) * Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) *
            s1 x * s2 x)) +
        (-(Real.sqrt (L / 2) * Real.sin θ)) *
          (V₀ x * ((Real.sqrt (2 / L) * Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) *
            s1 x * s2 x)) := by
      intro x; dsimp only [c0]
      rw [Real.cos_add, show (Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2) =
        Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L by ring]
      calc _ = V₀ x * (Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L) * Real.cos θ -
            Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L) * Real.sin θ) * s1 x * s2 x := by
            ring
        _ = (Real.sqrt (L / 2) * Real.sqrt (2 / L)) * V₀ x *
            (Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L) * Real.cos θ -
             Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L) * Real.sin θ) * s1 x * s2 x := by
            rw [hinv, one_mul]
        _ = _ := by ring
    dsimp only [I_x2, convPropSV0, convPropCV0]
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
    have hc1 : Continuous (fun x : R3 =>
        V₀ x * ((Real.sqrt (2 / L) * Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) *
          s1 x * s2 x)) :=
      hV0_cd.continuous.mul (((continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
          continuous_const)).div_const L))).mul hs1_c).mul hs2_c)
    have hc2 : Continuous (fun x : R3 =>
        V₀ x * ((Real.sqrt (2 / L) * Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) *
          s1 x * s2 x)) :=
      hV0_cd.continuous.mul (((continuous_const.mul (Real.continuous_sin.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
          continuous_const)).div_const L))).mul hs1_c).mul hs2_c)
    rw [integral_add ((integrableOn_boxSetND_of_continuousR b3 L hc1).const_mul _)
      ((integrableOn_boxSetND_of_continuousR b3 L hc2).const_mul _),
      integral_const_mul, integral_const_mul]
    dsimp only [s1, s2]; ring
  rw [← hIx2_eq]
  have htri : |(1 / k) * (∫ x in boxSetND b3 L, V₀ x * h x *
        (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0)) - I_x2| ≤
      |(1 / k) * (∫ x in boxSetND b3 L, V₀ x * h x *
        (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0)) - I_ax| +
      |I_ax - I_sh| + |I_sh - I_x1| + |I_x1 - I_x2| := by
    set X := (1 / k) * (∫ x in boxSetND b3 L, V₀ x * h x *
      (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0))
    have h1 := abs_sub_le X I_ax I_x2
    have h2 := abs_sub_le I_ax I_sh I_x2
    have h3 := abs_sub_le I_sh I_x1 I_x2
    linarith only [h1, h2, h3]
  refine htri.trans ?_
  have hsum : (40 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k +
      (400 * Real.pi + 10) * M_V / Real.sqrt R_k +
      (5 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k +
      (5 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k =
      ((50 / Real.pi) * (2 * M_V + L * M_dV) + (400 * Real.pi + 10) * M_V) / Real.sqrt R_k := by
    ring
  linarith only [hstep1, hstep2, hstep3, hstep4, hsum]


/-- **Exact `V₂` Axial + Transverse Derivative IBP Isolation:**
Dividing `∫ V₂ h (g₂ ∂₂ g₁ + g₁ ∂₂ g₂)` by `k = π R_k / L` isolates
`(√(L/2) / (16 L²)) * (B₃ / R_k) * (sin(θ) * C_V2 + cos(θ) * S_V2)` up to
`((60 / π) * (2 M_V + L M_dV) + (400 π + 10) * M_V) / √R_k` (100% `L`-dimensionless,
valid for ALL `Q : ℕ` including `Q = 0`!). -/
private noncomputable def convPropV2PA (L : ℝ) (A₁ A₂ A₃ : ℕ) (x : R3) : ℝ :=
  dirSine1D L (A₁ - 1) (x 1) * dirSine1D L (A₂ - 1) (x 1) * dirSine1D L (A₃ - 1) (x 1)

private noncomputable def convPropV2DB (L k : ℝ) (B₁ B₂ B₃ : ℕ) (x : R3) : ℝ :=
  (1 / (k * L / Real.pi)) * ((2 / L) * Real.sqrt (2 / L)) *
    (((B₁ : ℝ) * Real.cos (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
        Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) +
      (B₂ : ℝ) * Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
        Real.cos (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L)) *
     Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L))

private noncomputable def convPropV2S0 (L k : ℝ) (N₀ A₃ B₃ : ℕ) (x : R3) : ℝ :=
  Real.sin ((Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2) + wgPropFreq L k (A₃ - 1) (B₃ - 1) * L)

private lemma convProp_V2_iso_part1 {L k M_V M_dV : ℝ} (hL : 0 < L)
    (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV)
    (hRk : (200000 : ℝ) ≤ k * L / Real.pi)
    {V₂ : R3 → ℝ} (hV2_cd : ContDiff ℝ 1 V₂)
    (hV2_b : ∀ x ∈ closedBox3 L, |V₂ x| ≤ M_V)
    (hdV2_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j V₂ x| ≤ M_dV)
    {N₀ A₁ A₂ A₃ B₁ B₂ B₃ : ℕ}
    (hA1 : 1 ≤ A₁) (hA2 : 1 ≤ A₂) (hA3 : 1 ≤ A₃)
    (hB1 : 1 ≤ B₁) (hB2 : 1 ≤ B₂) (hB3 : 1 ≤ B₃)
    (h1_sq : (A₁ : ℝ) ^ 2 + (B₁ : ℝ) ^ 2 ≤ (k * L / Real.pi) ^ 2)
    (h2_sq : (A₂ : ℝ) ^ 2 + (B₂ : ℝ) ^ 2 ≤ (k * L / Real.pi) ^ 2)
    (hw_res : |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
               Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
               Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) - (N₀ : ℝ)| ≤
               80 / Real.sqrt (k * L / Real.pi))
    (hw_sum_lo : (1 : ℝ) * (k * L / Real.pi) ≤
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) +
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2))
    (hw_sp1 : (20 / 100 : ℝ) * (k * L / Real.pi) ≤
      |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2)|)
    (hw_sp2 : (20 / 100 : ℝ) * (k * L / Real.pi) ≤
      |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) +
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2)|)
    :
    let R_k := k * L / Real.pi
    let g₁ := topFaceHelmProp L k (A₁ - 1) (B₁ - 1)
    let g₂ := topFaceHelmProp L k (A₂ - 1) (B₂ - 1)
    let h := botFaceHelmProp L k (A₃ - 1) (B₃ - 1)
    |(1 / k) * (∫ x in boxSetND b3 L, V₂ x * h x *
        (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2)) -
      (-(1 / 4 : ℝ) * ∫ x in boxSetND b3 L,
        V₂ x * (convPropV2PA L A₁ A₂ A₃ x * convPropV2DB L k B₁ B₂ B₃ x) *
          convPropV2S0 L k N₀ A₃ B₃ x)| ≤
      ((60 / Real.pi) * (2 * M_V + L * M_dV) + 320 * Real.pi * M_V) / Real.sqrt R_k := by
  intro R_k g₁ g₂ h
  let θ := wgPropFreq L k (A₃ - 1) (B₃ - 1) * L
  have ⟨hsq_ge, _, hcut_sq, _⟩ := dfh_Rk_basic_bounds hRk
  have hRk_pos : 0 < R_k := by linarith only [hRk]
  have hsq_pos : 0 < Real.sqrt R_k := by linarith only [hsq_ge]
  have hsq2 : Real.sqrt R_k ^ 2 = R_k := Real.sq_sqrt hRk_pos.le
  have hR_ge_sq : Real.sqrt R_k ≤ R_k := by nlinarith only [hsq_ge, hsq2]
  have hk_eq : k = (Real.pi / L) * R_k := by
    dsimp only [R_k]; field_simp [hL.ne', Real.pi_ne_zero]
  set w₁ := Real.sqrt (R_k ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2)
  set w₂ := Real.sqrt (R_k ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2)
  set w₃ := Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2)
  set ω₁ := wgPropFreq L k (A₁ - 1) (B₁ - 1)
  set ω₂ := wgPropFreq L k (A₂ - 1) (B₂ - 1)
  set ω₃ := wgPropFreq L k (A₃ - 1) (B₃ - 1)
  have hω1_eq : ω₁ = (Real.pi / L) * w₁ := wgPropFreq_eq_scaled hL hA1 hB1
  have hω2_eq : ω₂ = (Real.pi / L) * w₂ := wgPropFreq_eq_scaled hL hA2 hB2
  have hω3_eq : ω₃ = (Real.pi / L) * w₃ := wgPropFreq_eq_scaled hL hA3 hB3
  have hB1_le : (B₁ : ℝ) ≤ R_k := by
    nlinarith only [h1_sq, sq_nonneg (A₁ : ℝ), Nat.cast_nonneg (α := ℝ) B₁, hRk]
  have hB2_le : (B₂ : ℝ) ≤ R_k := by
    nlinarith only [h2_sq, sq_nonneg (A₂ : ℝ), Nat.cast_nonneg (α := ℝ) B₂, hRk]
  have hB1_nn : (0 : ℝ) ≤ (B₁ : ℝ) := Nat.cast_nonneg _
  have hB2_nn : (0 : ℝ) ≤ (B₂ : ℝ) := Nat.cast_nonneg _
  have hBsum_le : |((B₁ : ℝ) + (B₂ : ℝ)) / R_k| ≤ 2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hRk_pos]; linarith only [hB1_le, hB2_le]
  have hBdiff_le : |((B₁ : ℝ) - (B₂ : ℝ)) / R_k| ≤ 1 := by
    rw [abs_div, abs_of_pos hRk_pos, div_le_one hRk_pos, abs_le]
    exact ⟨by linarith only [hB1_nn, hB2_le], by linarith only [hB1_le, hB2_nn]⟩
  have hsq2L : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  let PA : R3 → ℝ := fun x =>
    dirSine1D L (A₁ - 1) (x 1) * dirSine1D L (A₂ - 1) (x 1) * dirSine1D L (A₃ - 1) (x 1)
  let DB : R3 → ℝ := fun x =>
    (1 / R_k) * ((2 / L) * Real.sqrt (2 / L)) *
      (((B₁ : ℝ) * Real.cos (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
          Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) +
        (B₂ : ℝ) * Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
          Real.cos (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L)) *
       Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L))
  have hPA_c : Continuous PA :=
    (((dirSine1D_contDiff L (A₁ - 1)).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
     ((dirSine1D_contDiff L (A₂ - 1)).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
    ((dirSine1D_contDiff L (A₃ - 1)).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)
  have hDB_c : Continuous DB := by
    have hp2 : Continuous (fun x : R3 => x 2 + L / 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const
    have hcs : ∀ n : ℕ, Continuous (fun x : R3 =>
        Real.cos (Real.pi * (n : ℝ) * (x 2 + L / 2) / L)) :=
      fun n => Real.continuous_cos.comp ((continuous_const.mul hp2).div_const L)
    have hsn : ∀ n : ℕ, Continuous (fun x : R3 =>
        Real.sin (Real.pi * (n : ℝ) * (x 2 + L / 2) / L)) :=
      fun n => Real.continuous_sin.comp ((continuous_const.mul hp2).div_const L)
    exact continuous_const.mul
      ((((continuous_const.mul (hcs B₁)).mul (hsn B₂)).add
        ((continuous_const.mul (hsn B₁)).mul (hcs B₂))).mul (hsn B₃))
  have hPA_b : ∀ x, |PA x| ≤ (2 / L) * Real.sqrt (2 / L) := fun x => by
    dsimp only [PA]; rw [abs_mul, abs_mul]
    calc _ ≤ Real.sqrt (2 / L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
          mul_le_mul (mul_le_mul (abs_dirSine1D_le hL _ _) (abs_dirSine1D_le hL _ _)
            (abs_nonneg _) (Real.sqrt_nonneg _)) (abs_dirSine1D_le hL _ _)
            (abs_nonneg _) (by positivity)
      _ = _ := by rw [hsq2L]
  have hDB_b : ∀ x, |DB x| ≤ 2 * ((2 / L) * Real.sqrt (2 / L)) := fun x => by
    dsimp only [DB]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / R_k) * ((2 / L) * Real.sqrt (2 / L))),
      abs_mul]
    have hinner : |(B₁ : ℝ) * Real.cos (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
          Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) +
        (B₂ : ℝ) * Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
          Real.cos (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L)| ≤ 2 * R_k := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hB1_nn, abs_of_nonneg hB2_nn]
      have t1 : (B₁ : ℝ) * |Real.cos (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L)| *
          |Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L)| ≤ R_k :=
        (mul_le_mul (mul_le_mul hB1_le (Real.abs_cos_le_one _) (abs_nonneg _) hRk_pos.le)
          (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have t2 : (B₂ : ℝ) * |Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L)| *
          |Real.cos (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L)| ≤ R_k :=
        (mul_le_mul (mul_le_mul hB2_le (Real.abs_sin_le_one _) (abs_nonneg _) hRk_pos.le)
          (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      linarith only [t1, t2]
    have hprod := (mul_le_mul hinner
      (Real.abs_sin_le_one (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L))
      (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq
      (by field_simp [hRk_pos.ne'])
  have hPADB_b : ∀ x ∈ closedBox3 L, |PA x * DB x| ≤ 2 * (2 / L) ^ 3 := fun x _ => by
    rw [abs_mul]
    calc |PA x| * |DB x| ≤ ((2 / L) * Real.sqrt (2 / L)) * (2 * ((2 / L) * Real.sqrt (2 / L))) :=
          mul_le_mul (hPA_b x) (hDB_b x) (abs_nonneg _) (by positivity)
      _ = 2 * (2 / L) ^ 2 * (Real.sqrt (2 / L) * Real.sqrt (2 / L)) := by ring
      _ = 2 * (2 / L) ^ 3 := by rw [hsq2L]; ring
  -- Step 1: Axial expansion + IBP on the 3 spurious sine modes
  let I_ax : ℝ := -(1 / 4 : ℝ) *
    ∫ x in boxSetND b3 L, V₂ x * (PA x * DB x) *
      Real.sin ((ω₁ + ω₂ - ω₃) * (x 0 + L / 2) + θ)
  have hstep1 : |(1 / k) * (∫ x in boxSetND b3 L, V₂ x * h x *
        (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2)) - I_ax| ≤
      (60 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k := by
    have hsin_c : ∀ Ω φ : ℝ, Continuous (fun x : R3 =>
        V₂ x * (PA x * DB x) * Real.sin (Ω * (x 0 + L / 2) + φ)) := fun Ω φ =>
      (hV2_cd.continuous.mul (hPA_c.mul hDB_c)).mul (Real.continuous_sin.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
          continuous_const)).add continuous_const))
    have hpt : ∀ x : R3, (1 / k) * (V₂ x * h x *
        (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2)) =
        (1 / 4 : ℝ) * (V₂ x * (PA x * DB x) * Real.sin ((ω₁ + ω₂ + ω₃) * (x 0 + L / 2) + (-θ))) +
        (1 / 4 : ℝ) * (V₂ x * (PA x * DB x) * Real.sin ((ω₁ - ω₂ - ω₃) * (x 0 + L / 2) + θ)) +
        (1 / 4 : ℝ) * (V₂ x * (PA x * DB x) * Real.sin ((-ω₁ + ω₂ - ω₃) * (x 0 + L / 2) + θ)) +
        (-(1 / 4 : ℝ)) * (V₂ x * (PA x * DB x) *
          Real.sin ((ω₁ + ω₂ - ω₃) * (x 0 + L / 2) + θ)) := by
      intro x
      dsimp only [g₁, g₂, h, PA, DB, θ]
      rw [gradR3_topFaceHelmProp_apply, gradR3_topFaceHelmProp_apply]
      dsimp only [topFaceHelmProp, botFaceHelmProp]
      have hB1' : ((B₁ - 1 : ℕ) : ℝ) + 1 = (B₁ : ℝ) := by rw [Nat.cast_sub hB1]; push_cast; ring
      have hB2' : ((B₂ - 1 : ℕ) : ℝ) + 1 = (B₂ : ℝ) := by rw [Nat.cast_sub hB2]; push_cast; ring
      have hB3' : ((B₃ - 1 : ℕ) : ℝ) + 1 = (B₃ : ℝ) := by rw [Nat.cast_sub hB3]; push_cast; ring
      have hds1 : dirSine1D L (B₁ - 1) (x 2) =
          Real.sqrt (2 / L) * Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) := by
        unfold dirSine1D; rw [hB1']
      have hds2 : dirSine1D L (B₂ - 1) (x 2) =
          Real.sqrt (2 / L) * Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) := by
        unfold dirSine1D; rw [hB2']
      have hds3 : dirSine1D L (B₃ - 1) (x 2) =
          Real.sqrt (2 / L) * Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L) := by
        unfold dirSine1D; rw [hB3']
      have h1k : 1 / k = 1 / ((Real.pi / L) * R_k) := by rw [hk_eq]
      rw [hB1', hB2', hds1, hds2, hds3, show L / 2 - x 0 = L - (x 0 + L / 2) by ring, h1k]
      have hfac : (1 / ((Real.pi / L) * R_k)) * (V₂ x *
          (Real.sin (ω₃ * (L - (x 0 + L / 2))) * dirSine1D L (A₃ - 1) (x 1) *
            (Real.sqrt (2 / L) * Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L))) *
          ((Real.sin (ω₂ * (x 0 + L / 2)) * dirSine1D L (A₂ - 1) (x 1) *
              (Real.sqrt (2 / L) * Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L))) *
            (Real.sin (ω₁ * (x 0 + L / 2)) * dirSine1D L (A₁ - 1) (x 1) *
              (Real.sqrt (2 / L) * (Real.pi * (B₁ : ℝ) / L) *
                Real.cos (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L))) +
           (Real.sin (ω₁ * (x 0 + L / 2)) * dirSine1D L (A₁ - 1) (x 1) *
              (Real.sqrt (2 / L) * Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L))) *
            (Real.sin (ω₂ * (x 0 + L / 2)) * dirSine1D L (A₂ - 1) (x 1) *
              (Real.sqrt (2 / L) * (Real.pi * (B₂ : ℝ) / L) *
                Real.cos (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L))))) =
          V₂ x *
            ((dirSine1D L (A₁ - 1) (x 1) * dirSine1D L (A₂ - 1) (x 1) *
                dirSine1D L (A₃ - 1) (x 1)) *
             ((1 / R_k) * ((2 / L) * Real.sqrt (2 / L)) *
              (((B₁ : ℝ) * Real.cos (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
                  Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) +
                (B₂ : ℝ) * Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
                  Real.cos (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L)) *
               Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L)))) *
            (Real.sin (ω₁ * (x 0 + L / 2)) * Real.sin (ω₂ * (x 0 + L / 2)) *
              Real.sin (ω₃ * (L - (x 0 + L / 2)))) := by
        have h3 : Real.sqrt (2 / L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) =
            (2 / L) * Real.sqrt (2 / L) := by rw [hsq2L]
        have hk_c : (1 / ((Real.pi / L) * R_k)) * (Real.pi / L) = 1 / R_k := by
          field_simp [hL.ne', Real.pi_ne_zero, hRk_pos.ne']
        have hpiB : ∀ B : ℕ, Real.pi * (B : ℝ) / L = (Real.pi / L) * (B : ℝ) := fun _ => by ring
        rw [hpiB B₁, hpiB B₂]
        calc _ = ((1 / ((Real.pi / L) * R_k)) * (Real.pi / L)) *
              (Real.sqrt (2 / L) * Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
              (V₂ x *
                (dirSine1D L (A₁ - 1) (x 1) * dirSine1D L (A₂ - 1) (x 1) *
                  dirSine1D L (A₃ - 1) (x 1)) *
                (((B₁ : ℝ) * Real.cos (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
                    Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) +
                  (B₂ : ℝ) * Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
                    Real.cos (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L)) *
                 Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L)) *
                (Real.sin (ω₁ * (x 0 + L / 2)) * Real.sin (ω₂ * (x 0 + L / 2)) *
                  Real.sin (ω₃ * (L - (x 0 + L / 2))))) := by ring
          _ = _ := by rw [hk_c, h3]; ring
      rw [hfac, convProp_trig_s0_id]; simp only [sub_eq_add_neg]; ring
    have hsplit : (1 / k) * (∫ x in boxSetND b3 L, V₂ x * h x *
        (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2)) - I_ax =
        (1 / 4 : ℝ) * (∫ x in boxSetND b3 L, V₂ x * (PA x * DB x) *
          Real.sin ((ω₁ + ω₂ + ω₃) * (x 0 + L / 2) + (-θ))) +
        (1 / 4 : ℝ) * (∫ x in boxSetND b3 L, V₂ x * (PA x * DB x) *
          Real.sin ((ω₁ - ω₂ - ω₃) * (x 0 + L / 2) + θ)) +
        (1 / 4 : ℝ) * (∫ x in boxSetND b3 L, V₂ x * (PA x * DB x) *
          Real.sin ((-ω₁ + ω₂ - ω₃) * (x 0 + L / 2) + θ)) := by
      rw [← integral_const_mul, MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
      have i1 := (integrableOn_boxSetND_of_continuousR b3 L
        (hsin_c (ω₁ + ω₂ + ω₃) (-θ))).const_mul (1 / 4 : ℝ)
      have i2 := (integrableOn_boxSetND_of_continuousR b3 L
        (hsin_c (ω₁ - ω₂ - ω₃) θ)).const_mul (1 / 4 : ℝ)
      have i3 := (integrableOn_boxSetND_of_continuousR b3 L
        (hsin_c (-ω₁ + ω₂ - ω₃) θ)).const_mul (1 / 4 : ℝ)
      have i4 := (integrableOn_boxSetND_of_continuousR b3 L
        (hsin_c (ω₁ + ω₂ - ω₃) θ)).const_mul (-(1 / 4 : ℝ))
      rw [dfc_integral_add4 i1 i2 i3 i4,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      dsimp only [I_ax]; ring
    rw [hsplit]
    have hH_ind : ∀ (y : Fin 2 → ℝ) (t : ℝ),
        (PA (boxPoint b3 0 t y) * DB (boxPoint b3 0 t y)) =
        (PA (boxPoint b3 0 0 y) * DB (boxPoint b3 0 0 y)) := fun y t => by
      dsimp only [PA, DB]
      rw [dfc_boxPoint_ne 0 1 (by decide) t y, dfc_boxPoint_ne 0 2 (by decide) t y,
        dfc_boxPoint_ne 0 1 (by decide) 0 y, dfc_boxPoint_ne 0 2 (by decide) 0 y]
    have hibp : ∀ (Ω φ : ℝ), (20 / 100 : ℝ) * (Real.pi / L) * R_k ≤ |Ω| →
        |∫ x in boxSetND b3 L, V₂ x * (PA x * DB x) * Real.sin (Ω * (x 0 + L / 2) + φ)| ≤
          (80 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k := by
      intro Ω φ hΩ
      have hΩ_pos : 0 < |Ω| := lt_of_lt_of_le (by positivity) hΩ
      have hb := abs_boxIntegral_mul_sin_coord_le (G := V₂) (H := fun x => PA x * DB x)
        (M_G := M_V) (M_dG := M_dV) (M_H := 2 * (2 / L) ^ 3) (Ω := Ω) (φ := φ)
        hL hMV hMdV (by positivity) (abs_pos.mp hΩ_pos) 0 hV2_cd (hPA_c.mul hDB_c)
        hH_ind hPADB_b hV2_b (hdV2_b 0)
      refine hb.trans ?_
      have hΩ' : (20 / 100 : ℝ) * (Real.pi / L) * Real.sqrt R_k ≤ |Ω| :=
        (mul_le_mul_of_nonneg_left hR_ge_sq (by positivity)).trans hΩ
      have h1 := div_le_div_of_nonneg_left
        (by positivity : 0 ≤ L ^ 2 * (2 * (2 / L) ^ 3) * (2 * M_V + L * M_dV))
        (by positivity : 0 < (20 / 100 : ℝ) * (Real.pi / L) * Real.sqrt R_k) hΩ'
      exact h1.trans_eq (by field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']; ring)
    have hΩ1 : (20 / 100 : ℝ) * (Real.pi / L) * R_k ≤ |ω₁ + ω₂ + ω₃| := by
      rw [hω1_eq, hω2_eq, hω3_eq, show (Real.pi / L) * w₁ + (Real.pi / L) * w₂ +
        (Real.pi / L) * w₃ = (Real.pi / L) * (w₁ + w₂ + w₃) by ring, abs_mul,
        abs_of_pos (div_pos Real.pi_pos hL), abs_of_nonneg (by positivity)]
      nlinarith only [hw_sum_lo, div_pos Real.pi_pos hL, hRk]
    have hΩ2 : (20 / 100 : ℝ) * (Real.pi / L) * R_k ≤ |ω₁ - ω₂ - ω₃| := by
      rw [hω1_eq, hω2_eq, hω3_eq, show (Real.pi / L) * w₁ - (Real.pi / L) * w₂ -
        (Real.pi / L) * w₃ = (Real.pi / L) * (w₁ - w₂ - w₃) by ring, abs_mul,
        abs_of_pos (div_pos Real.pi_pos hL)]
      have := mul_le_mul_of_nonneg_left hw_sp1 (div_pos Real.pi_pos hL).le; linarith only [this]
    have hΩ3 : (20 / 100 : ℝ) * (Real.pi / L) * R_k ≤ |-ω₁ + ω₂ - ω₃| := by
      rw [show -ω₁ + ω₂ - ω₃ = -(ω₁ - ω₂ + ω₃) by ring, abs_neg, hω1_eq, hω2_eq, hω3_eq,
        show (Real.pi / L) * w₁ - (Real.pi / L) * w₂ + (Real.pi / L) * w₃ =
          (Real.pi / L) * (w₁ - w₂ + w₃) by ring, abs_mul, abs_of_pos (div_pos Real.pi_pos hL)]
      have := mul_le_mul_of_nonneg_left hw_sp2 (div_pos Real.pi_pos hL).le; linarith only [this]
    have hb_1 := hibp _ (-θ) hΩ1; have hb_2 := hibp _ θ hΩ2; have hb_3 := hibp _ θ hΩ3
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h60 : (1 / 4 : ℝ) * ((80 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k) +
        (1 / 4 : ℝ) * ((80 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k) +
        (1 / 4 : ℝ) * ((80 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k) =
        (60 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k := by ring
    linarith only [hb_1, hb_2, hb_3, h60]
  -- Step 2: Shift `(ω₁ + ω₂ - ω₃) → π N₀ / L`
  let s0 : R3 → ℝ := fun x => Real.sin ((Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2) + θ)
  let I_sh : ℝ := -(1 / 4 : ℝ) * ∫ x in boxSetND b3 L, V₂ x * (PA x * DB x) * s0 x
  have hstep2 : |I_ax - I_sh| ≤ 320 * Real.pi * M_V / Real.sqrt R_k := by
    have hdiff : I_ax - I_sh = -(1 / 4 : ℝ) *
        ((∫ x in boxSetND b3 L, V₂ x * (PA x * DB x) *
            Real.sin ((ω₁ + ω₂ - ω₃) * (x 0 + L / 2) + θ)) -
         (∫ x in boxSetND b3 L, V₂ x * (PA x * DB x) *
            Real.sin ((Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2) + θ))) := by
      dsimp only [I_ax, I_sh, s0]; ring
    rw [hdiff, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hb := abs_boxIntegral_trig_freq_shift_sin_le (G := V₂) (H := fun x => PA x * DB x)
      (M_G := M_V) (M_H := 2 * (2 / L) ^ 3) (Ω := ω₁ + ω₂ - ω₃)
      (Ω₀ := Real.pi * (N₀ : ℝ) / L) (φ := θ) hL hMV (by positivity)
      hV2_cd.continuous (hPA_c.mul hDB_c) hV2_b hPADB_b
    have hΔΩ : |(ω₁ + ω₂ - ω₃) - Real.pi * (N₀ : ℝ) / L| ≤
        (Real.pi / L) * (80 / Real.sqrt R_k) := by
      rw [hω1_eq, hω2_eq, hω3_eq, show (Real.pi / L) * w₁ + (Real.pi / L) * w₂ -
        (Real.pi / L) * w₃ - Real.pi * (N₀ : ℝ) / L =
        (Real.pi / L) * (w₁ + w₂ - w₃ - (N₀ : ℝ)) by ring,
        abs_mul, abs_of_pos (div_pos Real.pi_pos hL)]
      exact mul_le_mul_of_nonneg_left hw_res (div_pos Real.pi_pos hL).le
    have h1 := hb.trans (mul_le_mul_of_nonneg_left hΔΩ (by positivity))
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq
      (by field_simp [hL.ne', hsq_pos.ne']; ring)
  have hsh_eq : I_sh = -(1 / 4 : ℝ) * ∫ x in boxSetND b3 L,
      V₂ x * (convPropV2PA L A₁ A₂ A₃ x * convPropV2DB L k B₁ B₂ B₃ x) *
        convPropV2S0 L k N₀ A₃ B₃ x := rfl
  rw [← hsh_eq]
  refine (abs_sub_le _ I_ax I_sh).trans ?_
  exact (add_le_add hstep1 hstep2).trans_eq (by ring)

private lemma convProp_V2_iso {L k M_V M_dV : ℝ} (hL : 0 < L)
    (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV)
    (hRk : (200000 : ℝ) ≤ k * L / Real.pi)
    {V₂ : R3 → ℝ} (hV2_cd : ContDiff ℝ 1 V₂)
    (hV2_b : ∀ x ∈ closedBox3 L, |V₂ x| ≤ M_V)
    (hdV2_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j V₂ x| ≤ M_dV)
    {N₀ P Q A₁ A₂ A₃ B₁ B₂ B₃ : ℕ}
    (hA1 : 1 ≤ A₁) (hA2 : 1 ≤ A₂) (hA3 : 1 ≤ A₃)
    (hB1 : 1 ≤ B₁) (hB2 : 1 ≤ B₂) (hB3 : 1 ≤ B₃)
    (hQ_le : (Q : ℝ) ≤ (k * L / Real.pi) ^ ((1 : ℝ) / 5))
    (hA_res : (A₁ : ℝ) + (A₂ : ℝ) - (A₃ : ℝ) = (P : ℝ))
    (hB_res : (B₁ : ℝ) - (B₂ : ℝ) - (B₃ : ℝ) = -(Q : ℝ))
    (h1_sq : (A₁ : ℝ) ^ 2 + (B₁ : ℝ) ^ 2 ≤ (k * L / Real.pi) ^ 2)
    (h2_sq : (A₂ : ℝ) ^ 2 + (B₂ : ℝ) ^ 2 ≤ (k * L / Real.pi) ^ 2)
    (hw_res : |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
               Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
               Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) - (N₀ : ℝ)| ≤
               80 / Real.sqrt (k * L / Real.pi))
    (hw_sum_lo : (1 : ℝ) * (k * L / Real.pi) ≤
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) +
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2))
    (hw_sp1 : (20 / 100 : ℝ) * (k * L / Real.pi) ≤
      |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2)|)
    (hw_sp2 : (20 / 100 : ℝ) * (k * L / Real.pi) ≤
      |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) +
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2)|)
    (hA_sp1 : 4 * Real.sqrt (k * L / Real.pi) ≤ |(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)|)
    (hA_sp2 : 4 * Real.sqrt (k * L / Real.pi) ≤ |(A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)|)
    (hA_sp3 : 4 * Real.sqrt (k * L / Real.pi) ≤ |(A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)|)
    (hB_sp1 : (45 / 100 : ℝ) * (k * L / Real.pi) ≤ |(B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)|)
    (hB_sp2 : (45 / 100 : ℝ) * (k * L / Real.pi) ≤ |(B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)|)
    (hB_sp3 : (45 / 100 : ℝ) * (k * L / Real.pi) ≤ |(B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)|) :
    let R_k := k * L / Real.pi
    let θ := wgPropFreq L k (A₃ - 1) (B₃ - 1) * L
    let g₁ := topFaceHelmProp L k (A₁ - 1) (B₁ - 1)
    let g₂ := topFaceHelmProp L k (A₂ - 1) (B₂ - 1)
    let h := botFaceHelmProp L k (A₃ - 1) (B₃ - 1)
    |(1 / k) * (∫ x in boxSetND b3 L, V₂ x * h x *
        (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2)) -
      (Real.sqrt (L / 2) / (16 * L ^ 2)) * ((B₃ : ℝ) / R_k) *
        (Real.sin θ * convPropCV2 L V₂ N₀ P Q + Real.cos θ * convPropSV2 L V₂ N₀ P Q)| ≤
      ((75 / Real.pi) * (2 * M_V + L * M_dV) + (400 * Real.pi + 10) * M_V) / Real.sqrt R_k := by
  intro R_k θ g₁ g₂ h
  have ⟨hsq_ge, _, hcut_sq, _⟩ := dfh_Rk_basic_bounds hRk
  have hRk_pos : 0 < R_k := by linarith only [hRk]
  have hsq_pos : 0 < Real.sqrt R_k := by linarith only [hsq_ge]
  have hsq2 : Real.sqrt R_k ^ 2 = R_k := Real.sq_sqrt hRk_pos.le
  have hR_ge_sq : Real.sqrt R_k ≤ R_k := by nlinarith only [hsq_ge, hsq2]
  have hB1_le : (B₁ : ℝ) ≤ R_k := by
    nlinarith only [h1_sq, sq_nonneg (A₁ : ℝ), Nat.cast_nonneg (α := ℝ) B₁, hRk]
  have hB2_le : (B₂ : ℝ) ≤ R_k := by
    nlinarith only [h2_sq, sq_nonneg (A₂ : ℝ), Nat.cast_nonneg (α := ℝ) B₂, hRk]
  have hB1_nn : (0 : ℝ) ≤ (B₁ : ℝ) := Nat.cast_nonneg _
  have hB2_nn : (0 : ℝ) ≤ (B₂ : ℝ) := Nat.cast_nonneg _
  have hBsum_le : |((B₁ : ℝ) + (B₂ : ℝ)) / R_k| ≤ 2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hRk_pos]; linarith only [hB1_le, hB2_le]
  have hBdiff_le : |((B₁ : ℝ) - (B₂ : ℝ)) / R_k| ≤ 1 := by
    rw [abs_div, abs_of_pos hRk_pos, div_le_one hRk_pos, abs_le]
    exact ⟨by linarith only [hB1_nn, hB2_le], by linarith only [hB1_le, hB2_nn]⟩
  have hsq2L : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  let PA : R3 → ℝ := convPropV2PA L A₁ A₂ A₃
  let DB : R3 → ℝ := convPropV2DB L k B₁ B₂ B₃
  let s0 : R3 → ℝ := convPropV2S0 L k N₀ A₃ B₃
  let s1 : R3 → ℝ := fun x => Real.sqrt (2 / L) * Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L)
  let c2 : R3 → ℝ := fun x => Real.sqrt (2 / L) * Real.cos (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)
  have hDB_c : Continuous DB := by
    have hp2 : Continuous (fun x : R3 => x 2 + L / 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const
    have hcs : ∀ n : ℕ, Continuous (fun x : R3 =>
        Real.cos (Real.pi * (n : ℝ) * (x 2 + L / 2) / L)) :=
      fun n => Real.continuous_cos.comp ((continuous_const.mul hp2).div_const L)
    have hsn : ∀ n : ℕ, Continuous (fun x : R3 =>
        Real.sin (Real.pi * (n : ℝ) * (x 2 + L / 2) / L)) :=
      fun n => Real.continuous_sin.comp ((continuous_const.mul hp2).div_const L)
    exact continuous_const.mul
      ((((continuous_const.mul (hcs B₁)).mul (hsn B₂)).add
        ((continuous_const.mul (hsn B₁)).mul (hcs B₂))).mul (hsn B₃))
  have hDB_b : ∀ x, |DB x| ≤ 2 * ((2 / L) * Real.sqrt (2 / L)) := fun x => by
    dsimp only [DB, convPropV2DB]
    rw [abs_mul, abs_of_pos (by positivity :
        (0 : ℝ) < (1 / (k * L / Real.pi)) * ((2 / L) * Real.sqrt (2 / L))), abs_mul]
    have hinner : |(B₁ : ℝ) * Real.cos (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
          Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) +
        (B₂ : ℝ) * Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
          Real.cos (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L)| ≤ 2 * R_k := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hB1_nn, abs_of_nonneg hB2_nn]
      have t1 : (B₁ : ℝ) * |Real.cos (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L)| *
          |Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L)| ≤ R_k :=
        (mul_le_mul (mul_le_mul hB1_le (Real.abs_cos_le_one _) (abs_nonneg _) hRk_pos.le)
          (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have t2 : (B₂ : ℝ) * |Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L)| *
          |Real.cos (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L)| ≤ R_k :=
        (mul_le_mul (mul_le_mul hB2_le (Real.abs_sin_le_one _) (abs_nonneg _) hRk_pos.le)
          (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      linarith only [t1, t2]
    have hprod := (mul_le_mul hinner
      (Real.abs_sin_le_one (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L))
      (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by
      change (1 / R_k) * ((2 / L) * Real.sqrt (2 / L)) * (2 * R_k) =
        2 * ((2 / L) * Real.sqrt (2 / L))
      field_simp [hRk_pos.ne'])
  have hs0_c : Continuous s0 := Real.continuous_sin.comp
    ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
      continuous_const)).add continuous_const)
  have hs1_c : Continuous s1 := continuous_const.mul (Real.continuous_sin.comp
    ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
      continuous_const)).div_const L))
  have hc2_c : Continuous c2 := continuous_const.mul (Real.continuous_cos.comp
    ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
      continuous_const)).div_const L))
  let I_sh : ℝ := -(1 / 4 : ℝ) * ∫ x in boxSetND b3 L, V₂ x * (PA x * DB x) * s0 x
  have hstep12 : |(1 / k) * (∫ x in boxSetND b3 L, V₂ x * h x *
        (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2)) - I_sh| ≤
      ((60 / Real.pi) * (2 * M_V + L * M_dV) + 320 * Real.pi * M_V) / Real.sqrt R_k :=
    convProp_V2_iso_part1 hL hMV hMdV hRk hV2_cd hV2_b hdV2_b hA1 hA2 hA3 hB1 hB2 hB3
      h1_sq h2_sq hw_res hw_sum_lo hw_sp1 hw_sp2
  -- Step 3: Transverse `x₁` isolation (`PA → (1 / (2 L)) * s1`)
  let I_x1 : ℝ := -(1 / (8 * L)) * ∫ x in boxSetND b3 L, V₂ x * (s0 x * DB x) * s1 x
  have hstep3 : |I_sh - I_x1| ≤ (5 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k := by
    have hH_b : ∀ x ∈ closedBox3 L, |s0 x * DB x| ≤ 2 * ((2 / L) * Real.sqrt (2 / L)) :=
      fun x _ => by
        rw [abs_mul]
        exact (mul_le_mul (Real.abs_sin_le_one _) (hDB_b x) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
    have hH_ind : ∀ (y : Fin 2 → ℝ) (t : ℝ),
        (s0 (boxPoint b3 1 t y) * DB (boxPoint b3 1 t y)) =
        (s0 (boxPoint b3 1 0 y) * DB (boxPoint b3 1 0 y)) := fun y t => by
      dsimp only [s0, DB, convPropV2S0, convPropV2DB]
      rw [dfc_boxPoint_ne 1 0 (by decide) t y, dfc_boxPoint_ne 1 2 (by decide) t y,
        dfc_boxPoint_ne 1 0 (by decide) 0 y, dfc_boxPoint_ne 1 2 (by decide) 0 y]
    have hsin_c : ∀ Ω : ℝ, Continuous (fun x : R3 =>
        V₂ x * (s0 x * DB x) * Real.sin (Ω * (x 1 + L / 2) + 0)) := fun Ω =>
      (hV2_cd.continuous.mul (hs0_c.mul hDB_c)).mul (Real.continuous_sin.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
          continuous_const)).add continuous_const))
    have hpt : ∀ x : R3, V₂ x * (PA x * DB x) * s0 x =
        ((1 / (2 * L)) * (V₂ x * (s0 x * DB x) * s1 x)) +
        ((1 / (2 * L)) * Real.sqrt (2 / L)) *
          (V₂ x * (s0 x * DB x) *
            Real.sin ((Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) / L) * (x 1 + L / 2) + 0)) +
        ((1 / (2 * L)) * Real.sqrt (2 / L)) *
          (V₂ x * (s0 x * DB x) *
            Real.sin ((Real.pi * (-(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) / L) * (x 1 + L / 2) + 0)) +
        (-(1 / (2 * L)) * Real.sqrt (2 / L)) *
          (V₂ x * (s0 x * DB x) *
            Real.sin ((Real.pi * ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) / L) * (x 1 + L / 2) + 0)) := by
      intro x; dsimp only [PA, convPropV2PA, s1]
      rw [convProp_dirSine_triple_eq hL hA1 hA2 hA3 (x 1), hA_res]
      simp only [add_zero]
      rw [show (Real.pi * (P : ℝ) / L) * (x 1 + L / 2) = Real.pi * (P : ℝ) * (x 1 + L / 2) / L by
        ring]; ring
    have hsplit : I_sh - I_x1 =
        (-(1 / (8 * L)) * Real.sqrt (2 / L)) *
          ((∫ x in boxSetND b3 L, V₂ x * (s0 x * DB x) *
              Real.sin ((Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) / L) * (x 1 + L / 2) + 0)) +
           (∫ x in boxSetND b3 L, V₂ x * (s0 x * DB x) *
              Real.sin ((Real.pi * (-(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) / L) * (x 1 + L / 2) + 0)) -
           (∫ x in boxSetND b3 L, V₂ x * (s0 x * DB x) *
              Real.sin ((Real.pi * ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) / L) *
                (x 1 + L / 2) + 0))) := by
      dsimp only [I_sh, I_x1]
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
      have i0 : IntegrableOn (fun x => (1 / (2 * L)) * (V₂ x * (s0 x * DB x) * s1 x))
          (boxSetND b3 L) volume :=
        (integrableOn_boxSetND_of_continuousR b3 L
          ((hV2_cd.continuous.mul (hs0_c.mul hDB_c)).mul hs1_c)).const_mul (1 / (2 * L))
      have i1 := (integrableOn_boxSetND_of_continuousR b3 L
        (hsin_c (Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) / L))).const_mul
        ((1 / (2 * L)) * Real.sqrt (2 / L))
      have i2 := (integrableOn_boxSetND_of_continuousR b3 L
        (hsin_c (Real.pi * (-(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) / L))).const_mul
        ((1 / (2 * L)) * Real.sqrt (2 / L))
      have i3 := (integrableOn_boxSetND_of_continuousR b3 L
        (hsin_c (Real.pi * ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) / L))).const_mul
        (-(1 / (2 * L)) * Real.sqrt (2 / L))
      rw [dfc_integral_add4 i0 i1 i2 i3,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]; ring
    rw [hsplit, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (8 * L)),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hibp1 : ∀ (K_f : ℝ), 4 * Real.sqrt R_k ≤ |K_f| →
        |∫ x in boxSetND b3 L, V₂ x * (s0 x * DB x) *
            Real.sin ((Real.pi * K_f / L) * (x 1 + L / 2) + 0)| ≤
          L ^ 3 * (2 * ((2 / L) * Real.sqrt (2 / L))) * (2 * M_V + L * M_dV) /
            (4 * Real.pi * Real.sqrt R_k) := by
      intro K_f hKf
      have hΩ_lo : 4 * Real.pi * Real.sqrt R_k / L ≤ |Real.pi * K_f / L| := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hL]
        exact div_le_div_of_nonneg_right (by nlinarith only [hKf, Real.pi_pos]) hL.le
      have hΩ_pos : 0 < |Real.pi * K_f / L| := lt_of_lt_of_le (by positivity) hΩ_lo
      have hb := abs_boxIntegral_mul_sin_coord_le (G := V₂) (H := fun x => s0 x * DB x)
        (M_G := M_V) (M_dG := M_dV) (M_H := 2 * ((2 / L) * Real.sqrt (2 / L)))
        (Ω := Real.pi * K_f / L) (φ := 0) hL hMV hMdV (by positivity) (abs_pos.mp hΩ_pos) 1
        hV2_cd (hs0_c.mul hDB_c) hH_ind hH_b hV2_b (hdV2_b 1)
      refine hb.trans
        ((div_le_div_of_nonneg_left (by positivity) (by positivity) hΩ_lo).trans_eq ?_)
      field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']
    have hb_1 := hibp1 _ hA_sp2
    have hb_2 := hibp1 (-(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) (by
      rw [show -(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ) = -((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)) by ring,
        abs_neg]; exact hA_sp3)
    have hb_3 := hibp1 _ hA_sp1
    have hmul : (1 / (8 * L)) * Real.sqrt (2 / L) *
        |((∫ x in boxSetND b3 L, V₂ x * (s0 x * DB x) *
            Real.sin ((Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) / L) * (x 1 + L / 2) + 0)) +
          (∫ x in boxSetND b3 L, V₂ x * (s0 x * DB x) *
            Real.sin ((Real.pi * (-(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) / L) * (x 1 + L / 2) + 0))) -
          (∫ x in boxSetND b3 L, V₂ x * (s0 x * DB x) *
            Real.sin ((Real.pi * ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) / L) * (x 1 + L / 2) + 0))| ≤
        (1 / (8 * L)) * Real.sqrt (2 / L) *
          (3 * (L ^ 3 * (2 * ((2 / L) * Real.sqrt (2 / L))) * (2 * M_V + L * M_dV) /
            (4 * Real.pi * Real.sqrt R_k))) :=
      mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
        (by linarith only [hb_1, hb_2, hb_3]))) (by positivity)
    refine hmul.trans ?_
    have hsim : (1 / (8 * L)) * Real.sqrt (2 / L) *
        (3 * (L ^ 3 * (2 * ((2 / L) * Real.sqrt (2 / L))) * (2 * M_V + L * M_dV) /
          (4 * Real.pi * Real.sqrt R_k))) =
        (3 / (4 * Real.pi)) * (2 * M_V + L * M_dV) / Real.sqrt R_k := by
      calc _ = (6 * L ^ 3 * (2 / L) * (Real.sqrt (2 / L) * Real.sqrt (2 / L))) *
              (2 * M_V + L * M_dV) / (32 * L * Real.pi * Real.sqrt R_k) := by ring
        _ = (6 * L ^ 3 * (2 / L) * (2 / L)) * (2 * M_V + L * M_dV) /
              (32 * L * Real.pi * Real.sqrt R_k) := by rw [hsq2L]
        _ = _ := by field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']; ring
    rw [hsim]
    have hnn : 0 ≤ (2 * M_V + L * M_dV) / (Real.pi * Real.sqrt R_k) := by positivity
    calc (3 / (4 * Real.pi)) * (2 * M_V + L * M_dV) / Real.sqrt R_k
        = (3 / 4 : ℝ) * ((2 * M_V + L * M_dV) / (Real.pi * Real.sqrt R_k)) := by ring
      _ ≤ 5 * ((2 * M_V + L * M_dV) / (Real.pi * Real.sqrt R_k)) := by linarith only [hnn]
      _ = _ := by ring
  -- Step 4: Transverse `x₂` derivative isolation (`DB → -(1/(2 L)) * ((B₁ - B₂)/R_k) * c2`)
  let I_x2_raw : ℝ := (1 / (16 * L ^ 2)) * (((B₁ : ℝ) - (B₂ : ℝ)) / R_k) *
    ∫ x in boxSetND b3 L, V₂ x * (s0 x * s1 x) * c2 x
  have hstep4 : |I_x1 - I_x2_raw| ≤ (10 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k := by
    have hH_b : ∀ x ∈ closedBox3 L, |s0 x * s1 x| ≤ Real.sqrt (2 / L) := fun x _ => by
      dsimp only [s1]; rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc |s0 x| * (Real.sqrt (2 / L) * |Real.sin _|) ≤ 1 * (Real.sqrt (2 / L) * 1) :=
            mul_le_mul (Real.abs_sin_le_one _)
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _))
              (by positivity) zero_le_one
        _ = Real.sqrt (2 / L) := by ring
    have hH_ind : ∀ (y : Fin 2 → ℝ) (t : ℝ),
        (s0 (boxPoint b3 2 t y) * s1 (boxPoint b3 2 t y)) =
        (s0 (boxPoint b3 2 0 y) * s1 (boxPoint b3 2 0 y)) := fun y t => by
      dsimp only [s0, convPropV2S0, s1]
      rw [dfc_boxPoint_ne 2 0 (by decide) t y, dfc_boxPoint_ne 2 1 (by decide) t y,
        dfc_boxPoint_ne 2 0 (by decide) 0 y, dfc_boxPoint_ne 2 1 (by decide) 0 y]
    have hcos_c : ∀ Ω : ℝ, Continuous (fun x : R3 =>
        V₂ x * (s0 x * s1 x) * Real.cos (Ω * (x 2 + L / 2) + 0)) := fun Ω =>
      (hV2_cd.continuous.mul (hs0_c.mul hs1_c)).mul (Real.continuous_cos.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
          continuous_const)).add continuous_const))
    have hpt : ∀ x : R3, V₂ x * (s0 x * DB x) * s1 x =
        (-(1 / (2 * L)) * (((B₁ : ℝ) - (B₂ : ℝ)) / R_k)) * (V₂ x * (s0 x * s1 x) * c2 x) +
        ((1 / (2 * L)) * (((B₁ : ℝ) + (B₂ : ℝ)) / R_k) * Real.sqrt (2 / L)) *
          (V₂ x * (s0 x * s1 x) *
            Real.cos ((Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) / L) * (x 2 + L / 2) + 0)) +
        (-(1 / (2 * L)) * (((B₁ : ℝ) + (B₂ : ℝ)) / R_k) * Real.sqrt (2 / L)) *
          (V₂ x * (s0 x * s1 x) *
            Real.cos ((Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)) / L) * (x 2 + L / 2) + 0)) +
        ((1 / (2 * L)) * (((B₁ : ℝ) - (B₂ : ℝ)) / R_k) * Real.sqrt (2 / L)) *
          (V₂ x * (s0 x * s1 x) *
            Real.cos ((Real.pi * ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) / L) * (x 2 + L / 2) + 0)) := by
      intro x; dsimp only [DB, convPropV2DB, c2]
      have hRk_def : k * L / Real.pi = R_k := rfl
      rw [hRk_def]
      have harg : ∀ (B : ℝ), Real.pi * B * (x 2 + L / 2) / L = (Real.pi * B / L) * (x 2 + L / 2) :=
        fun B => by ring
      have hid := convProp_trig_d2_id (Real.pi * (B₁ : ℝ) / L) (Real.pi * (B₂ : ℝ) / L)
        (Real.pi * (B₃ : ℝ) / L) (x 2 + L / 2)
      have hlhs : ((B₁ : ℝ) * Real.cos (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
            Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) +
          (B₂ : ℝ) * Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
            Real.cos (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L)) *
          Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L) =
          (L / Real.pi) *
          (((Real.pi * (B₁ : ℝ) / L) * Real.cos ((Real.pi * (B₁ : ℝ) / L) * (x 2 + L / 2)) *
              Real.sin ((Real.pi * (B₂ : ℝ) / L) * (x 2 + L / 2)) +
            (Real.pi * (B₂ : ℝ) / L) * Real.sin ((Real.pi * (B₁ : ℝ) / L) * (x 2 + L / 2)) *
              Real.cos ((Real.pi * (B₂ : ℝ) / L) * (x 2 + L / 2))) *
           Real.sin ((Real.pi * (B₃ : ℝ) / L) * (x 2 + L / 2))) := by
        rw [harg, harg, harg]; field_simp [hL.ne', Real.pi_ne_zero]
      rw [hlhs, hid]
      have hcQ : Real.cos ((Real.pi * (B₁ : ℝ) / L - Real.pi * (B₂ : ℝ) / L -
          Real.pi * (B₃ : ℝ) / L) * (x 2 + L / 2)) =
          Real.cos (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) := by
        rw [show (Real.pi * (B₁ : ℝ) / L - Real.pi * (B₂ : ℝ) / L -
            Real.pi * (B₃ : ℝ) / L) * (x 2 + L / 2) =
            -(Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) by
          have : (B₁ : ℝ) - (B₂ : ℝ) - (B₃ : ℝ) = -(Q : ℝ) := hB_res
          field_simp [hL.ne']; rw [this]; ring, Real.cos_neg]
      rw [hcQ]
      simp only [add_zero]
      have e1 : (Real.pi * (B₁ : ℝ) / L + Real.pi * (B₂ : ℝ) / L - Real.pi * (B₃ : ℝ) / L) *
          (x 2 + L / 2) = (Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) / L) * (x 2 + L / 2) := by
        ring
      have e2 : (Real.pi * (B₁ : ℝ) / L + Real.pi * (B₂ : ℝ) / L + Real.pi * (B₃ : ℝ) / L) *
          (x 2 + L / 2) = (Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)) / L) * (x 2 + L / 2) := by
        ring
      have e3 : (Real.pi * (B₁ : ℝ) / L - Real.pi * (B₂ : ℝ) / L + Real.pi * (B₃ : ℝ) / L) *
          (x 2 + L / 2) = (Real.pi * ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) / L) * (x 2 + L / 2) := by
        ring
      rw [e1, e2, e3]
      field_simp [hL.ne', Real.pi_ne_zero, hRk_pos.ne']; ring
    have hsplit : I_x1 - I_x2_raw =
        (-(1 / (16 * L ^ 2)) * Real.sqrt (2 / L)) *
          ((((B₁ : ℝ) + (B₂ : ℝ)) / R_k) *
            (∫ x in boxSetND b3 L, V₂ x * (s0 x * s1 x) *
              Real.cos ((Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) / L) * (x 2 + L / 2) + 0)) -
           (((B₁ : ℝ) + (B₂ : ℝ)) / R_k) *
            (∫ x in boxSetND b3 L, V₂ x * (s0 x * s1 x) *
              Real.cos ((Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)) / L) * (x 2 + L / 2) + 0)) +
           (((B₁ : ℝ) - (B₂ : ℝ)) / R_k) *
            (∫ x in boxSetND b3 L, V₂ x * (s0 x * s1 x) *
              Real.cos ((Real.pi * ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) / L) *
                (x 2 + L / 2) + 0))) := by
      dsimp only [I_x1, I_x2_raw]
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
      have i0 : IntegrableOn (fun x => (-(1 / (2 * L)) * (((B₁ : ℝ) - (B₂ : ℝ)) / R_k)) *
          (V₂ x * (s0 x * s1 x) * c2 x)) (boxSetND b3 L) volume :=
        (integrableOn_boxSetND_of_continuousR b3 L
          ((hV2_cd.continuous.mul (hs0_c.mul hs1_c)).mul hc2_c)).const_mul
          (-(1 / (2 * L)) * (((B₁ : ℝ) - (B₂ : ℝ)) / R_k))
      have i1 := (integrableOn_boxSetND_of_continuousR b3 L
        (hcos_c (Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) / L))).const_mul
        ((1 / (2 * L)) * (((B₁ : ℝ) + (B₂ : ℝ)) / R_k) * Real.sqrt (2 / L))
      have i2 := (integrableOn_boxSetND_of_continuousR b3 L
        (hcos_c (Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)) / L))).const_mul
        (-(1 / (2 * L)) * (((B₁ : ℝ) + (B₂ : ℝ)) / R_k) * Real.sqrt (2 / L))
      have i3 := (integrableOn_boxSetND_of_continuousR b3 L
        (hcos_c (Real.pi * ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) / L))).const_mul
        ((1 / (2 * L)) * (((B₁ : ℝ) - (B₂ : ℝ)) / R_k) * Real.sqrt (2 / L))
      rw [dfc_integral_add4 i0 i1 i2 i3,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]; ring
    rw [hsplit, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (16 * L ^ 2)),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hibp2 : ∀ (K_f : ℝ), (45 / 100 : ℝ) * R_k ≤ |K_f| →
        |∫ x in boxSetND b3 L, V₂ x * (s0 x * s1 x) *
            Real.cos ((Real.pi * K_f / L) * (x 2 + L / 2) + 0)| ≤
          L ^ 3 * Real.sqrt (2 / L) * (2 * M_V + L * M_dV) /
            ((45 / 100 : ℝ) * Real.pi * Real.sqrt R_k) := by
      intro K_f hKf
      have hΩ_lo : (45 / 100 : ℝ) * Real.pi * Real.sqrt R_k / L ≤ |Real.pi * K_f / L| := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hL]
        exact div_le_div_of_nonneg_right
          (by nlinarith only [hKf, hR_ge_sq, Real.pi_pos]) hL.le
      have hΩ_pos : 0 < |Real.pi * K_f / L| := lt_of_lt_of_le (by positivity) hΩ_lo
      have hb := abs_boxIntegral_mul_cos_coord_le (G := V₂) (H := fun x => s0 x * s1 x)
        (M_G := M_V) (M_dG := M_dV) (M_H := Real.sqrt (2 / L))
        (Ω := Real.pi * K_f / L) (φ := 0) hL hMV hMdV (by positivity) (abs_pos.mp hΩ_pos) 2
        hV2_cd (hs0_c.mul hs1_c) hH_ind hH_b hV2_b (hdV2_b 2)
      refine hb.trans
        ((div_le_div_of_nonneg_left (by positivity) (by positivity) hΩ_lo).trans_eq ?_)
      field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']
    have hb_1 := hibp2 _ hB_sp2; have hb_2 := hibp2 _ hB_sp1; have hb_3 := hibp2 _ hB_sp3
    set S_b : ℝ := 5 * (L ^ 3 * Real.sqrt (2 / L) * (2 * M_V + L * M_dV) /
      ((45 / 100 : ℝ) * Real.pi * Real.sqrt R_k))
    refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ S_b) (by positivity)).trans ?_
    · refine (abs_add_le _ _).trans ((add_le_add (abs_sub_le_add _ _) le_rfl).trans ?_)
      rw [abs_mul, abs_mul, abs_mul]
      have t1 := mul_le_mul hBsum_le hb_1 (abs_nonneg _) (by norm_num)
      have t2 := mul_le_mul hBsum_le hb_2 (abs_nonneg _) (by norm_num)
      have t3 := mul_le_mul hBdiff_le hb_3 (abs_nonneg _) zero_le_one
      dsimp only [S_b]; linarith only [t1, t2, t3]
    dsimp only [S_b]
    have hsim : (1 / (16 * L ^ 2)) * Real.sqrt (2 / L) *
        (5 * (L ^ 3 * Real.sqrt (2 / L) * (2 * M_V + L * M_dV) /
          ((45 / 100 : ℝ) * Real.pi * Real.sqrt R_k))) =
        (25 / (18 * Real.pi)) * (2 * M_V + L * M_dV) / Real.sqrt R_k := by
      calc _ = (5 * L ^ 3 * (Real.sqrt (2 / L) * Real.sqrt (2 / L))) * (2 * M_V + L * M_dV) /
              (16 * L ^ 2 * (45 / 100 : ℝ) * Real.pi * Real.sqrt R_k) := by ring
        _ = (5 * L ^ 3 * (2 / L)) * (2 * M_V + L * M_dV) /
              (16 * L ^ 2 * (45 / 100 : ℝ) * Real.pi * Real.sqrt R_k) := by rw [hsq2L]
        _ = _ := by field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']; ring
    rw [hsim]
    have hnn : 0 ≤ (2 * M_V + L * M_dV) / (Real.pi * Real.sqrt R_k) := by positivity
    calc (25 / (18 * Real.pi)) * (2 * M_V + L * M_dV) / Real.sqrt R_k
        = (25 / 18 : ℝ) * ((2 * M_V + L * M_dV) / (Real.pi * Real.sqrt R_k)) := by ring
      _ ≤ 10 * ((2 * M_V + L * M_dV) / (Real.pi * Real.sqrt R_k)) := by linarith only [hnn]
      _ = _ := by ring
  -- Step 5: Replace `(B₁ - B₂) / R_k = (B₃ - Q) / R_k` by `B₃ / R_k` and expand `s0`
  let I_x2 : ℝ := (1 / (16 * L ^ 2)) * ((B₃ : ℝ) / R_k) *
    ∫ x in boxSetND b3 L, V₂ x * (s0 x * s1 x) * c2 x
  have hstep5 : |I_x2_raw - I_x2| ≤ 10 * M_V / Real.sqrt R_k := by
    have hdiff : I_x2_raw - I_x2 =
        -(1 / (16 * L ^ 2)) * ((Q : ℝ) / R_k) *
          ∫ x in boxSetND b3 L, V₂ x * (s0 x * s1 x) * c2 x := by
      dsimp only [I_x2_raw, I_x2]
      have hQ : ((B₁ : ℝ) - (B₂ : ℝ)) / R_k - (B₃ : ℝ) / R_k = -((Q : ℝ) / R_k) := by
        rw [← sub_div, ← neg_div, hB_res]
      set J := ∫ x in boxSetND b3 L, V₂ x * (s0 x * s1 x) * c2 x
      calc (1 / (16 * L ^ 2)) * (((B₁ : ℝ) - (B₂ : ℝ)) / R_k) * J -
            (1 / (16 * L ^ 2)) * ((B₃ : ℝ) / R_k) * J
          = (1 / (16 * L ^ 2)) * (((B₁ : ℝ) - (B₂ : ℝ)) / R_k - (B₃ : ℝ) / R_k) * J := by ring
        _ = -(1 / (16 * L ^ 2)) * ((Q : ℝ) / R_k) * J := by rw [hQ]; ring
    rw [hdiff, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (16 * L ^ 2)),
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hRk_pos.le)]
    have hQ_r : (Q : ℝ) / R_k ≤ 1 / Real.sqrt R_k := by
      rw [div_le_div_iff₀ hRk_pos hsq_pos]
      have : (Q : ℝ) ≤ Real.sqrt R_k := by linarith only [hQ_le, hcut_sq, hsq_ge]
      nlinarith only [this, hsq2]
    have hint_b : |∫ x in boxSetND b3 L, V₂ x * (s0 x * s1 x) * c2 x| ≤ 2 * L ^ 2 * M_V := by
      have hc := (hV2_cd.continuous.mul (hs0_c.mul hs1_c)).mul hc2_c
      refine abs_integral_le_integral_abs.trans ?_
      refine (MeasureTheory.setIntegral_mono_on
        (integrableOn_boxSetND_of_continuousR b3 L hc).abs
        (integrableOn_boxSetND_of_continuousR b3 L (f := fun _ => M_V * (2 / L)) continuous_const)
        (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
      · have hxcl := dfh_boxSetND_subset_closedBox3 hx
        dsimp only [Pi.mul_apply]; rw [abs_mul, abs_mul, abs_mul]
        have hs1b : |s1 x| ≤ Real.sqrt (2 / L) := by
          dsimp only [s1]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
        have hc2b : |c2 x| ≤ Real.sqrt (2 / L) := by
          dsimp only [c2]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
        calc |V₂ x| * (|s0 x| * |s1 x|) * |c2 x|
            ≤ M_V * (1 * Real.sqrt (2 / L)) * Real.sqrt (2 / L) :=
              mul_le_mul (mul_le_mul (hV2_b x hxcl)
                (mul_le_mul (Real.abs_sin_le_one _) hs1b (abs_nonneg _) zero_le_one)
                (by positivity) hMV) hc2b (abs_nonneg _) (by positivity)
          _ = M_V * (Real.sqrt (2 / L) * Real.sqrt (2 / L)) := by ring
          _ = M_V * (2 / L) := by rw [hsq2L]
      · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
          volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
        field_simp [hL.ne']
    have hprod := mul_le_mul
      (mul_le_mul_of_nonneg_left hQ_r (by positivity : (0 : ℝ) ≤ 1 / (16 * L ^ 2)))
      hint_b (abs_nonneg _) (by positivity)
    refine hprod.trans ?_
    have hsim : (1 / (16 * L ^ 2)) * (1 / Real.sqrt R_k) * (2 * L ^ 2 * M_V) =
        (1 / 8 : ℝ) * (M_V / Real.sqrt R_k) := by
      field_simp [hL.ne', hsq_pos.ne']; ring
    rw [hsim]
    have hnn : 0 ≤ M_V / Real.sqrt R_k := by positivity
    linarith only [hnn, show 10 * M_V / Real.sqrt R_k = 10 * (M_V / Real.sqrt R_k) by ring]
  have hIx2_eq : I_x2 = (Real.sqrt (L / 2) / (16 * L ^ 2)) * ((B₃ : ℝ) / R_k) *
      (Real.sin θ * convPropCV2 L V₂ N₀ P Q + Real.cos θ * convPropSV2 L V₂ N₀ P Q) := by
    have hinv : Real.sqrt (L / 2) * Real.sqrt (2 / L) = 1 := by
      rw [← Real.sqrt_mul (by positivity), show (L / 2) * (2 / L) = 1 by field_simp [hL.ne'],
        Real.sqrt_one]
    have hpt : ∀ x : R3, V₂ x * (s0 x * s1 x) * c2 x =
        (Real.sqrt (L / 2) * Real.sin θ) *
          (V₂ x * ((Real.sqrt (2 / L) * Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) *
            s1 x * c2 x)) +
        (Real.sqrt (L / 2) * Real.cos θ) *
          (V₂ x * ((Real.sqrt (2 / L) * Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) *
            s1 x * c2 x)) := by
      intro x; dsimp only [s0, convPropV2S0]
      rw [Real.sin_add, show (Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2) =
        Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L by ring]
      calc _ = V₂ x * (Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L) * Real.cos θ +
            Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L) * Real.sin θ) * s1 x * c2 x := by
            ring
        _ = (Real.sqrt (L / 2) * Real.sqrt (2 / L)) * V₂ x *
            (Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L) * Real.cos θ +
             Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L) * Real.sin θ) * s1 x * c2 x := by
            rw [hinv, one_mul]
        _ = _ := by ring
    dsimp only [I_x2, convPropSV2, convPropCV2]
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
    have hc1 : Continuous (fun x : R3 =>
        V₂ x * ((Real.sqrt (2 / L) * Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) *
          s1 x * c2 x)) :=
      hV2_cd.continuous.mul (((continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
          continuous_const)).div_const L))).mul hs1_c).mul hc2_c)
    have hc2 : Continuous (fun x : R3 =>
        V₂ x * ((Real.sqrt (2 / L) * Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) *
          s1 x * c2 x)) :=
      hV2_cd.continuous.mul (((continuous_const.mul (Real.continuous_sin.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
          continuous_const)).div_const L))).mul hs1_c).mul hc2_c)
    rw [integral_add ((integrableOn_boxSetND_of_continuousR b3 L hc1).const_mul _)
      ((integrableOn_boxSetND_of_continuousR b3 L hc2).const_mul _),
      integral_const_mul, integral_const_mul]
    dsimp only [s1, c2]; ring
  rw [← hIx2_eq]
  have htri : |(1 / k) * (∫ x in boxSetND b3 L, V₂ x * h x *
        (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2)) - I_x2| ≤
      |(1 / k) * (∫ x in boxSetND b3 L, V₂ x * h x *
        (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2)) - I_sh| +
      |I_sh - I_x1| + |I_x1 - I_x2_raw| + |I_x2_raw - I_x2| := by
    have h1 := abs_sub_le ((1 / k) * (∫ x in boxSetND b3 L, V₂ x * h x *
      (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2))) I_sh I_x2
    have h2 := abs_sub_le I_sh I_x1 I_x2
    have h3 := abs_sub_le I_x1 I_x2_raw I_x2
    linarith only [h1, h2, h3]
  refine htri.trans ?_
  have hcomb := add_le_add (add_le_add (add_le_add hstep12 hstep3) hstep4) hstep5
  refine hcomb.trans ?_
  have hring : ((60 / Real.pi) * (2 * M_V + L * M_dV) + 320 * Real.pi * M_V) / Real.sqrt R_k +
      (5 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k +
      (10 / Real.pi) * (2 * M_V + L * M_dV) / Real.sqrt R_k +
      10 * M_V / Real.sqrt R_k + 80 * Real.pi * M_V / Real.sqrt R_k =
      ((75 / Real.pi) * (2 * M_V + L * M_dV) + (400 * Real.pi + 10) * M_V) /
        Real.sqrt R_k := by ring
  have h80 : 0 ≤ 80 * Real.pi * M_V / Real.sqrt R_k := by positivity
  linarith only [h80, hring]

/-- Trivial pointwise suppression of the transverse cross-component `V₁ ∂₁(g₁ g₂)` (`O(1/√R_k)`)
and reaction term `Q_r g₁ g₂` (`O(L / R_k)`) after dividing by `k = π R_k / L` (ZERO `C¹` needed
on `V₁` or `Q_r`!). -/
private lemma convProp_V1_Q_triv {L k M_V M_Q : ℝ} (hL : 0 < L)
    (hMV : 0 ≤ M_V) (hMQ : 0 ≤ M_Q) (hRk : (200000 : ℝ) ≤ k * L / Real.pi)
    {V₁ Q_r : R3 → ℝ} (hV1_c : Continuous V₁) (hQr_c : Continuous Q_r)
    (hV1_b : ∀ x ∈ closedBox3 L, |V₁ x| ≤ M_V)
    (hQr_b : ∀ x ∈ closedBox3 L, |Q_r x| ≤ M_Q)
    {A₁ A₂ A₃ B₁ B₂ B₃ : ℕ} (hA1 : 1 ≤ A₁) (hA2 : 1 ≤ A₂)
    (hA_sum : (A₁ : ℝ) + (A₂ : ℝ) ≤ 9 * Real.sqrt (k * L / Real.pi)) :
    let R_k := k * L / Real.pi
    let g₁ := topFaceHelmProp L k (A₁ - 1) (B₁ - 1)
    let g₂ := topFaceHelmProp L k (A₂ - 1) (B₂ - 1)
    let h := botFaceHelmProp L k (A₃ - 1) (B₃ - 1)
    |(1 / k) * (∫ x in boxSetND b3 L, V₁ x * h x *
        (g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1))| ≤ 72 * M_V / Real.sqrt R_k ∧
    |(1 / k) * (∫ x in boxSetND b3 L, Q_r x * h x * (g₁ x * g₂ x))| ≤
      (8 * L / Real.pi) * M_Q / Real.sqrt R_k := by
  intro R_k g₁ g₂ h
  have ⟨hsq_ge, _, _, _⟩ := dfh_Rk_basic_bounds hRk
  have hRk_pos : 0 < R_k := by linarith only [hRk]
  have hsq_pos : 0 < Real.sqrt R_k := by linarith only [hsq_ge]
  have hsq2 : Real.sqrt R_k ^ 2 = R_k := Real.sq_sqrt hRk_pos.le
  have hR_ge_sq : Real.sqrt R_k ≤ R_k := by nlinarith only [hsq_ge, hsq2]
  have hk_eq : k = (Real.pi / L) * R_k := by
    dsimp only [R_k]; field_simp [hL.ne', Real.pi_ne_zero]
  have hk_pos : 0 < k := by rw [hk_eq]; positivity
  have hsq2L : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  have hg1_c := (contDiff_topFaceHelmProp L k (A₁ - 1) (B₁ - 1)).continuous
  have hg2_c := (contDiff_topFaceHelmProp L k (A₂ - 1) (B₂ - 1)).continuous
  have hh_c := (contDiff_botFaceHelmProp L k (A₃ - 1) (B₃ - 1)).continuous
  constructor
  · have hdg_b : ∀ (A B : ℕ) (_hA : 1 ≤ A) (x : R3),
        |gradR3 (topFaceHelmProp L k (A - 1) (B - 1)) x 1| ≤
          (2 / L) * (Real.pi * (A : ℝ) / L) := fun A B hA x => by
      rw [gradR3_topFaceHelmProp_apply]
      have hA' : ((A - 1 : ℕ) : ℝ) + 1 = (A : ℝ) := by rw [Nat.cast_sub hA]; push_cast; ring
      rw [hA', abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (by positivity : 0 ≤ Real.pi * (A : ℝ) / L)]
      calc |Real.sin _| * (Real.sqrt (2 / L) * (Real.pi * (A : ℝ) / L) * |Real.cos _|) *
            |dirSine1D L (B - 1) (x 2)|
          ≤ 1 * (Real.sqrt (2 / L) * (Real.pi * (A : ℝ) / L) * 1) * Real.sqrt (2 / L) :=
            mul_le_mul (mul_le_mul (Real.abs_sin_le_one _)
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
              (by positivity) zero_le_one) (abs_dirSine1D_le hL _ _) (abs_nonneg _) (by positivity)
        _ = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * (Real.pi * (A : ℝ) / L) := by ring
        _ = (2 / L) * (Real.pi * (A : ℝ) / L) := by rw [hsq2L]
    have hdg1_c : Continuous (fun x => gradR3 g₁ x 1) := by
      have : (fun x => gradR3 g₁ x 1) = fun x => dirDerivR b3 1 g₁ x := by
        ext x; unfold gradR3 gradVec dirDerivR; simp [b3, EuclideanSpace.basisFun_apply]
      rw [this]
      exact ((contDiff_topFaceHelmProp L k (A₁ - 1) (B₁ - 1)).continuous_fderiv
        (by norm_num)).clm_apply continuous_const
    have hdg2_c : Continuous (fun x => gradR3 g₂ x 1) := by
      have : (fun x => gradR3 g₂ x 1) = fun x => dirDerivR b3 1 g₂ x := by
        ext x; unfold gradR3 gradVec dirDerivR; simp [b3, EuclideanSpace.basisFun_apply]
      rw [this]
      exact ((contDiff_topFaceHelmProp L k (A₂ - 1) (B₂ - 1)).continuous_fderiv
        (by norm_num)).clm_apply continuous_const
    have hc := (hV1_c.mul hh_c).mul ((hg2_c.mul hdg1_c).add (hg1_c.mul hdg2_c))
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hk_pos)]
    have hint : |∫ x in boxSetND b3 L, V₁ x * h x *
        (g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1)| ≤
        L ^ 3 * (M_V * (2 / L) ^ 3 * (Real.pi * ((A₁ : ℝ) + (A₂ : ℝ)) / L)) := by
      refine abs_integral_le_integral_abs.trans ?_
      refine (MeasureTheory.setIntegral_mono_on
        (integrableOn_boxSetND_of_continuousR b3 L hc).abs
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun _ => M_V * (2 / L) ^ 3 * (Real.pi * ((A₁ : ℝ) + (A₂ : ℝ)) / L))
          continuous_const)
        (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
      · have hxcl := dfh_boxSetND_subset_closedBox3 hx
        dsimp only [Pi.mul_apply, Pi.add_apply]; rw [abs_mul, abs_mul]
        have hsum : |g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1| ≤
            (2 / L) ^ 2 * (Real.pi * ((A₁ : ℝ) + (A₂ : ℝ)) / L) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          have t1 := mul_le_mul (abs_topFaceHelmProp_le (k := k) hL (A₂ - 1) (B₂ - 1) x)
            (hdg_b A₁ B₁ hA1 x) (abs_nonneg _) (by positivity)
          have t2 := mul_le_mul (abs_topFaceHelmProp_le (k := k) hL (A₁ - 1) (B₁ - 1) x)
            (hdg_b A₂ B₂ hA2 x) (abs_nonneg _) (by positivity)
          linarith only [t1, t2, show (2 / L) * ((2 / L) * (Real.pi * (A₁ : ℝ) / L)) +
            (2 / L) * ((2 / L) * (Real.pi * (A₂ : ℝ) / L)) =
            (2 / L) ^ 2 * (Real.pi * ((A₁ : ℝ) + (A₂ : ℝ)) / L) by ring]
        calc |V₁ x| * |h x| * |g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1|
            ≤ (M_V * (2 / L)) * ((2 / L) ^ 2 * (Real.pi * ((A₁ : ℝ) + (A₂ : ℝ)) / L)) :=
              mul_le_mul (mul_le_mul (hV1_b x hxcl) (abs_botFaceHelmProp_le hL _ _ x)
                (abs_nonneg _) hMV) hsum (abs_nonneg _) (by positivity)
          _ = M_V * (2 / L) ^ 3 * (Real.pi * ((A₁ : ℝ) + (A₂ : ℝ)) / L) := by ring
      · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
          volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
    refine (mul_le_mul_of_nonneg_left hint (by positivity)).trans ?_
    have hsim : (1 / k) * (L ^ 3 * (M_V * (2 / L) ^ 3 *
        (Real.pi * ((A₁ : ℝ) + (A₂ : ℝ)) / L))) =
        8 * M_V * ((A₁ : ℝ) + (A₂ : ℝ)) / R_k := by
      rw [hk_eq]; field_simp [hL.ne', Real.pi_ne_zero, hRk_pos.ne']; ring
    rw [hsim, div_le_div_iff₀ hRk_pos hsq_pos]
    calc 8 * M_V * ((A₁ : ℝ) + (A₂ : ℝ)) * Real.sqrt R_k
        ≤ 8 * M_V * (9 * Real.sqrt R_k) * Real.sqrt R_k := by
          have := mul_le_mul_of_nonneg_left hA_sum (by positivity : 0 ≤ 8 * M_V)
          exact mul_le_mul_of_nonneg_right this hsq_pos.le
      _ = 72 * M_V * Real.sqrt R_k ^ 2 := by ring
      _ = 72 * M_V * R_k := by rw [hsq2]
  · have hc := (hQr_c.mul hh_c).mul (hg1_c.mul hg2_c)
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hk_pos)]
    have hint : |∫ x in boxSetND b3 L, Q_r x * h x * (g₁ x * g₂ x)| ≤ 8 * M_Q := by
      refine abs_integral_le_integral_abs.trans ?_
      refine (MeasureTheory.setIntegral_mono_on
        (integrableOn_boxSetND_of_continuousR b3 L hc).abs
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun _ => M_Q * (2 / L) ^ 3) continuous_const)
        (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
      · have hxcl := dfh_boxSetND_subset_closedBox3 hx
        dsimp only [Pi.mul_apply]; rw [abs_mul, abs_mul, abs_mul]
        calc |Q_r x| * |h x| * (|g₁ x| * |g₂ x|)
            ≤ (M_Q * (2 / L)) * ((2 / L) * (2 / L)) :=
              mul_le_mul (mul_le_mul (hQr_b x hxcl) (abs_botFaceHelmProp_le hL _ _ x)
                (abs_nonneg _) hMQ)
                (mul_le_mul (abs_topFaceHelmProp_le hL _ _ x) (abs_topFaceHelmProp_le hL _ _ x)
                  (abs_nonneg _) (by positivity))
                (by positivity) (by positivity)
          _ = M_Q * (2 / L) ^ 3 := by ring
      · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
          volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
        field_simp [hL.ne']; ring
    refine (mul_le_mul_of_nonneg_left hint (by positivity)).trans ?_
    have hsim : (1 / k) * (8 * M_Q) = (8 * L / Real.pi) * M_Q / R_k := by
      rw [hk_eq]; field_simp [hL.ne', Real.pi_ne_zero, hRk_pos.ne']
    rw [hsim]
    exact div_le_div_of_nonneg_left (by positivity) hsq_pos hR_ge_sq


/-- **Two-Angle Phase + `2×2` Angle Elimination for `(V₀, V₂)`:**
Given an abstract propagating bilinear DtN bound `E_lin` for `(V₀, V₁, V₂, Q_r)` on `Q_L` with
`200000 ≤ R_k = k L / π`, isolates BOTH `|convPropSV0 L V₀ N₀ P Q|` AND `|convPropSV2 L V₂ N₀ P Q|`
uniformly for all `1 ≤ N₀`, `1 ≤ P`, `0 ≤ Q` with `N₀, P, Q ≤ R_k^{1/5}`. -/
private lemma convProp_V0_V2_raw_bound {L k M_V M_dV M_Q E_lin : ℝ} (hL : 0 < L)
    (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV) (hMQ : 0 ≤ M_Q) (hE : 0 ≤ E_lin)
    (hRk : (200000 : ℝ) ≤ k * L / Real.pi)
    {V₀ V₁ V₂ Q_r : R3 → ℝ}
    (hV0_cd : ContDiff ℝ 1 V₀) (hV1_c : Continuous V₁)
    (hV2_cd : ContDiff ℝ 1 V₂) (hQr_c : Continuous Q_r)
    (hV0_b : ∀ x ∈ closedBox3 L, |V₀ x| ≤ M_V)
    (hV1_b : ∀ x ∈ closedBox3 L, |V₁ x| ≤ M_V)
    (hV2_b : ∀ x ∈ closedBox3 L, |V₂ x| ≤ M_V)
    (hQr_b : ∀ x ∈ closedBox3 L, |Q_r x| ≤ M_Q)
    (hdV0_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j V₀ x| ≤ M_dV)
    (hdV2_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j V₂ x| ≤ M_dV)
    (hbil : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ),
      wgTransFreq L a₁ b₁ ^ 2 ≤ k ^ 2 → wgTransFreq L a₂ b₂ ^ 2 ≤ k ^ 2 →
      wgTransFreq L a₃ b₃ ^ 2 ≤ k ^ 2 →
      let g₁ := topFaceHelmProp L k a₁ b₁
      let g₂ := topFaceHelmProp L k a₂ b₂
      let h := botFaceHelmProp L k a₃ b₃
      |∫ x in boxSetND b3 L, h x *
        (V₀ x * (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0) +
         V₁ x * (g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1) +
         V₂ x * (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2) +
         Q_r x * (g₁ x * g₂ x))| ≤ E_lin)
    {N₀ P Q : ℕ} (hN1 : 1 ≤ N₀) (hP1 : 1 ≤ P)
    (hN_le : (N₀ : ℝ) ≤ (k * L / Real.pi) ^ ((1 : ℝ) / 5))
    (hP_le : (P : ℝ) ≤ (k * L / Real.pi) ^ ((1 : ℝ) / 5))
    (hQ_le : (Q : ℝ) ≤ (k * L / Real.pi) ^ ((1 : ℝ) / 5)) :
    let R_k := k * L / Real.pi
    let E_tot := E_lin / k +
      ((125 / Real.pi) * (2 * M_V + L * M_dV) + (800 * Real.pi + 93) * M_V +
        (8 * L / Real.pi) * M_Q) / Real.sqrt R_k
    let E_sc := 16 * Real.sqrt 2 * L * Real.sqrt L * E_tot
    |convPropSV0 L V₀ N₀ P Q| ≤ 120 * E_sc ∧ |convPropSV2 L V₂ N₀ P Q| ≤ 120 * E_sc := by
  intro R_k E_tot E_sc
  have ⟨hsq_ge, _, _, _⟩ := dfh_Rk_basic_bounds hRk
  have hRk_pos : 0 < R_k := by linarith only [hRk]
  have hsq_pos : 0 < Real.sqrt R_k := by linarith only [hsq_ge]
  have hsq2 : Real.sqrt R_k ^ 2 = R_k := Real.sq_sqrt hRk_pos.le
  have hR_ge_sq : Real.sqrt R_k ≤ R_k := by nlinarith only [hsq_ge, hsq2]
  have hk_eq : k = (Real.pi / L) * R_k := by
    dsimp only [R_k]; field_simp [hL.ne', Real.pi_ne_zero]
  have hk_pos : 0 < k := by rw [hk_eq]; positivity
  set M_idx : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.sqrt R_k)
  set A₃ : ℕ := 18 * M_idx - P
  let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
  set pref : ℝ := Real.sqrt (L / 2) / (16 * L ^ 2)
  have hpref_pos : 0 < pref := by dsimp only [pref]; positivity
  have hpref_inv : pref * (16 * Real.sqrt 2 * L * Real.sqrt L) = 1 := by
    dsimp only [pref]
    have hsqL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsqL2 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
    rw [Real.sqrt_div hL.le 2]
    field_simp [hL.ne', hsqL_ne, hsq2_ne]
    nlinarith only [hsqL2]
  have hEtot_nn : 0 ≤ E_tot := by dsimp only [E_tot]; positivity
  have hEsc_nn : 0 ≤ E_sc := by dsimp only [E_sc]; positivity
  have hraw0 := abs_convPropRaw_le hL hMV hV0_cd.continuous hV0_b N₀ P Q
  have hraw2 := abs_convPropRaw_le hL hMV hV2_cd.continuous hV2_b N₀ P Q
  -- Step 1: For each angle `is34 : Bool`, phase elimination yields both `sin` and `cos` equations
  have hangle : ∀ (is34 : Bool),
      let B₃0 := Nat.floor (convPropBeta is34 * R_k)
      |(w A₃ B₃0 / R_k) * convPropSV0 L V₀ N₀ P Q +
        ((B₃0 : ℝ) / R_k) * convPropCV2 L V₂ N₀ P Q| ≤ 4 * E_sc ∧
      |(w A₃ B₃0 / R_k) * (-convPropCV0 L V₀ N₀ P Q) +
        ((B₃0 : ℝ) / R_k) * convPropSV2 L V₂ N₀ P Q| ≤ 4 * E_sc := by
    intro is34 B₃0
    have hph_det := convProp_phase_det is34 hRk hP_le
    set c_sin : ℝ := (w A₃ B₃0 / R_k) * convPropSV0 L V₀ N₀ P Q +
      ((B₃0 : ℝ) / R_k) * convPropCV2 L V₂ N₀ P Q
    set c_cos : ℝ := (w A₃ B₃0 / R_k) * (-convPropCV0 L V₀ N₀ P Q) +
      ((B₃0 : ℝ) / R_k) * convPropSV2 L V₂ N₀ P Q
    have hphase_eq : ∀ (phase : Fin 2),
        let B₃ := B₃0 + phase.1
        let θ := Real.pi * w A₃ B₃
        |c_cos * Real.cos θ + c_sin * Real.sin θ| ≤ E_sc := by
      intro phase B₃ θ
      obtain ⟨A₁, A₂, B₁, B₂, hA1, hA2, hA3, hB1, hB2, hB3, hA_res, hB_res, hA_sum,
        h1_sq, h2_sq, h3_sq, _, _, _, _, hw_res, hw_sum_lo, hw_sp1, hw_sp2,
        hA_sp1, hA_sp2, hA_sp3, hB_sp1, hB_sp2, hB_sp3⟩ :=
        convProp_exists_triple is34 hRk hN1 hP1 hN_le hP_le hQ_le phase
      have hp1 : wgTransFreq L (A₁ - 1) (B₁ - 1) ^ 2 ≤ k ^ 2 :=
        wgTransFreq_sq_le_of_scaled hL hA1 hB1 h1_sq
      have hp2 : wgTransFreq L (A₂ - 1) (B₂ - 1) ^ 2 ≤ k ^ 2 :=
        wgTransFreq_sq_le_of_scaled hL hA2 hB2 h2_sq
      have hp3 : wgTransFreq L (A₃ - 1) (B₃ - 1) ^ 2 ≤ k ^ 2 :=
        wgTransFreq_sq_le_of_scaled hL hA3 hB3 h3_sq
      have hθ_eq : wgPropFreq L k (A₃ - 1) (B₃ - 1) * L = θ := by
        rw [wgPropFreq_eq_scaled hL hA3 hB3]; dsimp only [θ, w]
        set W3 := Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2)
        field_simp [hL.ne']
      have hb_all := hbil (A₁ - 1) (B₁ - 1) (A₂ - 1) (B₂ - 1) (A₃ - 1) (B₃ - 1) hp1 hp2 hp3
      set g₁ := topFaceHelmProp L k (A₁ - 1) (B₁ - 1)
      set g₂ := topFaceHelmProp L k (A₂ - 1) (B₂ - 1)
      set h := botFaceHelmProp L k (A₃ - 1) (B₃ - 1)
      have hI0 := convProp_V0_iso hL hMV hMdV hRk hV0_cd hV0_b hdV0_b hA1 hA2 hA3 hB1 hB2 hB3
        hN_le hA_res hB_res hw_res hw_sum_lo hw_sp1 hw_sp2 hA_sp1 hA_sp2 hA_sp3 hB_sp1 hB_sp2 hB_sp3
      have hI2 := convProp_V2_iso hL hMV hMdV hRk hV2_cd hV2_b hdV2_b hA1 hA2 hA3 hB1 hB2 hB3
        hQ_le hA_res hB_res h1_sq h2_sq hw_res hw_sum_lo hw_sp1 hw_sp2
        hA_sp1 hA_sp2 hA_sp3 hB_sp1 hB_sp2 hB_sp3
      have ⟨hI1, hIQ⟩ := convProp_V1_Q_triv (A₃ := A₃) (B₁ := B₁) (B₂ := B₂) (B₃ := B₃)
        hL hMV hMQ hRk hV1_c hQr_c hV1_b hQr_b hA1 hA2 hA_sum
      rw [hθ_eq] at hI0 hI2
      -- Split total bilinear integral into `I0 + I1 + I2 + IQ`
      have hg1_c := (contDiff_topFaceHelmProp L k (A₁ - 1) (B₁ - 1)).continuous
      have hg2_c := (contDiff_topFaceHelmProp L k (A₂ - 1) (B₂ - 1)).continuous
      have hh_c := (contDiff_botFaceHelmProp L k (A₃ - 1) (B₃ - 1)).continuous
      have hdg_c : ∀ (j : Fin 3) (a b : ℕ),
          Continuous (fun x => gradR3 (topFaceHelmProp L k a b) x j) := fun j a b => by
        have : (fun x => gradR3 (topFaceHelmProp L k a b) x j) =
            fun x => dirDerivR b3 j (topFaceHelmProp L k a b) x := by
          ext x; unfold gradR3 gradVec dirDerivR; simp [b3, EuclideanSpace.basisFun_apply]
        rw [this]
        exact ((contDiff_topFaceHelmProp L k a b).continuous_fderiv
          (by norm_num)).clm_apply continuous_const
      have hi0 : IntegrableOn (fun x => V₀ x * h x *
          (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0)) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L ((hV0_cd.continuous.mul hh_c).mul
          ((hg2_c.mul (hdg_c 0 (A₁ - 1) (B₁ - 1))).add (hg1_c.mul (hdg_c 0 (A₂ - 1) (B₂ - 1)))))
      have hi1 : IntegrableOn (fun x => V₁ x * h x *
          (g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1)) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L ((hV1_c.mul hh_c).mul
          ((hg2_c.mul (hdg_c 1 (A₁ - 1) (B₁ - 1))).add (hg1_c.mul (hdg_c 1 (A₂ - 1) (B₂ - 1)))))
      have hi2 : IntegrableOn (fun x => V₂ x * h x *
          (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2)) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L ((hV2_cd.continuous.mul hh_c).mul
          ((hg2_c.mul (hdg_c 2 (A₁ - 1) (B₁ - 1))).add (hg1_c.mul (hdg_c 2 (A₂ - 1) (B₂ - 1)))))
      have hiQ : IntegrableOn (fun x => Q_r x * h x * (g₁ x * g₂ x)) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L ((hQr_c.mul hh_c).mul (hg1_c.mul hg2_c))
      have hsum_eq : (1 / k) * (∫ x in boxSetND b3 L, h x *
            (V₀ x * (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0) +
             V₁ x * (g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1) +
             V₂ x * (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2) +
             Q_r x * (g₁ x * g₂ x))) =
          (1 / k) * (∫ x in boxSetND b3 L, V₀ x * h x *
            (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0)) +
          (1 / k) * (∫ x in boxSetND b3 L, V₁ x * h x *
            (g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1)) +
          (1 / k) * (∫ x in boxSetND b3 L, V₂ x * h x *
            (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2)) +
          (1 / k) * (∫ x in boxSetND b3 L, Q_r x * h x * (g₁ x * g₂ x)) := by
        have hpt : ∀ x : R3, h x *
            (V₀ x * (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0) +
             V₁ x * (g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1) +
             V₂ x * (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2) +
             Q_r x * (g₁ x * g₂ x)) =
            V₀ x * h x * (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0) +
            V₁ x * h x * (g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1) +
            V₂ x * h x * (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2) +
            Q_r x * h x * (g₁ x * g₂ x) := fun x => by ring
        rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
          dfc_integral_add4 hi0 hi1 hi2 hiQ]; ring
      have htot_k : |(1 / k) * (∫ x in boxSetND b3 L, h x *
            (V₀ x * (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0) +
             V₁ x * (g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1) +
             V₂ x * (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2) +
             Q_r x * (g₁ x * g₂ x)))| ≤ E_lin / k := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hk_pos), one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right hb_all hk_pos.le
      -- Freeze `(w₃(phase), B₃(phase)) → (w₃(0), B₃(0))` at cost `≤ M_V / √R_k`
      have hfreeze : |pref * ((w A₃ B₃ / R_k) *
            (Real.sin θ * convPropSV0 L V₀ N₀ P Q - Real.cos θ * convPropCV0 L V₀ N₀ P Q) +
            ((B₃ : ℝ) / R_k) *
            (Real.sin θ * convPropCV2 L V₂ N₀ P Q + Real.cos θ * convPropSV2 L V₂ N₀ P Q)) -
          pref * (c_cos * Real.cos θ + c_sin * Real.sin θ)| ≤ M_V / Real.sqrt R_k := by
        have hdw : |w A₃ B₃ - w A₃ B₃0| / R_k ≤ 1 / Real.sqrt R_k := by
          have h1 : |w A₃ B₃ - w A₃ B₃0| ≤ 1 := by
            fin_cases phase
            · simp [B₃]
            · exact hph_det.2.trans (by norm_num)
          exact (div_le_div_of_nonneg_right h1 hRk_pos.le).trans
            (div_le_div_of_nonneg_left zero_le_one hsq_pos hR_ge_sq)
        have hdB : |(B₃ : ℝ) - (B₃0 : ℝ)| / R_k ≤ 1 / Real.sqrt R_k := by
          have h1 : |(B₃ : ℝ) - (B₃0 : ℝ)| ≤ 1 := by
            fin_cases phase
            · simp [B₃]
            · dsimp only [B₃]; push_cast; norm_num
          exact (div_le_div_of_nonneg_right h1 hRk_pos.le).trans
            (div_le_div_of_nonneg_left zero_le_one hsq_pos hR_ge_sq)
        have hdecomp : pref * ((w A₃ B₃ / R_k) *
              (Real.sin θ * convPropSV0 L V₀ N₀ P Q - Real.cos θ * convPropCV0 L V₀ N₀ P Q) +
              ((B₃ : ℝ) / R_k) *
              (Real.sin θ * convPropCV2 L V₂ N₀ P Q + Real.cos θ * convPropSV2 L V₂ N₀ P Q)) -
            pref * (c_cos * Real.cos θ + c_sin * Real.sin θ) =
            ((w A₃ B₃ - w A₃ B₃0) / R_k) * (pref *
              (Real.sin θ * convPropSV0 L V₀ N₀ P Q - Real.cos θ * convPropCV0 L V₀ N₀ P Q)) +
            (((B₃ : ℝ) - (B₃0 : ℝ)) / R_k) * (pref *
              (Real.sin θ * convPropCV2 L V₂ N₀ P Q + Real.cos θ * convPropSV2 L V₂ N₀ P Q)) := by
          dsimp only [c_cos, c_sin]; ring
        rw [hdecomp]
        have hpm := convProp_pref_mul_raw_le hL hMV
        have hb0 : |pref * (Real.sin θ * convPropSV0 L V₀ N₀ P Q -
            Real.cos θ * convPropCV0 L V₀ N₀ P Q)| ≤ (1 / 4 : ℝ) * M_V := by
          rw [abs_mul, abs_of_pos hpref_pos]
          have hs : |Real.sin θ * convPropSV0 L V₀ N₀ P Q -
              Real.cos θ * convPropCV0 L V₀ N₀ P Q| ≤
              2 * (2 * Real.sqrt 2 * L * Real.sqrt L * M_V) := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_mul]
            have a1 := mul_le_mul (Real.abs_sin_le_one θ) hraw0.1 (abs_nonneg _) zero_le_one
            have a2 := mul_le_mul (Real.abs_cos_le_one θ) hraw0.2.1 (abs_nonneg _) zero_le_one
            linarith only [a1, a2]
          exact (mul_le_mul_of_nonneg_left hs hpref_pos.le).trans_eq
            (by dsimp only [pref] at hpm ⊢; linarith only [hpm])
        have hb2 : |pref * (Real.sin θ * convPropCV2 L V₂ N₀ P Q +
            Real.cos θ * convPropSV2 L V₂ N₀ P Q)| ≤ (1 / 4 : ℝ) * M_V := by
          rw [abs_mul, abs_of_pos hpref_pos]
          have hs : |Real.sin θ * convPropCV2 L V₂ N₀ P Q +
              Real.cos θ * convPropSV2 L V₂ N₀ P Q| ≤
              2 * (2 * Real.sqrt 2 * L * Real.sqrt L * M_V) := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            have a1 := mul_le_mul (Real.abs_sin_le_one θ) hraw2.2.2.2 (abs_nonneg _) zero_le_one
            have a2 := mul_le_mul (Real.abs_cos_le_one θ) hraw2.2.2.1 (abs_nonneg _) zero_le_one
            linarith only [a1, a2]
          exact (mul_le_mul_of_nonneg_left hs hpref_pos.le).trans_eq
            (by dsimp only [pref] at hpm ⊢; linarith only [hpm])
        have t1 : |((w A₃ B₃ - w A₃ B₃0) / R_k) *
            (pref * (Real.sin θ * convPropSV0 L V₀ N₀ P Q -
              Real.cos θ * convPropCV0 L V₀ N₀ P Q))| ≤
            (1 / Real.sqrt R_k) * ((1 / 4 : ℝ) * M_V) := by
          rw [abs_mul, abs_div, abs_of_pos hRk_pos]
          exact mul_le_mul hdw hb0 (abs_nonneg _) (by positivity)
        have t2 : |(((B₃ : ℝ) - (B₃0 : ℝ)) / R_k) *
            (pref * (Real.sin θ * convPropCV2 L V₂ N₀ P Q +
              Real.cos θ * convPropSV2 L V₂ N₀ P Q))| ≤
            (1 / Real.sqrt R_k) * ((1 / 4 : ℝ) * M_V) := by
          rw [abs_mul, abs_div, abs_of_pos hRk_pos]
          exact mul_le_mul hdB hb2 (abs_nonneg _) (by positivity)
        refine (abs_add_le _ _).trans ?_
        have hnn : 0 ≤ M_V / Real.sqrt R_k := by positivity
        linarith only [t1, t2, hnn, show (1 / Real.sqrt R_k) * ((1 / 4 : ℝ) * M_V) =
          (1 / 4 : ℝ) * (M_V / Real.sqrt R_k) by ring]
      -- Combine all bounds to get `|pref * (c_cos * cos θ + c_sin * sin θ)| ≤ E_tot`
      have hpref_bd : |pref * (c_cos * Real.cos θ + c_sin * Real.sin θ)| ≤ E_tot := by
        set T_all := (1 / k) * (∫ x in boxSetND b3 L, h x *
          (V₀ x * (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0) +
           V₁ x * (g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1) +
           V₂ x * (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2) +
           Q_r x * (g₁ x * g₂ x)))
        set T0 := (1 / k) * (∫ x in boxSetND b3 L, V₀ x * h x *
          (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0))
        set T1 := (1 / k) * (∫ x in boxSetND b3 L, V₁ x * h x *
          (g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1))
        set T2 := (1 / k) * (∫ x in boxSetND b3 L, V₂ x * h x *
          (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2))
        set TQ := (1 / k) * (∫ x in boxSetND b3 L, Q_r x * h x * (g₁ x * g₂ x))
        set R0 := pref * (w A₃ B₃ / R_k) *
          (Real.sin θ * convPropSV0 L V₀ N₀ P Q - Real.cos θ * convPropCV0 L V₀ N₀ P Q)
        set R2 := pref * ((B₃ : ℝ) / R_k) *
          (Real.sin θ * convPropCV2 L V₂ N₀ P Q + Real.cos θ * convPropSV2 L V₂ N₀ P Q)
        set Rf := pref * (c_cos * Real.cos θ + c_sin * Real.sin θ)
        have hdecomp : Rf = T_all - T1 - TQ - (T0 - R0) - (T2 - R2) - ((R0 + R2) - Rf) := by
          linarith only [hsum_eq]
        have htri : |Rf| ≤ |T_all| + |T1| + |TQ| + |T0 - R0| + |T2 - R2| + |(R0 + R2) - Rf| := by
          calc |Rf| = |T_all - T1 - TQ - (T0 - R0) - (T2 - R2) - ((R0 + R2) - Rf)| :=
                congrArg abs hdecomp
            _ ≤ |T_all| + |T1| + |TQ| + |T0 - R0| + |T2 - R2| + |(R0 + R2) - Rf| := by
                have a1 := abs_sub_le_add (T_all - T1 - TQ - (T0 - R0) - (T2 - R2)) ((R0 + R2) - Rf)
                have a2 := abs_sub_le_add (T_all - T1 - TQ - (T0 - R0)) (T2 - R2)
                have a3 := abs_sub_le_add (T_all - T1 - TQ) (T0 - R0)
                have a4 := abs_sub_le_add (T_all - T1) TQ
                have a5 := abs_sub_le_add T_all T1
                linarith only [a1, a2, a3, a4, a5]
        have hfr' : |(R0 + R2) - Rf| ≤ M_V / Real.sqrt R_k := by
          have : R0 + R2 = pref * ((w A₃ B₃ / R_k) *
              (Real.sin θ * convPropSV0 L V₀ N₀ P Q - Real.cos θ * convPropCV0 L V₀ N₀ P Q) +
              ((B₃ : ℝ) / R_k) *
              (Real.sin θ * convPropCV2 L V₂ N₀ P Q + Real.cos θ * convPropSV2 L V₂ N₀ P Q)) := by
            dsimp only [R0, R2]; ring
          rw [this]; exact hfreeze
        have hTall' : |T_all| ≤ E_lin / k := htot_k
        have hT1' : |T1| ≤ 72 * M_V / Real.sqrt R_k := hI1
        have hTQ' : |TQ| ≤ (8 * L / Real.pi) * M_Q / Real.sqrt R_k := hIQ
        have hT0' : |T0 - R0| ≤
            ((50 / Real.pi) * (2 * M_V + L * M_dV) + (400 * Real.pi + 10) * M_V) /
              Real.sqrt R_k := hI0
        have hT2' : |T2 - R2| ≤
            ((75 / Real.pi) * (2 * M_V + L * M_dV) + (400 * Real.pi + 10) * M_V) /
              Real.sqrt R_k := hI2
        refine htri.trans ?_
        have hsum_rhs : E_lin / k + 72 * M_V / Real.sqrt R_k +
            (8 * L / Real.pi) * M_Q / Real.sqrt R_k +
            ((50 / Real.pi) * (2 * M_V + L * M_dV) + (400 * Real.pi + 10) * M_V) / Real.sqrt R_k +
            ((75 / Real.pi) * (2 * M_V + L * M_dV) + (400 * Real.pi + 10) * M_V) / Real.sqrt R_k +
            M_V / Real.sqrt R_k = E_tot := by dsimp only [E_tot]; ring
        linarith only [hTall', hT1', hTQ', hT0', hT2', hfr', hsum_rhs]
      rw [abs_mul, abs_of_pos hpref_pos] at hpref_bd
      have hsc := mul_le_mul_of_nonneg_left hpref_bd
        (by positivity : 0 ≤ 16 * Real.sqrt 2 * L * Real.sqrt L)
      calc |c_cos * Real.cos θ + c_sin * Real.sin θ|
          = (pref * (16 * Real.sqrt 2 * L * Real.sqrt L)) *
              |c_cos * Real.cos θ + c_sin * Real.sin θ| := by rw [hpref_inv, one_mul]
        _ = (16 * Real.sqrt 2 * L * Real.sqrt L) *
              (pref * |c_cos * Real.cos θ + c_sin * Real.sin θ|) := by ring
        _ ≤ E_sc := hsc
    have h0 := hphase_eq 0
    have h1 := hphase_eq 1
    simp only [Fin.val_zero, Fin.val_one, add_zero] at h0 h1
    have hdet : (1 : ℝ) / 2 ≤ |Real.sin (Real.pi * w A₃ (B₃0 + 1) - Real.pi * w A₃ B₃0)| := by
      rw [show Real.pi * w A₃ (B₃0 + 1) - Real.pi * w A₃ B₃0 =
        -(Real.pi * (w A₃ B₃0 - w A₃ (B₃0 + 1))) by ring, Real.sin_neg, abs_neg]
      exact hph_det.1
    have hcos_bd : |c_cos| ≤ 4 * E_sc :=
      abs_le_of_phase_sin_pair hEsc_nn hdet h0 h1
    have hsin_bd : |c_sin| ≤ 4 * E_sc := by
      have hdet' : (1 : ℝ) / 2 ≤
          |Real.sin ((Real.pi * w A₃ (B₃0 + 1) - Real.pi / 2) -
            (Real.pi * w A₃ B₃0 - Real.pi / 2))| := by
        rwa [sub_sub_sub_cancel_right]
      have h0' : |c_sin * Real.cos (Real.pi * w A₃ B₃0 - Real.pi / 2) +
          (-c_cos) * Real.sin (Real.pi * w A₃ B₃0 - Real.pi / 2)| ≤ E_sc := by
        rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
        rwa [show c_sin * Real.sin (Real.pi * w A₃ B₃0) +
            (-c_cos) * -Real.cos (Real.pi * w A₃ B₃0) =
            c_cos * Real.cos (Real.pi * w A₃ B₃0) + c_sin * Real.sin (Real.pi * w A₃ B₃0) by ring]
      have h1' : |c_sin * Real.cos (Real.pi * w A₃ (B₃0 + 1) - Real.pi / 2) +
          (-c_cos) * Real.sin (Real.pi * w A₃ (B₃0 + 1) - Real.pi / 2)| ≤ E_sc := by
        rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
        rwa [show c_sin * Real.sin (Real.pi * w A₃ (B₃0 + 1)) +
            (-c_cos) * -Real.cos (Real.pi * w A₃ (B₃0 + 1)) =
            c_cos * Real.cos (Real.pi * w A₃ (B₃0 + 1)) +
            c_sin * Real.sin (Real.pi * w A₃ (B₃0 + 1)) by ring]
      exact abs_le_of_phase_sin_pair hEsc_nn hdet' h0' h1'
    exact ⟨hsin_bd, hcos_bd⟩
  -- Step 2: `2×2` Cramer inversion across `is34 = false` (`26/100`) and `is34 = true` (`34/100`)
  have ⟨hdet_ang, ha1, ha2, hb1, hb2⟩ := convProp_angle_det hRk hP_le
  have hdet_abs : (7 / 100 : ℝ) ≤
      |(w A₃ (Nat.floor (convPropBeta false * R_k)) / R_k) *
          ((Nat.floor (convPropBeta true * R_k) : ℝ) / R_k) -
       (w A₃ (Nat.floor (convPropBeta true * R_k)) / R_k) *
          ((Nat.floor (convPropBeta false * R_k) : ℝ) / R_k)| :=
    hdet_ang.trans (le_abs_self _)
  have ⟨h26_s, h26_c⟩ := hangle false
  have ⟨h34_s, h34_c⟩ := hangle true
  have ⟨hSV0, _⟩ := convProp_cramer_2x2 ha1 hb1 ha2 hb2 hdet_abs h26_s h34_s
  have ⟨_, hSV2⟩ := convProp_cramer_2x2 ha1 hb1 ha2 hb2 hdet_abs h26_c h34_c
  exact ⟨hSV0.trans_eq (by ring), hSV2.trans_eq (by ring)⟩

/-- Converting raw `convPropSV0`, `convPropSV2` bounds into `mixBasisCoeff` bounds for
`V₀` (`![false, false, false]`) and `V₂` (`![false, false, true]`) on all low modes `n < M`. -/
private lemma convProp_V0_V2_mixBasisCoeff_bound {L k M_V M_dV M_Q E_lin : ℝ} (hL : 0 < L)
    (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV) (hMQ : 0 ≤ M_Q) (hE : 0 ≤ E_lin)
    (hRk : (200000 : ℝ) ≤ k * L / Real.pi)
    {V₀ V₁ V₂ Q_r : R3 → ℝ}
    (hV0_cd : ContDiff ℝ 1 V₀) (hV1_c : Continuous V₁)
    (hV2_cd : ContDiff ℝ 1 V₂) (hQr_c : Continuous Q_r)
    (hV0_b : ∀ x ∈ closedBox3 L, |V₀ x| ≤ M_V)
    (hV1_b : ∀ x ∈ closedBox3 L, |V₁ x| ≤ M_V)
    (hV2_b : ∀ x ∈ closedBox3 L, |V₂ x| ≤ M_V)
    (hQr_b : ∀ x ∈ closedBox3 L, |Q_r x| ≤ M_Q)
    (hdV0_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j V₀ x| ≤ M_dV)
    (hdV2_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j V₂ x| ≤ M_dV)
    (hbil : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ),
      wgTransFreq L a₁ b₁ ^ 2 ≤ k ^ 2 → wgTransFreq L a₂ b₂ ^ 2 ≤ k ^ 2 →
      wgTransFreq L a₃ b₃ ^ 2 ≤ k ^ 2 →
      let g₁ := topFaceHelmProp L k a₁ b₁
      let g₂ := topFaceHelmProp L k a₂ b₂
      let h := botFaceHelmProp L k a₃ b₃
      |∫ x in boxSetND b3 L, h x *
        (V₀ x * (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0) +
         V₁ x * (g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1) +
         V₂ x * (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2) +
         Q_r x * (g₁ x * g₂ x))| ≤ E_lin)
    {M : ℕ} (hM_le : (M : ℝ) ≤ (k * L / Real.pi) ^ ((1 : ℝ) / 5))
    {n : Fin 3 → ℕ} (hn : ∀ j : Fin 3, n j < M) :
    let R_k := k * L / Real.pi
    let E_tot := E_lin / k +
      ((125 / Real.pi) * (2 * M_V + L * M_dV) + (800 * Real.pi + 93) * M_V +
        (8 * L / Real.pi) * M_Q) / Real.sqrt R_k
    let E_sc := 16 * Real.sqrt 2 * L * Real.sqrt L * E_tot
    |mixBasisCoeff L ![false, false, false] V₀ n| ≤ 120 * E_sc ∧
    |mixBasisCoeff L ![false, false, true] V₂ n| ≤ 120 * E_sc := by
  intro R_k E_tot E_sc
  have hN0_le : ((n 0 + 1 : ℕ) : ℝ) ≤ R_k ^ ((1 : ℝ) / 5) :=
    (by exact_mod_cast (Nat.succ_le_of_lt (hn 0)) : ((n 0 + 1 : ℕ) : ℝ) ≤ (M : ℝ)).trans hM_le
  have hP_le : ((n 1 + 1 : ℕ) : ℝ) ≤ R_k ^ ((1 : ℝ) / 5) :=
    (by exact_mod_cast (Nat.succ_le_of_lt (hn 1)) : ((n 1 + 1 : ℕ) : ℝ) ≤ (M : ℝ)).trans hM_le
  have hQ1_le : ((n 2 + 1 : ℕ) : ℝ) ≤ R_k ^ ((1 : ℝ) / 5) :=
    (by exact_mod_cast (Nat.succ_le_of_lt (hn 2)) : ((n 2 + 1 : ℕ) : ℝ) ≤ (M : ℝ)).trans hM_le
  have hQ0_le : ((n 2 : ℕ) : ℝ) ≤ R_k ^ ((1 : ℝ) / 5) :=
    (by exact_mod_cast (le_of_lt (hn 2)) : (n 2 : ℝ) ≤ (M : ℝ)).trans hM_le
  have ⟨hV0_raw, _⟩ := convProp_V0_V2_raw_bound hL hMV hMdV hMQ hE hRk
    hV0_cd hV1_c hV2_cd hQr_c hV0_b hV1_b hV2_b hQr_b hdV0_b hdV2_b hbil
    (Nat.succ_pos _) (Nat.succ_pos _) hN0_le hP_le hQ1_le
  have ⟨_, hV2_raw⟩ := convProp_V0_V2_raw_bound hL hMV hMdV hMQ hE hRk
    hV0_cd hV1_c hV2_cd hQr_c hV0_b hV1_b hV2_b hQr_b hdV0_b hdV2_b hbil
    (Nat.succ_pos _) (Nat.succ_pos _) hN0_le hP_le hQ0_le
  constructor
  · have heq : mixBasisCoeff L ![false, false, false] V₀ n =
        convPropSV0 L V₀ (n 0 + 1) (n 1 + 1) (n 2 + 1) := by
      unfold mixBasisCoeff mixBasis3D convPropSV0
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only; rw [Fin.prod_univ_three]
      simp [mixBasis1D, dirSine1D]
    rw [heq]; exact hV0_raw
  · by_cases hq0 : n 2 = 0
    · have heq : mixBasisCoeff L ![false, false, true] V₂ n =
          (1 / Real.sqrt 2) * convPropSV2 L V₂ (n 0 + 1) (n 1 + 1) (n 2) := by
        unfold mixBasisCoeff mixBasis3D convPropSV2
        rw [← integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only; rw [Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, mixBasis1D, Bool.false_eq_true, ↓reduceIte,
          dirSine1D, neuCos1D, neuWeight, hq0, Nat.cast_zero]
        have hsq : Real.sqrt (1 / L) = (1 / Real.sqrt 2) * Real.sqrt (2 / L) := by
          rw [Real.sqrt_div zero_le_one L, Real.sqrt_one, Real.sqrt_div (by norm_num) L]
          have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [h2ne]
        rw [hsq]; push_cast; ring
      rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2)]
      have h1 : (1 / Real.sqrt 2 : ℝ) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
        exact Real.one_le_sqrt.mpr (by norm_num)
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans hV2_raw
    · have heq : mixBasisCoeff L ![false, false, true] V₂ n =
          convPropSV2 L V₂ (n 0 + 1) (n 1 + 1) (n 2) := by
        unfold mixBasisCoeff mixBasis3D convPropSV2
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only; rw [Fin.prod_univ_three]
        simp [mixBasis1D, dirSine1D, neuCos1D, neuWeight, hq0]
      rw [heq]; exact hV2_raw

/-- Orthogonal coordinate swap `swap12LIE : (x₀, x₁, x₂) ↦ (x₀, x₂, x₁)` on `R3 = ℝ³`. -/
private noncomputable def swap12LIE : R3 ≃ₗᵢ[ℝ] R3 where
  toFun x := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => x (Equiv.swap (1 : Fin 3) 2 j))
  invFun x := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => x (Equiv.swap (1 : Fin 3) 2 j))
  left_inv x := by ext j; simp
  right_inv x := by ext j; simp
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    change ‖x 0‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 1‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2
    ring

private lemma swap12LIE_apply (x : R3) (j : Fin 3) :
    swap12LIE x j = x (Equiv.swap (1 : Fin 3) 2 j) := rfl

private lemma swap12LIE_preimage_boxSetND (L : ℝ) :
    swap12LIE ⁻¹' boxSetND b3 L = boxSetND b3 L := by
  ext x
  simp only [Set.mem_preimage, boxSetND, Set.mem_ofPred_eq]
  constructor
  · intro hx j
    have hj := hx (Equiv.swap (1 : Fin 3) 2 j)
    rw [sl_inner_b3, swap12LIE_apply, Equiv.swap_apply_self] at hj
    rwa [sl_inner_b3]
  · intro hx j
    have hj := hx (Equiv.swap (1 : Fin 3) 2 j)
    rw [sl_inner_b3] at hj
    rwa [sl_inner_b3, swap12LIE_apply]

private lemma swap12LIE_mem_closedBox3 {L : ℝ} {x : R3} (hx : x ∈ closedBox3 L) :
    swap12LIE x ∈ closedBox3 L := by
  refine dfh_mem_closedBox3_of_coord fun j => ?_
  rw [swap12LIE_apply]
  exact dfh_mem_closedBox3_coord hx (Equiv.swap (1 : Fin 3) 2 j)

private lemma integral_boxSetND_swap12 (L : ℝ) (F : R3 → ℝ) :
    (∫ x in boxSetND b3 L, F (swap12LIE x)) = ∫ x in boxSetND b3 L, F x := by
  have hmp : MeasurePreserving swap12LIE volume volume := swap12LIE.measurePreserving
  have hemb := swap12LIE.toHomeomorph.measurableEmbedding
  have h := hmp.setIntegral_preimage_emb hemb F (boxSetND b3 L)
  rwa [swap12LIE_preimage_boxSetND] at h

private lemma dirDerivR_comp_swap12 {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin 3) (x : R3) :
    dirDerivR b3 j (f ∘ swap12LIE) x =
      dirDerivR b3 (Equiv.swap (1 : Fin 3) 2 j) f (swap12LIE x) := by
  unfold dirDerivR
  have hfd : fderiv ℝ (f ∘ swap12LIE) x =
      (fderiv ℝ f (swap12LIE x)).comp swap12LIE.toContinuousLinearMap := by
    have h1 := fderiv_comp x (hf.differentiable (by norm_num) (swap12LIE x))
      swap12LIE.toContinuousLinearMap.differentiableAt
    have h2 : fderiv ℝ (⇑swap12LIE) x = swap12LIE.toContinuousLinearMap :=
      swap12LIE.toContinuousLinearMap.fderiv
    rwa [h2] at h1
  rw [hfd, ContinuousLinearMap.comp_apply]
  congr 1
  have hb3_coord : ∀ (k i : Fin 3), (b3 k) i = if i = k then 1 else 0 := fun k i => by
    rw [← sl_inner_b3 i]
    by_cases h : i = k
    · subst h; rw [b3.inner_eq_one]; simp
    · rw [b3.inner_eq_zero h]; simp [h]
  ext i
  change swap12LIE (b3 j) i = b3 (Equiv.swap (1 : Fin 3) 2 j) i
  rw [swap12LIE_apply, hb3_coord, hb3_coord]
  by_cases hi : Equiv.swap (1 : Fin 3) 2 i = j
  · have h2 : i = Equiv.swap (1 : Fin 3) 2 j := by rw [← hi]; simp
    simp [h2]
  · have hne : i ≠ Equiv.swap (1 : Fin 3) 2 j := fun h => hi (by simp [h])
    simp [hi, hne]

private lemma dfc_wgTransFreq_comm (L : ℝ) (a b : ℕ) :
    wgTransFreq L a b = wgTransFreq L b a := by
  unfold wgTransFreq; congr 1; ring

/-- **Gauge-Free `V₁` Mode Bound via Orthogonal `(x₁ ↔ x₂)` Coordinate Swap:**
Applies `convProp_V0_V2_mixBasisCoeff_bound` to `(V₀ ∘ swap12LIE, V₂ ∘ swap12LIE, V₁ ∘ swap12LIE,
Q_r ∘ swap12LIE)` to recover `|mixBasisCoeff L ![false, true, false] V₁ n|` for all `n < M`. -/
private lemma convProp_V1_mixBasisCoeff_bound {L k M_V M_dV M_Q E_lin : ℝ} (hL : 0 < L)
    (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV) (hMQ : 0 ≤ M_Q) (hE : 0 ≤ E_lin)
    (hRk : (200000 : ℝ) ≤ k * L / Real.pi)
    {V₀ V₁ V₂ Q_r : R3 → ℝ}
    (hV0_cd : ContDiff ℝ 1 V₀) (hV1_cd : ContDiff ℝ 1 V₁)
    (hV2_c : Continuous V₂) (hQr_c : Continuous Q_r)
    (hV0_b : ∀ x ∈ closedBox3 L, |V₀ x| ≤ M_V)
    (hV1_b : ∀ x ∈ closedBox3 L, |V₁ x| ≤ M_V)
    (hV2_b : ∀ x ∈ closedBox3 L, |V₂ x| ≤ M_V)
    (hQr_b : ∀ x ∈ closedBox3 L, |Q_r x| ≤ M_Q)
    (hdV0_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j V₀ x| ≤ M_dV)
    (hdV1_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j V₁ x| ≤ M_dV)
    (hbil : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ),
      wgTransFreq L a₁ b₁ ^ 2 ≤ k ^ 2 → wgTransFreq L a₂ b₂ ^ 2 ≤ k ^ 2 →
      wgTransFreq L a₃ b₃ ^ 2 ≤ k ^ 2 →
      let g₁ := topFaceHelmProp L k a₁ b₁
      let g₂ := topFaceHelmProp L k a₂ b₂
      let h := botFaceHelmProp L k a₃ b₃
      |∫ x in boxSetND b3 L, h x *
        (V₀ x * (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0) +
         V₁ x * (g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1) +
         V₂ x * (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2) +
         Q_r x * (g₁ x * g₂ x))| ≤ E_lin)
    {M : ℕ} (hM_le : (M : ℝ) ≤ (k * L / Real.pi) ^ ((1 : ℝ) / 5))
    {n : Fin 3 → ℕ} (hn : ∀ j : Fin 3, n j < M) :
    let R_k := k * L / Real.pi
    let E_tot := E_lin / k +
      ((125 / Real.pi) * (2 * M_V + L * M_dV) + (800 * Real.pi + 93) * M_V +
        (8 * L / Real.pi) * M_Q) / Real.sqrt R_k
    let E_sc := 16 * Real.sqrt 2 * L * Real.sqrt L * E_tot
    |mixBasisCoeff L ![false, true, false] V₁ n| ≤ 120 * E_sc := by
  intro R_k E_tot E_sc
  have hsw_cd : ContDiff ℝ 1 (swap12LIE : R3 → R3) :=
    swap12LIE.toContinuousLinearMap.contDiff
  have hbil_sw : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ),
      wgTransFreq L a₁ b₁ ^ 2 ≤ k ^ 2 → wgTransFreq L a₂ b₂ ^ 2 ≤ k ^ 2 →
      wgTransFreq L a₃ b₃ ^ 2 ≤ k ^ 2 →
      let g₁ := topFaceHelmProp L k a₁ b₁
      let g₂ := topFaceHelmProp L k a₂ b₂
      let h := botFaceHelmProp L k a₃ b₃
      |∫ x in boxSetND b3 L, h x *
        ((V₀ ∘ swap12LIE) x * (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0) +
         (V₂ ∘ swap12LIE) x * (g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1) +
         (V₁ ∘ swap12LIE) x * (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2) +
         (Q_r ∘ swap12LIE) x * (g₁ x * g₂ x))| ≤ E_lin := by
    intro a₁ b₁ a₂ b₂ a₃ b₃ hp1 hp2 hp3 g₁ g₂ h
    have hp1' : wgTransFreq L b₁ a₁ ^ 2 ≤ k ^ 2 := by
      rw [dfc_wgTransFreq_comm]; exact hp1
    have hp2' : wgTransFreq L b₂ a₂ ^ 2 ≤ k ^ 2 := by
      rw [dfc_wgTransFreq_comm]; exact hp2
    have hp3' : wgTransFreq L b₃ a₃ ^ 2 ≤ k ^ 2 := by
      rw [dfc_wgTransFreq_comm]; exact hp3
    have hb := hbil b₁ a₁ b₂ a₂ b₃ a₃ hp1' hp2' hp3'
    have htop_sw : ∀ (a b : ℕ) (x : R3),
        topFaceHelmProp L k b a (swap12LIE x) = topFaceHelmProp L k a b x := fun a b x => by
      unfold topFaceHelmProp wgPropFreq
      rw [dfc_wgTransFreq_comm, swap12LIE_apply, swap12LIE_apply, swap12LIE_apply]
      have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
      have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
      have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
      rw [h0, h1, h2]; ring
    have hbot_sw : ∀ (a b : ℕ) (x : R3),
        botFaceHelmProp L k b a (swap12LIE x) = botFaceHelmProp L k a b x := fun a b x => by
      unfold botFaceHelmProp wgPropFreq
      rw [dfc_wgTransFreq_comm, swap12LIE_apply, swap12LIE_apply, swap12LIE_apply]
      have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
      have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
      have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
      rw [h0, h1, h2]; ring
    have hgrad_sw : ∀ (a b : ℕ) (j : Fin 3) (x : R3),
        gradR3 (topFaceHelmProp L k b a) (swap12LIE x) (Equiv.swap (1 : Fin 3) 2 j) =
          gradR3 (topFaceHelmProp L k a b) x j := fun a b j x => by
      have hcomp : (topFaceHelmProp L k b a) ∘ swap12LIE = topFaceHelmProp L k a b :=
        funext (htop_sw a b)
      have hg : ∀ (f : R3 → ℝ) (i : Fin 3) (y : R3), gradR3 f y i = dirDerivR b3 i f y :=
        fun f i y => by unfold gradR3 gradVec dirDerivR; simp [b3, EuclideanSpace.basisFun_apply]
      rw [hg, hg, ← dirDerivR_comp_swap12 ((contDiff_topFaceHelmProp L k b a).of_le (by norm_num)),
        hcomp]
    have hint_eq : (∫ x in boxSetND b3 L, h x *
          ((V₀ ∘ swap12LIE) x * (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0) +
           (V₂ ∘ swap12LIE) x * (g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1) +
           (V₁ ∘ swap12LIE) x * (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2) +
           (Q_r ∘ swap12LIE) x * (g₁ x * g₂ x))) =
        ∫ x in boxSetND b3 L, botFaceHelmProp L k b₃ a₃ x *
          (V₀ x * (topFaceHelmProp L k b₂ a₂ x * gradR3 (topFaceHelmProp L k b₁ a₁) x 0 +
                   topFaceHelmProp L k b₁ a₁ x * gradR3 (topFaceHelmProp L k b₂ a₂) x 0) +
           V₁ x * (topFaceHelmProp L k b₂ a₂ x * gradR3 (topFaceHelmProp L k b₁ a₁) x 1 +
                   topFaceHelmProp L k b₁ a₁ x * gradR3 (topFaceHelmProp L k b₂ a₂) x 1) +
           V₂ x * (topFaceHelmProp L k b₂ a₂ x * gradR3 (topFaceHelmProp L k b₁ a₁) x 2 +
                   topFaceHelmProp L k b₁ a₁ x * gradR3 (topFaceHelmProp L k b₂ a₂) x 2) +
           Q_r x * (topFaceHelmProp L k b₁ a₁ x * topFaceHelmProp L k b₂ a₂ x)) := by
      conv_rhs => rw [← integral_boxSetND_swap12 L]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hg10 := hgrad_sw a₁ b₁ 0 x; have hg20 := hgrad_sw a₂ b₂ 0 x
      have hg11 := hgrad_sw a₁ b₁ 1 x; have hg21 := hgrad_sw a₂ b₂ 1 x
      have hg12 := hgrad_sw a₁ b₁ 2 x; have hg22 := hgrad_sw a₂ b₂ 2 x
      have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
      have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
      have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
      rw [h0] at hg10 hg20; rw [h1] at hg11 hg21; rw [h2] at hg12 hg22
      dsimp only [Function.comp_apply, g₁, g₂, h]
      rw [htop_sw a₁ b₁ x, htop_sw a₂ b₂ x, hbot_sw a₃ b₃ x, hg10, hg20, hg11, hg21, hg12, hg22]
      ring
    rw [hint_eq]; exact hb
  let n_sw : Fin 3 → ℕ := ![n 0, n 2, n 1]
  have hn_sw : ∀ j : Fin 3, n_sw j < M := fun j => by
    fin_cases j
    · exact hn 0
    · exact hn 2
    · exact hn 1
  have ⟨_, hV1_sw⟩ := convProp_V0_V2_mixBasisCoeff_bound hL hMV hMdV hMQ hE hRk
    (hV0_cd.comp hsw_cd) (hV2_c.comp swap12LIE.continuous)
    (hV1_cd.comp hsw_cd) (hQr_c.comp swap12LIE.continuous)
    (fun x hx => hV0_b _ (swap12LIE_mem_closedBox3 hx))
    (fun x hx => hV2_b _ (swap12LIE_mem_closedBox3 hx))
    (fun x hx => hV1_b _ (swap12LIE_mem_closedBox3 hx))
    (fun x hx => hQr_b _ (swap12LIE_mem_closedBox3 hx))
    (fun j x hx => by
      rw [dirDerivR_comp_swap12 hV0_cd]; exact hdV0_b _ _ (swap12LIE_mem_closedBox3 hx))
    (fun j x hx => by
      rw [dirDerivR_comp_swap12 hV1_cd]; exact hdV1_b _ _ (swap12LIE_mem_closedBox3 hx))
    hbil_sw hM_le hn_sw
  have hcoeff_eq : mixBasisCoeff L ![false, false, true] (V₁ ∘ swap12LIE) n_sw =
      mixBasisCoeff L ![false, true, false] V₁ n := by
    unfold mixBasisCoeff mixBasis3D
    rw [← integral_boxSetND_swap12 L]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [Fin.prod_univ_three, Fin.prod_univ_three]
    dsimp only [Function.comp_apply, n_sw]
    have hss : swap12LIE (swap12LIE x) = x := by ext j; simp [swap12LIE_apply]
    rw [hss, swap12LIE_apply, swap12LIE_apply, swap12LIE_apply]
    have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
    have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
    rw [h0, h1, h2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [← hcoeff_eq]; exact hV1_sw


/-! ### Section 4: Headline Theorem 1 — Unweighted Gauge-Free Disjoint-Face Propagating Increasing
Stability (`O((1 + k)⁷ δ^{1/3} + k^{-1/5})`) -/

/-- **Headline Theorem 1 (Track I Rung 3, Propagating Increasing Stability — 100% Unweighted,
100% Gauge-Free on Disjoint Opposite Faces `F_+ × F_-`):**
For the 3D polynomial nonlinear convection-reaction Helmholtz equation
`−Δu − k² u + ∑_{j=1}^N (u^j ⟨A_j(x), ∇u⟩ + q_{j+1}(x) u^{j+1}) = 0` on `Q_L`,
disjoint opposite-face (`F_+ × F_-`) weak-`H¹` DtN measurements within `δ ∈ (0, 1]` at any
spectral-gap wavenumber `k ≥ π / L` yield **unweighted, gauge-free** (breaking pure-gradient gauge
`A₁ = ∇φ`) increasing stability in `H⁻¹(Q_L)` for **every** vector component `d : Fin 3` of
`A₁ - B₁`:
$$\Bigl|\int_{Q_L} (A_1(x)_d - B_1(x)_d)\,\varphi(x)\,dx\Bigr|
  \le \Bigl(C_1 (1 + k)^7 \delta^{1/3} + C_2 k^{-1/5}\Bigr)\|\varphi\|_{H^1(Q_L)},$$
with explicit positive constants `C₁, C₂` independent of `k, δ, A, B, q, p, φ, d`, requiring only
`ContDiff ℝ 1` on `A₁, B₁` and `Continuous` (zero `C¹`) on `q_{j+1}, p_{j+1}`! -/
theorem disjointFace_nonlinear_convection_helmholtz_propagating_increasing_stability_3D
    {L M_A M_d M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMd : 0 ≤ M_d) (hMq : 0 ≤ M_q)
    {N : ℕ} (hN1 : 1 ≤ N) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {k δ : ℝ} (hk : IsHelmholtzSpectralGap L k) (hk_lo : Real.pi / L ≤ k)
        (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
        {A B : ℕ → R3 → R3}
        (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
        (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
        (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B j))
        (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A)
        (hA1_cd : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => A 1 x d))
        (hB1_cd : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => B 1 x d))
        (hdA1 : ∀ d j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (fun y => A 1 y d) x| ≤ M_d)
        (hdB1 : ∀ d j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (fun y => B 1 y d) x| ≤ M_d)
        {q p : ℕ → R3 → ℝ}
        (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
        (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
        (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
        (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
        (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
          (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
          (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
          |weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num))) -
            weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num)))| ≤
          δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
        (d : Fin 3) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ),
        |∫ x in boxSetND b3 L, (A 1 x d - B 1 x d) * φ x| ≤
          (C₁ * (1 + k) ^ 7 * δ ^ ((1 : ℝ) / 3) + C₂ * k ^ (-(1 : ℝ) / 5)) *
            ‖embH1 L hL φ hφ‖ := by
  set C_lin : ℝ := dfConvPropLinConst L M_A M_q N
  have hClin_nn : 0 ≤ C_lin := dfConvPropLinConst_nonneg hL hMA hMq N
  set K_fac : ℝ := 120 * (16 * Real.sqrt 2 * L * Real.sqrt L)
  have hKfac_pos : 0 < K_fac := by dsimp only [K_fac]; positivity
  set K_err : ℝ := (125 / Real.pi) * (2 * (2 * M_A) + L * (2 * M_d)) +
    (800 * Real.pi + 93) * (2 * M_A) + (8 * L / Real.pi) * (4 * M_q)
  have hKerr_nn : 0 ≤ K_err := by dsimp only [K_err]; positivity
  set C₁ : ℝ := K_fac * C_lin * (L / Real.pi) + 1
  set C₂ : ℝ := (K_fac * K_err + (2 * L / Real.pi) * (2 * M_A) * Real.sqrt (L ^ 3)) *
      (Real.pi / L) ^ ((1 : ℝ) / 5) +
    (2 * M_A) * Real.sqrt (L ^ 3) * (200000 * Real.pi / L) ^ ((1 : ℝ) / 5) + 1
  refine ⟨C₁, C₂, by dsimp only [C₁]; positivity, by dsimp only [C₂]; positivity, ?_⟩
  intro k δ hk hk_lo hδ_pos hδ_le1 A B hA_c hA_b hB_c hB_b hA1_cd hB1_cd hdA1 hdB1
    q p hq_c hq_b hp_c hp_b hDtN d φ hφ hφ_bdry
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hk_lo
  have h1k : (1 : ℝ) ≤ 1 + k := by linarith only [hk_pos]
  have hδ13_nn : 0 ≤ δ ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hδ_pos.le _
  set V : Fin 3 → R3 → ℝ := fun j x => A 1 x j - B 1 x j
  set Q_r : R3 → ℝ := fun x => 2 * (q 2 x - p 2 x)
  have hV_cd : ∀ j : Fin 3, ContDiff ℝ 1 (V j) := fun j => (hA1_cd j).sub (hB1_cd j)
  have hQr_c : Continuous Q_r :=
    continuous_const.mul ((hq_c 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩)).sub
      (hp_c 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩)))
  have hV_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |V j x| ≤ 2 * M_A := fun j x hx => by
    dsimp only [V]
    have hAj : |A 1 x j| ≤ M_A :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (A 1 x) j).trans
        (hA_b 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩) x hx)
    have hBj : |B 1 x j| ≤ M_A :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (B 1 x) j).trans
        (hB_b 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩) x hx)
    exact (abs_sub _ _).trans (by linarith only [hAj, hBj])
  have hdV_b : ∀ j i : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 i (V j) x| ≤ 2 * M_d :=
    fun j i x hx => by
      have hd : dirDerivR b3 i (V j) x =
          dirDerivR b3 i (fun y => A 1 y j) x - dirDerivR b3 i (fun y => B 1 y j) x := by
        unfold dirDerivR; dsimp only [V]
        rw [fderiv_fun_sub ((hA1_cd j).differentiable (by norm_num) x)
          ((hB1_cd j).differentiable (by norm_num) x), sub_apply]
      rw [hd]
      exact (abs_sub _ _).trans ((add_le_add (hdA1 j i x hx) (hdB1 j i x hx)).trans_eq (by ring))
  have hQr_b : ∀ x ∈ closedBox3 L, |Q_r x| ≤ 4 * M_q := fun x hx => by
    dsimp only [Q_r]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := hq_b 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩) x hx
    have h2 := hp_b 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩) x hx
    have hsub := (abs_sub _ _).trans (add_le_add h1 h2)
    linarith only [hsub]
  set R_k : ℝ := k * L / Real.pi
  by_cases hRk : (200000 : ℝ) ≤ R_k
  · -- Large-wavenumber regime `R_k ≥ 200000`
    have ⟨hsq_ge, _, _, _⟩ := dfh_Rk_basic_bounds hRk
    have hRk_pos : 0 < R_k := by linarith only [hRk]
    have hRk_ge1 : (1 : ℝ) ≤ R_k := by linarith only [hRk]
    have hsq_pos : 0 < Real.sqrt R_k := by linarith only [hsq_ge]
    set E_lin : ℝ := C_lin * (1 + k) ^ 7 * δ ^ ((1 : ℝ) / 3)
    have hElin_nn : 0 ≤ E_lin := by dsimp only [E_lin]; positivity
    have hbil : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ),
        wgTransFreq L a₁ b₁ ^ 2 ≤ k ^ 2 → wgTransFreq L a₂ b₂ ^ 2 ≤ k ^ 2 →
        wgTransFreq L a₃ b₃ ^ 2 ≤ k ^ 2 →
        let g₁ := topFaceHelmProp L k a₁ b₁
        let g₂ := topFaceHelmProp L k a₂ b₂
        let h := botFaceHelmProp L k a₃ b₃
        |∫ x in boxSetND b3 L, h x *
          (V 0 x * (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0) +
           V 1 x * (g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1) +
           V 2 x * (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2) +
           Q_r x * (g₁ x * g₂ x))| ≤ E_lin := by
      intro a₁ b₁ a₂ b₂ a₃ b₃ hp1 hp2 hp3 g₁ g₂ h
      have hbd := dfConvHelm_bilinear_prop_bound hL hk hMA hMq hδ_pos hδ_le1 hN1
        hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b hDtN hp1 hp2 hp3
      have hpt : ∀ x : R3, h x *
          (V 0 x * (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0) +
           V 1 x * (g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1) +
           V 2 x * (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2) +
           Q_r x * (g₁ x * g₂ x)) =
          h x * ((g₂ x * ⟪A 1 x - B 1 x, gradR3 g₁ x⟫_ℝ +
            g₁ x * ⟪A 1 x - B 1 x, gradR3 g₂ x⟫_ℝ) +
            2 * (q 2 x - p 2 x) * (g₁ x * g₂ x)) := fun x => by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp only [star_trivial, PiLp.sub_apply]
        dsimp only [V, Q_r]; ring
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
      exact hbd
    set M_cut : ℕ := Nat.floor (R_k ^ ((1 : ℝ) / 5))
    have hRk15_ge : (10 : ℝ) ≤ R_k ^ ((1 : ℝ) / 5) := by
      have h10 : (10 : ℝ) ^ (5 : ℕ) ≤ R_k := by norm_num; linarith only [hRk]
      have h1 := Real.rpow_le_rpow (by positivity) h10 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 5)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)] at h1
      norm_num at h1; exact h1
    have hM_le : (M_cut : ℝ) ≤ R_k ^ ((1 : ℝ) / 5) := Nat.floor_le (by positivity)
    have hM_lo : (1 / 2 : ℝ) * R_k ^ ((1 : ℝ) / 5) ≤ (M_cut : ℝ) := by
      have := Nat.lt_floor_add_one (R_k ^ ((1 : ℝ) / 5))
      linarith only [this, hRk15_ge]
    have hM_pos : 1 ≤ M_cut := by
      have : (1 : ℝ) ≤ (M_cut : ℝ) := by linarith only [hM_lo, hRk15_ge]
      exact_mod_cast this
    set E_low : ℝ := K_fac * (E_lin / k + K_err / Real.sqrt R_k)
    have hElow_nn : 0 ≤ E_low := by dsimp only [E_low]; positivity
    -- Choose the matching mixed basis parity for component `d : Fin 3`
    let useCos_d : Fin 3 → Bool := match d with
      | 0 => ![false, false, false]
      | 1 => ![false, true, false]
      | 2 => ![false, false, true]
    have hlow : ∀ n : Fin 3 → ℕ, (∀ j : Fin 3, n j < M_cut) →
        |mixBasisCoeff L useCos_d (V d) n| ≤ E_low := fun n hn => by
      fin_cases d
      · have h0 := (convProp_V0_V2_mixBasisCoeff_bound hL (by positivity) (by positivity)
          (by positivity) hElin_nn hRk (hV_cd 0) (hV_cd 1).continuous (hV_cd 2) hQr_c
          (hV_b 0) (hV_b 1) (hV_b 2) hQr_b (hdV_b 0) (hdV_b 2) hbil hM_le hn).1
        exact h0.trans_eq (by dsimp only [E_low, K_fac, K_err]; ring)
      · have h1 := convProp_V1_mixBasisCoeff_bound hL (by positivity) (by positivity)
          (by positivity) hElin_nn hRk (hV_cd 0) (hV_cd 1) (hV_cd 2).continuous hQr_c
          (hV_b 0) (hV_b 1) (hV_b 2) hQr_b (hdV_b 0) (hdV_b 1) hbil hM_le hn
        exact h1.trans_eq (by dsimp only [E_low, K_fac, K_err]; ring)
      · have h2 := (convProp_V0_V2_mixBasisCoeff_bound hL (by positivity) (by positivity)
          (by positivity) hElin_nn hRk (hV_cd 0) (hV_cd 1).continuous (hV_cd 2) hQr_c
          (hV_b 0) (hV_b 1) (hV_b 2) hQr_b (hdV_b 0) (hdV_b 2) hbil hM_le hn).2
        exact h2.trans_eq (by dsimp only [E_low, K_fac, K_err]; ring)
    have hbox := abs_boxIntegral_le_of_mixBasisCoeff_bound hL (by positivity) hElow_nn useCos_d
      (hV_cd d).continuous (hV_b d) M_cut hM_pos hlow hφ hφ_bdry
    refine hbox.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    -- Bound `E_low * √(M_cut³) + (L / (π M_cut)) * (2 M_A) * √(L³)`
    have hsqrtM3 : Real.sqrt ((M_cut : ℝ) ^ 3) ≤ R_k ^ ((3 : ℝ) / 10) := by
      have h1 : (M_cut : ℝ) ^ 3 ≤ (R_k ^ ((1 : ℝ) / 5)) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le 3
      rw [← Real.rpow_natCast (R_k ^ ((1 : ℝ) / 5)), ← Real.rpow_mul hRk_pos.le] at h1
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hRk_pos.le] at h2
      norm_num at h2; rwa [← Real.sqrt_eq_rpow] at h2
    have hRk310_div_k : R_k ^ ((3 : ℝ) / 10) / k ≤ L / Real.pi := by
      have hk_eq : k = (Real.pi / L) * R_k := by
        dsimp only [R_k]; field_simp [hL.ne', Real.pi_ne_zero]
      rw [hk_eq, div_le_iff₀ (by positivity)]
      have h1 : R_k ^ ((3 : ℝ) / 10) ≤ R_k ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hRk_ge1 (by norm_num)
      rw [Real.rpow_one] at h1
      calc R_k ^ ((3 : ℝ) / 10) ≤ R_k := h1
        _ = (L / Real.pi) * ((Real.pi / L) * R_k) := by field_simp [hL.ne', Real.pi_ne_zero]
    have hRk_inv15 : R_k ^ (-(1 : ℝ) / 5) = (Real.pi / L) ^ ((1 : ℝ) / 5) * k ^ (-(1 : ℝ) / 5) := by
      dsimp only [R_k]
      rw [show k * L / Real.pi = (L / Real.pi) * k by ring,
        Real.mul_rpow (by positivity) hk_pos.le,
        show (-(1 : ℝ) / 5 : ℝ) = -((1 : ℝ) / 5) by ring,
        Real.rpow_neg (by positivity : 0 ≤ L / Real.pi),
        ← Real.inv_rpow (by positivity : 0 ≤ L / Real.pi), inv_div]
    have hRk310_div_sq : R_k ^ ((3 : ℝ) / 10) / Real.sqrt R_k = R_k ^ (-(1 : ℝ) / 5) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hRk_pos]; norm_num
    have hterm1 : K_fac * (E_lin / k) * Real.sqrt ((M_cut : ℝ) ^ 3) ≤
        C₁ * (1 + k) ^ 7 * δ ^ ((1 : ℝ) / 3) := by
      have h1 := mul_le_mul_of_nonneg_left hsqrtM3 (by positivity : 0 ≤ K_fac * (E_lin / k))
      have h2 := mul_le_mul_of_nonneg_left hRk310_div_k (by positivity : 0 ≤ K_fac * E_lin)
      have h3 : K_fac * E_lin * (L / Real.pi) ≤ C₁ * (1 + k) ^ 7 * δ ^ ((1 : ℝ) / 3) := by
        have hpos_t : 0 ≤ (1 + k) ^ 7 * δ ^ ((1 : ℝ) / 3) := by positivity
        dsimp only [C₁, E_lin]; nlinarith only [hpos_t]
      calc K_fac * (E_lin / k) * Real.sqrt ((M_cut : ℝ) ^ 3)
          ≤ K_fac * (E_lin / k) * R_k ^ ((3 : ℝ) / 10) := h1
        _ = K_fac * E_lin * (R_k ^ ((3 : ℝ) / 10) / k) := by ring
        _ ≤ K_fac * E_lin * (L / Real.pi) := h2
        _ ≤ _ := h3
    have hterm2 : K_fac * (K_err / Real.sqrt R_k) * Real.sqrt ((M_cut : ℝ) ^ 3) ≤
        (K_fac * K_err) * (Real.pi / L) ^ ((1 : ℝ) / 5) * k ^ (-(1 : ℝ) / 5) := by
      have h1 := mul_le_mul_of_nonneg_left hsqrtM3
        (by positivity : 0 ≤ K_fac * (K_err / Real.sqrt R_k))
      calc K_fac * (K_err / Real.sqrt R_k) * Real.sqrt ((M_cut : ℝ) ^ 3)
          ≤ K_fac * (K_err / Real.sqrt R_k) * R_k ^ ((3 : ℝ) / 10) := h1
        _ = (K_fac * K_err) * (R_k ^ ((3 : ℝ) / 10) / Real.sqrt R_k) := by ring
        _ = (K_fac * K_err) * R_k ^ (-(1 : ℝ) / 5) := by rw [hRk310_div_sq]
        _ = _ := by rw [hRk_inv15]; ring
    have hterm3 : L / (Real.pi * (M_cut : ℝ)) * (2 * M_A) * Real.sqrt (L ^ 3) ≤
        ((2 * L / Real.pi) * (2 * M_A) * Real.sqrt (L ^ 3)) *
          (Real.pi / L) ^ ((1 : ℝ) / 5) * k ^ (-(1 : ℝ) / 5) := by
      have hM_inv : 1 / (M_cut : ℝ) ≤ 2 * R_k ^ (-(1 : ℝ) / 5) := by
        have hpos_m : 0 < (1 / 2 : ℝ) * R_k ^ ((1 : ℝ) / 5) := by positivity
        have h1 := one_div_le_one_div_of_le hpos_m hM_lo
        rw [show 1 / ((1 / 2 : ℝ) * R_k ^ ((1 : ℝ) / 5)) = 2 * (R_k ^ ((1 : ℝ) / 5))⁻¹ by ring,
          ← Real.rpow_neg hRk_pos.le, show -((1 : ℝ) / 5) = -(1 : ℝ) / 5 by ring] at h1
        exact h1
      calc L / (Real.pi * (M_cut : ℝ)) * (2 * M_A) * Real.sqrt (L ^ 3)
          = (L / Real.pi * (2 * M_A) * Real.sqrt (L ^ 3)) * (1 / (M_cut : ℝ)) := by
            field_simp [Real.pi_ne_zero]
        _ ≤ (L / Real.pi * (2 * M_A) * Real.sqrt (L ^ 3)) * (2 * R_k ^ (-(1 : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_left hM_inv (by positivity)
        _ = _ := by rw [hRk_inv15]; ring
    have htail_le : (K_fac * K_err + (2 * L / Real.pi) * (2 * M_A) * Real.sqrt (L ^ 3)) *
        (Real.pi / L) ^ ((1 : ℝ) / 5) * k ^ (-(1 : ℝ) / 5) ≤ C₂ * k ^ (-(1 : ℝ) / 5) := by
      have hk_nn : 0 ≤ k ^ (-(1 : ℝ) / 5) := Real.rpow_nonneg hk_pos.le _
      have hC_ge : (K_fac * K_err + (2 * L / Real.pi) * (2 * M_A) * Real.sqrt (L ^ 3)) *
          (Real.pi / L) ^ ((1 : ℝ) / 5) ≤ C₂ := by
        dsimp only [C₂]
        have : 0 ≤ (2 * M_A) * Real.sqrt (L ^ 3) * (200000 * Real.pi / L) ^ ((1 : ℝ) / 5) + 1 := by
          positivity
        linarith only [this]
      exact mul_le_mul_of_nonneg_right hC_ge hk_nn
    have hsplit_low : E_low * Real.sqrt ((M_cut : ℝ) ^ 3) =
        K_fac * (E_lin / k) * Real.sqrt ((M_cut : ℝ) ^ 3) +
        K_fac * (K_err / Real.sqrt R_k) * Real.sqrt ((M_cut : ℝ) ^ 3) := by
      dsimp only [E_low]; ring
    linarith only [hsplit_low, hterm1, hterm2, hterm3, htail_le]
  · -- Low-frequency regime `π / L ≤ k < 200000 π / L`
    push Not at hRk
    have hk_lt : k < 200000 * Real.pi / L := by
      dsimp only [R_k] at hRk
      rw [lt_div_iff₀ hL]
      have := (div_lt_iff₀ Real.pi_pos).mp hRk
      linarith only [this]
    have htriv := abs_boxIntegral_le_L2_embH1 hL (by positivity : 0 ≤ 2 * M_A)
      (hV_cd d).continuous (hV_b d) hφ hφ_bdry
    refine htriv.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h1 : (1 : ℝ) ≤ (200000 * Real.pi / L) ^ ((1 : ℝ) / 5) * k ^ (-(1 : ℝ) / 5) := by
      rw [show (-(1 : ℝ) / 5 : ℝ) = -((1 : ℝ) / 5) by ring, Real.rpow_neg hk_pos.le,
        ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hk_pos _)]
      exact Real.rpow_le_rpow hk_pos.le hk_lt.le (by norm_num)
    have hterm_C1 : 0 ≤ C₁ * (1 + k) ^ 7 * δ ^ ((1 : ℝ) / 3) := by
      dsimp only [C₁]; positivity
    have hterm_C2 : (2 * M_A) * Real.sqrt (L ^ 3) ≤ C₂ * k ^ (-(1 : ℝ) / 5) := by
      have hprod := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 * M_A) * Real.sqrt (L ^ 3))
      have hk_nn : 0 ≤ k ^ (-(1 : ℝ) / 5) := Real.rpow_nonneg hk_pos.le _
      have hC_ge : (2 * M_A) * Real.sqrt (L ^ 3) * (200000 * Real.pi / L) ^ ((1 : ℝ) / 5) ≤ C₂ := by
        dsimp only [C₂]
        have : 0 ≤ (K_fac * K_err + (2 * L / Real.pi) * (2 * M_A) * Real.sqrt (L ^ 3)) *
            (Real.pi / L) ^ ((1 : ℝ) / 5) + 1 := by positivity
        linarith only [this]
      calc (2 * M_A) * Real.sqrt (L ^ 3)
          = (2 * M_A) * Real.sqrt (L ^ 3) * 1 := (mul_one _).symm
        _ ≤ (2 * M_A) * Real.sqrt (L ^ 3) *
              ((200000 * Real.pi / L) ^ ((1 : ℝ) / 5) * k ^ (-(1 : ℝ) / 5)) := hprod
        _ = ((2 * M_A) * Real.sqrt (L ^ 3) * (200000 * Real.pi / L) ^ ((1 : ℝ) / 5)) *
              k ^ (-(1 : ℝ) / 5) := by ring
        _ ≤ C₂ * k ^ (-(1 : ℝ) / 5) := mul_le_mul_of_nonneg_right hC_ge hk_nn
    linarith only [hterm_C1, hterm_C2]

end DisjointFaceNonlinearConvectionHelmholtzIncreasingStability3D
end MathlibExt.Analysis.Scattering

