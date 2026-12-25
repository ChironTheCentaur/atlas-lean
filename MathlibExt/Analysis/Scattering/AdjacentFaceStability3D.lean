/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D

/-!
# Adjacent-face Calderón: logarithmic stability across an unknown affine layer (PS-ADJ)

Quantitative version of `AdjacentFaceKernelBound3D.adjacent_face_calderon_unique`. Inputs on a
half-disc of the face `x₁ = L/2`, outputs on a half-disc of the adjacent face `x₀ = L/2`, both at
the edge point `(L/2, L/2, z)` (they may be disjoint); `√γ` affine with unknown coefficients near
the boundary, arbitrary core. Data that agree up to `ε` give
`|γ₁ x - γ₂ x| ≤ K (log (1/ε))^{-(2/5)·2α/(2α+3)}` on the closed box, the exponent of rung 8.

Route (paper proof `PS-ADJ/PAPER_PROOF_STABILITY.md`):
* `abs_quadratic_one_le`: a quadratic sampled at `τ, 2τ, 3τ` (Lagrange).
* `abs_coeff_sub_le_of_product_close`: products `s₁s₁ − s₂s₂` small on the two discs ⇒ the affine
  coefficients are close (quantitative S5).
* `exists_pairing_edge_formula_unif`, `exists_edgeF_product_bound_noisy`: step A with the constant
  uniform over the class, and with noisy data.
* scaled approximate identity near the edge (uniform Lipschitz bound of the scaled kernel) and the
  Hölder bound `|s₁s₁ − s₂s₂| ≤ K ε^{1/24}` on the two discs.
* `adjacent_face_calderon_log_stability`: rung 7 (`full_data_of_patches`) on two small balls, then
  rung 8 (`affine_layer_log_stability_3D`) with the whole boundary.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.AdjacentFaceStability3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff RealInnerProductSpace
open _root_.InnerProductSpace Laplacian
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceShellDtN3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceFrontStart3D
open MathlibExt.Analysis.Scattering.SlabFaceAssembly3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceWeylBall3D hiding contDiff_one_of_top
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.SlabFacePairing3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
open MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D
open MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D
open MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D
open MathlibExt.Analysis.PDE.WeylLemmaBall
open MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D hiding b3
open MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D
open MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D
open MathlibExt.Analysis.Scattering.AffineLayerFullData3D
open MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D
open MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D
open MathlibExt.Analysis.Scattering.AffineLayerLogStability3D
open MathlibExt.Analysis.Scattering.EdgePoissonIntegral3D
open MathlibExt.Analysis.Scattering.EdgeDipoleImages3D hiding R3
open MathlibExt.Analysis.Scattering.EdgeDtNKernel3D
open MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D
open MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D
open MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D
open MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D
open MathlibExt.Analysis.Scattering.CoreEnergyDuality3D
open MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D

/-! ## Two elementary quantitative lemmas -/

section Elementary

theorem abs_quadratic_one_le {c₀ c₁ c₂ E τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (h1 : |c₀ + c₁ * τ + c₂ * τ ^ 2| ≤ E) (h2 : |c₀ + c₁ * (2 * τ) + c₂ * (2 * τ) ^ 2| ≤ E)
    (h3 : |c₀ + c₁ * (3 * τ) + c₂ * (3 * τ) ^ 2| ≤ E) :
    |c₀ + c₁ + c₂| ≤ 17 * E / τ ^ 2 := by
  have hτ2 : 0 < τ ^ 2 := by positivity
  rw [le_div_iff₀ hτ2]
  have a0 : |c₀| ≤ 7 * E := by
    have e : c₀ = 3 * (c₀ + c₁ * τ + c₂ * τ ^ 2) - 3 * (c₀ + c₁ * (2 * τ) + c₂ * (2 * τ) ^ 2)
        + (c₀ + c₁ * (3 * τ) + c₂ * (3 * τ) ^ 2) := by ring
    rw [e]; rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
  have a1 : |c₁ * τ| ≤ 8 * E := by
    have e : c₁ * τ = (-5 * (c₀ + c₁ * τ + c₂ * τ ^ 2) + 8 * (c₀ + c₁ * (2 * τ) + c₂ * (2 * τ) ^ 2)
        - 3 * (c₀ + c₁ * (3 * τ) + c₂ * (3 * τ) ^ 2)) / 2 := by ring
    rw [e]; rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
  have a2 : |c₂ * τ ^ 2| ≤ 2 * E := by
    have e : c₂ * τ ^ 2 = ((c₀ + c₁ * τ + c₂ * τ ^ 2) - 2 * (c₀ + c₁ * (2 * τ) + c₂ * (2 * τ) ^ 2)
        + (c₀ + c₁ * (3 * τ) + c₂ * (3 * τ) ^ 2)) / 2 := by ring
    rw [e]; rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
  have t2 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le hτ1
  calc |c₀ + c₁ + c₂| * τ ^ 2 = |c₀ * τ ^ 2 + τ * (c₁ * τ) + c₂ * τ ^ 2| := by
        rw [← abs_of_pos hτ2, ← abs_mul, abs_of_pos hτ2]; ring_nf
    _ ≤ |c₀ * τ ^ 2| + |τ * (c₁ * τ)| + |c₂ * τ ^ 2| := abs_add_three _ _ _
    _ ≤ 7 * E + 8 * E + 2 * E := by
        gcongr
        · rw [abs_mul, abs_of_pos hτ2]; nlinarith [abs_nonneg c₀]
        · rw [abs_mul, abs_of_pos hτ]; nlinarith [abs_nonneg (c₁ * τ)]
    _ = 17 * E := by ring

theorem affineFn_xN (a : ℝ) (l : Fin 3 → ℝ) (L : ℝ) (y : ℝ × ℝ) :
    affineFn a l (xN L y) = a + l 0 * (L / 2) + l 1 * y.1 + l 2 * y.2 := by
  simp [affineFn, Fin.sum_univ_three]; ring

theorem affineFn_facePt (a : ℝ) (l : Fin 3 → ℝ) (L : ℝ) (w : ℝ × ℝ) :
    affineFn a l (facePt (L / 2) w) = a + l 0 * w.1 + l 1 * (L / 2) + l 2 * w.2 := by
  simp [affineFn, Fin.sum_univ_three]; ring

/-- The constant of `abs_coeff_sub_le_of_product_close` for the slopes. -/
noncomputable def s5SlopeConst (ρ m A : ℝ) : ℝ :=
  32 / (m * ρ) + 64 * A / (m ^ 2 * ρ) + (A + A * (A / m)) * ((9 / m + 18 * A / m ^ 2) / m)

/-- The constant of `abs_coeff_sub_le_of_product_close` for the constant terms. -/
noncomputable def s5Const (L ρ m A : ℝ) : ℝ :=
  9 / m + A * ((9 / m + 18 * A / m ^ 2) / m) + 3 * (L / 2) * s5SlopeConst ρ m A

set_option maxHeartbeats 1600000 in
/-- **S5, quantitative.** Two affine roots `sᵢ = affineFn aᵢ lᵢ` with values in `[m, A]` near the
edge point `(L/2, L/2, z)` on the two adjacent faces and slopes at most `A`: if the products
`s₁(x)s₁(w) − s₂(x)s₂(w)`, `x` on `{x₀ = L/2}`, `w` on `{x₁ = L/2}`, are at most `η` on the two
`ρ/8`-discs around `(L/2 − ρ/4, z)`, then the coefficients differ by at most a constant times `η`. -/
theorem abs_coeff_sub_le_of_product_close {L z ρ m A η : ℝ} (hρ : 0 < ρ) (hm : 0 < m)
    (hzL : |z| ≤ L / 2) {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ} (hl₂ : ∀ j, |l₂ j| ≤ A)
    (hbN : ∀ y : ℝ × ℝ, dist y (L / 2 - ρ / 4, z) ≤ ρ / 4 →
      (m ≤ affineFn a₁ l₁ (xN L y) ∧ affineFn a₁ l₁ (xN L y) ≤ A) ∧
      (m ≤ affineFn a₂ l₂ (xN L y) ∧ affineFn a₂ l₂ (xN L y) ≤ A))
    (hbD : ∀ w : ℝ × ℝ, dist w (L / 2 - ρ / 4, z) ≤ ρ / 4 →
      (m ≤ affineFn a₁ l₁ (facePt (L / 2) w) ∧ affineFn a₁ l₁ (facePt (L / 2) w) ≤ A) ∧
      (m ≤ affineFn a₂ l₂ (facePt (L / 2) w) ∧ affineFn a₂ l₂ (facePt (L / 2) w) ≤ A))
    (hP : ∀ y w : ℝ × ℝ, dist y (L / 2 - ρ / 4, z) < ρ / 8 → dist w (L / 2 - ρ / 4, z) < ρ / 8 →
      |affineFn a₁ l₁ (xN L y) * affineFn a₁ l₁ (facePt (L / 2) w) -
        affineFn a₂ l₂ (xN L y) * affineFn a₂ l₂ (facePt (L / 2) w)| ≤ η) :
    |a₁ - a₂| ≤ s5Const L ρ m A * η ∧ ∀ j, |l₁ j - l₂ j| ≤ s5SlopeConst ρ m A * η := by
  set y₀ : ℝ × ℝ := (L / 2 - ρ / 4, z) with hy₀
  set r := ρ / 16 with hr
  have hr0 : 0 < r := by positivity
  -- the five sample points
  set y₁ : ℝ × ℝ := (L / 2 - ρ / 4 + r, z)
  set y₂ : ℝ × ℝ := (L / 2 - ρ / 4, z + r)
  set e : ℝ × ℝ := (L / 2, z)
  have d0 : dist y₀ y₀ = 0 := dist_self _
  have d1 : dist y₁ y₀ = r := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [y₁, y₀]
    rw [show L / 2 - ρ / 4 + r - (L / 2 - ρ / 4) = r by ring, sub_self, abs_zero, abs_of_pos hr0]
    exact max_eq_left hr0.le
  have d2 : dist y₂ y₀ = r := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [y₂, y₀]
    rw [show z + r - z = r by ring, sub_self, abs_zero, abs_of_pos hr0]
    exact max_eq_right hr0.le
  have de : dist e y₀ = ρ / 4 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [e, y₀]
    rw [show L / 2 - (L / 2 - ρ / 4) = ρ / 4 by ring, sub_self, abs_zero,
      abs_of_pos (by positivity : (0 : ℝ) < ρ / 4)]
    exact max_eq_left (by positivity)
  have lt8 : r < ρ / 8 := by rw [hr]; linarith
  have le4 : r ≤ ρ / 4 := by rw [hr]; linarith
  have z8 : (0 : ℝ) < ρ / 8 := by positivity
  -- abbreviations
  set S₁ : ℝ × ℝ → ℝ := fun y => affineFn a₁ l₁ (xN L y)
  set S₂ : ℝ × ℝ → ℝ := fun y => affineFn a₂ l₂ (xN L y)
  set T₁ : ℝ × ℝ → ℝ := fun w => affineFn a₁ l₁ (facePt (L / 2) w)
  set T₂ : ℝ × ℝ → ℝ := fun w => affineFn a₂ l₂ (facePt (L / 2) w)
  have hSe : ∀ i : Fin 2, True := fun _ => trivial
  have eS₁ : S₁ e = T₁ e := by simp only [S₁, T₁, affineFn_xN, affineFn_facePt, e]
  have eS₂ : S₂ e = T₂ e := by simp only [S₂, T₂, affineFn_xN, affineFn_facePt, e]
  obtain ⟨⟨hT1q, hT1q'⟩, ⟨hT2q, hT2q'⟩⟩ := hbD y₀ (by rw [d0]; positivity)
  obtain ⟨⟨hS1p, hS1p'⟩, ⟨hS2p, hS2p'⟩⟩ := hbN y₀ (by rw [d0]; positivity)
  obtain ⟨⟨hS1e, -⟩, ⟨hS2e, hS2e'⟩⟩ := hbN e de.le
  have hA : m ≤ A := hS2p.trans hS2p'
  have hA0 : 0 < A := hm.trans_le hA
  have hT1 : 0 < T₁ y₀ := hm.trans_le hT1q
  have hT2 : 0 < T₂ y₀ := hm.trans_le hT2q
  set κ := T₂ y₀ / T₁ y₀ with hκ
  have hκ0 : 0 < κ := div_pos hT2 hT1
  have hκlo : m / A ≤ κ := div_le_div₀ hT2.le hT2q hT1 hT1q'
  have hη : 0 ≤ η := (abs_nonneg _).trans (hP y₀ y₀ (by rw [d0]; exact z8) (by rw [d0]; exact z8))
  -- (i) f = S₁ - κ S₂ is small on the output disc
  have hf : ∀ y, dist y y₀ < ρ / 8 → |S₁ y - κ * S₂ y| ≤ η / m := by
    intro y hy
    have h := hP y y₀ hy (by rw [d0]; exact z8)
    have e1 : S₁ y - κ * S₂ y = (S₁ y * T₁ y₀ - S₂ y * T₂ y₀) / T₁ y₀ := by
      rw [hκ]; field_simp
    rw [e1, abs_div, abs_of_pos hT1, div_le_div_iff₀ hT1 hm]
    calc _ ≤ η * m := mul_le_mul_of_nonneg_right h hm.le
      _ ≤ η * T₁ y₀ := mul_le_mul_of_nonneg_left hT1q hη
  -- (ii) g = T₁ - T₂/κ is small on the input disc
  have hg : ∀ w, dist w y₀ < ρ / 8 → |T₁ w - T₂ w / κ| ≤ 2 * A * η / m ^ 2 := by
    intro w hw
    have h1 := hP y₀ w (by rw [d0]; exact z8) hw
    have h2 := hP y₀ y₀ (by rw [d0]; exact z8) (by rw [d0]; exact z8)
    obtain ⟨⟨hT1w, hT1w'⟩, -⟩ := hbD w (hw.le.trans (by linarith))
    have key : S₂ y₀ * (T₁ w * T₂ y₀ - T₂ w * T₁ y₀) =
        T₁ y₀ * (S₁ y₀ * T₁ w - S₂ y₀ * T₂ w) - T₁ w * (S₁ y₀ * T₁ y₀ - S₂ y₀ * T₂ y₀) := by ring
    have hS2 : 0 < S₂ y₀ := hm.trans_le hS2p
    have b1 : |T₁ w * T₂ y₀ - T₂ w * T₁ y₀| ≤ 2 * A * η / m := by
      rw [le_div_iff₀ hm]
      have : |S₂ y₀ * (T₁ w * T₂ y₀ - T₂ w * T₁ y₀)| ≤ 2 * A * η := by
        rw [key]
        calc _ ≤ |T₁ y₀ * (S₁ y₀ * T₁ w - S₂ y₀ * T₂ w)| + |T₁ w * (S₁ y₀ * T₁ y₀ - S₂ y₀ * T₂ y₀)| :=
              abs_sub _ _
          _ ≤ A * η + A * η := by
              rw [abs_mul, abs_mul, abs_of_pos hT1, abs_of_pos (hm.trans_le hT1w)]
              gcongr
          _ = 2 * A * η := by ring
      rw [abs_mul, abs_of_pos hS2] at this
      calc |T₁ w * T₂ y₀ - T₂ w * T₁ y₀| * m ≤ |T₁ w * T₂ y₀ - T₂ w * T₁ y₀| * S₂ y₀ :=
            mul_le_mul_of_nonneg_left hS2p (abs_nonneg _)
        _ ≤ 2 * A * η := by linarith
    have e1 : T₁ w - T₂ w / κ = (T₁ w * T₂ y₀ - T₂ w * T₁ y₀) / T₂ y₀ := by
      rw [hκ]; field_simp
    rw [e1, abs_div, abs_of_pos hT2, div_le_iff₀ hT2]
    calc _ ≤ 2 * A * η / m := b1
      _ = 2 * A * η / m ^ 2 * m := by field_simp
      _ ≤ 2 * A * η / m ^ 2 * T₂ y₀ := mul_le_mul_of_nonneg_left hT2q (by positivity)
  -- slopes of f and g, values at the edge
  have fS : ∀ y : ℝ × ℝ, S₁ y - κ * S₂ y = (a₁ + l₁ 0 * (L / 2) - κ * (a₂ + l₂ 0 * (L / 2))) +
      (l₁ 1 - κ * l₂ 1) * y.1 + (l₁ 2 - κ * l₂ 2) * y.2 := fun y => by
    simp only [S₁, S₂, affineFn_xN]; ring
  have gT : ∀ w : ℝ × ℝ, T₁ w - T₂ w / κ = (a₁ + l₁ 1 * (L / 2) - (a₂ + l₂ 1 * (L / 2)) / κ) +
      (l₁ 0 - l₂ 0 / κ) * w.1 + (l₁ 2 - l₂ 2 / κ) * w.2 := fun w => by
    simp only [T₁, T₂, affineFn_facePt]; ring
  have f0 := hf y₀ (by rw [d0]; exact z8)
  have f1 := hf y₁ (by rw [d1]; exact lt8)
  have f2 := hf y₂ (by rw [d2]; exact lt8)
  have g0 := hg y₀ (by rw [d0]; exact z8)
  have g1 := hg y₁ (by rw [d1]; exact lt8)
  have g2 := hg y₂ (by rw [d2]; exact lt8)
  rw [fS] at f0 f1 f2
  rw [gT] at g0 g1 g2
  simp only [y₀, y₁, y₂] at f0 f1 f2 g0 g1 g2
  set F1 := l₁ 1 - κ * l₂ 1
  set F2 := l₁ 2 - κ * l₂ 2
  set G1 := l₁ 0 - l₂ 0 / κ
  set G2 := l₁ 2 - l₂ 2 / κ
  have sl : ∀ {u v B c : ℝ}, |u| ≤ B → |u + c * r| ≤ B → |c| ≤ 2 * B / r := by
    intro u v B c h1 h2
    rw [le_div_iff₀ hr0]
    have : c * r = (u + c * r) - u := by ring
    calc |c| * r = |c * r| := by rw [abs_mul, abs_of_pos hr0]
      _ = |(u + c * r) - u| := by rw [← this]
      _ ≤ 2 * B := (abs_sub _ _).trans (by linarith)
  have hF1 : |F1| ≤ 2 * (η / m) / r := sl (v := 0) f0 (by convert f1 using 2; ring)
  have hF2 : |F2| ≤ 2 * (η / m) / r := sl (v := 0) f0 (by convert f2 using 2; ring)
  have hG1 : |G1| ≤ 2 * (2 * A * η / m ^ 2) / r := sl (v := 0) g0 (by convert g1 using 2; ring)
  have hG2 : |G2| ≤ 2 * (2 * A * η / m ^ 2) / r := sl (v := 0) g0 (by convert g2 using 2; ring)
  have hr' : r = ρ / 16 := hr
  -- values at the edge point
  have fe : |S₁ e - κ * S₂ e| ≤ 9 * η / m := by
    rw [fS]
    have : (a₁ + l₁ 0 * (L / 2) - κ * (a₂ + l₂ 0 * (L / 2))) + F1 * e.1 + F2 * e.2 =
        ((a₁ + l₁ 0 * (L / 2) - κ * (a₂ + l₂ 0 * (L / 2))) + F1 * (L / 2 - ρ / 4) + F2 * z) +
          F1 * (4 * r) := by simp only [e]; rw [hr']; ring
    rw [this]
    have h4 : |F1 * (4 * r)| ≤ 8 * (η / m) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * r)]
      calc |F1| * (4 * r) ≤ 2 * (η / m) / r * (4 * r) := by gcongr
        _ = 8 * (η / m) := by field_simp; ring
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ η / m + 8 * (η / m) := add_le_add f0 h4
      _ = 9 * η / m := by ring
  have ge : |T₁ e - T₂ e / κ| ≤ 18 * A * η / m ^ 2 := by
    rw [gT]
    have : (a₁ + l₁ 1 * (L / 2) - (a₂ + l₂ 1 * (L / 2)) / κ) + G1 * e.1 + G2 * e.2 =
        ((a₁ + l₁ 1 * (L / 2) - (a₂ + l₂ 1 * (L / 2)) / κ) + G1 * (L / 2 - ρ / 4) + G2 * z) +
          G1 * (4 * r) := by simp only [e]; rw [hr']; ring
    rw [this]
    have h4 : |G1 * (4 * r)| ≤ 8 * (2 * A * η / m ^ 2) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * r)]
      calc |G1| * (4 * r) ≤ 2 * (2 * A * η / m ^ 2) / r * (4 * r) := by gcongr
        _ = 8 * (2 * A * η / m ^ 2) := by field_simp; ring
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ 2 * A * η / m ^ 2 + 8 * (2 * A * η / m ^ 2) := add_le_add g0 h4
      _ = 18 * A * η / m ^ 2 := by ring
  -- the ratio is close to one
  set D₀ := (9 / m + 18 * A / m ^ 2) / m with hD₀
  have hT2e : m ≤ T₂ e := by rw [← eS₂]; exact hS2e
  have hk : |κ - 1 / κ| ≤ D₀ * η := by
    have e1 : (S₁ e - κ * S₂ e) - (T₁ e - T₂ e / κ) = T₂ e * (1 / κ - κ) := by
      rw [eS₁, eS₂]; field_simp; ring
    have h1 : |T₂ e * (1 / κ - κ)| ≤ 9 * η / m + 18 * A * η / m ^ 2 := by
      rw [← e1]; exact (abs_sub _ _).trans (add_le_add fe ge)
    rw [abs_mul, abs_of_pos (hm.trans_le hT2e), abs_sub_comm] at h1
    have h2 : m * |κ - 1 / κ| ≤ 9 * η / m + 18 * A * η / m ^ 2 :=
      (mul_le_mul_of_nonneg_right hT2e (abs_nonneg _)).trans h1
    rw [hD₀, div_mul_eq_mul_div, le_div_iff₀ hm]
    have : (9 / m + 18 * A / m ^ 2) * η = 9 * η / m + 18 * A * η / m ^ 2 := by ring
    linarith
  have hk1 : |κ - 1| ≤ D₀ * η := by
    refine le_trans ?_ hk
    have e1 : κ - 1 / κ = (κ - 1) * ((κ + 1) / κ) := by field_simp; ring
    rw [e1, abs_mul, abs_of_pos (by positivity : 0 < (κ + 1) / κ)]
    have : 1 ≤ (κ + 1) / κ := by rw [le_div_iff₀ hκ0]; linarith
    nlinarith [abs_nonneg (κ - 1)]
  have hk2 : |1 / κ - 1| ≤ A / m * (D₀ * η) := by
    have e1 : 1 / κ - 1 = -(κ - 1) / κ := by field_simp; ring
    rw [e1, abs_div, abs_neg, abs_of_pos hκ0, div_le_iff₀ hκ0]
    have hmA : 0 < m / A := div_pos hm hA0
    calc |κ - 1| ≤ D₀ * η := hk1
      _ = A / m * (D₀ * η) * (m / A) := by field_simp
      _ ≤ A / m * (D₀ * η) * κ := by
          apply mul_le_mul_of_nonneg_left hκlo; positivity
  -- the coefficient differences
  have hD0 : 0 ≤ D₀ := by positivity
  have sr : 2 * (η / m) / r = 32 / (m * ρ) * η := by rw [hr']; field_simp; ring
  have sr' : 2 * (2 * A * η / m ^ 2) / r = 64 * A / (m ^ 2 * ρ) * η := by rw [hr']; field_simp; ring
  have Al : ∀ j, |l₂ j * (κ - 1)| ≤ A * (D₀ * η) := fun j => by
    rw [abs_mul]; exact mul_le_mul (hl₂ j) hk1 (abs_nonneg _) (hA0.le)
  have Al' : ∀ j, |l₂ j * (1 / κ - 1)| ≤ A * (A / m * (D₀ * η)) := fun j => by
    rw [abs_mul]; exact mul_le_mul (hl₂ j) hk2 (abs_nonneg _) (hA0.le)
  have hS : s5SlopeConst ρ m A * η = 32 / (m * ρ) * η + 64 * A / (m ^ 2 * ρ) * η +
      A * (D₀ * η) + A * (A / m * (D₀ * η)) := by unfold s5SlopeConst; rw [hD₀]; ring
  have hpos1 : 0 ≤ 64 * A / (m ^ 2 * ρ) * η := by positivity
  have hpos2 : 0 ≤ 32 / (m * ρ) * η := by positivity
  have hpos3 : 0 ≤ A * (A / m * (D₀ * η)) := by positivity
  have hpos4 : 0 ≤ A * (D₀ * η) := by positivity
  have l1b : |l₁ 1 - l₂ 1| ≤ s5SlopeConst ρ m A * η := by
    have : l₁ 1 - l₂ 1 = F1 + l₂ 1 * (κ - 1) := by simp only [F1]; ring
    rw [this, hS]; refine (abs_add_le _ _).trans ?_; rw [← sr] at hpos2 ⊢; linarith [Al 1]
  have l2b : |l₁ 2 - l₂ 2| ≤ s5SlopeConst ρ m A * η := by
    have : l₁ 2 - l₂ 2 = F2 + l₂ 2 * (κ - 1) := by simp only [F2]; ring
    rw [this, hS]; refine (abs_add_le _ _).trans ?_; rw [← sr] at hpos2 ⊢; linarith [Al 2]
  have l0b : |l₁ 0 - l₂ 0| ≤ s5SlopeConst ρ m A * η := by
    have : l₁ 0 - l₂ 0 = G1 + l₂ 0 * (1 / κ - 1) := by simp only [G1]; field_simp; ring
    rw [this, hS]; refine (abs_add_le _ _).trans ?_; rw [← sr'] at hpos1 ⊢; linarith [Al' 0]
  have hl : ∀ j, |l₁ j - l₂ j| ≤ s5SlopeConst ρ m A * η := fun j => by
    fin_cases j
    · exact l0b
    · exact l1b
    · exact l2b
  refine ⟨?_, hl⟩
  -- the constant term, from the value at the edge point
  have he : |S₁ e - S₂ e| ≤ 9 * η / m + A * (D₀ * η) := by
    have : S₁ e - S₂ e = (S₁ e - κ * S₂ e) + S₂ e * (κ - 1) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add fe ?_)
    rw [abs_mul, abs_of_pos (hm.trans_le hS2e)]
    exact mul_le_mul hS2e' hk1 (abs_nonneg _) hA0.le
  have ea : a₁ - a₂ = (S₁ e - S₂ e) - (l₁ 0 - l₂ 0) * (L / 2) - (l₁ 1 - l₂ 1) * (L / 2) -
      (l₁ 2 - l₂ 2) * z := by simp only [S₁, S₂, affineFn_xN, e]; ring
  have hL : 0 ≤ L / 2 := (abs_nonneg z).trans hzL
  have hKs : 0 ≤ s5SlopeConst ρ m A * η := (abs_nonneg _).trans (hl 0)
  have b0 : |(l₁ 0 - l₂ 0) * (L / 2)| ≤ L / 2 * (s5SlopeConst ρ m A * η) := by
    rw [abs_mul, abs_of_nonneg hL, mul_comm]; exact mul_le_mul_of_nonneg_left l0b hL
  have b1 : |(l₁ 1 - l₂ 1) * (L / 2)| ≤ L / 2 * (s5SlopeConst ρ m A * η) := by
    rw [abs_mul, abs_of_nonneg hL, mul_comm]; exact mul_le_mul_of_nonneg_left l1b hL
  have b2 : |(l₁ 2 - l₂ 2) * z| ≤ L / 2 * (s5SlopeConst ρ m A * η) := by
    rw [abs_mul, mul_comm]; exact mul_le_mul hzL l2b (abs_nonneg _) hL
  rw [ea]
  have hC : s5Const L ρ m A * η = 9 * η / m + A * (D₀ * η) +
      3 * (L / 2) * (s5SlopeConst ρ m A * η) := by unfold s5Const; rw [hD₀]; ring
  rw [hC]
  have t1 := abs_sub (S₁ e - S₂ e - (l₁ 0 - l₂ 0) * (L / 2) - (l₁ 1 - l₂ 1) * (L / 2))
    ((l₁ 2 - l₂ 2) * z)
  have t2 := abs_sub (S₁ e - S₂ e - (l₁ 0 - l₂ 0) * (L / 2)) ((l₁ 1 - l₂ 1) * (L / 2))
  have t3 := abs_sub (S₁ e - S₂ e) ((l₁ 0 - l₂ 0) * (L / 2))
  linarith

end Elementary

/-! ## Step A, uniform over the class and with noisy data -/

section StepA

variable {L z ρ : ℝ}

/-- `exists_pairing_edge_formula` with the constant chosen before the conductivity: it depends
only on `L, z, ρ, σ, m, A, c, C`. -/
theorem exists_pairing_edge_formula_unif (hL : 0 < L) (hρ : 0 < ρ) (hρz : 9 * ρ ≤ L / 2 - |z|)
    {σ m A c C : ℝ} (hσ0 : 0 < σ) (hσL : σ < L / 2) (hm : 0 < m) (hc : 0 < c)
    (_hmA : m ≤ A) (hcC : c ≤ C) :
    ∃ K, ∀ {γ s : R3 → ℝ} {a : ℝ} {l : Fin 3 → ℝ} (hγ : Continuous γ)
      (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) (hs : AffineLayer L σ m A γ s a l),
      ∀ θ₁ θ₂ η₁ η₂ : ℝ → ℝ, ∀ (hθ : IsPatchTest L z ρ θ₁ θ₂)
      (hη : IsPatchTest L z ρ η₁ η₂),
      |weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
          (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
            (contDiff_one_of_top (contDiff_sepIn L σ hη)))
          (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
            (contDiff_one_of_top (contDiff_sepOut L σ hθ))) -
        edgeIntegral L (refSqrt m A hm (le_of_layer hs) a l) θ₁ θ₂ η₁ η₂| ≤
        K * (((∫ t, |θ₁ t|) * ∫ t, |θ₂ t|) * ((∫ t, |η₁ t|) * ∫ t, |η₂ t|)) := by
  have hm2 : 0 < m / 2 := half_pos hm
  set c' := min c ((m / 2) ^ 2) with hc'_def
  set C' := max C ((A + m) ^ 2) with hC'_def
  have hc' : 0 < c' := lt_min hc (by positivity)
  have hcC' : c' ≤ C' := (min_le_left _ _).trans (hcC.trans (le_max_left _ _))
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_laplace_edge_formula (z := z) hL hρ hρz
  refine ⟨(C' - c') * faceK L σ (A + m) c' ^ 2 + K₀ * (A + m / 2) ^ 2,
    fun {γ s a l} hγ hb hs θ₁ θ₂ η₁ η₂ hθ hη => ?_⟩
  set σ₀ := refSqrt m A hm (le_of_layer hs) a l with hσ₀
  have hσ₀s : ContDiff ℝ ∞ σ₀ := contDiff_refSqrt m A hm _ a l
  have hmA := le_of_layer hs
  have hs' : AffineLayer L σ (m / 2) (A + m) γ s a l :=
    affineLayer_mono hs le_rfl (by linarith) (by linarith)
  have hs0 := refSqrt_layer hL hs hσL.le hm
  have hs0' : AffineLayer L σ (m / 2) (A + m) (fun x => σ₀ x ^ 2) σ₀ a l :=
    affineLayer_mono hs0 hσ0.le le_rfl le_rfl
  have hb' : ∀ x, c' ≤ γ x ∧ γ x ≤ C' := fun x =>
    ⟨(min_le_left _ _).trans (hb x).1, (hb x).2.trans (le_max_left _ _)⟩
  have hγ0 : Continuous fun x => σ₀ x ^ 2 := hσ₀s.continuous.pow 2
  have hσb := refSqrt_bnd m A hm hmA a l
  have hb0 : ∀ x, c' ≤ σ₀ x ^ 2 ∧ σ₀ x ^ 2 ≤ C' := fun x => by
    obtain ⟨h1, h2⟩ := hσb x
    refine ⟨(min_le_right _ _).trans (pow_le_pow_left₀ hm2.le h1 2),
      le_trans ?_ (le_max_right _ _)⟩
    exact pow_le_pow_left₀ (hm2.le.trans h1) (h2.trans (by linarith)) 2
  have hcC : c' ≤ C' := hcC'
  set B := A + m / 2
  have hB : ∀ x, |σ₀ x| ≤ B := fun x => by
    rw [abs_of_pos (hm2.trans_le (hσb x).1)]; exact (hσb x).2
  set Nθ := (∫ t, |θ₁ t|) * ∫ t, |θ₂ t|
  set Nη := (∫ t, |η₁ t|) * ∫ t, |η₂ t|
  have hNθ : 0 ≤ Nθ := mul_nonneg (integral_nonneg fun _ => abs_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _)
  have hNη : 0 ≤ Nη := mul_nonneg (integral_nonneg fun _ => abs_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _)
  have hz1 := le_abs_self z
  have hz2 := neg_abs_le z
  -- the remainder (piece P4)
  have hrem := abs_remainder_le_L1_faces hL hc' hm2 hγ hγ0 hb' hb0 hs' hs0' (R₀ := σ) le_rfl
    (by linarith) hσL 1 0 (a₁ := L / 2 - 2 * ρ) (b₁ := L / 2) (a₂ := z - 2 * ρ) (b₂ := z + 2 * ρ)
    (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
    ((contDiff_chiN L σ).of_le (by simp)) (hη.smooth₁.of_le (by simp)) (hη.smooth₂.of_le (by simp))
    (fun t ht => chiN_zero hσL ht) (chiN_half hσL)
    (fun t ht => eq_zero_of_notMem_win hη.supp₁ fun hm' => by
      simp only [win1, mem_Ioo] at hm'; rcases ht with ht | ht <;> linarith)
    (fun t ht => eq_zero_of_notMem_win hη.supp₂ fun hm' => by
      simp only [win2, mem_Ioo] at hm'; rcases ht with ht | ht <;> linarith)
    (a₁' := L / 2 - 2 * ρ) (b₁' := L / 2) (a₂' := z - 2 * ρ) (b₂' := z + 2 * ρ)
    (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
    ((contDiff_chiN L σ).of_le (by simp)) (hθ.smooth₁.of_le (by simp)) (hθ.smooth₂.of_le (by simp))
    (fun t ht => chiN_zero hσL ht) (chiN_half hσL)
    (fun t ht => eq_zero_of_notMem_win hθ.supp₁ fun hm' => by
      simp only [win1, mem_Ioo] at hm'; rcases ht with ht | ht <;> linarith)
    (fun t ht => eq_zero_of_notMem_win hθ.supp₂ fun hm' => by
      simp only [win2, mem_Ioo] at hm'; rcases ht with ht | ht <;> linarith)
  -- the reference gauge (piece P5)
  have hDN : Disjoint {x : R3 | x 0 < x 1} {x : R3 | x 1 < x 0} :=
    Set.disjoint_left.2 fun x h1 h2 => by simp only [mem_ofPred_eq] at h1 h2; linarith
  have hgauge := pairing_eq_reference_gauge_embH1 hL hc' hm2 hγ0 hb0 hs0 hDN
    (contDiff_sepIn L σ hη) (contDiff_sepOut L σ hθ)
    (vanishesOffPatch_in hL hσL hσ0 hη hρz hρ) (vanishesOffPatch_out hL hσL hσ0 hθ hρz hρ)
  -- the traces: edge data
  have hf1 : ContDiff ℝ ∞ fun w => σ₀ (facePt (L / 2) w) := hσ₀s.comp (contDiff_facePt _)
  have hf2 : ContDiff ℝ ∞ fun u => σ₀ (xN L u) :=
    hσ₀s.comp ((swap01 : R3 ≃ₗᵢ[ℝ] R3).toContinuousLinearEquiv.contDiff.comp (contDiff_facePt _))
  have hgi := hη.contDiff hf1
  have hho := hθ.contDiff hf2
  have hu2 : ContDiff ℝ 2 fun x => σ₀ x * (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm) x :=
    (hσ₀s.mul (contDiff_sepIn L σ hη)).of_le (by simp)
  have hv2 : ContDiff ℝ 2 fun x => σ₀ x * (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm) x :=
    (hσ₀s.mul (contDiff_sepOut L σ hθ)).of_le (by simp)
  have he2 : ContDiff ℝ 2 (edgeDatum (L / 2) (gIn L σ₀ η₁ η₂) (bumpB L z ρ hρ)) :=
    (contDiff_edgeDatum hgi (bumpB L z ρ hρ).contDiff).of_le (by simp)
  have he2' : ContDiff ℝ 2 (edgeDatum (L / 2) (hOut L σ₀ θ₁ θ₂) (bumpS L z ρ hρ) ∘ swap01) :=
    contDiff_comp_faceIso 1 true ((contDiff_edgeDatum hho (bumpS L z ρ hρ).contDiff).of_le
      (by simp))
  have htr := weakAnisoDtNPairing_congr_bdry hL one_pos (continuous_isoMat3 continuous_const)
    (isAnisoElliptic_isoMat3 one_bounds) hu2 he2 hv2 he2'
    (trace_in hL hρ hρz (by linarith) hσL σ₀ hη) (trace_out hL hρ hρz (by linarith) hσL σ₀ hθ)
  have hlap := hK₀ (gIn L σ₀ η₁ η₂) (hOut L σ₀ θ₁ θ₂) hgi hho (hη.hasCompactSupport _)
    (hθ.hasCompactSupport _) (hη.tsupport_subset _) (hθ.tsupport_subset _) (hη.lt _) (hθ.lt _)
  have hLg := hη.integral_abs_prodFn_le hf1 (fun w => hB _)
  have hLh := hθ.integral_abs_prodFn_le hf2 (fun w => hB _)
  -- assemble
  have e1 : weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
      (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
        (contDiff_one_of_top (contDiff_sepIn L σ hη)))
      (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
        (contDiff_one_of_top (contDiff_sepOut L σ hθ))) =
      weakAnisoDtNPairing hL hc' (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb')
      (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
        (contDiff_one_of_top (contDiff_sepIn L σ hη)))
      (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
        (contDiff_one_of_top (contDiff_sepOut L σ hθ))) :=
    weakAnisoDtNPairing_bounds_indep hL hc hc' _ _ _ _ _
  have e2 : weakAnisoDtNPairing hL hc' (continuous_isoMat3 hγ0) (isAnisoElliptic_isoMat3 hb0)
      (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
        (contDiff_one_of_top (contDiff_sepIn L σ hη)))
      (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
        (contDiff_one_of_top (contDiff_sepOut L σ hθ))) =
      D1 hL (embH1 L hL (edgeDatum (L / 2) (gIn L σ₀ η₁ η₂) (bumpB L z ρ hρ))
            ((contDiff_edgeDatum hgi (bumpB L z ρ hρ).contDiff).of_le (by simp)))
          (embH1 L hL (edgeDatum (L / 2) (hOut L σ₀ θ₁ θ₂) (bumpS L z ρ hρ) ∘ swap01)
            (contDiff_comp_faceIso 1 true
              ((contDiff_edgeDatum hho (bumpS L z ρ hρ).contDiff).of_le (by simp)))) := by
    rw [hgauge]
    exact htr
  have hrem' := hrem
  rw [← e1] at hrem'
  rw [e2] at hrem'
  have hfL : (C' - c') * ((faceK L σ (A + m) c' * faceL1 L θ₁ θ₂) *
      (faceK L σ (A + m) c' * faceL1 L η₁ η₂)) ≤
        (C' - c') * faceK L σ (A + m) c' ^ 2 * (Nθ * Nη) := by
    have h1 := hθ.faceL1_le
    have h2 := hη.faceL1_le
    have h3 := faceL1_nonneg L θ₁ θ₂
    have h4 := faceL1_nonneg L η₁ η₂
    have hCc : 0 ≤ C' - c' := by linarith
    have : faceL1 L θ₁ θ₂ * faceL1 L η₁ η₂ ≤ Nθ * Nη := mul_le_mul h1 h2 h4 hNθ
    calc _ = (C' - c') * faceK L σ (A + m) c' ^ 2 * (faceL1 L θ₁ θ₂ * faceL1 L η₁ η₂) := by ring
      _ ≤ _ := by gcongr
  have hlap' : K₀ * (∫ w, |gIn L σ₀ η₁ η₂ w|) * (∫ w, |hOut L σ₀ θ₁ θ₂ w|) ≤
      K₀ * B ^ 2 * (Nθ * Nη) := by
    have hg0 : 0 ≤ ∫ w, |gIn L σ₀ η₁ η₂ w| := integral_nonneg fun _ => abs_nonneg _
    calc K₀ * (∫ w, |gIn L σ₀ η₁ η₂ w|) * (∫ w, |hOut L σ₀ θ₁ θ₂ w|) ≤
        K₀ * (B * Nη) * (B * Nθ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLg hK₀0) hLh
            (integral_nonneg fun _ => abs_nonneg _) (mul_nonneg hK₀0 (hg0.trans hLg))
      _ = _ := by ring
  have hT : edgeIntegral L σ₀ θ₁ θ₂ η₁ η₂ = ∫ y in boxCube 2 L, hOut L σ₀ θ₁ θ₂ (y 0, y 1) *
      (∫ w, gIn L σ₀ η₁ η₂ w * kerN (L / 2) (L / 2) 0 (boxPoint b3 0 (L / 2) y) w) /
        (2 * Real.pi) := rfl
  rw [hT]
  exact (abs_sub_le _ _ _).trans ((add_le_add (hrem'.trans hfL) (hlap.trans hlap')).trans_eq
    (by ring))


/-- **Step A, two conductivities, noisy data, uniform constant.** If the patch data of `γ₁, γ₂`
agree up to `ε`, the step-B integral of `edgeF` is bounded by `K` times the four `L¹` norms plus the
noise `ε ‖G‖ ‖H‖` of the two tests; `K` depends only on the class and the geometry. -/
theorem exists_edgeF_product_bound_noisy (hL : 0 < L) (hρ : 0 < ρ) (hρz : 9 * ρ ≤ L / 2 - |z|)
    {σ m A c C r : ℝ} (hσ0 : 0 < σ) (hσL : σ < L / 2) (hm : 0 < m) (hc : 0 < c) (hmA : m ≤ A)
    (hcC : c ≤ C) (hr : 5 * ρ ≤ r) {V_D V_N : Set R3}
    (hD : ∀ x, IsBoxBdryPoint L x → x 1 = L / 2 → x 0 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_D)
    (hN : ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → x 1 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_N) :
    ∃ K, ∀ {γ₁ γ₂ s₁ s₂ : R3 → ℝ} {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
      (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
      (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
      (_hs₁ : AffineLayer L σ m A γ₁ s₁ a₁ l₁) (_hs₂ : AffineLayer L σ m A γ₂ s₂ a₂ l₂) {ε : ℝ},
      LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N ε →
      ∀ θ₁ θ₂ η₁ η₂ : ℝ → ℝ, ∀ (hθ : IsPatchTest L z ρ θ₁ θ₂) (hη : IsPatchTest L z ρ η₁ η₂),
        |∫ q, prodTest θ₁ θ₂ η₁ η₂ q * edgeF L a₁ a₂ l₁ l₂ q.1 q.2| ≤
          K * (((∫ t, |θ₁ t|) * ∫ t, |θ₂ t|) * ((∫ t, |η₁ t|) * ∫ t, |η₂ t|)) +
          ε * boxNorm L (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
              (contDiff_one_of_top (contDiff_sepIn L σ hη))) *
            boxNorm L (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
              (contDiff_one_of_top (contDiff_sepOut L σ hθ))) := by
  obtain ⟨K₁, hK₁⟩ := exists_pairing_edge_formula_unif (z := z) hL hρ hρz hσ0 hσL hm hc hmA hcC
  refine ⟨K₁ + K₁, fun {γ₁ γ₂ s₁ s₂ a₁ a₂ l₁ l₂} hγ₁ hγ₂ hb₁ hb₂ hs₁ hs₂ {ε} hdata θ₁ θ₂ η₁ η₂ hθ
    hη => ?_⟩
  have e1 := hK₁ hγ₁ hb₁ hs₁ θ₁ θ₂ η₁ η₂ hθ hη
  have e2 := hK₁ hγ₂ hb₂ hs₂ θ₁ θ₂ η₁ η₂ hθ hη
  have hd := hdata _ _ (contDiff_sepIn L σ hη) (contDiff_sepOut L σ hθ)
    (vanishesOffPatch_in_of hL hσL hσ0 hη hρz hρ hr hD)
    (vanishesOffPatch_out_of hL hσL hσ0 hθ hρz hρ hr hN)
  have hσ₁ := (contDiff_refSqrt m A hm (le_of_layer hs₁) a₁ l₁).continuous
  have hσ₂ := (contDiff_refSqrt m A hm (le_of_layer hs₂) a₂ l₂).continuous
  rw [← edgeIntegral_sub_eq hL hρz hρ hσ₁ hσ₂ (fun x hx => refSqrt_eq hL hs₁ hσL.le hm hx)
    (fun x hx => refSqrt_eq hL hs₂ hσL.le hm hx) hθ hη]
  set N := ((∫ t, |θ₁ t|) * ∫ t, |θ₂ t|) * ((∫ t, |η₁ t|) * ∫ t, |η₂ t|)
  set P₁ := weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
    (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
      (contDiff_one_of_top (contDiff_sepIn L σ hη)))
    (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
      (contDiff_one_of_top (contDiff_sepOut L σ hθ)))
  set P₂ := weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
    (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
      (contDiff_one_of_top (contDiff_sepIn L σ hη)))
    (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
      (contDiff_one_of_top (contDiff_sepOut L σ hθ)))
  set E₁ := edgeIntegral L (refSqrt m A hm (le_of_layer hs₁) a₁ l₁) θ₁ θ₂ η₁ η₂
  set E₂ := edgeIntegral L (refSqrt m A hm (le_of_layer hs₂) a₂ l₂) θ₁ θ₂ η₁ η₂
  set W := ε * boxNorm L (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
      (contDiff_one_of_top (contDiff_sepIn L σ hη))) *
    boxNorm L (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
      (contDiff_one_of_top (contDiff_sepOut L σ hθ)))
  have hP : |P₁ - P₂| ≤ W := hd
  have h1 : |P₁ - E₁| ≤ K₁ * N := e1
  have h2 : |P₂ - E₂| ≤ K₁ * N := e2
  calc |E₁ - E₂| = |(P₁ - P₂) - (P₁ - E₁) + (P₂ - E₂)| := by ring_nf
    _ ≤ |P₁ - P₂| + |P₁ - E₁| + |P₂ - E₂| := by
        have := abs_sub (P₁ - P₂) (P₁ - E₁)
        have := abs_add_le (P₁ - P₂ - (P₁ - E₁)) (P₂ - E₂)
        linarith
    _ ≤ W + K₁ * N + K₁ * N := by gcongr
    _ = (K₁ + K₁) * N + W := by ring

end StepA

/-! ## Bump tests and their `H¹` norms -/

section Tests

theorem tsupport_bumpTest_subset {r : ℝ} (hr : 0 < r) (y : ℝ) :
    tsupport (bumpTest r y) ⊆ Icc (y - r) (y + r) := by
  refine closure_minimal (fun t ht => ?_) isClosed_Icc
  by_contra hn
  have h : r ≤ |t - y| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact ht (TinyDisjointPatchLogStability3D.bumpTest_eq_zero hr h)

theorem integral_abs_bumpTest {r : ℝ} (hr : 0 < r) (y : ℝ) : ∫ t, |bumpTest r y t| = 1 := by
  simp_rw [abs_of_nonneg (bumpTest_nonneg hr y _)]
  exact integral_bumpTest hr y

/-- Two bumps of width `r` whose closed supports sit inside the windows form a patch test. -/
theorem isPatchTest_bump {L z ρ r c₁ c₂ : ℝ} (hr : 0 < r) (h1 : L / 2 - 2 * ρ < c₁ - r)
    (h2 : c₁ + r < L / 2) (h3 : z - 2 * ρ < c₂ - r) (h4 : c₂ + r < z + 2 * ρ) :
    IsPatchTest L z ρ (bumpTest r c₁) (bumpTest r c₂) :=
  ⟨contDiff_bumpTest r c₁, contDiff_bumpTest r c₂,
    (tsupport_bumpTest_subset hr c₁).trans fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    (tsupport_bumpTest_subset hr c₂).trans fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

theorem abs_chiN_le (L σ t : ℝ) : |chiN L σ t| ≤ 1 := by
  unfold chiN
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem abs_deriv_chiN_le {L σ : ℝ} (hσL : σ < L / 2) (t : ℝ) :
    |deriv (chiN L σ) t| ≤ stepSlope / (L / 2 - (σ + L / 2) / 2) := by
  set d := L / 2 - (σ + L / 2) / 2 with hd_def
  have hd : 0 < d := by rw [hd_def]; linarith
  have hfun : chiN L σ = fun t => Real.smoothTransition ((t - (σ + L / 2) / 2) / d) := rfl
  have h1 : HasDerivAt (fun t : ℝ => (t - (σ + L / 2) / 2) / d) (1 / d) t :=
    ((hasDerivAt_id t).sub_const _).div_const d
  have h2 : HasDerivAt (fun t => Real.smoothTransition ((t - (σ + L / 2) / 2) / d))
      (deriv Real.smoothTransition ((t - (σ + L / 2) / 2) / d) * (1 / d)) t :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero) _).hasDerivAt.comp t h1
  rw [hfun, h2.deriv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / d)]
  calc _ ≤ stepSlope * (1 / d) :=
        mul_le_mul_of_nonneg_right (abs_deriv_smoothTransition_le _) (by positivity)
    _ = _ := by ring

/-- **Norm of the bump tests.** `‖χ(x_n) η_{r,c₁} η_{r,c₂}‖_{H¹(Q_L)} ≤ C_b r⁻³` for `r ≤ 1`, on any
face (the pullback by `faceIso j true` is an isometry). -/
theorem exists_boxNorm_sepTest_bump_le {L σ : ℝ} (hL : 0 < L) (hσL : σ < L / 2) :
    ∃ Cb, 0 ≤ Cb ∧ ∀ (j : Fin 3) {r : ℝ}, 0 < r → r ≤ 1 → ∀ (c₁ c₂ : ℝ)
      (h : ContDiff ℝ 1 (sepTest (chiN L σ) (bumpTest r c₁) (bumpTest r c₂) ∘ (faceIso j true).symm)),
      boxNorm L (embH1 L hL _ h) ≤ Cb * r⁻¹ ^ 3 := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_deriv_unitBump
  set Mχ := max 1 (stepSlope / (L / 2 - (σ + L / 2) / 2)) with hMχ
  have hM1 : 1 ≤ Mχ := le_max_left _ _
  set C₀ := L ^ 3 * (Mχ ^ 2 * (1 + 3 * (1 + K) ^ 2)) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  refine ⟨Real.sqrt C₀, Real.sqrt_nonneg _, fun j r hr hr1 c₁ c₂ h => ?_⟩
  have hφ : ContDiff ℝ 1 (sepTest (chiN L σ) (bumpTest r c₁) (bumpTest r c₂)) :=
    contDiff_sepTest ((contDiff_chiN L σ).of_le (by simp)) ((contDiff_bumpTest r c₁).of_le (by simp))
      ((contDiff_bumpTest r c₂).of_le (by simp))
  have hsq := norm_embH1_bumpTest_sq_le hL ((contDiff_chiN L σ).of_le (by simp)) (Mχ := Mχ)
    (fun t => (abs_chiN_le L σ t).trans hM1) (fun t => (abs_deriv_chiN_le hσL t).trans
      (le_max_right _ _)) hK hr c₁ c₂ hφ
  rw [AnyFaceTinyPatchLogStability3D.boxNorm_eq_norm, ← norm_pullbackH1Face hL j true, pullbackH1Face_embH1_symm hL j true hφ]
  set x := r⁻¹ with hx
  have hx1 : 1 ≤ x := by rw [hx]; exact one_le_inv₀ hr |>.2 hr1
  have hx0 : 0 ≤ x := by linarith
  have hKr : K / r ^ 2 = K * x ^ 2 := by rw [hx, inv_pow, div_eq_mul_inv]
  rw [hKr] at hsq
  have hb : L ^ 3 * ((Mχ * (x * x)) ^ 2 + 3 * (Mχ * (x * (x + K * x ^ 2))) ^ 2) ≤ C₀ * (x ^ 3) ^ 2 := by
    have e1 : Mχ * (x * x) ≤ Mχ * x ^ 3 := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); nlinarith
    have e2 : Mχ * (x * (x + K * x ^ 2)) ≤ Mχ * ((1 + K) * x ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); nlinarith
    have f1 : (Mχ * (x * x)) ^ 2 ≤ (Mχ * x ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) e1 2
    have f2 : (Mχ * (x * (x + K * x ^ 2))) ^ 2 ≤ (Mχ * ((1 + K) * x ^ 3)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) e2 2
    rw [hC₀]
    have hL3 : 0 ≤ L ^ 3 := by positivity
    calc _ ≤ L ^ 3 * ((Mχ * x ^ 3) ^ 2 + 3 * (Mχ * ((1 + K) * x ^ 3)) ^ 2) := by gcongr
      _ = _ := by ring
  have := hsq.trans hb
  calc ‖embH1 L hL (sepTest (chiN L σ) (bumpTest r c₁) (bumpTest r c₂)) hφ‖
      = Real.sqrt (‖embH1 L hL (sepTest (chiN L σ) (bumpTest r c₁) (bumpTest r c₂)) hφ‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (C₀ * (x ^ 3) ^ 2) := Real.sqrt_le_sqrt this
    _ = Real.sqrt C₀ * x ^ 3 := by
        rw [Real.sqrt_mul hC₀0, Real.sqrt_sq (by positivity)]

end Tests
