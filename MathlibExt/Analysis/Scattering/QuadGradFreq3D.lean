/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradSize3D

/-!
# The per-frequency bound

Rung R7a of `quadgrad-stab-3d`. Under `D(δ)`, at every frequency `ξ ≠ 0` the differences
`Δq̂(ξ)` and `ΔÂᵢⱼ(ξ)` of the Fourier transforms over `Q` are bounded by `μ` and `72μ/|ξ|`,
where `μ = 2(2δF + 4E(2εR)³S)/ε²` with explicit `R, F, S` depending on `|ξ|` only.
-/

@[expose] public section

noncomputable section

open Set Real

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D

/-- `Zmax(ρ) = 6ρ + 12`, the size of every design vector at `|ξ| = ρ`. -/
def zMax (ρ : ℝ) : ℝ := 6 * ρ + 12

/-- `C³` size bound of the design exponentials. -/
def rSz (ρ : ℝ) : ℝ := Real.exp (π * zMax ρ) * (1 + zMax ρ) ^ 3

/-- Boundary `L²` bound. -/
def fSz (ρ : ℝ) : ℝ := 3 * π * Real.exp (π * zMax ρ)

/-- Sup bound. -/
def sSz (ρ : ℝ) : ℝ := Real.exp (π * zMax ρ)

/-- The phase `ζ = −iξ`. -/
def phase (ξ : R3) : Fin 3 → ℂ := fun i => -Complex.I * ξ i

lemma eNorm_pos {ξ : R3} (hξ : ξ ≠ 0) : 0 < eNorm ξ := by
  rw [eNorm, Real.sqrt_pos]
  by_contra h
  push Not at h
  apply hξ
  funext i
  have h0 : ∀ j ∈ Finset.univ, 0 ≤ ξ j ^ 2 := fun j _ => sq_nonneg _
  have := (Finset.sum_eq_zero_iff_of_nonneg h0).mp (le_antisymm h (Finset.sum_nonneg h0)) i
    (Finset.mem_univ _)
  simpa using this

open MeasureTheory in
lemma FQz_sub {f g : R3 → ℝ} (hf : Continuous f) (hg : Continuous g) (ζ : Fin 3 → ℂ) :
    FQz (fun x => f x - g x) ζ = FQz f ζ - FQz g ζ := by
  have hi : ∀ h : R3 → ℝ, Continuous h → IntegrableOn (fun x => (h x : ℂ) * eZ ζ x) cubeQ :=
    fun h hh => integrableOn_cubeQ_of_continuousOnC
      (((Complex.continuous_ofReal.comp hh).mul (continuous_eZ ζ)).continuousOn)
  rw [FQz, FQz, FQz, ← integral_sub (hi f hf) (hi g hg)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Complex.ofReal_sub, sub_mul]

/-- `μ = 8(2δF + 4E(2εR)³S)/(4ε²)`. -/
def muF (E δ ε ρ : ℝ) : ℝ := 8 * (2 * δ * fSz ρ + 4 * E * (2 * ε * rSz ρ) ^ 3 * sSz ρ) / (4 * ε ^ 2)

lemma norm_c_mem {c : ℂ} (hc : c ∈ ({1, -Complex.I} : Set ℂ)) : ‖c‖ = 1 := by
  rcases hc with rfl | hc
  · simp
  · rw [Set.mem_singleton_iff] at hc; subst hc; simp

lemma sizes_Zt {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) {ρ : ℝ} (hρ : 0 < ρ) (k : Fin 7)
    {c : ℂ} (hc : c ∈ ({1, -Complex.I} : Set ℂ)) :
    C3Le (gE c (Zt e ρ k 1)) (rSz ρ) ∧ C3Le (gE c (Zt e ρ k 2)) (rSz ρ) ∧
      √(faceL2Sq (gE c (Zt e ρ k 0))) ≤ fSz ρ ∧ ∀ x ∈ cubeQ, |gE c (Zt e ρ k 0) x| ≤ sSz ρ := by
  have h1 := norm_c_mem hc
  have hZ : ∀ t, zN (Zt e ρ k t) ≤ zMax ρ := fun t => zN_Zt_le he hρ k t
  have hexp : ∀ t, Real.exp (π * zN (Zt e ρ k t)) ≤ Real.exp (π * zMax ρ) := fun t =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hZ t) Real.pi_pos.le)
  refine ⟨c3Le_mono (c3Le_gE c _) ?_, c3Le_mono (c3Le_gE c _) ?_, ?_, fun x hx => ?_⟩
  · have := sizeE_mono (c := c) (hZ 1); rwa [h1, one_mul] at this
  · have := sizeE_mono (c := c) (hZ 2); rwa [h1, one_mul] at this
  · refine (sqrt_faceL2Sq_gE_le c _).trans ?_
    rw [h1, one_mul, fSz]
    exact mul_le_mul_of_nonneg_left (hexp 0) (by positivity)
  · refine (abs_gE_le c _ (cubeQ_subset_cubeQc hx)).trans ?_
    rw [h1, one_mul, sSz]
    exact hexp 0

/-- **Per-frequency bound.** Under `D(δ)`, at `ξ ≠ 0` with `ρ = |ξ|`, for any `ε > 0` with
`2εR(ρ) ≤ min(ρ₁, ρ₀)`: `|Δq̂(ξ)| ≤ μ` and `|ΔÂᵢⱼ(ξ)| ≤ 72μ/ρ`. -/
theorem freq_bound {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∃ E : ℝ, 0 ≤ E ∧ ∀ P₁ P₂ : QGCoeff, QGClass a M P₁ → QGClass a M P₂ →
      ∀ ρ₀ δ : ℝ, 0 ≤ δ → QGDataClose ρ₀ r₀ δ P₁ P₂ →
      ∀ ξ : R3, ξ ≠ 0 → ∀ ε : ℝ, 0 < ε → 2 * ε * rSz (eNorm ξ) ≤ ρ₁ →
        2 * ε * rSz (eNorm ξ) ≤ ρ₀ →
        ‖FQz (fun x => P₁.q x - P₂.q x) (phase ξ)‖ ≤ muF E δ ε (eNorm ξ) ∧
        ∀ i j, ‖FQz (fun x => P₁.A i j x - P₂.A i j x) (phase ξ)‖ ≤
          72 * muF E δ ε (eNorm ξ) / eNorm ξ := by
  obtain ⟨ρ₁, hρ₁, E, hE, hPC⟩ := lemmaPC ha ha2 M hr₀
  refine ⟨ρ₁, hρ₁, E, hE, ?_⟩
  intro P₁ P₂ hP₁ hP₂ ρ₀ δ hδ hD ξ hξ ε hε hε₁ hε₀
  set ρ := eNorm ξ with hρdef
  have hρ : 0 < ρ := eNorm_pos hξ
  obtain ⟨e, he, hξe⟩ := exists_frame hξ
  have hsum : ∀ k, Zt e ρ k 0 + Zt e ρ k 1 + Zt e ρ k 2 = phase ξ := fun k => by
    rw [Zt_sum]; funext i; simp only [phase, hξe i, hρdef]
  have hc1 := continuous_entry hP₁
  have hc2 := continuous_entry hP₂
  set S : Fin 3 → Fin 3 → ℂ := fun i j => FQz (P₁.A i j) (phase ξ) - FQz (P₂.A i j) (phase ξ)
  set c : ℂ := FQz P₁.q (phase ξ) - FQz P₂.q (phase ξ)
  have hS : ∀ i j, S i j = S j i := fun i j => by simp only [S, hP₁.1 i j, hP₂.1 i j]
  have hm : ∀ k, bil S (Zt e ρ k 1) (Zt e ρ k 2) + c =
      trilinC P₁ (Zt e ρ k 0) (Zt e ρ k 1) (Zt e ρ k 2) -
        trilinC P₂ (Zt e ρ k 0) (Zt e ρ k 1) (Zt e ρ k 2) := fun k => by
    rw [trilinC_eq hP₁, trilinC_eq hP₂, hsum, integral_kerZ hP₁, integral_kerZ hP₂]
    simp only [bil, S, c, Fin.sum_univ_three]
    ring
  have hμ : ∀ k, ‖bil S (Zt e ρ k 1) (Zt e ρ k 2) + c‖ ≤ muF E δ ε ρ := fun k => by
    rw [hm, muF, le_div_iff₀ (by positivity), mul_comm]
    exact hPC P₁ P₂ hP₁ hP₂ ρ₀ δ hδ hD _ _ _ (isNull_Zt he hρ k 0) (isNull_Zt he hρ k 1)
      (isNull_Zt he hρ k 2) (rSz ρ) ε (sSz ρ) (fSz ρ) (by unfold rSz zMax; positivity) hε hε₁
      hε₀ fun c hc => sizes_Zt he hρ k hc
  obtain ⟨hcq, hSA⟩ := design_std he hρ hS c hμ
  refine ⟨?_, fun i j => ?_⟩
  · rw [FQz_sub hc1.2 hc2.2]; exact hcq
  · rw [FQz_sub (hc1.1 i j) (hc2.1 i j)]; exact hSA i j

end MathlibExt.Analysis.Scattering.QuadGradForward3D
