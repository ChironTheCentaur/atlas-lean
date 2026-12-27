/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuasiTensorDesign3D
public import MathlibExt.Analysis.Scattering.QuadGradFreq3D

/-!
# Sizes of the design exponentials and the per-frequency bound (rung R5a)

For `ξ ≠ 0` with `ρ = |ξ|` the eight triples (`QuasiTensorDesign3D`) have `|ζ₀|₁ ≤ 36/5` and
`|ζ₁|₁, |ζ₂|₁ ≤ 6ρ + 18 =: Z(ρ)` (standard coordinates). Hence the `C⁴` sizes of `Re/Im e_{ζ₁,ζ₂}`
are `≤ R(ρ) = e^{πZ}(1+Z)⁴`, `|∇ Re/Im e_{ζ₀}| ≤ S(ρ) = Z e^{πZ}` and
`‖Re/Im e_{ζ₀}‖_{L²(∂Q)} ≤ F(ρ) = 3πe^{πZ}`. With Lemma P′ for exponentials (`lemmaPCT`) and the
design (`designT_std`):

`|ΔÂ₁ᵢⱼ(ξ)| ≤ 9(11μ/ρ + 3μ)`, `μ = 8(2δF + 4E(2εR)³S)/(2ε²)` (`freqT_bound`).
-/

@[expose] public section

noncomputable section

open Set Real

namespace MathlibExt.Analysis.Scattering.QuasiTensorForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorStability3D

/-! ### Sizes of one exponential -/

/-- `C⁴` size of `Re(c e^{ζ·x})` on `Q̄`. -/
def sizeE4 (c : ℂ) (ζ : Fin 3 → ℂ) : ℝ := ‖c‖ * Real.exp (π * zN ζ) * (1 + zN ζ) ^ 4

lemma c4Le_gE (c : ℂ) (ζ : Fin 3 → ℂ) : C4Le (gE c ζ) (sizeE4 c ζ) := by
  intro x hx n hn
  refine (norm_iteratedFDeriv_gE_le c ζ n x).trans ?_
  have hZ := zN_nonneg ζ
  have h1 : ‖Lz ζ‖ ^ n ≤ (1 + zN ζ) ^ 4 :=
    calc ‖Lz ζ‖ ^ n ≤ (1 + zN ζ) ^ n := by
          gcongr; exact (norm_Lz_le ζ).trans (by linarith)
      _ ≤ (1 + zN ζ) ^ 4 := pow_le_pow_right₀ (by linarith) hn
  unfold sizeE4
  gcongr
  exact re_Lz_le ζ hx

lemma norm_le_zN (ζ : Fin 3 → ℂ) (i : Fin 3) : ‖ζ i‖ ≤ zN ζ :=
  Finset.single_le_sum (f := fun j => ‖ζ j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)

lemma abs_pdW_gE_le (c : ℂ) (ζ : Fin 3 → ℂ) {x : R3} (hx : x ∈ cubeQ) (i : Fin 3) :
    |pdW i (gE c ζ) x| ≤ ‖c‖ * zN ζ * Real.exp (π * zN ζ) := by
  rw [pdW_eq_pd _ _ hx, pd_gE]
  refine (abs_gE_le _ ζ (cubeQ_subset_cubeQc hx)).trans ?_
  rw [norm_mul]
  have := norm_le_zN ζ i
  gcongr

/-! ### Sizes at `|ξ| = ρ` -/

/-- `Z(ρ) = 6ρ + 18`. -/
def zMaxT (ρ : ℝ) : ℝ := 6 * ρ + 18

/-- `C⁴` size bound of the second and third exponentials. -/
def rT (ρ : ℝ) : ℝ := Real.exp (π * zMaxT ρ) * (1 + zMaxT ρ) ^ 4

/-- Boundary `L²` bound of the first exponential. -/
def fT (ρ : ℝ) : ℝ := 3 * π * Real.exp (π * zMaxT ρ)

/-- Gradient bound of the first exponential. -/
def sT (ρ : ℝ) : ℝ := zMaxT ρ * Real.exp (π * zMaxT ρ)

lemma zMaxT_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ zMaxT ρ := by unfold zMaxT; positivity

lemma rT_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ rT ρ := by
  have := zMaxT_nonneg hρ; unfold rT; positivity

/-- Sizes of `Re/Im e_ζ` when `|ζ|₁ ≤ Z(ρ)`. -/
lemma sizes_of_zN_le {ρ : ℝ} (hρ : 0 ≤ ρ) {ζ : Fin 3 → ℂ} (hζ : zN ζ ≤ zMaxT ρ) {c : ℂ}
    (hc : c ∈ ({1, -Complex.I} : Set ℂ)) :
    C4Le (gE c ζ) (rT ρ) ∧ √(faceL2Sq (gE c ζ)) ≤ fT ρ ∧
      ∀ x ∈ cubeQ, ∀ i, |pdW i (gE c ζ) x| ≤ sT ρ := by
  have h1 := norm_c_mem hc
  have hZ := zN_nonneg ζ
  have hexp : Real.exp (π * zN ζ) ≤ Real.exp (π * zMaxT ρ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hζ Real.pi_pos.le)
  refine ⟨fun x hx n hn => ((c4Le_gE c ζ) x hx n hn).trans ?_, ?_, fun x hx i => ?_⟩
  · unfold sizeE4 rT; rw [h1, one_mul]; gcongr
  · refine (sqrt_faceL2Sq_gE_le c ζ).trans ?_
    rw [h1, one_mul, fT]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  · refine (abs_pdW_gE_le c ζ hx i).trans ?_
    rw [h1, one_mul, sT]
    have := zMaxT_nonneg hρ
    gcongr

lemma zN_y0_le {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) {ρ : ℝ} (hρ : 0 ≤ ρ) (s : Bool)
    (k : Fin 4) : zN (toStd e (y0 s k)) ≤ zMaxT ρ := by
  refine (zN_toStd_le he _).trans ?_
  rw [l1_y0]
  have := l1_wT_le k
  unfold zMaxT; linarith

lemma zN_split_le {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) {ρ : ℝ} {z : Fin 3 → ℂ}
    (hz : l1 z ≤ 2 * (ρ + 3)) : zN (toStd e z) ≤ zMaxT ρ := by
  refine (zN_toStd_le he _).trans ?_
  unfold zMaxT; linarith

/-! ### The per-frequency bound -/

/-- `μ = 8(2δF + 4E(2εR)³S)/(2ε²)`. -/
def muT (E δ ε ρ : ℝ) : ℝ := 8 * (2 * δ * fT ρ + 4 * E * (2 * ε * rT ρ) ^ 3 * sT ρ) / (2 * ε ^ 2)

/-- **Per-frequency bound.** Under `D(δ)`, at `ξ ≠ 0` with `ρ = |ξ|`, for any `ε > 0` with
`2εR(ρ) ≤ min(ρ₁, ρ₀)`: `|ΔÂ₁ᵢⱼ(ξ)| ≤ 9(11μ/ρ + 3μ)`. -/
theorem freqT_bound {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∃ E : ℝ, 0 ≤ E ∧ ∀ N : ℕ, ∀ P P' : TCoeff (N + 1),
      TClass a M (N + 1) P → TClass a M (N + 1) P' →
      ∀ ρ₀ δ : ℝ, 0 ≤ δ → TDataClose ρ₀ r₀ δ P P' →
      ∀ ξ : R3, ξ ≠ 0 → ∀ ε : ℝ, 0 < ε → 2 * ε * rT (QuadGradForward3D.eNorm ξ) ≤ ρ₁ →
        2 * ε * rT (QuadGradForward3D.eNorm ξ) ≤ ρ₀ →
        ∀ i j, ‖FQz (fun x => P 0 i j x - P' 0 i j x) (phase ξ)‖ ≤
          9 * (11 * muT E δ ε (QuadGradForward3D.eNorm ξ) / QuadGradForward3D.eNorm ξ + 3 * muT E δ ε (QuadGradForward3D.eNorm ξ)) := by
  obtain ⟨ρ₁, hρ₁, E, hE, hPC⟩ := lemmaPCT ha ha2 M hr₀
  refine ⟨ρ₁, hρ₁, E, hE, ?_⟩
  intro N P P' hP hP' ρ₀ δ hδ hD ξ hξ ε hε hε₁ hε₀
  set ρ := QuadGradForward3D.eNorm ξ with hρdef
  have hρ : 0 < ρ := eNorm_pos hξ
  obtain ⟨e, he, hξe⟩ := exists_frame hξ
  have hc : ∀ i j, Continuous (P 0 i j) := fun i j => (hP.2 0 i j).1.continuous
  have hc' : ∀ i j, Continuous (P' 0 i j) := fun i j => (hP'.2 0 i j).1.continuous
  set S : Fin 3 → Fin 3 → ℂ := fun i j => FQz (P 0 i j) (phase ξ) - FQz (P' 0 i j) (phase ξ)
    with hSdef
  have hS : ∀ i j, S i j = S j i := fun i j => by simp only [S, hP.1 0 i j, hP'.1 0 i j]
  have hμ : ∀ s k, ‖bil S (toStd e (y0 s k)) (toStd e (etaT ρ s k))‖ ≤ muT E δ ε ρ := by
    intro s k
    obtain ⟨z₁, z₂, h₁, h₂, hsum, hl₁, hl₂⟩ := exists_split_etaT hρ.le s k
    have hη : toStd e (etaT ρ s k) = toStd e z₁ + toStd e z₂ := by rw [← hsum, toStd_add]
    have hph : toStd e (y0 s k) + toStd e z₁ + toStd e z₂ = phase ξ := by
      rw [add_assoc, ← hη, toStd_y0_add_etaT]
      funext i; simp only [phase, hξe i, hρdef]
    have hm : bil S (toStd e (y0 s k)) (toStd e z₁ + toStd e z₂) =
        tTrilinC P (toStd e (y0 s k)) (toStd e z₁) (toStd e z₂) -
          tTrilinC P' (toStd e (y0 s k)) (toStd e z₁) (toStd e z₂) := by
      rw [tTrilinC_eq hP, tTrilinC_eq hP', hph, integral_kerT hP, integral_kerT hP']
      simp only [bil, S, Fin.sum_univ_three]
      ring
    rw [hη, hm, muT, le_div_iff₀ (by positivity), mul_comm]
    exact hPC N P P' hP hP' ρ₀ δ hδ hD _ _ _ (isNull_toStd he (isNull_y0 s k))
      (isNull_toStd he h₁) (isNull_toStd he h₂) (rT ρ) ε (sT ρ) (fT ρ) (rT_nonneg hρ.le) hε
      hε₁ hε₀ fun c hc => ⟨(sizes_of_zN_le hρ.le (zN_split_le he hl₁) hc).1,
        (sizes_of_zN_le hρ.le (zN_split_le he hl₂) hc).1,
        (sizes_of_zN_le hρ.le (zN_y0_le he hρ.le s k) hc).2.1,
        (sizes_of_zN_le hρ.le (zN_y0_le he hρ.le s k) hc).2.2⟩
  have hF := designT_std he hρ hS hμ
  intro i j
  rw [FQz_sub (hc i j) (hc' i j)]
  exact hF i j

end MathlibExt.Analysis.Scattering.QuasiTensorForward3D
