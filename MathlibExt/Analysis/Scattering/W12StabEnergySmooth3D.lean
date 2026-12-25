/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabEnergyBound3D
public import MathlibExt.Analysis.Scattering.HabermanLemma42LowLow3D

/-!
# The energy step with a smooth band-limited cut (SB5d)

CAL-STAB-ROUGH-W12-3D, rung SB5d (`sb6/d/HANDOFF_SB5d.md`, `sb6/d/OBSTRUCTION_ENERGY_STEP.md`).
SB5c's `energy_bound` splits the pairing at the sharp ball `|ξ| ≤ ρ` and pays
`‖g‖₂ (ε_λ² |B_ρ|)^{1/2}` for the level-`λ` tail `ŵ^λ` on the ball; that factor `ρ^{3/2}` gives
`finalBound` a floor that does not go to `0`. Here the split uses the smooth weight
`ψ_ρ = habBump(ρ⁻¹ ·)` (`1` on `|ξ| ≤ ρ`, `0` on `|ξ| ≥ 2ρ`):

* `fourierInv_cutPsi`: `𝓕⁻ ψ_ρ = ρ³ habKer(ρ ·)`, so `‖𝓕⁻ ψ_ρ‖₁ = ‖habKer‖₁ =: kerL1` for every `ρ`;
* `norm_integral_cutPsi_conj_mul_le`: `|∫ ψ_ρ conj(ĝ) v̂| ≤ ‖g‖_∞ ‖habKer‖₁ ‖v‖₁`
  (`∫ ψ_ρ conj(ĝ) v̂ = ∫ conj(g * 𝓕⁻ψ_ρ) v`);
* `enorm_integral_weight_conj_mul_le`, `enorm_pairing_split_smooth_le`: Cauchy–Schwarz with a
  weight, and the pairing split with `ψ_ρ` and `1 − ψ_ρ`;
* `energy_bound_smooth` (headline): `energy_bound` with the tail term
  `e^K K ‖habKer‖₁ ε_λ` (no `ρ`) and the data ball `|ξ| ≤ 2ρ`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabEnergySmooth3D

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal FourierTransform ComplexConjugate Real

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `‖habKer‖₁`. -/
def kerL1 : ℝ := ∫ x, ‖(habKer : R3 → ℂ) x‖

theorem kerL1_nonneg : 0 ≤ kerL1 := integral_nonneg fun _ => norm_nonneg _

/-- The smooth cut at scale `ρ`: `1` on `|ξ| ≤ ρ`, `0` on `|ξ| ≥ 2ρ`. -/
def cutPsi (ρ : ℝ) (ξ : R3) : ℂ := habBump (ρ⁻¹ • ξ)

variable {ρ : ℝ}

theorem cutPsi_eq_ofReal (ξ : R3) : cutPsi ρ ξ = ((habBumpR (ρ⁻¹ • ξ) : ℝ) : ℂ) := rfl

theorem norm_cutPsi_le (ξ : R3) : ‖cutPsi ρ ξ‖ ≤ 1 := norm_habBump_le _

theorem conj_cutPsi (ξ : R3) : conj (cutPsi ρ ξ) = cutPsi ρ ξ := by
  rw [cutPsi_eq_ofReal, Complex.conj_ofReal]

theorem norm_one_sub_cutPsi_le (ξ : R3) : ‖1 - cutPsi ρ ξ‖ ≤ 1 := by
  rw [cutPsi_eq_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  have h0 : 0 ≤ habBumpR (ρ⁻¹ • ξ) := habBumpR.nonneg
  have h1 : habBumpR (ρ⁻¹ • ξ) ≤ 1 := habBumpR.le_one
  constructor <;> linarith

theorem cutPsi_eq_one (hρ : 0 < ρ) {ξ : R3} (h : ‖ξ‖ ≤ ρ) : cutPsi ρ ξ = 1 := by
  refine habBump_eq_one ?_
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]
  exact (inv_mul_le_one₀ hρ).2 h

theorem cutPsi_eq_zero (hρ : 0 < ρ) {ξ : R3} (h : 2 * ρ < ‖ξ‖) : cutPsi ρ ξ = 0 := by
  refine habBump_eq_zero ?_
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, le_inv_mul_iff₀ hρ]
  linarith

theorem continuous_cutPsi : Continuous (cutPsi ρ) :=
  (habBump.continuous).comp (continuous_const_smul _)

theorem integrable_cutPsi (hρ : 0 < ρ) : Integrable (cutPsi ρ) := by
  have := integrable_dilate 1 (inv_pos.2 hρ) habBump.integrable
  simp only [one_mul] at this
  exact this

/-- `𝓕⁻ ψ_ρ = ρ³ habKer(ρ ·)`. -/
theorem fourierInv_cutPsi (hρ : 0 < ρ) (x : R3) :
    𝓕⁻ (cutPsi ρ) x = ((ρ ^ 3 : ℝ) : ℂ) * habKer (ρ • x) := by
  rw [Real.fourierInv_eq_fourier_neg]
  have h := fourier_dilate 1 (inv_pos.2 hρ) (habBump : R3 → ℂ) (-x)
  simp only [one_mul] at h
  have e : cutPsi ρ = fun y => (habBump : R3 → ℂ) (ρ⁻¹ • y) := rfl
  rw [e, h, inv_inv, inv_pow, inv_inv, smul_neg, ← Real.fourierInv_eq_fourier_neg,
    habKer, SchwartzMap.fourierInv_coe]

theorem integrable_fourierInv_cutPsi (hρ : 0 < ρ) : Integrable (𝓕⁻ (cutPsi ρ)) := by
  have : 𝓕⁻ (cutPsi ρ) = fun x => ((ρ ^ 3 : ℝ) : ℂ) * habKer (ρ • x) :=
    funext (fourierInv_cutPsi hρ)
  rw [this]; exact integrable_dilate _ hρ habKer.integrable

theorem integral_norm_fourierInv_cutPsi (hρ : 0 < ρ) :
    ∫ x, ‖𝓕⁻ (cutPsi ρ) x‖ = kerL1 := by
  simp_rw [fourierInv_cutPsi hρ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity :
    (0 : ℝ) ≤ ρ ^ 3)]
  rw [integral_const_mul, Measure.integral_comp_smul (μ := volume)
    (fun y => ‖(habKer : R3 → ℂ) y‖) ρ, finrank_euclideanSpace_fin, abs_of_pos (by positivity),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, kerL1]

/-- **The smooth low-frequency pairing against an `L¹` function.** For `‖g‖ ≤ M` integrable and
`v` integrable, `‖∫ ψ_ρ conj(ĝ) v̂‖ ≤ M ‖habKer‖₁ ‖v‖₁`, uniformly in `ρ`. -/
theorem norm_integral_cutPsi_conj_mul_le (hρ : 0 < ρ) {g v : R3 → ℂ} (hg : Integrable g)
    {M : ℝ} (hgM : ∀ x, ‖g x‖ ≤ M) (hv : Integrable v) :
    ‖∫ ξ, cutPsi ρ ξ * (conj (𝓕 g ξ) * 𝓕 v ξ)‖ ≤ M * kerL1 * ∫ x, ‖v x‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hgM 0)
  set h : R3 → ℂ := fun ξ => 𝓕 g ξ * cutPsi ρ ξ with hh
  have hhi : Integrable h := by
    refine (integrable_cutPsi hρ).bdd_mul
      (W12LowPiecesHS3D.continuous_fourier_of_integrable hg).aestronglyMeasurable
      (c := ∫ x, ‖g x‖) (Eventually.of_forall fun ξ => W12LowPiecesHS3D.norm_fourier_le g ξ)
  have e1 : ∫ ξ, cutPsi ρ ξ * (conj (𝓕 g ξ) * 𝓕 v ξ) = ∫ ξ, conj (h ξ) * 𝓕 v ξ := by
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [hh, map_mul, conj_cutPsi]; ring
  rw [e1, ← W12LowPiecesHS3D.integral_conj_fourierInv_mul hhi hv]
  have hconv : ∀ x, 𝓕⁻ h x = ∫ t, g t * 𝓕⁻ (cutPsi ρ) (x - t) := fun x => by
    rw [convolution_fourierInv hg (integrable_cutPsi hρ) x]
  -- pointwise bound on `𝓕⁻ h`
  have hpt : ∀ x, ‖𝓕⁻ h x‖ ≤ M * kerL1 := fun x => by
    rw [hconv x]
    have hi : Integrable fun t => M * ‖𝓕⁻ (cutPsi ρ) (x - t)‖ :=
      ((integrable_fourierInv_cutPsi hρ).comp_sub_left x).norm.const_mul M
    refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun t => ?_)).trans
      (le_of_eq ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hgM t) (norm_nonneg _)
    · rw [integral_const_mul, integral_sub_left_eq_self (fun y => ‖𝓕⁻ (cutPsi ρ) y‖),
        integral_norm_fourierInv_cutPsi hρ]
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hv.norm.const_mul _) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_right (hpt x) (norm_nonneg _)

/-- **Cauchy–Schwarz with a weight** bounded by `1` and vanishing off `s`. -/
theorem enorm_integral_weight_conj_mul_le {φ F H : R3 → ℂ} (s : Set R3) (hs : MeasurableSet s)
    (hφ : ∀ ξ, ‖φ ξ‖ ≤ 1) (hφs : ∀ ξ, ξ ∉ s → φ ξ = 0)
    (hF : AEMeasurable F (volume.restrict s)) (hH : AEMeasurable H (volume.restrict s)) :
    ‖∫ ξ, φ ξ * (conj (F ξ) * H ξ)‖ₑ ≤
      (∫⁻ ξ in s, ‖F ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ ξ in s, ‖H ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict s) Real.HolderConjugate.two_two
    hF.eNorm hH.eNorm
  simp only [ENNReal.rpow_two] at h
  refine le_trans ?_ h
  rw [← lintegral_indicator hs]
  refine lintegral_mono fun ξ => ?_
  by_cases hξ : ξ ∈ s
  · rw [indicator_of_mem hξ, eNorm_mul, eNorm_mul, RCLike.eNorm_conj]
    calc ‖φ ξ‖ₑ * (‖F ξ‖ₑ * ‖H ξ‖ₑ) ≤ 1 * (‖F ξ‖ₑ * ‖H ξ‖ₑ) := by
          gcongr
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hφ ξ)
      _ = _ := by rw [one_mul]; rfl
  · rw [indicator_of_notMem hξ, hφs ξ hξ, zero_mul, eNorm_zero]

/-- **The smooth frequency split of the pairing.** Same hypotheses as `enorm_pairing_split_le`,
with the sharp ball replaced by a weight `ψ`, `‖ψ‖ ≤ 1`. -/
theorem enorm_pairing_split_smooth_le {gh Wl Wh Q ψ : R3 → ℂ} {D A : Fin 3 → R3 → ℂ}
    (hD : ∀ j ξ, D j ξ = 2 * π * Complex.I * ((ξ j : ℝ) : ℂ) * gh ξ)
    (hQ : ∀ ξ, Q ξ = (Wl ξ + Wh ξ) + 2 * π * Complex.I * ∑ j : Fin 3, ((ξ j : ℝ) : ℂ) * A j ξ)
    (hDA : ∀ j, Integrable fun ξ => conj (D j ξ) * A j ξ)
    (hgW : Integrable fun ξ => conj (gh ξ) * Wl ξ)
    (hψm : AEStronglyMeasurable ψ) (hψ : ∀ ξ, ‖ψ ξ‖ ≤ 1)
    (hgWh : Integrable fun ξ => ψ ξ * (conj (gh ξ) * Wh ξ)) :
    ‖(∑ j : Fin 3, ∫ ξ, conj (D j ξ) * A j ξ) - ∫ ξ, conj (gh ξ) * Wl ξ‖ₑ ≤
      ‖∫ ξ, ψ ξ * (conj (gh ξ) * Q ξ)‖ₑ + ‖∫ ξ, ψ ξ * (conj (gh ξ) * Wh ξ)‖ₑ +
        ∑ j : Fin 3, ‖∫ ξ, (1 - ψ ξ) * (conj (D j ξ) * A j ξ)‖ₑ +
        ‖∫ ξ, (1 - ψ ξ) * (conj (gh ξ) * Wl ξ)‖ₑ := by
  have hw : ∀ {f : R3 → ℂ}, Integrable f → Integrable fun ξ => ψ ξ * f ξ := fun hf =>
    hf.bdd_mul hψm (c := 1) (Eventually.of_forall hψ)
  have hsplit : ∀ {f : R3 → ℂ}, Integrable f →
      ∫ ξ, f ξ = (∫ ξ, ψ ξ * f ξ) + ∫ ξ, (1 - ψ ξ) * f ξ := fun {f} hf => by
    rw [← integral_add (hw hf) ((hf.sub (hw hf)).congr (Eventually.of_forall fun ξ => by
      simp only [Pi.sub_apply]; ring))]
    exact integral_congr_ae (Eventually.of_forall fun ξ => by ring)
  have hw1 : ∀ {f : R3 → ℂ}, Integrable f → Integrable fun ξ => (1 - ψ ξ) * f ξ := fun hf =>
    (hf.sub (hw hf)).congr (Eventually.of_forall fun ξ => by simp only [Pi.sub_apply]; ring)
  -- pointwise low identity
  have hpt : ∀ ξ, (∑ j : Fin 3, ψ ξ * (conj (D j ξ) * A j ξ)) - ψ ξ * (conj (gh ξ) * Wl ξ) =
      -(ψ ξ * (conj (gh ξ) * Q ξ)) + ψ ξ * (conj (gh ξ) * Wh ξ) := fun ξ => by
    simp only [hD, hQ, W12StabEnergyFourier3D.conj_two_pi_I_mul]
    have hs : ∑ j : Fin 3, ψ ξ * (-(2 * π * Complex.I) * ((ξ j : ℝ) : ℂ) * conj (gh ξ) * A j ξ) =
        -(ψ ξ * (conj (gh ξ) * (2 * π * Complex.I * ∑ j : Fin 3, ((ξ j : ℝ) : ℂ) * A j ξ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hs]
    ring
  have hLi : Integrable fun ξ =>
      (∑ j : Fin 3, ψ ξ * (conj (D j ξ) * A j ξ)) - ψ ξ * (conj (gh ξ) * Wl ξ) :=
    (integrable_finsetSum _ fun j _ => hw (hDA j)).sub (hw hgW)
  have hQi : Integrable fun ξ => ψ ξ * (conj (gh ξ) * Q ξ) :=
    (hgWh.sub hLi).congr (Eventually.of_forall fun ξ => by
      simp only [Pi.sub_apply]; rw [hpt ξ]; ring)
  have elow : (∑ j : Fin 3, ∫ ξ, ψ ξ * (conj (D j ξ) * A j ξ)) -
      ∫ ξ, ψ ξ * (conj (gh ξ) * Wl ξ) =
      -(∫ ξ, ψ ξ * (conj (gh ξ) * Q ξ)) + ∫ ξ, ψ ξ * (conj (gh ξ) * Wh ξ) := by
    rw [← integral_finsetSum _ fun j _ => hw (hDA j),
      ← integral_sub (integrable_finsetSum _ fun j _ => hw (hDA j)) (hw hgW),
      ← integral_neg, ← integral_add (f := fun ξ => -(ψ ξ * (conj (gh ξ) * Q ξ))) hQi.neg hgWh]
    exact integral_congr_ae (Eventually.of_forall fun ξ => hpt ξ)
  simp_rw [fun j => hsplit (hDA j), Finset.sum_add_distrib]
  rw [hsplit hgW, show ∀ a b c d : ℂ, (a + b) - (c + d) = (a - c) + (b - d) from
    fun _ _ _ _ => by ring, elow]
  refine (eNorm_add_le _ _).trans ?_
  have : ‖-(∫ ξ, ψ ξ * (conj (gh ξ) * Q ξ)) + ∫ ξ, ψ ξ * (conj (gh ξ) * Wh ξ)‖ₑ ≤
      ‖∫ ξ, ψ ξ * (conj (gh ξ) * Q ξ)‖ₑ + ‖∫ ξ, ψ ξ * (conj (gh ξ) * Wh ξ)‖ₑ := by
    refine (eNorm_add_le _ _).trans ?_
    rw [eNorm_neg]
  refine le_trans (add_le_add this (eNorm_sub_le.trans (add_le_add_left (eNorm_sum_le _ _) _)))
    (le_of_eq ?_)
  ring

section Bound

open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.W12LogRatioTest3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.W12StabEnergy3D
open MathlibExt.Analysis.Scattering.W12StabEnergyFourier3D
open MathlibExt.Analysis.Scattering.W12StabEnergyBound3D

variable {γ₁ γ₂ : R3 → ℝ} {dγ₁ dγ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}
  (hγ₁ : HabConductivityW12 γ₁ dγ₁ c₁ C₁ R) (hγ₂ : HabConductivityW12 γ₂ dγ₂ c₂ C₂ R)

include hγ₁ hγ₂

/-- **SB5d headline: the energy step with the smooth cut.** As `energy_bound`, but the
truncated tail `ŵ^λ` on the low side costs `e^K K ‖habKer‖₁ ε_λ`, with no factor `|B_ρ|^{1/2}`;
the data term is over `|ξ| ≤ 2ρ`. -/
theorem energy_bound_smooth {ρ lam δ : ℝ} (hρ : 0 < ρ) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (hmod : ∀ k : Fin 3, ∀ t ∈ Icc (0 : ℝ) (4 / (2 * π * ρ)),
      ∫⁻ x, ‖dA γ₁ dγ₁ γ₂ dγ₂ (x - t • unitE k) - dA γ₁ dγ₁ γ₂ dγ₂ x‖ₑ ^ 2 ≤
        ENNReal.ofReal δ) :
    ENNReal.ofReal (Real.exp (-energyK c₁ C₁ c₂ C₂) * ∫ x, ‖dA γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2) ≤
      (∫⁻ x, ‖(testG γ₁ γ₂ x : ℂ)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ ξ in closedBall (0 : R3) (2 * ρ),
              ‖habPotHat (habA γ₁ dγ₁) ξ - habPotHat (habA γ₂ dγ₂) ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (Real.exp (energyK c₁ C₁ c₂ C₂) * energyK c₁ C₁ c₂ C₂ * kerL1 *
          epsLam lam (wSq γ₁ dγ₁ γ₂ dγ₂)) +
        3 * ((∫⁻ x, ‖testDG γ₁ dγ₁ γ₂ dγ₂ x‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (3 * δ) ^ (1 / 2 : ℝ)) +
        ((ENNReal.ofReal ((2 * π * ρ) ^ 2))⁻¹ * ∫⁻ x, ‖testDG γ₁ dγ₁ γ₂ dγ₂ x‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (lam * ∫ x, |wSq γ₁ dγ₁ γ₂ dγ₂ x|) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (Real.exp (energyK c₁ C₁ c₂ C₂) * energyK c₁ C₁ c₂ C₂ *
          epsLam lam (wSq γ₁ dγ₁ γ₂ dγ₂)) := by
  set K := energyK c₁ C₁ c₂ C₂ with hKdef
  set w := wSq γ₁ dγ₁ γ₂ dγ₂ with hwdef
  set g := testG γ₁ γ₂ with hgdef
  set G := testDG γ₁ dγ₁ γ₂ dγ₂ with hGdef
  set Δ := dA γ₁ dγ₁ γ₂ dγ₂ with hΔdef
  set ε := epsLam lam w with hεdef
  set B := closedBall (0 : R3) ρ with hBdef
  have hwm : Measurable w := measurable_wSq hγ₁ hγ₂
  have hwi : Integrable w := integrable_wSq hγ₁ hγ₂
  have hgm : Measurable g := measurable_testG hγ₁ hγ₂
  have hgi : Integrable g := integrable_testG hγ₁ hγ₂
  have hg2 : MemLp g 2 volume := memLp_testG hγ₁ hγ₂ 2
  have hGi : Integrable G := integrable_testDG hγ₁ hγ₂
  have hG2 : MemLp G 2 volume := memLp_testDG hγ₁ hγ₂
  have hΔi : Integrable Δ := integrable_dA hγ₁ hγ₂
  have hΔ2 : MemLp Δ 2 volume := memLp_dA hγ₁ hγ₂
  have hgb : ∀ x, |g x| ≤ Real.exp K * K := abs_testG_le hγ₁ hγ₂
  have hloi : Integrable (wLow lam w) := integrable_wLow hwm hwi
  have hlo2 : MemLp (wLow lam w) 2 volume := memLp_wLow hwm hwi hlam
  have hhii : Integrable (wHigh lam w) := integrable_wHigh hwm hwi
  have hgC : Integrable fun x => (g x : ℂ) := hgi.ofReal
  have hgC2 : MemLp (fun x => (g x : ℂ)) 2 volume := hg2.ofReal
  have hGj : ∀ j : Fin 3, Integrable fun x => ((inner ℝ (G x) (unitE j) : ℝ) : ℂ) := fun j =>
    (hGi.inner_const (unitE j)).ofReal
  have hGj2 : ∀ j : Fin 3, MemLp (fun x => ((inner ℝ (G x) (unitE j) : ℝ) : ℂ)) 2 volume :=
    fun j => (hG2.inner_const (unitE j)).ofReal
  have hΔj : ∀ j : Fin 3, Integrable fun x => ((inner ℝ (Δ x) (unitE j) : ℝ) : ℂ) := fun j =>
    (hΔi.inner_const (unitE j)).ofReal
  have hΔj2 : ∀ j : Fin 3, MemLp (fun x => ((inner ℝ (Δ x) (unitE j) : ℝ) : ℂ)) 2 volume :=
    fun j => (hΔ2.inner_const (unitE j)).ofReal
  have hloC : Integrable fun x => (wLow lam w x : ℂ) := hloi.ofReal
  have hloC2 : MemLp (fun x => (wLow lam w x : ℂ)) 2 volume := hlo2.ofReal
  have hhiC : Integrable fun x => (wHigh lam w x : ℂ) := hhii.ofReal
  set gh := 𝓕 (fun x => (g x : ℂ)) with hghdef
  set D : Fin 3 → R3 → ℂ := fun j => 𝓕 (fun x => ((inner ℝ (G x) (unitE j) : ℝ) : ℂ)) with hDdef
  set A : Fin 3 → R3 → ℂ := fun j => 𝓕 (fun x => ((inner ℝ (Δ x) (unitE j) : ℝ) : ℂ)) with hAdef
  set Wl := 𝓕 (fun x => (wLow lam w x : ℂ)) with hWldef
  set Wh := 𝓕 (fun x => (wHigh lam w x : ℂ)) with hWhdef
  set Q : R3 → ℂ := fun ξ => habPotHat (habA γ₁ dγ₁) ξ - habPotHat (habA γ₂ dγ₂) ξ with hQdef
  -- Step 1: SB5a
  have h1 := sq_norm_dA_le_pairing hγ₁ hγ₂
  -- Step 2: truncation
  have h2 := integral_mul_eq_wLow_add_wHigh (lam := lam) hwm hwi hgm hgb
  -- Step 3: coordinates
  have hprod : ∀ j : Fin 3, Integrable fun x => inner ℝ (G x) (unitE j) * inner ℝ (Δ x) (unitE j) :=
    fun j => HabermanBrownProduct3D.integrable_mul_of_memLp_two (hG2.inner_const _)
      (hΔ2.inner_const _)
  have h3 : ∫ x, inner ℝ (G x) (Δ x) =
      ∑ j : Fin 3, ∫ x, inner ℝ (G x) (unitE j) * inner ℝ (Δ x) (unitE j) := by
    rw [← integral_finsetSum _ fun j _ => hprod j]
    exact integral_congr_ae (Eventually.of_forall fun x => inner_eq_sum_coord _ _)
  -- Step 4: Plancherel
  have h4 : ∀ j : Fin 3, ((∫ x, inner ℝ (G x) (unitE j) * inner ℝ (Δ x) (unitE j) : ℝ) : ℂ) =
      ∫ ξ, conj (D j ξ) * A j ξ := fun j =>
    ofReal_integral_mul_eq_fourier (hGi.inner_const _) (hG2.inner_const _) (hΔi.inner_const _)
      (hΔ2.inner_const _)
  have h5 : ((∫ x, wLow lam w x * g x : ℝ) : ℂ) = ∫ ξ, conj (gh ξ) * Wl ξ := by
    rw [← ofReal_integral_mul_eq_fourier hgi hg2 hloi hlo2]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  set P : ℝ := (∫ x, inner ℝ (G x) (Δ x)) - ∫ x, w x * g x with hPdef
  have hP : (P : ℂ) = ((∑ j : Fin 3, ∫ ξ, conj (D j ξ) * A j ξ) - ∫ ξ, conj (gh ξ) * Wl ξ) -
      ((∫ x, wHigh lam w x * g x : ℝ) : ℂ) := by
    rw [hPdef, h3, h2]
    push_cast
    simp only [← h4, h5]
    ring
  -- Step 5: the split
  have hD : ∀ j ξ, D j ξ = 2 * π * Complex.I * ((ξ j : ℝ) : ℂ) * gh ξ := fun j ξ => by
    simp only [hDdef, hghdef]
    rw [fourier_inner_weakGrad (hasWeakGrad_testG hγ₁ hγ₂) hgi hGi (testG_out hγ₁ hγ₂)
      (testDG_out hγ₁ hγ₂), inner_unitE_left]
  have hWsum : ∀ ξ, 𝓕 (fun x => (w x : ℂ)) ξ = Wl ξ + Wh ξ := fun ξ => by
    simp only [hWldef, hWhdef, fourier_eq_integral_planeWave]
    rw [← integral_add (integrable_planeWave_mul hloC ξ) (integrable_planeWave_mul hhiC ξ)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← mul_add, ← Complex.ofReal_add, wLow_add_wHigh]
  have hQ : ∀ ξ, Q ξ = (Wl ξ + Wh ξ) + 2 * π * Complex.I * ∑ j : Fin 3, ((ξ j : ℝ) : ℂ) * A j ξ :=
    fun ξ => by
      show habPotHat (habA γ₁ dγ₁) ξ - habPotHat (habA γ₂ dγ₂) ξ = _
      rw [habPotHat_sub_eq hγ₁.integrable_habA hγ₁.integrable_norm_habA_sq
        hγ₂.integrable_habA hγ₂.integrable_norm_habA_sq ξ, ← hWsum ξ]
      rfl
  have hDm : ∀ j, MemLp (D j) 2 volume := fun j => memLp_fourier (hGj j) (hGj2 j)
  have hAm : ∀ j, MemLp (A j) 2 volume := fun j => memLp_fourier (hΔj j) (hΔj2 j)
  have hghm : MemLp gh 2 volume := memLp_fourier hgC hgC2
  have hWlm : MemLp Wl 2 volume := memLp_fourier hloC hloC2
  have hψm : AEStronglyMeasurable (cutPsi ρ) := continuous_cutPsi.aestronglyMeasurable
  have hgWh : Integrable fun ξ => cutPsi ρ ξ * (conj (gh ξ) * Wh ξ) := by
    refine (integrable_cutPsi hρ).mul_bdd ?_ (c := (∫ x, ‖(g x : ℂ)‖) * ∫ x, ‖(wHigh lam w x : ℂ)‖)
      (Eventually.of_forall fun ξ => ?_)
    · exact ((W12LowPiecesHS3D.continuous_fourier_of_integrable hgC).star.mul
        (W12LowPiecesHS3D.continuous_fourier_of_integrable hhiC)).aestronglyMeasurable
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (W12LowPiecesHS3D.norm_fourier_le _ _)
        (W12LowPiecesHS3D.norm_fourier_le _ _) (norm_nonneg _)
        (integral_nonneg fun _ => norm_nonneg _)
  have hsplit := enorm_pairing_split_smooth_le (gh := gh) (Wl := Wl) (Wh := Wh) (Q := Q) (D := D)
    (A := A) (ψ := cutPsi ρ) hD hQ (fun j => integrable_conj_mul (hDm j) (hAm j))
    (integrable_conj_mul hghm hWlm) hψm (norm_cutPsi_le (ρ := ρ)) hgWh
  -- Step 6: the four bounds
  have hmeasF : ∀ {f : R3 → ℂ}, Integrable f → ∀ s : Set R3, AEMeasurable (𝓕 f) (volume.restrict s) :=
    fun hf s => (measurable_fourier hf).aemeasurable
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hgh_le : ∀ s : Set R3, ∫⁻ ξ in s, ‖gh ξ‖ₑ ^ 2 ≤ ∫⁻ x, ‖(g x : ℂ)‖ₑ ^ 2 := fun s =>
    (setLIntegral_le_lintegral _ _).trans_eq (W12LowPiecesHS3D.lintegral_fourier_sq hgC hgC2)
  have hcoord : ∀ (V : R3) (j : Fin 3), ‖((inner ℝ V (unitE j) : ℝ) : ℂ)‖ₑ ≤ ‖V‖ₑ := by
    intro V j
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ((abs_real_inner_le_norm _ _).trans ?_)
    rw [show ‖unitE j‖ = 1 by simp [unitE], mul_one]
  have hD_le : ∀ j (s : Set R3), ∫⁻ ξ in s, ‖D j ξ‖ₑ ^ 2 ≤ ∫⁻ x, ‖G x‖ₑ ^ 2 := fun j s =>
    (setLIntegral_le_lintegral _ _).trans ((W12LowPiecesHS3D.lintegral_fourier_sq (hGj j)
      (hGj2 j)).trans_le (lintegral_mono fun x => by gcongr; exact hcoord _ j))
  have hQm : Measurable Q := by
    have : Q = fun ξ => (Wl ξ + Wh ξ) + 2 * π * Complex.I * ∑ j : Fin 3, ((ξ j : ℝ) : ℂ) * A j ξ :=
      funext hQ
    rw [this]
    refine ((measurable_fourier hloC).add (measurable_fourier hhiC)).add
      (measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_))
    exact (Complex.measurable_ofReal.comp ((continuous_apply j).comp
      (PiLp.continuous_ofLp 2 _)).measurable).mul (measurable_fourier (hΔj j))
  have hWh_le : ∀ ξ, ‖Wh ξ‖ ≤ ε := fun ξ => by
    refine (Real.norm_fourier_le_integral_norm _ _).trans (le_of_eq ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, hεdef, epsLam]
  have hε0 : 0 ≤ ε := integral_nonneg fun x => abs_nonneg _
  -- (a) the data term on `|ξ| ≤ 2ρ`
  have hlow : ‖∫ ξ, cutPsi ρ ξ * (conj (gh ξ) * Q ξ)‖ₑ ≤
      (∫⁻ x, ‖(g x : ℂ)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
        (∫⁻ ξ in closedBall (0 : R3) (2 * ρ), ‖Q ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    refine (enorm_integral_weight_conj_mul_le _ measurableSet_closedBall (norm_cutPsi_le (ρ := ρ))
      (fun ξ hξ => cutPsi_eq_zero hρ (by
        rw [mem_closedBall, dist_zero_right, not_le] at hξ; exact hξ))
      (hmeasF hgC _) hQm.aemeasurable).trans ?_
    exact mul_le_mul' (ENNReal.rpow_le_rpow (hgh_le _) hhalf) le_rfl
  -- (a') the truncated tail on the low side, through the kernel
  have hlowW : ‖∫ ξ, cutPsi ρ ξ * (conj (gh ξ) * Wh ξ)‖ₑ ≤ ENNReal.ofReal (Real.exp K * K * kerL1 * ε) := by
    have h := norm_integral_cutPsi_conj_mul_le hρ hgC (M := Real.exp K * K)
      (fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hgb x) hhiC
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (h.trans (le_of_eq ?_))
    simp only [Complex.norm_real, Real.norm_eq_abs, hεdef, epsLam]
  have h1ψ : ∀ ξ, ξ ∉ Bᶜ → 1 - cutPsi ρ ξ = 0 := fun ξ hξ => by
    rw [notMem_compl_iff, hBdef, mem_closedBall, dist_zero_right] at hξ
    rw [cutPsi_eq_one hρ hξ, sub_self]
  -- (b) high frequencies of `Δa`
  have hmodj : ∀ j k, ∀ t ∈ Icc (0 : ℝ) (4 / (2 * π * ρ)),
      ∫⁻ x, ‖((inner ℝ (Δ (x - t • unitE k)) (unitE j) : ℝ) : ℂ) -
        ((inner ℝ (Δ x) (unitE j) : ℝ) : ℂ)‖ₑ ^ 2 ≤ ENNReal.ofReal δ := fun j k t ht =>
    (lintegral_mono fun x => by
      gcongr
      rw [← Complex.ofReal_sub, ← inner_sub_left]
      exact hcoord _ j).trans (hmod k t ht)
  have hhighA : ∀ j, ‖∫ ξ, (1 - cutPsi ρ ξ) * (conj (D j ξ) * A j ξ)‖ₑ ≤
      (∫⁻ x, ‖G x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal (3 * δ) ^ (1 / 2 : ℝ) := fun j => by
    refine (enorm_integral_weight_conj_mul_le Bᶜ measurableSet_closedBall.compl (norm_one_sub_cutPsi_le (ρ := ρ)) h1ψ
      (hmeasF (hGj j) _) (hmeasF (hΔj j) _)).trans ?_
    refine mul_le_mul' (ENNReal.rpow_le_rpow (hD_le j _) hhalf)
      (ENNReal.rpow_le_rpow ((lintegral_mono_set fun ξ hξ => ?_).trans
        (lintegral_high_fourier_le_k (hΔj j) (hΔj2 j) hδ hρ (hmodj j))) hhalf)
    have : ρ < ‖ξ‖ := by simpa [hBdef, mem_closedBall, dist_zero_right] using hξ
    exact this.le
  have hhighA' : ∑ j : Fin 3, ‖∫ ξ, (1 - cutPsi ρ ξ) * (conj (D j ξ) * A j ξ)‖ₑ ≤
      3 * ((∫⁻ x, ‖G x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal (3 * δ) ^ (1 / 2 : ℝ)) := by
    refine (Finset.sum_le_sum fun j _ => hhighA j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  -- (c) high frequencies of `w_λ`
  have hc0 : ENNReal.ofReal ((2 * π * ρ) ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hbes := lintegral_high_fourier_le_grad (hasWeakGrad_testG hγ₁ hγ₂) hgi hGi hG2
    (testG_out hγ₁ hγ₂) (testDG_out hγ₁ hγ₂) hρ.le
  have hgh_high : ∫⁻ ξ in Bᶜ, ‖gh ξ‖ₑ ^ 2 ≤
      (ENNReal.ofReal ((2 * π * ρ) ^ 2))⁻¹ * ∫⁻ x, ‖G x‖ₑ ^ 2 := by
    calc ∫⁻ ξ in Bᶜ, ‖gh ξ‖ₑ ^ 2 = (ENNReal.ofReal ((2 * π * ρ) ^ 2))⁻¹ *
          (ENNReal.ofReal ((2 * π * ρ) ^ 2) * ∫⁻ ξ in Bᶜ, ‖gh ξ‖ₑ ^ 2) :=
          (ENNReal.inv_mul_cancel_left hc0 ENNReal.ofReal_ne_top).symm
      _ ≤ _ := mul_le_mul' le_rfl hbes
  have hWl_le : ∫⁻ ξ in Bᶜ, ‖Wl ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (lam * ∫ x, |w x|) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [W12LowPiecesHS3D.lintegral_fourier_sq hloC hloC2, W12MollifiedRates3D.lintegral_enorm_sq_eq
      hloC2]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (integral_sq_wLow_le hwi hlam))
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hhighW : ‖∫ ξ, (1 - cutPsi ρ ξ) * (conj (gh ξ) * Wl ξ)‖ₑ ≤
      ((ENNReal.ofReal ((2 * π * ρ) ^ 2))⁻¹ * ∫⁻ x, ‖G x‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (lam * ∫ x, |w x|) ^ (1 / 2 : ℝ) := by
    refine (enorm_integral_weight_conj_mul_le Bᶜ measurableSet_closedBall.compl (norm_one_sub_cutPsi_le (ρ := ρ)) h1ψ
      (hmeasF hgC _) (hmeasF hloC _)).trans ?_
    exact mul_le_mul' (ENNReal.rpow_le_rpow hgh_high hhalf) (ENNReal.rpow_le_rpow hWl_le hhalf)
  -- (d) the truncated tail
  have htail : ‖((∫ x, wHigh lam w x * g x : ℝ) : ℂ)‖ₑ ≤
      ENNReal.ofReal (Real.exp K * K * ε) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ((abs_integral_wHigh_mul_le hwm hwi hgb).trans (le_of_eq ?_))
    rw [hεdef, epsLam]
  -- assembly
  have hfin : ENNReal.ofReal (Real.exp (-K) * ∫ x, ‖Δ x‖ ^ 2) ≤ ‖(P : ℂ)‖ₑ :=
    (ENNReal.ofReal_le_ofReal h1).trans (ofReal_le_enorm P)
  refine hfin.trans ?_
  rw [hP]
  refine (eNorm_sub_le).trans ?_
  refine add_le_add ((hsplit.trans (add_le_add (add_le_add (add_le_add hlow hlowW) hhighA')
    hhighW))) htail

end Bound

end MathlibExt.Analysis.Scattering.W12StabEnergySmooth3D
