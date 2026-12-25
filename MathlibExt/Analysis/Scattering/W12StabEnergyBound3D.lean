/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabEnergyFourier3D

/-!
# The energy step, assembled (SB5c)

CAL-STAB-ROUGH-W12-3D, rung SB5c (paper `PAPER_STABILITY.md` §4.7 / Q9, route of
`sb5/HANDOFF_SB5.md`). For `γ₁, γ₂ ∈ W^{1,2}` in Haberman's setting (`HabConductivityW12`),
`aᵢ = ∇ ½ log γᵢ`, `Δa = a₁ − a₂ = ∇(f₁ − f₂)`, `w = |a₁|² − |a₂|²`, the Alessandrini test
`g = e^S d` and its weak gradient `∇g`:

`energy_bound` (headline): for `ρ > 0`, `λ ≥ 0`, and a translation modulus `δ` of `Δa` at the
scales `t ≤ 4/(2πρ)`,

`e^{-K} ‖Δa‖₂² ≤ ‖g‖₂ (‖q̂₁ − q̂₂‖_{L²(|ξ|≤ρ)} + (ε_λ² |B_ρ|)^{1/2}) + 3 ‖∇g‖₂ (3δ)^{1/2}
  + ((2πρ)⁻² ‖∇g‖₂²)^{1/2} (λ ‖w‖₁)^{1/2} + e^K K ε_λ`,

`ε_λ = ∫_{|w|>λ} |w|`, all in `ℝ≥0∞` (norms as `(∫⁻ ‖·‖ₑ²)^{1/2}`). The only data-dependent
term is the low-frequency ball integral of `q̂₁ − q̂₂ = habPotHat a₁ − habPotHat a₂`; SB2's
`lintegral_closedBall_sq_le_of_link` bounds it for the limit symbol `limSym` after `ξ ↦ −2πξ`
(`W12CalderonCapstone3D.symK_lim_eq_habPotHat`). The other terms are explicit in `ρ, λ, δ` and
the `L²` sizes of `a₁, a₂` (`lintegral_testG_sq_le`, `lintegral_testDG_sq_le`).

Route: SB5a's exact identity, Plancherel for each piece (SB5b), the split at `|ξ| = ρ`, and on the
high side Bessel (`|ξ| > ρ`) for `ĝ` and the translation-average tail for `Δa`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabEnergyBound3D

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal FourierTransform ComplexConjugate Real

open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.W12LogRatioTest3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.W12StabEnergy3D
open MathlibExt.Analysis.Scattering.W12StabEnergyFourier3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `ε_λ = ∫_{|w| > λ} |w|`. -/
def epsLam (lam : ℝ) (w : R3 → ℝ) : ℝ := ∫ x, |wHigh lam w x|

theorem inner_eq_sum_coord (u v : R3) :
    inner ℝ u v = ∑ j : Fin 3, inner ℝ u (unitE j) * inner ℝ v (unitE j) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    mul_comm]
  congr 1
  rw [real_inner_comm]
  exact (inner_unitE_left j v).symm

theorem ofReal_le_enorm (r : ℝ) : ENNReal.ofReal r ≤ ‖(r : ℂ)‖ₑ := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self r)

theorem memLp_fourier {f : R3 → ℂ} (hf : Integrable f) (hf2 : MemLp f 2 volume) :
    MemLp (𝓕 f) 2 volume :=
  FourierPlancherelL1L2.memLp_two_fourier hf hf2

theorem integrable_conj_mul {F H : R3 → ℂ} (hF : MemLp F 2 volume) (hH : MemLp H 2 volume) :
    Integrable fun ξ => conj (F ξ) * H ξ :=
  MemLp.integrable_mul (p := 2) (q := 2) hF.star hH

theorem measurable_fourier {f : R3 → ℂ} (hf : Integrable f) : Measurable (𝓕 f) :=
  (W12LowPiecesHS3D.continuous_fourier_of_integrable hf).measurable

section Bound

variable {γ₁ γ₂ : R3 → ℝ} {dγ₁ dγ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}
  (hγ₁ : HabConductivityW12 γ₁ dγ₁ c₁ C₁ R) (hγ₂ : HabConductivityW12 γ₂ dγ₂ c₂ C₂ R)

include hγ₁ hγ₂

/-- **SB5c headline: the energy step.** -/
theorem energy_bound {ρ lam δ : ℝ} (hρ : 0 < ρ) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (hmod : ∀ k : Fin 3, ∀ t ∈ Icc (0 : ℝ) (4 / (2 * π * ρ)),
      ∫⁻ x, ‖dA γ₁ dγ₁ γ₂ dγ₂ (x - t • unitE k) - dA γ₁ dγ₁ γ₂ dγ₂ x‖ₑ ^ 2 ≤
        ENNReal.ofReal δ) :
    ENNReal.ofReal (Real.exp (-energyK c₁ C₁ c₂ C₂) * ∫ x, ‖dA γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2) ≤
      (∫⁻ x, ‖(testG γ₁ γ₂ x : ℂ)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
          ((∫⁻ ξ in closedBall (0 : R3) ρ,
              ‖habPotHat (habA γ₁ dγ₁) ξ - habPotHat (habA γ₂ dγ₂) ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) +
            (ENNReal.ofReal (epsLam lam (wSq γ₁ dγ₁ γ₂ dγ₂) ^ 2) *
              volume (closedBall (0 : R3) ρ)) ^ (1 / 2 : ℝ)) +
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
  have hsplit := enorm_pairing_split_le (gh := gh) (Wl := Wl) (Wh := Wh) (Q := Q) (D := D)
    (A := A) ρ hD hQ (fun j => integrable_conj_mul (hDm j) (hAm j)) (integrable_conj_mul hghm hWlm)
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
  -- (a) low frequencies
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
  have hlow : ‖∫ ξ in B, conj (gh ξ) * (Q ξ - Wh ξ)‖ₑ ≤
      (∫⁻ x, ‖(g x : ℂ)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
        ((∫⁻ ξ in B, ‖Q ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) +
          (ENNReal.ofReal (ε ^ 2) * volume B) ^ (1 / 2 : ℝ)) := by
    refine (enorm_setIntegral_conj_mul_le B (hmeasF hgC B)
      (hQm.sub (measurable_fourier hhiC)).aemeasurable).trans ?_
    refine mul_le_mul' (ENNReal.rpow_le_rpow (hgh_le B) hhalf) ?_
    have hp := ENNReal.lintegral_Lp_add_le (μ := volume.restrict B) (p := 2)
      (f := fun ξ => ‖Q ξ‖ₑ) (g := fun ξ => ‖Wh ξ‖ₑ) hQm.eNorm.aemeasurable
      (measurable_fourier hhiC).eNorm.aemeasurable (by norm_num)
    have hp' : (∫⁻ ξ in B, (‖Q ξ‖ₑ + ‖Wh ξ‖ₑ) ^ 2) ^ (1 / 2 : ℝ) ≤
        (∫⁻ ξ in B, ‖Q ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) + (∫⁻ ξ in B, ‖Wh ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
      simpa only [ENNReal.rpow_two, Pi.add_apply] using hp
    have hWhB : ∫⁻ ξ in B, ‖Wh ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (ε ^ 2) * volume B :=
      calc ∫⁻ ξ in B, ‖Wh ξ‖ₑ ^ 2 ≤ ∫⁻ _ in B, ENNReal.ofReal (ε ^ 2) := by
            refine lintegral_mono fun ξ => ?_
            rw [enorm_sq_eq_ofReal]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hWh_le ξ) 2)
        _ = ENNReal.ofReal (ε ^ 2) * volume B := setLIntegral_const _ _
    refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun ξ => ?_) hhalf)
      (hp'.trans (add_le_add_right (ENNReal.rpow_le_rpow hWhB hhalf) _))
    exact pow_le_pow_left₀ zero_le eNorm_sub_le 2
  -- (b) high frequencies of `Δa`
  have hmodj : ∀ j k, ∀ t ∈ Icc (0 : ℝ) (4 / (2 * π * ρ)),
      ∫⁻ x, ‖((inner ℝ (Δ (x - t • unitE k)) (unitE j) : ℝ) : ℂ) -
        ((inner ℝ (Δ x) (unitE j) : ℝ) : ℂ)‖ₑ ^ 2 ≤ ENNReal.ofReal δ := fun j k t ht =>
    (lintegral_mono fun x => by
      gcongr
      rw [← Complex.ofReal_sub, ← inner_sub_left]
      exact hcoord _ j).trans (hmod k t ht)
  have hhighA : ∀ j, ‖∫ ξ in Bᶜ, conj (D j ξ) * A j ξ‖ₑ ≤
      (∫⁻ x, ‖G x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal (3 * δ) ^ (1 / 2 : ℝ) := fun j => by
    refine (enorm_setIntegral_conj_mul_le Bᶜ (hmeasF (hGj j) _) (hmeasF (hΔj j) _)).trans ?_
    refine mul_le_mul' (ENNReal.rpow_le_rpow (hD_le j _) hhalf)
      (ENNReal.rpow_le_rpow ((lintegral_mono_set fun ξ hξ => ?_).trans
        (lintegral_high_fourier_le_k (hΔj j) (hΔj2 j) hδ hρ (hmodj j))) hhalf)
    have : ρ < ‖ξ‖ := by simpa [hBdef, mem_closedBall, dist_zero_right] using hξ
    exact this.le
  have hhighA' : ∑ j : Fin 3, ‖∫ ξ in Bᶜ, conj (D j ξ) * A j ξ‖ₑ ≤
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
  have hhighW : ‖∫ ξ in Bᶜ, conj (gh ξ) * Wl ξ‖ₑ ≤
      ((ENNReal.ofReal ((2 * π * ρ) ^ 2))⁻¹ * ∫⁻ x, ‖G x‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (lam * ∫ x, |w x|) ^ (1 / 2 : ℝ) := by
    refine (enorm_setIntegral_conj_mul_le Bᶜ (hmeasF hgC _) (hmeasF hloC _)).trans ?_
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
  refine add_le_add ((hsplit.trans (add_le_add (add_le_add hlow hhighA') hhighW))) htail

/-- Size of the test function: `∫ |g|² ≤ (e^K K)² |B_R|`. -/
theorem lintegral_testG_sq_le :
    ∫⁻ x, ‖(testG γ₁ γ₂ x : ℂ)‖ₑ ^ 2 ≤
      ENNReal.ofReal ((Real.exp (energyK c₁ C₁ c₂ C₂) * energyK c₁ C₁ c₂ C₂) ^ 2) *
        volume (closedBall (0 : R3) R) := by
  rw [← lintegral_indicator_const measurableSet_closedBall]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ closedBall (0 : R3) R
  · rw [indicator_of_mem hx, enorm_sq_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (abs_testG_le hγ₁ hγ₂ x) 2)
  · have hx' : R < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx
    rw [indicator_of_notMem hx, testG_out hγ₁ hγ₂ x hx']
    simp

/-- Size of the test gradient: `∫ |∇g|² ≤ 2 (e^K (K+1))² (∫ |a₁|² + ∫ |a₂|²)`. -/
theorem lintegral_testDG_sq_le :
    ∫⁻ x, ‖testDG γ₁ dγ₁ γ₂ dγ₂ x‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * (Real.exp (energyK c₁ C₁ c₂ C₂) * (energyK c₁ C₁ c₂ C₂ + 1)) ^ 2) *
        ((∫⁻ x, ‖habA γ₁ dγ₁ x‖ₑ ^ 2) + ∫⁻ x, ‖habA γ₂ dγ₂ x‖ₑ ^ 2) := by
  set M := Real.exp (energyK c₁ C₁ c₂ C₂) * (energyK c₁ C₁ c₂ C₂ + 1)
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le
    (add_nonneg (energyK_nonneg _ _ _ _) zero_le_one)
  rw [← lintegral_add_left' (hγ₁.measurable_habA.eNorm.pow_const 2).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  have h := norm_testDG_le (c₁ := c₁) (C₁ := C₁) (c₂ := c₂) (C₂ := C₂) hγ₁ hγ₂ x
  have ha := norm_nonneg (habA γ₁ dγ₁ x)
  have hb := norm_nonneg (habA γ₂ dγ₂ x)
  have key : ‖testDG γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2 ≤
      2 * M ^ 2 * (‖habA γ₁ dγ₁ x‖ ^ 2 + ‖habA γ₂ dγ₂ x‖ ^ 2) := by
    have h2 : ‖testDG γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2 ≤ (M * (‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [sq_nonneg (‖habA γ₁ dγ₁ x‖ - ‖habA γ₂ dγ₂ x‖), sq_nonneg M]
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_pow hb, ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal key

end Bound

end MathlibExt.Analysis.Scattering.W12StabEnergyBound3D
