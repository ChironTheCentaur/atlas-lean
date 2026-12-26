/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeCurl3D

/-!
# The gauge step from Haberman's class: `habGauge_spec` (MS8 rung G6c)

Rung G6c of MS8 (`haberman-mag-stab-3d/ms8/HANDOFF_MS8.md` §1), the end of Step 5. Wording:
Theorem A is **possibly new**; this file packages the gauge step, it does not prove the theorem.

`HabMagClass` fixes `A` only a.e. (`L³`, zero a.e. off `closedBall 0 (1/2)`), while G6a/G6b want a
measurable field that vanishes pointwise. So:
* `habCleanA A = 1_{closedBall 0 (1/2)} · mk A`, `MagPot.clean`; `HabMagClass.clean_ae`,
  `measurable_clean`, `clean_eq_zero`, `memLp_clean` (every `p ≤ 3`), `integrable_clean`;
* nothing downstream sees the representative: `magForm_congr_A`, `magDataErrLe_congr`,
  `fourier_congr_ae`, `curlHm1Sq_congr_ae`, `slobNorm_congr_ae`, `HabMagClass.slobNorm_clean`;
* `habGaugeP P₁ P₂ S = habGauge P₂.clean S (A₁ − A₂)` and **`habGauge_spec`**: data error `δ`
  kept, curl data kept, `‖A₁ − A₂'‖²_{L²} ≤ C (2 curlHm1Sq (A₁ − A₂) + η)`, `A₂'` measurable and
  zero off `closedBall 0 (4/5)`; `habGaugeP_ms7`: the MS7 hypotheses on `A₁ − A₂'`.
The bound `slobNorm σ A₂'` is `exists_slobNorm_habGauge_A_le` (G6a) with `slobNorm_clean`.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff FourierTransform
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

/-! ## A pointwise representative of `A` -/

open Classical in
/-- The representative `1_{closedBall 0 (1/2)} · mk A` of `A` (`A` itself if not a.e.
measurable). -/
def habCleanA (A : R3 → ℝ) : R3 → ℝ :=
  if h : AEStronglyMeasurable A volume then (closedBall (0 : R3) (1 / 2)).indicator (h.mk A)
  else A

/-- `P` with `A` replaced by its representative; `q` unchanged. -/
def MagPot.clean (P : MagPot) : MagPot := ⟨fun j => habCleanA (P.A j), P.g0, P.g⟩

theorem measurable_habCleanA {A : R3 → ℝ} (hA : AEStronglyMeasurable A volume) :
    Measurable (habCleanA A) := by
  unfold habCleanA
  split_ifs with h
  swap; · exact absurd hA h
  exact hA.stronglyMeasurable_mk.measurable.indicator measurableSet_closedBall

theorem habCleanA_eq_zero {A : R3 → ℝ} (hA : AEStronglyMeasurable A volume) {x : R3}
    (hx : 1 / 2 < ‖x‖) : habCleanA A x = 0 := by
  unfold habCleanA
  split_ifs with h
  swap; · exact absurd hA h
  exact indicator_of_notMem (by simpa [mem_closedBall_zero_iff, not_le] using hx) _

theorem habCleanA_ae {A : R3 → ℝ} (hA : AEStronglyMeasurable A volume)
    (hz : ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (1 / 2) → A x = 0) :
    habCleanA A =ᵐ[volume] A := by
  unfold habCleanA
  split_ifs with h
  swap; · exact absurd hA h
  filter_upwards [hA.ae_eq_mk, hz] with x h1 h2
  by_cases hx : x ∈ closedBall (0 : R3) (1 / 2)
  · rw [indicator_of_mem hx, ← h1]
  · rw [indicator_of_notMem hx, h2 hx]

/-! ## Everything downstream sees only the a.e. class of `A` -/

theorem magForm_congr_A {P P' : MagPot} (hA : ∀ j, P.A j =ᵐ[volume] P'.A j)
    (hg0 : P.g0 = P'.g0) (hg : P.g = P'.g) : magForm P = magForm P' := by
  funext u G w Gw
  unfold magForm
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_all_iff.mpr hA] with x hx
  simp only [magIntegrand, hx, hg0, hg]

theorem magDataErrLe_congr {P₁ P₁' P₂ P₂' : MagPot} (h₁ : magForm P₁ = magForm P₁')
    (h₂ : magForm P₂ = magForm P₂') (δ : ℝ) : MagDataErrLe P₁ P₂ δ ↔ MagDataErrLe P₁' P₂' δ := by
  simp only [MagDataErrLe, IsMagSolB, h₁, h₂]

theorem fourier_congr_ae {f g : R3 → ℂ} (h : f =ᵐ[volume] g) : 𝓕 f = 𝓕 g := by
  funext k
  simp only [Real.fourier_eq]
  exact integral_congr_ae (h.mono fun x hx => by simp [hx])

theorem curlHm1Sq_congr_ae {H H' : Fin 3 → R3 → ℝ} (h : ∀ j, H j =ᵐ[volume] H' j) :
    curlHm1Sq H = curlHm1Sq H' := by
  have e : ∀ j, 𝓕 (fun x => (H j x : ℂ)) = 𝓕 (fun x => (H' j x : ℂ)) := fun j =>
    fourier_congr_ae ((h j).mono fun x hx => by simp [hx])
  simp only [curlHm1Sq, e]

theorem slobNorm_congr_ae {f g : R3 → ℂ} (h : f =ᵐ[volume] g) (s : ℝ) :
    slobNorm s f = slobNorm s g := by
  unfold slobNorm
  rw [eLpNorm_congr_ae h]
  congr 2
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hx, hy]

/-! ## The representative of a potential in Haberman's class -/

section Class

variable {ε₀ s t M : ℝ} {P : MagPot}

theorem HabMagClass.clean_ae (h : HabMagClass ε₀ s t M P) (j : Fin 3) :
    P.clean.A j =ᵐ[volume] P.A j :=
  habCleanA_ae (h.1 j).aestronglyMeasurable (h.2.1 j)

theorem HabMagClass.measurable_clean (h : HabMagClass ε₀ s t M P) (j : Fin 3) :
    Measurable (P.clean.A j) :=
  measurable_habCleanA (h.1 j).aestronglyMeasurable

theorem HabMagClass.clean_eq_zero (h : HabMagClass ε₀ s t M P) (j : Fin 3) {x : R3}
    (hx : 1 / 2 < ‖x‖) : P.clean.A j x = 0 :=
  habCleanA_eq_zero (h.1 j).aestronglyMeasurable hx

theorem HabMagClass.magForm_clean (h : HabMagClass ε₀ s t M P) : magForm P.clean = magForm P :=
  magForm_congr_A h.clean_ae rfl rfl

theorem HabMagClass.memLp_clean (h : HabMagClass ε₀ s t M P) {p : ℝ≥0∞} (hp : p ≤ 3)
    (j : Fin 3) : MemLp (P.clean.A j) p volume :=
  (MemLp.ae_eq (h.clean_ae j).symm (h.1 j)).mono_exponent_of_measure_support_ne_top
    (s := closedBall (0 : R3) (1 / 2))
    (fun x hx => h.clean_eq_zero j (by simpa [mem_closedBall_zero_iff, not_le] using hx))
    measure_closedBall_lt_top.ne hp

theorem HabMagClass.integrable_clean (h : HabMagClass ε₀ s t M P) (j : Fin 3) :
    Integrable (P.clean.A j) :=
  memLp_one_iff_integrable.mp (h.memLp_clean (by norm_num) j)

theorem HabMagClass.slobNorm_clean (h : HabMagClass ε₀ s t M P) (σ : ℝ) (j : Fin 3) :
    slobNorm σ (fun x => (P.clean.A j x : ℂ)) = slobNorm σ (fun x => (P.A j x : ℂ)) :=
  slobNorm_congr_ae ((h.clean_ae j).mono fun x hx => by simp [hx]) σ

end Class

/-! ## The gauge step -/

/-- `H = A₁ − A₂` on the representatives. -/
def habDiff (P₁ P₂ : MagPot) : Fin 3 → R3 → ℝ := fun j x => P₁.clean.A j x - P₂.clean.A j x

/-- The gauged second potential `P₂' = (A₂ + ∇ψ, q₂)`, `ψ = habGaugeR S (A₁ − A₂)`. -/
def habGaugeP (P₁ P₂ : MagPot) (S : Finset ℤ) : MagPot := habGauge P₂.clean S (habDiff P₁ P₂)

theorem habGaugeP_A_sub (P₁ P₂ : MagPot) (S : Finset ℤ) (j : Fin 3) (x : R3) :
    P₁.clean.A j x - (habGaugeP P₁ P₂ S).A j x =
      habDiff P₁ P₂ j x - pdR j (habGaugeR S (habDiff P₁ P₂)) x := by
  simp only [habGaugeP, habGauge_A, habDiff]
  ring

/-- **The gauge step (MS8 Step 5).** One `C < ∞` such that for `P₁, P₂` in Haberman's class with
data error `δ` and every `η > 0` there is a scale set `S` with, for `P₂' = habGaugeP P₁ P₂ S`:
the same data error `δ` between `P₁` (representative) and `P₂'`; the same curl data
`curlHm1Sq (A₁ − A₂') = curlHm1Sq (A₁ − A₂)`; the `L²` bound
`‖A₁ − A₂'‖²_{L²} ≤ C (2 curlHm1Sq (A₁ − A₂) + η)`; `A₂'` measurable and zero off
`closedBall 0 (4/5)`. -/
theorem habGauge_spec :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {ε₀ s t M δ : ℝ} {P₁ P₂ : MagPot}, HabMagClass ε₀ s t M P₁ →
      HabMagClass ε₀ s t M P₂ → MagDataErrLe P₁ P₂ δ → ∀ η : ℝ≥0∞, 0 < η → ∃ S : Finset ℤ,
        MagDataErrLe P₁.clean (habGaugeP P₁ P₂ S) δ ∧
        curlHm1Sq (fun j x => P₁.clean.A j x - (habGaugeP P₁ P₂ S).A j x) =
          curlHm1Sq (fun j x => P₁.A j x - P₂.A j x) ∧
        ∫⁻ x, ∑ j, ‖((P₁.clean.A j x - (habGaugeP P₁ P₂ S).A j x : ℝ) : ℂ)‖ₑ ^ 2 ≤
          C * (2 * curlHm1Sq (fun j x => P₁.A j x - P₂.A j x) + η) ∧
        (∀ j, Measurable ((habGaugeP P₁ P₂ S).A j)) ∧
        (∀ j x, 4 / 5 < ‖x‖ → (habGaugeP P₁ P₂ S).A j x = 0) := by
  obtain ⟨C, hC, hL2⟩ := exists_habGauge_L2_le
  refine ⟨C, hC, fun {ε₀ s t M δ P₁ P₂} h₁ h₂ hδ η hη => ?_⟩
  set H := habDiff P₁ P₂ with hHdef
  have hHi : ∀ l, Integrable (H l) := fun l => (h₁.integrable_clean l).sub (h₂.integrable_clean l)
  have hH2 : ∀ l, MemLp (H l) 2 := fun l =>
    (h₁.memLp_clean (by norm_num) l).sub (h₂.memLp_clean (by norm_num) l)
  have hHm : ∀ l, Measurable (H l) := fun l => (h₁.measurable_clean l).sub (h₂.measurable_clean l)
  have hHs : ∀ l x, 1 / 2 < ‖x‖ → H l x = 0 := fun l x hx => by
    simp only [hHdef, habDiff, h₁.clean_eq_zero l hx, h₂.clean_eq_zero l hx, sub_zero]
  have hcurl : curlHm1Sq H = curlHm1Sq (fun j x => P₁.A j x - P₂.A j x) :=
    curlHm1Sq_congr_ae fun j => ((h₁.clean_ae j).sub (h₂.clean_ae j))
  obtain ⟨S, hS⟩ := hL2 H hHi hH2 hHm hHs η hη
  have e : (fun j x => P₁.clean.A j x - (habGaugeP P₁ P₂ S).A j x) =
      fun j x => H j x - pdR j (habGaugeR S H) x := by
    funext j x; exact habGaugeP_A_sub P₁ P₂ S j x
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : MagDataErrLe P₁.clean P₂.clean δ :=
      (magDataErrLe_congr h₁.magForm_clean.symm h₂.magForm_clean.symm δ).mp hδ
    exact h0.habGauge S hHi (fun j => (h₂.memLp_clean le_rfl j).ofReal.restrict _)
      (h₂.2.2.2.1.restrict _) (fun j => (h₂.2.2.2.2.1 j).restrict _)
  · rw [e, curlHm1Sq_sub_pdR hHi (contDiff_habGaugeR S hHi) (hasCompactSupport_habGaugeR S H),
      hcurl]
  · simp only [habGaugeP_A_sub]
    rw [← hcurl]
    exact hS
  · intro j
    simp only [habGaugeP]
    exact (h₂.measurable_clean j).add
      (((contDiff_habGaugeR S hHi).continuous_fderiv (by simp)).clm_apply
        continuous_const).measurable
  · intro j x hx
    exact habGauge_A_eq_zero P₂.clean S H (by norm_num) (fun l y hy => h₂.clean_eq_zero l hy) j hx

/-- **MS7 inputs** for `G = A₁ − A₂'`: integrable, measurable, zero off `closedBall 0 (4/5)` (so
`measurable_fourier_ofReal`, `sum_norm_fourier_sq_le` and `exists_lintegral_moment_sum_le` with
`R = 4/5` apply to it). -/
theorem habGaugeP_ms7 {ε₀ s t M : ℝ} {P₁ P₂ : MagPot} (h₁ : HabMagClass ε₀ s t M P₁)
    (h₂ : HabMagClass ε₀ s t M P₂) (S : Finset ℤ) (j : Fin 3) :
    Integrable (fun x => P₁.clean.A j x - (habGaugeP P₁ P₂ S).A j x) ∧
      Measurable (fun x => P₁.clean.A j x - (habGaugeP P₁ P₂ S).A j x) ∧
      ∀ x, 4 / 5 < ‖x‖ → P₁.clean.A j x - (habGaugeP P₁ P₂ S).A j x = 0 := by
  have hHi : ∀ l, Integrable (habDiff P₁ P₂ l) := fun l =>
    (h₁.integrable_clean l).sub (h₂.integrable_clean l)
  have hHm : ∀ l, Measurable (habDiff P₁ P₂ l) := fun l =>
    (h₁.measurable_clean l).sub (h₂.measurable_clean l)
  have hψ := contDiff_habGaugeR S hHi
  simp only [habGaugeP_A_sub]
  refine ⟨integrable_sub_pdR (hHi j) hψ (hasCompactSupport_habGaugeR S _) j,
    measurable_sub_pdR (hHm j) hψ j, fun x hx => ?_⟩
  refine sub_pdR_habGaugeR_eq_zero S (ρ := 1 / 2) (by norm_num) (fun l y hy => ?_) j hx
  simp only [habDiff, h₁.clean_eq_zero l hy, h₂.clean_eq_zero l hy, sub_zero]

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
