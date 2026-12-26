/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D

/-!
# Krupchyk–Uhlmann bounded magnetic Calderón in 3D: CGOs with a fixed-direction phase (rung M4a)

Krupchyk–Uhlmann (arXiv:1206.4727, Comm. Math. Phys. 327 (2014)), §3–§4, use CGO vectors
`ζ = ζ₀/h + O(1)` whose phase solves the transport equation for the **fixed** unit vector `ζ₀`,
not for `ζ` itself. This is what lets two CGOs with `ζ₁ + ζ₂ = -iξ` share one phase plane in the
limit `h → 0`. Rung M3 (`exists_kuCGO`) built CGOs whose phase solves the transport equation for
`ζ/s` exactly; its phase plane moves with `s`. This file removes that restriction. This is
published mathematics; the file is a formalization.

## Main results

* `IsKUPhaseDataE`: `IsKUPhaseData` with the transport equation replaced by a **transport error**
  `|ζ·∇Φ♯ + iζ·A♯| ≤ Cp ε⁻¹ a`; `IsKUPhaseData.toE`.
* `ampG_cgoAmp_err`: the residual of `χ e^{Φ♯}` inside the ball with the transport error kept.
* `exists_cgo_kuE`: the M3 CGO assembly under `IsKUPhaseDataE` (same bounds, larger `K₂`).
* `exists_kuCGO_fixed` (**headline, unconditional**): for a unit CGO vector `ζ₀`
  (`IsCRZeta ζ₀ 1`) and any CGO vector `ζ` of size `s` with `|ζⱼ - s ζ₀ⱼ| ≤ B`, the function
  `e^{-x·ζ}(χ e^{Φ♯} + r)`, `Φ♯ = kuPhase ζ₀ 1 ε A` (the phase of the fixed direction `ζ₀`), solves
  `L_{A,q} u = 0` on `ball 0 R'`, `R' ≤ R`, with the M3 remainder bounds.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGOPert3D

open MeasureTheory Metric Real SchwartzMap ComplexConjugate
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCarleman3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D
  (memLp_two_of_test continuous_pd hasCompactSupport_pd pd_mul)

/-! ## Section 1: phase data with a transport error -/

/-- **Phase inputs with a transport error.** As `IsKUPhaseData`, but the transport equation
`ζ·∇Φ♯ + iζ·A♯ = 0` is only asked up to `Cp ε⁻¹ a`. -/
def IsKUPhaseDataE (ζ : Fin 3 → ℂ) (ε a Cp : ℝ) (As : Fin 3 → R3 → ℂ) (Φ : R3 → ℂ) : Prop :=
  (∀ j, ContDiff ℝ (⊤ : ℕ∞) (As j)) ∧ (∀ j x, ‖As j x‖ ≤ a) ∧
  (∀ j x, ‖pd j (As j) x‖ ≤ Cp * ε⁻¹ * a) ∧ ContDiff ℝ (⊤ : ℕ∞) Φ ∧
  (∀ x, ‖∑ j, ζ j * pd j Φ x + Complex.I * ∑ j, ζ j * As j x‖ ≤ Cp * ε⁻¹ * a) ∧
  (∀ x, ‖Φ x‖ ≤ Cp * a) ∧ (∀ x j, ‖pd j Φ x‖ ≤ Cp * ε⁻¹ * a) ∧
  (∀ x j k, ‖pd j (pd k Φ) x‖ ≤ Cp * ε⁻¹ ^ 2 * a)

theorem IsKUPhaseData.toE {ζ : Fin 3 → ℂ} {ε a Cp : ℝ} {As : Fin 3 → R3 → ℂ} {Φ : R3 → ℂ}
    (h : IsKUPhaseData ζ ε a Cp As Φ) (hε : 0 < ε) (ha : 0 ≤ a) (hCp : 0 ≤ Cp) :
    IsKUPhaseDataE ζ ε a Cp As Φ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, fun x ↦ ?_, h6, h7, h8⟩
  rw [h5 x, norm_zero]
  have : 0 ≤ ε⁻¹ := inv_nonneg.2 hε.le
  positivity

/-! ## Section 2: the residual with the transport error -/

section Residual

variable {R : ℝ} (hR : 0 < R)

/-- **The residual of `χ e^{Φ♯}` inside the ball, transport error kept**:
`g = e^{Φ♯}(2iζ·(A - A♯) + ∑ⱼ Tⱼ + q + 2(ζ·∇Φ♯ + iζ·A♯))`. -/
theorem ampG_cgoAmp_err {ζ : Fin 3 → ℂ} {A As : Fin 3 → R3 → ℂ} {q Φ : R3 → ℂ}
    (hAs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (As j)) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    {x : R3} (hx : x ∈ ball (0 : R3) (R + 1)) :
    ampG ζ A q As (cgoAmp hR Φ) x = Complex.exp (Φ x) *
      (2 * Complex.I * ∑ j, ζ j * (A j x - As j x) + (∑ j, cgoT A As Φ j x) + q x +
        2 * (∑ j, ζ j * pd j Φ x + Complex.I * ∑ j, ζ j * As j x)) := by
  set E : R3 → ℂ := fun y ↦ Complex.exp (Φ y) with hE
  have hEc : ContDiff ℝ (⊤ : ℕ∞) E := Complex.contDiff_exp.comp hΦ
  have hb : ∀ y ∈ ball (0 : R3) (R + 1), cgoAmp hR Φ y = E y := fun y hy ↦ cgoAmp_eqOn hR Φ hy
  have h1 : ∀ j, ∀ y ∈ ball (0 : R3) (R + 1), pd j (cgoAmp hR Φ) y = E y * pd j Φ y :=
    fun j y hy ↦ by rw [pd_eqOn isOpen_ball (cgoAmp_eqOn hR Φ) hy j, pd_cexp hΦ]
  have h2 : ∀ j, pd j (ampC As (cgoAmp hR Φ) j) x =
      E x * (pd j (pd j Φ) x + Complex.I * pd j (As j) x) +
        E x * pd j Φ x * (pd j Φ x + Complex.I * As j x) := fun j ↦ by
    have hon : Set.EqOn (ampC As (cgoAmp hR Φ) j)
        (fun y ↦ E y * (pd j Φ y + Complex.I * As j y)) (ball (0 : R3) (R + 1)) :=
      fun y hy ↦ by
        simp only [ampC]; rw [h1 j y hy, hb y hy]; ring
    rw [pd_eqOn isOpen_ball hon hx j,
      pd_mul hEc ((contDiff_pd' hΦ j).add (contDiff_const.mul (hAs j))) j x,
      pd_add_const_mul (contDiff_pd' hΦ j) (hAs j), pd_cexp hΦ]
  simp only [ampG, ampE, h2, h1 _ x hx, hb x hx, kuZero, cgoT, Fin.sum_univ_three]
  simp only [hE]
  ring

/-- **Pointwise size of the residual inside the ball, with transport error**:
`|g(x)| ≤ e^{Cp a} (4s ∑ⱼ |Aⱼ - A♯ⱼ|(x) + (3M + Q₀ + 2 Cp a) ε⁻²)`. -/
theorem norm_ampG_cgoAmp_leE {ζ : Fin 3 → ℂ} {s ε a Q₀ Cp : ℝ}
    (hζ : IsCRZeta ζ s) (hε : 0 < ε) (hε1 : ε ≤ 1) (ha : 0 ≤ a) (hQ : 0 ≤ Q₀) (hCp : 0 ≤ Cp)
    {A As : Fin 3 → R3 → ℂ} {q Φ : R3 → ℂ} (hA : ∀ j x, ‖A j x‖ ≤ a) (hq : ∀ x, ‖q x‖ ≤ Q₀)
    (hP : IsKUPhaseDataE ζ ε a Cp As Φ) {x : R3} (hx : x ∈ ball (0 : R3) (R + 1)) :
    ‖ampG ζ A q As (cgoAmp hR Φ) x‖ ≤
      Real.exp (Cp * a) *
        (4 * s * ∑ j, ‖A j x - As j x‖ + (3 * cgoM a Cp + Q₀ + 2 * Cp * a) * ε⁻¹ ^ 2) := by
  obtain ⟨hAsc, hAsb, hdAs, hΦc, heq, hΦb, hdΦ, hddΦ⟩ := hP
  have ht : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.2 hε1
  have hs : 0 < s := hζ.1
  rw [ampG_cgoAmp_err hR hAsc hΦc hx, norm_mul]
  refine mul_le_mul (norm_cexp_le (hΦb x)) ?_ (norm_nonneg _) (Real.exp_pos _).le
  have hT : ∀ j, ‖cgoT A As Φ j x‖ ≤ cgoM a Cp * ε⁻¹ ^ 2 := fun j ↦
    norm_cgoT_le ha hCp ht j x (hA j x) (hAsb j x) (hdAs j x) (hdΦ x j) (hddΦ x j j)
  have hZ : ‖2 * Complex.I * ∑ j, ζ j * (A j x - As j x)‖ ≤ 4 * s * ∑ j, ‖A j x - As j x‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    have : ‖∑ j, ζ j * (A j x - As j x)‖ ≤ ∑ j, 2 * s * ‖A j x - As j x‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_zeta_le hζ j) (norm_nonneg _))
    rw [← Finset.mul_sum] at this
    linarith
  have hS : ‖∑ j, cgoT A As Φ j x‖ ≤ 3 * (cgoM a Cp * ε⁻¹ ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_three]; linarith [hT 0, hT 1, hT 2]
  have hq' : ‖q x‖ ≤ Q₀ * ε⁻¹ ^ 2 := (hq x).trans (le_mul_of_one_le_right hQ (by nlinarith))
  have he : ‖2 * (∑ j, ζ j * pd j Φ x + Complex.I * ∑ j, ζ j * As j x)‖ ≤
      2 * Cp * a * ε⁻¹ ^ 2 := by
    rw [norm_mul, Complex.norm_ofNat]
    have h0 : 0 ≤ Cp * a := by positivity
    have : Cp * ε⁻¹ * a ≤ Cp * a * ε⁻¹ ^ 2 := by
      have : ε⁻¹ ≤ ε⁻¹ ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this h0]
    linarith [heq x]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) hq')) he).trans ?_
  nlinarith [hZ, hS]

end Residual

/-! ## Section 3: the CGO assembly with transport error -/

section CGO

/-- The `X^{-1/2}` size of the residual of `χ e^{Φ♯}` under `IsKUPhaseDataE`. -/
theorem norm_kuWeak_cgoAmp_leE (R a Q₀ Cp : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hQ : 0 ≤ Q₀)
    (hCp : 0 ≤ Cp) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ (ζ : Fin 3 → ℂ) (s ε : ℝ), IsCRZeta ζ s → 1 ≤ s →
      0 < ε → ε ≤ 1 → ∀ (A As : Fin 3 → R3 → ℂ) (q Φ : R3 → ℂ), (∀ j, MemLp (A j) ⊤ volume) →
      MemLp q ⊤ volume → (∀ j x, ‖A j x‖ ≤ a) → (∀ x, ‖q x‖ ≤ Q₀) →
      IsKUPhaseDataE ζ ε a Cp As Φ → (∀ j, MemLp (fun x ↦ A j x - As j x) 2 volume) →
      ∀ v : 𝓢(R3, ℂ), (∀ x : R3, R < ‖x‖ → v x = 0) →
        ‖kuWeak ζ A q (cgoAmp hR Φ) (fun j ↦ pd j (cgoAmp hR Φ)) (fun x ↦ conj (v x))‖ ≤
          (Real.sqrt s * K₁ * ∑ j, (eLpNorm (fun x ↦ A j x - As j x) 2 volume).toReal +
            s ^ (-(1 / 2) : ℝ) * K₂ * ε⁻¹ ^ 2) * crX ζ s (1 / 2) v := by
  set K := Real.exp (Cp * a) with hK
  set V := (volume (closedBall (0 : R3) R) ^ (1 / 2 : ℝ)).toReal with hV
  set M' := 3 * cgoM a Cp + Q₀ + 2 * Cp * a with hM'
  have hK0 : 0 ≤ K := (Real.exp_pos _).le
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hM0 : 0 ≤ M' := by rw [hM']; unfold cgoM; positivity
  refine ⟨16 * K, K * M' * V, by positivity, by positivity, ?_⟩
  intro ζ s ε hζ hs1 hε hε1 A As q Φ hAm hqm hA hq hP hD v hv
  have hs : 0 < s := by linarith
  have hbT := isTest_cgoAmp hR hP.2.2.2.1
  set D : ℝ := ∑ j, (eLpNorm (fun x ↦ A j x - As j x) 2 volume).toReal with hDdef
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun j _ ↦ ENNReal.toReal_nonneg
  have base := norm_kuWeak_amp_le hζ hs1 hAm hqm hP.1 hbT v hv
  have hGn : (eLpNorm ((closedBall (0 : R3) R).indicator (ampG ζ A q As (cgoAmp hR Φ))) 2
      volume).toReal ≤ K * 4 * s * D + K * M' * ε⁻¹ ^ 2 * V := by
    have hgm : AEStronglyMeasurable ((closedBall (0 : R3) R).indicator
        (ampG ζ A q As (cgoAmp hR Φ))) volume :=
      ((memLp_ampG hAm hqm hP.1 hbT).indicator
        (measurableSet_closedBall (x := (0 : R3)) (ε := R)).nullMeasurableSet).aestronglyMeasurable
    have := toReal_eLpNorm_le_of_pointwise hgm hD (c₁ := K * 4 * s)
      (c₂ := K * M' * ε⁻¹ ^ 2) (by positivity) (by positivity)
      (measurableSet_closedBall (x := (0 : R3)) (ε := R)) measure_closedBall_lt_top.ne
      (fun x ↦ by
        by_cases hx : x ∈ closedBall (0 : R3) R
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          have hx' : x ∈ ball (0 : R3) (R + 1) := by
            rw [mem_closedBall_zero_iff] at hx; rw [mem_ball_zero_iff]; linarith
          have := norm_ampG_cgoAmp_leE hR hζ hε hε1 ha hQ hCp hA hq hP hx'
          nlinarith
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero, add_zero]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ norm_nonneg _))
    rw [← hDdef, ← hV] at this
    linarith
  have hHn : ∀ j, (eLpNorm (ampH A As (cgoAmp hR Φ) j) 2 volume).toReal ≤ K * D := by
    intro j
    have := toReal_eLpNorm_le_of_pointwise (memLp_ampH hAm hP.1 hbT j).aestronglyMeasurable hD
      (c₁ := K) (c₂ := 0) hK0 le_rfl MeasurableSet.empty (by simp) (fun x ↦ by
        simp only [Set.indicator_empty, add_zero]
        have hb := norm_cgoAmp_le hR hP.2.2.2.2.2.1 x
        have hle : ‖A j x - As j x‖ ≤ ∑ k, ‖A k x - As k x‖ :=
          Finset.single_le_sum (f := fun k ↦ ‖A k x - As k x‖) (fun k _ ↦ norm_nonneg _)
            (Finset.mem_univ j)
        rw [ampH, norm_mul, norm_mul, Complex.norm_I, one_mul]
        calc ‖A j x - As j x‖ * ‖cgoAmp hR Φ x‖ ≤ (∑ k, ‖A k x - As k x‖) * K :=
              mul_le_mul hle hb (norm_nonneg _) (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
          _ = K * ∑ k, ‖A k x - As k x‖ := mul_comm _ _)
    rw [← hDdef, zero_mul, add_zero] at this
    exact this
  have hHs : ∑ j, (eLpNorm (ampH A As (cgoAmp hR Φ) j) 2 volume).toReal ≤ 3 * (K * D) := by
    rw [Fin.sum_univ_three]; linarith [hHn 0, hHn 1, hHn 2]
  refine base.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hrp : 0 ≤ s ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hs.le _
  have e1 : s ^ (-(1 / 2) : ℝ) * s = Real.sqrt s := by
    calc s ^ (-(1 / 2) : ℝ) * s = s ^ (-(1 / 2) : ℝ) * (Real.sqrt s * Real.sqrt s) := by
          rw [Real.mul_self_sqrt hs.le]
      _ = (s ^ (-(1 / 2) : ℝ) * Real.sqrt s) * Real.sqrt s := by ring
      _ = Real.sqrt s := by rw [rpow_neg_half_mul_sqrt hs, one_mul]
  calc s ^ (-(1 / 2) : ℝ) * (eLpNorm ((closedBall (0 : R3) R).indicator
          (ampG ζ A q As (cgoAmp hR Φ))) 2 volume).toReal +
        4 * Real.sqrt s * ∑ j, (eLpNorm (ampH A As (cgoAmp hR Φ) j) 2 volume).toReal
      ≤ s ^ (-(1 / 2) : ℝ) * (K * 4 * s * D + K * M' * ε⁻¹ ^ 2 * V) +
        4 * Real.sqrt s * (3 * (K * D)) :=
        add_le_add (mul_le_mul_of_nonneg_left hGn hrp)
          (mul_le_mul_of_nonneg_left hHs (by positivity))
    _ = Real.sqrt s * (16 * K) * D + s ^ (-(1 / 2) : ℝ) * (K * M' * V) * ε⁻¹ ^ 2 := by
        have : s ^ (-(1 / 2) : ℝ) * (K * 4 * s * D) = Real.sqrt s * (4 * K * D) := by
          rw [← e1]; ring
        rw [mul_add, this]; ring

/-- **CGO solutions under `IsKUPhaseDataE`** (the M3 assembly `exists_cgo_ku` with the transport
equation relaxed to a transport error). -/
theorem exists_cgo_kuE (R a Q₀ Cp : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hQ : 0 ≤ Q₀) (hCp : 0 ≤ Cp) :
    ∃ C S K₁ K₂ : ℝ, 0 ≤ C ∧ 1 ≤ S ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (ζ : Fin 3 → ℂ) (s ε : ℝ), S ≤ s → IsCRZeta ζ s → 0 < ε → ε ≤ 1 →
      ∀ (A As : Fin 3 → R3 → ℂ) (q Φ : R3 → ℂ), (∀ j, MemLp (A j) ⊤ volume) →
      MemLp q ⊤ volume → (∀ j x, ‖A j x‖ ≤ a) → (∀ x, ‖q x‖ ≤ Q₀) →
      IsKUPhaseDataE ζ ε a Cp As Φ → (∀ j, MemLp (fun x ↦ A j x - As j x) 2 volume) →
      ∃ (r : L2) (G : Fin 3 → L2),
        ‖r‖ ≤ C * (K₁ * ∑ j, (eLpNorm (fun x ↦ A j x - As j x) 2 volume).toReal +
          K₂ * (ε⁻¹ ^ 2 / s)) ∧
        (∀ j, ‖G j‖ ≤ 4 * C * (s * K₁ * ∑ j, (eLpNorm (fun x ↦ A j x - As j x) 2 volume).toReal +
          K₂ * ε⁻¹ ^ 2)) ∧
        (∀ φ, IsTest φ → ∀ j, ∫ x, r x * pd j φ x = -∫ x, G j x * φ x) ∧
        ∀ R' : ℝ, R' ≤ R → IsMagSol R' A q (fun x ↦ ez (-ζ) x * (cgoAmp hR Φ x + r x)) := by
  obtain ⟨C, S, hC, hS, hsol⟩ := exists_cgo_of_amp R a Q₀ hR ha hQ
  obtain ⟨K₁, K₂, hK₁, hK₂, hN⟩ := norm_kuWeak_cgoAmp_leE R a Q₀ Cp hR ha hQ hCp
  refine ⟨C, S, K₁, K₂, hC, hS, hK₁, hK₂, ?_⟩
  intro ζ s ε hs hζ hε hε1 A As q Φ hAm hqm hA hq hP hD
  have hs1 : 1 ≤ s := hS.trans hs
  have hs0 : 0 < s := by linarith
  have hbT := isTest_cgoAmp hR hP.2.2.2.1
  set D : ℝ := ∑ j, (eLpNorm (fun x ↦ A j x - As j x) 2 volume).toReal with hDdef
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun j _ ↦ ENNReal.toReal_nonneg
  set N := Real.sqrt s * K₁ * D + s ^ (-(1 / 2) : ℝ) * K₂ * ε⁻¹ ^ 2 with hNdef
  have hN0 : 0 ≤ N := by
    have := Real.rpow_nonneg hs0.le (-(1 / 2) : ℝ)
    positivity
  obtain ⟨r, G, hr, hG, hw, hm⟩ := hsol ζ s hs hζ A q hAm hqm hA hq (cgoAmp hR Φ)
    (fun j ↦ pd j (cgoAmp hR Φ)) (memLp_two_of_test hbT.1.continuous hbT.2)
    (fun j ↦ memLp_two_of_test (continuous_pd hbT.1 j) (hasCompactSupport_pd hbT.2 j))
    (fun φ hφ j ↦ integral_mul_pd_test hbT hφ j) N hN0
    (fun v hv ↦ hN ζ s ε hζ hs1 hε hε1 A As q Φ hAm hqm hA hq hP hD v hv)
  refine ⟨r, G, hr.trans (le_of_eq ?_), fun j ↦ (hG j).trans (le_of_eq ?_), hw, hm⟩
  · rw [hNdef]
    have h1 := rpow_neg_half_mul_sqrt hs0
    have h2 := rpow_neg_half_mul_self hs0
    calc s ^ (-(1 / 2) : ℝ) * (C * (Real.sqrt s * K₁ * D + s ^ (-(1 / 2) : ℝ) * K₂ * ε⁻¹ ^ 2))
        = C * ((s ^ (-(1 / 2) : ℝ) * Real.sqrt s) * K₁ * D +
            (s ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ)) * K₂ * ε⁻¹ ^ 2) := by ring
      _ = _ := by rw [h1, h2]; field_simp
  · rw [hNdef]
    have h1 := sqrt_mul_rpow_neg_half hs0
    have h3 : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
    calc 4 * Real.sqrt s * (C * (Real.sqrt s * K₁ * D + s ^ (-(1 / 2) : ℝ) * K₂ * ε⁻¹ ^ 2))
        = 4 * C * ((Real.sqrt s * Real.sqrt s) * K₁ * D +
            (Real.sqrt s * s ^ (-(1 / 2) : ℝ)) * K₂ * ε⁻¹ ^ 2) := by ring
      _ = _ := by rw [h1, h3]; ring

end CGO

/-! ## Section 4: the fixed-direction phase -/

section Fixed

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
  (mollR kuPhase kuPhase_spec contDiff_mollR norm_mollR_le exists_norm_pd_mollR_le
    hasCompactSupport_mollR memLp_two_of_isBddMagPot)

/-- **The transport error of the fixed-direction phase.** If `Φ` solves the transport equation
for `ζ₀` and `|ζⱼ - s ζ₀ⱼ| ≤ B`, the transport error for `ζ` is at most
`3B (|∇Φ|_∞ + |A♯|_∞)`. -/
theorem norm_transport_pert_le {ζ ζ0 : Fin 3 → ℂ} {s B : ℝ} {As : Fin 3 → R3 → ℂ} {Φ : R3 → ℂ}
    {x : R3} (hB : ∀ j, ‖ζ j - s * ζ0 j‖ ≤ B)
    (heq : ∑ j, ζ0 j * pd j Φ x + Complex.I * ∑ j, ζ0 j * As j x = 0) {d a : ℝ}
    (hd : ∀ j, ‖pd j Φ x‖ ≤ d) (ha : ∀ j, ‖As j x‖ ≤ a) :
    ‖∑ j, ζ j * pd j Φ x + Complex.I * ∑ j, ζ j * As j x‖ ≤ 3 * B * (d + a) := by
  have e : ∑ j, ζ j * pd j Φ x + Complex.I * ∑ j, ζ j * As j x =
      ∑ j, (ζ j - s * ζ0 j) * (pd j Φ x + Complex.I * As j x) := by
    have : ∑ j, ζ j * pd j Φ x + Complex.I * ∑ j, ζ j * As j x =
        (∑ j, (ζ j - s * ζ0 j) * (pd j Φ x + Complex.I * As j x)) +
          s * (∑ j, ζ0 j * pd j Φ x + Complex.I * ∑ j, ζ0 j * As j x) := by
      simp only [Fin.sum_univ_three]; ring
    rw [this, heq, mul_zero, add_zero]
  rw [e]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hterm : ∀ j, ‖(ζ j - s * ζ0 j) * (pd j Φ x + Complex.I * As j x)‖ ≤ B * (d + a) :=
    fun j ↦ by
      rw [norm_mul]
      refine mul_le_mul (hB j) ((norm_add_le _ _).trans (add_le_add (hd j) ?_))
        (norm_nonneg _) hB0
      rw [norm_mul, Complex.norm_I, one_mul]; exact ha j
  refine (norm_sum_le _ _).trans ?_
  rw [Fin.sum_univ_three]
  linarith [hterm 0, hterm 1, hterm 2]

/-- **Phase data with transport error for the fixed direction `ζ₀`**: `A♯ = A ⋆ ρ_ε`,
`Φ♯ = kuPhase ζ₀ 1 ε A`, for every CGO vector `ζ` with `|ζⱼ - s ζ₀ⱼ| ≤ B`. -/
theorem exists_isKUPhaseDataE_fixed (R₀ B : ℝ) (hB : 0 ≤ B) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ (ζ0 ζ : Fin 3 → ℂ) (s ε a : ℝ) (A : Fin 3 → R3 → ℂ),
      IsCRZeta ζ0 1 → (∀ j, ‖ζ j - s * ζ0 j‖ ≤ B) → 0 < ε → ε ≤ 1 →
      (∀ j, IsBddMagPot R₀ (A j)) → (∀ j x, ‖A j x‖ ≤ a) →
      IsKUPhaseDataE ζ ε a Cp (kuMoll ε A) (kuPhase ζ0 1 ε A) ∧
      ∀ j, MemLp (fun x ↦ A j x - kuMoll ε A j x) 2 volume := by
  obtain ⟨C, hC, hspec⟩ := kuPhase_spec R₀
  obtain ⟨Cm, hCm, hmoll⟩ := exists_norm_pd_mollR_le
  refine ⟨max (max C Cm) (3 * B * (C + 1)), le_max_of_le_left (le_max_of_le_left hC),
    fun ζ0 ζ s ε a A hζ0 hBζ hε hε1 hA hAa ↦ ?_⟩
  have hloc : ∀ j, LocallyIntegrable (A j) volume := fun j ↦ (hA j).1.locallyIntegrable le_top
  obtain ⟨hΦc, heq, hΦb, hdΦ, hddΦ⟩ := hspec ζ0 1 ε a A hζ0 hε hε1 hloc (fun j ↦ (hA j).2) hAa
  have ha : 0 ≤ a := (norm_nonneg _).trans (hAa 0 0)
  have hεi : 0 ≤ ε⁻¹ := inv_nonneg.2 hε.le
  have ht : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.2 hε1
  set Cq := max (max C Cm) (3 * B * (C + 1)) with hCq
  have hCle : C ≤ Cq := le_max_of_le_left (le_max_left _ _)
  have hCmle : Cm ≤ Cq := le_max_of_le_left (le_max_right _ _)
  have hTle : 3 * B * (C + 1) ≤ Cq := le_max_right _ _
  refine ⟨⟨fun j ↦ contDiff_mollR ε (hloc j), fun j x ↦ norm_mollR_le ε (hloc j) (hAa j) x,
    fun j x ↦ (hmoll ε hε (A j) a (hloc j) (hAa j) x j j).1.trans (by gcongr), hΦc,
    fun x ↦ ?_, fun x ↦ (hΦb x).trans (by gcongr), fun x j ↦ (hdΦ x j).trans (by gcongr),
    fun x j k ↦ (hddΦ x j k).trans (by gcongr)⟩, fun j ↦ ?_⟩
  · have h1 := norm_transport_pert_le (As := kuMoll ε A) hBζ (heq x) (fun j ↦ hdΦ x j)
      (fun j ↦ norm_mollR_le ε (hloc j) (hAa j) x)
    refine h1.trans ?_
    have h2 : C * ε⁻¹ * a + a ≤ (C + 1) * ε⁻¹ * a := by nlinarith [mul_nonneg hC ha]
    calc 3 * B * (C * ε⁻¹ * a + a) ≤ 3 * B * ((C + 1) * ε⁻¹ * a) := by gcongr
      _ = 3 * B * (C + 1) * ε⁻¹ * a := by ring
      _ ≤ Cq * ε⁻¹ * a := by gcongr
  · have h1 := memLp_two_of_isBddMagPot (hA j)
    have h2 : MemLp (mollR ε (A j)) 2 volume :=
      (contDiff_mollR ε (hloc j)).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_mollR hε (hA j).2)
    exact h1.sub h2

/-- **Krupchyk–Uhlmann CGO solutions with the phase of a fixed direction** (KU 2014 §3–§4,
bounded complex `A`, `n = 3`), unconditional. For `R₀, R > 0`, `a, Q₀, B ≥ 0` there are constants
such that for every unit CGO vector `ζ₀`, every CGO vector `ζ` of size `s ≥ S` with
`|ζⱼ - s ζ₀ⱼ| ≤ B`, every `0 < ε ≤ 1`, every bounded complex `A` supported in `closedBall 0 R₀`
with `|Aⱼ| ≤ a` and bounded `q`, there is `r ∈ H¹(ℝ³)` with
`u = e^{-x·ζ}(χ e^{Φ♯} + r)`, `Φ♯ = kuPhase ζ₀ 1 ε A`, solving `L_{A,q} u = 0` in `ball 0 R'`
(`R' ≤ R`), `‖r‖ ≤ C(K₁ δ(ε) + K₂ ε⁻²/s)`, `‖∇r‖ ≤ 4C(s K₁ δ(ε) + K₂ ε⁻²)`,
`δ(ε) = ∑ⱼ ‖Aⱼ - Aⱼ ⋆ ρ_ε‖_{L²}`. -/
theorem exists_kuCGO_fixed (R₀ R a Q₀ B : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hQ : 0 ≤ Q₀)
    (hB : 0 ≤ B) :
    ∃ C S K₁ K₂ : ℝ, 0 ≤ C ∧ 1 ≤ S ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (ζ0 ζ : Fin 3 → ℂ) (s ε : ℝ), S ≤ s → IsCRZeta ζ0 1 → IsCRZeta ζ s →
      (∀ j, ‖ζ j - s * ζ0 j‖ ≤ B) → 0 < ε → ε ≤ 1 →
      ∀ (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ), (∀ j, IsBddMagPot R₀ (A j)) → MemLp q ⊤ volume →
      (∀ j x, ‖A j x‖ ≤ a) → (∀ x, ‖q x‖ ≤ Q₀) →
      ∃ (r : L2) (G : Fin 3 → L2),
        ‖r‖ ≤ C * (K₁ * ∑ j, (eLpNorm (fun x ↦ A j x - kuMoll ε A j x) 2 volume).toReal +
          K₂ * (ε⁻¹ ^ 2 / s)) ∧
        (∀ j, ‖G j‖ ≤ 4 * C * (s * K₁ *
          ∑ j, (eLpNorm (fun x ↦ A j x - kuMoll ε A j x) 2 volume).toReal + K₂ * ε⁻¹ ^ 2)) ∧
        (∀ φ, IsTest φ → ∀ j, ∫ x, r x * pd j φ x = -∫ x, G j x * φ x) ∧
        ∀ R' : ℝ, R' ≤ R →
          IsMagSol R' A q (fun x ↦ ez (-ζ) x * (cgoAmp hR (kuPhase ζ0 1 ε A) x + r x)) := by
  obtain ⟨Cp, hCp, hdata⟩ := exists_isKUPhaseDataE_fixed R₀ B hB
  obtain ⟨C, S, K₁, K₂, hC, hS, hK₁, hK₂, hcgo⟩ := exists_cgo_kuE R a Q₀ Cp hR ha hQ hCp
  refine ⟨C, S, K₁, K₂, hC, hS, hK₁, hK₂, fun ζ0 ζ s ε hs hζ0 hζ hBζ hε hε1 A q hA hqm hAa hq ↦ ?_⟩
  obtain ⟨hP, hD⟩ := hdata ζ0 ζ s ε a A hζ0 hBζ hε hε1 hA hAa
  exact hcgo ζ s ε hs hζ hε hε1 A (kuMoll ε A) q (kuPhase ζ0 1 ε A) (fun j ↦ (hA j).1) hqm hAa hq
    hP hD

end Fixed

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGOPert3D
