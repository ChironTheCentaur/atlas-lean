/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeCut3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeInv3D

/-!
# The real gauge and the gauged potential (MS8 rung G6a)

Rung G6a of MS8 (`haberman-mag-stab-3d/ms8/HANDOFF_MS8.md` §1, the export `habGauge_spec`).
Wording: Theorem A is **possibly new**; this file packages the gauge, it does not prove the theorem.

For a real field `H` (in use `H = A₁ − A₂`) and a finite scale set `S`, the gauge is
`habGaugeR S H = Re (χ̃ ψ_S)`; it is real already (`ofReal_habGaugeR`, from `conj_habPsiC`), smooth,
zero for `‖x‖ ≥ 4/5`, with compact support in `ball 0 1`. The gauged potential is
`habGauge P S H = P.gauge (habGaugeR S H) = (A + ∇ψ, g₀, g)`. Proved here:

* (v) `MagDataErrLe.habGauge`: the data error `δ` is unchanged (G4);
* (i) `habGauge_A_eq_zero`: `A'` vanishes off `closedBall 0 (4/5)` when `A` vanishes off
  `closedBall 0 ρ`, `ρ ≤ 4/5` (so `A'` is NOT in `HabMagClass`, whose radius is `1/2`);
* (ii) `exists_slobNorm_habGauge_A_le`:
  `‖A'ⱼ‖_{W^{σ,3}} ≤ c (‖Aⱼ‖_{W^{σ,3}} + C Σₗ ‖Hₗ‖_{W^{σ,3}})`, `C` uniform in `S` (G3b);
* `ofReal_pdR_habGaugeR`: the real gradient of `ψ` is the complex gradient of `χ̃ ψ_S`, so the
  `L²` bound of G3b (`exists_lintegral_sub_pd_habPsi_le`) applies to `H − ∇ψ`.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff ComplexConjugate
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

/-- The complexification of a real vector field. -/
def habC (H : Fin 3 → R3 → ℝ) : Fin 3 → R3 → ℂ := fun l z => (H l z : ℂ)

/-- **The real gauge** `ψ = Re (χ̃ ψ_S)` for a real field `H` (it is real already). -/
def habGaugeR (S : Finset ℤ) (H : Fin 3 → R3 → ℝ) (x : R3) : ℝ := (habPsi S (habC H) x).re

/-- **The gauged potential** `P' = (A + ∇ψ, g₀, g)`. -/
def habGauge (P : MagPot) (S : Finset ℤ) (H : Fin 3 → R3 → ℝ) : MagPot := P.gauge (habGaugeR S H)

theorem ofReal_habGaugeR (S : Finset ℤ) (H : Fin 3 → R3 → ℝ) (x : R3) :
    ((habGaugeR S H x : ℝ) : ℂ) = habPsi S (habC H) x := by
  have hc : conj (habPsi S (habC H) x) = habPsi S (habC H) x := by
    rw [habPsi, map_mul, conj_habPsiC (H := habC H) S (fun l z => Complex.conj_ofReal _) x,
      habChiC, Complex.conj_ofReal]
  exact Complex.conj_eq_iff_re.mp hc

theorem integrable_habC {H : Fin 3 → R3 → ℝ} (hH : ∀ l, Integrable (H l)) (l : Fin 3) :
    Integrable (habC H l) := (hH l).ofReal

theorem contDiff_habGaugeR (S : Finset ℤ) {H : Fin 3 → R3 → ℝ} (hH : ∀ l, Integrable (H l)) :
    ContDiff ℝ ∞ (habGaugeR S H) :=
  Complex.reCLM.contDiff.comp (contDiff_habPsi S (integrable_habC hH))

theorem habGaugeR_eq_zero (S : Finset ℤ) (H : Fin 3 → R3 → ℝ) {x : R3} (hx : 4 / 5 ≤ ‖x‖) :
    habGaugeR S H x = 0 := by
  rw [habGaugeR, habPsi_eq_zero S _ hx, Complex.zero_re]

theorem tsupport_habGaugeR (S : Finset ℤ) (H : Fin 3 → R3 → ℝ) :
    tsupport (habGaugeR S H) ⊆ closedBall (0 : R3) (4 / 5) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_zero_right]
  by_contra h
  exact hx (habGaugeR_eq_zero S H (le_of_lt (not_le.mp h)))

theorem hasCompactSupport_habGaugeR (S : Finset ℤ) (H : Fin 3 → R3 → ℝ) :
    HasCompactSupport (habGaugeR S H) :=
  (isCompact_closedBall 0 (4 / 5)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_habGaugeR S H)

theorem tsupport_habGaugeR_ball (S : Finset ℤ) (H : Fin 3 → R3 → ℝ) :
    tsupport (habGaugeR S H) ⊆ ball (0 : R3) 1 :=
  (tsupport_habGaugeR S H).trans (closedBall_subset_ball (by norm_num))

/-- `∂ⱼ` of a real function, complexified. -/
theorem pd_ofReal {ψ : R3 → ℝ} (hψ : Differentiable ℝ ψ) (j : Fin 3) (x : R3) :
    pd j (fun y => (ψ y : ℂ)) x = (pdR j ψ x : ℂ) := by
  have h : HasFDerivAt (fun y => (ψ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ ψ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hψ x).hasFDerivAt
  unfold pd
  rw [h.fderiv]
  simp [pdR]

theorem ofReal_pdR_habGaugeR (S : Finset ℤ) {H : Fin 3 → R3 → ℝ} (hH : ∀ l, Integrable (H l))
    (j : Fin 3) (x : R3) :
    ((pdR j (habGaugeR S H) x : ℝ) : ℂ) = pd j (habPsi S (habC H)) x := by
  rw [← pd_ofReal ((contDiff_habGaugeR S hH).differentiable (by simp))]
  congr 1
  funext y
  exact ofReal_habGaugeR S H y

theorem pdR_habGaugeR_eq_zero (S : Finset ℤ) (H : Fin 3 → R3 → ℝ) (j : Fin 3) {x : R3}
    (hx : 4 / 5 < ‖x‖) : pdR j (habGaugeR S H) x = 0 := by
  have : x ∉ tsupport (habGaugeR S H) := fun h => by
    have := tsupport_habGaugeR S H h
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  simp [pdR, fderiv_of_notMem_tsupport (𝕜 := ℝ) this]

/-! ## The gauged potential -/

/-- **(v) Same data error.** -/
theorem MagDataErrLe.habGauge {P₁ P₂ : MagPot} {δ : ℝ} (h : MagDataErrLe P₁ P₂ δ) (S : Finset ℤ)
    {H : Fin 3 → R3 → ℝ} (hH : ∀ l, Integrable (H l))
    (hA : ∀ j, MemLp (fun x => (P₂.A j x : ℂ)) 3 μB) (hg0 : MemLp P₂.g0 3 μB)
    (hg : ∀ j, MemLp (P₂.g j) 3 μB) : MagDataErrLe P₁ (habGauge P₂ S H) δ :=
  h.gauge (contDiff_habGaugeR S hH) (hasCompactSupport_habGaugeR S H)
    (tsupport_habGaugeR_ball S H) hA hg0 hg

theorem habGauge_A (P : MagPot) (S : Finset ℤ) (H : Fin 3 → R3 → ℝ) (j : Fin 3) (x : R3) :
    (habGauge P S H).A j x = P.A j x + pdR j (habGaugeR S H) x := rfl

theorem habGauge_g0 (P : MagPot) (S : Finset ℤ) (H : Fin 3 → R3 → ℝ) :
    (habGauge P S H).g0 = P.g0 := rfl

theorem habGauge_g (P : MagPot) (S : Finset ℤ) (H : Fin 3 → R3 → ℝ) :
    (habGauge P S H).g = P.g := rfl

/-- **(i) Support.** If `A` vanishes off `closedBall 0 ρ` with `ρ ≤ 4/5`, so does the gauged `A'`
off `closedBall 0 (4/5)`. -/
theorem habGauge_A_eq_zero (P : MagPot) (S : Finset ℤ) (H : Fin 3 → R3 → ℝ) {ρ : ℝ}
    (hρ : ρ ≤ 4 / 5) (hP : ∀ j x, ρ < ‖x‖ → P.A j x = 0) (j : Fin 3) {x : R3}
    (hx : 4 / 5 < ‖x‖) : (habGauge P S H).A j x = 0 := by
  rw [habGauge_A, hP j x (by linarith), pdR_habGaugeR_eq_zero S H j hx, add_zero]

theorem ofReal_habGauge_A (P : MagPot) (S : Finset ℤ) {H : Fin 3 → R3 → ℝ}
    (hH : ∀ l, Integrable (H l)) (j : Fin 3) :
    (fun x => ((habGauge P S H).A j x : ℂ)) =
      fun x => (P.A j x : ℂ) + pd j (habPsi S (habC H)) x := by
  funext x
  rw [habGauge_A, Complex.ofReal_add, ofReal_pdR_habGaugeR S hH]

theorem measurable_pd_habPsi (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l))
    (j : Fin 3) : Measurable (pd j (habPsi S H)) :=
  (continuous_pd (contDiff_habPsi S hH) j).measurable

/-- **(ii) Smallness.** `‖A'ⱼ‖_{W^{σ,3}} ≤ c (‖Aⱼ‖_{W^{σ,3}} + C Σₗ ‖Hₗ‖_{W^{σ,3}})`, uniformly in
`S`, for `H` vanishing off `closedBall 0 R`. -/
theorem exists_slobNorm_habGauge_A_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (P : MagPot) (S : Finset ℤ) (H : Fin 3 → R3 → ℝ),
      (∀ j, Measurable (P.A j)) → (∀ l, Integrable (H l)) → (∀ l, Measurable (H l)) →
        (∀ l x, R < ‖x‖ → H l x = 0) → ∀ j,
          slobNorm σ (fun x => ((habGauge P S H).A j x : ℂ)) ≤
            (1 + 9 ^ (1 / 3 : ℝ)) * (slobNorm σ (fun x => (P.A j x : ℂ)) +
              C * ∑ l, slobNorm σ (habC H l)) := by
  obtain ⟨C, hC, h⟩ := exists_slobNorm_pd_habPsi_le hσ0 hσ1 R
  refine ⟨C, hC, fun P S H hA hH hHm hHs j => ?_⟩
  rw [ofReal_habGauge_A P S hH j]
  refine (slobNorm_add_le (Complex.measurable_ofReal.comp (hA j))
    (measurable_pd_habPsi S (integrable_habC hH) j) σ).trans ?_
  gcongr ?_ * (_ + ?_)
  · exact le_rfl
  exact h S (habC H) (integrable_habC hH) (fun l => Complex.measurable_ofReal.comp (hHm l))
    (fun l x hx => by simp [habC, hHs l x hx]) j

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
