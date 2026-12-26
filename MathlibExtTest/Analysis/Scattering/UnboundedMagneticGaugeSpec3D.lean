/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeSpec3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory Metric
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open scoped ENNReal ContDiff

/-! Statement freeze for MS8-G6a (the real gauge and the gauged potential). -/

example (S : Finset ℤ) (H : Fin 3 → R3 → ℝ) (x : R3) :
    habGaugeR S H x = (habPsi S (fun l z => (H l z : ℂ)) x).re := rfl

example (P : MagPot) (S : Finset ℤ) (H : Fin 3 → R3 → ℝ) :
    habGauge P S H = ⟨fun j x => P.A j x + pdR j (habGaugeR S H) x, P.g0, P.g⟩ := rfl

example (S : Finset ℤ) (H : Fin 3 → R3 → ℝ) (x : R3) :
    ((habGaugeR S H x : ℝ) : ℂ) = habPsi S (habC H) x := ofReal_habGaugeR S H x

example {P₁ P₂ : MagPot} {δ : ℝ} (h : MagDataErrLe P₁ P₂ δ) (S : Finset ℤ)
    {H : Fin 3 → R3 → ℝ} (hH : ∀ l, Integrable (H l))
    (hA : ∀ j, MemLp (fun x => (P₂.A j x : ℂ)) 3 μB) (hg0 : MemLp P₂.g0 3 μB)
    (hg : ∀ j, MemLp (P₂.g j) 3 μB) : MagDataErrLe P₁ (habGauge P₂ S H) δ :=
  h.habGauge S hH hA hg0 hg

example (P : MagPot) (S : Finset ℤ) (H : Fin 3 → R3 → ℝ) {ρ : ℝ}
    (hρ : ρ ≤ 4 / 5) (hP : ∀ j x, ρ < ‖x‖ → P.A j x = 0) (j : Fin 3) {x : R3}
    (hx : 4 / 5 < ‖x‖) : (habGauge P S H).A j x = 0 :=
  habGauge_A_eq_zero P S H hρ hP j hx

example {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (P : MagPot) (S : Finset ℤ) (H : Fin 3 → R3 → ℝ),
      (∀ j, Measurable (P.A j)) → (∀ l, Integrable (H l)) → (∀ l, Measurable (H l)) →
        (∀ l x, R < ‖x‖ → H l x = 0) → ∀ j,
          slobNorm σ (fun x => ((habGauge P S H).A j x : ℂ)) ≤
            (1 + 9 ^ (1 / 3 : ℝ)) * (slobNorm σ (fun x => (P.A j x : ℂ)) +
              C * ∑ l, slobNorm σ (habC H l)) :=
  exists_slobNorm_habGauge_A_le hσ0 hσ1 R
