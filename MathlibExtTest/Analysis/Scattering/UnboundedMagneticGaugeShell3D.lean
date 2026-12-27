/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeShell3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory Real Filter Topology
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open scoped ENNReal SchwartzMap FourierTransform LineDeriv ContDiff

/-! Statement freeze for MS8a-G2 (the shell bound, Hardy along rays). -/

example {ψ : R3 → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (hlim : ∀ u : R3, ‖u‖ = 1 → Tendsto (fun t : ℝ => ψ (t • u)) atTop (𝓝 0))
    {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∫⁻ x in {x : R3 | b < ‖x‖ ∧ ‖x‖ < c}, ‖ψ x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((c ^ 2 - b ^ 2) / 2) *
        ∫⁻ x in {x : R3 | a < ‖x‖}, ‖fderiv ℝ ψ x‖ₑ ^ 2 :=
  lintegral_shell_le hψ hlim ha hab hbc

example {ψ : R3 → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (hlim : ∀ u : R3, ‖u‖ = 1 → Tendsto (fun t : ℝ => ψ (t • u)) atTop (𝓝 0))
    {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∫⁻ x in {x : R3 | b < ‖x‖ ∧ ‖x‖ < c}, ‖ψ x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((c ^ 2 - b ^ 2) / 2) *
        ∫⁻ x in {x : R3 | a < ‖x‖}, ∑ j, ‖pd j ψ x‖ₑ ^ 2 :=
  lintegral_shell_le_pd hψ hlim ha hab hbc

example (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l)) {u : R3} (hu : u ≠ 0) :
    Tendsto (fun t : ℝ => habPsiC S H (t • u)) atTop (𝓝 0) := tendsto_habPsiC_ray S hH hu

example (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l)) {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∫⁻ x in {x : R3 | b < ‖x‖ ∧ ‖x‖ < c}, ‖habPsiC S H x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((c ^ 2 - b ^ 2) / 2) *
        ∫⁻ x in {x : R3 | a < ‖x‖}, ∑ j, ‖pd j (habPsiC S H) x‖ₑ ^ 2 :=
  lintegral_shell_habPsiC_le S hH ha hab hbc

example {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ t in Set.Ioi r, g t) ^ 2 ≤
      ENNReal.ofReal r⁻¹ * ∫⁻ t in Set.Ioi r, ENNReal.ofReal (t ^ 2) * g t ^ 2 :=
  sq_lintegral_Ioi_le hr hg
