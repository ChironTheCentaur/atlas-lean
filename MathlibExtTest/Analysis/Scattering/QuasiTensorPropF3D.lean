/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuasiTensorPropF3D

/-!
# Tests for the quasilinear tensor forward problem (rung R1)

Axiom guards for the main results of `QuasiTensorForward3D`, `QuasiTensorForward3DLink` and
`QuasiTensorPropF3D`, and the statement of Prop. F′ in the frozen statement's terms.
-/

open Real
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.norm_cvw_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cvw_le

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.exists_fixedPoint_PhiT_oddReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_fixedPoint_PhiT_oddReal

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.exists_isSmallSolT_of_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSolT_of_rep

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.exists_isSmallSolT_C4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSolT_C4

/-- Prop. F′ in the frozen statement's terms: radius independent of `N`. -/
example {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ N : ℕ, ∀ P : TCoeff N, TClass a M N P → ∀ v : R3 → ℝ, IsHarmData v →
      C4Le v ρ₁ → ∃ u, IsSmallSolT P r₀ v u :=
  exists_isSmallSolT_C4 ha ha2 M hr₀

/-- The contraction radius and hypotheses, as in the paper (`64√3 Λ m²`, `128√3 Λ c_χ m ≤ 1`). -/
example {N : ℕ} (d : FwdDataT N) (hd : d.IsReal) {cχ m Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hA : ∀ k, ∑ i, ∑ j, ‖d.A k i j‖ ≤ Λ) (hχ : ‖d.chi‖ ≤ cχ) (hV : ∀ n, ‖d.V n‖ ≤ m)
    (hm : m ≤ 1 / 3) (hsmall : 128 * √3 * Λ * cχ * m ≤ 1) :
    ∃ a, IsOddC a ∧ IsRealC a ∧ ‖a‖ ≤ 64 * √3 * Λ * m ^ 2 ∧ PhiT d a = a :=
  exists_fixedPoint_PhiT_oddReal d hd hΛ hA hχ hV hm hsmall

/-- The weighted Wiener algebra inequality. -/
example (x y : L1 Z3) : ‖cvw x y‖ ≤ ‖x‖ * ‖y‖ := norm_cvw_le x y

/-- `Λ = 36 C_W |M|` for the frozen class. -/
example {a M : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {N : ℕ} {P : TCoeff N} (hP : TClass a M N P)
    {v : R3 → ℝ} (hv : ContDiff ℝ 4 v) :
    ∃ d : FwdDataT N, FourierRepT a P v (chiB a) d ∧ d.IsReal ∧ ‖d.chi‖ ≤ chiSizeT a ∧
      (∀ n, ‖d.V n‖ ≤ dataSizeT a v) ∧ ∀ k, ∑ i, ∑ j, ‖d.A k i j‖ ≤ 36 * CW * |M| :=
  exists_fwdDataT ha ha2 hP hv
