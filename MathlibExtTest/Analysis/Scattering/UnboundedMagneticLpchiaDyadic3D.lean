/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaDyadic3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaDyadic3D`

Axiom guards for the three dyadic weight sums (W-I, W-II, W-III) of the d4 assembly, the frozen
statements restated verbatim (from `a2/D4_DYADIC_FREEZE.md`) and closed by the library theorems, and
a check that `shellS` is the frozen definition.
-/

open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D (ev)
open scoped ENNReal

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D.dyadicI_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dyadicI_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D.dyadicII_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dyadicII_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D.dyadicIII_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dyadicIII_le

/-- (W-I) low pieces. -/
example : ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : ℝ}, 0 < σ → σ < 1 → ∀ η : R3,
    ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
        (boxS (4 * 2 ^ q.1) (4 * 2 ^ q.2)).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal (C * habNsWt (LinearIsometryEquiv.refl ℝ R3) σ η) :=
  dyadicI_le

/-- (W-II) middle pieces: box `(2^i, 2^j)`, `κ = 2^m / 4` with `i ≤ m ≤ j + 5`. -/
example : ∀ {σ : ℝ}, 0 < σ → σ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ η : R3,
    ∑' q : ℕ × ℕ × ℕ, (if q.1 ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 + 5 then (1 : ℝ≥0∞) else 0) *
        ((q.2.1 : ℝ≥0∞) + 6) * ((2 : ℝ≥0∞) ^ (q.2.1 + q.2.2))⁻¹ *
        (boxS (5 * 2 ^ q.2.2) (34 * 2 ^ q.2.1)).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal (C * habNsWt (LinearIsometryEquiv.refl ℝ R3) σ η) :=
  dyadicII_le

/-- (W-III) high pieces: box `(2^i, 2^j)`, `κ = 2^(j+4+r)`, Cauchy–Schwarz weight `2^(σ r)`. -/
example : ∀ {σ : ℝ}, 0 < σ → σ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ η : R3,
    ∑' q : ℕ × ℕ × ℕ, (if q.1 ≤ q.2.1 then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal ((2 : ℝ) ^ (σ * q.2.2)) * ((2 : ℝ≥0∞) ^ (2 * (q.2.1 + q.2.2)))⁻¹ *
        (shellS (2 ^ (q.2.1 + 4 + q.2.2))).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal (C * habNsWt (LinearIsometryEquiv.refl ℝ R3) σ η) :=
  dyadicIII_le

/-- `shellS` is the frozen plane-frequency shell. -/
example (κ : ℝ) : shellS κ =
    {ξ : R3 | (κ / 16 ≤ |inner ℝ (ev 0) ξ| ∨ κ / 16 ≤ |inner ℝ (ev 1) ξ|) ∧
      |inner ℝ (ev 0) ξ| ≤ 6 * κ ∧ |inner ℝ (ev 1) ξ| ≤ 6 * κ} := rfl
