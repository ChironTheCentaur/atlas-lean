/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open scoped ENNReal
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

/-! Statement freeze for rung A2-3d-1 (the `X^{-1/2}_ζ` weight of `Δ(χa)`, Lemma lpchia). -/

example (F : HabFrame) (k : EuclideanSpace ℝ (Fin 3)) :
    ellE F k = √(inner ℝ F.e1 k ^ 2 + inner ℝ F.e2 k ^ 2) := rfl

example {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {k : EuclideanSpace ℝ (Fin 3)}
    (hm : habMod τ F k ≤ τ / 8) : τ * habMod τ F k / 2 ≤ ‖habSym τ F k‖ :=
  half_tau_habMod_le_norm_habSym hτ F hm

example {τ : ℝ} (hτ : 0 ≤ τ) (F : HabFrame) (k : EuclideanSpace ℝ (Fin 3)) :
    ‖k‖ ^ 2 ≤ 2 * τ * |inner ℝ F.e2 k| + ‖habSym τ F k‖ :=
  norm_sq_le_habSym hτ F k

example {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (k : EuclideanSpace ℝ (Fin 3)) :
    ‖k‖ ^ 4 / (‖habSym τ F k‖ + τ) ≤
      80 * ‖k‖ ^ 2 + 4 * ‖k‖ ^ 2 * ellE F k / (1 + habMod τ F k) :=
  weight_le hτ F k

example (a1 a2 : ℝ) : boxSum a1 a2 = ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
    ({q : ℕ × ℕ | a1 ≤ (2 : ℝ) ^ q.1 ∧ a2 ≤ (2 : ℝ) ^ q.2}.indicator 1 q) := rfl

example {ℓ m a1 a2 : ℝ} (hm : 0 ≤ m) (hℓ : 0 ≤ ℓ) (h1 : a1 ≤ m) (h2 : a2 ≤ ℓ) :
    ENNReal.ofReal (ℓ / (1 + m)) ≤ 1 + 4 * ENNReal.ofReal (ℓ ^ 2) * boxSum a1 a2 :=
  div_le_dyadic hm hℓ h1 h2

example {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (k : EuclideanSpace ℝ (Fin 3)) :
    ENNReal.ofReal (‖k‖ ^ 4 / (‖habSym τ F k‖ + τ)) ≤
      84 * ENNReal.ofReal (‖k‖ ^ 2) + 16 * ENNReal.ofReal ((‖k‖ * ellE F k) ^ 2) *
        boxSum |inner ℝ F.e1 k| |inner ℝ F.e2 k| :=
  weight_le_dyadic hτ F k
