/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxModelOwnBend3D
public import MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D

/-!
# The own bend at the box constant versus the point constant (interface with the box system)

The kernel-factor line (#1793, #1802) fixes the own-bend coefficients at the BOX constant
`a = 1/ρ_j` (the same `a` as in `boxMapA a t c`), while `BoxModelChristoffel3D.own_eq_chr`
identifies them with Christoffel symbols at the POINT constant `a′ = 1/ρc(z)`. The own
coefficients are linear in `1/a`, so the two differ by the exact factor `a′/a = ρ_j/ρc(z)`:

* `ownA₁_scale`, `ownA₂_scale`, `ownB_scale`: `own(a) = (a′/a)·own(a′)` for `a, a′ ≠ 0`.
* `bendForm_smul`: `bendForm` is linear in its coefficients.
* `ownBend_scale`, `abs_ownBend_sub_le`: the bend at `a` is `(a′/a)` times the bend at `a′`, so
  `|κ(a) − κ(a′)| ≤ |a′/a − 1|·|κ(a′)|`.

What this does NOT do: the geometric bound `|ρ_j/ρc(z) − 1| ≤ C x_j L` on box `j` (box geometry,
`PolarBoxFamily3D`).
-/

@[expose] public section

noncomputable section

open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ownA₁ ownA₂ ownB)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.OwnBendScale3D

variable {a a' : ℝ} (ψ : E3 × E3 → E3) (z : E3)

theorem ownA₁_scale (ha : a ≠ 0) (ha' : a' ≠ 0) : ownA₁ a ψ z = a' / a * ownA₁ a' ψ z := by
  unfold ownA₁; field_simp

theorem ownA₂_scale (ha : a ≠ 0) (ha' : a' ≠ 0) : ownA₂ a ψ z = a' / a * ownA₂ a' ψ z := by
  unfold ownA₂; field_simp

theorem ownB_scale (ha : a ≠ 0) (ha' : a' ≠ 0) : ownB a ψ z = a' / a * ownB a' ψ z := by
  unfold ownB; field_simp

theorem bendForm_smul (r a₁ a₂ b w₁ w₂ : ℝ) :
    bendForm (r * a₁) (r * a₂) (r * b) w₁ w₂ = r * bendForm a₁ a₂ b w₁ w₂ := by
  unfold bendForm; ring

/-- The bend at the box constant is `a′/a` times the bend at the point constant. -/
theorem ownBend_scale (ha : a ≠ 0) (ha' : a' ≠ 0) (w₁ w₂ : ℝ) :
    bendForm (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) w₁ w₂ =
      a' / a * bendForm (ownA₁ a' ψ z) (ownA₂ a' ψ z) (ownB a' ψ z) w₁ w₂ := by
  rw [ownA₁_scale ψ z ha ha', ownA₂_scale ψ z ha ha', ownB_scale ψ z ha ha', bendForm_smul]

/-- **The two bends differ by the relative constant error.** -/
theorem abs_ownBend_sub_le (ha : a ≠ 0) (ha' : a' ≠ 0) (w₁ w₂ : ℝ) :
    |bendForm (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) w₁ w₂ -
        bendForm (ownA₁ a' ψ z) (ownA₂ a' ψ z) (ownB a' ψ z) w₁ w₂| ≤
      |a' / a - 1| * |bendForm (ownA₁ a' ψ z) (ownA₂ a' ψ z) (ownB a' ψ z) w₁ w₂| := by
  rw [ownBend_scale ψ z ha ha', ← sub_one_mul, abs_mul]

end MathlibExt.Analysis.Scattering.OwnBendScale3D
