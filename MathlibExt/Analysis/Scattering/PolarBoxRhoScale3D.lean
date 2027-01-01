/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PolarBoxFamily3D

/-!
# Box constant versus point constant: `|ρ_j/ρc(z) − 1| ≤ 2 x_j L` on a polar box

The geometric half of the scaling between the box constant `a = 1/ρ_j` and the point constant
`a′ = 1/ρc(z)` (the algebraic half is `OwnBendScale3D`, #1802:
`|κ(a) − κ(a′)| ≤ |a′/a − 1|·|κ(a′)|`, and `a′/a = ρ_j/ρc(z)`).

On the polar box of centre `c` (`polarBox r d η c = boxMapA (1/ρ_j) x_j c`) the radius is exact,
`ρc(polarBox c Z) = ρ_j · exp(x_j² Z₀ / ρ_j)` (`ρc_polarBox`), so `ρ_j/ρc(z) = exp(−x_j² Z₀/ρ_j)`.
Under `BoxScalar ρ_j x_j L` (`0 < x_j < ρ_j`, `4 x_j L ≤ 1`) and `Z ∈ boxSet L`:

* `abs_rho_ratio_sub_one_le'`: `|ρ_j/ρc(z) − 1| ≤ 2 (x_j/ρ_j) x_j L`;
* `abs_rho_ratio_sub_one_le`: `|ρ_j/ρc(z) − 1| ≤ 2 x_j L`. The constant is `C = 2`, with no class
  dependence (it uses only `x_j < ρ_j`).
* `family_rho_ratio_le`: the same for every kept box `j` of the #1796 family, with `L = famL K`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PolarBoxRhoScale3D

open Real
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc ρc)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (polarBox boxSet BoxScalar ρc_polarBox)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt)
open MathlibExt.Analysis.Scattering.PolarBoxFamily3D (famEta famL family)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {r d η L : ℝ}

/-- `|ρ_j/ρc(z) − 1| ≤ 2 (x_j/ρ_j) x_j L` on the polar box of centre `c`. -/
theorem abs_rho_ratio_sub_one_le' {c : E3} (hb : BoxScalar (ρc r d η c) (xc r d η c) L)
    {Z : E3} (hZ : Z ∈ boxSet L) :
    |ρc r d η c / ρc r d η (polarBox r d η c Z) - 1| ≤
      2 * (xc r d η c / ρc r d η c) * xc r d η c * L := by
  set ρ := ρc r d η c
  set x := xc r d η c
  have hx := hb.t_pos
  have hρ : 0 < ρ := hx.trans hb.t_lt
  have hL := hb.L_nonneg
  have hZ0 : |Z 0| ≤ L := hZ 0
  rw [ρc_polarBox]
  have hratio : ρ / (ρ * rexp (ρ⁻¹ * x ^ 2 * Z 0)) = rexp (-(ρ⁻¹ * x ^ 2 * Z 0)) := by
    rw [Real.exp_neg]; field_simp
  rw [hratio]
  have hu : |-(ρ⁻¹ * x ^ 2 * Z 0)| ≤ x / ρ * x * L := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hρ), abs_of_nonneg (sq_nonneg x)]
    calc ρ⁻¹ * x ^ 2 * |Z 0| ≤ ρ⁻¹ * x ^ 2 * L := by gcongr
      _ = x / ρ * x * L := by ring
  have hxρ : x / ρ ≤ 1 := (div_le_one hρ).mpr hb.t_lt.le
  have hxL : x * L ≤ 1 / 4 := by linarith [hb.small]
  have hsmall : x / ρ * x * L ≤ 1 := by
    calc x / ρ * x * L = x / ρ * (x * L) := by ring
      _ ≤ 1 * (1 / 4) := by gcongr
      _ ≤ 1 := by norm_num
  calc |rexp (-(ρ⁻¹ * x ^ 2 * Z 0)) - 1| ≤ 2 * |-(ρ⁻¹ * x ^ 2 * Z 0)| :=
        Real.abs_exp_sub_one_le (hu.trans hsmall)
    _ ≤ 2 * (x / ρ * x * L) := by gcongr
    _ = 2 * (x / ρ) * x * L := by ring

/-- **`|ρ_j/ρc(z) − 1| ≤ 2 x_j L`** on the polar box of centre `c` (constant `C = 2`). -/
theorem abs_rho_ratio_sub_one_le {c : E3} (hb : BoxScalar (ρc r d η c) (xc r d η c) L)
    {Z : E3} (hZ : Z ∈ boxSet L) :
    |ρc r d η c / ρc r d η (polarBox r d η c Z) - 1| ≤ 2 * xc r d η c * L := by
  have hx := hb.t_pos
  have hρ : 0 < ρc r d η c := hx.trans hb.t_lt
  have hxρ : xc r d η c / ρc r d η c ≤ 1 := (div_le_one hρ).mpr hb.t_lt.le
  refine (abs_rho_ratio_sub_one_le' hb hZ).trans ?_
  have : 0 ≤ xc r d η c * L := mul_nonneg hx.le hb.L_nonneg
  nlinarith

variable {K : ChartClass}

/-- **The family version**: for every kept box `j` of the #1796 family and every box point
`z = polarBox (ctr j) Z`, `Z ∈ boxSet (famL K)`, `|ρ_j/ρc(z) − 1| ≤ 2 x_j famL K`. -/
theorem family_rho_ratio_le (c : ChartAt K) (hη : c.η ≤ famEta K) (F : ℝ) (hF : 0 < F) (δ : ℝ)
    (j : (family c hη F hF δ).ι) {Z : E3} (hZ : Z ∈ boxSet (famL K)) :
    |ρc c.rr c.d c.η ((family c hη F hF δ).ctr j) /
        ρc c.rr c.d c.η (polarBox c.rr c.d c.η ((family c hη F hF δ).ctr j) Z) - 1| ≤
      2 * xc c.rr c.d c.η ((family c hη F hF δ).ctr j) * famL K :=
  abs_rho_ratio_sub_one_le (j.2.boxScalar hη) hZ

end MathlibExt.Analysis.Scattering.PolarBoxRhoScale3D
