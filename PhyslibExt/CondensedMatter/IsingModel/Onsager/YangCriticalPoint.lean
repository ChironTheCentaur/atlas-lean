/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.YangLatticeMagnetizationUncond
public import PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.PcUpperAllDimensions

/-!
# Exact 2D Ising and FK-Ising critical points and continuity at `β_c`

Combines the unconditional lattice Yang formula (`ising2D_magnetization_eq_yang_uncond`, valid for
`β > ons_betaC = (1/2) log (1 + √2)`) with the Edwards–Sokal monotonicity of the spontaneous
magnetization (`mfc_magPercoId` and `tzp_fkTheta_monotone_in_p`) to prove with no hypotheses:

1. **`ising2D_magnetization_mono`**: `β ↦ Ising.magnetization 2 β` is monotone on `(0, ∞)`.
2. **`ising2D_magnetization_eq_zero_of_le`**: `Ising.magnetization 2 β = 0` for all
   `0 ≤ β ≤ ons_betaC` (including at the critical point `β_c`).
3. **`ising2D_magnetization_eq_yang_of_nonneg`**: `Ising.magnetization 2 β = yangMagnetization β`
   for every `β ≥ 0`.
4. **`ising2D_betaC_eq_ons_betaC`**: `Ising.betaC 2 = ons_betaC = (1/2) log (1 + √2)` (the exact
   Kramers–Wannier / Onsager critical inverse temperature of the 2D square-lattice Ising model).
5. **`ising2D_magnetization_at_betaC_eq_zero`**: `Ising.magnetization 2 (Ising.betaC 2) = 0`
   (continuity of the 2D Ising phase transition).
6. **`fkPc_two_two_eq`**: `FK.fkPc 2 2 = √2 / (1 + √2) = 2 - √2` (the exact self-dual critical
   point of the 2D `q = 2` Fortuin–Kasteleyn random-cluster model).
-/

@[expose] public section

open Filter Topology Set
open StatMech.Ising StatMech.IsingFK StatMech.FK StatMech.Sharpness

namespace StatMech.Onsager

/-- Monotonicity of the 2D Ising spontaneous magnetization on `(0, ∞)`, via the Edwards–Sokal
identification with the wired `q = 2` FK percolation probability. -/
theorem ising2D_magnetization_mono {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hle : β₁ ≤ β₂) :
    Ising.magnetization 2 β₁ ≤ Ising.magnetization 2 β₂ := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hle
  have hp₁ : 0 < pOfBeta β₁ := pOfBeta_pos hβ₁
  have hp₁' : pOfBeta β₁ < 1 := pOfBeta_lt_one β₁
  have hp₂ : 0 < pOfBeta β₂ := pOfBeta_pos hβ₂
  have hp₂' : pOfBeta β₂ < 1 := pOfBeta_lt_one β₂
  have hple : pOfBeta β₁ ≤ pOfBeta β₂ := by
    simp only [pOfBeta]
    have hexp : Real.exp (-2 * β₂) ≤ Real.exp (-2 * β₁) :=
      Real.exp_le_exp.2 (by linarith)
    linarith
  rw [mfc_magPercoId 2 (by omega) (hbx_hisingBox 2) β₁ hβ₁ hp₁ hp₁',
    mfc_magPercoId 2 (by omega) (hbx_hisingBox 2) β₂ hβ₂ hp₂ hp₂']
  exact tzp_fkTheta_monotone_in_p hp₁ hp₁' hp₂ hp₂' hple

/-- At zero inverse temperature, the 2D Ising spontaneous magnetization vanishes. -/
theorem ising2D_magnetization_zero : Ising.magnetization 2 0 = 0 := by
  have hphi : StatMech.Sharpness.phiIsing 2 0 {StatMech.Percolation.origin 2} = 0 := by
    simp [StatMech.Sharpness.phiIsing]
  have hsum :
      Summable (StatMech.Sharpness.plusCorr 2 0 (StatMech.Percolation.origin 2)) :=
    StatMech.Sharpness.plusCorr_summable_of_phi_lt_one 0 (by norm_num)
      {StatMech.Percolation.origin 2} (by simp) (by rw [hphi]; norm_num)
  exact StatMech.Sharpness.magnetization_eq_zero_of_plusCorr_summable
    (by omega) 0 (by norm_num) hsum

/-- **Vanishing of 2D Ising magnetization at and below `β_c`:** for every `0 ≤ β ≤ ons_betaC`,
`Ising.magnetization 2 β = 0`. -/
theorem ising2D_magnetization_eq_zero_of_le {β : ℝ} (hβ0 : 0 ≤ β) (hβc : β ≤ ons_betaC) :
    Ising.magnetization 2 β = 0 := by
  rcases hβ0.eq_or_lt with rfl | hβpos
  · exact ising2D_magnetization_zero
  · have hnonneg : 0 ≤ Ising.magnetization 2 β := IsingFK.magnetization_nonneg 2 hβ0
    have hle : Ising.magnetization 2 β ≤ 0 := by
      refine ge_of_tendsto yangMagnetization_tendsto_zero ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi ons_betaC) (a := ons_betaC)] with β' hβ'
      exact (ising2D_magnetization_mono hβpos (hβc.trans (le_of_lt hβ'))).trans_eq
        (ising2D_magnetization_eq_yang_uncond hβ')
    exact le_antisymm hle hnonneg

/-- **Global Yang magnetization formula on `[0, ∞)`:** for every `β ≥ 0`,
`Ising.magnetization 2 β = yangMagnetization β` (`(1 - sinh(2β)⁻⁴)^{1/8}` for `β > β_c`, and `0`
for `0 ≤ β ≤ β_c`). -/
theorem ising2D_magnetization_eq_yang_of_nonneg {β : ℝ} (hβ0 : 0 ≤ β) :
    Ising.magnetization 2 β = yangMagnetization β := by
  by_cases h : ons_betaC < β
  · exact ising2D_magnetization_eq_yang_uncond h
  · have hle : β ≤ ons_betaC := not_lt.1 h
    rw [ising2D_magnetization_eq_zero_of_le hβ0 hle, yangMagnetization_eq_zero_of_le hle]

/-- **Exact 2D Ising critical inverse temperature (Kramers–Wannier / Onsager):**
`Ising.betaC 2 = ons_betaC = (1/2) log (1 + √2)`. -/
theorem ising2D_betaC_eq_ons_betaC : Ising.betaC 2 = ons_betaC := by
  refine le_antisymm ising2D_betaC_le_ons_betaC_uncond ?_
  have hne : (Ising.positiveMagnetizationSet 2).Nonempty :=
    ⟨ons_betaC + 1, ⟨by linarith [ons_betaC_pos],
      ising2D_magnetization_pos_uncond (by linarith)⟩⟩
  refine le_csInf hne fun β hβ => ?_
  obtain ⟨hβ0, hβpos⟩ := Ising.mem_positiveMagnetizationSet.mp hβ
  by_contra hlt
  have hle : β ≤ ons_betaC := le_of_not_ge hlt
  rw [ising2D_magnetization_eq_zero_of_le hβ0 hle] at hβpos
  exact lt_irrefl 0 hβpos

/-- **Explicit Kramers–Wannier / Onsager formula:** `Ising.betaC 2 = (1/2) log (1 + √2)`. -/
theorem ising2D_betaC_eq_half_log : Ising.betaC 2 = (1 / 2) * Real.log (1 + Real.sqrt 2) :=
  ising2D_betaC_eq_ons_betaC

/-- **Continuity of the 2D Ising phase transition:** the spontaneous magnetization vanishes at
`Ising.betaC 2`. -/
theorem ising2D_magnetization_at_betaC_eq_zero :
    Ising.magnetization 2 (Ising.betaC 2) = 0 := by
  rw [ising2D_betaC_eq_ons_betaC]
  exact ising2D_magnetization_eq_zero_of_le ons_betaC_pos.le le_rfl

/-- **Exact 2D `q = 2` Fortuin–Kasteleyn critical point (self-dual value):**
`FK.fkPc 2 2 = 2 - √2 = √2 / (1 + √2)`. -/
theorem fkPc_two_two_eq_two_sub_sqrt_two : FK.fkPc 2 2 = 2 - Real.sqrt 2 := by
  have h1 := isingBetaC_eq_fkPc_of_two_le (d := 2) (le_refl 2)
  rw [ising2D_betaC_eq_ons_betaC, ons_betaC] at h1
  have hlt1 : FK.fkPc 2 2 < 1 := fkPc_two_lt_one_of_two_le (d := 2) (le_refl 2)
  have hpos1 : 0 < 1 - FK.fkPc 2 2 := sub_pos.2 hlt1
  have hpos2 : 0 < 1 + Real.sqrt 2 := by positivity
  have hlog : Real.log (1 - FK.fkPc 2 2) = Real.log ((1 + Real.sqrt 2)⁻¹) := by
    rw [Real.log_inv]
    linarith
  have heq : 1 - FK.fkPc 2 2 = (1 + Real.sqrt 2)⁻¹ :=
    Real.log_injOn_pos hpos1 (inv_pos.2 hpos2) hlog
  have hinv : (1 + Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 := by
    rw [inv_eq_iff_eq_inv]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hprod : (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = 1 := by nlinarith
    exact eq_inv_of_mul_eq_one_right hprod
  linarith

/-- **Self-dual ratio form of the 2D `q = 2` FK critical point:**
`FK.fkPc 2 2 = √2 / (1 + √2)`. -/
theorem fkPc_two_two_eq_sqrt_div : FK.fkPc 2 2 = Real.sqrt 2 / (1 + Real.sqrt 2) := by
  rw [fkPc_two_two_eq_two_sub_sqrt_two]
  have hpos : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [eq_div_iff hpos.ne']
  nlinarith

end StatMech.Onsager
