/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.PlusRowWiredConnBound
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusSectorSquareLimit
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.McCoyWuSquareRootValue

/-!
# The lattice spontaneous magnetization of the 2D Ising model, with no hypothesis

This file closes packet P42-D: above Onsager's `β_c` the plus-state spontaneous magnetization of
the nearest-neighbour Ising model on `ℤ²` equals Yang's closed form, and the lattice exponent is
`β = 1/8` with amplitude `2^{7/16}`, with **no named `Prop` left**.

The inputs, all proved on the stack below this file:

* P42-C2b (`TorusSectorSquareLimit`): the twisted sector determinant ratios converge to
  `q_N(s) = det (s - (s - x) R_∞|_{defect})` (`tssSquareLimitValue`), for `0 < β ≠ β_c`.
* P42-C2c (`McCoyWuSquareRootValue`): for the same determinant written with Fourier coefficients
  of the row symbol (`mwDefectDet`), the normalised square root takes the value `D_N(φ_β)` at
  `s = x⁻¹`, for `β > β_c`.
* P42-C2d (`TorusRowThermodynamicLimit`, `FreeRowPlusAgreement`, `PlusRowWiredConnBound`):
  the torus row two-point function converges to the plus-state one, for `β > β_c`.
* P42-C2a (`McCoyWuToeplitzLimit`), PR #63 (strong Szegő, via the Fredholm identity) and PR #50
  (row clustering).

The only new mathematics is the bridge `tssSquareLimitValue = mwDefectDet`: the two files define
the infinite-volume defect resolvent with the same symbol, the same defect darts and the same sign
convention, so the kernels agree after unfolding `circleFourierCoeff` and reassociating the phase
(`tssKernel_eq_circleFourierCoeff`).

## Main results

- `StatMech.Onsager.tssSquareLimitValue_eq_mwDefectDet` : the C2b limit is C2c's determinant
- `StatMech.Onsager.torusPfaffianToeplitzLimit_of_gt` : `TorusPfaffianToeplitzLimit β`, `β > β_c`
- `StatMech.Onsager.mcCoyWuToeplitzIdentity_of_gt` : `⟨σ_{0,0}σ_{N,0}⟩⁺ = D_N(φ_β)`, `β > β_c`
- `StatMech.Onsager.ising2D_magnetization_eq_yang_uncond` : `m*(β) = yangMagnetization β`
- `StatMech.Onsager.ising2D_magnetization_div_rpow_tendsto_uncond` :
  `m*(β) / (β - β_c)^{1/8} → 2^{7/16}` as `β → β_c⁺`
- `StatMech.Onsager.ising2D_magnetization_log_div_log_tendsto_uncond` :
  `log m*(β) / log (β - β_c) → 1/8`
- `StatMech.Onsager.ising2D_betaC_le_ons_betaC_uncond` : `Ising.betaC 2 ≤ β_c(Onsager)`

## References

- C. N. Yang, *The spontaneous magnetization of a two-dimensional Ising model*, Phys. Rev. 85
  (1952) 808-816
- E. W. Montroll, R. B. Potts and J. C. Ward, *Correlations and spontaneous magnetization of the
  two-dimensional Ising model*, J. Math. Phys. 4 (1963) 308-322
- B. M. McCoy and T. T. Wu, *The Two-Dimensional Ising Model*, Harvard (1973), Ch. X-XI
-/

@[expose] public section

namespace StatMech.Onsager

open Filter Topology Set

/-! ## A. The bridge between the C2b and C2c defect determinants -/

section Bridge

variable (β : ℝ)

/-- The two Kac–Ward symbols are the same matrix. -/
lemma tssSymbol_eq_mwSymbol (θ₁ θ₂ : ℝ) : tssSymbol β θ₁ θ₂ = mwSymbol β θ₁ θ₂ := rfl

/-- The inner `θ₂`-average of C2b's kernel is C2c's row symbol. -/
lemma tss_inner_eq_mwRowSymbol (μ ν : Fin 4) (θ₁ : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ θ₂ in (0)..(2 * Real.pi), (tssSymbol β θ₁ θ₂)⁻¹ μ ν =
      mwRowSymbol β μ ν θ₁ := rfl

/-- **C2b's kernel is a Fourier coefficient of C2c's row symbol.** -/
lemma tssKernel_eq_circleFourierCoeff (n : ℤ) (μ ν : Fin 4) :
    tssKernel β n μ ν = circleFourierCoeff (mwRowSymbol β μ ν) n := by
  unfold tssKernel circleFourierCoeff
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [tss_inner_eq_mwRowSymbol, mul_comm, mul_assoc]

/-- The defect sites agree: `tssDefectPos i = mwDefectSite i` in `ℤ`. -/
lemma tssDefectPos_eq_mwDefectSite {N : ℕ} (i : Fin N × Fin 2) :
    ((tssDefectPos i : ℕ) : ℤ) = mwDefectSite i := by
  simp [tssDefectPos, mwDefectSite]

/-- The defect directions agree. -/
lemma tssDefectDir_eq_mwDefectDir {N : ℕ} (i : Fin N × Fin 2) :
    tssDefectDir i = mwDefectDir i.2 := rfl

/-- **The two defect resolvents are the same matrix.** -/
theorem tssDefectResolvent_eq_mwDefectResolvent (N : ℕ) :
    tssDefectResolvent β N = mwDefectResolvent β N := by
  ext i j
  rw [tssDefectResolvent, Matrix.of_apply, tssKernel_eq_circleFourierCoeff,
    tssDefectPos_eq_mwDefectSite, tssDefectPos_eq_mwDefectSite, tssDefectDir_eq_mwDefectDir,
    tssDefectDir_eq_mwDefectDir]
  rfl

/-- **The bridge**: C2b's common limit is C2c's infinite-volume defect determinant. -/
theorem tssSquareLimitValue_eq_mwDefectDet (N : ℕ) :
    tssSquareLimitValue β N = mwDefectDet β N := by
  funext s
  rw [tssSquareLimitValue, mwDefectDet, tssDefectResolvent_eq_mwDefectResolvent]

end Bridge

/-! ## B. The Pfaffian-to-Toeplitz limit and the McCoy–Wu identity -/

section Capstone

variable {β : ℝ}

/-- C2b's sector square limit, at C2c's determinant. -/
theorem torusSectorSquareLimit_mwDefectDet (hβ : 0 < β) (hc : β ≠ ons_betaC) (N : ℕ) :
    TorusSectorSquareLimit β N (mwDefectDet β N) := by
  rw [← tssSquareLimitValue_eq_mwDefectDet]
  exact torusSectorSquareLimit_tss hβ hc N

/-- **P42-C2: the Pfaffian-to-Toeplitz limit holds above `β_c`**, with no hypothesis. -/
theorem torusPfaffianToeplitzLimit_of_gt (hβ : ons_betaC < β) : TorusPfaffianToeplitzLimit β :=
  torusPfaffianToeplitzLimit_of_sectorSquare (ons_betaC_pos.trans hβ) hβ.ne'
    fun N => ⟨_, torusSectorSquareLimit_mwDefectDet (ons_betaC_pos.trans hβ) hβ.ne' N,
      mcCoyWuSquareRootValue_mwDefectDet hβ N⟩

/-- **The McCoy–Wu Toeplitz identity above `β_c`**, with no hypothesis:
`⟨σ_{0,0} σ_{N,0}⟩⁺_β = D_N(φ_β)` for every `N`. -/
theorem mcCoyWuToeplitzIdentity_of_gt (hβ : ons_betaC < β) : McCoyWuToeplitzIdentity β :=
  mcCoyWuToeplitzIdentity_of_torusPfaffianToeplitzLimit hβ (torusPfaffianToeplitzLimit_of_gt hβ)

/-- **Yang's formula for the lattice magnetization**, with no hypothesis: above `β_c` the
plus-state spontaneous magnetization of the nearest-neighbour Ising model on `ℤ²` is
`(1 - sinh(2β)⁻⁴)^{1/8}`. -/
theorem ising2D_magnetization_eq_yang_uncond (hβ : ons_betaC < β) :
    Ising.magnetization 2 β = yangMagnetization β :=
  ising2D_magnetization_eq_yang_of_torusPfaffianToeplitzLimit hβ
    (torusPfaffianToeplitzLimit_of_gt hβ)

/-- The old three-`Prop` package of PR #36, minus the strong Szegő theorem, holds at every
`β > β_c`: the McCoy–Wu identity and row clustering. -/
theorem mcCoyWu_and_clustering_of_gt (hβ : ons_betaC < β) :
    McCoyWuToeplitzIdentity β ∧ PlusStateRowClustering β :=
  ⟨mcCoyWuToeplitzIdentity_of_gt hβ, plusStateRowClustering (ons_betaC_pos.trans hβ).le⟩

lemma ising2D_magnetization_eqOn_yang_uncond :
    EqOn (Ising.magnetization 2) yangMagnetization (Ioi ons_betaC) :=
  fun _ hβ => ising2D_magnetization_eq_yang_uncond hβ

lemma ising2D_magnetization_eventuallyEq_yang_uncond :
    Ising.magnetization 2 =ᶠ[𝓝[>] ons_betaC] yangMagnetization :=
  eventuallyEq_nhdsWithin_of_eqOn ising2D_magnetization_eqOn_yang_uncond

/-- **Lattice `β = 1/8` with amplitude**, with no hypothesis:
`m*(β) / (β - β_c)^{1/8} → 2^{7/16}` as `β → β_c⁺`. -/
theorem ising2D_magnetization_div_rpow_tendsto_uncond :
    Tendsto (fun β => Ising.magnetization 2 β / (β - ons_betaC) ^ (1 / 8 : ℝ))
      (𝓝[>] ons_betaC) (𝓝 yangAmplitude) := by
  refine yangMagnetization_div_rpow_tendsto.congr' ?_
  filter_upwards [ising2D_magnetization_eventuallyEq_yang_uncond] with β hβ
  rw [hβ]

/-- **Lattice `β = 1/8`, log form**, with no hypothesis:
`log m*(β) / log (β - β_c) → 1/8` as `β → β_c⁺`. -/
theorem ising2D_magnetization_log_div_log_tendsto_uncond :
    Tendsto (fun β => Real.log (Ising.magnetization 2 β) / Real.log (β - ons_betaC))
      (𝓝[>] ons_betaC) (𝓝 (1 / 8)) := by
  refine yangMagnetization_log_div_log_tendsto.congr' ?_
  filter_upwards [ising2D_magnetization_eventuallyEq_yang_uncond] with β hβ
  rw [hβ]

/-- The lattice magnetization is positive above Onsager's `β_c`. -/
theorem ising2D_magnetization_pos_uncond (hβ : ons_betaC < β) : 0 < Ising.magnetization 2 β := by
  rw [ising2D_magnetization_eq_yang_uncond hβ]
  exact yangMagnetization_pos hβ

/-- With no hypothesis, the library's `Ising.betaC 2 = inf {β ≥ 0 | m*(β) > 0}` is at most
Onsager's `β_c`. -/
theorem ising2D_betaC_le_ons_betaC_uncond : Ising.betaC 2 ≤ ons_betaC := by
  have hbdd : BddBelow (Ising.positiveMagnetizationSet 2) := ⟨0, fun _ h => h.1⟩
  refine le_of_forall_gt_imp_ge_of_dense fun β hβ => ?_
  exact csInf_le hbdd ⟨(ons_betaC_pos.trans hβ).le, ising2D_magnetization_pos_uncond hβ⟩

end Capstone

end StatMech.Onsager
