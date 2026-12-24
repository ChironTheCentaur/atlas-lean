/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RawDiffInversion
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SmearedCorrelation
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CutoffCalculus

/-!
# The cut-off transform of a product cutoff is a smeared correlation (Qiu, `sec:raw`, 3e-3d)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:raw`: "a product cutoff gives exactly the smeared form of `eq:mesh`, with coefficient
phases moving with the centers". For per-point coefficients `φ_i : ℤ³ →₀ ℂ` let
`ptCut φ (Z) = ∏_i φ_i(Z_i)` on the flattened lattice `ℤ^{3k}`. Then

* `prodCut_eq_ptCut`: a coordinate product cutoff (`CutoffCalculus.prodCut`) is the point
  product of its per-point factors `ptProd`;
* `Hcut_ptCut`: `H_{ptCut φ}(Y, ξ) = fieldNorm⁻ᵏ 𝔼 ∏_i smAt (Y_i) (phased φ_i)`, where
  `phased` multiplies `φ_i` by its share `e^{-i ξ_i·z/n}` of the Fourier phase.
-/

@[expose] public section

open MeasureTheory Finset Complex
open scoped BoundedContinuousFunction

namespace StatMech.Ising.Scaling.HcutSmeared

open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling.Transfer StatMech.ConfigSpace
open StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.SmearedObservables StatMech.Ising.Scaling.SmearedCorrelation
open StatMech.Ising.Scaling.CutoffBinomial StatMech.Ising.Scaling.RawDiffInversion

theorem flatSite_unflat (k : ℕ) (Y : Fin (k * 3) → ℤ) : flatSite k (unflat k Y) = Y := by
  funext a
  change Y (finProdFinEquiv (finProdFinEquiv.symm a)) = Y a
  rw [Equiv.apply_symm_apply]

theorem flatSite_add (k : ℕ) (X W : Fin k → Site 3) :
    flatSite k X + flatSite k W = flatSite k (X + W) := rfl

theorem flatSite_injective (k : ℕ) : Function.Injective (flatSite k) := fun X W h => by
  rw [← unflat_flatSite k X, h, unflat_flatSite]

/-- The product cutoff `Z ↦ ∏_i φ_i(Z_i)` on `ℤ^{3k}`. -/
noncomputable def ptCut (k : ℕ) (φ : Fin k → Site 3 →₀ ℂ) : (Fin (k * 3) → ℤ) →₀ ℂ :=
  Finsupp.onFinset ((Fintype.piFinset fun i => (φ i).support).image (flatSite k))
    (fun Z => ∏ i, φ i (unflat k Z i)) (fun Z hZ => by
      refine mem_image.2 ⟨unflat k Z, Fintype.mem_piFinset.2 fun i => ?_, flatSite_unflat k Z⟩
      exact Finsupp.mem_support_iff.2 fun h0 => hZ (prod_eq_zero (mem_univ i) h0))

theorem ptCut_apply (k : ℕ) (φ : Fin k → Site 3 →₀ ℂ) (Z : Fin (k * 3) → ℤ) :
    ptCut k φ Z = ∏ i, φ i (unflat k Z i) := rfl

/-- The per-point factor `z ↦ ∏_l φ_{(i,l)}(z_l)` of a coordinate product cutoff. -/
noncomputable def ptProd (k : ℕ) (φ : Fin (k * 3) → ℤ →₀ ℂ) (i : Fin k) : Site 3 →₀ ℂ :=
  Finsupp.onFinset (Fintype.piFinset fun l => (φ (finProdFinEquiv (i, l))).support)
    (fun z => ∏ l, φ (finProdFinEquiv (i, l)) (z l)) (fun z hz =>
      Fintype.mem_piFinset.2 fun l =>
        Finsupp.mem_support_iff.2 fun h0 => hz (prod_eq_zero (mem_univ l) h0))

theorem ptProd_apply (k : ℕ) (φ : Fin (k * 3) → ℤ →₀ ℂ) (i : Fin k) (z : Site 3) :
    ptProd k φ i z = ∏ l, φ (finProdFinEquiv (i, l)) (z l) := rfl

/-- A coordinate product cutoff is a point product cutoff. -/
theorem prodCut_eq_ptCut (k : ℕ) (φ : Fin (k * 3) → ℤ →₀ ℂ) :
    CutoffCalculus.prodCut φ = ptCut k (ptProd k φ) := by
  ext Z
  rw [CutoffCalculus.prodCut_apply, ptCut_apply, ← Equiv.prod_comp finProdFinEquiv,
    Fintype.prod_prod_type]
  rfl

/-- The share of the Fourier phase carried by the point `i`: `e^{-i Σ_j ξ_{(i,j)} z_j / n}`. -/
noncomputable def ptPhase (k n : ℕ) (ξ : Fin (k * 3) → ℝ) (i : Fin k) (z : Site 3) : ℂ :=
  Complex.exp (-(I * (((∑ j, ξ (finProdFinEquiv (i, j)) * (z j : ℝ)) / n : ℝ) : ℂ)))

theorem ptPhase_ne_zero (k n : ℕ) (ξ : Fin (k * 3) → ℝ) (i : Fin k) (z : Site 3) :
    ptPhase k n ξ i z ≠ 0 := Complex.exp_ne_zero _

theorem norm_ptPhase (k n : ℕ) (ξ : Fin (k * 3) → ℝ) (i : Fin k) (z : Site 3) :
    ‖ptPhase k n ξ i z‖ = 1 := by
  rw [ptPhase, Complex.norm_exp]
  simp

theorem phase_flatSite (k n : ℕ) (ξ : Fin (k * 3) → ℝ) (W : Fin k → Site 3) :
    phase n ξ (flatSite k W) = ∏ i, ptPhase k n ξ i (W i) := by
  rw [phase]
  simp only [ptPhase]
  rw [← Complex.exp_sum]
  congr 1
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [flatSite, Equiv.symm_apply_apply]
  push_cast
  rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib]

/-- `φ_i` times its phase share. -/
noncomputable def phased (k n : ℕ) (ξ : Fin (k * 3) → ℝ) (φ : Fin k → Site 3 →₀ ℂ) (i : Fin k) :
    Site 3 →₀ ℂ :=
  Finsupp.onFinset (φ i).support (fun z => φ i z * ptPhase k n ξ i z) (fun z hz =>
    Finsupp.mem_support_iff.2 fun h0 => hz (by rw [h0, zero_mul]))

theorem phased_apply (k n : ℕ) (ξ : Fin (k * 3) → ℝ) (φ : Fin k → Site 3 →₀ ℂ) (i : Fin k)
    (z : Site 3) : phased k n ξ φ i z = φ i z * ptPhase k n ξ i z := rfl

theorem support_phased (k n : ℕ) (ξ : Fin (k * 3) → ℝ) (φ : Fin k → Site 3 →₀ ℂ) (i : Fin k) :
    (phased k n ξ φ i).support = (φ i).support := by
  rw [phased, Finsupp.support_onFinset]
  refine filter_true_of_mem fun z hz => ?_
  exact mul_ne_zero (Finsupp.mem_support_iff.1 hz) (ptPhase_ne_zero _ _ _ _ _)

theorem norm_phased (k n : ℕ) (ξ : Fin (k * 3) → ℝ) (φ : Fin k → Site 3 →₀ ℂ) (i : Fin k)
    (z : Site 3) : ‖phased k n ξ φ i z‖ = ‖φ i z‖ := by
  rw [phased_apply, norm_mul, norm_ptPhase, mul_one]

theorem integral_prod_spinC {k : ℕ} (Y : Fin k → Site 3) :
    ∫ ω, (∏ i, spinC (Y i)) ω ∂(critFree 3) = ((spinCorr 3 k Y : ℝ) : ℂ) := by
  rw [spinCorr, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp

/-- **The product cutoff gives the smeared form** (Qiu, `sec:raw`):
`H_{∏ φ}(Y, ξ) = fieldNorm⁻ᵏ 𝔼 ∏_i Σ_z φ_i(z) e^{-i ξ_i·z/n} σ_{Y_i + z}`. -/
theorem Hcut_ptCut (k n : ℕ) (hn : 0 < n) (ξ : Fin (k * 3) → ℝ) (φ : Fin k → Site 3 →₀ ℂ)
    (Y : Fin k → Site 3) :
    Hcut n ξ (flatCorr n k) (ptCut k φ) (flatSite k Y) =
      ((fieldNorm 3 n ^ k : ℝ) : ℂ)⁻¹ *
        ∫ ω, (∏ i, smAt (Y i) (phased k n ξ φ i)) ω ∂(critFree 3) := by
  rw [Hcut_apply, integral_prod_smAt]
  simp_rw [support_phased]
  have hsub : (ptCut k φ).support ⊆
      (Fintype.piFinset fun i => (φ i).support).image (flatSite k) := Finsupp.support_onFinset_subset
  have hsum := sum_subset hsub
    (f := fun Z => flatCorr n k (flatSite k Y + Z) * ptCut k φ Z * phase n ξ Z)
    (fun Z _ hZ => by simp only [Finsupp.notMem_support_iff.1 hZ, mul_zero, zero_mul])
  rw [hsum, sum_image fun X _ W _ h => flatSite_injective k h]
  simp_rw [mul_sum]
  refine sum_congr rfl fun W _ => ?_
  rw [flatSite_add, flatCorr, unflat_flatSite, ptCut_apply, unflat_flatSite, phase_flatSite]
  simp only [phased_apply, prod_mul_distrib]
  have hY : ∫ ω, (∏ i, spinC (Y i + W i)) ω ∂(critFree 3) = ((spinCorr 3 k (Y + W) : ℝ) : ℂ) :=
    integral_prod_spinC (Y + W)
  rw [hY, normCorr]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  rw [mul_comm 3 k]
  field_simp
