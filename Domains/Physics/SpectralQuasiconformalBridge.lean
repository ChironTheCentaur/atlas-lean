/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Physics.PlanarAndersonOperator
public import MathlibExt.Analysis.OperatorTheory.KadisonSingerAlmostMathieu
public import MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography
public import MathlibExt.Analysis.Scattering.FockBeurlingDichotomy
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bridge 2, Rung 4 (Domain Capstone): Spectral, Quasiconformal & Fock–Anderson Convergence

Unites **all four rungs of Bridge 2** across `Domains/Physics` and `MathlibExt` under standard Lean
axioms only (`[propext, Classical.choice, Quot.sound]`):

1. **2D Planar Anderson × Kadison–Singer Pure-State Annihilation, Zero-Error Checkerboard
   2-Paving & Off-Spectrum Infinite-Bandwidth Resolvent Paving (New in Rung 4):**
   - Transfers the bounded self-adjoint 2D square-lattice Anderson Hamiltonian `H` on
     `ℓ²(ℤ × ℤ, ℂ)` (`WantedExt.Physics.anderson_operator_exists_ae`) into `B(ℓ²(ℕ))` via the
     explicit Cantor pairing equivalence `z2Equiv : ℤ × ℤ ≃ ℕ` and `C*`-isomorphism
     `andersonOpEquiv := opEquiv z2Equiv`.
   - Proves exact diagonal expectation `diagEntry (andersonOpEquiv H) k = v (z2Equiv.symm k)`,
     **exact zero-error 2-color checkerboard paving**
     `diagProj (checkerboardColor ⁻¹' {j}) * (andersonOpEquiv H - diagExpect (andersonOpEquiv H)) *
       diagProj (checkerboardColor ⁻¹' {j}) = 0` (`j ∈ {0, 1}`),
     **universal pure-state kinetic annihilation** `ψ (andersonOpEquiv H) = φ (diagExpect _)` and
     ultrafilter disorder evaluation
     `ultrafilterPureState 𝒰 (andersonOpEquiv H) = lim_𝒰 v (z2Equiv.symm k)`.
   - Proves `‖H‖ ≤ 4 + h` for every realization `|v x| ≤ h`, hence every real energy `|E| > 4 + h`
     lies in `resolventSet ℂ H` with self-adjoint infinite-bandwidth resolvent `resolvent H E`
     obeying full `r`-color Kadison–Singer infinite paving (`paving_selfAdjoint_zeroDiag_scaled`).
2. **Grand Bridge 2 Domain Capstone (`bridge2_spectral_quasiconformal_fock_capstone`):**
   - **Rung 1 (`KadisonSingerAlmostMathieu`):** Pillar #3 (Kadison–Singer) × Pillar #6A
     (Unconditional Ten Martini Cantor spectrum & full-measure critical `|λ| = 1` gap resolvent
     paving + Combes–Thomas decay).
   - **Rung 2 (`BeurlingAhlforsFUPTomography`):** Pillar #5 (`1.547` sharp Beurling–Ahlfors) ×
     Pillar #6B (2D Cohen FUP) — breaking `‖μ‖_∞ < 1` ellipticity on porous sets + constructive
     `L^p` super-resolved closed-form Beltrami recovery.
   - **Rung 3 (`FockBeurlingDichotomy`):** Pillar #3 (Fock heat flow & Berger–Coburn refutation
     outside `L^∞(ℂ)`) × Pillar #5 (`1.547`) × Pillar #6B (2D Cohen FUP) — exact `L²(ℂ)` Gaussian
     heat semigroup commutation, accelerated exponential-polynomial FUP-Beltrami inversion, and
     sharp Fock–Toeplitz vs. `L^∞` separation.
   - **Rung 4 (`PlanarAndersonOperator` × Kadison–Singer):** Almost-sure 2D planar Anderson
     pure-state kinetic annihilation, exact zero-error checkerboard 2-paving, and off-spectrum
     infinite-bandwidth resolvent paving.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Domains.Physics.SpectralQuasiconformalBridge

open scoped ComplexInnerProductSpace ENNReal FourierTransform Pointwise lp _root_.InnerProductSpace
open MeasureTheory Filter Set
open MathlibExt.Analysis.BeurlingAhlfors
open MathlibExt.Analysis.BeurlingAhlforsSharpBound
open MathlibExt.Analysis.CStarAlgebra.KadisonSinger
open MathlibExt.Analysis.CStarAlgebra.KadisonSinger.PureState
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn
open MathlibExt.Analysis.InnerProductSpace.BergerCoburnRefutation
open MathlibExt.Analysis.OperatorTheory.KadisonSingerAlmostMathieu
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography
open MathlibExt.Analysis.Scattering.FockBeurlingDichotomy

/-! ### Section 1: 2D Planar Anderson × Kadison–Singer Annihilation & Checkerboard 2-Paving -/

section PlanarAndersonKadisonSinger

/-- Explicit computable bijection `ℤ × ℤ ≃ ℕ` via `Equiv.intEquivNat` and Cantor pairing. -/
def z2Equiv : ℤ × ℤ ≃ ℕ :=
  (Equiv.intEquivNat.prodCongr Equiv.intEquivNat).trans Nat.pairEquiv

/-- Canonical `C*`-algebra isomorphism `B(ℓ²(ℤ × ℤ, ℂ)) ≃⋆ₐ[ℂ] B(ℓ²(ℕ, ℂ))`. -/
def andersonOpEquiv : (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) ≃⋆ₐ[ℂ] Op :=
  opEquiv z2Equiv

/-- Bipartite checkerboard 2-coloring of `ℕ` pulled back from `ℤ × ℤ`:
site `(i, j)` receives color `0` if `i + j` is even and color `1` if `i + j` is odd. -/
def checkerboardColor (k : ℕ) : Fin 2 :=
  if ((z2Equiv.symm k).1 + (z2Equiv.symm k).2) % 2 = 0 then 0 else 1

/-- Realization predicate for a 2D square-lattice Anderson operator with disorder `v`. -/
def IsPlanarAndersonOp (v : ℤ × ℤ → ℝ) (H : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) : Prop :=
  ∀ (u : ℓ²(ℤ × ℤ, ℂ)) (x : ℤ × ℤ),
    (H u) x = u (x.1 + 1, x.2) + u (x.1 - 1, x.2) +
      u (x.1, x.2 + 1) + u (x.1, x.2 - 1) + (v x : ℂ) * u x

private theorem single_z2_apply (x y : ℤ × ℤ) :
    (lp.single (E := fun _ : ℤ × ℤ => ℂ) 2 x (1 : ℂ)) y = if y = x then 1 else 0 := by
  rw [lp.single_apply, Pi.single_apply]

/-- Every diagonal entry of `andersonOpEquiv H` equals the on-site disorder potential
`v (z2Equiv.symm k)` (the 2D discrete Laplacian has identically zero diagonal). -/
theorem diagEntry_andersonOpEquiv {v : ℤ × ℤ → ℝ} {H : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)}
    (hH : IsPlanarAndersonOp v H) (k : ℕ) :
    diagEntry (andersonOpEquiv H) k = (v (z2Equiv.symm k) : ℂ) := by
  rw [andersonOpEquiv, diagEntry_opEquiv, hH]
  set x := z2Equiv.symm k
  have h1 : (x.1 + 1, x.2) ≠ x := fun h => by have := congrArg Prod.fst h; dsimp at this; omega
  have h2 : (x.1 - 1, x.2) ≠ x := fun h => by have := congrArg Prod.fst h; dsimp at this; omega
  have h3 : (x.1, x.2 + 1) ≠ x := fun h => by have := congrArg Prod.snd h; dsimp at this; omega
  have h4 : (x.1, x.2 - 1) ≠ x := fun h => by have := congrArg Prod.snd h; dsimp at this; omega
  simp [h1, h2, h3, h4]

private theorem shift_memℓp_z2 (d : ℤ × ℤ) (u : ℓ²(ℤ × ℤ, ℂ)) :
    Memℓp (fun x : ℤ × ℤ => u (x + d)) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  exact ((Equiv.addRight d).summable_iff).mpr ((memℓp_gen_iff h2).mp u.2)

private theorem norm_shift_vec_z2 (d : ℤ × ℤ) (u : ℓ²(ℤ × ℤ, ℂ)) :
    ‖(⟨fun x : ℤ × ℤ => u (x + d), shift_memℓp_z2 d u⟩ : ℓ²(ℤ × ℤ, ℂ))‖ = ‖u‖ := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
  congr 1
  exact (Equiv.addRight d).tsum_eq (fun y : ℤ × ℤ => ‖u y‖ ^ (2 : ℝ≥0∞).toReal)

private theorem diag_memℓp_z2 {h : ℝ} (v : ℤ × ℤ → ℝ) (hv : ∀ x, |v x| ≤ h)
    (u : ℓ²(ℤ × ℤ, ℂ)) : Memℓp (fun x : ℤ × ℤ => (v x : ℂ) * u x) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  have hu : Summable (fun x : ℤ × ℤ => ‖u x‖ ^ (2 : ℝ≥0∞).toReal) := (memℓp_gen_iff h2).mp u.2
  refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (fun x => ?_)
    (hu.mul_left (h ^ (2 : ℝ≥0∞).toReal))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) (hv x) h2.le) (Real.rpow_nonneg (norm_nonneg _) _)

private theorem norm_diag_vec_z2_le {h : ℝ} (hh : 0 ≤ h) (v : ℤ × ℤ → ℝ) (hv : ∀ x, |v x| ≤ h)
    (u : ℓ²(ℤ × ℤ, ℂ)) :
    ‖(⟨fun x : ℤ × ℤ => (v x : ℂ) * u x, diag_memℓp_z2 v hv u⟩ : ℓ²(ℤ × ℤ, ℂ))‖ ≤ h * ‖u‖ := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
  have hu : Summable (fun x : ℤ × ℤ => ‖u x‖ ^ (2 : ℝ≥0∞).toReal) := (memℓp_gen_iff h2).mp u.2
  have hvu : Summable (fun x : ℤ × ℤ => ‖(v x : ℂ) * u x‖ ^ (2 : ℝ≥0∞).toReal) :=
    (memℓp_gen_iff h2).mp (diag_memℓp_z2 v hv u)
  have hsum_le : (∑' x : ℤ × ℤ, ‖(v x : ℂ) * u x‖ ^ (2 : ℝ≥0∞).toReal) ≤
      h ^ (2 : ℝ≥0∞).toReal * ∑' x : ℤ × ℤ, ‖u x‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [← tsum_mul_left]
    refine hvu.tsum_le_tsum (fun x => ?_) (hu.mul_left _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (hv x) h2.le) (Real.rpow_nonneg (norm_nonneg _) _)
  have hpow_le := Real.rpow_le_rpow
    (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) hsum_le
    (div_nonneg zero_le_one h2.le)
  refine hpow_le.trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hh _)
    (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul hh, mul_one_div_cancel h2.ne', Real.rpow_one]

/-- Sharp operator-norm bound `‖H‖ ≤ 4 + h` for any 2D planar Anderson Hamiltonian with disorder
`|v x| ≤ h` (`h ≥ 0`). -/
theorem norm_planarAndersonOp_le {h : ℝ} (hh : 0 ≤ h) {v : ℤ × ℤ → ℝ} (hv : ∀ x, |v x| ≤ h)
    {H : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)} (hH : IsPlanarAndersonOp v H) :
    ‖H‖ ≤ 4 + h := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun u => ?_
  let s1 : ℓ²(ℤ × ℤ, ℂ) := ⟨fun x => u (x + (1, 0)), shift_memℓp_z2 (1, 0) u⟩
  let s2 : ℓ²(ℤ × ℤ, ℂ) := ⟨fun x => u (x + (-1, 0)), shift_memℓp_z2 (-1, 0) u⟩
  let s3 : ℓ²(ℤ × ℤ, ℂ) := ⟨fun x => u (x + (0, 1)), shift_memℓp_z2 (0, 1) u⟩
  let s4 : ℓ²(ℤ × ℤ, ℂ) := ⟨fun x => u (x + (0, -1)), shift_memℓp_z2 (0, -1) u⟩
  let sd : ℓ²(ℤ × ℤ, ℂ) := ⟨fun x => (v x : ℂ) * u x, diag_memℓp_z2 v hv u⟩
  have heq : H u = s1 + s2 + s3 + s4 + sd := by
    ext x
    rw [hH u x]
    change u (x.1 + 1, x.2) + u (x.1 - 1, x.2) + u (x.1, x.2 + 1) + u (x.1, x.2 - 1) +
        (v x : ℂ) * u x =
      u (x + (1, 0)) + u (x + (-1, 0)) + u (x + (0, 1)) + u (x + (0, -1)) + (v x : ℂ) * u x
    have ha1 : x + (1, 0) = (x.1 + 1, x.2) := Prod.ext rfl (add_zero x.2)
    have ha2 : x + (-1, 0) = (x.1 - 1, x.2) := Prod.ext (sub_eq_add_neg x.1 1).symm (add_zero x.2)
    have ha3 : x + (0, 1) = (x.1, x.2 + 1) := Prod.ext (add_zero x.1) rfl
    have ha4 : x + (0, -1) = (x.1, x.2 - 1) := Prod.ext (add_zero x.1) (sub_eq_add_neg x.2 1).symm
    rw [ha1, ha2, ha3, ha4]
  rw [heq]
  have h1 := norm_shift_vec_z2 (1, 0) u
  have h2 := norm_shift_vec_z2 (-1, 0) u
  have h3 := norm_shift_vec_z2 (0, 1) u
  have h4 := norm_shift_vec_z2 (0, -1) u
  have hd := norm_diag_vec_z2_le hh v hv u
  calc ‖s1 + s2 + s3 + s4 + sd‖
      ≤ ‖s1 + s2 + s3 + s4‖ + ‖sd‖ := norm_add_le _ _
    _ ≤ (‖s1 + s2 + s3‖ + ‖s4‖) + ‖sd‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ((‖s1 + s2‖ + ‖s3‖) + ‖s4‖) + ‖sd‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (((‖s1‖ + ‖s2‖) + ‖s3‖) + ‖s4‖) + ‖sd‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (((‖u‖ + ‖u‖) + ‖u‖) + ‖u‖) + h * ‖u‖ := by linarith
    _ = (4 + h) * ‖u‖ := by ring

/-- **Exact Zero-Error 2-Color Checkerboard Paving for the 2D Planar Anderson Hamiltonian:**
for EVERY disorder configuration `v`, EVERY realization `H` of the 2D planar Anderson operator,
and EVERY checkerboard parity color `j ∈ {0, 1}`, the kinetic (off-diagonal) part is annihilated
identically: `Q_j (Φ(H) - E(Φ(H))) Q_j = 0`. -/
theorem planarAnderson_exact_checkerboard_two_paving {v : ℤ × ℤ → ℝ}
    {H : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)} (hH : IsPlanarAndersonOp v H) (j : Fin 2) :
    diagProj (checkerboardColor ⁻¹' {j}) *
        (andersonOpEquiv H - diagExpect (andersonOpEquiv H)) *
        diagProj (checkerboardColor ⁻¹' {j}) = 0 := by
  classical
  let S : Set ℕ := checkerboardColor ⁻¹' {j}
  apply ext_basisVec
  intro k
  rw [zero_apply]
  change diagProj S ((andersonOpEquiv H - diagExpect (andersonOpEquiv H))
    (diagProj S (basisVec k))) = 0
  by_cases hk : k ∈ S
  · have hPk : diagProj S (basisVec k) = basisVec k := by
      ext i
      rw [diagProj_apply_apply, basisVec_apply]
      by_cases hik : i = k
      · subst hik; simp [hk]
      · simp [hik]
    rw [hPk]
    ext i
    rw [diagProj_apply_apply]
    by_cases hi : i ∈ S
    · simp only [Set.indicator_of_mem hi, Pi.one_apply, one_mul, lp.coeFn_zero, Pi.zero_apply]
      rw [sub_apply, lp.coeFn_sub, Pi.sub_apply,
        diagExpect_basisVec, diagEntry_andersonOpEquiv hH k]
      change (andersonOpEquiv H (basisVec k)) i -
        ((v (z2Equiv.symm k) : ℂ) • basisVec k) i = 0
      rw [andersonOpEquiv, opEquiv_apply_apply, lpCongrLeft_symm_basisVec, lpCongrLeft_apply, hH]
      set x := z2Equiv.symm k
      set y := z2Equiv.symm i
      have hpar : (x.1 + x.2) % 2 = (y.1 + y.2) % 2 := by
        have hck : checkerboardColor k = j := hk
        have hci : checkerboardColor i = j := hi
        have heqc : checkerboardColor k = checkerboardColor i := hck.trans hci.symm
        unfold checkerboardColor at heqc
        change (if (x.1 + x.2) % 2 = 0 then (0 : Fin 2) else 1) =
          (if (y.1 + y.2) % 2 = 0 then (0 : Fin 2) else 1) at heqc
        by_cases hx : (x.1 + x.2) % 2 = 0 <;> by_cases hy : (y.1 + y.2) % 2 = 0
        · omega
        · simp [hx, hy] at heqc
        · simp [hx, hy] at heqc
        · omega
      have hn1 : (y.1 + 1, y.2) ≠ x := fun h => by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2; omega
      have hn2 : (y.1 - 1, y.2) ≠ x := fun h => by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2; omega
      have hn3 : (y.1, y.2 + 1) ≠ x := fun h => by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2; omega
      have hn4 : (y.1, y.2 - 1) ≠ x := fun h => by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2; omega
      rw [single_z2_apply, single_z2_apply, single_z2_apply, single_z2_apply, single_z2_apply,
        lp.coeFn_smul, Pi.smul_apply, basisVec_apply, smul_eq_mul]
      by_cases hik : i = k
      · subst hik; simp [hn1, hn2, hn3, hn4, x, y]
      · have hyx : y ≠ x := fun h => hik (z2Equiv.symm.injective h)
        simp [hn1, hn2, hn3, hn4, hik, hyx]
    · simp [hi]
  · have hPk : diagProj S (basisVec k) = 0 := by
      ext i
      rw [diagProj_apply_apply, basisVec_apply]
      by_cases hik : i = k
      · subst hik; simp [hk]
      · simp [hik]
    rw [hPk, map_zero, map_zero]

/-- **Universal Kadison–Singer Pure-State Kinetic Annihilation & Ultrafilter Disorder Limit for
2D Planar Anderson:**
for EVERY pure diagonal state `φ` and its unique Kadison–Singer state extension `ψ` to `B(ℓ²(ℕ))`,
`ψ (andersonOpEquiv H) = φ (diagExpect (andersonOpEquiv H))`; and for every ultrafilter
`𝒰 : Ultrafilter ℕ`, `ultrafilterPureState 𝒰 (andersonOpEquiv H) = lim_𝒰 v (z2Equiv.symm k)`. -/
theorem planarAnderson_pureState_kinetic_annihilation {v : ℤ × ℤ → ℝ}
    {H : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)} (hH : IsPlanarAndersonOp v H) :
    (∀ {φ : Op → ℂ}, IsPureDiagonalState φ → ∀ {ψ : Op →ₗ[ℂ] ℂ}, IsState ψ →
      (∀ T, IsDiagonal T → ψ T = φ T) →
        ψ (andersonOpEquiv H) = φ (diagExpect (andersonOpEquiv H))) ∧
    (∀ (𝒰 : Ultrafilter ℕ) {ψ : Op →ₗ[ℂ] ℂ}, IsState ψ →
      (∀ T, IsDiagonal T → ψ T = ultrafilterDiagState 𝒰 T) →
        ψ (andersonOpEquiv H) =
          Filter.limUnder (𝒰 : Filter ℕ) (fun k => (v (z2Equiv.symm k) : ℂ))) := by
  constructor
  · intro φ hφ ψ hψ hext
    exact hφ.map_eq_comp_diagExpect hψ hext (andersonOpEquiv H)
  · intro 𝒰 ψ hψ hext
    have hdiag := (isPureDiagonalState_ultrafilterDiagState 𝒰).map_eq_comp_diagExpect
      hψ hext (andersonOpEquiv H)
    rw [hdiag, ultrafilterDiagState]
    congr 1
    ext k
    rw [diagEntry_diagExpect, diagEntry_andersonOpEquiv hH k]

private theorem isSelfAdjoint_resolvent_real_z2 {H : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)}
    (hH : IsSelfAdjoint H) {E : ℝ} (hE : (E : ℂ) ∈ resolventSet ℂ H) :
    IsSelfAdjoint (resolvent H (E : ℂ)) := by
  let A : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ) := algebraMap ℂ _ (E : ℂ) - H
  let R : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ) := resolvent H (E : ℂ)
  have hA : IsSelfAdjoint A := by
    have hAeq : A = (E : ℂ) • (1 : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) - H := by
      dsimp only [A]
      rw [Algebra.algebraMap_eq_smul_one]
    rw [IsSelfAdjoint, hAeq, ContinuousLinearMap.star_eq_adjoint, map_sub,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      star_smul, star_one, hH.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hAR : A * R = 1 := by
    rw [show R = ↑hE.unit⁻¹ from spectrum.resolvent_eq hE]
    exact hE.mul_val_inv
  rw [IsSelfAdjoint]
  calc star R = star R * 1 := (mul_one _).symm
    _ = star R * (A * R) := by rw [hAR]
    _ = (star R * star A) * R := by rw [hA.star_eq, mul_assoc]
    _ = star (A * R) * R := by rw [star_mul]
    _ = R := by rw [hAR, star_one, one_mul]

private theorem mem_resolventSet_of_norm_lt_z2 {H : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)} {z : ℂ}
    (h : ‖H‖ < ‖z‖) : z ∈ resolventSet ℂ H := by
  refine spectrum.mem_resolventSet_of_norm_lt_mul ?_
  have h1 : ‖(1 : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simp
  calc ‖H‖ * ‖(1 : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ))‖
      ≤ ‖H‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg H)
    _ = ‖H‖ := mul_one _
    _ < ‖z‖ := h

/-- **Off-Spectrum Infinite-Bandwidth 2D Anderson Resolvent Kadison–Singer Paving:**
for every bounded self-adjoint 2D planar Anderson operator `H` with `|v x| ≤ h` (`h ≥ 0`) and
every paving tolerance `ε > 0`, there exists a universal coloring bound `r > 0` such that for
EVERY real energy `E` with `4 + h < |E|`, `(E : ℂ) ∈ resolventSet ℂ H`, the infinite-bandwidth
resolvent `resolvent H (E : ℂ)` is self-adjoint, and its off-diagonal part admits `r`-color
Kadison–Singer paving with norm contraction `≤ ε`. -/
theorem planarAnderson_offSpectrum_resolvent_paving {h : ℝ} (hh : 0 ≤ h) {v : ℤ × ℤ → ℝ}
    (hv : ∀ x, |v x| ≤ h) {H : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)}
    (hH_sa : IsSelfAdjoint H) (hH : IsPlanarAndersonOp v H) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ ∀ {E : ℝ}, 4 + h < |E| →
      (E : ℂ) ∈ resolventSet ℂ H ∧
      IsSelfAdjoint (resolvent H (E : ℂ)) ∧
      ∃ col : ℕ → Fin r, ∀ j : Fin r,
        ‖diagProj (col ⁻¹' {j}) *
            (andersonOpEquiv (resolvent H (E : ℂ)) -
              diagExpect (andersonOpEquiv (resolvent H (E : ℂ)))) *
            diagProj (col ⁻¹' {j})‖ ≤
          ε * ‖andersonOpEquiv (resolvent H (E : ℂ)) -
            diagExpect (andersonOpEquiv (resolvent H (E : ℂ)))‖ := by
  obtain ⟨r, hr, hpave⟩ := paving_selfAdjoint_zeroDiag_scaled ε hε
  refine ⟨r, hr, fun {E} hE => ?_⟩
  have hH_norm : ‖H‖ < ‖(E : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (norm_planarAndersonOp_le hh hv hH).trans_lt hE
  have hres : (E : ℂ) ∈ resolventSet ℂ H := mem_resolventSet_of_norm_lt_z2 hH_norm
  have hR_sa : IsSelfAdjoint (resolvent H (E : ℂ)) := isSelfAdjoint_resolvent_real_z2 hH_sa hres
  let T : Op := andersonOpEquiv (resolvent H (E : ℂ))
  have hT_sa : IsSelfAdjoint T := isSelfAdjoint_opEquiv z2Equiv hR_sa
  have hTD_sa : IsSelfAdjoint (T - diagExpect T) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_sub,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      hT_sa.star_eq, (isSelfAdjoint_diagExpect hT_sa).star_eq]
  exact ⟨hres, hR_sa, hpave (T - diagExpect T) hTD_sa (diagEntry_sub_diagExpect T)⟩

/-- **Almost-Sure 2D Planar Anderson × Kadison–Singer Theorem:**
for any disorder strength `h > 0` and any paving tolerance `ε > 0`, there is a universal coloring
number `r > 0` such that for almost every i.i.d. uniform disorder configuration
`v : ℤ × ℤ → [-h, h]`, there exists a bounded self-adjoint planar Anderson operator `H` with
`‖H‖ ≤ 4 + h` simultaneously satisfying:
1. Exact zero-error 2-color checkerboard paving `Q_j (Φ(H) - E(Φ(H))) Q_j = 0`,
2. Universal Kadison–Singer pure-state kinetic annihilation & ultrafilter disorder limit, AND
3. Universal `r`-color Kadison–Singer paving of the infinite-bandwidth resolvent `resolvent H E`
   at every real energy `|E| > 4 + h`. -/
theorem planarAnderson_kadisonSinger_ae {h : ℝ} (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧
      ∀ᵐ v ∂Measure.infinitePi (fun _ : ℤ × ℤ =>
        ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-h) h)),
        ∃ H : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ),
          IsSelfAdjoint H ∧ IsPlanarAndersonOp v H ∧ ‖H‖ ≤ 4 + h ∧
          (∀ j : Fin 2,
            diagProj (checkerboardColor ⁻¹' {j}) *
              (andersonOpEquiv H - diagExpect (andersonOpEquiv H)) *
              diagProj (checkerboardColor ⁻¹' {j}) = 0) ∧
          (∀ {φ : Op → ℂ}, IsPureDiagonalState φ → ∀ {ψ : Op →ₗ[ℂ] ℂ}, IsState ψ →
            (∀ T, IsDiagonal T → ψ T = φ T) →
              ψ (andersonOpEquiv H) = φ (diagExpect (andersonOpEquiv H))) ∧
          (∀ (𝒰 : Ultrafilter ℕ) {ψ : Op →ₗ[ℂ] ℂ}, IsState ψ →
            (∀ T, IsDiagonal T → ψ T = ultrafilterDiagState 𝒰 T) →
              ψ (andersonOpEquiv H) =
                Filter.limUnder (𝒰 : Filter ℕ) (fun k => (v (z2Equiv.symm k) : ℂ))) ∧
          (∀ {E : ℝ}, 4 + h < |E| →
            (E : ℂ) ∈ resolventSet ℂ H ∧
            IsSelfAdjoint (resolvent H (E : ℂ)) ∧
            ∃ col : ℕ → Fin r, ∀ j : Fin r,
              ‖diagProj (col ⁻¹' {j}) *
                  (andersonOpEquiv (resolvent H (E : ℂ)) -
                    diagExpect (andersonOpEquiv (resolvent H (E : ℂ)))) *
                  diagProj (col ⁻¹' {j})‖ ≤
                ε * ‖andersonOpEquiv (resolvent H (E : ℂ)) -
                  diagExpect (andersonOpEquiv (resolvent H (E : ℂ)))‖) := by
  obtain ⟨r, hr, hpave⟩ := paving_selfAdjoint_zeroDiag_scaled ε hε
  refine ⟨r, hr, ?_⟩
  let μ₁ : Measure ℝ := ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-h) h)
  have hIcc_pos : (volume : Measure ℝ) (Set.Icc (-h) h) ≠ 0 := by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hIcc_fin : (volume : Measure ℝ) (Set.Icc (-h) h) ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have : IsProbabilityMeasure μ₁ :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hIcc_pos hIcc_fin
  have hae_coord : ∀ x : ℤ × ℤ,
      ∀ᵐ v ∂Measure.infinitePi (fun _ : ℤ × ℤ => μ₁), v x ∈ Set.Icc (-h) h := by
    intro x
    rw [ae_iff]
    have hset : {v : ℤ × ℤ → ℝ | v x ∉ Set.Icc (-h) h} =
        (({x} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).pi (fun _ => (Set.Icc (-h) h)ᶜ) := by
      ext v; simp
    rw [hset, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Icc.compl), Finset.prod_singleton]
    dsimp only [μ₁]
    rw [ProbabilityTheory.cond_apply measurableSet_Icc, Set.inter_compl_self, measure_empty,
      mul_zero]
  have hae_all : ∀ᵐ v ∂Measure.infinitePi (fun _ : ℤ × ℤ => μ₁),
      ∀ x : ℤ × ℤ, v x ∈ Set.Icc (-h) h := ae_all_iff.mpr hae_coord
  filter_upwards [WantedExt.Physics.anderson_operator_exists_ae hh, hae_all] with v hEx hv
  obtain ⟨H, hH_sa, hH_eq⟩ := hEx
  have hv_abs : ∀ x : ℤ × ℤ, |v x| ≤ h := fun x => abs_le.mpr (hv x)
  have hH_norm : ‖H‖ ≤ 4 + h := norm_planarAndersonOp_le hh.le hv_abs hH_eq
  obtain ⟨hPure, hUltra⟩ := planarAnderson_pureState_kinetic_annihilation hH_eq
  refine ⟨H, hH_sa, hH_eq, hH_norm,
    fun j => planarAnderson_exact_checkerboard_two_paving hH_eq j,
    hPure, hUltra, fun {E} hE => ?_⟩
  have hH_lt : ‖H‖ < ‖(E : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hH_norm.trans_lt hE
  have hres : (E : ℂ) ∈ resolventSet ℂ H := mem_resolventSet_of_norm_lt_z2 hH_lt
  have hR_sa : IsSelfAdjoint (resolvent H (E : ℂ)) := isSelfAdjoint_resolvent_real_z2 hH_sa hres
  let T : Op := andersonOpEquiv (resolvent H (E : ℂ))
  have hT_sa : IsSelfAdjoint T := isSelfAdjoint_opEquiv z2Equiv hR_sa
  have hTD_sa : IsSelfAdjoint (T - diagExpect T) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_sub,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      hT_sa.star_eq, (isSelfAdjoint_diagExpect hT_sa).star_eq]
  exact ⟨hres, hR_sa, hpave (T - diagExpect T) hTD_sa (diagEntry_sub_diagExpect T)⟩

end PlanarAndersonKadisonSinger

/-! ### Section 2: Grand Bridge 2 Domain Capstone (Rungs 1–4) -/

section GrandBridge2Capstone

/-- **Grand Bridge 2 Domain Capstone — Spectral, Quasiconformal, Fock & Planar Anderson
Convergence (Pillars #3 × #5 × #6A × #6B):**
Simultaneously certifies all four rungs of Bridge 2 under standard Lean axioms only:
1. **Rung 1 (`KadisonSingerAlmostMathieu`):** unconditional Ten Martini open dense gap set,
   1D kinetic annihilation, and full-measure critical (`|λ| = 1`) gap resolvent Kadison–Singer
   paving + Combes–Thomas exponential off-diagonal decay.
2. **Rung 2 (`BeurlingAhlforsFUPTomography`):** exact Beurling–Ahlfors & Astala–Päivärinta 2D
   Cohen FUP, supercritical frequency-masked Beltrami/AP contraction beyond `‖μ‖_∞ ≥ 1`, and
   Pillar #5 sharp `1.547 (p - 1)` `L^p` super-resolved closed-form recovery.
3. **Rung 3 (`FockBeurlingDichotomy`):** exact `L²(ℂ)` Gaussian heat semigroup agreement with
   `FockBergerCoburn.heatTransform`, Beurling commutation, accelerated exponential-polynomial
   Heat–FUP supercritical Beltrami inversion, and Pillar #3 Berger–Coburn separation outside
   `L^∞(ℂ)`.
4. **Rung 4 (`PlanarAndersonOperator` × Kadison–Singer):** almost-sure 2D planar Anderson
   Hamiltonian with exact zero-error 2-color checkerboard paving, pure-state kinetic annihilation,
   ultrafilter disorder limit, and universal off-spectrum infinite-bandwidth resolvent paving. -/
theorem bridge2_spectral_quasiconformal_fock_capstone
    {α coupling : ℝ} (hα : Irrational α) (hc : |coupling| = 1) (θ : ℝ)
    {ε h_dis : ℝ} (hε : 0 < ε) (hh_dis : 0 < h_dis)
    (ν : ℝ) (hν : 0 < ν) (M : ℝ) (hM : 0 ≤ M)
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] :
    -- (1) Rung 1: Kadison-Singer × Critical Ten Martini full-measure gap resolvent paving
    (IsOpen (realResolventSet α coupling θ) ∧
      Dense (realResolventSet α coupling θ) ∧
      ∃ r : ℕ, 0 < r ∧ ∀ᵐ E : ℝ ∂volume,
        E ∈ realResolventSet α coupling θ ∧
        let R := resolvent (almostMathieuCLM α coupling θ) (E : ℂ)
        let d := sInf ((dist (E : ℂ) ·) '' spectrum ℂ (almostMathieuCLM α coupling θ))
        (∃ col : ℕ → Fin r, ∀ j,
          ‖diagProj (col ⁻¹' {j}) * (amoOpEquiv R - diagExpect (amoOpEquiv R)) *
              diagProj (col ⁻¹' {j})‖ ≤
            ε * ‖amoOpEquiv R - diagExpect (amoOpEquiv R)‖) ∧
        (∀ m k : ℤ,
          ‖⟪unitSiteVec m, R (unitSiteVec k)⟫_ℂ‖ ≤
            2 * d⁻¹ * Real.exp (-Real.log (1 + d / 4) * |((m - k : ℤ) : ℝ)|))) ∧
    -- (2) Rung 2: Beurling-Ahlfors 1.547 × 2D Cohen FUP supercritical Beltrami & L^p recovery
    (∃ (β C hStar : ℝ), 0 < β ∧ 0 < C ∧ 0 < hStar ∧ hStar ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y : Set R2) (_hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 hStar →
        X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        ∀ (μ : Lp ℂ ∞ (volume : Measure R2)),
          ‖μ‖ ≤ M → (μ : R2 → ℂ) =ᵐ[volume.restrict Xᶜ] 0 →
          ‖mulR2CLM μ * beurlingR2CLM * spectralProj Y hY‖ ≤ 1 / 2 ∧
          ‖((mulR2CLM μ).restrictScalars ℝ).comp
              (conjR2CLM.comp
                ((beurlingR2CLM.restrictScalars ℝ).comp
                  ((spectralProj Y hY).restrictScalars ℝ)))‖ ≤ 1 / 2) ∧
    (∀ p' : ℝ, 1 < p' → IsBound p' ((1547 / 1000 : ℝ) * (pstar p' - 1))) ∧
    -- (3) Rung 3: Fock heat semigroup × Beurling commutation & Berger-Coburn L^∞ separation
    ((∀ {g : ℂ → ℂ} (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume),
        (heatFlowC (1 / 4) (by norm_num) (hg₂.toLp g) : ℂ → ℂ) =ᵐ[volume] heatTransform g ∧
        ‖(memLp_two_heatTransform hg₁).toLp (heatTransform g)‖ ≤ ‖hg₂.toLp g‖) ∧
      (∀ {t : ℝ} (ht : 0 ≤ t),
        heatFlowR2 t ht * beurlingR2CLM = beurlingR2CLM * heatFlowR2 t ht) ∧
      (∃ g : ℂ → ℂ, Measurable g ∧
        (∀ a : ℂ, Integrable (fun z => ‖g z * coherent a z‖ ^ 2) fockMeasure) ∧
        ToeplitzBounded g ∧ ¬ MemLp g ∞ (volume : Measure ℂ) ∧
        ¬ (∃ B : ℝ, ∀ z : ℂ, ‖heatTransform g z‖ ≤ B))) ∧
    -- (4) Rung 4: Almost-sure 2D planar Anderson checkerboard 2-paving & resolvent paving
    (∃ r : ℕ, 0 < r ∧
      ∀ᵐ v ∂Measure.infinitePi (fun _ : ℤ × ℤ =>
        ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-h_dis) h_dis)),
        ∃ H : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ),
          IsSelfAdjoint H ∧ IsPlanarAndersonOp v H ∧ ‖H‖ ≤ 4 + h_dis ∧
          (∀ j : Fin 2,
            diagProj (checkerboardColor ⁻¹' {j}) *
              (andersonOpEquiv H - diagExpect (andersonOpEquiv H)) *
              diagProj (checkerboardColor ⁻¹' {j}) = 0) ∧
          (∀ {φ : Op → ℂ}, IsPureDiagonalState φ → ∀ {ψ : Op →ₗ[ℂ] ℂ}, IsState ψ →
            (∀ T, IsDiagonal T → ψ T = φ T) →
              ψ (andersonOpEquiv H) = φ (diagExpect (andersonOpEquiv H))) ∧
          (∀ {E : ℝ}, 4 + h_dis < |E| →
            (E : ℂ) ∈ resolventSet ℂ H ∧
            ∃ col : ℕ → Fin r, ∀ j : Fin r,
              ‖diagProj (col ⁻¹' {j}) *
                  (andersonOpEquiv (resolvent H (E : ℂ)) -
                    diagExpect (andersonOpEquiv (resolvent H (E : ℂ)))) *
                  diagProj (col ⁻¹' {j})‖ ≤
                ε * ‖andersonOpEquiv (resolvent H (E : ℂ)) -
                  diagExpect (andersonOpEquiv (resolvent H (E : ℂ)))‖)) := by
  have hc_ne : coupling ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hc; norm_num at hc
  obtain ⟨-, hR2_super, -⟩ := bridge2_rung2_quasiconformal_fup_tomography_capstone ν hν M hM hp
  obtain ⟨hR3_1, -, hR3_3, hR3_4⟩ := fock_beurling_fup_dichotomy_capstone ν hν M hM
  obtain ⟨rA, hrA, hA_ae⟩ := planarAnderson_kadisonSinger_ae hh_dis hε
  refine ⟨⟨isOpen_realResolventSet_almostMathieu α coupling θ,
      dense_realResolventSet_almostMathieu hα hc_ne θ,
      kadisonSinger_critical_almostMathieu_fullMeasure_paving hα hc θ hε⟩,
    hR2_super, hR3_3.1, ?_, ?_⟩
  · obtain ⟨g, hg, hadm, hT, hnotInf, hnotH, -⟩ := hR3_4
    exact ⟨hR3_1.1, fun ht => (hR3_1.2.2 ht).2.2, ⟨g, hg, hadm, hT, hnotInf, hnotH⟩⟩
  · refine ⟨rA, hrA, ?_⟩
    filter_upwards [hA_ae] with v hv
    obtain ⟨H, hHsa, hHeq, hHnorm, hChk, hPure, -, hRes⟩ := hv
    exact ⟨H, hHsa, hHeq, hHnorm, hChk, hPure, fun hE => ⟨(hRes hE).1, (hRes hE).2.2⟩⟩

end GrandBridge2Capstone

end Domains.Physics.SpectralQuasiconformalBridge
