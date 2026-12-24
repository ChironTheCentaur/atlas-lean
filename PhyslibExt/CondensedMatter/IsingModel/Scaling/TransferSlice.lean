/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TransferDecay
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TransferStepLattice

/-!
# Holomorphic slices of lattice shift correlations (Qiu, `sec:raw`, piece 3e-3a)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:raw`: for a transfer step `τ_β` on `L²(critFree d)` (axial or face diagonal) and
observables `a`, `c` sitting `ℓ` steps inside the two half spaces,

* `inner_S_pow_eq_shift`: `(A, S^m B) = ⟪a, τ_{(m - 2ℓ)β} c⟫` (`eq:mesh` with stationarity);
* `exists_slice`: "the multiplier `t^{2ℓ+nz}` … gives a uniformly bounded holomorphic
  interpolation": if `8 u n < 2ℓ` there is `f` holomorphic on `|s| ≤ 8u`, bounded there by
  `‖a‖ ‖c‖`, with `f (j / n) = ⟪a, τ_{jβ} c⟫` for every integer `j > -2ℓ`.
-/

@[expose] public section

open UniformSpace Metric MeasureTheory

namespace StatMech.Ising.Scaling.TransferSlice

open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising.Scaling.ReflectionSemigroup
open StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.TransferStep StatMech.Ising.Scaling.TransferStepLattice

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

variable {d : ℕ} {R : Lp ℂ 2 (critFree d) →ₗᵢ[ℂ] Lp ℂ 2 (critFree d)}
  {V : Submodule ℂ (Lp ℂ 2 (critFree d))} [hF : Fact ((∀ x, R (R x) = x) ∧ IsRP R V)]

/-- `(A, S^m B) = ⟪a, τ_{(m - 2ℓ)β} c⟫` for a step `U = τ_β`. -/
theorem inner_S_pow_eq_shift (hd : 2 < d) (D : StepData R V) (β : Site d)
    (hU : ∀ x, D.U x = stepL2 hd β x) (hU' : ∀ x, D.U' x = stepL2 hd (-β) x)
    (a c : Lp ℂ 2 (critFree d)) (ℓ m : ℕ) (ha : (⇑D.U')^[ℓ] (R a) ∈ V)
    (hc : (⇑D.U')^[ℓ] c ∈ V) :
    ⟪((OSVec.mk _ ha : OSVec R V) : Completion (OSVec R V)),
        (D.S ^ m) ((OSVec.mk _ hc : OSVec R V) : Completion (OSVec R V))⟫ =
      ⟪a, stepL2 hd (((m : ℤ) - 2 * ℓ) • β) c⟫ := by
  rw [StepData.inner_S_pow_mk]
  have e1 : (⇑D.U) = ⇑(stepL2 hd β) := funext hU
  have e2 : (⇑D.U') = ⇑(stepL2 hd (-β)) := funext hU'
  rw [e1, e2, iterate_stepL2, iterate_stepL2, iterate_stepL2, stepL2_stepL2]
  have := (stepL2 hd (-((ℓ : ℤ) • β))).inner_map_map (stepL2 hd ((ℓ : ℤ) • β) a)
    (stepL2 hd ((m : ℤ) • β + (ℓ : ℤ) • -β) c)
  rw [← this, stepL2_stepL2, stepL2_stepL2, neg_add_cancel, stepL2_zero]
  rw [show -((ℓ : ℤ) • β) + ((m : ℤ) • β + (ℓ : ℤ) • -β) = ((m : ℤ) - 2 * ℓ) • β by
    rw [smul_neg, sub_smul, mul_smul]; abel]

/-- **The holomorphic slice** (Qiu: "a uniformly bounded holomorphic interpolation at `z = j/n`
… since `Re(2ℓ + nz) > 0`"): `f s = (A, S^{2ℓ + n s} B)`. -/
theorem exists_slice (hd : 2 < d) (D : StepData R V) (β : Site d)
    (hU : ∀ x, D.U x = stepL2 hd β x) (hU' : ∀ x, D.U' x = stepL2 hd (-β) x)
    (a c : Lp ℂ 2 (critFree d)) (ℓ : ℕ) (ha : (⇑D.U')^[ℓ] (R a) ∈ V)
    (hc : (⇑D.U')^[ℓ] c ∈ V) {u : ℝ} {n : ℕ} (hn : 0 < n) (h8 : 8 * u * n < 2 * ℓ) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall 0 (8 * u)) ∧
      (∀ z ∈ closedBall (0 : ℂ) (8 * u), ‖f z‖ ≤ ‖a‖ * ‖c‖) ∧
      ∀ j : ℤ, -(2 * ℓ : ℤ) < j → f (((j : ℝ) / n : ℝ) : ℂ) = ⟪a, stepL2 hd (j • β) c⟫ := by
  obtain ⟨hdiff, hbd, -⟩ := D.mesh_interpolation a c ℓ ha hc
  set g := fun z : ℂ => ⟪((OSVec.mk _ ha : OSVec R V) : Completion (OSVec R V)),
    D.Sc z ((OSVec.mk _ hc : OSVec R V) : Completion (OSVec R V))⟫
  have hre : ∀ z ∈ closedBall (0 : ℂ) (8 * u), 0 < (2 * (ℓ : ℂ) + n * z).re := by
    intro z hz
    have h1 : |z.re| ≤ 8 * u := (Complex.abs_re_le_norm z).trans (by simpa using hz)
    have h2 : (2 * (ℓ : ℂ) + n * z).re = 2 * ℓ + n * z.re := by simp
    rw [h2]
    have h3 : -(8 * u) ≤ z.re := (abs_le.1 h1).1
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  refine ⟨fun z => g (2 * ℓ + n * z), ?_, fun z hz => hbd _ (hre z hz), fun j hj => ?_⟩
  · refine hdiff.comp (by fun_prop) fun z hz => hre z hz
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hm : 0 ≤ 2 * (ℓ : ℤ) + j := by omega
    obtain ⟨m, hm'⟩ := Int.eq_ofNat_of_zero_le hm
    have hm1 : 0 < m := by omega
    have harg : 2 * (ℓ : ℂ) + n * (((j : ℝ) / n : ℝ) : ℂ) = (m : ℂ) := by
      push_cast
      rw [mul_div_cancel₀ _ hn']
      have : ((m : ℤ) : ℂ) = 2 * (ℓ : ℂ) + j := by rw [← hm']; push_cast; ring
      exact_mod_cast this.symm
    simp only [g]
    rw [harg, D.Sc_natCast m hm1, inner_S_pow_eq_shift hd D β hU hU']
    rw [show (m : ℤ) - 2 * ℓ = j by omega]

end StatMech.Ising.Scaling.TransferSlice
