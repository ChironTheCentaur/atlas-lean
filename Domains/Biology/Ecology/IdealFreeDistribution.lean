/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.AsymmetricESS
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The ideal free distribution is evolutionarily stable

Proves that any ideal free distribution (Fretwell and Lucas 1969) with strictly decreasing patch
payoffs on `[0, ∞)` is an evolutionarily stable strategy in the nonlinear population-game sense of
Cressman and Křivan (2006, Appendix A).

## Main results

* `ifd_isESS`: for total density `M > 0`, strictly decreasing patch payoffs `Vᵢ` on `[0, ∞)`, and
  an ideal free distribution `p*`, every other distribution `p ≠ p*` satisfies
  `∑ᵢ pᵢ Vᵢ(pᵢ M) < ∑ᵢ pᵢ* Vᵢ(pᵢ M)`.

Sources: S. D. Fretwell and H. L. Lucas Jr., Acta Biotheor. 19 (1969) 16–36; R. Cressman and
V. Křivan, Am. Nat. 168 (2006) 384–397, Appendix A.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.IdealFreeDistributionWanted

open MathlibExt.Biology.Dynamics.AsymmetricESS (IsMixed)

/-- **Ideal free distribution.** `p*` is an ideal free distribution for total density `M` and
patch payoffs `V`: it is a distribution over the patches (`IsMixed p*`: every `pᵢ* ≥ 0` and
`∑ pᵢ* = 1`), and there is a payoff `V*` with `Vᵢ(pᵢ* M) = V*` for every occupied patch
(`pᵢ* > 0`) and `Vᵢ(0) ≤ V*` for every unoccupied patch (`pᵢ* = 0`). -/
def IsIFD {ι : Type*} [Fintype ι] (M : ℝ) (V : ι → ℝ → ℝ) (ps : ι → ℝ) : Prop :=
  IsMixed ps ∧ ∃ Vs : ℝ, ∀ i, (0 < ps i → V i (ps i * M) = Vs) ∧ (ps i = 0 → V i 0 ≤ Vs)

/-- **The IFD is an ESS.** Let the total density be `M > 0` and let every patch payoff `Vᵢ` be
strictly decreasing on `[0, ∞)`. If `p*` is an ideal free distribution, then for every
distribution `p ≠ p*` over the patches (`IsMixed p`: every `pᵢ ≥ 0`, `∑ pᵢ = 1`),
`∑ᵢ pᵢ Vᵢ(pᵢ M) < ∑ᵢ pᵢ* Vᵢ(pᵢ M)`.

Sources: Cressman and Křivan (2006), Appendix A; Fretwell and Lucas (1969). -/
public theorem ifd_isESS {ι : Type*} [Fintype ι] (M : ℝ) (hM : 0 < M) (V : ι → ℝ → ℝ)
    (hV : ∀ i, StrictAntiOn (V i) (Set.Ici 0)) (ps : ι → ℝ) (hps : IsIFD M V ps) (p : ι → ℝ)
    (hp : IsMixed p) (hne : p ≠ ps) :
    ∑ i, p i * V i (p i * M) < ∑ i, ps i * V i (p i * M) := by
  obtain ⟨hps_mix, Vs, hVs⟩ := hps
  suffices hpos : 0 < ∑ i, (ps i - p i) * (V i (p i * M) - Vs) by
    have hEq : ∑ i, (ps i - p i) * (V i (p i * M) - Vs) =
        ∑ i, ps i * V i (p i * M) - ∑ i, p i * V i (p i * M) := by
      have hsub : ∀ i, (ps i - p i) * (V i (p i * M) - Vs) =
          ps i * V i (p i * M) - p i * V i (p i * M) - (ps i - p i) * Vs := fun i => by ring
      simp_rw [hsub]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Finset.sum_sub_distrib, hps_mix.2, hp.2, sub_self, zero_mul, sub_zero]
    linarith
  have hterm_pos : ∀ i, p i ≠ ps i → 0 < (ps i - p i) * (V i (p i * M) - Vs) := by
    intro i hi
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hps_pos : 0 < ps i := lt_of_le_of_lt (hp.1 i) hlt
      have hVeq : V i (ps i * M) = Vs := (hVs i).1 hps_pos
      have hVgt : Vs < V i (p i * M) := by
        rw [← hVeq]
        exact hV i (mul_nonneg (hp.1 i) hM.le) (mul_nonneg hps_pos.le hM.le)
          (mul_lt_mul_of_pos_right hlt hM)
      exact mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hVgt)
    · have hVlt : V i (p i * M) < Vs := by
        rcases eq_or_lt_of_le (hps_mix.1 i) with h0 | hps_pos
        · have hV0 : V i 0 ≤ Vs := (hVs i).2 h0.symm
          have hp_pos : 0 < p i := by linarith
          have h1 : V i (p i * M) < V i 0 :=
            hV i (le_refl 0) (mul_nonneg hp_pos.le hM.le) (mul_pos hp_pos hM)
          exact lt_of_lt_of_le h1 hV0
        · rw [← (hVs i).1 hps_pos]
          exact hV i (mul_nonneg hps_pos.le hM.le) (mul_nonneg (hp.1 i) hM.le)
            (mul_lt_mul_of_pos_right hgt hM)
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hgt) (sub_neg.mpr hVlt)
  have hterm_nonneg : ∀ i ∈ Finset.univ, 0 ≤ (ps i - p i) * (V i (p i * M) - Vs) := by
    intro i _
    by_cases hi : p i = ps i
    · simp [hi]
    · exact (hterm_pos i hi).le
  have hex : ∃ i ∈ Finset.univ, 0 < (ps i - p i) * (V i (p i * M) - Vs) := by
    have hne' : ∃ i, p i ≠ ps i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hne'
    exact ⟨i, Finset.mem_univ i, hterm_pos i hi⟩
  exact Finset.sum_pos' hterm_nonneg hex

end WantedExt.Biology.Ecology.IdealFreeDistributionWanted
