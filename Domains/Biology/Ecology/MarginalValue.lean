/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Charnov's marginal value theorem

A forager meets patch types `i` with probabilities `pᵢ > 0`, spends time `tᵢ ≥ 0` in a patch of
type `i`, gaining `gᵢ(tᵢ)`, and travels on average `τ > 0` between patches. Its long-run intake
rate is `E(t) = ∑ᵢ pᵢ gᵢ(tᵢ) / (τ + ∑ᵢ pᵢ tᵢ)`.

## Main statements

* `deriv_eq_intakeRate_of_isMaxOn`: necessity — at an interior maximizer `t*`, `gᵢ'(tᵢ*) = E(t*)`.
* `isMaxOn_of_deriv_eq`: sufficiency — under concavity, `gᵢ'(tᵢ*) = E(t*)` implies global
  optimality over all nonnegative allocations.
* `eq_of_intakeRate_eq`: uniqueness — under strict concavity, `t*` is the unique global maximizer.

## References

* E. L. Charnov, "Optimal foraging, the marginal value theorem", Theor. Popul. Biol. 9 (1976)
  129–136, doi:10.1016/0040-5809(76)90040-X.
* É. Wajnberg, P. Bernhard, F. Hamelin and G. Boivin, "Optimal patch time allocation for
  time-limited foragers", Behav. Ecol. Sociobiol. 60 (2006) 1–10.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.MarginalValueWanted

/-- **Long-run intake rate.** The long-run intake rate `E(t) = ∑ᵢ pᵢ gᵢ(tᵢ) / (τ + ∑ᵢ pᵢ tᵢ)`. -/
noncomputable def intakeRate {ι : Type*} [Fintype ι] (p : ι → ℝ) (g : ι → ℝ → ℝ) (τ : ℝ)
    (t : ι → ℝ) : ℝ :=
  (∑ i, p i * g i (t i)) / (τ + ∑ i, p i * t i)

/-- **Gain functions.** The standing hypotheses on the gain functions: every `gᵢ` vanishes at `0`,
is nondecreasing and concave on `[0, ∞)`, and is differentiable on `(0, ∞)`. -/
def IsGainFamily {ι : Type*} (g : ι → ℝ → ℝ) : Prop :=
  ∀ i, g i 0 = 0 ∧ MonotoneOn (g i) (Set.Ici 0) ∧ ConcaveOn ℝ (Set.Ici 0) (g i) ∧
    DifferentiableOn ℝ (g i) (Set.Ioi 0)

private lemma denom_pos {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    {τ : ℝ} (hτ : 0 < τ) {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) :
    0 < τ + ∑ i, p i * t i := by
  have hsum : 0 ≤ ∑ i, p i * t i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (ht i)
  linarith

private lemma concaveOn_le_tangent {f : ℝ → ℝ} (hfc : ConcaveOn ℝ (Set.Ici 0) f)
    {a : ℝ} (ha : 0 < a) (hfd : DifferentiableAt ℝ f a) {x : ℝ} (hx : 0 ≤ x) :
    f x ≤ f a + deriv f a * (x - a) := by
  rcases lt_trichotomy x a with hxa | rfl | hax
  · have h := hfc.deriv_le_slope hx ha.le hxa hfd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxa)] at h
    linarith
  · linarith
  · have h := hfc.slope_le_deriv ha.le hx hax hfd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hax)] at h
    linarith

private lemma strictConcaveOn_lt_tangent {f : ℝ → ℝ} (hfc : StrictConcaveOn ℝ (Set.Ici 0) f)
    {a : ℝ} (ha : 0 < a) (hfd : DifferentiableAt ℝ f a) {x : ℝ} (hx : 0 ≤ x) (hne : x ≠ a) :
    f x < f a + deriv f a * (x - a) := by
  rcases hne.lt_or_gt with hxa | hax
  · have h := hfc.deriv_lt_slope hx ha.le hxa hfd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hxa)] at h
    linarith
  · have h := hfc.slope_lt_deriv ha.le hx hax hfd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hax)] at h
    linarith

/-- **The marginal value theorem, necessity.** Let `pᵢ > 0` with `∑ pᵢ = 1`, `τ > 0`, and let the
gains `gᵢ` vanish at `0`, be nondecreasing and concave on `[0, ∞)` and differentiable on `(0, ∞)`.
If `t*` with every `tᵢ* > 0` maximizes the intake rate `E` over all allocations with every `tᵢ ≥ 0`,
then `gᵢ'(tᵢ*) = E(t*)` for every patch type `i`.

Sources: Charnov (1976); Wajnberg et al. (2006). -/
public theorem deriv_eq_intakeRate_of_isMaxOn {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hp₁ : ∑ i, p i = 1) (g : ι → ℝ → ℝ) (hg : IsGainFamily g) (τ : ℝ)
    (hτ : 0 < τ) (ts : ι → ℝ) (hts : ∀ i, 0 < ts i)
    (hmax : ∀ t : ι → ℝ, (∀ i, 0 ≤ t i) → intakeRate p g τ t ≤ intakeRate p g τ ts) (i : ι) :
    deriv (g i) (ts i) = intakeRate p g τ ts := by
  classical
  have _ := hp₁
  let φ : ℝ → ℝ := fun u => intakeRate p g τ (Function.update ts i u)
  have hφ_max : IsMaxOn φ (Set.Ioi 0) (ts i) := by
    intro u hu
    have hnonneg : ∀ j, 0 ≤ Function.update ts i u j := fun j => by
      by_cases hji : j = i
      · subst hji; simpa using le_of_lt hu
      · rw [Function.update_of_ne hji]; exact (hts j).le
    have hts_eq : Function.update ts i (ts i) = ts := Function.update_eq_self i ts
    change φ u ≤ φ (ts i)
    simp only [φ, hts_eq]
    exact hmax (Function.update ts i u) hnonneg
  have hloc : IsLocalMax φ (ts i) := hφ_max.isLocalMax (Ioi_mem_nhds (hts i))
  let Nrest : ℝ := ∑ j ∈ Finset.univ.erase i, p j * g j (ts j)
  let Drest : ℝ := τ + ∑ j ∈ Finset.univ.erase i, p j * ts j
  have hN : ∀ u, ∑ j, p j * g j (Function.update ts i u j) = p i * g i u + Nrest := fun u => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hD : ∀ u, τ + ∑ j, p j * Function.update ts i u j = p i * u + Drest := fun u => by
    have hsum : ∑ j, p j * Function.update ts i u j =
        p i * u + ∑ j ∈ Finset.univ.erase i, p j * ts j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsum]; dsimp only [Drest]; ring
  have hφ_eq : φ = fun u => (p i * g i u + Nrest) / (p i * u + Drest) := by
    ext u; simp only [φ, intakeRate, hN, hD]
  have hgi_diff : DifferentiableAt ℝ (g i) (ts i) :=
    (hg i).2.2.2.differentiableAt (Ioi_mem_nhds (hts i))
  have hnum_deriv :
      HasDerivAt (fun u => p i * g i u + Nrest) (p i * deriv (g i) (ts i)) (ts i) :=
    (hgi_diff.hasDerivAt.const_mul (p i)).add_const Nrest
  have hden_deriv : HasDerivAt (fun u => p i * u + Drest) (p i) (ts i) := by
    simpa only [mul_one] using ((hasDerivAt_id' (ts i)).const_mul (p i)).add_const Drest
  have hD_pos : 0 < τ + ∑ j, p j * ts j := denom_pos hp hτ (fun j => (hts j).le)
  have hD_ts : p i * ts i + Drest = τ + ∑ j, p j * ts j := by
    simpa only [Function.update_eq_self] using (hD (ts i)).symm
  have hN_ts : p i * g i (ts i) + Nrest = ∑ j, p j * g j (ts j) := by
    simpa only [Function.update_eq_self] using (hN (ts i)).symm
  have hD_ne : p i * ts i + Drest ≠ 0 := hD_ts ▸ hD_pos.ne'
  have hφ_deriv : HasDerivAt φ
      ((p i * deriv (g i) (ts i) * (p i * ts i + Drest) -
        (p i * g i (ts i) + Nrest) * p i) / (p i * ts i + Drest) ^ 2) (ts i) := by
    rw [hφ_eq]
    exact hnum_deriv.fun_div hden_deriv hD_ne
  have hzero := hloc.hasDerivAt_eq_zero hφ_deriv
  have hnum_zero : p i * deriv (g i) (ts i) * (p i * ts i + Drest) -
      (p i * g i (ts i) + Nrest) * p i = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right (pow_ne_zero 2 hD_ne)
  rw [hD_ts, hN_ts] at hnum_zero
  have hmul :
      p i * (deriv (g i) (ts i) * (τ + ∑ j, p j * ts j) - ∑ j, p j * g j (ts j)) = 0 := by
    linarith
  have hsub : deriv (g i) (ts i) * (τ + ∑ j, p j * ts j) - ∑ j, p j * g j (ts j) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (hp i).ne'
  unfold intakeRate
  exact (eq_div_iff hD_pos.ne').mpr (by linarith)

/-- **The marginal value theorem, sufficiency.** A derived converse: under the hypotheses of the
necessity statement (`pᵢ > 0`, `∑ pᵢ = 1`, `τ > 0`, gains vanishing at `0`, nondecreasing and
concave on `[0, ∞)`, differentiable on `(0, ∞)`), if `t*` with every `tᵢ* > 0` satisfies
`gᵢ'(tᵢ*) = E(t*)` for every `i`, then `E(t) ≤ E(t*)` for every allocation with every `tᵢ ≥ 0`.

Sources: Charnov (1976); Wajnberg et al. (2006). -/
public theorem isMaxOn_of_deriv_eq {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hp₁ : ∑ i, p i = 1) (g : ι → ℝ → ℝ) (hg : IsGainFamily g) (τ : ℝ)
    (hτ : 0 < τ) (ts : ι → ℝ) (hts : ∀ i, 0 < ts i)
    (hmv : ∀ i, deriv (g i) (ts i) = intakeRate p g τ ts) :
    ∀ t : ι → ℝ, (∀ i, 0 ≤ t i) → intakeRate p g τ t ≤ intakeRate p g τ ts := by
  have _ := hp₁
  intro t ht
  set E := intakeRate p g τ ts
  have hDt_pos : 0 < τ + ∑ i, p i * t i := denom_pos hp hτ ht
  have hDts_pos : 0 < τ + ∑ i, p i * ts i := denom_pos hp hτ (fun i => (hts i).le)
  have hNts : ∑ i, p i * g i (ts i) = E * (τ + ∑ i, p i * ts i) :=
    (div_eq_iff hDts_pos.ne').mp rfl
  have hterm : ∀ i, p i * g i (t i) ≤ p i * (g i (ts i) + E * (t i - ts i)) := fun i => by
    have hdiff : DifferentiableAt ℝ (g i) (ts i) :=
      (hg i).2.2.2.differentiableAt (Ioi_mem_nhds (hts i))
    have hle := concaveOn_le_tangent (hg i).2.2.1 (hts i) hdiff (ht i)
    rw [hmv i] at hle
    exact mul_le_mul_of_nonneg_left hle (hp i).le
  have hsum : ∑ i, p i * g i (t i) ≤ E * (τ + ∑ i, p i * t i) := by
    calc ∑ i, p i * g i (t i)
        ≤ ∑ i, p i * (g i (ts i) + E * (t i - ts i)) := Finset.sum_le_sum fun i _ => hterm i
      _ = ∑ i, (p i * g i (ts i) + E * (p i * t i - p i * ts i)) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, p i * g i (ts i)) + E * ((∑ i, p i * t i) - ∑ i, p i * ts i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      _ = E * (τ + ∑ i, p i * t i) := by rw [hNts]; ring
  exact (div_le_iff₀ hDt_pos).mpr hsum

/-- **Uniqueness under strict concavity.** A derived complement: under the hypotheses of the
sufficiency statement, and if moreover every `gᵢ` is strictly concave on `[0, ∞)`, an interior
allocation `t*` satisfying `gᵢ'(tᵢ*) = E(t*)` for every `i` is the unique maximizer: every
allocation `t` with every `tᵢ ≥ 0` and `E(t) = E(t*)` equals `t*`.

Sources: Charnov (1976); Wajnberg et al. (2006). -/
public theorem eq_of_intakeRate_eq {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hp₁ : ∑ i, p i = 1) (g : ι → ℝ → ℝ) (hg : IsGainFamily g)
    (hstrict : ∀ i, StrictConcaveOn ℝ (Set.Ici 0) (g i)) (τ : ℝ) (hτ : 0 < τ) (ts : ι → ℝ)
    (hts : ∀ i, 0 < ts i) (hmv : ∀ i, deriv (g i) (ts i) = intakeRate p g τ ts)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (heq : intakeRate p g τ t = intakeRate p g τ ts) :
    t = ts := by
  have _ := hp₁
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  set E := intakeRate p g τ ts
  have hDt_pos : 0 < τ + ∑ i, p i * t i := denom_pos hp hτ ht
  have hDts_pos : 0 < τ + ∑ i, p i * ts i := denom_pos hp hτ (fun i => (hts i).le)
  have hNts : ∑ i, p i * g i (ts i) = E * (τ + ∑ i, p i * ts i) :=
    (div_eq_iff hDts_pos.ne').mp rfl
  have hle : ∀ i ∈ Finset.univ, p i * g i (t i) ≤ p i * (g i (ts i) + E * (t i - ts i)) :=
    fun i _ => by
      have hdiff : DifferentiableAt ℝ (g i) (ts i) :=
        (hg i).2.2.2.differentiableAt (Ioi_mem_nhds (hts i))
      have h := concaveOn_le_tangent (hg i).2.2.1 (hts i) hdiff (ht i)
      rw [hmv i] at h
      exact mul_le_mul_of_nonneg_left h (hp i).le
  have hlt : p i₀ * g i₀ (t i₀) < p i₀ * (g i₀ (ts i₀) + E * (t i₀ - ts i₀)) := by
    have hdiff : DifferentiableAt ℝ (g i₀) (ts i₀) :=
      (hg i₀).2.2.2.differentiableAt (Ioi_mem_nhds (hts i₀))
    have h := strictConcaveOn_lt_tangent (hstrict i₀) (hts i₀) hdiff (ht i₀) hi₀
    rw [hmv i₀] at h
    exact mul_lt_mul_of_pos_left h (hp i₀)
  have hsum : ∑ i, p i * g i (t i) < E * (τ + ∑ i, p i * t i) := by
    calc ∑ i, p i * g i (t i)
        < ∑ i, p i * (g i (ts i) + E * (t i - ts i)) :=
          Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, hlt⟩
      _ = ∑ i, (p i * g i (ts i) + E * (p i * t i - p i * ts i)) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, p i * g i (ts i)) + E * ((∑ i, p i * t i) - ∑ i, p i * ts i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      _ = E * (τ + ∑ i, p i * t i) := by rw [hNts]; ring
  have hlt_rate : intakeRate p g τ t < E := (div_lt_iff₀ hDt_pos).mpr hsum
  exact hlt_rate.ne heq

end WantedExt.Biology.Ecology.MarginalValueWanted
