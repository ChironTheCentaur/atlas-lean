/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.IsingUnconditionalMeanFieldBounds
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DSuscRegularityAndBlowUp
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Mean-field bounds `γ ≥ 1`, `ν ≥ 1/2` and a reduction of `δ ≥ 3` for the lattice Ising model

For the nearest-neighbour Ising model on `ℤ^d` with free-boundary two-point function
`G_β(x) = ⟨σ_0σ_x⟩_β` and susceptibility `χ(β) = ∑_x G_β(x)`.

## i. Overview

Section A records `γ ≥ 1` with no hypotheses: the free susceptibility `isingFreeSusc` of
`IsingUnconditionalMeanFieldBounds` is by definition `isingSusc`, for which the integrated
Simon–Lebowitz inequality and blow-up give `χ(β) ≥ 1 / (2d (β_c - β))`
(`isingSusc_ge_meanfield`). The named Prop `IsingFreeSuscLebowitzODE d` is reduced to
differentiability of `χ`.

Sections B–E prove `ν ≥ 1/2` in `d = 3`. An axis decay rate is any `a ≥ 0` with
`G_β(n e₀) ≤ e^{-a n}` for all `n`; the axis mass `m(β)` is the largest one and `ξ = 1/m`.
* The infrared ball bound `∑_{B_R} G_β ≤ C (2R + 1)²` (from `ising3d_critical_ball_le` and
  monotonicity in `β`) controls the inner sum, and the Messager–Miracle-Solé axis reduction
  `G_β(x) ≤ G_β(n e₀)` with `n ≥ |x|_∞ - 2` controls the tail by `e^{-a(|x|_∞ - 2)}`. Splitting at
  `L ≈ (2/a) log(1/a)` gives the Fisher-type bound `χ(β) ≤ K a⁻² (1 + log(1/a))²`
  (`ising3d_susc_le_rate`).
* With `γ ≥ 1`: `min(a, 1)^{2 + 2δ} ≤ C_δ (β_c - β)` for every `δ > 0` (`ising3d_nu_rate_pow`), so
  `ξ(β) ≥ c (β_c - β)^{-1/(2+2δ)}` near `β_c`: `ν ≥ 1/2` in the sense of exponents.
* Near `β_c(3)` the mass is positive (sharpness), is a decay rate, and is the largest one
  (`ising3d_axisMass_spec`).

Section F reduces `δ ≥ 3` to one named Prop, `IsingCriticalFieldInequality d K h₀`:
`1 - M² ≤ K (M² + h M) ∂_h M` for the infinite-volume magnetization `M(h) = M(β_c, h)` on
`(0, h₀)`. Given it, `M(β_c, h)³ ≥ c h` (`ising_delta_ge_three_of_fieldInequality`). The
integration of the inequality is proved here; the inequality itself is not.

On the packet's wording: `m(β) ≤ C (β_c - β)^{1/2}` cannot refer to the spontaneous
magnetization (it vanishes below `β_c`). Read with `m` the mass, it is `ν ≥ 1/2`; that is what is
proved here, up to an arbitrarily small loss `δ` in the exponent.

## ii. Key results

- `ising_gamma_ge_one_uncond` : `χ(β) ≥ 1 / (2d (β_c - β))`, `d ≥ 2`, no hypotheses
- `imnd_lebowitzODE_of_differentiable` : the Lebowitz Prop from differentiability of `χ`
- `ising3d_susc_le_rate` : `χ ≤ K a⁻² (1 + log(1/a))²` for every axis decay rate `0 < a ≤ 1`
- `ising3d_nu_rate_pow` : `min(a, 1)^{2+2δ} ≤ C_δ (β_c(3) - β)`, i.e. `ν ≥ 1/2` in `d = 3`
- `ising3d_axisMass_spec` : the axis mass near `β_c(3)` is positive and optimal
- `imnd_cube_lower_of_ode` : `1 - m² ≤ K (m² + h m) m'` integrates to `m(h)³ ≥ c h`
- `ising_delta_ge_three_of_fieldInequality` : `δ ≥ 3` from `IsingCriticalFieldInequality`

## iii. Table of contents

- A. `γ ≥ 1` without hypotheses
- B. Shells, the axis reduction and elementary bounds
- C. `χ ≤ C ξ² (1 + log ξ)²` in `d = 3`
- D. `ν ≥ 1/2` in `d = 3`
- E. The axis mass
- F. `δ ≥ 3` from the critical field inequality

## iv. References

- M. E. Fisher, "Rigorous inequalities for critical-point correlation exponents", Phys. Rev. 180
  (1969) 594–600
- A. Messager, S. Miracle-Solé, "Correlation functions and boundary conditions in the Ising
  ferromagnet", J. Stat. Phys. 17 (1977) 245–262
- M. Aizenman, R. Fernández, "On the critical behavior of the magnetization in high-dimensional
  Ising models", J. Stat. Phys. 44 (1986) 393–454
- M. Aizenman, D. J. Barsky, R. Fernández, "The phase transition in a general class of Ising-type
  models is sharp", J. Stat. Phys. 47 (1987) 343–374
- H. Duminil-Copin, V. Tassion, "A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model", Comm. Math. Phys. 343 (2016) 725–745
-/

@[expose] public section

open Filter Topology Set Finset
open scoped BigOperators

namespace StatMech
namespace Ising
namespace Criticality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Triviality

/-! ## A. `γ ≥ 1` without hypotheses -/

section Gamma

variable {d : ℕ}

/-- The free susceptibility of `IsingUnconditionalMeanFieldBounds` is the susceptibility
`isingSusc` of `Ising4DLogCorrections`. -/
lemma imnd_freeSusc_eq_isingSusc (d : ℕ) (β : ℝ) : isingFreeSusc d β = isingSusc d β := rfl

/-- **`γ ≥ 1`, unconditional (`d ≥ 2`):** `χ(β) ≥ 1 / (2d (β_c - β))` for `0 ≤ β < β_c`. -/
theorem ising_gamma_ge_one_uncond (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    (hlt : β < Ising.betaC d) :
    1 / ((2 * d) * (Ising.betaC d - β)) ≤ isingFreeSusc d β :=
  isingSusc_ge_meanfield hd hβ hlt

/-- **`γ ≥ 1` for the plus-state susceptibility, unconditional (`d ≥ 2`).** -/
theorem ising_gamma_ge_one_plus_uncond (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    (hlt : β < Ising.betaC d) :
    1 / ((2 * d) * (Ising.betaC d - β)) ≤ isingPlusSusc d β :=
  (ising_gamma_ge_one_uncond hd hβ hlt).trans (imf_freeSusc_le_plusSusc hd hβ hlt)

/-- **`d = 3`:** `χ(β) ≥ 1 / (6 (β_c(3) - β))` on `[0, β_c(3))`, unconditional. -/
theorem ising_gamma_ge_one_three_uncond {β : ℝ} (hβ : 0 ≤ β) (hlt : β < Ising.betaC 3) :
    1 / (6 * (Ising.betaC 3 - β)) ≤ isingFreeSusc 3 β := by
  have h := ising_gamma_ge_one_uncond (d := 3) (by norm_num) hβ hlt
  norm_num at h ⊢
  exact h

/-- The named Prop `IsingFreeSuscLebowitzODE d` of `IsingUnconditionalMeanFieldBounds` follows
from differentiability of `χ` alone: the inequality `χ' ≤ 2d χ²` is proved
(`isingSimonLebowitz_of_nonneg`). `γ ≥ 1` itself no longer needs either. -/
theorem imnd_lebowitzODE_of_differentiable (hd : 2 ≤ d) (hD : IsingSuscDifferentiable d 0) :
    IsingFreeSuscLebowitzODE d := by
  intro β hβ
  have hdiff := hD β ⟨hβ.1.le, hβ.2⟩
  refine ⟨deriv (isingSusc d) β, hdiff.hasDerivAt, ?_⟩
  have h := isingSimonLebowitz_of_nonneg hd le_rfl β ⟨hβ.1.le, hβ.2⟩
  simpa [imnd_freeSusc_eq_isingSusc] using h

end Gamma

/-! ## B. Shells, the axis reduction and elementary bounds -/

section Shells

/-- The axis site `n e₀ ∈ ℤ³`. -/
def imndAxis (n : ℕ) : Site 3 := ![(n : ℤ), 0, 0]

/-- An `ℓ∞`-annulus is covered by the shells of the radii it contains. -/
lemma imnd_mem_shell_of_annulus {d L R : ℕ} {x : Site d} (hR : x ∈ boxFinset d R)
    (hL : x ∉ boxFinset d L) : ∃ s ∈ Finset.Ioc L R, x ∈ boxShell d s := by
  classical
  set s : ℕ := Finset.univ.sup fun i => (x i).natAbs with hs
  have hle : ∀ i, (x i).natAbs ≤ s := fun i =>
    Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)
  have hxs : x ∈ boxFinset d s := mem_boxFinset.mpr hle
  have hsR : s ≤ R := Finset.sup_le fun i _ => (mem_boxFinset.mp hR) i
  have hLs : L < s := by
    by_contra hcon
    exact hL (mem_boxFinset.mpr fun i => (hle i).trans (by omega))
  refine ⟨s, Finset.mem_Ioc.mpr ⟨hLs, hsR⟩, ?_⟩
  have hs0 : s ≠ 0 := by omega
  unfold boxShell
  rw [ite_eq_right hs0, Finset.mem_sdiff]
  refine ⟨hxs, fun hx1 => ?_⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin d))
    (by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : s = 0 := by rw [hs, hne, Finset.sup_empty]; rfl
      exact hs0 this)
    (fun i => (x i).natAbs)
  have h1 := (mem_boxFinset.mp hx1) i
  rw [← hs] at hi
  change (x i).natAbs ≤ s - 1 at h1
  omega

/-- `|boxShell 3 r| ≤ 26 r²` for `r ≥ 1`. -/
lemma imnd_boxShell_three_card_le {r : ℕ} (hr : 1 ≤ r) :
    ((boxShell 3 r).card : ℝ) ≤ 26 * (r : ℝ) ^ 2 := by
  have hr0 : r ≠ 0 := by omega
  have hcard : (boxShell 3 r).card = (2 * r + 1) ^ 3 - (2 * (r - 1) + 1) ^ 3 := by
    unfold boxShell
    rw [ite_eq_right hr0, Finset.card_sdiff_of_subset (boxFinset_mono (by omega)),
      boxFinset_card, boxFinset_card]
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  have hsub : t + 1 - 1 = t := by omega
  rw [hsub] at hcard
  have hle : (2 * (t + 1) + 1) ^ 3 ≤ (2 * t + 1) ^ 3 + 26 * (t + 1) ^ 2 := by
    ring_nf; nlinarith [sq_nonneg t]
  have hnat : (boxShell 3 (t + 1)).card ≤ 26 * (t + 1) ^ 2 := by
    rw [hcard]; omega
  exact_mod_cast hnat

variable {β : ℝ}

/-- **Axis reduction on shells (`d = 3`, MMS):** a site on the shell of radius `r ≥ 2` has
`G_β(x) ≤ G_β(n e₀)` for some `n ≥ r - 2`. -/
lemma imnd_shell_le_axis (hβ : 0 ≤ β) {r : ℕ} (hr : 2 ≤ r) {x : Site 3}
    (hx : x ∈ boxShell 3 r) :
    ∃ n : ℕ, r ≤ n + 2 ∧ freePhysTwoPoint 3 β x ≤ freePhysTwoPoint 3 β (imndAxis n) := by
  have hr0 : r ≠ 0 := by omega
  unfold boxShell at hx
  rw [ite_eq_right hr0, Finset.mem_sdiff, mem_boxFinset, mem_boxFinset] at hx
  obtain ⟨hin, hout⟩ := hx
  have hall : ∀ i, (x i).natAbs ≤ r := hin
  have hex : ∃ i, r ≤ (x i).natAbs := by
    by_contra hcon
    push Not at hcon
    exact hout fun i => by have := hcon i; omega
  have hkey : ∃ b c : ℕ, freePhysTwoPoint 3 β x =
      freePhysTwoPoint 3 β ![(r : ℤ), (b : ℤ), (c : ℤ)] := by
    have hx3 : x = ![x 0, x 1, x 2] := by funext j; fin_cases j <;> rfl
    have habs := freePhysTwoPoint_abs hβ (x 0) (x 1) (x 2)
    obtain ⟨i, hi⟩ := hex
    have hri : (x i).natAbs = r := le_antisymm (hall i) hi
    have hab : ∀ z : ℤ, |z| = ((z.natAbs : ℕ) : ℤ) := fun z => Int.abs_eq_natAbs z
    fin_cases i
    · have hri' : (x 0).natAbs = r := hri
      refine ⟨(x 1).natAbs, (x 2).natAbs, ?_⟩
      conv_lhs => rw [hx3]
      rw [habs, hab, hab, hab, hri']
    · have hri' : (x 1).natAbs = r := hri
      refine ⟨(x 0).natAbs, (x 2).natAbs, ?_⟩
      conv_lhs => rw [hx3]
      rw [habs, ← freePhysTwoPoint_swap01 hβ, hab, hab, hab, hri']
    · have hri' : (x 2).natAbs = r := hri
      refine ⟨(x 1).natAbs, (x 0).natAbs, ?_⟩
      conv_lhs => rw [hx3]
      rw [habs, ← freePhysTwoPoint_swap02 hβ, hab, hab, hab, hri']
  obtain ⟨b, c, hbc⟩ := hkey
  obtain ⟨a', ha'1, ha'2, hle⟩ := freePhysTwoPoint_le_axis hβ (r : ℤ) b c (by omega)
  refine ⟨a'.toNat, by omega, ?_⟩
  rw [hbc]
  have ha' : ((a'.toNat : ℕ) : ℤ) = a' := Int.toNat_of_nonneg (by omega)
  simpa [imndAxis, ha'] using hle

/-- An exponential decay rate of `G_β` along the axis. -/
def IsAxisRate (β a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ n : ℕ, freePhysTwoPoint 3 β (imndAxis n) ≤ Real.exp (-a * n)

/-- With an axis rate `a`, `G_β(x) ≤ e^{-a (r - 2)}` on the shell of radius `r ≥ 1`. -/
lemma imnd_shell_le_exp (hβ : 0 ≤ β) {a : ℝ} (ha : IsAxisRate β a) {r : ℕ} (hr : 1 ≤ r)
    {x : Site 3} (hx : x ∈ boxShell 3 r) :
    freePhysTwoPoint 3 β x ≤ Real.exp (-a * ((r : ℝ) - 2)) := by
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · have h1 := freePhysTwoPoint_le_one hβ x
    have hr1 : r = 1 := by omega
    subst hr1
    refine h1.trans ?_
    rw [Real.one_le_exp_iff]
    push_cast
    nlinarith [ha.1]
  · obtain ⟨n, hn, hle⟩ := imnd_shell_le_axis hβ hr2 hx
    refine hle.trans ((ha.2 n).trans ?_)
    rw [Real.exp_le_exp]
    have : (r : ℝ) ≤ n + 2 := by exact_mod_cast hn
    nlinarith [ha.1]

/-- `y² ≤ 16 e^{y/2}` for `y ≥ 0`. -/
lemma imnd_sq_le_exp {y : ℝ} (hy : 0 ≤ y) : y ^ 2 ≤ 16 * Real.exp (y / 2) := by
  have h1 : y / 4 + 1 ≤ Real.exp (y / 4) := Real.add_one_le_exp _
  have h2 : Real.exp (y / 2) = Real.exp (y / 4) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h2]
  have h3 : y / 4 ≤ Real.exp (y / 4) := by linarith
  nlinarith [sq_nonneg (y / 4)]

/-- `1 / (1 - e^{-a/2}) ≤ 3 / a` for `0 < a ≤ 1`. -/
lemma imnd_inv_one_sub_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    1 / (1 - Real.exp (-(a / 2))) ≤ 3 / a := by
  have he : 1 + a / 2 ≤ Real.exp (a / 2) := by linarith [Real.add_one_le_exp (a / 2)]
  have hq : Real.exp (-(a / 2)) * Real.exp (a / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hqpos : 0 < Real.exp (-(a / 2)) := Real.exp_pos _
  have hq1 : Real.exp (-(a / 2)) * (1 + a / 2) ≤ 1 := by
    calc _ ≤ Real.exp (-(a / 2)) * Real.exp (a / 2) := by gcongr
      _ = 1 := hq
  have hpos : a / 3 ≤ 1 - Real.exp (-(a / 2)) := by nlinarith
  rw [div_le_div_iff₀ (by linarith) ha]
  nlinarith

end Shells

/-! ## C. `χ ≤ C ξ² (1 + log ξ)²` in `d = 3` -/

section SuscBound

variable {β : ℝ}

/-- **Infrared ball bound below `β_c(3)`:** `∑_{B_R} G_β ≤ C (2R + 1)²` for `0 ≤ β ≤ β_c(3)`. -/
lemma imnd_ball_le :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 ≤ β → β ≤ Ising.betaC 3 → ∀ R : ℕ,
      ∑ z ∈ boxFinset 3 R, freePhysTwoPoint 3 β z ≤ C * ((2 * R + 1 : ℝ) ^ 2) := by
  obtain ⟨C, hC, hball⟩ := ising3d_critical_ball_le
  refine ⟨C, hC, fun β hβ hle R => le_trans ?_ (hball R)⟩
  exact Finset.sum_le_sum fun z _ => isr_freePhys_mono hβ hle z

/-- Tail of the box sums beyond radius `L`, for an axis rate `0 < a ≤ 1`. -/
lemma imnd_tail_le (hβ : 0 ≤ β) {a : ℝ} (ha : IsAxisRate β a) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (L R : ℕ) :
    ∑ s ∈ Finset.Ioc L R, ∑ x ∈ boxShell 3 s, freePhysTwoPoint 3 β x ≤
      1248 * Real.exp 2 / a ^ 3 * Real.exp (-(a / 2)) ^ L := by
  set q := Real.exp (-(a / 2)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  have he2 : Real.exp (2 * a) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
  -- each shell
  have hshell : ∀ s ∈ Finset.Ioc L R,
      ∑ x ∈ boxShell 3 s, freePhysTwoPoint 3 β x ≤ 416 * Real.exp 2 / a ^ 2 * q ^ s := by
    intro s hs
    have hs1 : 1 ≤ s := by have := (Finset.mem_Ioc.mp hs).1; omega
    have hpt : ∀ x ∈ boxShell 3 s,
        freePhysTwoPoint 3 β x ≤ Real.exp (-a * ((s : ℝ) - 2)) :=
      fun x hx => imnd_shell_le_exp hβ ha hs1 hx
    have hsum := Finset.sum_le_card_nsmul _ _ _ hpt
    rw [nsmul_eq_mul] at hsum
    have hcard := imnd_boxShell_three_card_le hs1
    have hexp : Real.exp (-a * ((s : ℝ) - 2)) = Real.exp (2 * a) * Real.exp (-(a * s)) := by
      rw [← Real.exp_add]; ring_nf
    have hsq := imnd_sq_le_exp (y := a * s) (by positivity)
    have hqs : q ^ s = Real.exp (-(a * s) / 2) := by
      rw [hq, ← Real.exp_nat_mul]; ring_nf
    have hkey : (s : ℝ) ^ 2 * Real.exp (-(a * s)) ≤ 16 / a ^ 2 * q ^ s := by
      rw [hqs]
      have hsplit : Real.exp (-(a * s)) = Real.exp (-(a * s) / 2) * Real.exp (-(a * s) / 2) := by
        rw [← Real.exp_add]; ring_nf
      have hinv : Real.exp (a * s / 2) * Real.exp (-(a * s) / 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; simp
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hE := Real.exp_pos (-(a * s) / 2)
      calc (s : ℝ) ^ 2 * Real.exp (-(a * s)) * a ^ 2
          = (a * s) ^ 2 * Real.exp (-(a * s) / 2) * Real.exp (-(a * s) / 2) := by
            rw [hsplit]; ring
        _ ≤ 16 * Real.exp (a * s / 2) * Real.exp (-(a * s) / 2) *
              Real.exp (-(a * s) / 2) := by gcongr
        _ = 16 * Real.exp (-(a * s) / 2) := by
          rw [mul_assoc 16 _ (Real.exp (-(a * s) / 2)), hinv]; ring
    calc ∑ x ∈ boxShell 3 s, freePhysTwoPoint 3 β x
        ≤ (boxShell 3 s).card * Real.exp (-a * ((s : ℝ) - 2)) := hsum
      _ ≤ (26 * (s : ℝ) ^ 2) * (Real.exp (2 * a) * Real.exp (-(a * s))) := by
          rw [hexp]; gcongr
      _ ≤ (26 * (s : ℝ) ^ 2) * (Real.exp 2 * Real.exp (-(a * s))) := by gcongr
      _ = 26 * Real.exp 2 * ((s : ℝ) ^ 2 * Real.exp (-(a * s))) := by ring
      _ ≤ 26 * Real.exp 2 * (16 / a ^ 2 * q ^ s) := by gcongr
      _ = 416 * Real.exp 2 / a ^ 2 * q ^ s := by ring
  have hgeom : ∑ s ∈ Finset.Ioc L R, q ^ s ≤ q ^ L * (3 / a) := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc]
    refine (geom_sum_Ico_le_of_lt_one hq0 hq1).trans ?_
    rw [div_eq_mul_one_div]
    have hinv := imnd_inv_one_sub_le ha0 ha1
    have hqL : q ^ (L + 1) ≤ q ^ L := pow_le_pow_of_le_one hq0 hq1.le (Nat.le_succ L)
    gcongr
  calc ∑ s ∈ Finset.Ioc L R, ∑ x ∈ boxShell 3 s, freePhysTwoPoint 3 β x
      ≤ ∑ s ∈ Finset.Ioc L R, 416 * Real.exp 2 / a ^ 2 * q ^ s := Finset.sum_le_sum hshell
    _ = 416 * Real.exp 2 / a ^ 2 * ∑ s ∈ Finset.Ioc L R, q ^ s := by rw [Finset.mul_sum]
    _ ≤ 416 * Real.exp 2 / a ^ 2 * (q ^ L * (3 / a)) := by gcongr
    _ = 1248 * Real.exp 2 / a ^ 3 * q ^ L := by field_simp; ring

/-- Box sums split into the ball of radius `L` and the shells beyond it. -/
lemma imnd_box_le_ball_add_tail (hβ : 0 ≤ β) {L R : ℕ} (hLR : L ≤ R) :
    ∑ x ∈ boxFinset 3 R, freePhysTwoPoint 3 β x ≤
      ∑ x ∈ boxFinset 3 L, freePhysTwoPoint 3 β x +
        ∑ s ∈ Finset.Ioc L R, ∑ x ∈ boxShell 3 s, freePhysTwoPoint 3 β x := by
  classical
  have hsub : boxFinset 3 L ⊆ boxFinset 3 R := boxFinset_mono hLR
  rw [← Finset.sum_sdiff hsub, add_comm]
  gcongr
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ioc L R) : Set ℕ) (boxShell 3) :=
    fun s₁ _ s₂ _ hne => boxShell_disjoint hne
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
    freePhysTwoPoint_nonneg hβ x
  intro x hx
  rw [Finset.mem_sdiff] at hx
  obtain ⟨s, hs, hxs⟩ := imnd_mem_shell_of_annulus hx.1 hx.2
  exact Finset.mem_biUnion.mpr ⟨s, hs, hxs⟩

/-- Every finite set of sites lies in some box. -/
lemma imnd_finset_subset_box {d : ℕ} (S : Finset (Site d)) :
    ∃ R : ℕ, S ⊆ boxFinset d R := by
  classical
  refine ⟨S.sup fun x => Finset.univ.sup fun i => (x i).natAbs, fun x hx => ?_⟩
  refine mem_boxFinset.mpr fun i => ?_
  exact (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun x => Finset.univ.sup fun i => (x i).natAbs) hx)

/-- **Fisher-type bound `χ ≤ K ξ² (1 + log ξ)²` (`d = 3`):** for `0 ≤ β ≤ β_c(3)` and every axis
decay rate `0 < a ≤ 1` (`G_β(n e₀) ≤ e^{-a n}` for all `n`),
`χ(β) ≤ K a⁻² (1 + log (1/a))²`. The constant `K` does not depend on `β` or `a`. -/
theorem ising3d_susc_le_rate :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, 0 ≤ β → β ≤ Ising.betaC 3 → ∀ a : ℝ, IsAxisRate β a →
      0 < a → a ≤ 1 →
        isingSusc 3 β ≤ K / a ^ 2 * (1 + Real.log (1 / a)) ^ 2 := by
  obtain ⟨C, hC, hball⟩ := imnd_ball_le
  refine ⟨16 * C + 1248 * Real.exp 2, by positivity, fun β hβ hβc a ha ha0 ha1 => ?_⟩
  set ℓ := Real.log (1 / a) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ ha0]; linarith)
  set L : ℕ := ⌈2 / a * ℓ⌉₊ with hL
  have hL1 : (L : ℝ) ≤ 2 / a * ℓ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hL2 : 2 / a * ℓ ≤ L := Nat.le_ceil _
  -- the ball
  have hball' : (C * ((2 * L + 1 : ℝ) ^ 2)) ≤ 16 * C / a ^ 2 * (1 + ℓ) ^ 2 := by
    have h3 : (3 : ℝ) ≤ 4 / a := by rw [le_div_iff₀ ha0]; linarith
    have h2L : (2 * L + 1 : ℝ) ≤ 4 / a * (1 + ℓ) := by
      have : (2 * L + 1 : ℝ) ≤ 4 / a * ℓ + 3 := by
        have : 2 * (2 / a * ℓ + 1) + 1 = 4 / a * ℓ + 3 := by ring
        linarith
      nlinarith
    have hsq : (2 * L + 1 : ℝ) ^ 2 ≤ (4 / a * (1 + ℓ)) ^ 2 := by
      gcongr
    calc C * ((2 * L + 1 : ℝ) ^ 2) ≤ C * (4 / a * (1 + ℓ)) ^ 2 := by gcongr
      _ = 16 * C / a ^ 2 * (1 + ℓ) ^ 2 := by field_simp; ring
  -- the tail
  have htail : 1248 * Real.exp 2 / a ^ 3 * Real.exp (-(a / 2)) ^ L ≤
      1248 * Real.exp 2 / a ^ 2 * (1 + ℓ) ^ 2 := by
    have hpow : Real.exp (-(a / 2)) ^ L ≤ a := by
      rw [← Real.exp_nat_mul]
      have : (L : ℝ) * -(a / 2) ≤ Real.log a := by
        have hla : Real.log a = -ℓ := by rw [hℓ, one_div, Real.log_inv, neg_neg]
        rw [hla]
        have : 2 / a * ℓ * a = 2 * ℓ := by field_simp
        nlinarith
      calc Real.exp (L * -(a / 2)) ≤ Real.exp (Real.log a) := Real.exp_le_exp.mpr this
        _ = a := Real.exp_log ha0
    have h1 : (1 : ℝ) ≤ (1 + ℓ) ^ 2 := by nlinarith
    calc 1248 * Real.exp 2 / a ^ 3 * Real.exp (-(a / 2)) ^ L
        ≤ 1248 * Real.exp 2 / a ^ 3 * a := by gcongr
      _ = 1248 * Real.exp 2 / a ^ 2 := by field_simp
      _ ≤ 1248 * Real.exp 2 / a ^ 2 * (1 + ℓ) ^ 2 := le_mul_of_one_le_right (by positivity) h1
  refine tsum_le_of_sum_le' (by positivity) fun S => ?_
  obtain ⟨R₀, hR₀⟩ := imnd_finset_subset_box S
  set R := max R₀ L
  have hSR : S ⊆ boxFinset 3 R := hR₀.trans (boxFinset_mono (le_max_left _ _))
  calc ∑ x ∈ S, freePhysTwoPoint 3 β x
      ≤ ∑ x ∈ boxFinset 3 R, freePhysTwoPoint 3 β x :=
        Finset.sum_le_sum_of_subset_of_nonneg hSR fun x _ _ => freePhysTwoPoint_nonneg hβ x
    _ ≤ ∑ x ∈ boxFinset 3 L, freePhysTwoPoint 3 β x +
        ∑ s ∈ Finset.Ioc L R, ∑ x ∈ boxShell 3 s, freePhysTwoPoint 3 β x :=
        imnd_box_le_ball_add_tail hβ (le_max_right _ _)
    _ ≤ C * ((2 * L + 1 : ℝ) ^ 2) + 1248 * Real.exp 2 / a ^ 3 * Real.exp (-(a / 2)) ^ L :=
        add_le_add (hball β hβ hβc L) (imnd_tail_le hβ ha ha0 ha1 L R)
    _ ≤ 16 * C / a ^ 2 * (1 + ℓ) ^ 2 + 1248 * Real.exp 2 / a ^ 2 * (1 + ℓ) ^ 2 :=
        add_le_add hball' htail
    _ = (16 * C + 1248 * Real.exp 2) / a ^ 2 * (1 + ℓ) ^ 2 := by ring

end SuscBound

/-! ## D. `ν ≥ 1/2` in `d = 3` -/

section Nu

variable {β : ℝ}

lemma imnd_isAxisRate_mono {a b : ℝ} (ha : IsAxisRate β a) (hb : 0 ≤ b) (hba : b ≤ a) :
    IsAxisRate β b := by
  refine ⟨hb, fun n => (ha.2 n).trans ?_⟩
  rw [Real.exp_le_exp]
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

/-- **`ν ≥ 1/2` with a logarithm (`d = 3`):** every axis decay rate `a` of `G_β` satisfies
`min(a, 1)² ≤ K (β_c - β) (1 + log (1 / min(a, 1)))²` on `[0, β_c(3))`. Inputs: the Fisher-type
bound `ising3d_susc_le_rate` and the unconditional `γ ≥ 1`. -/
theorem ising3d_nu_rate_log :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, 0 ≤ β → β < Ising.betaC 3 → ∀ a : ℝ, IsAxisRate β a →
      min a 1 ^ 2 ≤
        K * (Ising.betaC 3 - β) * (1 + Real.log (1 / min a 1)) ^ 2 := by
  obtain ⟨K, hK, hχ⟩ := ising3d_susc_le_rate
  refine ⟨6 * K, by positivity, fun β hβ hlt a ha => ?_⟩
  set a' := min a 1 with ha'
  have hD : 0 < Ising.betaC 3 - β := sub_pos.mpr hlt
  have ha'0 : 0 ≤ a' := le_min ha.1 zero_le_one
  rcases eq_or_lt_of_le ha'0 with h0 | hpos
  · rw [← h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  have ha'1 : a' ≤ 1 := min_le_right _ _
  have ha'r : IsAxisRate β a' := imnd_isAxisRate_mono ha hpos.le (min_le_left _ _)
  have hup := hχ β hβ hlt.le a' ha'r hpos ha'1
  have hlow := ising_gamma_ge_one_three_uncond hβ hlt
  rw [imnd_freeSusc_eq_isingSusc] at hlow
  set ℓ := (1 + Real.log (1 / a')) ^ 2
  have h := hlow.trans hup
  have key : a' ^ 2 * (1 / (6 * (Ising.betaC 3 - β))) ≤ a' ^ 2 * (K / a' ^ 2 * ℓ) :=
    mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hne : a' ≠ 0 := hpos.ne'
  have e1 : a' ^ 2 * (K / a' ^ 2 * ℓ) = K * ℓ := by field_simp
  have e2 : a' ^ 2 * (1 / (6 * (Ising.betaC 3 - β))) = a' ^ 2 / (6 * (Ising.betaC 3 - β)) := by
    ring
  rw [e1, e2, div_le_iff₀ (by positivity)] at key
  linarith

/-- **`ν ≥ 1/2` (`d = 3`), power form:** for every `δ > 0` there is `C` with
`min(a, 1)^{2 + 2δ} ≤ C (β_c(3) - β)` for every axis decay rate `a` of `G_β`, `0 ≤ β < β_c(3)`.
Equivalently the correlation length `ξ = 1/a` obeys `ξ ≥ min(1, (C (β_c - β))^{-1/(2+2δ)})`,
i.e. `ν ≥ 1/(2 + 2δ)` for every `δ > 0`. -/
theorem ising3d_nu_rate_pow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 ≤ β → β < Ising.betaC 3 → ∀ a : ℝ, IsAxisRate β a →
      min a 1 ^ (2 + 2 * δ) ≤ C * (Ising.betaC 3 - β) := by
  obtain ⟨K, hK, hν⟩ := ising3d_nu_rate_log
  refine ⟨K * (1 + 1 / δ) ^ 2, by positivity, fun β hβ hlt a ha => ?_⟩
  set a' := min a 1 with ha'
  have hD : 0 < Ising.betaC 3 - β := sub_pos.mpr hlt
  have ha'0 : 0 ≤ a' := le_min ha.1 zero_le_one
  rcases eq_or_lt_of_le ha'0 with h0 | hpos
  · rw [← h0, Real.zero_rpow (by positivity)]
    positivity
  have ha'1 : a' ≤ 1 := min_le_right _ _
  have h := hν β hβ hlt a ha
  rw [← ha'] at h
  set t : ℝ := (1 / a') ^ δ with ht
  have hinv1 : 1 ≤ 1 / a' := by rw [le_div_iff₀ hpos]; linarith
  have ht1 : 1 ≤ t := Real.one_le_rpow hinv1 hδ.le
  have hlog : Real.log (1 / a') ≤ t / δ := Real.log_le_rpow_div (by positivity) hδ
  have hsum : 1 + Real.log (1 / a') ≤ (1 + 1 / δ) * t := by
    have : t / δ = 1 / δ * t := by ring
    nlinarith
  have hlog0 : 0 ≤ Real.log (1 / a') := Real.log_nonneg hinv1
  have hsq : (1 + Real.log (1 / a')) ^ 2 ≤ ((1 + 1 / δ) * t) ^ 2 := by gcongr
  have h2 : a' ^ 2 ≤ K * (Ising.betaC 3 - β) * ((1 + 1 / δ) * t) ^ 2 :=
    h.trans (by gcongr)
  -- `t² a'^{2δ} = 1`
  have hta : t ^ 2 * a' ^ (2 * δ) = 1 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast
    rw [mul_comm δ 2, ← Real.mul_rpow (by positivity) hpos.le, one_div,
      inv_mul_cancel₀ hpos.ne', Real.one_rpow]
  have hsplit : a' ^ (2 + 2 * δ) = a' ^ 2 * a' ^ (2 * δ) := by
    rw [Real.rpow_add hpos, Real.rpow_two]
  rw [hsplit]
  have hpow0 : 0 ≤ a' ^ (2 * δ) := Real.rpow_nonneg hpos.le _
  calc a' ^ 2 * a' ^ (2 * δ)
      ≤ K * (Ising.betaC 3 - β) * ((1 + 1 / δ) * t) ^ 2 * a' ^ (2 * δ) := by gcongr
    _ = K * (1 + 1 / δ) ^ 2 * (Ising.betaC 3 - β) * (t ^ 2 * a' ^ (2 * δ)) := by ring
    _ = K * (1 + 1 / δ) ^ 2 * (Ising.betaC 3 - β) := by rw [hta, mul_one]

end Nu

/-! ## E. The axis mass -/

section Mass

variable {β : ℝ}

/-- The axis mass `m(β)`: the supremum of the exponential decay rates of `G_β(n e₀)`; the
correlation length is `ξ(β) = 1 / m(β)`. -/
noncomputable def isingAxisMass (β : ℝ) : ℝ := sSup {a | IsAxisRate β a}

lemma imnd_isAxisRate_zero (hβ : 0 ≤ β) : IsAxisRate β 0 :=
  ⟨le_rfl, fun n => by simpa using freePhysTwoPoint_le_one hβ (imndAxis n)⟩

lemma imnd_isClosed_axisRates (β : ℝ) : IsClosed {a | IsAxisRate β a} := by
  have : {a | IsAxisRate β a} =
      Set.Ici 0 ∩ ⋂ n : ℕ, {a : ℝ | freePhysTwoPoint 3 β (imndAxis n) ≤ Real.exp (-a * n)} := by
    ext a; simp [IsAxisRate]
  rw [this]
  refine isClosed_Ici.inter (isClosed_iInter fun n => isClosed_le continuous_const ?_)
  fun_prop

/-- The mass is itself a decay rate: `G_β(n e₀) ≤ e^{-m(β) n}` for every `n`. -/
theorem isingAxisMass_isAxisRate (hβ : 0 ≤ β) : IsAxisRate β (isingAxisMass β) := by
  by_cases hb : BddAbove {a | IsAxisRate β a}
  · exact (imnd_isClosed_axisRates β).csSup_mem ⟨0, imnd_isAxisRate_zero hβ⟩ hb
  · rw [isingAxisMass, Real.sSup_of_not_bddAbove hb]
    exact imnd_isAxisRate_zero hβ

/-- **`ν ≥ 1/2` for the axis mass (`d = 3`):** `min(m(β), 1)^{2 + 2δ} ≤ C (β_c(3) - β)`. -/
theorem ising3d_mass_pow_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 ≤ β → β < Ising.betaC 3 →
      min (isingAxisMass β) 1 ^ (2 + 2 * δ) ≤ C * (Ising.betaC 3 - β) := by
  obtain ⟨C, hC, h⟩ := ising3d_nu_rate_pow hδ
  exact ⟨C, hC, fun β hβ hlt => h β hβ hlt _ (isingAxisMass_isAxisRate hβ)⟩

lemma imnd_l1dist_axis (n : ℕ) : l1dist 3 (Percolation.origin 3) (imndAxis n) = n := by
  simp [l1dist, imndAxis, Percolation.origin]

/-- Near `β_c(3)` some axis correlation is positive: otherwise `χ ≤ 125`, against `γ ≥ 1`. -/
lemma imnd_exists_axis_pos (hβ : 0 ≤ β) (hlt : β < Ising.betaC 3)
    (hnear : Ising.betaC 3 - β < 1 / 750) :
    ∃ n : ℕ, 1 ≤ n ∧ 0 < freePhysTwoPoint 3 β (imndAxis n) := by
  by_contra hcon
  push Not at hcon
  have hzero : ∀ n : ℕ, 1 ≤ n → freePhysTwoPoint 3 β (imndAxis n) = 0 := fun n hn =>
    le_antisymm (hcon n hn) (freePhysTwoPoint_nonneg hβ _)
  have hD : 0 < Ising.betaC 3 - β := sub_pos.mpr hlt
  have hlow := ising_gamma_ge_one_three_uncond hβ hlt
  rw [imnd_freeSusc_eq_isingSusc] at hlow
  have hup : isingSusc 3 β ≤ 125 := by
    refine tsum_le_of_sum_le' (by norm_num) fun S => ?_
    obtain ⟨R₀, hR₀⟩ := imnd_finset_subset_box S
    set R := max R₀ 2
    have hSR : S ⊆ boxFinset 3 R := hR₀.trans (boxFinset_mono (le_max_left _ _))
    have htail : ∑ s ∈ Finset.Ioc 2 R, ∑ x ∈ boxShell 3 s, freePhysTwoPoint 3 β x = 0 := by
      refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun x hx => ?_
      have hs3 : 3 ≤ s := by have := (Finset.mem_Ioc.mp hs).1; omega
      obtain ⟨n, hn, hle⟩ := imnd_shell_le_axis hβ (by omega) hx
      exact le_antisymm (hle.trans (hzero n (by omega)).le) (freePhysTwoPoint_nonneg hβ x)
    have hball : ∑ x ∈ boxFinset 3 2, freePhysTwoPoint 3 β x ≤ 125 := by
      have := Finset.sum_le_card_nsmul (boxFinset 3 2) (freePhysTwoPoint 3 β) 1
        fun x _ => freePhysTwoPoint_le_one hβ x
      rw [boxFinset_card] at this
      norm_num at this
      exact this
    calc ∑ x ∈ S, freePhysTwoPoint 3 β x
        ≤ ∑ x ∈ boxFinset 3 R, freePhysTwoPoint 3 β x :=
          Finset.sum_le_sum_of_subset_of_nonneg hSR fun x _ _ => freePhysTwoPoint_nonneg hβ x
      _ ≤ ∑ x ∈ boxFinset 3 2, freePhysTwoPoint 3 β x +
          ∑ s ∈ Finset.Ioc 2 R, ∑ x ∈ boxShell 3 s, freePhysTwoPoint 3 β x :=
          imnd_box_le_ball_add_tail hβ (le_max_right _ _)
      _ ≤ 125 := by rw [htail, add_zero]; exact hball
  have h1 : 750 * (Ising.betaC 3 - β) < 1 := by linarith
  have h2 : (125 : ℝ) < 1 / (6 * (Ising.betaC 3 - β)) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  linarith

/-- **The axis mass near `β_c(3)`:** for `0 ≤ β < β_c(3)` with `β_c(3) - β < 1/750`, `m(β)` is
positive, is a decay rate, and is the largest one. So `ξ(β) = 1 / m(β)` is the exact exponential
correlation length along the axis, finite below `β_c(3)`. -/
theorem ising3d_axisMass_spec (hβ : 0 ≤ β) (hlt : β < Ising.betaC 3)
    (hnear : Ising.betaC 3 - β < 1 / 750) :
    0 < isingAxisMass β ∧ IsAxisRate β (isingAxisMass β) ∧
      ∀ a, IsAxisRate β a → a ≤ isingAxisMass β := by
  obtain ⟨n, hn, hpos⟩ := imnd_exists_axis_pos hβ hlt hnear
  have hbdd : BddAbove {a | IsAxisRate β a} := by
    refine ⟨-Real.log (freePhysTwoPoint 3 β (imndAxis n)) / n, fun a ha => ?_⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := ha.2 n
    have hl := Real.log_le_log hpos h
    rw [Real.log_exp] at hl
    rw [le_div_iff₀ hn']
    linarith
  refine ⟨?_, isingAxisMass_isAxisRate hβ, fun a ha => le_csSup hbdd ha⟩
  obtain ⟨-, -, hdecay⟩ := ising_sharp_phase_transition (d := 3) (by norm_num)
  obtain ⟨c, hc, hdec⟩ := hdecay β hβ hlt
  have hrate : IsAxisRate β c := by
    refine ⟨hc.le, fun m => ?_⟩
    have h1 := imf_freePhysTwoPoint_le_plusCorr hβ (imndAxis m)
    have h2 := hdec (imndAxis m)
    rw [imnd_l1dist_axis] at h2
    exact h1.trans (by simpa [neg_mul] using h2)
  exact lt_of_lt_of_le hc (le_csSup hbdd hrate)

end Mass

/-! ## F. `δ ≥ 3` from the critical field inequality -/

section Delta

/-- **Integration of the critical field inequality.** Let `m ≥ 0` be nondecreasing and
differentiable on `(0, h₀)` with `1 - m² ≤ K (m² + h m) m'` there. Then `m(h)³ ≥ c h` on
`(0, h₀)`, with `c = min(9/(8K), 1/(8h₀), 9/(64K² h₀))`. -/
lemma imnd_cube_lower_of_ode {K h₀ : ℝ} (hK : 0 < K) (hh₀ : 0 < h₀) (m : ℝ → ℝ)
    (hnn : ∀ h ∈ Ioo 0 h₀, 0 ≤ m h)
    (hmono : MonotoneOn m (Ioo 0 h₀))
    (hdiff : ∀ h ∈ Ioo 0 h₀, DifferentiableAt ℝ m h)
    (hode : ∀ h ∈ Ioo 0 h₀, 1 - m h ^ 2 ≤ K * (m h ^ 2 + h * m h) * deriv m h) :
    ∀ h ∈ Ioo 0 h₀,
      min (min (9 / (8 * K)) (1 / (8 * h₀))) (9 / (64 * K ^ 2 * h₀)) * h ≤ m h ^ 3 := by
  intro h hh
  set c := min (min (9 / (8 * K)) (1 / (8 * h₀))) (9 / (64 * K ^ 2 * h₀))
  have hc1 : c ≤ 9 / (8 * K) := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ 1 / (8 * h₀) := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ 9 / (64 * K ^ 2 * h₀) := min_le_right _ _
  have hc0 : 0 < c := by positivity
  have hm0 := hnn h hh
  -- derivative of `m` is nonnegative
  have hderiv_nn : ∀ s ∈ Ioo 0 h₀, 0 ≤ deriv m s := by
    intro s hs
    have hslope := (hdiff s hs).hasDerivAt.tendsto_slope_zero_right
    refine ge_of_tendsto hslope ?_
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), s + t ∈ Ioo 0 h₀ := by
      have : Tendsto (fun t => s + t) (𝓝[>] (0 : ℝ)) (𝓝 (s + 0)) :=
        (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
      rw [add_zero] at this
      exact this (isOpen_Ioo.mem_nhds hs)
    filter_upwards [hmem, self_mem_nhdsWithin] with t ht htpos
    have : m s ≤ m (s + t) := hmono hs ht (by linarith [mem_Ioi.mp htpos])
    have htp : 0 < t := htpos
    simp only [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr htp.le) (by linarith)
  by_cases hbig : 1 / 2 ≤ m h
  · have : (1 : ℝ) / 8 ≤ m h ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hbig 3
      norm_num at this ⊢; linarith
    have hch : c * h ≤ 1 / 8 := by
      calc c * h ≤ 1 / (8 * h₀) * h := mul_le_mul_of_nonneg_right hc2 hh.1.le
        _ ≤ 1 / (8 * h₀) * h₀ := mul_le_mul_of_nonneg_left hh.2.le (by positivity)
        _ = 1 / 8 := by field_simp
    linarith
  push Not at hbig
  -- `g(s) = K (m³/3 + h m²/2) - 3 s / 4` is monotone on `(0, h]`
  set g : ℝ → ℝ := fun s => K * (m s ^ 3 / 3 + h * m s ^ 2 / 2) - 3 / 4 * s with hg
  have hgderiv : ∀ s ∈ Ioo 0 h₀,
      HasDerivAt g (K * (m s ^ 2 * deriv m s + h * (m s * deriv m s)) - 3 / 4) s := by
    intro s hs
    have hm := (hdiff s hs).hasDerivAt
    have h3 := hm.pow 3
    have h2 := hm.pow 2
    have := ((h3.div_const 3).add ((h2.const_mul h).div_const 2)).const_mul K
    have := this.sub ((hasDerivAt_id s).const_mul (3 / 4))
    convert this using 1
    · funext y; simp [hg]
    · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring
  have hgmono : ∀ s ∈ Ioo 0 h, g s ≤ g h := by
    intro s hs
    have hsub : Icc s h ⊆ Ioo 0 h₀ := fun u hu => ⟨hs.1.trans_le hu.1, hu.2.trans_lt hh.2⟩
    have hmon : MonotoneOn g (Icc s h) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s h) ?_ ?_ ?_
      · exact fun u hu => (hgderiv u (hsub hu)).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        exact (hgderiv u (hsub (Ioo_subset_Icc_self hu))).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have huI := hsub (Ioo_subset_Icc_self hu)
        rw [(hgderiv u huI).deriv]
        have hmu0 := hnn u huI
        have hmu : m u ≤ m h := hmono huI hh hu.2.le
        have hmuh : m u < 1 / 2 := hmu.trans_lt hbig
        have hd := hderiv_nn u huI
        have hode_u := hode u huI
        have hu_le : u ≤ h := hu.2.le
        have hmono_term : K * (m u ^ 2 + u * m u) * deriv m u ≤
            K * (m u ^ 2 * deriv m u + h * (m u * deriv m u)) := by
          have : u * m u * deriv m u ≤ h * (m u * deriv m u) := by
            have := mul_nonneg hmu0 hd
            nlinarith
          nlinarith
        nlinarith
    exact hmon (left_mem_Icc.mpr hs.2.le) (right_mem_Icc.mpr hs.2.le) hs.2.le
  have hg_nonneg : 0 ≤ g h := by
    by_contra hneg
    push Not at hneg
    set s := min (h / 2) (-(g h) / 2) with hsdef
    have hs0 : 0 < s := lt_min (by linarith [hh.1]) (by linarith)
    have hsh : s < h := (min_le_left _ _).trans_lt (by linarith [hh.1])
    have hsI : s ∈ Ioo 0 h₀ := ⟨hs0, hsh.trans hh.2⟩
    have hgs := hgmono s ⟨hs0, hsh⟩
    have hms := hnn s hsI
    have hgs_low : -(3 / 4 * s) ≤ g s := by
      simp only [hg]
      have : 0 ≤ K * (m s ^ 3 / 3 + h * m s ^ 2 / 2) := by
        have := hh.1; positivity
      linarith
    have hs_le : s ≤ -(g h) / 2 := min_le_right _ _
    nlinarith
  simp only [hg] at hg_nonneg
  -- conclude
  have hh0 := hh.1
  by_cases hcase : 3 * h / 8 ≤ K * (m h ^ 3 / 3)
  · have : 9 / (8 * K) * h ≤ m h ^ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc c * h ≤ 9 / (8 * K) * h := by gcongr
      _ ≤ m h ^ 3 := this
  · push Not at hcase
    have h2 : 3 / 4 ≤ K * m h ^ 2 * 2 := by nlinarith
    have hsq : 3 / (8 * K) ≤ m h ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hm1 : m h ≤ 1 := by linarith
    have hm4 : (3 / (8 * K)) ^ 2 ≤ m h ^ 3 := by
      have : (3 / (8 * K)) ^ 2 ≤ (m h ^ 2) ^ 2 := by gcongr
      have : (m h ^ 2) ^ 2 ≤ m h ^ 3 := by
        have : m h ^ 4 ≤ m h ^ 3 := pow_le_pow_of_le_one hm0 hm1 (by norm_num)
        calc (m h ^ 2) ^ 2 = m h ^ 4 := by ring
          _ ≤ _ := this
      linarith
    have hkey : 9 / (64 * K ^ 2 * h₀) * h ≤ (3 / (8 * K)) ^ 2 := by
      have : h ≤ h₀ := hh.2.le
      have e : (3 / (8 * K)) ^ 2 = 9 / (64 * K ^ 2) := by field_simp; ring
      rw [e, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg K]
    calc c * h ≤ 9 / (64 * K ^ 2 * h₀) * h := by gcongr
      _ ≤ _ := hkey
      _ ≤ _ := hm4

/-- **Named Prop (critical field inequality).** At `β_c(d)`, the infinite-volume magnetization
`M(h) = sctInfiniteFieldMag d β_c h` (free boundary, field `h`) is differentiable on `(0, h₀)` and
`1 - M² ≤ K (M² + h M) ∂_h M` there.

Literature, with `K = 2d`: the Duminil-Copin–Tassion mean-field inequality at fixed field (here
`sctInfiniteMeanfieldG_antitone_above`: `β²(1 - M²)` is antitone above `β_c`) gives
`1 - M² ≤ β M ∂_β M`, and the GHS inequality `⟨σ_0; σ_xσ_y⟩ ≤ ⟨σ_x⟩⟨σ_0;σ_y⟩ + ⟨σ_y⟩⟨σ_0;σ_x⟩`
summed over the edges gives `β ∂_β M ≤ (2d M + h) ∂_h M` (Aizenman–Barsky–Fernández 1987,
Aizenman–Fernández 1986). Not proved here: the passage of the second inequality to infinite
volume and the differentiability of `M` in `β`. -/
def IsingCriticalFieldInequality (d : ℕ) (K h₀ : ℝ) : Prop :=
  ∀ h ∈ Ioo 0 h₀,
    DifferentiableAt ℝ (fun t => sctInfiniteFieldMag d (Ising.betaC d) t) h ∧
      1 - sctInfiniteFieldMag d (Ising.betaC d) h ^ 2 ≤
        K * (sctInfiniteFieldMag d (Ising.betaC d) h ^ 2 +
          h * sctInfiniteFieldMag d (Ising.betaC d) h) *
          deriv (fun t => sctInfiniteFieldMag d (Ising.betaC d) t) h

/-- **`δ ≥ 3` (`d ≥ 2`), from the critical field inequality:** `M(β_c, h) ≥ c h^{1/3}` on
`(0, h₀)`, stated as `c h ≤ M(β_c, h)³`. -/
theorem ising_delta_ge_three_of_fieldInequality {d : ℕ} (hd : 2 ≤ d) {K h₀ : ℝ} (hK : 0 < K)
    (hh₀ : 0 < h₀) (hF : IsingCriticalFieldInequality d K h₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ h ∈ Ioo 0 h₀, c * h ≤ sctInfiniteFieldMag d (Ising.betaC d) h ^ 3 := by
  have hβc : 0 ≤ Ising.betaC d := (isr_betaC_pos hd).le
  refine ⟨_, by positivity, imnd_cube_lower_of_ode hK hh₀
    (fun t => sctInfiniteFieldMag d (Ising.betaC d) t)
    (fun h hh => sctInfiniteFieldMag_nonneg d _ h hβc hh.1.le)
    ((sctInfiniteFieldMag_monotone_field d _ hβc).mono fun t ht => le_of_lt ht.1)
    (fun h hh => (hF h hh).1) (fun h hh => (hF h hh).2)⟩

end Delta

end Criticality
end Ising
end StatMech
