/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising3DPointwiseIR

/-!
# Pointwise `d = 4` Critical Infrared Decay

This module combines the infinite-volume Messager–Miracle-Solé reflection inequality
`freePhysTwoPoint_reflect_le` with the unconditional critical ball bound
`critical_ising_ball_susceptibility_le_dim_ge_three` (at `d = 4`) to prove the pointwise
infrared bound `G(x) ≤ C / ‖x‖_∞²` for the critical four-dimensional two-point function
`G = freePhysTwoPoint 4 (Ising.betaC 4)`, and transfers it to every finite box.

## Main results (all unconditional)

* `ising4d_critical_ball_le`: `∑_{B_R} G ≤ C (2 R + 1)²`.
* `freePhysTwoPoint4_axis_le_orthant`: `G((a + b + c + e) e₀) ≤ G(a, b, c, e)` for
  nonnegative coordinates.
* `ising4d_critical_axis_le`: `G(n e₀) ≤ C / n²` for every `n ≥ 1`.
* `ising4d_critical_shell_pointwise_le`: `G(x) ≤ C / r²` on every `ℓ∞`-shell of radius `r ≥ 1`;
  `ising4d_shellUpperPowerLaw_zero` packages it as `ShellUpperPowerLaw 4 β_c 0`.
* `ising4d_critical_pointwise_le`: `G(y) ≤ C / ‖y‖_∞²` for every `y ≠ 0`.
* `ising4d_critical_box_pointwise_ir`: for every finite `S ⊆ ℤ⁴` and `u ≠ x` in `S`,
  `⟨σ_x σ_u⟩_{S, β_c(4)} ≤ C / ‖u - x‖_∞²`, with `C` independent of `S`.
* `ising4d_critical_box_pointwise_ir_eventually`: the same bound in the exact shape of the
  pointwise infrared hypothesis on the boxes `B_{2R}` used by the ADC multiplicity analysis
  (with `supDist x u` written out as `Finset.univ.sup fun i => (u i - x i).natAbs`).
* `ising4d_eta_nonneg_of_shellLowerPowerLaw`: a shell lower law `c r^{-(2 + η)} ≤ G` forces
  `η ≥ 0`.

## References

- A. Messager and S. Miracle-Solé, *Correlation functions and boundary conditions in the Ising
  ferromagnet*, J. Stat. Phys. 17 (1977), 245–262.
- J. Fröhlich, B. Simon, and T. Spencer, *Infrared bounds, phase transitions and
  continuous symmetry breaking*, Comm. Math. Phys. 50 (1976), 79–95.
- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴₄ models*, Ann. of Math. 194 (2021), 163–235.
-/

@[expose] public section

open Filter Finset
open scoped BigOperators

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared

/-! ## A. The critical ball bound in `d = 4` -/

section Ball

/-- The critical inverse temperature in `d = 4` is positive. -/
theorem betaC_four_pos : 0 < Ising.betaC 4 := by
  rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le (by norm_num : 2 ≤ 4),
    isingFK_betaC_eq_tildeBetaCIsing (by norm_num : 2 ≤ 4)]
  exact tildeBetaCIsing_pos (by norm_num : 2 ≤ 4)

/-- **Critical `d = 4` ball infrared bound:** `∑_{B_R} G_{β_c(4)} ≤ C (2 R + 1)²`. -/
theorem ising4d_critical_ball_le :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ,
      ∑ z ∈ boxFinset 4 R, freePhysTwoPoint 4 (Ising.betaC 4) z ≤
        C * ((2 * R + 1 : ℝ) ^ 2) := by
  obtain ⟨C, hC, hball⟩ := critical_ising_ball_susceptibility_le_dim_ge_three (d := 4)
    (by norm_num)
  exact ⟨C / Ising.betaC 4, div_pos hC betaC_four_pos, hball⟩

end Ball

/-! ## B. Reflection comparisons on `ℤ⁴` -/

section Reflections4

variable {β : ℝ}

lemma origin_four : Percolation.origin 4 = ![0, 0, 0, 0] := by
  funext k; fin_cases k <;> rfl

/-- `G_β((k + 2) e₀) ≤ G_β(k e₀)` for `k ≥ 0` (reflection in `x₀ = k + 1`). -/
theorem freePhysTwoPoint4_axis_step (hβ : 0 ≤ β) (k : ℤ) (hk : 0 ≤ k) :
    freePhysTwoPoint 4 β ![k + 2, 0, 0, 0] ≤ freePhysTwoPoint 4 β ![k, 0, 0, 0] := by
  have h := freePhysTwoPoint_reflect_le (coordRefl (0 : Fin 4) (k + 1))
    (by rw [origin_four]; simp [coordRefl]; omega) hβ (y := ![k, 0, 0, 0])
    (by simp [coordRefl])
  have hρ : (coordRefl (0 : Fin 4) (k + 1)).ρ ![k, 0, 0, 0] = ![k + 2, 0, 0, 0] := by
    funext j
    fin_cases j <;> simp [coordRefl, Function.update]
    ring
  rwa [hρ] at h

/-- `G_β((s + 2 j) e₀) ≤ G_β(s e₀)` for `s ≥ 0`. -/
theorem freePhysTwoPoint4_axis_le_of_parity (hβ : 0 ≤ β) (s : ℤ) (hs : 0 ≤ s) (j : ℕ) :
    freePhysTwoPoint 4 β ![s + 2 * j, 0, 0, 0] ≤ freePhysTwoPoint 4 β ![s, 0, 0, 0] := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := freePhysTwoPoint4_axis_step hβ (s + 2 * j) (by positivity)
    push_cast
    rw [show s + 2 * ((j : ℤ) + 1) = s + 2 * j + 2 by ring]
    exact h.trans ih

/-- **Orthant comparison.** `G_β((a + b + c + e) e₀) ≤ G_β(a, b, c, e)` for nonnegative
coordinates (three diagonal reflections). -/
theorem freePhysTwoPoint4_axis_le_orthant (hβ : 0 ≤ β) (a b c e : ℤ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    freePhysTwoPoint 4 β ![a + b + c + e, 0, 0, 0] ≤ freePhysTwoPoint 4 β ![a, b, c, e] := by
  have h1 := freePhysTwoPoint_reflect_le (diagRefl (0 : Fin 4) 3 (by decide) a)
    (by rw [origin_four]; simp [diagRefl]; omega) hβ (y := ![a, b, c, e])
    (by simp [diagRefl]; omega)
  have hρ1 : (diagRefl (0 : Fin 4) 3 (by decide) a).ρ ![a, b, c, e] = ![a + e, b, c, 0] := by
    funext j
    fin_cases j <;> simp [diagRefl]
    ring
  rw [hρ1] at h1
  have h2 := freePhysTwoPoint_reflect_le (diagRefl (0 : Fin 4) 2 (by decide) (a + e))
    (by rw [origin_four]; simp [diagRefl]; omega) hβ (y := ![a + e, b, c, 0])
    (by simp [diagRefl]; omega)
  have hρ2 : (diagRefl (0 : Fin 4) 2 (by decide) (a + e)).ρ ![a + e, b, c, 0] =
      ![a + e + c, b, 0, 0] := by
    funext j
    fin_cases j <;> simp [diagRefl]
    ring
  rw [hρ2] at h2
  have h3 := freePhysTwoPoint_reflect_le (diagRefl (0 : Fin 4) 1 (by decide) (a + e + c))
    (by rw [origin_four]; simp [diagRefl]; omega) hβ (y := ![a + e + c, b, 0, 0])
    (by simp [diagRefl]; omega)
  have hρ3 : (diagRefl (0 : Fin 4) 1 (by decide) (a + e + c)).ρ ![a + e + c, b, 0, 0] =
      ![a + b + c + e, 0, 0, 0] := by
    funext j
    fin_cases j <;> simp [diagRefl]
    ring
  rw [hρ3] at h3
  exact h3.trans (h2.trans h1)

lemma freePhysTwoPoint4_neg0 (hβ : 0 ≤ β) (a b c e : ℤ) :
    freePhysTwoPoint 4 β ![-a, b, c, e] = freePhysTwoPoint 4 β ![a, b, c, e] := by
  have h := freePhysTwoPoint_reflect_eq (coordRefl (0 : Fin 4) 0)
    (by rw [origin_four]; simp [coordRefl]) hβ ![a, b, c, e]
  have hρ : (coordRefl (0 : Fin 4) 0).ρ ![a, b, c, e] = ![-a, b, c, e] := by
    funext j; fin_cases j <;> simp [coordRefl, Function.update]
  rwa [hρ] at h

lemma freePhysTwoPoint4_neg1 (hβ : 0 ≤ β) (a b c e : ℤ) :
    freePhysTwoPoint 4 β ![a, -b, c, e] = freePhysTwoPoint 4 β ![a, b, c, e] := by
  have h := freePhysTwoPoint_reflect_eq (coordRefl (1 : Fin 4) 0)
    (by rw [origin_four]; simp [coordRefl]) hβ ![a, b, c, e]
  have hρ : (coordRefl (1 : Fin 4) 0).ρ ![a, b, c, e] = ![a, -b, c, e] := by
    funext j; fin_cases j <;> simp [coordRefl, Function.update]
  rwa [hρ] at h

lemma freePhysTwoPoint4_neg2 (hβ : 0 ≤ β) (a b c e : ℤ) :
    freePhysTwoPoint 4 β ![a, b, -c, e] = freePhysTwoPoint 4 β ![a, b, c, e] := by
  have h := freePhysTwoPoint_reflect_eq (coordRefl (2 : Fin 4) 0)
    (by rw [origin_four]; simp [coordRefl]) hβ ![a, b, c, e]
  have hρ : (coordRefl (2 : Fin 4) 0).ρ ![a, b, c, e] = ![a, b, -c, e] := by
    funext j; fin_cases j <;> simp [coordRefl, Function.update]
  rwa [hρ] at h

lemma freePhysTwoPoint4_neg3 (hβ : 0 ≤ β) (a b c e : ℤ) :
    freePhysTwoPoint 4 β ![a, b, c, -e] = freePhysTwoPoint 4 β ![a, b, c, e] := by
  have h := freePhysTwoPoint_reflect_eq (coordRefl (3 : Fin 4) 0)
    (by rw [origin_four]; simp [coordRefl]) hβ ![a, b, c, e]
  have hρ : (coordRefl (3 : Fin 4) 0).ρ ![a, b, c, e] = ![a, b, c, -e] := by
    funext j; fin_cases j <;> simp [coordRefl, Function.update]
  rwa [hρ] at h

lemma freePhysTwoPoint4_swap01 (hβ : 0 ≤ β) (a b c e : ℤ) :
    freePhysTwoPoint 4 β ![b, a, c, e] = freePhysTwoPoint 4 β ![a, b, c, e] := by
  have h := freePhysTwoPoint_reflect_eq (diagRefl (0 : Fin 4) 1 (by decide) 0)
    (by rw [origin_four]; simp [diagRefl]) hβ ![a, b, c, e]
  have hρ : (diagRefl (0 : Fin 4) 1 (by decide) 0).ρ ![a, b, c, e] = ![b, a, c, e] := by
    funext j; fin_cases j <;> simp [diagRefl]
  rwa [hρ] at h

lemma freePhysTwoPoint4_swap02 (hβ : 0 ≤ β) (a b c e : ℤ) :
    freePhysTwoPoint 4 β ![c, b, a, e] = freePhysTwoPoint 4 β ![a, b, c, e] := by
  have h := freePhysTwoPoint_reflect_eq (diagRefl (0 : Fin 4) 2 (by decide) 0)
    (by rw [origin_four]; simp [diagRefl]) hβ ![a, b, c, e]
  have hρ : (diagRefl (0 : Fin 4) 2 (by decide) 0).ρ ![a, b, c, e] = ![c, b, a, e] := by
    funext j; fin_cases j <;> simp [diagRefl]
  rwa [hρ] at h

lemma freePhysTwoPoint4_swap03 (hβ : 0 ≤ β) (a b c e : ℤ) :
    freePhysTwoPoint 4 β ![e, b, c, a] = freePhysTwoPoint 4 β ![a, b, c, e] := by
  have h := freePhysTwoPoint_reflect_eq (diagRefl (0 : Fin 4) 3 (by decide) 0)
    (by rw [origin_four]; simp [diagRefl]) hβ ![a, b, c, e]
  have hρ : (diagRefl (0 : Fin 4) 3 (by decide) 0).ρ ![a, b, c, e] = ![e, b, c, a] := by
    funext j; fin_cases j <;> simp [diagRefl]
  rwa [hρ] at h

lemma freePhysTwoPoint4_abs (hβ : 0 ≤ β) (a b c e : ℤ) :
    freePhysTwoPoint 4 β ![a, b, c, e] = freePhysTwoPoint 4 β ![|a|, |b|, |c|, |e|] := by
  have e0 : freePhysTwoPoint 4 β ![|a|, b, c, e] = freePhysTwoPoint 4 β ![a, b, c, e] := by
    rcases abs_choice a with h | h <;> rw [h]
    exact freePhysTwoPoint4_neg0 hβ a b c e
  have e1 : freePhysTwoPoint 4 β ![|a|, |b|, c, e] =
      freePhysTwoPoint 4 β ![|a|, b, c, e] := by
    rcases abs_choice b with h | h <;> rw [h]
    exact freePhysTwoPoint4_neg1 hβ _ b c e
  have e2 : freePhysTwoPoint 4 β ![|a|, |b|, |c|, e] =
      freePhysTwoPoint 4 β ![|a|, |b|, c, e] := by
    rcases abs_choice c with h | h <;> rw [h]
    exact freePhysTwoPoint4_neg2 hβ _ _ c e
  have e3 : freePhysTwoPoint 4 β ![|a|, |b|, |c|, |e|] =
      freePhysTwoPoint 4 β ![|a|, |b|, |c|, e] := by
    rcases abs_choice e with h | h <;> rw [h]
    exact freePhysTwoPoint4_neg3 hβ _ _ _ e
  rw [e3, e2, e1, e0]

/-- `G(a, b + 2, c, e) ≤ G(a, b, c, e)` for `b ≥ 0`. -/
lemma freePhysTwoPoint4_step1 (hβ : 0 ≤ β) (a b c e : ℤ) (hb : 0 ≤ b) :
    freePhysTwoPoint 4 β ![a, b + 2, c, e] ≤ freePhysTwoPoint 4 β ![a, b, c, e] := by
  have h := freePhysTwoPoint_reflect_le (coordRefl (1 : Fin 4) (b + 1))
    (by rw [origin_four]; simp [coordRefl]; omega) hβ (y := ![a, b, c, e])
    (by simp [coordRefl])
  have hρ : (coordRefl (1 : Fin 4) (b + 1)).ρ ![a, b, c, e] = ![a, b + 2, c, e] := by
    funext j; fin_cases j <;> simp [coordRefl, Function.update]; ring
  rwa [hρ] at h

/-- `G(a, b, c + 2, e) ≤ G(a, b, c, e)` for `c ≥ 0`. -/
lemma freePhysTwoPoint4_step2 (hβ : 0 ≤ β) (a b c e : ℤ) (hc : 0 ≤ c) :
    freePhysTwoPoint 4 β ![a, b, c + 2, e] ≤ freePhysTwoPoint 4 β ![a, b, c, e] := by
  have h := freePhysTwoPoint_reflect_le (coordRefl (2 : Fin 4) (c + 1))
    (by rw [origin_four]; simp [coordRefl]; omega) hβ (y := ![a, b, c, e])
    (by simp [coordRefl])
  have hρ : (coordRefl (2 : Fin 4) (c + 1)).ρ ![a, b, c, e] = ![a, b, c + 2, e] := by
    funext j; fin_cases j <;> simp [coordRefl, Function.update]; ring
  rwa [hρ] at h

/-- `G(a, b, c, e + 2) ≤ G(a, b, c, e)` for `e ≥ 0`. -/
lemma freePhysTwoPoint4_step3 (hβ : 0 ≤ β) (a b c e : ℤ) (he : 0 ≤ e) :
    freePhysTwoPoint 4 β ![a, b, c, e + 2] ≤ freePhysTwoPoint 4 β ![a, b, c, e] := by
  have h := freePhysTwoPoint_reflect_le (coordRefl (3 : Fin 4) (e + 1))
    (by rw [origin_four]; simp [coordRefl]; omega) hβ (y := ![a, b, c, e])
    (by simp [coordRefl])
  have hρ : (coordRefl (3 : Fin 4) (e + 1)).ρ ![a, b, c, e] = ![a, b, c, e + 2] := by
    funext j; fin_cases j <;> simp [coordRefl, Function.update]; ring
  rwa [hρ] at h

lemma freePhysTwoPoint4_le_mod1 (hβ : 0 ≤ β) (a c e : ℤ) (b : ℕ) :
    freePhysTwoPoint 4 β ![a, (b : ℤ), c, e] ≤
      freePhysTwoPoint 4 β ![a, ((b % 2 : ℕ) : ℤ), c, e] := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    by_cases hb : b < 2
    · rw [Nat.mod_eq_of_lt hb]
    · have h := freePhysTwoPoint4_step1 hβ a ((b - 2 : ℕ) : ℤ) c e (by positivity)
      have hcast : ((b - 2 : ℕ) : ℤ) + 2 = (b : ℤ) := by omega
      rw [hcast] at h
      have hmod : (b - 2) % 2 = b % 2 := by omega
      exact h.trans ((ih (b - 2) (by omega)).trans_eq (by rw [hmod]))

lemma freePhysTwoPoint4_le_mod2 (hβ : 0 ≤ β) (a b e : ℤ) (c : ℕ) :
    freePhysTwoPoint 4 β ![a, b, (c : ℤ), e] ≤
      freePhysTwoPoint 4 β ![a, b, ((c % 2 : ℕ) : ℤ), e] := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    by_cases hc : c < 2
    · rw [Nat.mod_eq_of_lt hc]
    · have h := freePhysTwoPoint4_step2 hβ a b ((c - 2 : ℕ) : ℤ) e (by positivity)
      have hcast : ((c - 2 : ℕ) : ℤ) + 2 = (c : ℤ) := by omega
      rw [hcast] at h
      have hmod : (c - 2) % 2 = c % 2 := by omega
      exact h.trans ((ih (c - 2) (by omega)).trans_eq (by rw [hmod]))

lemma freePhysTwoPoint4_le_mod3 (hβ : 0 ≤ β) (a b c : ℤ) (e : ℕ) :
    freePhysTwoPoint 4 β ![a, b, c, (e : ℤ)] ≤
      freePhysTwoPoint 4 β ![a, b, c, ((e % 2 : ℕ) : ℤ)] := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    by_cases he : e < 2
    · rw [Nat.mod_eq_of_lt he]
    · have h := freePhysTwoPoint4_step3 hβ a b c ((e - 2 : ℕ) : ℤ) (by positivity)
      have hcast : ((e - 2 : ℕ) : ℤ) + 2 = (e : ℤ) := by omega
      rw [hcast] at h
      have hmod : (e - 2) % 2 = e % 2 := by omega
      exact h.trans ((ih (e - 2) (by omega)).trans_eq (by rw [hmod]))

/-- `G(a, 1, c, e) ≤ G(a - 1, 0, c, e)` (antidiagonal reflection in `x₀ + x₁ = a`). -/
lemma freePhysTwoPoint4_anti1 (hβ : 0 ≤ β) (a c e : ℤ) (ha : 0 ≤ a) :
    freePhysTwoPoint 4 β ![a, 1, c, e] ≤ freePhysTwoPoint 4 β ![a - 1, 0, c, e] := by
  have h := freePhysTwoPoint_reflect_le (antiRefl (0 : Fin 4) 1 (by decide) a)
    (by rw [origin_four]; simp [antiRefl]; omega) hβ (y := ![a - 1, 0, c, e])
    (by simp [antiRefl])
  have hρ : (antiRefl (0 : Fin 4) 1 (by decide) a).ρ ![a - 1, 0, c, e] = ![a, 1, c, e] := by
    funext j; fin_cases j <;> simp [antiRefl]
  rwa [hρ] at h

/-- `G(a, b, 1, e) ≤ G(a - 1, b, 0, e)` (antidiagonal reflection in `x₀ + x₂ = a`). -/
lemma freePhysTwoPoint4_anti2 (hβ : 0 ≤ β) (a b e : ℤ) (ha : 0 ≤ a) :
    freePhysTwoPoint 4 β ![a, b, 1, e] ≤ freePhysTwoPoint 4 β ![a - 1, b, 0, e] := by
  have h := freePhysTwoPoint_reflect_le (antiRefl (0 : Fin 4) 2 (by decide) a)
    (by rw [origin_four]; simp [antiRefl]; omega) hβ (y := ![a - 1, b, 0, e])
    (by simp [antiRefl])
  have hρ : (antiRefl (0 : Fin 4) 2 (by decide) a).ρ ![a - 1, b, 0, e] = ![a, b, 1, e] := by
    funext j; fin_cases j <;> simp [antiRefl]
  rwa [hρ] at h

/-- `G(a, b, c, 1) ≤ G(a - 1, b, c, 0)` (antidiagonal reflection in `x₀ + x₃ = a`). -/
lemma freePhysTwoPoint4_anti3 (hβ : 0 ≤ β) (a b c : ℤ) (ha : 0 ≤ a) :
    freePhysTwoPoint 4 β ![a, b, c, 1] ≤ freePhysTwoPoint 4 β ![a - 1, b, c, 0] := by
  have h := freePhysTwoPoint_reflect_le (antiRefl (0 : Fin 4) 3 (by decide) a)
    (by rw [origin_four]; simp [antiRefl]; omega) hβ (y := ![a - 1, b, c, 0])
    (by simp [antiRefl])
  have hρ : (antiRefl (0 : Fin 4) 3 (by decide) a).ρ ![a - 1, b, c, 0] = ![a, b, c, 1] := by
    funext j; fin_cases j <;> simp [antiRefl]
  rwa [hρ] at h

/-- **Reduction to the axis.** For `a ≥ 3` and `b, c, e ≥ 0` there is `a' ∈ [a - 3, a]` with
`G(a, b, c, e) ≤ G(a' e₀)`. -/
theorem freePhysTwoPoint4_le_axis (hβ : 0 ≤ β) (a : ℤ) (b c e : ℕ) (ha : 3 ≤ a) :
    ∃ a' : ℤ, a - 3 ≤ a' ∧ a' ≤ a ∧
      freePhysTwoPoint 4 β ![a, (b : ℤ), (c : ℤ), (e : ℤ)] ≤
        freePhysTwoPoint 4 β ![a', 0, 0, 0] := by
  have h1 := ((freePhysTwoPoint4_le_mod1 hβ a (c : ℤ) (e : ℤ) b).trans
    (freePhysTwoPoint4_le_mod2 hβ a ((b % 2 : ℕ) : ℤ) (e : ℤ) c)).trans
    (freePhysTwoPoint4_le_mod3 hβ a ((b % 2 : ℕ) : ℤ) ((c % 2 : ℕ) : ℤ) e)
  -- strip a unit third coordinate, then a unit second, then a unit first
  have s3 : ∀ (x : ℤ) (p q : ℕ), 1 ≤ x → p ≤ 1 → q ≤ 1 → ∀ t : ℕ, t ≤ 1 →
      ∃ x' : ℤ, x - 1 ≤ x' ∧ x' ≤ x ∧
        freePhysTwoPoint 4 β ![x, (p : ℤ), (q : ℤ), (t : ℤ)] ≤
          freePhysTwoPoint 4 β ![x', (p : ℤ), (q : ℤ), 0] := by
    intro x p q hx _ _ t ht
    interval_cases t
    · exact ⟨x, by omega, le_rfl, by simp⟩
    · exact ⟨x - 1, by omega, by omega, by
        simpa using freePhysTwoPoint4_anti3 hβ x p q (by omega)⟩
  have s2 : ∀ (x : ℤ) (p : ℕ), 1 ≤ x → p ≤ 1 → ∀ q : ℕ, q ≤ 1 →
      ∃ x' : ℤ, x - 1 ≤ x' ∧ x' ≤ x ∧
        freePhysTwoPoint 4 β ![x, (p : ℤ), (q : ℤ), 0] ≤
          freePhysTwoPoint 4 β ![x', (p : ℤ), 0, 0] := by
    intro x p hx _ q hq
    interval_cases q
    · exact ⟨x, by omega, le_rfl, by simp⟩
    · exact ⟨x - 1, by omega, by omega, by
        simpa using freePhysTwoPoint4_anti2 hβ x p 0 (by omega)⟩
  have s1 : ∀ x : ℤ, 1 ≤ x → ∀ p : ℕ, p ≤ 1 →
      ∃ x' : ℤ, x - 1 ≤ x' ∧ x' ≤ x ∧
        freePhysTwoPoint 4 β ![x, (p : ℤ), 0, 0] ≤ freePhysTwoPoint 4 β ![x', 0, 0, 0] := by
    intro x hx p hp
    interval_cases p
    · exact ⟨x, by omega, le_rfl, by simp⟩
    · exact ⟨x - 1, by omega, by omega, by
        simpa using freePhysTwoPoint4_anti1 hβ x 0 0 (by omega)⟩
  obtain ⟨x3, hx3a, hx3b, h3⟩ := s3 a (b % 2) (c % 2) (by omega) (by omega) (by omega)
    (e % 2) (by omega)
  obtain ⟨x2, hx2a, hx2b, h2⟩ := s2 x3 (b % 2) (by omega) (by omega) (c % 2) (by omega)
  obtain ⟨x1, hx1a, hx1b, h1'⟩ := s1 x2 (by omega) (b % 2) (by omega)
  exact ⟨x1, by omega, by omega, h1.trans (h3.trans (h2.trans h1'))⟩

end Reflections4

/-! ## C. Pointwise axis decay at `β_c(4)` -/

section AxisDecay4

/-- Shorthand for the critical four-dimensional two-point function. -/
local notation "G4" => freePhysTwoPoint 4 (Ising.betaC 4)

/-- The lattice points `(2α, 2β, 2γ, 2δ + r)` used in the box average. -/
def avgPoint4 (r : ℕ) (p : ℕ × ℕ × ℕ × ℕ) : Site 4 :=
  ![2 * (p.1 : ℤ), 2 * (p.2.1 : ℤ), 2 * (p.2.2.1 : ℤ), 2 * (p.2.2.2 : ℤ) + r]

lemma avgPoint4_injective (r : ℕ) : Function.Injective (avgPoint4 r) := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [avgPoint4] at h0 h1 h2 h3
  obtain ⟨p1, p2, p3, p4⟩ := p
  obtain ⟨q1, q2, q3, q4⟩ := q
  simp only at h0 h1 h2 h3
  ext <;> simp <;> omega

/-- **Pointwise axis infrared bound at `β_c(4)` (unconditional):**
`G(n e₀) ≤ C / n²` for every `n ≥ 1`. -/
theorem ising4d_critical_axis_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → G4 ![(N : ℤ), 0, 0, 0] ≤ C / (N : ℝ) ^ 2 := by
  obtain ⟨C, hC, hball⟩ := ising4d_critical_ball_le
  have hβ : 0 ≤ Ising.betaC 4 := betaC_four_pos.le
  refine ⟨36864 * C, by positivity, fun N hN => ?_⟩
  set g := G4 ![(N : ℤ), 0, 0, 0] with hg
  set K := N / 8
  set r := N % 2
  set T : Finset (ℕ × ℕ × ℕ × ℕ) :=
    Finset.range (K + 1) ×ˢ Finset.range (K + 1) ×ˢ Finset.range (K + 1) ×ˢ
      Finset.range (K + 1)
  have hle : ∀ p ∈ T, g ≤ G4 (avgPoint4 r p) := by
    intro p hp
    simp only [T, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
    have hor := freePhysTwoPoint4_axis_le_orthant hβ (2 * (p.1 : ℤ)) (2 * (p.2.1 : ℤ))
      (2 * (p.2.2.1 : ℤ)) (2 * (p.2.2.2 : ℤ) + r) (by positivity) (by positivity)
      (by positivity) (by positivity)
    have hj : ((N : ℤ)) = (2 * (p.1 : ℤ) + 2 * (p.2.1 : ℤ) + 2 * (p.2.2.1 : ℤ) +
        (2 * (p.2.2.2 : ℤ) + r)) +
        2 * (((N - (2 * p.1 + 2 * p.2.1 + 2 * p.2.2.1 + 2 * p.2.2.2 + r)) / 2 : ℕ) : ℤ) := by
      have hr : r = N % 2 := rfl
      have hK : K = N / 8 := rfl
      omega
    have hpar := freePhysTwoPoint4_axis_le_of_parity hβ
      (2 * (p.1 : ℤ) + 2 * (p.2.1 : ℤ) + 2 * (p.2.2.1 : ℤ) + (2 * (p.2.2.2 : ℤ) + r))
      (by positivity) ((N - (2 * p.1 + 2 * p.2.1 + 2 * p.2.2.1 + 2 * p.2.2.2 + r)) / 2)
    rw [← hj] at hpar
    exact hpar.trans hor
  have hsub : T.image (avgPoint4 r) ⊆ boxFinset 4 N := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    simp only [T, Finset.mem_product, Finset.mem_range] at hp
    rw [mem_boxFinset]
    intro i
    have hr : r ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
    have hK : K = N / 8 := rfl
    fin_cases i <;> simp [avgPoint4] <;> omega
  have hnonneg : ∀ z, 0 ≤ G4 z := fun z => freePhysTwoPoint_nonneg hβ z
  have hsum : ((K + 1 : ℕ) : ℝ) ^ 4 * g ≤ C * ((2 * N + 1 : ℝ) ^ 2) := by
    have hcard : T.card = (K + 1) ^ 4 := by
      simp only [T, Finset.card_product, Finset.card_range]; ring
    calc ((K + 1 : ℕ) : ℝ) ^ 4 * g = ∑ _p ∈ T, g := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ p ∈ T, G4 (avgPoint4 r p) := Finset.sum_le_sum hle
      _ = ∑ z ∈ T.image (avgPoint4 r), G4 z :=
          (Finset.sum_image fun p _ q _ h => avgPoint4_injective r h).symm
      _ ≤ ∑ z ∈ boxFinset 4 N, G4 z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hnonneg z
      _ ≤ C * ((2 * N + 1 : ℝ) ^ 2) := hball N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hK8 : (N : ℝ) ≤ 8 * ((K + 1 : ℕ) : ℝ) := by
    have : N ≤ 8 * (K + 1) := by have hK : K = N / 8 := rfl; omega
    exact_mod_cast this
  have hg0 : 0 ≤ g := hnonneg _
  have hquart : (N : ℝ) ^ 4 ≤ 4096 * ((K + 1 : ℕ) : ℝ) ^ 4 := by
    have h := pow_le_pow_left₀ hNpos.le hK8 4
    nlinarith [h]
  have h4 : (N : ℝ) ^ 4 * g ≤ 36864 * C * (N : ℝ) ^ 2 := by
    have h21 : (2 * (N : ℝ) + 1) ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by nlinarith
    calc (N : ℝ) ^ 4 * g ≤ 4096 * ((K + 1 : ℕ) : ℝ) ^ 4 * g :=
          mul_le_mul_of_nonneg_right hquart hg0
      _ ≤ 4096 * (C * ((2 * N + 1 : ℝ) ^ 2)) := by nlinarith [hsum]
      _ ≤ 4096 * (C * (9 * (N : ℝ) ^ 2)) := by gcongr
      _ = 36864 * C * (N : ℝ) ^ 2 := by ring
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hN2]
  have : (N : ℝ) ^ 2 * (g * (N : ℝ) ^ 2) ≤ (N : ℝ) ^ 2 * (36864 * C) := by nlinarith [h4]
  exact le_of_mul_le_mul_left this hN2

/-- Integer form of `ising4d_critical_axis_le`. -/
lemma ising4d_critical_axis_le_int :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℤ, 1 ≤ a → G4 ![a, 0, 0, 0] ≤ C / (a : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := ising4d_critical_axis_le
  refine ⟨C, hC, fun a ha => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = n := ⟨a.toNat, by omega⟩
  have := h n (by exact_mod_cast ha)
  simpa using this

end AxisDecay4

/-! ## D. Pointwise spatial decay at `β_c(4)` -/

section SpatialDecay4

/-- Shorthand for the critical four-dimensional two-point function. -/
local notation "G4" => freePhysTwoPoint 4 (Ising.betaC 4)

/-- **Pointwise spatial infrared bound at `β_c(4)` (unconditional):** `G(x) ≤ C / r²` for
every site `x` on the `ℓ∞`-shell of radius `r ≥ 1`. -/
theorem ising4d_critical_shell_pointwise_le :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r → ∀ x ∈ boxShell 4 r, G4 x ≤ C / (r : ℝ) ^ 2 := by
  obtain ⟨C0, hC0, hax⟩ := ising4d_critical_axis_le_int
  have hβ : 0 ≤ Ising.betaC 4 := betaC_four_pos.le
  refine ⟨16 * C0 + 9, by positivity, fun r hr x hx => ?_⟩
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hr2pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hr0 : r ≠ 0 := by omega
  unfold boxShell at hx
  rw [ite_eq_right hr0, Finset.mem_sdiff, mem_boxFinset, mem_boxFinset] at hx
  obtain ⟨hin, hout⟩ := hx
  have hall : ∀ i, (x i).natAbs ≤ r := hin
  have hex : ∃ i, r ≤ (x i).natAbs := by
    by_contra hcon
    push Not at hcon
    exact hout fun i => by have := hcon i; omega
  have hkey : ∃ b c e : ℕ, G4 x = G4 ![(r : ℤ), (b : ℤ), (c : ℤ), (e : ℤ)] := by
    have hx4 : x = ![x 0, x 1, x 2, x 3] := by funext j; fin_cases j <;> rfl
    have habs := freePhysTwoPoint4_abs hβ (x 0) (x 1) (x 2) (x 3)
    obtain ⟨i, hi⟩ := hex
    have hri : (x i).natAbs = r := le_antisymm (hall i) hi
    have hab : ∀ z : ℤ, |z| = ((z.natAbs : ℕ) : ℤ) := fun z => Int.abs_eq_natAbs z
    fin_cases i
    · have hri' : (x 0).natAbs = r := hri
      refine ⟨(x 1).natAbs, (x 2).natAbs, (x 3).natAbs, ?_⟩
      conv_lhs => rw [hx4]
      rw [habs, hab, hab, hab, hab, hri']
    · have hri' : (x 1).natAbs = r := hri
      refine ⟨(x 0).natAbs, (x 2).natAbs, (x 3).natAbs, ?_⟩
      conv_lhs => rw [hx4]
      rw [habs, ← freePhysTwoPoint4_swap01 hβ, hab, hab, hab, hab, hri']
    · have hri' : (x 2).natAbs = r := hri
      refine ⟨(x 1).natAbs, (x 0).natAbs, (x 3).natAbs, ?_⟩
      conv_lhs => rw [hx4]
      rw [habs, ← freePhysTwoPoint4_swap02 hβ, hab, hab, hab, hab, hri']
    · have hri' : (x 3).natAbs = r := hri
      refine ⟨(x 1).natAbs, (x 2).natAbs, (x 0).natAbs, ?_⟩
      conv_lhs => rw [hx4]
      rw [habs, ← freePhysTwoPoint4_swap03 hβ, hab, hab, hab, hab, hri']
  obtain ⟨b, c, e, hbce⟩ := hkey
  rw [hbce]
  by_cases hr3 : r ≤ 3
  · have hle1 := freePhysTwoPoint_le_one hβ ![(r : ℤ), (b : ℤ), (c : ℤ), (e : ℤ)]
    have hr3' : (r : ℝ) ≤ 3 := by exact_mod_cast hr3
    rw [le_div_iff₀ hr2pos]
    nlinarith
  · obtain ⟨a', ha'1, ha'2, hle⟩ := freePhysTwoPoint4_le_axis hβ (r : ℤ) b c e (by omega)
    have ha'pos : 1 ≤ a' := by omega
    have ha'R : (0 : ℝ) < a' := by exact_mod_cast (show (0 : ℤ) < a' by omega)
    have h4 : (r : ℝ) ≤ 4 * a' := by
      have : (r : ℤ) ≤ 4 * a' := by omega
      exact_mod_cast this
    refine hle.trans ((hax a' ha'pos).trans ?_)
    have ha'2pos : (0 : ℝ) < (a' : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ ha'2pos hr2pos]
    have hsq : (r : ℝ) ^ 2 ≤ 16 * (a' : ℝ) ^ 2 := by nlinarith
    nlinarith

/-- **Mean-field pointwise upper law at `β_c(4)` (unconditional):** `ShellUpperPowerLaw` holds
with `η = 0`, i.e. `G(x) ≤ C / |x|_∞²`. -/
theorem ising4d_shellUpperPowerLaw_zero : ShellUpperPowerLaw 4 (Ising.betaC 4) 0 := by
  obtain ⟨C, hC, h⟩ := ising4d_critical_shell_pointwise_le
  refine ⟨C, hC, fun r hr x hx => ?_⟩
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have he : (r : ℝ) ^ (-(((4 : ℕ) : ℝ) - 2 + 0)) = ((r : ℝ) ^ 2)⁻¹ := by
    rw [show -(((4 : ℕ) : ℝ) - 2 + 0) = -(2 : ℝ) by push_cast; ring, Real.rpow_neg hrpos.le]
    norm_cast
  rw [he, ← div_eq_mul_inv]
  exact h r hr x hx

/-- The sup norm `‖y‖_∞` of a site, as a natural number. -/
lemma mem_boxShell_supNorm {d : ℕ} (y : Site d) :
    y ∈ boxShell d (Finset.univ.sup fun i => (y i).natAbs) := by
  set r := Finset.univ.sup fun i => (y i).natAbs
  have hle : ∀ i, (y i).natAbs ≤ r := fun i =>
    Finset.le_sup (f := fun i => (y i).natAbs) (Finset.mem_univ i)
  unfold boxShell
  by_cases hr : r = 0
  · simp only [hr, ↓reduceIte, Finset.mem_singleton]
    funext i
    have := hle i
    change y i = 0
    omega
  · simp only [hr, ↓reduceIte]
    rw [Finset.mem_sdiff, mem_boxFinset, mem_boxFinset]
    refine ⟨hle, fun hbox => ?_⟩
    have hsup : r ≤ r - 1 := Finset.sup_le fun i _ => hbox i
    omega

lemma supNorm_pos_of_ne {d : ℕ} {y : Site d} (hy : y ≠ Percolation.origin d) :
    1 ≤ Finset.univ.sup fun i => (y i).natAbs := by
  by_contra h
  push Not at h
  apply hy
  funext i
  have := Finset.le_sup (f := fun i => (y i).natAbs) (Finset.mem_univ i)
  change y i = 0
  omega

/-- **Pointwise infrared bound at `β_c(4)` on all of `ℤ⁴` (unconditional):**
`G(y) ≤ C / ‖y‖_∞²` for every `y ≠ 0`. -/
theorem ising4d_critical_pointwise_le :
    ∃ C : ℝ, 0 < C ∧ ∀ y : Site 4, y ≠ Percolation.origin 4 →
      G4 y ≤ C / ((Finset.univ.sup fun i => (y i).natAbs : ℕ) : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := ising4d_critical_shell_pointwise_le
  exact ⟨C, hC, fun y hy => h _ (supNorm_pos_of_ne hy) y (mem_boxShell_supNorm y)⟩

/-- **Finite-volume pointwise infrared bound at `β_c(4)` (unconditional):** for every finite
`S ⊆ ℤ⁴` and `u ≠ x` in `S`, `⟨σ_x σ_u⟩_{S, β_c(4)} ≤ C / ‖u - x‖_∞²`, with `C` independent
of `S`. -/
theorem ising4d_critical_box_pointwise_ir :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Site 4)) (x u : {v // v ∈ S}), u ≠ x →
      twoPt (graphS 4 S) (Ising.betaC 4) (unitEdgeCoupling (graphS 4 S)) x u ≤
        C / ((Finset.univ.sup fun i => (u.1 i - x.1 i).natAbs : ℕ) : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := ising4d_critical_pointwise_le
  refine ⟨C, hC, fun S x u hux => ?_⟩
  rw [twoPt_graphS_unitEdge_eq_freeCorr]
  have hne : u.1 - x.1 ≠ Percolation.origin 4 := by
    intro h0
    apply hux
    apply Subtype.ext
    funext i
    have := congrFun h0 i
    change u.1 i - x.1 i = 0 at this
    omega
  exact (freeCorr_le_freePhysTwoPoint_sub betaC_four_pos.le S x u).trans (h _ hne)

/-- **The pointwise infrared hypothesis on the boxes `B_{2R}`, discharged (unconditional).**
This is the hypothesis `hIR` of the ADC diagonal obstruction, with `supDist x u` written out
as `Finset.univ.sup fun i => (u i - x i).natAbs`. -/
theorem ising4d_critical_box_pointwise_ir_eventually :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ R : ℕ in atTop, ∀ x u : {v // v ∈ boxFinset 4 (2 * R)}, u ≠ x →
        twoPt (graphS 4 (boxFinset 4 (2 * R))) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 (2 * R)))) x u ≤
          C / ((Finset.univ.sup fun i => (u.1 i - x.1 i).natAbs : ℕ) : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := ising4d_critical_box_pointwise_ir
  exact ⟨C, hC.le, Eventually.of_forall fun R x u hux => h _ x u hux⟩

/-- **`η ≥ 0` in `d = 4` (unconditional):** a pointwise shell lower power law
`c r^{-(2 + η)} ≤ G_{β_c(4)}` on every shell forces `η ≥ 0`. -/
theorem ising4d_eta_nonneg_of_shellLowerPowerLaw {η : ℝ}
    (h : ShellLowerPowerLaw 4 (Ising.betaC 4) η) : 0 ≤ η := by
  obtain ⟨c, hc, hlow⟩ := h
  obtain ⟨C, hC, hup⟩ := ising4d_critical_shell_pointwise_le
  have hbd : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (-η) ≤ C / c := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hmem : ![(n : ℤ), 0, 0, 0] ∈ boxShell 4 n := by
      have hn0 : n ≠ 0 := by omega
      unfold boxShell
      rw [ite_eq_right hn0, Finset.mem_sdiff, mem_boxFinset, mem_boxFinset]
      refine ⟨fun i => ?_, fun hbox => ?_⟩
      · fin_cases i <;> simp
      · have := hbox 0
        simp at this
        omega
    have h1 := (hlow n hn _ hmem).trans (hup n hn _ hmem)
    have hsplit : (n : ℝ) ^ (-(((4 : ℕ) : ℝ) - 2 + η)) = (n : ℝ) ^ (-η) / (n : ℝ) ^ 2 := by
      rw [show -(((4 : ℕ) : ℝ) - 2 + η) = -η + -((2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add hnpos, Real.rpow_neg hnpos.le ((2 : ℕ) : ℝ), Real.rpow_natCast,
        div_eq_mul_inv]
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [hsplit, mul_div_assoc', div_le_div_iff_of_pos_right hn2] at h1
    rw [le_div_iff₀ hc]
    linarith
  have := nonpos_of_rpow_bounded hbd
  linarith

end SpatialDecay4

end Triviality
end Ising
end StatMech
