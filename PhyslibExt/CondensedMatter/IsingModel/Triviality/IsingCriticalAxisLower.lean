/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.CriticalBlockScaling
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingMMSMonotonicity

/-!
# Critical Two-Point Lower Bound Along an Axis

The Simon–Lieb / Duminil-Copin–Tassion critical mass bound `φ_{β_c}(B_r) ≥ 1` controls the sum
of finite-box correlations over the shell `‖x‖_∞ = r` (`critical_ising_shell_sum_ge`). The
Messager–Miracle-Solé shell ordering (`freePhysTwoPoint_shell`) says every term of that sum is at
most the two-point function on an axis. Together they give a pointwise power-law lower bound on
the axis at criticality, in every dimension `d ≥ 2`:

  `⟨σ_0 σ_{n e_i}⟩_{β_c(d)} ≥ c_d / n^(d-1)`.

## Main results (all unconditional)

* `boxShell_card_le`: `#{‖x‖_∞ = r} ≤ 2 d (2 r + 1)^(d - 1)`.
* `freePhysTwoPoint_le_axis_of_mem_boxShell`: `G_β(x) ≤ G_β(r e_i)` on the shell `‖x‖_∞ = r`.
* `critical_ising_axis_ge`: `1 / (4 d² tanh β_c (2 r + 1)^(d - 1)) ≤ G_{β_c}(r e_i)` for all `r`.
* `critical_ising_axis_ge_pow`: `c_d / n^(d - 1) ≤ G_{β_c}(n e_i)` for `n ≥ 1`, with the explicit
  constant `c_d = 1 / (4 d² tanh β_c 3^(d - 1)) > 0` (`criticalAxisConst_pos`).
* `critical_ising_axis_lower_exists`: `∃ c > 0, ∀ n ≥ 1, ∀ i, c / n^(d - 1) ≤ G_{β_c}(n e_i)`, also
  stated at `IsingFK.betaC (magnetization d)` (`critical_ising_axis_lower_exists_isingFK`).

## References

- B. Simon, *Correlation inequalities and the decay of correlations in ferromagnets*,
  Comm. Math. Phys. 77 (1980), 111–126.
- A. Messager and S. Miracle-Solé, *Correlation functions and boundary conditions in the Ising
  ferromagnet*, J. Stat. Phys. 17 (1977), 245–262.
- M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), §5.4.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared

section CriticalAxisLower

/-- Mean-value bound `a^(k+1) - b^(k+1) ≤ (k + 1) (a - b) a^k` for `0 ≤ b ≤ a`. -/
theorem pow_succ_sub_pow_succ_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (k : ℕ) :
    a ^ (k + 1) - b ^ (k + 1) ≤ ((k : ℝ) + 1) * (a - b) * a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha : 0 ≤ a := hb.trans hab
    have hbk : b ^ (k + 1) ≤ a ^ (k + 1) := pow_le_pow_left₀ hb hab _
    have hsplit : a ^ (k + 1 + 1) - b ^ (k + 1 + 1) =
        a * (a ^ (k + 1) - b ^ (k + 1)) + (a - b) * b ^ (k + 1) := by ring
    rw [hsplit]
    have h1 : a * (a ^ (k + 1) - b ^ (k + 1)) ≤ a * (((k : ℝ) + 1) * (a - b) * a ^ k) :=
      mul_le_mul_of_nonneg_left ih ha
    have h2 : (a - b) * b ^ (k + 1) ≤ (a - b) * a ^ (k + 1) :=
      mul_le_mul_of_nonneg_left hbk (by linarith)
    have h3 : a * (((k : ℝ) + 1) * (a - b) * a ^ k) + (a - b) * a ^ (k + 1) =
        (((k + 1 : ℕ) : ℝ) + 1) * (a - b) * a ^ (k + 1) := by push_cast; ring
    linarith

/-- The shell `‖x‖_∞ = r` has at most `2 d (2 r + 1)^(d - 1)` sites (`d ≥ 1`). -/
theorem boxShell_card_le {d : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    ((boxShell d r).card : ℝ) ≤ 2 * d * (2 * (r : ℝ) + 1) ^ (d - 1) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold boxShell
  split_ifs with hr
  · subst hr
    simp only [card_singleton, Nat.cast_one, CharP.cast_eq_zero, mul_zero, zero_add, one_pow,
      mul_one]
    linarith
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have hsub : boxFinset (k + 1) (s + 1 - 1) ⊆ boxFinset (k + 1) (s + 1) :=
      boxFinset_mono (by omega)
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), boxFinset_card,
      boxFinset_card]
    have hss : s + 1 - 1 = s := by omega
    rw [hss]
    push_cast
    have key := pow_succ_sub_pow_succ_le (a := 2 * ((s : ℝ) + 1) + 1) (b := 2 * (s : ℝ) + 1)
      (by positivity) (by linarith) k
    have hab : 2 * ((s : ℝ) + 1) + 1 - (2 * (s : ℝ) + 1) = 2 := by ring
    rw [hab] at key
    linarith [key]

/-- A site of the shell `‖x‖_∞ = r` has every coordinate of absolute value at most `r`, and one
coordinate of absolute value exactly `r`. -/
theorem abs_coord_of_mem_boxShell {d r : ℕ} (hd : 1 ≤ d) {x : Site d} (hx : x ∈ boxShell d r) :
    (∀ k, |x k| ≤ (r : ℤ)) ∧ ∃ i, |x i| = (r : ℤ) := by
  unfold boxShell at hx
  split_ifs at hx with hr
  · subst hr
    rw [mem_singleton] at hx
    subst hx
    refine ⟨fun k => by simp [Percolation.origin], ⟨⟨0, hd⟩, by simp [Percolation.origin]⟩⟩
  · rw [mem_sdiff, mem_boxFinset, mem_boxFinset] at hx
    obtain ⟨hin, hout⟩ := hx
    refine ⟨fun k => ?_, ?_⟩
    · rw [Int.abs_eq_natAbs]; exact_mod_cast hin k
    · by_contra hne
      push Not at hne
      apply hout
      intro k
      have h1 := hin k
      have h2 := hne k
      rw [Int.abs_eq_natAbs] at h2
      have h3 : (x k).natAbs ≠ r := fun h => h2 (by rw [h])
      omega

/-- **Shell maximum on the axis.** For `β ≥ 0` and `x` on the shell `‖x‖_∞ = r`,
`G_β(x) ≤ G_β(r e_{i₀})`. -/
theorem freePhysTwoPoint_le_axis_of_mem_boxShell {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (r : ℕ)
    {x : Site d} (hx : x ∈ boxShell d r) (i₀ : Fin d) :
    freePhysTwoPoint d β x ≤ freePhysTwoPoint d β (Pi.single i₀ (r : ℤ)) := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact i₀.elim0
  obtain ⟨hle, i, hi⟩ := abs_coord_of_mem_boxShell hd hx
  exact (freePhysTwoPoint_shell hβ r x hle i hi i₀).2

/-- `0 < β_c(d)` for `d ≥ 2`. -/
theorem ising_betaC_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Ising.betaC d := by
  rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le hd, isingFK_betaC_eq_tildeBetaCIsing hd]
  exact tildeBetaCIsing_pos hd

/-- `0 < tanh β_c(d)` for `d ≥ 2`. -/
theorem tanh_ising_betaC_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Real.tanh (Ising.betaC d) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr (ising_betaC_pos hd)) (Real.cosh_pos _)

/-- The finite-box correlation from the origin is dominated by the infinite-volume one. -/
theorem corrOriginInner_boxFinset_le_freePhysTwoPoint {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (r : ℕ)
    (x : Site d) : corrOriginInner d β (boxFinset d r) x ≤ freePhysTwoPoint d β x := by
  classical
  unfold corrOriginInner
  rw [dite_eq_left (origin_mem_boxFinset d r)]
  split_ifs with hx
  · have hle := freeCorr_le_freePhysTwoPoint_sub hβ (boxFinset d r)
      ⟨Percolation.origin d, origin_mem_boxFinset d r⟩ ⟨x, hx⟩
    have hsub : x - Percolation.origin d = x := by
      funext i; change x i - 0 = x i; ring
    simpa [hsub] using hle
  · exact freePhysTwoPoint_nonneg hβ x

/-- **Critical axis lower bound, explicit form (`d ≥ 2`, every `r`):**
`1 / (4 d² tanh β_c(d) (2 r + 1)^(d - 1)) ≤ ⟨σ_0 σ_{r e_{i₀}}⟩_{β_c(d)}`. -/
theorem critical_ising_axis_ge {d : ℕ} (hd : 2 ≤ d) (r : ℕ) (i₀ : Fin d) :
    1 / (4 * (d : ℝ) ^ 2 * Real.tanh (Ising.betaC d) * (2 * (r : ℝ) + 1) ^ (d - 1)) ≤
      freePhysTwoPoint d (Ising.betaC d) (Pi.single i₀ (r : ℤ)) := by
  set β := Ising.betaC d with hβdef
  set G := freePhysTwoPoint d β (Pi.single i₀ (r : ℤ)) with hG
  have hβ : 0 ≤ β := (ising_betaC_pos hd).le
  have ht : 0 < Real.tanh β := tanh_ising_betaC_pos hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hshell := critical_ising_shell_sum_ge hd r
  have hsum : ∑ x ∈ boxShell d r, corrOriginInner d β (boxFinset d r) x ≤
      ((boxShell d r).card : ℝ) * G := by
    calc ∑ x ∈ boxShell d r, corrOriginInner d β (boxFinset d r) x
        ≤ ∑ _x ∈ boxShell d r, G := Finset.sum_le_sum fun x hx =>
          (corrOriginInner_boxFinset_le_freePhysTwoPoint hβ r x).trans
            (freePhysTwoPoint_le_axis_of_mem_boxShell hβ r hx i₀)
      _ = ((boxShell d r).card : ℝ) * G := by rw [sum_const, nsmul_eq_mul]
  have hG0 : 0 ≤ G := freePhysTwoPoint_nonneg hβ _
  have hcard := boxShell_card_le (by omega : 1 ≤ d) r
  have hP : 0 < (2 * (r : ℝ) + 1) ^ (d - 1) := by positivity
  -- `1 / (2 d t) ≤ card * G ≤ 2 d P G`
  have h1 : 1 / (2 * d * Real.tanh β) ≤ 2 * d * (2 * (r : ℝ) + 1) ^ (d - 1) * G :=
    hshell.trans (hsum.trans (mul_le_mul_of_nonneg_right hcard hG0))
  have hden : 0 < 4 * (d : ℝ) ^ 2 * Real.tanh β * (2 * (r : ℝ) + 1) ^ (d - 1) := by positivity
  rw [div_le_iff₀ hden]
  rw [div_le_iff₀ (by positivity)] at h1
  nlinarith [h1]

/-- The explicit constant `c_d = 1 / (4 d² tanh β_c(d) 3^(d - 1))` of the axis lower bound. -/
noncomputable def criticalAxisConst (d : ℕ) : ℝ :=
  1 / (4 * (d : ℝ) ^ 2 * Real.tanh (Ising.betaC d) * 3 ^ (d - 1))

theorem criticalAxisConst_pos {d : ℕ} (hd : 2 ≤ d) : 0 < criticalAxisConst d := by
  have ht := tanh_ising_betaC_pos hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold criticalAxisConst
  positivity

/-- **Critical axis lower bound, power form (`d ≥ 2`, `n ≥ 1`):**
`c_d / n^(d - 1) ≤ ⟨σ_0 σ_{n e_{i₀}}⟩_{β_c(d)}` (ADC §5.4). -/
theorem critical_ising_axis_ge_pow {d : ℕ} (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) (i₀ : Fin d) :
    criticalAxisConst d / (n : ℝ) ^ (d - 1) ≤
      freePhysTwoPoint d (Ising.betaC d) (Pi.single i₀ (n : ℤ)) := by
  refine le_trans ?_ (critical_ising_axis_ge hd n i₀)
  have ht := tanh_ising_betaC_pos hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : (2 * (n : ℝ) + 1) ^ (d - 1) ≤ (3 : ℝ) ^ (d - 1) * (n : ℝ) ^ (d - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  unfold criticalAxisConst
  rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
  have hK : 0 ≤ 4 * (d : ℝ) ^ 2 * Real.tanh (Ising.betaC d) := by positivity
  calc 4 * (d : ℝ) ^ 2 * Real.tanh (Ising.betaC d) * (2 * (n : ℝ) + 1) ^ (d - 1)
      ≤ 4 * (d : ℝ) ^ 2 * Real.tanh (Ising.betaC d) * ((3 : ℝ) ^ (d - 1) * (n : ℝ) ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left hle hK
    _ = 4 * (d : ℝ) ^ 2 * Real.tanh (Ising.betaC d) * 3 ^ (d - 1) * (n : ℝ) ^ (d - 1) := by ring

/-- **ADC §5.4 critical axis lower bound, existential form:** for `d ≥ 2` there is `c > 0` with
`c / n^(d - 1) ≤ ⟨σ_0 σ_{n e_i}⟩_{β_c(d)}` for every `n ≥ 1` and every axis `i`. -/
theorem critical_ising_axis_lower_exists {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ i : Fin d,
      c / (n : ℝ) ^ (d - 1) ≤ freePhysTwoPoint d (Ising.betaC d) (Pi.single i (n : ℤ)) :=
  ⟨criticalAxisConst d, criticalAxisConst_pos hd, fun _ hn i => critical_ising_axis_ge_pow hd hn i⟩

/-- The same statement at `IsingFK.betaC (magnetization d)`, the inverse temperature in
`phiIsing_ge_one_at_isingFK_betaC`. -/
theorem critical_ising_axis_lower_exists_isingFK {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ i : Fin d,
      c / (n : ℝ) ^ (d - 1) ≤
        freePhysTwoPoint d (IsingFK.betaC (magnetization d)) (Pi.single i (n : ℤ)) := by
  rw [← IsingFK.ising_betaC_eq_sup_betaC_of_two_le hd]
  exact critical_ising_axis_lower_exists hd

/-- **Every site of the shell `‖x‖_∞ = n` is dominated by the axis**, so the axis bound is the
largest of the shell values: `max_{‖x‖_∞ = n} G_{β_c}(x) = G_{β_c}(n e_i) ≥ c_d / n^(d - 1)`. -/
theorem critical_ising_shell_max_ge {d : ℕ} (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) (i₀ : Fin d) :
    (∀ x ∈ boxShell d n, freePhysTwoPoint d (Ising.betaC d) x ≤
        freePhysTwoPoint d (Ising.betaC d) (Pi.single i₀ (n : ℤ))) ∧
      criticalAxisConst d / (n : ℝ) ^ (d - 1) ≤
        freePhysTwoPoint d (Ising.betaC d) (Pi.single i₀ (n : ℤ)) :=
  ⟨fun _ hx => freePhysTwoPoint_le_axis_of_mem_boxShell (ising_betaC_pos hd).le n hx i₀,
    critical_ising_axis_ge_pow hd hn i₀⟩

end CriticalAxisLower

end Triviality
end Ising
end StatMech
