/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Schaefer's maximum sustainable yield and Gordon's bionomic equilibrium

Schaefer (1954) models a fished stock by `dP/dt = f(P) - k₂ F P` with natural increase
`f(P) = k₁ P (L - P)`, attaining its unique maximum `k₁ L² / 4` at `P = L / 2`. Gordon (1954)
showed that under open access fishing effort expands until total revenue equals total cost,
yielding a unique positive bionomic equilibrium iff `c / (π q) < K`.

## Main results

* `naturalIncrease_le`: `naturalIncrease k₁ L P ≤ k₁ * L ^ 2 / 4`, with equality iff `P = L / 2`.
* `bionomicEquilibrium_iff`: existence iff `c / (π * q) < K`, and uniqueness of `(P∞, E∞)`.

Sources: M. B. Schaefer, "Some aspects of the dynamics of populations important to the
management of the commercial marine fisheries", Bull. Inter-Am. Trop. Tuna Comm. 1 (1954)
25–56; H. S. Gordon, "The economic theory of a common-property resource: the fishery", J. Polit.
Econ. 62 (1954) 124–142, doi:10.1086/257497.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.SchaeferGordonWanted

/-- **Natural increase.** Schaefer's natural increase `f(P) = k₁ P (L - P)`. -/
def naturalIncrease (k₁ L P : ℝ) : ℝ := k₁ * P * (L - P)

/-- **Schaefer's maximum equilibrium catch.** Let `k₁ > 0` and `L > 0`. For every stock level `P`,
the equilibrium catch `f(P) = k₁ P (L - P)` satisfies `f(P) ≤ k₁ L² / 4`, with equality if and only
if `P = L / 2`.

Source: Schaefer (1954). -/
public theorem naturalIncrease_le (k₁ L : ℝ) (hk₁ : 0 < k₁) (hL : 0 < L) (P : ℝ) :
    naturalIncrease k₁ L P ≤ k₁ * L ^ 2 / 4 ∧
      (naturalIncrease k₁ L P = k₁ * L ^ 2 / 4 ↔ P = L / 2) := by
  have _ := hL
  have hdiff : k₁ * L ^ 2 / 4 - naturalIncrease k₁ L P = k₁ * (P - L / 2) ^ 2 := by
    unfold naturalIncrease
    ring
  refine ⟨?_, ?_⟩
  · have hsq : 0 ≤ k₁ * (P - L / 2) ^ 2 := mul_nonneg hk₁.le (sq_nonneg _)
    linarith
  · constructor
    · intro heq
      have hzero : k₁ * (P - L / 2) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp hzero with hk0 | hsq0
      · exact absurd hk0 hk₁.ne'
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · rintro rfl
      unfold naturalIncrease
      ring

/-- **Bionomic equilibrium.** `(P, E)` is a bionomic equilibrium of the Gordon–Schaefer fishery with
intrinsic growth rate `r`, carrying capacity `K`, catchability `q`, price `π` and cost `c` per unit
effort: stock and effort are positive, the stock is at equilibrium, `r P (1 - P / K) = q E P`, and
the net revenue vanishes, `π q E P - c E = 0`. -/
def IsBionomicEquilibrium (r K q π c P E : ℝ) : Prop :=
  0 < P ∧ 0 < E ∧ r * P * (1 - P / K) = q * E * P ∧ π * q * E * P - c * E = 0

/-- **Gordon's bionomic equilibrium.** In the Gordon–Schaefer form of Gordon's (1954) model
(derived), let `r, K, q, π, c > 0`. A bionomic equilibrium exists if and only if `c / (π q) < K`; in
that case it is unique, with stock `P∞ = c / (π q)` and effort `E∞ = (r / q) (1 - c / (π q K))`.

Sources: Gordon (1954); Schaefer (1954). -/
public theorem bionomicEquilibrium_iff (r K q π c : ℝ) (hr : 0 < r) (hK : 0 < K)
    (hq : 0 < q) (hπ : 0 < π) (hc : 0 < c) :
    ((∃ P E, IsBionomicEquilibrium r K q π c P E) ↔ c / (π * q) < K) ∧
      ∀ P E, IsBionomicEquilibrium r K q π c P E →
        P = c / (π * q) ∧ E = r / q * (1 - c / (π * q * K)) := by
  have hπq : 0 < π * q := mul_pos hπ hq
  have huniq : ∀ P E, IsBionomicEquilibrium r K q π c P E →
      P = c / (π * q) ∧ E = r / q * (1 - c / (π * q * K)) := by
    rintro P E ⟨hP, hE, hstock, hrev⟩
    have hP_eq : P = c / (π * q) := by
      have hfac : E * (π * q * P - c) = 0 := by rw [← hrev]; ring
      have hπqP : π * q * P = c :=
        sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hE.ne')
      exact (eq_div_iff hπq.ne').mpr (by rw [mul_comm, hπqP])
    have hE_eq : E = r / q * (1 - c / (π * q * K)) := by
      have hfac : P * (r * (1 - P / K) - q * E) = 0 := by
        rw [← sub_eq_zero.mpr hstock]; ring
      have hqE : r * (1 - P / K) = q * E :=
        sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hP.ne')
      have hqE' : q * E = r * (1 - c / (π * q * K)) := by
        rw [← div_div, ← hP_eq]
        exact hqE.symm
      calc E = (q * E) / q := by rw [mul_div_cancel_left₀ E hq.ne']
        _ = r * (1 - c / (π * q * K)) / q := by rw [hqE']
        _ = r / q * (1 - c / (π * q * K)) := by ring
    exact ⟨hP_eq, hE_eq⟩
  refine ⟨⟨?_, ?_⟩, huniq⟩
  · rintro ⟨P, E, heq⟩
    obtain ⟨_, hE_eq⟩ := huniq P E heq
    have hE : 0 < E := heq.2.1
    rw [hE_eq] at hE
    have hpos : 0 < 1 - c / (π * q * K) :=
      (mul_pos_iff_of_pos_left (div_pos hr hq)).mp hE
    have hlt1 : c / (π * q) / K < 1 := by
      rw [div_div]
      linarith
    exact (div_lt_one hK).mp hlt1
  · intro hlt
    refine ⟨c / (π * q), r / q * (1 - c / (π * q * K)), ?_, ?_, ?_, ?_⟩
    · exact div_pos hc hπq
    · have hlt1 : c / (π * q * K) < 1 := by
        rw [← div_div]
        exact (div_lt_one hK).mpr hlt
      exact mul_pos (div_pos hr hq) (sub_pos.mpr hlt1)
    · rw [div_div]
      have hqr : q * (r / q) = r := mul_div_cancel₀ r hq.ne'
      calc r * (c / (π * q)) * (1 - c / (π * q * K))
          = (q * (r / q)) * (1 - c / (π * q * K)) * (c / (π * q)) := by rw [hqr]; ring
        _ = q * (r / q * (1 - c / (π * q * K))) * (c / (π * q)) := by ring
    · have hπqc : π * q * (c / (π * q)) = c := mul_div_cancel₀ c hπq.ne'
      calc π * q * (r / q * (1 - c / (π * q * K))) * (c / (π * q)) -
            c * (r / q * (1 - c / (π * q * K)))
          = (π * q * (c / (π * q)) - c) * (r / q * (1 - c / (π * q * K))) := by ring
        _ = 0 := by rw [hπqc, sub_self, zero_mul]

end WantedExt.Biology.Ecology.SchaeferGordonWanted
