/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D

/-!
# Upper bound for the true normal operator into `H¹_box` (rung 4f-U)

The upper-bound twin of the `(★op)` assembly (`ScatStarOpAssembly3D`), built from the same parts:

  `‖N u‖²_{H¹_box} = Σ_j ‖φ_j N u‖²_{H¹_j} ≤ K ‖u‖²_{L2F}`,

with `K` independent of the number of boxes. Per box,

  `φ_j N u = χ̃_j N_{p_j}(φ_j u) + tail_j + [φ_j, N] u + Freeze^N_j u + far_j`,

where the frozen part is `L² → H¹` bounded (W-A(b)), the tail is the single-box tail (#1708),
the commutator is 4b′, the freezing error is the named `NormalFreeze` (4f-D near part), and the
far part is 4f-B2, given summed. All real-number inputs: `v j = ‖φ_j N u‖_{H¹_j}`,
`U j = ‖φ_j u‖²`, `N j = ‖u‖²_{L²(nbrs j)}`, with bounded overlap `Σ U j ≤ Λ U`,
`Σ N j ≤ M U` (`M = N(τ)·Λ·Λ'` in the interface).
-/

@[expose] public section

open Finset

namespace MathlibExt.Analysis.Scattering.NormalUpperBound3D

open MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D

lemma sq_add5_le (a b c d e : ℝ) :
    (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (c - d),
    sq_nonneg (c - e), sq_nonneg (d - e)]

/-- **4f-U core.** Squared per-box inputs, constants independent of `j` and of `s`. -/
theorem normal_upper_core {ι : Type*} (s : Finset ι)
    {U Λ M C Cfar : ℝ} {Uj Nj vj fj tj cj nj rj : ι → ℝ}
    (hv0 : ∀ j ∈ s, 0 ≤ vj j)
    (hdec : ∀ j ∈ s, vj j ≤ fj j + tj j + cj j + nj j + rj j)
    (hfroz : ∀ j ∈ s, fj j ^ 2 ≤ C ^ 2 * Uj j)
    (htail : ∀ j ∈ s, tj j ^ 2 ≤ C ^ 2 * Uj j)
    (hcomm : ∀ j ∈ s, cj j ^ 2 ≤ C ^ 2 * Nj j)
    (hnorm : ∀ j ∈ s, nj j ^ 2 ≤ C ^ 2 * Nj j)
    (hfar : ∑ j ∈ s, rj j ^ 2 ≤ Cfar ^ 2 * U)
    (hovlU : ∑ j ∈ s, Uj j ≤ Λ * U)
    (hovl : ∑ j ∈ s, Nj j ≤ M * U) :
    ∑ j ∈ s, vj j ^ 2 ≤ 5 * (2 * C ^ 2 * (Λ + M) + Cfar ^ 2) * U := by
  have hbox : ∀ j ∈ s, vj j ^ 2 ≤
      5 * (2 * C ^ 2 * Uj j + 2 * C ^ 2 * Nj j + rj j ^ 2) := by
    intro j hj
    have h1 : vj j ^ 2 ≤ (fj j + tj j + cj j + nj j + rj j) ^ 2 :=
      pow_le_pow_left₀ (hv0 j hj) (hdec j hj) 2
    have h2 := sq_add5_le (fj j) (tj j) (cj j) (nj j) (rj j)
    nlinarith [hfroz j hj, htail j hj, hcomm j hj, hnorm j hj]
  calc ∑ j ∈ s, vj j ^ 2
      ≤ ∑ j ∈ s, 5 * (2 * C ^ 2 * Uj j + 2 * C ^ 2 * Nj j + rj j ^ 2) := sum_le_sum hbox
    _ = 5 * (2 * C ^ 2 * (∑ j ∈ s, Uj j) + 2 * C ^ 2 * (∑ j ∈ s, Nj j) +
          ∑ j ∈ s, rj j ^ 2) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 5 * (2 * C ^ 2 * (Λ * U) + 2 * C ^ 2 * (M * U) + Cfar ^ 2 * U) := by
        have hC : 0 ≤ 2 * C ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_left hovlU hC
        have := mul_le_mul_of_nonneg_left hovl hC
        nlinarith
    _ = _ := by ring

/-- **4f-U assembled** with the commutator `‖[φ_j, N]u‖ ≤ (C_c/R)√N_j` (4b′) and the named
`NormalFreeze` (4f-D) in their native shapes, for `R ≥ 1` and `x_j R ≤ 1`. The frozen part and the
single-box tail are `≤ C_f √U_j`. Then `‖N u‖²_{H¹_box} ≤ 5(2K²(Λ + M) + C_far²) ‖u‖²` with
`K = C_f + C_c + 2 C_n`, uniformly in the number of boxes. -/
theorem normal_upper_assembly {ι : Type*} (s : Finset ι)
    {U Λ M R Cf Cc Cn Cfar : ℝ} {x Uj Nj vj fj tj cj nj rj : ι → ℝ}
    (hCf : 0 ≤ Cf) (hCc : 0 ≤ Cc) (hCn : 0 ≤ Cn) (hR : 1 ≤ R)
    (hx0 : ∀ j ∈ s, 0 ≤ x j) (hxR : ∀ j ∈ s, x j * R ≤ 1)
    (hU0 : ∀ j ∈ s, 0 ≤ Uj j) (hN0 : ∀ j ∈ s, 0 ≤ Nj j)
    (hv0 : ∀ j ∈ s, 0 ≤ vj j) (hf0 : ∀ j ∈ s, 0 ≤ fj j) (ht0 : ∀ j ∈ s, 0 ≤ tj j)
    (hc0 : ∀ j ∈ s, 0 ≤ cj j) (hn0 : ∀ j ∈ s, 0 ≤ nj j)
    (hdec : ∀ j ∈ s, vj j ≤ fj j + tj j + cj j + nj j + rj j)
    (hfroz : ∀ j ∈ s, fj j ≤ Cf * Real.sqrt (Uj j))
    (htail : ∀ j ∈ s, tj j ≤ Cf * Real.sqrt (Uj j))
    (hcomm : ∀ j ∈ s, cj j ≤ Cc / R * Real.sqrt (Nj j))
    (hnormal : NormalFreeze s Cn R x Nj nj)
    (hfar : ∑ j ∈ s, rj j ^ 2 ≤ Cfar ^ 2 * U)
    (hovlU : ∑ j ∈ s, Uj j ≤ Λ * U)
    (hovl : ∑ j ∈ s, Nj j ≤ M * U) :
    ∑ j ∈ s, vj j ^ 2 ≤ 5 * (2 * (Cf + Cc + 2 * Cn) ^ 2 * (Λ + M) + Cfar ^ 2) * U := by
  set K := Cf + Cc + 2 * Cn
  have hK : 0 ≤ K := by positivity
  have hR0 : 0 < R := by linarith
  have sqb : ∀ {a c q : ℝ}, 0 ≤ a → 0 ≤ q → 0 ≤ c → c ≤ K → a ≤ c * Real.sqrt q →
      a ^ 2 ≤ K ^ 2 * q := by
    intro a c q ha hq hc hcK h
    have h1 : a ^ 2 ≤ (c * Real.sqrt q) ^ 2 := pow_le_pow_left₀ ha h 2
    rw [mul_pow, Real.sq_sqrt hq] at h1
    have : c ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hc hcK 2
    nlinarith
  refine normal_upper_core s (C := K) hv0 hdec ?_ ?_ ?_ ?_ hfar hovlU hovl
  · intro j hj; exact sqb (hf0 j hj) (hU0 j hj) hCf (by simp only [K]; linarith) (hfroz j hj)
  · intro j hj; exact sqb (ht0 j hj) (hU0 j hj) hCf (by simp only [K]; linarith) (htail j hj)
  · intro j hj
    have h1 : Cc / R ≤ Cc := div_le_self hCc hR
    exact sqb (hc0 j hj) (hN0 j hj) (div_nonneg hCc hR0.le) (by simp only [K]; linarith)
      (hcomm j hj)
  · intro j hj
    have h1 : Cn / R ≤ Cn := div_le_self hCn hR
    have h2 : Cn * x j * R ≤ Cn := by
      have := mul_le_mul_of_nonneg_left (hxR j hj) hCn; linarith [mul_assoc Cn (x j) R]
    have h3 : 0 ≤ Cn * x j * R := by have := hx0 j hj; positivity
    exact sqb (hn0 j hj) (hN0 j hj) (by positivity) (by simp only [K]; linarith) (hnormal j hj)

/-- **Control (far part).** Without the summed far bound, the upper bound fails: one box with
every near term zero and a far term of size `t` gives `‖N u‖²_{H¹_box} = t²` with `‖u‖ = 1`,
which beats any fixed constant. -/
theorem normal_upper_fails_without_far (K : ℝ) :
    ∃ (vj fj tj cj nj rj : ℝ), 0 ≤ vj ∧ vj ≤ fj + tj + cj + nj + rj ∧
      fj = 0 ∧ tj = 0 ∧ cj = 0 ∧ nj = 0 ∧ ¬ vj ^ 2 ≤ K * 1 := by
  refine ⟨|K| + 1, 0, 0, 0, 0, |K| + 1, by positivity, by simp, rfl, rfl, rfl, rfl, ?_⟩
  have := abs_nonneg K
  nlinarith [le_abs_self K]

end MathlibExt.Analysis.Scattering.NormalUpperBound3D
