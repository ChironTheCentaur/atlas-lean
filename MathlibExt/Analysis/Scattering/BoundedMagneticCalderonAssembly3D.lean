/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D

/-!
# Krupchyk–Uhlmann bounded magnetic Calderón in 3D: CGO assembly (rung M3, part 3)

Krupchyk–Uhlmann (arXiv:1206.4727, Comm. Math. Phys. 327 (2014)), Section 4, build complex
geometric optics solutions `u = e^{-x·ζ}(a + r)` of `L_{A,q} u = 0` from an amplitude `a` and the
solvability theorem. This file assembles them from rung M3 part 2 (`exists_kuWeak_sol`). This is
published mathematics; the file is a formalization.

## Main results

* `kuWeak_add`: `kuWeak` is additive in the solution pair `(u, G)`.
* `sum_sq_eq_zero`: `IsCRZeta ζ s ⇒ ∑ ζⱼ² = 0`.
* `exists_cgo_of_amp` (**assembly**): for any amplitude `b ∈ H¹(ℝ³)` whose conjugated residual
  `v ↦ kuWeak(b, ∇b, v̄)` is bounded by `N ‖v‖_{X^{1/2}_ζ}` on tests in `closedBall 0 R`, there is
  `r ∈ H¹(ℝ³)` with `‖r‖ ≤ s^{-1/2} C N`, `‖∇r‖ ≤ 4√s C N`, and `e^{-x·ζ}(b + r)` a weak solution
  of `L_{A,q} w = 0` on every `ball 0 R'`, `R' ≤ R`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D

open MeasureTheory Metric Real SchwartzMap LineDeriv ComplexConjugate
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCarleman3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D
  (integrable_mul_of_memLp memLp_two_of_test continuous_pd hasCompactSupport_pd)

/-! ## Section 1: additivity in the solution and the null condition -/

section Add

variable {ζ : Fin 3 → ℂ} {A : Fin 3 → R3 → ℂ} {q : R3 → ℂ}

/-- **`kuWeak` is additive in `(u, G)`** (for `u, G` and the test coefficients in `L²`). -/
theorem kuWeak_add {u₁ u₂ : R3 → ℂ} {G₁ G₂ : Fin 3 → R3 → ℂ} {ψ : R3 → ℂ}
    (hu₁ : MemLp u₁ 2 volume) (hG₁ : ∀ j, MemLp (G₁ j) 2 volume)
    (hu₂ : MemLp u₂ 2 volume) (hG₂ : ∀ j, MemLp (G₂ j) 2 volume)
    (hα : ∀ j, MemLp (kuα ζ A ψ j) 2 volume) (hβ : MemLp (kuβ ζ A q ψ) 2 volume) :
    kuWeak ζ A q (fun x ↦ u₁ x + u₂ x) (fun j x ↦ G₁ j x + G₂ j x) ψ =
      kuWeak ζ A q u₁ G₁ ψ + kuWeak ζ A q u₂ G₂ ψ := by
  unfold kuWeak
  rw [← integral_add (integrable_kuWeakDens hu₁ hG₁ hα hβ) (integrable_kuWeakDens hu₂ hG₂ hα hβ)]
  congr 1
  funext x
  simp only [kuWeakDens, Fin.sum_univ_three]
  ring

/-- CGO vectors are null: `ζ·ζ = ∑ⱼ ζⱼ² = 0`. -/
theorem sum_sq_eq_zero {s : ℝ} (hζ : IsCRZeta ζ s) : ∑ j, ζ j ^ 2 = 0 := by
  obtain ⟨-, h1, h2, h3⟩ := hζ
  apply Complex.ext
  · simp only [Fin.sum_univ_three, Complex.add_re, sq, Complex.mul_re, Complex.zero_re] at h1 h2 ⊢
    linarith
  · simp only [Fin.sum_univ_three, Complex.add_im, sq, Complex.mul_im, Complex.zero_im] at h3 ⊢
    linarith

end Add

/-! ## Section 2: the assembly -/

section Assembly

/-- The test coefficients of `kuWeak` are `L²` for every smooth compactly supported test. -/
theorem memLp_kuα_test {ζ : Fin 3 → ℂ} {A : Fin 3 → R3 → ℂ} (hA : ∀ j, MemLp (A j) ⊤ volume)
    {ψ : R3 → ℂ} (hψ : IsTest ψ) (j : Fin 3) : MemLp (kuα ζ A ψ j) 2 volume := by
  have := memLp_kuα (ζ := ζ) hA (testConj hψ) j
  rwa [conj_testConj] at this

theorem memLp_kuβ_test {ζ : Fin 3 → ℂ} {A : Fin 3 → R3 → ℂ} {q : R3 → ℂ}
    (hA : ∀ j, MemLp (A j) ⊤ volume) (hq : MemLp q ⊤ volume) {ψ : R3 → ℂ} (hψ : IsTest ψ) :
    MemLp (kuβ ζ A q ψ) 2 volume := by
  have := memLp_kuβ (ζ := ζ) hA hq (testConj hψ)
  rwa [conj_testConj] at this

/-- The conjugate-linear residual functional `v ↦ -kuWeak(b, G, v̄)` of an amplitude. -/
def ampF (ζ : Fin 3 → ℂ) {A : Fin 3 → R3 → ℂ} {q : R3 → ℂ} (hA : ∀ j, MemLp (A j) ⊤ volume)
    (hq : MemLp q ⊤ volume) {b : R3 → ℂ} {Gb : Fin 3 → R3 → ℂ} (hb : MemLp b 2 volume)
    (hGb : ∀ j, MemLp (Gb j) 2 volume) : 𝓢(R3, ℂ) →ₗ⋆[ℂ] ℂ where
  toFun v := -kuWeak ζ A q b Gb (fun x ↦ conj (v x))
  map_add' v w := by
    rw [kuWeak_conj_add hA hq hb hGb]; ring
  map_smul' c v := by
    rw [kuWeak_conj_smul]; simp [smul_eq_mul]

theorem ampF_apply {ζ : Fin 3 → ℂ} {A : Fin 3 → R3 → ℂ} {q : R3 → ℂ}
    (hA : ∀ j, MemLp (A j) ⊤ volume) (hq : MemLp q ⊤ volume) {b : R3 → ℂ}
    {Gb : Fin 3 → R3 → ℂ} (hb : MemLp b 2 volume) (hGb : ∀ j, MemLp (Gb j) 2 volume)
    (v : 𝓢(R3, ℂ)) : ampF ζ hA hq hb hGb v = -kuWeak ζ A q b Gb (fun x ↦ conj (v x)) := rfl

/-- **CGO assembly.** For `R > 0`, `a, Q₀ ≥ 0` there are `C ≥ 0`, `S ≥ 1` such that: for every
CGO vector `ζ` of size `s ≥ S`, bounded complex `A`, `q`, and every amplitude `b ∈ H¹(ℝ³)`
(weak gradient `Gb`) whose residual satisfies `|kuWeak(b, Gb, v̄)| ≤ N ‖v‖_{X^{1/2}_ζ}` for
Schwartz `v` vanishing off `closedBall 0 R`, there are `r, G ∈ L²(ℝ³)` with
`‖r‖ ≤ s^{-1/2} C N`, `‖Gⱼ‖ ≤ 4√s C N`, `∇r = G` weakly on `ℝ³`, and
`e^{-x·ζ}(b + r)` solving `L_{A,q} w = 0` weakly on `ball 0 R'` for every `R' ≤ R`. -/
theorem exists_cgo_of_amp (R a Q₀ : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hQ : 0 ≤ Q₀) :
    ∃ C S : ℝ, 0 ≤ C ∧ 1 ≤ S ∧ ∀ (ζ : Fin 3 → ℂ) (s : ℝ), S ≤ s → IsCRZeta ζ s →
      ∀ (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ), (∀ j, MemLp (A j) ⊤ volume) → MemLp q ⊤ volume →
      (∀ j x, ‖A j x‖ ≤ a) → (∀ x, ‖q x‖ ≤ Q₀) →
      ∀ (b : R3 → ℂ) (Gb : Fin 3 → R3 → ℂ), MemLp b 2 volume → (∀ j, MemLp (Gb j) 2 volume) →
      (∀ φ, IsTest φ → ∀ j, ∫ x, b x * pd j φ x = -∫ x, Gb j x * φ x) →
      ∀ N : ℝ, 0 ≤ N →
      (∀ v : 𝓢(R3, ℂ), (∀ x : R3, R < ‖x‖ → v x = 0) →
        ‖kuWeak ζ A q b Gb (fun x ↦ conj (v x))‖ ≤ N * crX ζ s (1 / 2) v) →
      ∃ (r : L2) (G : Fin 3 → L2),
        ‖r‖ ≤ s ^ (-(1 / 2) : ℝ) * (C * N) ∧ (∀ j, ‖G j‖ ≤ 4 * Real.sqrt s * (C * N)) ∧
        (∀ φ, IsTest φ → ∀ j, ∫ x, r x * pd j φ x = -∫ x, G j x * φ x) ∧
        ∀ R' : ℝ, R' ≤ R → IsMagSol R' A q (fun x ↦ ez (-ζ) x * (b x + r x)) := by
  obtain ⟨C, S, hC, hS, hsol⟩ := exists_kuWeak_sol R a Q₀ hR ha hQ
  refine ⟨C, S, hC, hS, ?_⟩
  intro ζ s hs hζ A q hAm hqm hA hq b Gb hb hGb hbw N hN hbN
  obtain ⟨r, G, hr, hG, hrw, hrF⟩ := hsol ζ s hs hζ A q hAm hqm hA hq (ampF ζ hAm hqm hb hGb) N hN
    (fun v hv ↦ by rw [ampF_apply, norm_neg]; exact hbN v hv)
  refine ⟨r, G, hr, hG, hrw, fun R' hR' ↦ ?_⟩
  have hr2 : MemLp (fun x ↦ r x) 2 volume := Lp.memLp r
  have hG2 : ∀ j, MemLp (fun x ↦ G j x) 2 volume := fun j ↦ Lp.memLp (G j)
  -- global `H¹` of the sum
  have hsum : ∀ φ, IsTest φ → ∀ j, ∫ x, (b x + r x) * pd j φ x =
      -∫ x, (Gb j x + G j x) * φ x := by
    intro φ hφ j
    have hp := memLp_two_of_test (continuous_pd hφ.1 j) (hasCompactSupport_pd hφ.2 j)
    have h0 := memLp_two_of_test hφ.1.continuous hφ.2
    have i1 := integrable_mul_of_memLp hb hp
    have i2 := integrable_mul_of_memLp hr2 hp
    have i3 := integrable_mul_of_memLp (hGb j) h0
    have i4 := integrable_mul_of_memLp (hG2 j) h0
    simp_rw [add_mul]
    rw [integral_add i1 i2, integral_add i3 i4, hbw φ hφ j, hrw φ hφ j]
    ring
  have hH1 := hasWeakGradIn_of_global (G := fun j x ↦ Gb j x + G j x) R' (hb.add hr2) (fun j ↦ (hGb j).add (hG2 j)) hsum
  refine isMagSol_of_kuWeak (sum_sq_eq_zero hζ) hH1 hAm hqm fun ψ hψ ↦ ?_
  have hψT : IsTest ψ := ⟨hψ.1, hψ.2.1⟩
  rw [kuWeak_add hb hGb hr2 hG2 (memLp_kuα_test hAm hψT) (memLp_kuβ_test hAm hqm hψT)]
  have hsub : tsupport ψ ⊆ ball (0 : R3) R :=
    hψ.2.2.trans (ball_subset_ball hR')
  have h1 := hrF (testConj hψT) (testConj_support hψT hsub)
  rw [conj_testConj, ampF_apply, conj_testConj] at h1
  rw [h1]
  ring

end Assembly

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D
