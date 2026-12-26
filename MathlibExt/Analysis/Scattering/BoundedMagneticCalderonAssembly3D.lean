/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D
public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D

/-!
# Krupchyk–Uhlmann bounded magnetic Calderón in 3D: CGO assembly (rung M3, part 3)

Krupchyk–Uhlmann (arXiv:1206.4727, Comm. Math. Phys. 327 (2014)), Section 4, build complex
geometric optics solutions `u = e^{-x·ζ}(a + r)` of `L_{A,q} u = 0` from an amplitude `a` and the
solvability theorem. This file assembles them from rung M3 part 2 (`exists_kuWeak_sol`). This is
published mathematics; the file is a formalization.

## Main results

* `kuWeak_add`: `kuWeak` is additive in the solution pair `(u, G)`; `sum_sq_eq_zero`: CGO vectors
  are null.
* `exists_cgo_of_amp` (**assembly**): for any amplitude `b ∈ H¹(ℝ³)` whose conjugated residual
  `v ↦ kuWeak(b, ∇b, v̄)` is bounded by `N ‖v‖_{X^{1/2}_ζ}` on tests in `closedBall 0 R`, there is
  `r ∈ H¹(ℝ³)` with `‖r‖ ≤ s^{-1/2} C N`, `‖∇r‖ ≤ 4√s C N`, and `e^{-x·ζ}(b + r)` a weak solution
  of `L_{A,q} w = 0` on every `ball 0 R'`, `R' ≤ R`.
* `kuWeak_amp_eq`, `norm_kuWeak_amp_le` (**the `A = A♯ + (A - A♯)` split**, KU §4): for smooth
  compactly supported `b` and smooth `A♯`, integrating `i ∫ A♯ⱼ b ∂ⱼv̄` and `∫ ∂ⱼb ∂ⱼv̄` by parts,
  `N = s^{-1/2} ‖1_{B_R} g‖_{L²} + 4√s ∑ⱼ ‖i(Aⱼ - A♯ⱼ) b‖_{L²}`. Without the split the divergence
  term alone gives `N ~ √s` and `r = O(1)`.
* `IsKUPhaseData`: the phase inputs (mollified `A♯`, phase `Φ♯` with `ζ·∇Φ♯ + iζ·A♯ = 0` and
  its bounds) as a **named hypothesis**; they are the statements of the phase file
  (`BoundedMagneticCalderonPhase3D`, interface frozen in the project's `INTERFACE_PHASE.md`).
* `ampG_cgoAmp`, `norm_ampG_cgoAmp_le`: for `b = χ e^{Φ♯}` the transport equation cancels the
  `O(s)` terms, leaving `2i ζ·(A - A♯) e^{Φ♯}` plus `O(ε⁻²)`.
* `exists_cgo_ku` (**CGO solutions, conditional on `IsKUPhaseData`**):
  `u = e^{-x·ζ}(χ e^{Φ♯} + r)` solves `L_{A,q} u = 0` in `ball 0 R` with
  `‖r‖ ≤ C(K₁ ∑ⱼ ‖Aⱼ - A♯ⱼ‖ + K₂ ε⁻²/s)` and `‖∇r‖ ≤ 4C(s K₁ ∑ⱼ ‖Aⱼ - A♯ⱼ‖ + K₂ ε⁻²)`.
* `tendsto_cgo_bounds`: with `ε = s^{-1/4}` (`kuScale`) and `‖A - A♯_ε‖_{L²} → 0`, both
  `‖r‖_{L²}` and `s⁻¹‖∇r‖_{L²}` go to `0` (KU's `‖r‖_{H¹_scl} = o(1)`; no rate for `L^∞` `A`).
* `exists_isKUPhaseData`, `tendsto_kuMoll_defect`: the phase file (`BoundedMagneticCalderonPhase3D`)
  discharges `IsKUPhaseData` for `A♯ = A ⋆ ρ_ε`, `Φ♯ = kuPhase ζ s ε A`, and `‖A - A♯_ε‖_{L²} → 0`.
* `exists_kuCGO` (**headline, unconditional**): the CGO solutions for every bounded complex `A`
  supported in a ball and bounded `q`.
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
  (integrable_mul_of_memLp memLp_two_of_test continuous_pd hasCompactSupport_pd
    norm_integral_mul_le memLp_top_mul_two)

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
  have hH1 := hasWeakGradIn_of_global (G := fun j x ↦ Gb j x + G j x) R' (hb.add hr2)
    (fun j ↦ (hGb j).add (hG2 j)) hsum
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

/-! ## Section 3: the residual of a smooth amplitude, with the `A = A♯ + (A - A♯)` split -/

section Residual

variable {ζ : Fin 3 → ℂ} {A : Fin 3 → R3 → ℂ} {q : R3 → ℂ}

/-- Integration by parts against `v̄`: `∫ c ∂ⱼv̄ = -∫ (∂ⱼc) v̄` for a smooth compactly supported
`c` and Schwartz `v`. -/
theorem integral_mul_pd_conj {c : R3 → ℂ} (hc : IsTest c) (v : 𝓢(R3, ℂ)) (j : Fin 3) :
    ∫ x, c x * pd j (fun y ↦ conj (v y)) x = -∫ x, pd j c x * conj (v x) := by
  set cS : 𝓢(R3, ℂ) := hc.2.toSchwartzMap hc.1 with hcS
  have hpd : pd j c = fun x ↦ ∂_{ej j} cS x := funext fun x ↦ by
    rw [← pd_schwartz cS j x]; rfl
  have := integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) cS v mulConj (ej j)
  simp only [mulConj_apply] at this
  rw [pd_conj_eq, hpd]
  exact this

/-- `|∫ g w̄| ≤ ‖g‖_{L²} ‖w‖_{L²}`. -/
theorem norm_integral_mul_conj_le {g : R3 → ℂ} (hg : MemLp g 2 volume) (w : 𝓢(R3, ℂ)) :
    ‖∫ x, g x * conj (w x)‖ ≤ (eLpNorm g 2 volume).toReal * ‖w.toLp 2‖ := by
  refine (norm_integral_mul_le (p := 2) (p' := 2) hg (memLp_conj w)).trans (le_of_eq ?_)
  have e : eLpNorm (fun x ↦ conj (w x)) 2 volume = eLpNorm w 2 volume :=
    eLpNorm_star (f := ⇑w)
  rw [e, ENNReal.toReal_mul, SchwartzMap.norm_toLp]

/-- The `∂ⱼ v̄` coefficient that is integrated by parts: `∂ⱼb + i A♯ⱼ b`. -/
def ampC (As : Fin 3 → R3 → ℂ) (b : R3 → ℂ) (j : Fin 3) (x : R3) : ℂ :=
  pd j b x + Complex.I * (As j x * b x)

/-- The zeroth-order part of the residual: `∑ⱼ (2ζⱼ - iAⱼ) ∂ⱼb + (A·A + q + 2iA·ζ) b`. -/
def ampE (ζ : Fin 3 → ℂ) (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ) (b : R3 → ℂ) (x : R3) : ℂ :=
  (∑ j, (2 * ζ j + -Complex.I * A j x) * pd j b x) + kuZero A q ζ x * b x

/-- The `L²` part of the residual of the amplitude `b`:
`g = ∑ⱼ (2ζⱼ - iAⱼ) ∂ⱼb + (A·A + q + 2iA·ζ) b - ∑ⱼ ∂ⱼ(∂ⱼb + i A♯ⱼ b)`. -/
def ampG (ζ : Fin 3 → ℂ) (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ) (As : Fin 3 → R3 → ℂ) (b : R3 → ℂ)
    (x : R3) : ℂ :=
  ampE ζ A q b x - ∑ j, pd j (ampC As b j) x

/-- The divergence-form remainder `i (Aⱼ - A♯ⱼ) b`, paired with `∂ⱼ v̄`. -/
def ampH (A As : Fin 3 → R3 → ℂ) (b : R3 → ℂ) (j : Fin 3) (x : R3) : ℂ :=
  Complex.I * (A j x - As j x) * b x

theorem kuWeakDens_amp (As : Fin 3 → R3 → ℂ) (b ψ : R3 → ℂ) (x : R3) :
    kuWeakDens ζ A q b (fun j ↦ pd j b) ψ x =
      (∑ j, ampC As b j x * pd j ψ x) + (∑ j, ampH A As b j x * pd j ψ x) +
        ampE ζ A q b x * ψ x := by
  simp only [kuWeakDens, ampC, ampH, ampE, Fin.sum_univ_three]
  ring

theorem isTest_ampC {As : Fin 3 → R3 → ℂ} {b : R3 → ℂ} (hAs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (As j))
    (hb : IsTest b) (j : Fin 3) : IsTest (ampC As b j) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (pd j b) := by
    unfold pd
    exact (hb.1.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
  refine ⟨h1.add (contDiff_const.mul ((hAs j).mul hb.1)), ?_⟩
  exact (hasCompactSupport_pd hb.2 j).add (hb.2.mul_left.mul_left)

theorem memLp_ampE (hAm : ∀ j, MemLp (A j) ⊤ volume) (hqm : MemLp q ⊤ volume) {b : R3 → ℂ}
    (hb : IsTest b) : MemLp (ampE ζ A q b) 2 volume := by
  have hp : ∀ j, MemLp (pd j b) 2 volume := fun j ↦
    memLp_two_of_test (continuous_pd hb.1 j) (hasCompactSupport_pd hb.2 j)
  have hb2 := memLp_two_of_test hb.1.continuous hb.2
  have hc : ∀ j, MemLp (fun x ↦ 2 * ζ j + -Complex.I * A j x) ⊤ volume := fun j ↦
    (memLp_top_const (2 * ζ j)).add ((hAm j).const_mul (-Complex.I))
  have e : ampE ζ A q b = (fun x ↦ (2 * ζ 0 + -Complex.I * A 0 x) * pd 0 b x) +
      (fun x ↦ (2 * ζ 1 + -Complex.I * A 1 x) * pd 1 b x) +
      (fun x ↦ (2 * ζ 2 + -Complex.I * A 2 x) * pd 2 b x) +
      (fun x ↦ kuZero A q ζ x * b x) := by
    funext x; simp [ampE, Fin.sum_univ_three]
  rw [e]
  exact (((memLp_top_mul_two (hc 0) (hp 0)).add (memLp_top_mul_two (hc 1) (hp 1))).add
    (memLp_top_mul_two (hc 2) (hp 2))).add (memLp_top_mul_two (memLp_kuZero hAm hqm) hb2)

theorem memLp_ampG (hAm : ∀ j, MemLp (A j) ⊤ volume) (hqm : MemLp q ⊤ volume)
    {As : Fin 3 → R3 → ℂ} (hAs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (As j)) {b : R3 → ℂ} (hb : IsTest b) :
    MemLp (ampG ζ A q As b) 2 volume := by
  have hC : ∀ j, MemLp (pd j (ampC As b j)) 2 volume := fun j ↦
    memLp_two_of_test (continuous_pd (isTest_ampC hAs hb j).1 j)
      (hasCompactSupport_pd (isTest_ampC hAs hb j).2 j)
  have e : ampG ζ A q As b = ampE ζ A q b -
      (pd 0 (ampC As b 0) + pd 1 (ampC As b 1) + pd 2 (ampC As b 2)) := by
    funext x; simp [ampG, Fin.sum_univ_three]
  rw [e]
  exact (memLp_ampE hAm hqm hb).sub (((hC 0).add (hC 1)).add (hC 2))

theorem memLp_ampH (hAm : ∀ j, MemLp (A j) ⊤ volume) {As : Fin 3 → R3 → ℂ}
    (hAs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (As j)) {b : R3 → ℂ} (hb : IsTest b) (j : Fin 3) :
    MemLp (ampH A As b j) 2 volume := by
  have hb2 := memLp_two_of_test hb.1.continuous hb.2
  -- `A♯ⱼ b` is a test function, `Aⱼ b ∈ L²`
  have h1 : MemLp (fun x ↦ A j x * b x) 2 volume := memLp_top_mul_two (hAm j) hb2
  have h2 : MemLp (fun x ↦ As j x * b x) 2 volume :=
    memLp_two_of_test ((hAs j).continuous.mul hb.1.continuous) hb.2.mul_left
  have e : ampH A As b j = Complex.I • ((fun x ↦ A j x * b x) - fun x ↦ As j x * b x) := by
    funext x; simp only [ampH, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [e]
  exact (h1.sub h2).const_smul _

/-- **The residual of a smooth amplitude, split.** For a smooth compactly supported `b`, any
smooth `A♯`, and Schwartz `v` vanishing off `closedBall 0 R`:
`kuWeak(b, ∇b, v̄) = ∫ 1_{B_R} g v̄ + ∑ⱼ ∫ hⱼ ∂ⱼv̄` with `g = ampG`, `hⱼ = i(Aⱼ - A♯ⱼ) b`. -/
theorem kuWeak_amp_eq (hAm : ∀ j, MemLp (A j) ⊤ volume) (hqm : MemLp q ⊤ volume)
    {As : Fin 3 → R3 → ℂ} (hAs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (As j)) {b : R3 → ℂ} (hb : IsTest b)
    {R : ℝ} (v : 𝓢(R3, ℂ)) (hv : ∀ x : R3, R < ‖x‖ → v x = 0) :
    kuWeak ζ A q b (fun j ↦ pd j b) (fun x ↦ conj (v x)) =
      (∫ x, (closedBall (0 : R3) R).indicator (ampG ζ A q As b) x * conj (v x)) +
        ∑ j, ∫ x, ampH A As b j x * pd j (fun y ↦ conj (v y)) x := by
  set ψ : R3 → ℂ := fun x ↦ conj (v x) with hψ
  have hψ' : ∀ j, MemLp (pd j ψ) 2 volume := fun j ↦ by
    rw [hψ, pd_conj_eq]; exact memLp_conj _
  have hψ2 : MemLp ψ 2 volume := memLp_conj v
  have iC : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x ↦ ampC As b j x * pd j ψ x) volume := fun j _ ↦
    integrable_mul_of_memLp (memLp_two_of_test (isTest_ampC hAs hb j).1.continuous
      (isTest_ampC hAs hb j).2) (hψ' j)
  have iH : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x ↦ ampH A As b j x * pd j ψ x) volume := fun j _ ↦
    integrable_mul_of_memLp (memLp_ampH hAm hAs hb j) (hψ' j)
  have iE : Integrable (fun x ↦ ampE ζ A q b x * ψ x) volume :=
    integrable_mul_of_memLp (memLp_ampE hAm hqm hb) hψ2
  have iP : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x ↦ pd j (ampC As b j) x * ψ x) volume := fun j _ ↦
    integrable_mul_of_memLp (memLp_two_of_test (continuous_pd (isTest_ampC hAs hb j).1 j)
      (hasCompactSupport_pd (isTest_ampC hAs hb j).2 j)) hψ2
  unfold kuWeak
  simp_rw [kuWeakDens_amp As b ψ]
  have sC : Integrable (fun x ↦ ∑ j, ampC As b j x * pd j ψ x) volume :=
    integrable_finsetSum _ iC
  have sH : Integrable (fun x ↦ ∑ j, ampH A As b j x * pd j ψ x) volume :=
    integrable_finsetSum _ iH
  have sCH : Integrable (fun x ↦ (∑ j, ampC As b j x * pd j ψ x) +
      ∑ j, ampH A As b j x * pd j ψ x) volume := sC.add sH
  rw [integral_add sCH iE, integral_add sC sH, integral_finsetSum _ iC, integral_finsetSum _ iH]
  -- the indicator is invisible against `v̄`
  have hind : ∀ x, (closedBall (0 : R3) R).indicator (ampG ζ A q As b) x * conj (v x) =
      ampG ζ A q As b x * ψ x := fun x ↦ by
    by_cases hx : x ∈ closedBall (0 : R3) R
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      rw [mem_closedBall_zero_iff, not_le] at hx
      simp [hψ, hv x hx]
  simp_rw [hind]
  have hG : ∀ x, ampG ζ A q As b x * ψ x =
      ampE ζ A q b x * ψ x - ∑ j, pd j (ampC As b j) x * ψ x := fun x ↦ by
    rw [ampG, sub_mul, Finset.sum_mul]
  simp_rw [hG]
  rw [integral_sub iE (integrable_finsetSum _ iP), integral_finsetSum _ iP]
  have hibp : ∀ j, ∫ x, ampC As b j x * pd j ψ x = -∫ x, pd j (ampC As b j) x * ψ x :=
    fun j ↦ integral_mul_pd_conj (isTest_ampC hAs hb j) v j
  simp_rw [hibp]
  simp only [Finset.sum_neg_distrib]
  ring

/-- **The `X^{-1/2}` bound of the residual** (KU's splitting of the divergence term):
`|kuWeak(b, ∇b, v̄)| ≤ (s^{-1/2} ‖1_{B_R} g‖_{L²} + 4√s ∑ⱼ ‖i(Aⱼ - A♯ⱼ) b‖_{L²})
‖v‖_{X^{1/2}_ζ}`. -/
theorem norm_kuWeak_amp_le {s : ℝ} (hζ : IsCRZeta ζ s) (hs1 : 1 ≤ s)
    (hAm : ∀ j, MemLp (A j) ⊤ volume) (hqm : MemLp q ⊤ volume)
    {As : Fin 3 → R3 → ℂ} (hAs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (As j)) {b : R3 → ℂ} (hb : IsTest b)
    {R : ℝ} (v : 𝓢(R3, ℂ)) (hv : ∀ x : R3, R < ‖x‖ → v x = 0) :
    ‖kuWeak ζ A q b (fun j ↦ pd j b) (fun x ↦ conj (v x))‖ ≤
      (s ^ (-(1 / 2) : ℝ) *
          (eLpNorm ((closedBall (0 : R3) R).indicator (ampG ζ A q As b)) 2 volume).toReal +
        4 * Real.sqrt s * ∑ j, (eLpNorm (ampH A As b j) 2 volume).toReal) *
        crX ζ s (1 / 2) v := by
  rw [kuWeak_amp_eq hAm hqm hAs hb v hv]
  have hs : 0 < s := by linarith
  have hgi : MemLp ((closedBall (0 : R3) R).indicator (ampG ζ A q As b)) 2 volume :=
    (memLp_ampG hAm hqm hAs hb).indicator
      (measurableSet_closedBall (x := (0 : R3)) (ε := R)).nullMeasurableSet
  have t1 := (norm_integral_mul_conj_le hgi v).trans
    (mul_le_mul_of_nonneg_left (norm_toL2_le_crX (ζ := ζ) hs v) ENNReal.toReal_nonneg)
  have t2 : ∀ j, ‖∫ x, ampH A As b j x * pd j (fun y ↦ conj (v y)) x‖ ≤
      (eLpNorm (ampH A As b j) 2 volume).toReal * (4 * Real.sqrt s * crX ζ s (1 / 2) v) := by
    intro j
    rw [pd_conj_eq]
    exact (norm_integral_mul_conj_le (memLp_ampH hAm hAs hb j) (∂_{ej j} v)).trans
      (mul_le_mul_of_nonneg_left (norm_pd_toL2_le_crX hζ hs1 j v) ENNReal.toReal_nonneg)
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add t1 ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ t2 j))).trans
    (le_of_eq ?_)
  rw [← Finset.sum_mul]
  ring

end Residual

/-! ## Section 4: an `L²` bound from a pointwise one -/

section L2Bound

/-- If `|f| ≤ c₁ ∑ⱼ |Dⱼ| + c₂ 1_U` pointwise, then
`‖f‖_{L²} ≤ c₁ ∑ⱼ ‖Dⱼ‖_{L²} + c₂ |U|^{1/2}`. -/
theorem toReal_eLpNorm_le_of_pointwise {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume)
    {D : Fin 3 → R3 → ℂ} (hD : ∀ j, MemLp (D j) 2 volume) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) {U : Set R3} (hU : MeasurableSet U) (hUf : volume U ≠ ⊤)
    (h : ∀ x, ‖f x‖ ≤ c₁ * ∑ j, ‖D j x‖ + U.indicator (fun _ ↦ c₂) x) :
    (eLpNorm f 2 volume).toReal ≤
      c₁ * ∑ j, (eLpNorm (D j) 2 volume).toReal + c₂ * (volume U ^ (1 / 2 : ℝ)).toReal := by
  set g₁ : R3 → ℝ := c₁ • ∑ j, fun x ↦ ‖D j x‖ with hg₁
  set g₂ : R3 → ℝ := U.indicator (fun _ ↦ c₂) with hg₂
  have hm : ∀ j, AEStronglyMeasurable (fun x ↦ ‖D j x‖) volume := fun j ↦
    (hD j).aestronglyMeasurable.norm
  have hg₁m : AEStronglyMeasurable g₁ volume :=
    (Finset.aestronglyMeasurable_sum _ fun j _ ↦ hm j).const_smul c₁
  have hg₂m : AEStronglyMeasurable g₂ volume :=
    (aestronglyMeasurable_const.indicator hU)
  have hpt : ∀ x, ‖f x‖ ≤ (g₁ + g₂) x := fun x ↦ by
    simpa [hg₁, hg₂, Finset.sum_apply] using h x
  have e₁ : eLpNorm g₁ 2 volume ≤ ‖c₁‖ₑ * ∑ j, eLpNorm (D j) 2 volume := by
    rw [hg₁, eLpNorm_const_smul]
    gcongr
    refine (eLpNorm_sum_le (by norm_num)).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ ↦ eLpNorm_norm _ (hD j).aestronglyMeasurable
  have e₂ : eLpNorm g₂ 2 volume = ‖c₂‖ₑ * volume U ^ (1 / (2 : ENNReal).toReal) :=
    eLpNorm_indicator_const hU.nullMeasurableSet (by norm_num) (by norm_num)
  have hfin : ∀ j, eLpNorm (D j) 2 volume ≠ ⊤ := fun j ↦ (hD j).eLpNorm_ne_top
  have hUr : volume U ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hUf
  have key : eLpNorm f 2 volume ≤
      ‖c₁‖ₑ * ∑ j, eLpNorm (D j) 2 volume + ‖c₂‖ₑ * volume U ^ (1 / 2 : ℝ) := by
    refine (eLpNorm_mono_real hf hpt).trans ((eLpNorm_add_le (by norm_num)).trans ?_)
    rw [e₂]
    norm_num
    exact add_le_add e₁ le_rfl
  have hR : ‖c₁‖ₑ * ∑ j, eLpNorm (D j) 2 volume + ‖c₂‖ₑ * volume U ^ (1 / 2 : ℝ) ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top eNorm_ne_top ?_,
      ENNReal.mul_ne_top eNorm_ne_top hUr⟩
    exact ENNReal.sum_ne_top.2 fun j _ ↦ hfin j
  refine (ENNReal.toReal_mono hR key).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top eNorm_ne_top
      (ENNReal.sum_ne_top.2 fun j _ ↦ hfin j)) (ENNReal.mul_ne_top eNorm_ne_top hUr),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_sum fun j _ ↦ hfin j,
    toReal_eNorm, toReal_eNorm, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]

end L2Bound

/-! ## Section 5: the CGO amplitude `χ e^{Φ♯}` -/

section Amplitude

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D
  (cutoff contDiff_cutoff cutoff_eq_one hasCompactSupport_cutoff norm_cutoff_le pd_mul)

/-- **The phase inputs at one scale `ε`, as a named hypothesis.** This is what the phase file
(`BoundedMagneticCalderonPhase3D`: `mollR`, `exists_norm_pd_mollR_le`, `kuPhase_spec`, items 1-2
of HANDOFF_M3c) provides for `A♯ = mollR ε A` and `Φ♯ = kuPhase ζ s ε A`, with one constant `Cp`:
`A♯` smooth with `|A♯| ≤ a`, `|∂A♯| ≤ Cp ε⁻¹ a`; `Φ♯` smooth with `ζ·∇Φ♯ + i ζ·A♯ = 0`,
`|Φ♯| ≤ Cp a`, `|∂Φ♯| ≤ Cp ε⁻¹ a`, `|∂∂Φ♯| ≤ Cp ε⁻² a`. -/
def IsKUPhaseData (ζ : Fin 3 → ℂ) (ε a Cp : ℝ) (As : Fin 3 → R3 → ℂ) (Φ : R3 → ℂ) : Prop :=
  (∀ j, ContDiff ℝ (⊤ : ℕ∞) (As j)) ∧ (∀ j x, ‖As j x‖ ≤ a) ∧
  (∀ j x, ‖pd j (As j) x‖ ≤ Cp * ε⁻¹ * a) ∧ ContDiff ℝ (⊤ : ℕ∞) Φ ∧
  (∀ x, ∑ j, ζ j * pd j Φ x + Complex.I * ∑ j, ζ j * As j x = 0) ∧
  (∀ x, ‖Φ x‖ ≤ Cp * a) ∧ (∀ x j, ‖pd j Φ x‖ ≤ Cp * ε⁻¹ * a) ∧
  (∀ x j k, ‖pd j (pd k Φ) x‖ ≤ Cp * ε⁻¹ ^ 2 * a)

/-- The CGO amplitude `χ e^{Φ}`, `χ = 1` on `closedBall 0 (R + 1)`, `χ = 0` off
`closedBall 0 (R + 2)`. -/
def cgoAmp {R : ℝ} (hR : 0 < R) (Φ : R3 → ℂ) (x : R3) : ℂ :=
  cutoff (r₁ := R + 1) (r₂ := R + 2) (by linarith) (by linarith) x * Complex.exp (Φ x)

theorem contDiff_pd' {f : R3 → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (pd j f) := by
  unfold pd
  exact (hf.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const

theorem pd_eqOn {f g : R3 → ℂ} {U : Set R3} (hU : IsOpen U) (h : Set.EqOn f g U) {x : R3}
    (hx : x ∈ U) (j : Fin 3) : pd j f x = pd j g x := by
  have : f =ᶠ[nhds x] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h
  simp [pd, this.fderiv_eq]

theorem pd_cexp {Φ : R3 → ℂ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (j : Fin 3) (x : R3) :
    pd j (fun y ↦ Complex.exp (Φ y)) x = Complex.exp (Φ x) * pd j Φ x := by
  have hd := (hΦ.differentiable (by simp)) x
  have h : HasFDerivAt (fun y ↦ Complex.exp (Φ y)) (Complex.exp (Φ x) • fderiv ℝ Φ x) x :=
    (Complex.hasDerivAt_exp (Φ x)).comp_hasFDerivAt x hd.hasFDerivAt
  rw [pd, h.fderiv]
  simp [pd]

theorem pd_add_const_mul {f g : R3 → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℂ) (j : Fin 3) (x : R3) :
    pd j (fun y ↦ f y + c * g y) x = pd j f x + c * pd j g x := by
  have hdf := (hf.differentiable (by simp)) x
  have hdg := (hg.differentiable (by simp)) x
  have h : HasFDerivAt (fun y ↦ f y + c * g y) (fderiv ℝ f x + c • fderiv ℝ g x) x :=
    hdf.hasFDerivAt.add (hdg.hasFDerivAt.const_mul c)
  rw [pd, h.fderiv]
  simp [pd]

variable {R : ℝ} (hR : 0 < R)

theorem isTest_cgoAmp {Φ : R3 → ℂ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) : IsTest (cgoAmp hR Φ) :=
  ⟨(contDiff_cutoff _ _).mul (Complex.contDiff_exp.comp hΦ),
    (hasCompactSupport_cutoff _ _).mul_right⟩

theorem norm_cexp_le {z : ℂ} {M : ℝ} (h : ‖z‖ ≤ M) : ‖Complex.exp z‖ ≤ Real.exp M := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.2 ((Complex.re_le_norm z).trans h)

theorem norm_cgoAmp_le {Φ : R3 → ℂ} {M : ℝ} (hΦ : ∀ x, ‖Φ x‖ ≤ M) (x : R3) :
    ‖cgoAmp hR Φ x‖ ≤ Real.exp M := by
  rw [cgoAmp, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_cutoff_le _ _ x)).trans (norm_cexp_le (hΦ x))

theorem cgoAmp_eqOn (Φ : R3 → ℂ) :
    Set.EqOn (cgoAmp hR Φ) (fun y ↦ Complex.exp (Φ y)) (ball (0 : R3) (R + 1)) := fun y hy ↦ by
  rw [cgoAmp, cutoff_eq_one _ _ (ball_subset_closedBall hy), one_mul]

/-- The per-direction lower-order part of the residual of `e^{Φ}`. -/
def cgoT (A As : Fin 3 → R3 → ℂ) (Φ : R3 → ℂ) (j : Fin 3) (x : R3) : ℂ :=
  -Complex.I * A j x * pd j Φ x + A j x ^ 2 -
    (pd j Φ x * (pd j Φ x + Complex.I * As j x) + (pd j (pd j Φ) x + Complex.I * pd j (As j) x))

/-- **The residual of `χ e^{Φ♯}` inside the ball** (where `χ = 1`): the transport equation
`ζ·∇Φ♯ + iζ·A♯ = 0` cancels the `O(s)` terms up to `2i ζ·(A - A♯)`. -/
theorem ampG_cgoAmp {ζ : Fin 3 → ℂ} {A As : Fin 3 → R3 → ℂ} {q Φ : R3 → ℂ}
    (hAs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (As j)) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (heq : ∀ x, ∑ j, ζ j * pd j Φ x + Complex.I * ∑ j, ζ j * As j x = 0)
    {x : R3} (hx : x ∈ ball (0 : R3) (R + 1)) :
    ampG ζ A q As (cgoAmp hR Φ) x = Complex.exp (Φ x) *
      (2 * Complex.I * ∑ j, ζ j * (A j x - As j x) + (∑ j, cgoT A As Φ j x) + q x) := by
  set E : R3 → ℂ := fun y ↦ Complex.exp (Φ y) with hE
  have hEc : ContDiff ℝ (⊤ : ℕ∞) E := Complex.contDiff_exp.comp hΦ
  have hb : ∀ y ∈ ball (0 : R3) (R + 1), cgoAmp hR Φ y = E y := fun y hy ↦ cgoAmp_eqOn hR Φ hy
  have h1 : ∀ j, ∀ y ∈ ball (0 : R3) (R + 1), pd j (cgoAmp hR Φ) y = E y * pd j Φ y :=
    fun j y hy ↦ by rw [pd_eqOn isOpen_ball (cgoAmp_eqOn hR Φ) hy j, pd_cexp hΦ]
  have h2 : ∀ j, pd j (ampC As (cgoAmp hR Φ) j) x =
      E x * (pd j (pd j Φ) x + Complex.I * pd j (As j) x) +
        E x * pd j Φ x * (pd j Φ x + Complex.I * As j x) := fun j ↦ by
    have hon : Set.EqOn (ampC As (cgoAmp hR Φ) j)
        (fun y ↦ E y * (pd j Φ y + Complex.I * As j y)) (ball (0 : R3) (R + 1)) :=
      fun y hy ↦ by
        simp only [ampC]; rw [h1 j y hy, hb y hy]; ring
    rw [pd_eqOn isOpen_ball hon hx j,
      pd_mul hEc ((contDiff_pd' hΦ j).add (contDiff_const.mul (hAs j))) j x,
      pd_add_const_mul (contDiff_pd' hΦ j) (hAs j), pd_cexp hΦ]
  have hph := heq x
  simp only [ampG, ampE, h2, h1 _ x hx, hb x hx, kuZero, cgoT, Fin.sum_univ_three] at hph ⊢
  linear_combination (2 * E x) * hph

end Amplitude

/-! ## Section 6: the size of the residual of `χ e^{Φ♯}` -/

section Size

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D (pd_mul)

/-- The constant in `|cgoT| ≤ M t²`. -/
def cgoM (a Cp : ℝ) : ℝ := 2 * Cp * a ^ 2 + a ^ 2 + Cp ^ 2 * a ^ 2 + 2 * Cp * a

theorem norm_cgoT_le {A As : Fin 3 → R3 → ℂ} {Φ : R3 → ℂ} {a Cp t : ℝ} (ha : 0 ≤ a)
    (hCp : 0 ≤ Cp) (ht : 1 ≤ t) (j : Fin 3) (x : R3) (hA : ‖A j x‖ ≤ a) (hAs : ‖As j x‖ ≤ a)
    (hdAs : ‖pd j (As j) x‖ ≤ Cp * t * a) (hdΦ : ‖pd j Φ x‖ ≤ Cp * t * a)
    (hddΦ : ‖pd j (pd j Φ) x‖ ≤ Cp * t ^ 2 * a) :
    ‖cgoT A As Φ j x‖ ≤ cgoM a Cp * t ^ 2 := by
  have n1 : ‖-Complex.I * A j x * pd j Φ x‖ ≤ a * (Cp * t * a) := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact mul_le_mul hA hdΦ (norm_nonneg _) ha
  have n2 : ‖A j x ^ 2‖ ≤ a ^ 2 := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hA 2
  have n3 : ‖pd j Φ x * (pd j Φ x + Complex.I * As j x)‖ ≤ Cp * t * a * (Cp * t * a + a) := by
    rw [norm_mul]
    refine mul_le_mul hdΦ ((norm_add_le _ _).trans (add_le_add hdΦ ?_)) (norm_nonneg _)
      (by positivity)
    rw [norm_mul, Complex.norm_I, one_mul]; exact hAs
  have n5 : ‖Complex.I * pd j (As j) x‖ ≤ Cp * t * a := by
    rw [norm_mul, Complex.norm_I, one_mul]; exact hdAs
  have tri : ‖cgoT A As Φ j x‖ ≤
      a * (Cp * t * a) + a ^ 2 +
        (Cp * t * a * (Cp * t * a + a) + (Cp * t ^ 2 * a + Cp * t * a)) := by
    unfold cgoT
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2))
      ((norm_add_le _ _).trans (add_le_add n3 ((norm_add_le _ _).trans (add_le_add hddΦ n5)))))
  refine tri.trans ?_
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have h1 : (1 : ℝ) ≤ t ^ 2 := by nlinarith
  have e1 : 0 ≤ Cp * a ^ 2 := by positivity
  have e2 : 0 ≤ Cp * a := by positivity
  have e3 : 0 ≤ a ^ 2 := by positivity
  unfold cgoM
  nlinarith [mul_le_mul_of_nonneg_left ht2 e1, mul_le_mul_of_nonneg_left ht2 e2,
    mul_le_mul_of_nonneg_left h1 e3]

/-- **Pointwise size of the residual inside the ball**:
`|g(x)| ≤ e^{Cp a} (4s ∑ⱼ |Aⱼ - A♯ⱼ|(x) + (3M + Q₀) ε⁻²)` for `‖x‖ < R + 1`. -/
theorem norm_ampG_cgoAmp_le {R : ℝ} (hR : 0 < R) {ζ : Fin 3 → ℂ} {s ε a Q₀ Cp : ℝ}
    (hζ : IsCRZeta ζ s) (hε : 0 < ε) (hε1 : ε ≤ 1) (ha : 0 ≤ a) (hQ : 0 ≤ Q₀) (hCp : 0 ≤ Cp)
    {A As : Fin 3 → R3 → ℂ} {q Φ : R3 → ℂ} (hA : ∀ j x, ‖A j x‖ ≤ a) (hq : ∀ x, ‖q x‖ ≤ Q₀)
    (hP : IsKUPhaseData ζ ε a Cp As Φ) {x : R3} (hx : x ∈ ball (0 : R3) (R + 1)) :
    ‖ampG ζ A q As (cgoAmp hR Φ) x‖ ≤
      Real.exp (Cp * a) * (4 * s * ∑ j, ‖A j x - As j x‖ + (3 * cgoM a Cp + Q₀) * ε⁻¹ ^ 2) := by
  obtain ⟨hAsc, hAsb, hdAs, hΦc, heq, hΦb, hdΦ, hddΦ⟩ := hP
  have ht : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.2 hε1
  have hs : 0 < s := hζ.1
  rw [ampG_cgoAmp hR hAsc hΦc heq hx, norm_mul]
  refine mul_le_mul (norm_cexp_le (hΦb x)) ?_ (norm_nonneg _) (Real.exp_pos _).le
  have hT : ∀ j, ‖cgoT A As Φ j x‖ ≤ cgoM a Cp * ε⁻¹ ^ 2 := fun j ↦
    norm_cgoT_le ha hCp ht j x (hA j x) (hAsb j x) (hdAs j x) (hdΦ x j) (hddΦ x j j)
  have hZ : ‖2 * Complex.I * ∑ j, ζ j * (A j x - As j x)‖ ≤ 4 * s * ∑ j, ‖A j x - As j x‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    have : ‖∑ j, ζ j * (A j x - As j x)‖ ≤ ∑ j, 2 * s * ‖A j x - As j x‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_zeta_le hζ j) (norm_nonneg _))
    rw [← Finset.mul_sum] at this
    linarith
  have hS : ‖∑ j, cgoT A As Φ j x‖ ≤ 3 * (cgoM a Cp * ε⁻¹ ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_three]; linarith [hT 0, hT 1, hT 2]
  have hq' : ‖q x‖ ≤ Q₀ * ε⁻¹ ^ 2 := (hq x).trans (le_mul_of_one_le_right hQ (by nlinarith))
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hq').trans ?_)
  nlinarith [hZ, hS]

end Size

/-! ## Section 7: the CGO solutions -/

section CGO

theorem integral_mul_pd_test {b φ : R3 → ℂ} (hb : IsTest b) (hφ : IsTest φ) (j : Fin 3) :
    ∫ x, b x * pd j φ x = -∫ x, pd j b x * φ x := by
  set bS : 𝓢(R3, ℂ) := hb.2.toSchwartzMap hb.1
  set φS : 𝓢(R3, ℂ) := hφ.2.toSchwartzMap hφ.1
  have hb' : pd j b = fun x ↦ ∂_{ej j} bS x := funext fun x ↦ by rw [← pd_schwartz bS j x]; rfl
  have hφ' : pd j φ = fun x ↦ ∂_{ej j} φS x := funext fun x ↦ by rw [← pd_schwartz φS j x]; rfl
  have := integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) bS φS
    (ContinuousLinearMap.mul ℝ ℂ) (ej j)
  simp only [ContinuousLinearMap.mul_apply'] at this
  rw [hb', hφ']
  exact this

theorem rpow_neg_half_mul_sqrt {s : ℝ} (hs : 0 < s) : s ^ (-(1 / 2) : ℝ) * Real.sqrt s = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs]; norm_num

theorem rpow_neg_half_mul_self {s : ℝ} (hs : 0 < s) :
    s ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ) = s⁻¹ := by
  rw [← Real.rpow_add hs]; norm_num; exact Real.rpow_neg_one s

theorem sqrt_mul_rpow_neg_half {s : ℝ} (hs : 0 < s) :
    Real.sqrt s * s ^ (-(1 / 2) : ℝ) = 1 := by
  rw [mul_comm, rpow_neg_half_mul_sqrt hs]

/-- The `X^{-1/2}` size of the residual of `χ e^{Φ♯}`:
`N = √s K₁ ∑ⱼ ‖Aⱼ - A♯ⱼ‖_{L²} + s^{-1/2} K₂ ε⁻²`. -/
theorem norm_kuWeak_cgoAmp_le (R a Q₀ Cp : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hQ : 0 ≤ Q₀)
    (hCp : 0 ≤ Cp) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ (ζ : Fin 3 → ℂ) (s ε : ℝ), IsCRZeta ζ s → 1 ≤ s →
      0 < ε → ε ≤ 1 → ∀ (A As : Fin 3 → R3 → ℂ) (q Φ : R3 → ℂ), (∀ j, MemLp (A j) ⊤ volume) →
      MemLp q ⊤ volume → (∀ j x, ‖A j x‖ ≤ a) → (∀ x, ‖q x‖ ≤ Q₀) →
      IsKUPhaseData ζ ε a Cp As Φ → (∀ j, MemLp (fun x ↦ A j x - As j x) 2 volume) →
      ∀ v : 𝓢(R3, ℂ), (∀ x : R3, R < ‖x‖ → v x = 0) →
        ‖kuWeak ζ A q (cgoAmp hR Φ) (fun j ↦ pd j (cgoAmp hR Φ)) (fun x ↦ conj (v x))‖ ≤
          (Real.sqrt s * K₁ * ∑ j, (eLpNorm (fun x ↦ A j x - As j x) 2 volume).toReal +
            s ^ (-(1 / 2) : ℝ) * K₂ * ε⁻¹ ^ 2) * crX ζ s (1 / 2) v := by
  set K := Real.exp (Cp * a) with hK
  set V := (volume (closedBall (0 : R3) R) ^ (1 / 2 : ℝ)).toReal with hV
  have hK0 : 0 ≤ K := (Real.exp_pos _).le
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hM0 : 0 ≤ 3 * cgoM a Cp + Q₀ := by unfold cgoM; positivity
  refine ⟨16 * K, K * (3 * cgoM a Cp + Q₀) * V, by positivity, by positivity, ?_⟩
  intro ζ s ε hζ hs1 hε hε1 A As q Φ hAm hqm hA hq hP hD v hv
  have hs : 0 < s := by linarith
  have hbT := isTest_cgoAmp hR hP.2.2.2.1
  set D : ℝ := ∑ j, (eLpNorm (fun x ↦ A j x - As j x) 2 volume).toReal with hDdef
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun j _ ↦ ENNReal.toReal_nonneg
  have base := norm_kuWeak_amp_le hζ hs1 hAm hqm hP.1 hbT v hv
  -- the `L²` part, inside the ball
  have hGn : (eLpNorm ((closedBall (0 : R3) R).indicator (ampG ζ A q As (cgoAmp hR Φ))) 2
      volume).toReal ≤ K * 4 * s * D + K * (3 * cgoM a Cp + Q₀) * ε⁻¹ ^ 2 * V := by
    have hgm : AEStronglyMeasurable ((closedBall (0 : R3) R).indicator
        (ampG ζ A q As (cgoAmp hR Φ))) volume :=
      ((memLp_ampG hAm hqm hP.1 hbT).indicator
        (measurableSet_closedBall (x := (0 : R3)) (ε := R)).nullMeasurableSet).aestronglyMeasurable
    have := toReal_eLpNorm_le_of_pointwise hgm hD (c₁ := K * 4 * s)
      (c₂ := K * (3 * cgoM a Cp + Q₀) * ε⁻¹ ^ 2) (by positivity) (by positivity)
      (measurableSet_closedBall (x := (0 : R3)) (ε := R)) measure_closedBall_lt_top.ne
      (fun x ↦ by
        by_cases hx : x ∈ closedBall (0 : R3) R
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          have hx' : x ∈ ball (0 : R3) (R + 1) := by
            rw [mem_closedBall_zero_iff] at hx; rw [mem_ball_zero_iff]; linarith
          have := norm_ampG_cgoAmp_le hR hζ hε hε1 ha hQ hCp hA hq hP hx'
          nlinarith
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero, add_zero]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ norm_nonneg _))
    rw [← hDdef, ← hV] at this
    linarith
  -- the divergence remainder
  have hHn : ∀ j, (eLpNorm (ampH A As (cgoAmp hR Φ) j) 2 volume).toReal ≤ K * D := by
    intro j
    have := toReal_eLpNorm_le_of_pointwise (memLp_ampH hAm hP.1 hbT j).aestronglyMeasurable hD
      (c₁ := K) (c₂ := 0) hK0 le_rfl MeasurableSet.empty (by simp) (fun x ↦ by
        simp only [Set.indicator_empty, add_zero]
        have hb := norm_cgoAmp_le hR hP.2.2.2.2.2.1 x
        have hle : ‖A j x - As j x‖ ≤ ∑ k, ‖A k x - As k x‖ :=
          Finset.single_le_sum (f := fun k ↦ ‖A k x - As k x‖) (fun k _ ↦ norm_nonneg _)
            (Finset.mem_univ j)
        rw [ampH, norm_mul, norm_mul, Complex.norm_I, one_mul]
        calc ‖A j x - As j x‖ * ‖cgoAmp hR Φ x‖ ≤ (∑ k, ‖A k x - As k x‖) * K :=
              mul_le_mul hle hb (norm_nonneg _) (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
          _ = K * ∑ k, ‖A k x - As k x‖ := mul_comm _ _)
    rw [← hDdef, zero_mul, add_zero] at this
    exact this
  have hHs : ∑ j, (eLpNorm (ampH A As (cgoAmp hR Φ) j) 2 volume).toReal ≤ 3 * (K * D) := by
    rw [Fin.sum_univ_three]; linarith [hHn 0, hHn 1, hHn 2]
  refine base.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hsq : 0 ≤ Real.sqrt s := Real.sqrt_nonneg _
  have hrp : 0 ≤ s ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hs.le _
  have e1 : s ^ (-(1 / 2) : ℝ) * s = Real.sqrt s := by
    calc s ^ (-(1 / 2) : ℝ) * s = s ^ (-(1 / 2) : ℝ) * (Real.sqrt s * Real.sqrt s) := by
          rw [Real.mul_self_sqrt hs.le]
      _ = (s ^ (-(1 / 2) : ℝ) * Real.sqrt s) * Real.sqrt s := by ring
      _ = Real.sqrt s := by rw [rpow_neg_half_mul_sqrt hs, one_mul]
  calc s ^ (-(1 / 2) : ℝ) * (eLpNorm ((closedBall (0 : R3) R).indicator
          (ampG ζ A q As (cgoAmp hR Φ))) 2 volume).toReal +
        4 * Real.sqrt s * ∑ j, (eLpNorm (ampH A As (cgoAmp hR Φ) j) 2 volume).toReal
      ≤ s ^ (-(1 / 2) : ℝ) * (K * 4 * s * D + K * (3 * cgoM a Cp + Q₀) * ε⁻¹ ^ 2 * V) +
        4 * Real.sqrt s * (3 * (K * D)) :=
        add_le_add (mul_le_mul_of_nonneg_left hGn hrp)
          (mul_le_mul_of_nonneg_left hHs (by positivity))
    _ = Real.sqrt s * (16 * K) * D + s ^ (-(1 / 2) : ℝ) * (K * (3 * cgoM a Cp + Q₀) * V) *
          ε⁻¹ ^ 2 := by
        have : s ^ (-(1 / 2) : ℝ) * (K * 4 * s * D) = Real.sqrt s * (4 * K * D) := by
          rw [← e1]; ring
        rw [mul_add, this]; ring

/-- **Krupchyk–Uhlmann CGO solutions, assembled** (conditional on the phase inputs
`IsKUPhaseData`, which the phase file provides). For `R > 0`, `a, Q₀, Cp ≥ 0` there are constants
such that for every CGO vector `ζ` of size `s ≥ S`, scale `0 < ε ≤ 1`, bounded complex `A`, `q`,
and phase data `(A♯, Φ♯)` at scale `ε`, there is `r ∈ H¹(ℝ³)` with
* `‖r‖_{L²} ≤ C (K₁ ∑ⱼ ‖Aⱼ - A♯ⱼ‖_{L²} + K₂ ε⁻² / s)`,
* `‖∇r‖_{L²} ≤ 4C (s K₁ ∑ⱼ ‖Aⱼ - A♯ⱼ‖_{L²} + K₂ ε⁻²)`,
* `u = e^{-x·ζ}(χ e^{Φ♯} + r)` a weak solution of `L_{A,q} u = 0` in `ball 0 R'`, `R' ≤ R`.
With `ε = s^{-1/4}` and `A♯ = A ⋆ ρ_ε → A` in `L²` this is KU's `‖r‖_{H¹_scl} = o(1)`. -/
theorem exists_cgo_ku (R a Q₀ Cp : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hQ : 0 ≤ Q₀) (hCp : 0 ≤ Cp) :
    ∃ C S K₁ K₂ : ℝ, 0 ≤ C ∧ 1 ≤ S ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (ζ : Fin 3 → ℂ) (s ε : ℝ), S ≤ s → IsCRZeta ζ s → 0 < ε → ε ≤ 1 →
      ∀ (A As : Fin 3 → R3 → ℂ) (q Φ : R3 → ℂ), (∀ j, MemLp (A j) ⊤ volume) →
      MemLp q ⊤ volume → (∀ j x, ‖A j x‖ ≤ a) → (∀ x, ‖q x‖ ≤ Q₀) →
      IsKUPhaseData ζ ε a Cp As Φ → (∀ j, MemLp (fun x ↦ A j x - As j x) 2 volume) →
      ∃ (r : L2) (G : Fin 3 → L2),
        ‖r‖ ≤ C * (K₁ * ∑ j, (eLpNorm (fun x ↦ A j x - As j x) 2 volume).toReal +
          K₂ * (ε⁻¹ ^ 2 / s)) ∧
        (∀ j, ‖G j‖ ≤ 4 * C * (s * K₁ * ∑ j, (eLpNorm (fun x ↦ A j x - As j x) 2 volume).toReal +
          K₂ * ε⁻¹ ^ 2)) ∧
        (∀ φ, IsTest φ → ∀ j, ∫ x, r x * pd j φ x = -∫ x, G j x * φ x) ∧
        ∀ R' : ℝ, R' ≤ R → IsMagSol R' A q (fun x ↦ ez (-ζ) x * (cgoAmp hR Φ x + r x)) := by
  obtain ⟨C, S, hC, hS, hsol⟩ := exists_cgo_of_amp R a Q₀ hR ha hQ
  obtain ⟨K₁, K₂, hK₁, hK₂, hN⟩ := norm_kuWeak_cgoAmp_le R a Q₀ Cp hR ha hQ hCp
  refine ⟨C, S, K₁, K₂, hC, hS, hK₁, hK₂, ?_⟩
  intro ζ s ε hs hζ hε hε1 A As q Φ hAm hqm hA hq hP hD
  have hs1 : 1 ≤ s := hS.trans hs
  have hs0 : 0 < s := by linarith
  have hbT := isTest_cgoAmp hR hP.2.2.2.1
  set D : ℝ := ∑ j, (eLpNorm (fun x ↦ A j x - As j x) 2 volume).toReal with hDdef
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun j _ ↦ ENNReal.toReal_nonneg
  set N := Real.sqrt s * K₁ * D + s ^ (-(1 / 2) : ℝ) * K₂ * ε⁻¹ ^ 2 with hNdef
  have hN0 : 0 ≤ N := by
    have := Real.rpow_nonneg hs0.le (-(1 / 2) : ℝ)
    positivity
  obtain ⟨r, G, hr, hG, hw, hm⟩ := hsol ζ s hs hζ A q hAm hqm hA hq (cgoAmp hR Φ)
    (fun j ↦ pd j (cgoAmp hR Φ)) (memLp_two_of_test hbT.1.continuous hbT.2)
    (fun j ↦ memLp_two_of_test (continuous_pd hbT.1 j) (hasCompactSupport_pd hbT.2 j))
    (fun φ hφ j ↦ integral_mul_pd_test hbT hφ j) N hN0
    (fun v hv ↦ hN ζ s ε hζ hs1 hε hε1 A As q Φ hAm hqm hA hq hP hD v hv)
  refine ⟨r, G, hr.trans (le_of_eq ?_), fun j ↦ (hG j).trans (le_of_eq ?_), hw, hm⟩
  · rw [hNdef]
    have h1 := rpow_neg_half_mul_sqrt hs0
    have h2 := rpow_neg_half_mul_self hs0
    calc s ^ (-(1 / 2) : ℝ) * (C * (Real.sqrt s * K₁ * D + s ^ (-(1 / 2) : ℝ) * K₂ * ε⁻¹ ^ 2))
        = C * ((s ^ (-(1 / 2) : ℝ) * Real.sqrt s) * K₁ * D +
            (s ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ)) * K₂ * ε⁻¹ ^ 2) := by ring
      _ = _ := by rw [h1, h2]; field_simp
  · rw [hNdef]
    have h1 := sqrt_mul_rpow_neg_half hs0
    have h3 : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
    calc 4 * Real.sqrt s * (C * (Real.sqrt s * K₁ * D + s ^ (-(1 / 2) : ℝ) * K₂ * ε⁻¹ ^ 2))
        = 4 * C * ((Real.sqrt s * Real.sqrt s) * K₁ * D +
            (Real.sqrt s * s ^ (-(1 / 2) : ℝ)) * K₂ * ε⁻¹ ^ 2) := by ring
      _ = _ := by rw [h1, h3]; ring

end CGO

/-! ## Section 8: the remainder goes to zero (`ε = s^{-1/4}`) -/

section Rates

open Filter Topology

/-- The scale `ε(s) = s^{-1/4}`. -/
def kuScale (s : ℝ) : ℝ := s ^ (-(1 / 4) : ℝ)

theorem kuScale_pos {s : ℝ} (hs : 0 < s) : 0 < kuScale s := Real.rpow_pos_of_pos hs _

theorem kuScale_le_one {s : ℝ} (hs : 1 ≤ s) : kuScale s ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num)

theorem kuScale_inv_sq_div {s : ℝ} (hs : 0 < s) : (kuScale s)⁻¹ ^ 2 / s = s ^ (-(1 / 2) : ℝ) := by
  rw [kuScale, ← Real.rpow_neg hs.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hs.le,
    div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hs]
  norm_num

theorem tendsto_kuScale : Tendsto kuScale atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact kuScale_pos hs

/-- **The remainder bounds of `exists_cgo_ku` go to zero** along `s → ∞` with `ε = s^{-1/4}`,
once `‖A - A♯_ε‖_{L²} → 0` as `ε → 0⁺`: `‖r‖_{L²} → 0` and `s⁻¹ ‖∇r‖_{L²} → 0`. -/
theorem tendsto_cgo_bounds {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) (C K₁ K₂ : ℝ) :
    Tendsto (fun s ↦ C * (K₁ * f (kuScale s) + K₂ * ((kuScale s)⁻¹ ^ 2 / s))) atTop (𝓝 0) ∧
    Tendsto (fun s ↦ 4 * C * (s * K₁ * f (kuScale s) + K₂ * (kuScale s)⁻¹ ^ 2) / s) atTop
      (𝓝 0) := by
  have hf' : Tendsto (fun s ↦ f (kuScale s)) atTop (𝓝 0) := hf.comp tendsto_kuScale
  have hp : Tendsto (fun s : ℝ ↦ (kuScale s)⁻¹ ^ 2 / s) atTop (𝓝 0) := by
    refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [kuScale_inv_sq_div hs]
  have h1 : Tendsto (fun s ↦ C * (K₁ * f (kuScale s) + K₂ * ((kuScale s)⁻¹ ^ 2 / s))) atTop
      (𝓝 0) := by
    simpa using ((hf'.const_mul K₁).add (hp.const_mul K₂)).const_mul C
  refine ⟨h1, ?_⟩
  have h4 := h1.const_mul 4
  rw [mul_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  field_simp

end Rates

/-! ## Section 9: discharging the phase inputs (`BoundedMagneticCalderonPhase3D`) -/

section Discharge

open Filter Topology
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
  (mollR kuPhase kuPhase_spec contDiff_mollR norm_mollR_le exists_norm_pd_mollR_le
    hasCompactSupport_mollR tendsto_eLpNorm_mollR_sub memLp_two_of_isBddMagPot)

/-- `A♯ = A ⋆ ρ_ε` componentwise. -/
def kuMoll (ε : ℝ) (A : Fin 3 → R3 → ℂ) : Fin 3 → R3 → ℂ := fun j ↦ mollR ε (A j)

/-- **The phase inputs hold** for `A♯ = A ⋆ ρ_ε`, `Φ♯ = kuPhase ζ s ε A`, with one constant
depending only on the support radius `R₀`. -/
theorem exists_isKUPhaseData (R₀ : ℝ) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ (ζ : Fin 3 → ℂ) (s ε a : ℝ) (A : Fin 3 → R3 → ℂ),
      IsCRZeta ζ s → 0 < ε → ε ≤ 1 → (∀ j, IsBddMagPot R₀ (A j)) → (∀ j x, ‖A j x‖ ≤ a) →
      IsKUPhaseData ζ ε a Cp (kuMoll ε A) (kuPhase ζ s ε A) ∧
      ∀ j, MemLp (fun x ↦ A j x - kuMoll ε A j x) 2 volume := by
  obtain ⟨C, hC, hspec⟩ := kuPhase_spec R₀
  obtain ⟨Cm, hCm, hmoll⟩ := exists_norm_pd_mollR_le
  refine ⟨max C Cm, le_max_of_le_left hC, fun ζ s ε a A hζ hε hε1 hA hAa ↦ ?_⟩
  have hloc : ∀ j, LocallyIntegrable (A j) volume := fun j ↦ (hA j).1.locallyIntegrable le_top
  obtain ⟨hΦc, heq, hΦb, hdΦ, hddΦ⟩ := hspec ζ s ε a A hζ hε hε1 hloc (fun j ↦ (hA j).2) hAa
  have ha : 0 ≤ a := (norm_nonneg _).trans (hAa 0 0)
  have hεi : 0 ≤ ε⁻¹ := inv_nonneg.2 hε.le
  have hCle : C ≤ max C Cm := le_max_left _ _
  have hCmle : Cm ≤ max C Cm := le_max_right _ _
  refine ⟨⟨fun j ↦ contDiff_mollR ε (hloc j), fun j x ↦ norm_mollR_le ε (hloc j) (hAa j) x,
    fun j x ↦ (hmoll ε hε (A j) a (hloc j) (hAa j) x j j).1.trans (by gcongr), hΦc, heq,
    fun x ↦ (hΦb x).trans (by gcongr), fun x j ↦ (hdΦ x j).trans (by gcongr),
    fun x j k ↦ (hddΦ x j k).trans (by gcongr)⟩, fun j ↦ ?_⟩
  have h1 := memLp_two_of_isBddMagPot (hA j)
  have h2 : MemLp (mollR ε (A j)) 2 volume :=
    (contDiff_mollR ε (hloc j)).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_mollR hε (hA j).2)
  exact h1.sub h2

/-- `∑ⱼ ‖Aⱼ - A♯ⱼ‖_{L²} → 0` as `ε → 0⁺`. -/
theorem tendsto_kuMoll_defect {R₀ : ℝ} {A : Fin 3 → R3 → ℂ} (hA : ∀ j, IsBddMagPot R₀ (A j)) :
    Tendsto (fun ε ↦ ∑ j, (eLpNorm (fun x ↦ A j x - kuMoll ε A j x) 2 volume).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  have h : ∀ j : Fin 3, Tendsto (fun ε ↦ (eLpNorm (fun x ↦ A j x - kuMoll ε A j x) 2
      volume).toReal) (𝓝[>] 0) (𝓝 0) := fun j ↦ by
    have t := tendsto_eLpNorm_mollR_sub (by norm_num) (by norm_num)
      (memLp_two_of_isBddMagPot (hA j))
    have e : ∀ ε, eLpNorm (fun x ↦ A j x - kuMoll ε A j x) 2 volume =
        eLpNorm (mollR ε (A j) - A j) 2 volume := fun ε ↦ by
      rw [← eLpNorm_neg]; congr 1; funext x; simp [kuMoll]
    simp_rw [e]
    have t' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t
    simpa [Function.comp_def] using t'
  simpa using tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun j _ ↦ h j

/-- **Krupchyk–Uhlmann CGO solutions** (KU 2014 §4, bounded complex `A`, `n = 3`), with no
hypothesis beyond the potentials. For `R₀, R > 0`, `a, Q₀ ≥ 0` there are constants such that for
every CGO vector `ζ` of size `s ≥ S`, scale `0 < ε ≤ 1`, `Aⱼ ∈ L^∞` supported in `closedBall 0 R₀`
with `|Aⱼ| ≤ a`, and bounded `q`, there is `r ∈ H¹(ℝ³)` with `u = e^{-x·ζ}(χ e^{Φ♯} + r)` solving
`L_{A,q} u = 0` in `ball 0 R'` (`R' ≤ R`), `Φ♯ = kuPhase ζ s ε A`,
`‖r‖ ≤ C(K₁ δ(ε) + K₂ ε⁻²/s)`, `‖∇r‖ ≤ 4C(s K₁ δ(ε) + K₂ ε⁻²)`, `δ(ε) = ∑ⱼ ‖Aⱼ - Aⱼ ⋆ ρ_ε‖_{L²}`;
`δ(ε) → 0` (`tendsto_kuMoll_defect`), so with `ε = s^{-1/4}` the remainder is `o(1)` in
`H¹_scl` (`tendsto_cgo_bounds`). -/
theorem exists_kuCGO (R₀ R a Q₀ : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hQ : 0 ≤ Q₀) :
    ∃ C S K₁ K₂ : ℝ, 0 ≤ C ∧ 1 ≤ S ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (ζ : Fin 3 → ℂ) (s ε : ℝ), S ≤ s → IsCRZeta ζ s → 0 < ε → ε ≤ 1 →
      ∀ (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ), (∀ j, IsBddMagPot R₀ (A j)) → MemLp q ⊤ volume →
      (∀ j x, ‖A j x‖ ≤ a) → (∀ x, ‖q x‖ ≤ Q₀) →
      ∃ (r : L2) (G : Fin 3 → L2),
        ‖r‖ ≤ C * (K₁ * ∑ j, (eLpNorm (fun x ↦ A j x - kuMoll ε A j x) 2 volume).toReal +
          K₂ * (ε⁻¹ ^ 2 / s)) ∧
        (∀ j, ‖G j‖ ≤ 4 * C * (s * K₁ *
          ∑ j, (eLpNorm (fun x ↦ A j x - kuMoll ε A j x) 2 volume).toReal + K₂ * ε⁻¹ ^ 2)) ∧
        (∀ φ, IsTest φ → ∀ j, ∫ x, r x * pd j φ x = -∫ x, G j x * φ x) ∧
        ∀ R' : ℝ, R' ≤ R →
          IsMagSol R' A q (fun x ↦ ez (-ζ) x * (cgoAmp hR (kuPhase ζ s ε A) x + r x)) := by
  obtain ⟨Cp, hCp, hdata⟩ := exists_isKUPhaseData R₀
  obtain ⟨C, S, K₁, K₂, hC, hS, hK₁, hK₂, hcgo⟩ := exists_cgo_ku R a Q₀ Cp hR ha hQ hCp
  refine ⟨C, S, K₁, K₂, hC, hS, hK₁, hK₂, fun ζ s ε hs hζ hε hε1 A q hA hqm hAa hq ↦ ?_⟩
  obtain ⟨hP, hD⟩ := hdata ζ s ε a A hζ hε hε1 hA hAa
  exact hcgo ζ s ε hs hζ hε hε1 A (kuMoll ε A) q (kuPhase ζ s ε A) (fun j ↦ (hA j).1) hqm hAa hq
    hP hD

end Discharge

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D
