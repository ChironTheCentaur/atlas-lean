/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA24RateIn3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA3Q3D

/-!
# The cutoffs of Theorem A, all at once (rung A2-4, final join)

Theorem A is **possibly new**; it is not called proved here (it still takes the named input (f)).

`exists_thmA_cutoffs` builds `θ, χ, ψ, ψ'` (radial `ContDiffBump`s, as Schwartz maps) satisfying
**every** hypothesis that `thmA_of_cutoffs_HQ` (A2's exports through the A3 swap-in
`unboundedMagStabThmA_of_a2`) and the frozen (f) theorem (`HQTheoremR`, verbatim
`FreezeF.HQTheorem`) put on them, in one statement, so the conditions are jointly satisfiable.
`unboundedMagStabThmA_of_HQ` then gives `UnboundedMagStabThmA` from `HQTheoremR` alone.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate SchwartzMap ContDiff
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The frozen (f) theorem, verbatim `FreezeF.HQTheorem` (`a2/d5c/f/F_HQ_FREEZE.lean`). -/
def HQTheoremR : Prop :=
  ∀ {s ε₀ : ℝ}, 1 / 3 < s → s < 1 → 0 ≤ ε₀ → ∀ {θ ψ : 𝓢(E3, ℂ)},
    (∀ x ∈ ball (0 : E3) (9 / 10), θ x = 1) → HasCompactSupport (ψ : E3 → ℂ) →
    tsupport (ψ : E3 → ℂ) ⊆ closedBall 0 1 → (∀ x, ‖ψ x‖ ≤ 1) → (∀ x, conj (ψ x) = ψ x) →
    (∀ x ∈ closedBall (0 : E3) (4 / 5), ψ x = 1) → UnboundedMagneticA24Export3D.HQStmtR s ε₀ θ ψ

/-- A real radial bump: `1` on `closedBall 0 a`, `0` from radius `b` on, values in `[0, 1]`. -/
theorem exists_bump {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ φ : 𝓢(E3, ℂ), (∀ x ∈ closedBall (0 : E3) a, φ x = 1) ∧ (∀ x : E3, b ≤ ‖x‖ → φ x = 0) ∧
      tsupport (φ : E3 → ℂ) ⊆ closedBall 0 b ∧ HasCompactSupport (φ : E3 → ℂ) ∧
      (∀ x, conj (φ x) = φ x) ∧ (∀ x, ‖φ x‖ ≤ 1) := by
  let f : ContDiffBump (0 : E3) := ⟨a, b, ha, hab⟩
  have hc : HasCompactSupport (fun x => ((f x : ℝ) : ℂ)) :=
    f.hasCompactSupport.comp_left Complex.ofReal_zero
  have hs : ContDiff ℝ ∞ (fun x => ((f x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp f.contDiff
  have e : (⇑(hc.toSchwartzMap hs) : E3 → ℂ) = fun x => ((f x : ℝ) : ℂ) := rfl
  refine ⟨hc.toSchwartzMap hs, fun x hx => ?_, fun x hx => ?_, ?_, hc, fun x => ?_, fun x => ?_⟩
  · rw [e]; simp only; rw [f.one_of_mem_closedBall hx, Complex.ofReal_one]
  · rw [e]; simp only
    rw [f.zero_of_le_dist (by simpa [dist_zero_right] using hx), Complex.ofReal_zero]
  · rw [e]
    exact (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero f).trans f.tsupport_eq.le
  · rw [e]; simp only [Complex.conj_ofReal]
  · rw [e]; simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg f.nonneg]
    exact f.le_one

theorem norm_pd_le (ψ : 𝓢(E3, ℂ)) (i : Fin 3) (x : E3) :
    ‖pd i (ψ : E3 → ℂ) x‖ ≤ SchwartzMap.seminorm ℝ 0 1 ψ := by
  unfold pd
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have h1 : ‖(EuclideanSpace.single i (1 : ℝ) : E3)‖ = 1 := by simp
  rw [h1, mul_one]
  have h := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ ψ 1 x
  rwa [norm_iteratedFDeriv_one] at h

/-- Theorem A from A2's exports through the A3 swap-in, given the cutoffs and (f). -/
theorem thmA_of_cutoffs_HQ (θ : 𝓢(E3, ℂ))
    {χ ψ ψ' : 𝓢(E3, ℂ)} (hχc : HasCompactSupport (χ : E3 → ℂ))
    (hχ1 : ∀ x ∈ closedBall (0 : E3) 2, χ x = 1) {Rχ : ℝ}
    (hχs : tsupport (χ : E3 → ℂ) ⊆ closedBall 0 Rχ) {Rθ : ℝ} (hθ0 : ∀ x : E3, Rθ ≤ ‖x‖ → θ x = 0)
    (hχθ : ∀ x ∈ ball (0 : E3) Rθ, χ x = 1) (hθ : ∀ x ∈ ball (0 : E3) 2, θ x = 1)
    (hψc : HasCompactSupport (ψ : E3 → ℂ)) (hψr : ∀ x, conj (ψ x) = ψ x) (hψ1 : ∀ x, ‖ψ x‖ ≤ 1)
    (hψs : tsupport (ψ : E3 → ℂ) ⊆ closedBall 0 1) (hψ0 : ∀ x : E3, 9 / 10 ≤ ‖x‖ → ψ x = 0)
    (hψh : ∀ x : E3, ‖x‖ ≤ 1 / 2 → ψ x = 1) {Bd : ℝ} (hψd : ∀ i x, ‖pd i (ψ : E3 → ℂ) x‖ ≤ Bd)
    (hψ'c : HasCompactSupport (ψ' : E3 → ℂ)) (hψ'1 : ∀ x ∈ ball (0 : E3) (9 / 10), ψ' x = 1)
    (hψ's : tsupport (ψ' : E3 → ℂ) ⊆ closedBall 0 1)
    (hHQ : ∀ s ε₀ : ℝ, 1 / 3 < s → s < 1 → 0 ≤ ε₀ →
      UnboundedMagneticA24Export3D.HQStmtR s ε₀ θ ψ) :
    UnboundedMagStabThmA := by
  exact UnboundedMagneticA3Q3D.unboundedMagStabThmA_of_a2 hθ (fun x hx => hθ0 x hx.le) (ψ.smooth ⊤)
    hψh (fun x hx => hψ0 x (by linarith)) hψ1 hψd
    (UnboundedMagneticA24RateIn3D.habA2Exports_of_HQ θ hχc hχ1 hχs hθ0 hχθ hψc hψr hψ1 hψs hψ0
      hψ'c hψ'1 hψ's hHQ)

/-- **All four cutoffs at once**, with every condition `thmA_of_cutoffs_HQ` and `HQTheoremR`
ask. -/
theorem exists_thmA_cutoffs : ∃ (θ χ ψ ψ' : 𝓢(E3, ℂ)) (Rχ Rθ Bd : ℝ),
    HasCompactSupport (χ : E3 → ℂ) ∧ (∀ x ∈ closedBall (0 : E3) 2, χ x = 1) ∧
    tsupport (χ : E3 → ℂ) ⊆ closedBall 0 Rχ ∧ (∀ x : E3, Rθ ≤ ‖x‖ → θ x = 0) ∧
    (∀ x ∈ ball (0 : E3) Rθ, χ x = 1) ∧ (∀ x ∈ ball (0 : E3) 2, θ x = 1) ∧
    HasCompactSupport (ψ : E3 → ℂ) ∧ (∀ x, conj (ψ x) = ψ x) ∧ (∀ x, ‖ψ x‖ ≤ 1) ∧
    tsupport (ψ : E3 → ℂ) ⊆ closedBall 0 1 ∧ (∀ x : E3, 9 / 10 ≤ ‖x‖ → ψ x = 0) ∧
    (∀ x : E3, ‖x‖ ≤ 1 / 2 → ψ x = 1) ∧ (∀ i x, ‖pd i (ψ : E3 → ℂ) x‖ ≤ Bd) ∧
    HasCompactSupport (ψ' : E3 → ℂ) ∧ (∀ x ∈ ball (0 : E3) (9 / 10), ψ' x = 1) ∧
    tsupport (ψ' : E3 → ℂ) ⊆ closedBall 0 1 ∧
    (∀ x ∈ ball (0 : E3) (9 / 10), θ x = 1) ∧ (∀ x ∈ closedBall (0 : E3) (4 / 5), ψ x = 1) := by
  obtain ⟨θ, hθ1, hθ0, -, -, -, -⟩ := exists_bump (a := 2) (b := 3) (by norm_num) (by norm_num)
  obtain ⟨χ, hχ1, -, hχs, hχc, -, -⟩ := exists_bump (a := 3) (b := 4) (by norm_num) (by norm_num)
  obtain ⟨ψ, hψ1, hψ0, hψs, hψc, hψr, hψb⟩ :=
    exists_bump (a := 4 / 5) (b := 17 / 20) (by norm_num) (by norm_num)
  obtain ⟨ψ', hψ'1, -, hψ's, hψ'c, -, -⟩ :=
    exists_bump (a := 9 / 10) (b := 1) (by norm_num) (by norm_num)
  have hb : ∀ {r R : ℝ} {x : E3}, r ≤ R → x ∈ ball (0 : E3) r → x ∈ closedBall (0 : E3) R :=
    fun h hx => ball_subset_closedBall (ball_subset_ball h hx)
  refine ⟨θ, χ, ψ, ψ', 4, 3, SchwartzMap.seminorm ℝ 0 1 ψ, hχc,
    fun x hx => hχ1 x (closedBall_subset_closedBall (by norm_num) hx), hχs, hθ0,
    fun x hx => hχ1 x (ball_subset_closedBall hx), fun x hx => hθ1 x (ball_subset_closedBall hx),
    hψc, hψr, hψb, hψs.trans (closedBall_subset_closedBall (by norm_num)),
    fun x hx => hψ0 x (by linarith), fun x hx => hψ1 x (by
      rw [mem_closedBall_zero_iff]; linarith), norm_pd_le ψ, hψ'c,
    fun x hx => hψ'1 x (ball_subset_closedBall hx), hψ's,
    fun x hx => hθ1 x (hb (by norm_num) hx), hψ1⟩

/-- **The final join**: Theorem A from the frozen (f) theorem alone. (f) is proved by another
thread; until its patches land this is a statement with one named input. -/
theorem unboundedMagStabThmA_of_HQ (hF : HQTheoremR) : UnboundedMagStabThmA := by
  obtain ⟨θ, χ, ψ, ψ', Rχ, Rθ, Bd, hχc, hχ1, hχs, hθ0, hχθ, hθ, hψc, hψr, hψ1, hψs, hψ0, hψh,
    hψd, hψ'c, hψ'1, hψ's, hθ9, hψ45⟩ := exists_thmA_cutoffs
  exact thmA_of_cutoffs_HQ θ hχc hχ1 hχs hθ0 hχθ hθ hψc hψr hψ1 hψs hψ0 hψh hψd hψ'c hψ'1 hψ's
    fun s ε₀ hs hs1 hε₀ => hF hs hs1 hε₀ hθ9 hψc hψs hψ1 hψr hψ45

end MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D
