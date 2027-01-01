/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LocalInjectivity3D

/-! Axiom guards for `LocalInjectivity3D`, and interface checks: the 4f-D box hypotheses are used
in their own shape (`Iff.rfl`), and the coupling core and its threshold control are exercised. -/

namespace MathlibExtTest.Analysis.Scattering.LocalInjectivity3D

open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.ScatStarSolBoxNorms3D

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.coupling_core' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coupling_core

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.coupling_fails_at_threshold' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coupling_fails_at_threshold

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.BF_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BF_conj

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.clmKillsPotSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clmKillsPotSpace

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.normalKillsPot_of_kernelCoV' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalKillsPot_of_kernelCoV

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.step1_sol_killed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms step1_sol_killed

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.sub_solProj_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sub_solProj_mem

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.step3_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms step3_bound

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.steps34_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms steps34_zero

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.Launch.not_one_direction' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Launch.not_one_direction

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.inner_symD_eq_contrV' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_symD_eq_contrV

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.inner_smul_dsF' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_smul_dsF

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.integral_cutoff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.norm_contrV_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_contrV_le

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.memLp_contrV' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms memLp_contrV

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.divF_cutoff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms divF_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.step1_sol_killed_N' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms step1_sol_killed_N

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.BoxData.div_cutoff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoxData.div_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.ChartAt.p_zero_on_collar' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChartAt.p_zero_on_collar

/-- The coupling core at concrete numbers: `P ≤ (1/4) Z`, `Z ≤ 2 P` forces `P = 0`. -/
example (P Z : ℝ) (hP : 0 ≤ P) (h3 : P ≤ 1 / 4 * Z) (h4 : Z ≤ 2 * P) : P = 0 :=
  coupling_core (C := 1) (W := 4) hP (by norm_num) (by norm_num) h3 h4 (by norm_num)

/-- `StarSolBound` is 4f-D's `StarSolBoundOn` on each chart, unchanged. -/
example (K : ChartClass) (Bx : BoxSystem K) (Nt : NormalOps K) :
    StarSolBound K Bx Nt ↔ ∃ F₀ : ℝ, ∀ F, F₀ ≤ F → ∃ η₁ > 0, ∃ C δ₀ : ℝ, 0 < δ₀ ∧
      ∀ c : ChartAt K, c.η ≤ η₁ → ∀ fam, TrueFam K fam →
        StarSolBoundOn (Bx c F).B (fun u => ‖u‖) (Nt c F fam) (Bx c F).div
          (admSet c c.Ulat) C δ₀ :=
  Iff.rfl

/-- W1 (REVIEW_1784_SECOND): the cap height may depend on `F`. The old uniform form (one `η₁` for
every large `F`) implies the new one. -/
example (K : ChartClass) (Bx : BoxSystem K) (Nt : NormalOps K)
    (h : ∃ η₁ > 0, ∃ F₀ : ℝ, ∀ F, F₀ ≤ F → ∃ C δ₀ : ℝ, 0 < δ₀ ∧
      ∀ c : ChartAt K, c.η ≤ η₁ → ∀ fam, TrueFam K fam →
        StarSolBoundOn (Bx c F).B (fun u => ‖u‖) (Nt c F fam) (Bx c F).div
          (admSet c c.Ulat) C δ₀) : StarSolBound K Bx Nt := by
  obtain ⟨η₁, hη₁, F₀, h⟩ := h
  exact ⟨F₀, fun F hF => ⟨η₁, hη₁, h F hF⟩⟩

/-- S1 control: a true family is never launched in one direction only. -/
example (K : ChartClass) {ch : MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart}
    (fam : MathlibExt.Analysis.Scattering.ScatTensorDefs3D.CurveFamily ch)
    (h : TrueFam K fam) : ¬ ∃ e, ∀ z lam θ, fam.vel z lam θ 0 = e :=
  Launch.not_one_direction h.2.2.1

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.admSet_Ulat_zero_of_level' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms admSet_Ulat_zero_of_level

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.admSet_Ulat_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms admSet_Ulat_subset

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.BF_dsF_eq_zero_on' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BF_dsF_eq_zero_on

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivity3D.TrueFamAll.trueFam' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TrueFamAll.trueFam

/-- (c′) restatement (FAMILY_PLAN §2): the true family is geodesic on the region and escaping only
for launches in the support of the class's cutoff. -/
example (K : ChartClass) {ch : MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart}
    (fam : MathlibExt.Analysis.Scattering.ScatTensorDefs3D.CurveFamily ch) :
    TrueFam K fam ↔ IsGeodesicOn fam (Function.support K.χ) ch.region ∧
      EscapesOn fam (Function.support K.χ) ∧ Launch (K := K) fam ∧
        SingleArcOn fam (Function.support K.χ) ch.region :=
  Iff.rfl

/-- (c′): the data premise of `NormalKernelCoV` reads the transform only where `χ ≠ 0`. -/
example (K : ChartClass) (Nt : NormalOps K) :
    NormalKernelCoV K Nt ↔ ∃ F₀ : ℝ, ∀ F, F₀ ≤ F → ∃ η₁ > 0, ∀ c : ChartAt K, c.η ≤ η₁ →
      ∀ fam : MathlibExt.Analysis.Scattering.ScatTensorDefs3D.CurveFamily c.ch, TrueFam K fam →
      ∀ (u : c.ch.L2F K.r) (g : MathlibExt.Analysis.Scattering.ScatTensorDefs3D.E3 →
          MathlibExt.Analysis.Scattering.ScatTensorDefs3D.Sym6),
        (u : _ → _) =ᵐ[c.ch.measureF K.r] g →
        (∀ z lam θ, K.χ lam ≠ 0 → fam.BF F g z lam θ = 0) → Nt c F fam u = 0 :=
  Iff.rfl

/-- C1: the old `η`-first `NormalKernelCoV` (one `η₁` for every `F`) implies the new one. -/
example (K : ChartClass) (Nt : NormalOps K)
    (h : ∃ η₁ > 0, ∀ c : ChartAt K, c.η ≤ η₁ → ∀ F,
      ∀ fam : MathlibExt.Analysis.Scattering.ScatTensorDefs3D.CurveFamily c.ch, TrueFam K fam →
      ∀ (u : c.ch.L2F K.r) (g : MathlibExt.Analysis.Scattering.ScatTensorDefs3D.E3 →
          MathlibExt.Analysis.Scattering.ScatTensorDefs3D.Sym6),
        (u : _ → _) =ᵐ[c.ch.measureF K.r] g →
        (∀ z lam θ, K.χ lam ≠ 0 → fam.BF F g z lam θ = 0) → Nt c F fam u = 0) :
    NormalKernelCoV K Nt := by
  obtain ⟨η₁, hη₁, h⟩ := h
  exact ⟨0, fun F _ => ⟨η₁, hη₁, fun c hc => h c hc F⟩⟩

/-- C1: `NormalKillsPot` has the same quantifier order as the five inputs. -/
example (K : ChartClass) (Nt : NormalOps K) :
    NormalKillsPot K Nt ↔ ∃ F₀ : ℝ, ∀ F, F₀ ≤ F → ∃ η₁ > 0, ∀ c : ChartAt K, c.η ≤ η₁ →
      ∀ fam : MathlibExt.Analysis.Scattering.ScatTensorDefs3D.CurveFamily c.ch, TrueFam K fam →
      ∀ p ∈ c.ch.potSpace F K.r, Nt c F fam p = 0 :=
  Iff.rfl

/-- The class bound on the cutoff's support. -/
example (K : ChartClass) (lam : ℝ) (h : K.χ lam ≠ 0) : |lam| ≤ K.Λχ := K.χ_supp lam h

end MathlibExtTest.Analysis.Scattering.LocalInjectivity3D
