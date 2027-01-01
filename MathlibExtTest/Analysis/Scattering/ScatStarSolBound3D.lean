/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScatStarSolBound3D

/-!
# Tests for the 4f-D wrapper (`ScatStarSolBoxNorms3D`, `ScatStarSolBound3D`)
-/

open MathlibExt.Analysis.Scattering.ScatStarSolBoxNorms3D
open MathlibExt.Analysis.Scattering.ScatStarSolBound3D
open scoped ENNReal

/-! ## The statement, by definition (BRIEF_5D `StarSolBound`, INTERFACE_4F ruling 6.1) -/

example {ι V W : Type*} (B : BoxNorms ι V W) (nrm : V → ℝ) (N : V → V) (δF : V → W)
    (adm : ℝ → Set V) (C δ₀ : ℝ) :
    StarSolBoundOn B nrm N δF adm C δ₀ ↔
      ∀ u ∈ adm δ₀, ENNReal.ofReal (nrm u) ≤ ENNReal.ofReal C *
        ((∑' j, ENNReal.ofReal (B.h1 j (B.cut j (N u))) ^ 2) ^ (1 / 2 : ℝ) +
          (∑' j, ENNReal.ofReal (B.hm1 j (B.cutW j (δF u))) ^ 2) ^ (1 / 2 : ℝ)) :=
  Iff.rfl

example {ι V W : Type*} (B : BoxNorms ι V W) (nrm : V → ℝ) (N : V → V) (CU : ℝ) :
    NormalUpperBoundOn B nrm N CU ↔
      ∀ u, (∑' j, ENNReal.ofReal (B.h1 j (B.cut j (N u))) ^ 2) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal CU * ENNReal.ofReal (nrm u) :=
  Iff.rfl

/-! ## Non-vacuity: one box on `ℝ`, `N = 0`; the `δ_F` term is load-bearing -/

/-- One box, identity cut-offs, absolute values as norms. -/
noncomputable def oneBox : BoxNorms Unit ℝ ℝ where
  cut _ := id
  cutW _ := id
  h1 _ v := |v|
  hm1 _ w := |w|
  h1_nonneg _ _ := abs_nonneg _
  hm1_nonneg _ _ := abs_nonneg _

lemma oneBox_hm1Box (g : ℝ) : oneBox.hm1Box g = ENNReal.ofReal |g| := by
  rw [BoxNorms.hm1Box, BoxNorms.hm1BoxSq, tsum_fintype, Fintype.sum_unique]
  simp only [oneBox, id]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

lemma oneBox_h1Box (g : ℝ) : oneBox.h1Box g = ENNReal.ofReal |g| := by
  rw [BoxNorms.h1Box, BoxNorms.h1BoxSq, tsum_fintype, Fintype.sum_unique]
  simp only [oneBox, id]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- With `δ_F = id` the bound holds with `C = 1`. -/
example : StarSolBoundOn oneBox (fun u => |u|) (fun _ => 0) id (fun _ => Set.univ) 1 0 := by
  intro u _
  rw [oneBox_h1Box, oneBox_hm1Box]; simp

/-- **Control (gradient-field plant).** With `N u = 0` and the `δ_F` term removed (`δ_F = 0`),
the bound fails for every `C`: the divergence norm cannot be dropped. -/
example (C : ℝ) :
    ¬ StarSolBoundOn oneBox (fun u => |u|) (fun _ => 0) (fun _ => 0) (fun _ => Set.univ) C 0 := by
  intro h
  have := h 1 (Set.mem_univ _)
  rw [oneBox_h1Box, oneBox_hm1Box] at this
  simp at this

/-- `NormalFreezeAll` is `NormalFreeze` on every finite sub-cover. -/
example {ι : Type*} (C R : ℝ) (x N n : ι → ℝ) (h : NormalFreezeAll C R x N n) (s : Finset ι) :
    MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D.NormalFreeze s C R x N n :=
  (normalFreezeAll_iff C R x N n).1 h s

/-- The threshold is explicit: `R₀′ = C_*(5 √M (K + K_d) + 3 C_o) + 1 = 6` at `C_* = M = K = 1`. -/
example : solR0 1 1 1 0 0 = 6 := by unfold solR0; norm_num

/-! ## `HZeroOn` takes an `ℝ≥0∞`-valued `L²` norm (REVIEW_1713): divergences that are not `L²`
get `l2 = ∞`, and then the bound holds with nothing to prove. -/

example {ι V W : Type*} (B : BoxNorms ι V W) (Λ F : ℝ) (l2 : W → ℝ≥0∞) :
    HZeroOn B Λ F l2 ↔ ∀ g, B.hm1Box g ≤ ENNReal.ofReal (Real.sqrt Λ / F) * l2 g :=
  Iff.rfl

example {ι V W : Type*} (B : BoxNorms ι V W) : HZeroOn B 1 1 (fun _ => ⊤) := by
  intro g
  simp

/-! ## Axioms -/

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarSolBound3D.absorb_sol_assembly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms absorb_sol_assembly

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarSolBound3D.absorb_core_sol_tsum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms absorb_core_sol_tsum

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarSolBound3D.starSolBoundOn_of_boxes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms starSolBoundOn_of_boxes

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarSolBound3D.sol_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sol_small

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarSolBound3D.sol_small_fails_below_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sol_small_fails_below_threshold

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarSolBound3D.sol_assembly_fails_below_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sol_assembly_fails_below_threshold
