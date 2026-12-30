/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularMirrorKernel
public import Mathlib

/-!
# Tests for `Scaling.AngularMirrorKernel`

Axiom audits (standard axioms only), and checks that the kernels have the shape their consumers
need: the band hypothesis at order `2m + 2` of the agreed `mirror` input, the Hankel-kernel shape
of the smooth Gram realization, and Qiu's `K_α(A, x; B, y)` written out.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularMirrorKernel

open StatMech.Ising.Scaling.AngularInduction StatMech.Ising.Scaling.Law.SepBlock
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.Transfer
open Set
open scoped Real ComplexConjugate ComplexOrder

/--
info: 'StatMech.Ising.Scaling.AngularInduction.isPSDKernel_mirror' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isPSDKernel_mirror

/--
info: 'StatMech.Ising.Scaling.AngularInduction.osKernel_tentMono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms osKernel_tentMono

/--
info: 'StatMech.Ising.Scaling.AngularInduction.mirrorK_zero_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mirrorK_zero_nonneg

/--
info: 'StatMech.Ising.Scaling.AngularInduction.mirrorK_quarter_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mirrorK_quarter_nonneg

/--
info: 'StatMech.Ising.Scaling.AngularInduction.mirrorK_add_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mirrorK_add_quarter

/--
info: 'StatMech.Ising.Scaling.AngularInduction.mirrorG_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mirrorG_nonneg

/--
info: 'StatMech.Ising.Scaling.AngularInduction.mirrorK_sub_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mirrorK_sub_quarter

/--
info: 'StatMech.Ising.Scaling.AngularInduction.exists_rotConf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_rotConf

variable {d : ℕ} {i j : Fin d}

/-- The consumer's order: `BandSep` at `2m + 2` (the agreed `mirror` input) gives the positive
semidefinite Hankel kernel `G A B (x + y)` on lists of `m + 1` points. The conclusion is the
definition of a positive semidefinite complex kernel, unfolded, at `(A, x), (B, y)`. -/
theorem hankel_of_bandSep [StatMech.Ising.Scaling.MomentScales d]
    (hd : 2 < d) (hij : i ≠ j) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ)
    (hS : ∀ n, IsSepDensity hd n (S n)) (m : ℕ)
    (hb : BandSep (isingMoment hd) (coordRot hij) (2 * m + 2)) {r : ℝ} :
    ∀ (n : ℕ) (g : Fin n → RotConf i j r (m + 1) × Ioo (-r) r) (c : Fin n → ℂ),
      0 ≤ ∑ a, ∑ b, conj (c a) * c b *
        mirrorG i j (S _) (g a).1.1 (g b).1.1 (((g a).2 : ℝ) + (g b).2) :=
  mirrorG_nonneg hd hij (hS _) ((by omega : 2 * m + 2 = (m + 1) + (m + 1)) ▸ hb)

/-- Qiu's kernel written out, first slots: `R_α Θ R_x` acts on the points of `A`. -/
example (S : (Fin (1 + 1) → Fin d → ℝ) → ℝ) (α x y : ℝ) (a b : Fin d → ℝ) :
    mirrorK i j S α (fun _ => a) x (fun _ => b) y =
      S ![planeRot i j α ((coordReal i).τ (planeRot i j x a)),
        planeRot i j α (planeRot i j y b)] := by
  unfold mirrorK
  congr 1
  funext l
  fin_cases l <;> rfl

/-- The two-point case at one point: `S(Θ a, a) ≥ 0` for `a` in the open half-space. -/
example [StatMech.Ising.Scaling.MomentScales d]
    (hd : 2 < d) {S : (Fin (1 + 1) → Fin d → ℝ) → ℝ} (hS : IsSepDensity hd (1 + 1) S)
    {a : Fin d → ℝ} (ha : 0 < a i) :
    0 ≤ S (mirrorConf (coordReal i) (fun _ : Fin 1 => a) fun _ => a) := by
  have ha' : (fun _ : Fin 1 => a) ∈ HalfConf (coordReal i) 1 :=
    ⟨fun l l' h => absurd (Subsingleton.elim l l') h, fun _ => ha⟩
  simpa using (isPSDKernel_mirror hd (signedMirror_coord i) hS).2 1 (fun _ => ⟨_, ha'⟩) fun _ => 1

/-- `HalfConf` is inhabited (the positivity statements are not vacuous). -/
example : (fun _ : Fin 1 => (fun _ => 1 : Fin d → ℝ)) ∈ HalfConf (coordReal i) 1 :=
  ⟨fun l l' h => absurd (Subsingleton.elim l l') h, fun _ => one_pos⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularMirrorKernel
