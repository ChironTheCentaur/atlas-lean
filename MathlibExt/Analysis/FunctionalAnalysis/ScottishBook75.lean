/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of Mazur's Scottish Book Problem 75

Proves `mazur75_refuted` on the real Banach space `BoundedContinuousFunction ℕ ℝ` (`ℓ^∞(ℕ)`): with
`L(x) = x 0`, `B(x, y) = - ∑' k, (1 / 2) ^ (k + 1) * x (k + 1) * y (k + 1)`, `c = 0`, `α = 1 / 2`,
and `R = {r_k | k ∈ ℕ}` where `r_k` takes the value `2 ^ (k + 1)` at indices `0` and `k + 1` and
`0` elsewhere, the inhomogeneous quadratic `W(x) = B(x, x) + L(x)` satisfies `|W(r_k + h)| ≤ 4` for
all `‖h‖ < 1`, whereas `W((1 / 2) • r_k) = 2 ^ (k + 1) / 4 → ∞`.
-/

@[expose] public section

namespace MathlibExt.Analysis.FunctionalAnalysis.ScottishBook75Wanted

/-- **Scottish Book Problem 75 (Mazur), general Banach-space form.** The claim that for every real
Banach space $E$, every set $R \subseteq E$, every continuous bilinear form $B$ on $E$, every
continuous linear functional $L$ on $E$, every constant $c \in \mathbb{R}$ and every real
$\alpha \ne 0$ the following holds for the continuous polynomial
$W(x) = B(x, x) + L(x) + c$ of degree at most two: if for some $\varepsilon > 0$ the values
$|W(x)|$ are bounded on the open $\varepsilon$-neighbourhood of $R$, that is, for the $x \in E$
with $\operatorname{dist}(x, r) < \varepsilon$ for some $r \in R$, then for some $\delta > 0$
the values $|W(x)|$ are bounded on the open $\delta$-neighbourhood of the scaled set
$\alpha R = \{\alpha r : r \in R\}$.

The linear and constant terms are essential: for a homogeneous quadratic $W(x) = B(x, x)$ the
identity $W(\alpha x) = \alpha^2 W(x)$ transports any such bound to the scaled set, so that case
is trivial, whereas Pestov's counterexample is inhomogeneous. -/
def ScottishBookProblem75Claim : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (R : Set E) (B : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] ℝ) (c α : ℝ), α ≠ 0 →
    (∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ,
      ∀ x : E, (∃ r ∈ R, dist x r < ε) → |B x x + L x + c| ≤ C) →
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ,
      ∀ x : E, (∃ r ∈ R, dist x (α • r) < δ) → |B x x + L x + c| ≤ C

private abbrev SeqSpace : Type := BoundedContinuousFunction ℕ ℝ

private theorem summable_half_succ : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
  simpa only [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)

private theorem tsum_half_succ : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
  simp only [pow_succ', tsum_mul_left, tsum_geometric_two]
  norm_num

private theorem norm_term_le (x y : SeqSpace) (k : ℕ) :
    ‖(1 / 2 : ℝ) ^ (k + 1) * x (k + 1) * y (k + 1)‖ ≤
      (1 / 2 : ℝ) ^ (k + 1) * (‖x‖ * ‖y‖) := by
  have hx : ‖x (k + 1)‖ ≤ ‖x‖ := BoundedContinuousFunction.norm_coe_le_norm x (k + 1)
  have hy : ‖y (k + 1)‖ ≤ ‖y‖ := BoundedContinuousFunction.norm_coe_le_norm y (k + 1)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (k + 1)),
    mul_assoc]
  gcongr

private theorem summable_term (x y : SeqSpace) :
    Summable fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * x (k + 1) * y (k + 1) :=
  Summable.of_norm_bounded (summable_half_succ.mul_right (‖x‖ * ‖y‖)) (norm_term_le x y)

private noncomputable def bilinFun (x y : SeqSpace) : ℝ :=
  - ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * x (k + 1) * y (k + 1)

private theorem bilinFun_symm (x y : SeqSpace) : bilinFun x y = bilinFun y x := by
  unfold bilinFun
  congr 1
  refine tsum_congr fun k => ?_
  ring

private noncomputable def bilinMap : SeqSpace →ₗ[ℝ] SeqSpace →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ bilinFun
    (fun x₁ x₂ y => by
      unfold bilinFun
      have h : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (x₁ + x₂) (k + 1) * y (k + 1)) =
          fun k => (1 / 2 : ℝ) ^ (k + 1) * x₁ (k + 1) * y (k + 1) +
            (1 / 2 : ℝ) ^ (k + 1) * x₂ (k + 1) * y (k + 1) := by
        funext k; simp only [FunLike.coe_add, Pi.add_apply]; ring
      rw [h, (summable_term x₁ y).tsum_add (summable_term x₂ y), neg_add])
    (fun c x y => by
      unfold bilinFun
      have h : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (c • x) (k + 1) * y (k + 1)) =
          fun k => c * ((1 / 2 : ℝ) ^ (k + 1) * x (k + 1) * y (k + 1)) := by
        funext k; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
      rw [h, tsum_mul_left, smul_eq_mul, mul_neg])
    (fun x y₁ y₂ => by
      unfold bilinFun
      have h : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * x (k + 1) * (y₁ + y₂) (k + 1)) =
          fun k => (1 / 2 : ℝ) ^ (k + 1) * x (k + 1) * y₁ (k + 1) +
            (1 / 2 : ℝ) ^ (k + 1) * x (k + 1) * y₂ (k + 1) := by
        funext k; simp only [FunLike.coe_add, Pi.add_apply]; ring
      rw [h, (summable_term x y₁).tsum_add (summable_term x y₂), neg_add])
    (fun c x y => by
      unfold bilinFun
      have h : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * x (k + 1) * (c • y) (k + 1)) =
          fun k => c * ((1 / 2 : ℝ) ^ (k + 1) * x (k + 1) * y (k + 1)) := by
        funext k; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
      rw [h, tsum_mul_left, smul_eq_mul, mul_neg])

private theorem norm_bilinMap_le (x y : SeqSpace) : ‖bilinMap x y‖ ≤ 1 * ‖x‖ * ‖y‖ := by
  change ‖- ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * x (k + 1) * y (k + 1)‖ ≤ 1 * ‖x‖ * ‖y‖
  rw [norm_neg]
  have hnorm_sum :
      Summable fun k : ℕ => ‖(1 / 2 : ℝ) ^ (k + 1) * x (k + 1) * y (k + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le x y)
      (summable_half_succ.mul_right _)
  calc ‖∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * x (k + 1) * y (k + 1)‖
      ≤ ∑' k : ℕ, ‖(1 / 2 : ℝ) ^ (k + 1) * x (k + 1) * y (k + 1)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (‖x‖ * ‖y‖) :=
        Summable.tsum_le_tsum (norm_term_le x y) hnorm_sum
          (summable_half_succ.mul_right _)
    _ = (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) * (‖x‖ * ‖y‖) := tsum_mul_right
    _ = 1 * ‖x‖ * ‖y‖ := by rw [tsum_half_succ]; ring

private noncomputable def counterB : SeqSpace →L[ℝ] SeqSpace →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ bilinMap 1 norm_bilinMap_le

private noncomputable def counterL : SeqSpace →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by simpa using BoundedContinuousFunction.norm_coe_le_norm x 0)

private noncomputable def rSeq (k : ℕ) : SeqSpace :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun j => if j = 0 ∨ j = k + 1 then (2 : ℝ) ^ (k + 1) else 0, continuous_of_discreteTopology⟩
    ((2 : ℝ) ^ (k + 1))
    (fun i j => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by positivity
      split_ifs <;> simp [abs_of_nonneg hpos])

private theorem counterB_rSeq_left (k : ℕ) (x : SeqSpace) :
    counterB (rSeq k) x = - x (k + 1) := by
  change - ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * (rSeq k) (j + 1) * x (j + 1) = - x (k + 1)
  congr 1
  rw [tsum_eq_single k]
  · have hr : (rSeq k) (k + 1) = (2 : ℝ) ^ (k + 1) := by
      simp [rSeq]
    rw [hr]
    have hmul : (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) = 1 := by
      rw [← mul_pow]; norm_num
    rw [hmul, one_mul]
  · intro j hj
    have hr : (rSeq k) (j + 1) = 0 := by simp [rSeq, hj]
    rw [hr, mul_zero, zero_mul]

private theorem counterB_rSeq_right (k : ℕ) (x : SeqSpace) :
    counterB x (rSeq k) = - x (k + 1) := by
  have hsymm : counterB x (rSeq k) = counterB (rSeq k) x := bilinFun_symm x (rSeq k)
  rw [hsymm, counterB_rSeq_left]

private theorem counterL_rSeq (k : ℕ) : counterL (rSeq k) = (2 : ℝ) ^ (k + 1) := by
  change (rSeq k) 0 = (2 : ℝ) ^ (k + 1)
  simp [rSeq]

/--
**Mazur's Scottish Book Problem 75 fails in general Banach spaces.** The Scottish Book Problem 75
claim is false: there are a real Banach space $E$, a set $R \subseteq E$, a continuous bilinear
form $B$ on $E$, a continuous linear functional $L$ on $E$, a constant $c \in \mathbb{R}$ and a
real $\alpha \ne 0$ such that, for $W(x) = B(x, x) + L(x) + c$, the values $|W(x)|$ are bounded
on some open $\varepsilon$-neighbourhood of $R$ with $\varepsilon > 0$ but unbounded on every
open $\delta$-neighbourhood of $\alpha R = \{\alpha r : r \in R\}$ with $\delta > 0$.

Source: S. Mazur, Problem 75 of the Scottish Book; refuted by
V. Pestov, whose counterexample to Problem 55 is a continuous
scalar-valued inhomogeneous 2-polynomial `W` on `ℓ²`, bounded on an
`ε`-neighbourhood of an unbounded set `R`, but unbounded on
`(1 / 2) R`, hence unbounded on every neighbourhood of `(1 / 2) R`
("Two 1935 questions of Mazur about polynomials in Banach spaces:
a counter-example", 1997, arXiv:funct-an/9705002). Plichko and
Zagorodnyuk gave an independent negative solution ("On automatic
continuity and three problems of 'The Scottish Book' concerning the
boundedness of polynomial functionals", J. Math. Anal. Appl. 220
(1998), 477–494). In the Euclidean case the statement is true, per
typescript Ad 75.
-/
theorem mazur75_refuted : ¬ ScottishBookProblem75Claim := by
  intro hclaim
  let R : Set SeqSpace := Set.range rSeq
  have hbd : ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ,
      ∀ x : SeqSpace, (∃ r ∈ R, dist x r < ε) → |counterB x x + counterL x + 0| ≤ C := by
    refine ⟨1, one_pos, 4, ?_⟩
    rintro x ⟨r, ⟨k, rfl⟩, hdist⟩
    set h : SeqSpace := x - rSeq k
    have hx : x = rSeq k + h := by simp [h]
    have hh : ‖h‖ < 1 := by simpa [h, dist_eq_norm] using hdist
    have hh0 : 0 ≤ ‖h‖ := norm_nonneg h
    have hexpand : counterB x x + counterL x + 0 = -2 * h (k + 1) + counterB h h + h 0 := by
      simp only [hx, map_add, add_apply, counterB_rSeq_left, counterB_rSeq_right, counterL_rSeq]
      have hr : (rSeq k) (k + 1) = (2 : ℝ) ^ (k + 1) := by simp [rSeq]
      rw [hr]
      change -(2 : ℝ) ^ (k + 1) + -h (k + 1) + (-h (k + 1) + counterB h h) +
        ((2 : ℝ) ^ (k + 1) + h 0) + 0 = _
      ring
    rw [hexpand]
    have h1 : |h (k + 1)| ≤ ‖h‖ := by
      simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm h (k + 1)
    have h2 : |h 0| ≤ ‖h‖ := by
      simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm h 0
    have h3 : |counterB h h| ≤ ‖h‖ * ‖h‖ := by
      rw [counterB, LinearMap.mkContinuous₂_apply]
      simpa [Real.norm_eq_abs, one_mul] using norm_bilinMap_le h h
    calc |-2 * h (k + 1) + counterB h h + h 0|
        ≤ |-2 * h (k + 1) + counterB h h| + |h 0| := abs_add_le _ _
      _ ≤ |-2 * h (k + 1)| + |counterB h h| + |h 0| := by
          linarith [abs_add_le (-2 * h (k + 1)) (counterB h h)]
      _ = 2 * |h (k + 1)| + |counterB h h| + |h 0| := by simp [abs_mul]
      _ ≤ 2 * ‖h‖ + ‖h‖ * ‖h‖ + ‖h‖ := by linarith
      _ ≤ 4 := by nlinarith
  obtain ⟨δ, hδ, C, hC⟩ :=
    hclaim SeqSpace R counterB counterL 0 (1 / 2) (by norm_num) hbd
  let k : ℕ := 2 * (⌈max C 0⌉₊ + 1) + 1
  have hmem : ∃ r ∈ R, dist ((1 / 2 : ℝ) • rSeq k) ((1 / 2 : ℝ) • r) < δ :=
    ⟨rSeq k, ⟨k, rfl⟩, by simpa using hδ⟩
  have hle := hC ((1 / 2 : ℝ) • rSeq k) hmem
  have hval : counterB ((1 / 2 : ℝ) • rSeq k) ((1 / 2 : ℝ) • rSeq k) +
      counterL ((1 / 2 : ℝ) • rSeq k) + 0 = (2 : ℝ) ^ (k - 1) := by
    simp only [map_smul, smul_apply, smul_eq_mul, counterB_rSeq_left, counterL_rSeq]
    have hr : (rSeq k) (k + 1) = (2 : ℝ) ^ (k + 1) := by simp [rSeq]
    rw [hr]
    have hk : k + 1 = (k - 1) + 2 := by dsimp only [k]; omega
    rw [hk, pow_add]
    ring
  rw [hval, abs_of_nonneg (by positivity)] at hle
  have hpow : ((k - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (k - 1) := by
    exact_mod_cast Nat.lt_two_pow_self (n := k - 1)
  have hC_le : C ≤ (⌈max C 0⌉₊ : ℝ) := (le_max_left C 0).trans (Nat.le_ceil _)
  have hk_ge : (⌈max C 0⌉₊ : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : ⌈max C 0⌉₊ < k - 1 := by dsimp only [k]; omega
    exact_mod_cast this
  linarith

end MathlibExt.Analysis.FunctionalAnalysis.ScottishBook75Wanted
