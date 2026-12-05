/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# Porosity of the middle-thirds Cantor set

A. Cohen (Annals of Math. 202 (2025)) proves a fractal uncertainty principle in `ℝᵈ` for sets
that are `ν`-porous on balls (the physical side) and `ν`-porous on lines (the frequency side).
This file checks those hypotheses for the middle-thirds Cantor set `C = cantorSet ⊆ [0, 1]`,
embedded in `ℝ¹ = EuclideanSpace ℝ (Fin 1)`, with an explicit constant, and shows that the
constant `1/6` does not work.

The predicates `PorousOnBalls`, `PorousOnLines`, `cube` and the statement
`CohenFUPStatement` are copied verbatim from `WantedExt/Analysis/FractalUncertaintyWanted.lean`
(the `theorem_1_1` body), since `MathlibExt` does not import `WantedExt`.

## Main results

* `cantorSet_porous`: for `0 < R < 3` and `y ∈ ℝ` there is `x` with `|x - y| ≤ R/2` and
  `dist(x, C) > R/18`.
* `cantorLine_porousOnBalls`, `cantorLine_porousOnLines`: the scaled copy `s · C ⊆ ℝ¹` is
  `1/18`-porous on balls and on lines at every scale in `(0, 3s)`.
* `cantorLine_not_porousOnBalls`: for every `ν ≥ 1/8` and `α₀ < 4/9 < α₁`, `C` is not
  `ν`-porous on balls from `α₀` to `α₁` (witness `y = 1/6`, `R = 4/9`); in particular the
  constant `1/6` fails. Numerically the optimal constant is `1/8`.
* `middleThirds_fup_of_cohen`: Cohen's Theorem 1.1 in dimension one implies a fractal
  uncertainty bound `‖1_C f‖₂ ≤ C h^β ‖f‖₂` for every `f ∈ L²(ℝ)` whose Fourier transform is
  supported in `h⁻¹ · C`, `0 < h < 1/100`.
-/

@[expose] public section

open Set Metric MeasureTheory FourierTransform

namespace MathlibExt.Analysis.Fourier.MiddleThirdsPorosity

/-! ### The one-dimensional statement -/


/-- **Self-similar splitting.** Every point `c` of the middle-thirds Cantor set `C` is `c'/3` or
`(2 + c')/3` for some `c' ∈ C`. -/
theorem cantorSet_mem_cases {c : ℝ} (hc : c ∈ cantorSet) :
    (∃ c' ∈ cantorSet, c = c' / 3) ∨ (∃ c' ∈ cantorSet, c = (2 + c') / 3) := by
  rw [cantorSet_eq_union_halves] at hc
  rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
  · exact Or.inl ⟨c', hc', rfl⟩
  · exact Or.inr ⟨c', hc', rfl⟩

/-- **Unit interval.** Every point `c` of the Cantor set satisfies `0 ≤ c ≤ 1`. -/
theorem cantorSet_mem_Icc {c : ℝ} (hc : c ∈ cantorSet) : 0 ≤ c ∧ c ≤ 1 :=
  cantorSet_subset_unitInterval hc

/-- **Middle gap.** Every point `c` of the Cantor set satisfies `c ≤ 1/3` or `2/3 ≤ c`: the open
middle third `(1/3, 2/3)` misses `C`. -/
theorem cantorSet_le_or_ge {c : ℝ} (hc : c ∈ cantorSet) : c ≤ 1 / 3 ∨ 2 / 3 ≤ c := by
  rcases cantorSet_mem_cases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
  · have := cantorSet_mem_Icc hc'; left; linarith
  · have := cantorSet_mem_Icc hc'; right; linarith

/-- Large scales `1 ≤ R < 3`: one of `1/2`, `y - R/2`, `y + R/2` works. -/
private theorem porous_base {R : ℝ} (h1 : 1 ≤ R) (h3 : R < 3) (y : ℝ) :
    ∃ x, |x - y| ≤ R / 2 ∧ ∀ c ∈ cantorSet, R / 18 < |x - c| := by
  by_cases hm : |1 / 2 - y| ≤ R / 2
  · refine ⟨1 / 2, hm, fun c hc => ?_⟩
    rcases cantorSet_le_or_ge hc with h | h
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  · have hne : y - 1 / 2 ≠ 0 := by
      intro h; apply hm; rw [abs_le]; constructor <;> linarith
    rcases lt_or_gt_of_ne hne with hy | hy
    · have hy' : y < 1 / 2 - R / 2 := by
        by_contra hh; apply hm; rw [abs_le]; constructor <;> linarith
      refine ⟨y - R / 2, by rw [abs_le]; constructor <;> linarith, fun c hc => ?_⟩
      have := (cantorSet_mem_Icc hc).1
      rw [abs_of_neg (by linarith)]; linarith
    · have hy' : 1 / 2 + R / 2 < y := by
        by_contra hh; apply hm; rw [abs_le]; constructor <;> linarith
      refine ⟨y + R / 2, by rw [abs_le]; constructor <;> linarith, fun c hc => ?_⟩
      have := (cantorSet_mem_Icc hc).2
      rw [abs_of_pos (by linarith)]; linarith

/-- Self-similar step: a witness at scale `3R` for `3y` (or `3y - 2`) gives one at scale `R`,
except when the window reaches into the middle gap, where a point of the gap is used. -/
private theorem porous_step {R : ℝ} (h0 : 0 < R) (h1 : R < 1)
    (H : ∀ y', ∃ x', |x' - y'| ≤ 3 * R / 2 ∧ ∀ c ∈ cantorSet, 3 * R / 18 < |x' - c|) (y : ℝ) :
    ∃ x, |x - y| ≤ R / 2 ∧ ∀ c ∈ cantorSet, R / 18 < |x - c| := by
  -- case 1: far outside [0,1]
  by_cases hA : y + R / 2 < 0 ∨ 1 < y - R / 2
  · refine ⟨y, by simp; linarith, fun c hc => ?_⟩
    have := cantorSet_mem_Icc hc
    rcases hA with hA | hA
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  push Not at hA
  by_cases hB : 1 / 3 < y - R / 2 ∧ y + R / 2 < 2 / 3
  · refine ⟨y, by simp; linarith, fun c hc => ?_⟩
    rcases cantorSet_le_or_ge hc with h | h
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  by_cases hC : y - R / 2 ≤ 1 / 3
  · by_cases hC' : 1 / 3 + R / 9 ≤ y + R / 2
    · refine ⟨min (y + R / 2) (1 / 2), ?_, fun c hc => ?_⟩
      · rw [abs_le]; constructor
        · rcases min_cases (y + R / 2) (1 / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
        · have := min_le_left (y + R / 2) (1 / 2); linarith
      · have hlo : 1 / 3 + R / 9 ≤ min (y + R / 2) (1 / 2) := le_min hC' (by linarith)
        have hhi := min_le_right (y + R / 2) (1 / 2)
        rcases cantorSet_le_or_ge hc with h | h
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
    · push Not at hC'
      obtain ⟨x', hx', hfar⟩ := H (3 * y)
      refine ⟨x' / 3, ?_, fun c hc => ?_⟩
      · rw [abs_le] at hx' ⊢; constructor <;> linarith
      · rcases cantorSet_mem_cases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
        · have := hfar c' hc'
          rw [show x' / 3 - c' / 3 = (x' - c') / 3 by ring, abs_div,
            abs_of_pos (by norm_num : (0:ℝ) < 3)]
          linarith
        · have := cantorSet_mem_Icc hc'
          have : x' / 3 ≤ y + R / 2 := by rw [abs_le] at hx'; linarith
          rw [abs_of_neg (by linarith)]; linarith
  · push Not at hC
    have hD : 2 / 3 ≤ y + R / 2 := by
      by_contra hh; push Not at hh; exact hB ⟨hC, hh⟩
    by_cases hD' : y - R / 2 ≤ 2 / 3 - R / 9
    · refine ⟨max (y - R / 2) (1 / 2), ?_, fun c hc => ?_⟩
      · rw [abs_le]; constructor
        · have := le_max_left (y - R / 2) (1 / 2); linarith
        · rcases max_cases (y - R / 2) (1 / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
      · have hhi : max (y - R / 2) (1 / 2) ≤ 2 / 3 - R / 9 := max_le hD' (by linarith)
        have hlo := le_max_right (y - R / 2) (1 / 2)
        rcases cantorSet_le_or_ge hc with h | h
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
    · push Not at hD'
      obtain ⟨x', hx', hfar⟩ := H (3 * y - 2)
      refine ⟨(2 + x') / 3, ?_, fun c hc => ?_⟩
      · rw [abs_le] at hx' ⊢; constructor <;> linarith
      · rcases cantorSet_mem_cases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
        · have := cantorSet_mem_Icc hc'
          have : y - R / 2 ≤ (2 + x') / 3 := by rw [abs_le] at hx'; linarith
          rw [abs_of_pos (by linarith)]; linarith
        · have := hfar c' hc'
          rw [show (2 + x') / 3 - (2 + c') / 3 = (x' - c') / 3 by ring, abs_div,
            abs_of_pos (by norm_num : (0:ℝ) < 3)]
          linarith

/-- **Porosity of the middle-thirds Cantor set (one-dimensional form).** For every scale
`0 < R < 3` and every `y ∈ ℝ` there is `x` with `|x - y| ≤ R/2` and `|x - c| > R/18` for every
`c ∈ C`. Proof: induction on the number of triadic rescalings needed to reach `R ≥ 1`. -/
theorem cantorSet_porous {R : ℝ} (h0 : 0 < R) (h3 : R < 3) (y : ℝ) :
    ∃ x, |x - y| ≤ R / 2 ∧ ∀ c ∈ cantorSet, R / 18 < |x - c| := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / R) (by norm_num : (1:ℝ) < 3)
  induction n generalizing R y with
  | zero =>
    have : 1 ≤ R := by
      rw [pow_zero, div_lt_one h0] at hn; linarith
    exact porous_base this h3 y
  | succ n ih =>
    by_cases h1 : 1 ≤ R
    · exact porous_base h1 h3 y
    push Not at h1
    refine porous_step h0 h1 (fun y' => ?_) y
    have := ih (R := 3 * R) (by positivity) (by linarith) y' (by
      rw [pow_succ] at hn
      rw [div_lt_iff₀ (by positivity)] at hn ⊢
      linarith)
    simpa [mul_div_assoc] using this


/-- **Scaled porosity on `ℝ`.** For `s > 0`, `0 < R < 3s` and `y ∈ ℝ` there is `x` with
`|x - y| ≤ R/2` and `|x - p| > R/18` for every `p` with `s⁻¹ p ∈ C`. -/
theorem cantorSet_porous_scaled {s R : ℝ} (hs : 0 < s) (h0 : 0 < R) (h3 : R < 3 * s) (y : ℝ) :
    ∃ x, |x - y| ≤ R / 2 ∧ ∀ p, s⁻¹ * p ∈ cantorSet → R / 18 < |x - p| := by
  obtain ⟨x, hx, hfar⟩ := cantorSet_porous (R := R / s) (by positivity)
    (by rw [div_lt_iff₀ hs]; linarith) (s⁻¹ * y)
  refine ⟨s * x, ?_, fun p hp => ?_⟩
  · have e : s * x - y = s * (x - s⁻¹ * y) := by field_simp
    rw [e, abs_mul, abs_of_pos hs]
    calc s * |x - s⁻¹ * y| ≤ s * (R / s / 2) := by gcongr
      _ = R / 2 := by field_simp
  · have h := hfar _ hp
    have e : s * x - p = s * (x - s⁻¹ * p) := by field_simp
    rw [e, abs_mul, abs_of_pos hs]
    calc R / 18 = s * (R / s / 18) := by field_simp
      _ < s * |x - s⁻¹ * p| := by gcongr

/-! ### Cohen's porosity predicates (copied from `FractalUncertaintyWanted`) -/

/-- **Porosity on balls.** Let $d$ be a natural number and let $\nu$, $\alpha_0$ and $\alpha_1$ be
real numbers. A set $X$ in the Euclidean space $\mathbb{R}^d$ is $\nu$-porous on balls from scales
$\alpha_0$ to $\alpha_1$ if for every $y \in \mathbb{R}^d$ and every $R$ with
$\alpha_0 < R < \alpha_1$, the closed ball of radius $R/2$ about $y$ contains a point $x$ such that
the closed ball of radius $\nu R$ about $x$ is disjoint from $X$. -/
def PorousOnBalls {d : ℕ} (ν α₀ α₁ : ℝ) (X : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ y, ∀ R ∈ Set.Ioo α₀ α₁, ∃ x ∈ closedBall y (R / 2), closedBall x (ν * R) ∩ X = ∅

/-- **Porosity on lines.** Let $d$ be a natural number and let $\nu$, $\alpha_0$ and $\alpha_1$ be
real numbers. A set $X$ in the Euclidean space $\mathbb{R}^d$ is $\nu$-porous on lines from scales
$\alpha_0$ to $\alpha_1$ if for every $R$ with $\alpha_0 < R < \alpha_1$ and all points
$y_1, y_2 \in \mathbb{R}^d$ at distance $R$, the closed segment from $y_1$ to $y_2$ contains a point
$x$ such that the closed ball of radius $\nu R$ about $x$ is disjoint from $X$. -/
def PorousOnLines {d : ℕ} (ν α₀ α₁ : ℝ) (X : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ (R : ℝ), R ∈ Set.Ioo α₀ α₁ → ∀ (y₁ y₂ : EuclideanSpace ℝ (Fin d)), dist y₁ y₂ = R →
    ∃ x ∈ segment ℝ y₁ y₂, closedBall x (ν * R) ∩ X = ∅

/-- **Closed cubes in Euclidean space.** Let $d$ be a natural number. For real numbers $a$ and $b$,
the cube $[a,b]^d$ is the set of points $x$ of the Euclidean space $\mathbb{R}^d$ with
$a \le x_i \le b$ for every coordinate $i$. -/
noncomputable abbrev cube {d : ℕ} (a b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  EuclideanSpace.equiv (Fin d) ℝ ⁻¹' Set.univ.pi fun _ ↦ Set.Icc a b

/-- **Cohen's fractal uncertainty principle (statement).** The body of `theorem_1_1` in
`WantedExt/Analysis/FractalUncertaintyWanted.lean` (A. Cohen, Annals of Math. 202 (2025),
Theorem 1.1), for a fixed dimension `d`. Not proved here; used as a hypothesis. -/
def CohenFUPStatement (d : ℕ) : Prop :=
  ∀ (ν : ℝ) (_hν₀ : 0 < ν),
    ∃ (β C : ℝ), β > 0 ∧ C > 0 ∧ ∀ (h : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d)))
      (_hX : MeasurableSet X) (_hY : MeasurableSet Y), h ∈ Set.Ioo 0 (1 / 100) →
        X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X → Y ⊆ cube (-h⁻¹) h⁻¹ →
          PorousOnLines ν 1 h⁻¹ Y → ∀ (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
            (𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) =ᵐ[volume.restrict Yᶜ] 0 →
            (eLpNorm (X.indicator f) 2).toReal ≤ C * h ^ β * ‖f‖

theorem PorousOnBalls.mono {d : ℕ} {ν α₀ α₁ β₀ β₁ : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : PorousOnBalls ν α₀ α₁ X) (h₀ : α₀ ≤ β₀) (h₁ : β₁ ≤ α₁) : PorousOnBalls ν β₀ β₁ X :=
  fun y R hR => hX y R ⟨h₀.trans_lt hR.1, hR.2.trans_le h₁⟩

theorem PorousOnLines.mono {d : ℕ} {ν α₀ α₁ β₀ β₁ : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : PorousOnLines ν α₀ α₁ X) (h₀ : α₀ ≤ β₀) (h₁ : β₁ ≤ α₁) : PorousOnLines ν β₀ β₁ X :=
  fun R hR => hX R ⟨h₀.trans_lt hR.1, hR.2.trans_le h₁⟩

/-! ### The Cantor set in `ℝ¹` -/

/-- **Scaled Cantor set in `ℝ¹`.** For `s ∈ ℝ`, the set of `p ∈ EuclideanSpace ℝ (Fin 1)` with
`s⁻¹ p₀ ∈ C`; for `s > 0` this is `s · C`. -/
def cantorLine (s : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) := {p | s⁻¹ * p 0 ∈ cantorSet}

theorem dist_fin_one (p q : EuclideanSpace ℝ (Fin 1)) : dist p q = |p 0 - q 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.dist_eq, abs_abs]

theorem isClosed_cantorLine (s : ℝ) : IsClosed (cantorLine s) :=
  isClosed_cantorSet.preimage (by fun_prop)

theorem measurableSet_cantorLine (s : ℝ) : MeasurableSet (cantorLine s) :=
  (isClosed_cantorLine s).measurableSet

/-- For `s > 0`, `s · C ⊆ [0, s] ⊆ [-s, s]`. -/
theorem cantorLine_subset_cube {s : ℝ} (hs : 0 < s) : cantorLine s ⊆ cube (-s) s := by
  intro p hp
  simp only [Set.mem_preimage, Set.mem_univ_pi]
  intro i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have h := cantorSet_mem_Icc hp
  have e : p 0 = s * (s⁻¹ * p 0) := by field_simp
  have h0 : 0 ≤ p 0 := by rw [e]; exact mul_nonneg hs.le h.1
  have h1 : p 0 ≤ s := by rw [e]; nlinarith [h.2]
  exact ⟨by simp; linarith, by simpa using h1⟩

/-- A ball around `x` of radius `R/18` misses `cantorLine s` once `|x₀ - p| > R/18` for every
`p` with `s⁻¹ p ∈ C`. -/
theorem closedBall_inter_cantorLine_eq_empty {s r : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hx : ∀ p, s⁻¹ * p ∈ cantorSet → r < |x 0 - p|) : closedBall x r ∩ cantorLine s = ∅ := by
  ext q
  simp only [Set.mem_inter_iff, mem_closedBall, Set.mem_empty_iff_false, iff_false, not_and]
  intro hq hqC
  have := hx (q 0) hqC
  rw [dist_fin_one, abs_sub_comm] at hq
  linarith

/-- **Porosity on balls.** For `s > 0` the set `s · C ⊆ ℝ¹` is `1/18`-porous on balls at every
scale in `(0, 3s)`. -/
theorem cantorLine_porousOnBalls {s : ℝ} (hs : 0 < s) :
    PorousOnBalls (1 / 18) 0 (3 * s) (cantorLine s) := by
  intro y R hR
  obtain ⟨x, hx, hfar⟩ := cantorSet_porous_scaled hs hR.1 hR.2 (y 0)
  refine ⟨EuclideanSpace.single 0 x, ?_, closedBall_inter_cantorLine_eq_empty ?_⟩
  · rw [mem_closedBall, dist_fin_one]; simpa using hx
  · intro p hp; have := hfar p hp; simp only [Fin.isValue, PiLp.single_apply, ite_true]; linarith

/-- **Porosity on lines.** For `s > 0` the set `s · C ⊆ ℝ¹` is `1/18`-porous on lines at every
scale in `(0, 3s)`. -/
theorem cantorLine_porousOnLines {s : ℝ} (hs : 0 < s) :
    PorousOnLines (1 / 18) 0 (3 * s) (cantorLine s) := by
  intro R hR y₁ y₂ hd
  rw [dist_fin_one, abs_sub_comm] at hd
  set a := y₁ 0
  set b := y₂ 0
  obtain ⟨x, hx, hfar⟩ := cantorSet_porous_scaled hs hR.1 hR.2 ((a + b) / 2)
  have hab : b - a ≠ 0 := by intro h; rw [h, abs_zero] at hd; linarith [hR.1]
  set t := (x - a) / (b - a)
  have hxt : a + t * (b - a) = x := by simp only [t]; field_simp; ring
  have ht : 0 ≤ t ∧ t ≤ 1 := by
    rw [abs_le] at hx
    rcases lt_or_gt_of_ne hab with h | h
    · rw [abs_of_neg (by linarith)] at hd
      simp only [t]
      constructor
      · exact div_nonneg_of_nonpos (by linarith) h.le
      · rw [div_le_one_of_neg h]; linarith
    · rw [abs_of_pos (by linarith)] at hd
      simp only [t]
      constructor
      · exact div_nonneg (by linarith) h.le
      · rw [div_le_one h]; linarith
  refine ⟨AffineMap.lineMap y₁ y₂ t, ?_, closedBall_inter_cantorLine_eq_empty ?_⟩
  · rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩
  · intro p hp
    have e : (AffineMap.lineMap y₁ y₂ t : EuclideanSpace ℝ (Fin 1)) 0 = x := by
      rw [← hxt]; simp [AffineMap.lineMap_apply, a, b]; ring
    rw [e]; have := hfar p hp; linarith

/-! ### The constant `1/6` (indeed any `ν ≥ 1/8`) fails -/

theorem one_mem_preCantorSet (n : ℕ) : (1 : ℝ) ∈ preCantorSet n := by
  induction n with
  | zero => simp
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

theorem one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := Set.mem_iInter.mpr one_mem_preCantorSet

/-- `0, 1/9, 2/9, 1/3` lie in the Cantor set. -/
theorem four_points_mem_cantorSet :
    (0 : ℝ) ∈ cantorSet ∧ (1 / 9 : ℝ) ∈ cantorSet ∧ (2 / 9 : ℝ) ∈ cantorSet ∧
      (1 / 3 : ℝ) ∈ cantorSet := by
  have third : (1 / 3 : ℝ) ∈ cantorSet := by
    rw [cantorSet_eq_union_halves]; exact Or.inl ⟨1, one_mem_cantorSet, by norm_num⟩
  have twoThirds : (2 / 3 : ℝ) ∈ cantorSet := by
    rw [cantorSet_eq_union_halves]; exact Or.inr ⟨0, zero_mem_cantorSet, by norm_num⟩
  refine ⟨zero_mem_cantorSet, ?_, ?_, third⟩
  · rw [cantorSet_eq_union_halves]; exact Or.inl ⟨1 / 3, third, by norm_num⟩
  · rw [cantorSet_eq_union_halves]; exact Or.inl ⟨2 / 3, twoThirds, by norm_num⟩

/-- **The constant `1/8` is not attained.** For `ν ≥ 1/8` and scales `α₀ < 4/9 < α₁`, the
Cantor set `C ⊆ ℝ¹` is not `ν`-porous on balls: at `y = 1/6`, `R = 4/9` every point of
`[-1/18, 7/18]` is within `1/18 = R/8` of one of `0, 1/9, 2/9, 1/3 ∈ C`. In particular
`C` is not `1/6`-porous on balls from any `h < 4/9` to `1`. -/
theorem cantorLine_not_porousOnBalls {ν α₀ α₁ : ℝ} (hν : 1 / 8 ≤ ν) (h₀ : α₀ < 4 / 9)
    (h₁ : 4 / 9 < α₁) : ¬ PorousOnBalls ν α₀ α₁ (cantorLine 1) := by
  intro H
  obtain ⟨x, hx, hempty⟩ := H (EuclideanSpace.single 0 (1 / 6)) (4 / 9) ⟨h₀, h₁⟩
  rw [mem_closedBall, dist_fin_one] at hx
  simp only [Fin.isValue, PiLp.single_apply, ite_true] at hx
  rw [abs_le] at hx
  obtain ⟨m0, m1, m2, m3⟩ := four_points_mem_cantorSet
  have key : ∃ c ∈ cantorSet, |x 0 - c| ≤ 1 / 18 := by
    by_cases a1 : x 0 ≤ 1 / 18
    · exact ⟨0, m0, by rw [abs_le]; constructor <;> linarith⟩
    by_cases a2 : x 0 ≤ 1 / 6
    · exact ⟨1 / 9, m1, by rw [abs_le]; constructor <;> linarith⟩
    by_cases a3 : x 0 ≤ 5 / 18
    · exact ⟨2 / 9, m2, by rw [abs_le]; constructor <;> linarith⟩
    · exact ⟨1 / 3, m3, by rw [abs_le]; constructor <;> linarith⟩
  obtain ⟨c, hc, hxc⟩ := key
  have hmem : EuclideanSpace.single (0 : Fin 1) c ∈ closedBall x (ν * (4 / 9)) ∩ cantorLine 1 := by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_fin_one]
      simp only [Fin.isValue, PiLp.single_apply, ite_true]
      rw [abs_sub_comm]; linarith
    · simpa [cantorLine] using hc
  rw [hempty] at hmem
  exact hmem

/-! ### The bridge to Cohen's theorem -/

/-- **Fractal uncertainty for the middle-thirds Cantor set, from Cohen's theorem.** Assume
Cohen's Theorem 1.1 in dimension one. Then there are `β, C > 0` such that for every
`0 < h < 1/100` and every `f ∈ L²(ℝ¹)` whose Fourier transform vanishes a.e. off `h⁻¹ · C`,
`‖1_C f‖₂ ≤ C h^β ‖f‖₂`. The hypotheses are discharged with `ν = 1/18` by
`cantorLine_porousOnBalls` (scales `(0, 3) ⊇ (h, 1)`) and `cantorLine_porousOnLines`
(scales `(0, 3h⁻¹) ⊇ (1, h⁻¹)`). -/
theorem middleThirds_fup_of_cohen (H : CohenFUPStatement 1) :
    ∃ β C : ℝ, β > 0 ∧ C > 0 ∧ ∀ h ∈ Set.Ioo (0 : ℝ) (1 / 100),
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
        (𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) =ᵐ[volume.restrict
          (cantorLine h⁻¹)ᶜ] 0 →
        (eLpNorm ((cantorLine 1).indicator f) 2).toReal ≤ C * h ^ β * ‖f‖ := by
  obtain ⟨β, C, hβ, hC, H'⟩ := H (1 / 18) (by norm_num)
  refine ⟨β, C, hβ, hC, fun h hh f hf => ?_⟩
  have hpos : 0 < h⁻¹ := inv_pos.mpr hh.1
  refine H' h _ _ (measurableSet_cantorLine 1) (measurableSet_cantorLine h⁻¹) hh
    (cantorLine_subset_cube one_pos) ?_ (cantorLine_subset_cube hpos) ?_ f hf
  · exact (cantorLine_porousOnBalls one_pos).mono hh.1.le (by norm_num)
  · exact (cantorLine_porousOnLines hpos).mono zero_le_one (by linarith)

end MathlibExt.Analysis.Fourier.MiddleThirdsPorosity
