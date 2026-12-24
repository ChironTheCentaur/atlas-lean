/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Bridge for the slices of the pair (26,24), targeting M. Jaswal, "The sphere packing problem in
dimension 4" (2026), certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.BentPieces

/-!
# BB7-T2f G3c: vertex charts for triple rows quadratic in the marks

The triple rows of a (26,24) slice have degree two in the marks: on top of the part affine in the
marks they carry the product transfers, a constant quadratic form `Q` in the marks. So the chart
reduction for affine rows (`MarkedBridge.Charts.le_of_charts`) does not apply. The deposit's
checker (`checker/marked/two_class/products_signs.py`, `reduction_valid` and `vertex_charts`)
shows, for every set of constraint normals with a nonzero common null space `N`, that `Q` is not
negative definite on `N`, and then tests the vertex charts only. This file is the Lean form of
that step for a `TriplePiece` (G3a's pieces).

At fixed cosines the marks of a piece form a polytope `K` cut out by the piece's rows and by the
three caps. A maximiser need not exist in a useful form, so the proof walks instead: from any
point of `K`, a direction `d` that keeps every tight constraint tight and has `dᵀ Q d ≥ 0` does not
lower the row on one of its two rays (the row is `f(u) + ε D + ε² dᵀ Q d` along it), and that ray
leaves `K` through a new constraint (the box rows bound `K`). Each step adds a tight constraint,
so the walk ends at a point where three tight constraints have independent normals: a vertex chart.

In three variables the check is a finite list of numbers: **`dᵀ Q d ≥ 0` for `d` the cross product
of any two constraint normals** (`QuadOK`). That is exactly the deposit's test on the subsets of
normals of rank two (a common null space that is a line, spanned by the cross product); the larger
null spaces contain such a line, since the box normals are among the normals.

* `VertexCharts`: the chart conditions, one per triple `i < j < k` of constraints (piece rows,
  then the caps of the sides `01`, `02`, `12`) whose normals have a nonzero determinant: the row is
  at most `L` where the three are tight.
* `triplePiece_of_vertexCharts`: `TriplePiece` from `HasBoxNormals`, `QuadOK` and `VertexCharts`.
* `quadOK_zero`: rows affine in the marks (`Q = 0`) need no check.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2f.Quad

open Finset D4Packing.CasePairs.T2f

/-! ### Vectors in three variables -/

/-- The dot product. -/
def dot (a b : Fin 3 → ℝ) : ℝ := ∑ i, a i * b i

/-- The cross product. -/
def cross (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The determinant of three vectors, `c · (a × b)`. -/
def det3 (a b c : Fin 3 → ℝ) : ℝ := dot c (cross a b)

/-- The quadratic form `dᵀ Q d`. -/
def qf (Q : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, Q i j * d i * d j

theorem dot_eq (a b : Fin 3 → ℝ) : dot a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [dot, Fin.sum_univ_three]

theorem det3_eq (a b c : Fin 3 → ℝ) : det3 a b c =
    c 0 * (a 1 * b 2 - a 2 * b 1) + c 1 * (a 2 * b 0 - a 0 * b 2) +
      c 2 * (a 0 * b 1 - a 1 * b 0) := by
  simp [det3, dot_eq, cross]

theorem qf_eq (Q : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ) : qf Q d =
    Q 0 0 * d 0 * d 0 + Q 0 1 * d 0 * d 1 + Q 0 2 * d 0 * d 2 +
    (Q 1 0 * d 1 * d 0 + Q 1 1 * d 1 * d 1 + Q 1 2 * d 1 * d 2) +
    (Q 2 0 * d 2 * d 0 + Q 2 1 * d 2 * d 1 + Q 2 2 * d 2 * d 2) := by
  simp [qf, Fin.sum_univ_three]

theorem qf_neg (Q : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ) : qf Q (-d) = qf Q d := by
  rw [qf_eq, qf_eq]; simp only [Pi.neg_apply]; ring

theorem cross_swap (a b : Fin 3 → ℝ) : cross b a = -cross a b := by
  funext i; fin_cases i <;> simp [cross] <;> ring

theorem cross_self (a : Fin 3 → ℝ) : cross a a = 0 := by
  funext i; fin_cases i <;> simp [cross] <;> ring

theorem dot_cross_swap (a n r : Fin 3 → ℝ) : dot n (cross a r) = -dot r (cross a n) := by
  simp only [dot_eq, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem det3_swap12 (a b c : Fin 3 → ℝ) : det3 b a c = -det3 a b c := by
  rw [det3_eq, det3_eq]; ring

theorem det3_swap23 (a b c : Fin 3 → ℝ) : det3 a c b = -det3 a b c := by
  rw [det3_eq, det3_eq]; ring

theorem det3_rot (a b c : Fin 3 → ℝ) : det3 b c a = det3 a b c := by
  rw [det3_eq, det3_eq]; ring

theorem det3_self12 (a c : Fin 3 → ℝ) : det3 a a c = 0 := by rw [det3_eq]; ring
theorem det3_self13 (a b : Fin 3 → ℝ) : det3 a b a = 0 := by rw [det3_eq]; ring
theorem det3_self23 (a b : Fin 3 → ℝ) : det3 a b b = 0 := by rw [det3_eq]; ring

/-- A vector whose cross products with the three unit vectors vanish is zero. -/
theorem eq_zero_of_cross_eV (a : Fin 3 → ℝ) (h : ∀ i : Fin 3, cross a (eV i 1) = 0) : a = 0 := by
  have h0 := congrFun (h 0) 1
  have h1 := congrFun (h 0) 2
  have h2 := congrFun (h 1) 2
  simp [cross, eV] at h0 h1 h2
  funext i; fin_cases i <;> simp <;> linarith

/-! ### Polytopes in the marks and the walk to a vertex -/

section Walk

variable {ι : Type} [Finite ι]

/-- The constraint `p` is tight at `u`. -/
def Tight (con : ι → Row 3) (p : ι) (u : Fin 3 → ℝ) : Prop :=
  ∑ a, (con p).1 a * u a = (con p).2

/-- The row: a constant, an affine part with slopes `g` and the quadratic form `Q`. -/
def qfun (c : ℝ) (g : Fin 3 → ℝ) (Q : Fin 3 → Fin 3 → ℝ) (u : Fin 3 → ℝ) : ℝ :=
  c + ∑ a, g a * u a + qf Q u

/-- The derivative of `qfun` at `u` along `d`. -/
def deriv (g : Fin 3 → ℝ) (Q : Fin 3 → Fin 3 → ℝ) (u d : Fin 3 → ℝ) : ℝ :=
  ∑ a, g a * d a + ∑ a, ∑ b, Q a b * (u a * d b + d a * u b)

theorem qfun_ray (c : ℝ) (g : Fin 3 → ℝ) (Q : Fin 3 → Fin 3 → ℝ) (u d : Fin 3 → ℝ) (ε : ℝ) :
    qfun c g Q (fun a => u a + ε * d a) = qfun c g Q u + ε * deriv g Q u d + ε ^ 2 * qf Q d := by
  simp only [qfun, deriv, qf, Fin.sum_univ_three]
  ring

theorem deriv_neg (g : Fin 3 → ℝ) (Q : Fin 3 → Fin 3 → ℝ) (u d : Fin 3 → ℝ) :
    deriv g Q u (-d) = -deriv g Q u d := by
  simp only [deriv, Fin.sum_univ_three, Pi.neg_apply]
  ring

omit [Finite ι] in
/-- **A direction keeping the tight constraints, or three independent tight constraints.** Every
set `T` of constraints either has three members with independent normals, or a nonzero direction
orthogonal to all its normals with `dᵀ Q d ≥ 0`: the cross product of two normals. -/
theorem witness (con : ι → Row 3) (Q : Fin 3 → Fin 3 → ℝ)
    (hbox : ∀ a : Fin 3, ∃ p, (con p).1 = eV a 1)
    (hQ : ∀ p q, 0 ≤ qf Q (cross (con p).1 (con q).1)) (T : Finset ι) :
    (∃ p ∈ T, ∃ q ∈ T, ∃ r ∈ T, det3 (con p).1 (con q).1 (con r).1 ≠ 0) ∨
      ∃ d : Fin 3 → ℝ, d ≠ 0 ∧ (∀ p ∈ T, dot (con p).1 d = 0) ∧ 0 ≤ qf Q d := by
  by_cases h1 : ∃ p ∈ T, ∃ q ∈ T, cross (con p).1 (con q).1 ≠ 0
  · obtain ⟨p, hp, q, hq, hc⟩ := h1
    by_cases h2 : ∃ r ∈ T, det3 (con p).1 (con q).1 (con r).1 ≠ 0
    · exact Or.inl ⟨p, hp, q, hq, h2⟩
    · push Not at h2
      exact Or.inr ⟨_, hc, fun r hr => h2 r hr, hQ p q⟩
  · push Not at h1
    by_cases h3 : ∃ p ∈ T, (con p).1 ≠ 0
    · obtain ⟨p, hp, hn⟩ := h3
      have : ∃ a : Fin 3, cross (con p).1 (eV a 1) ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hn (eq_zero_of_cross_eV _ hc)
      obtain ⟨a, ha⟩ := this
      obtain ⟨q, hq⟩ := hbox a
      refine Or.inr ⟨cross (con p).1 (con q).1, by rwa [hq], fun r hr => ?_, hQ p q⟩
      rw [dot_cross_swap, h1 p hp r hr]
      simp [dot]
    · push Not at h3
      obtain ⟨p, hp⟩ := hbox 0
      obtain ⟨q, hq⟩ := hbox 1
      refine Or.inr ⟨cross (con p).1 (con q).1, ?_, fun r hr => by rw [h3 r hr]; simp [dot],
        hQ p q⟩
      rw [hp, hq]
      intro h
      have := congrFun h 2
      simp [cross, eV] at this

/-- One step of the walk along a direction `e` that does not lower the row to first order. -/
theorem step_pos (con : ι → Row 3) (c : ℝ) (g : Fin 3 → ℝ) (Q : Fin 3 → Fin 3 → ℝ)
    (hbox : ∀ a : Fin 3, (∃ p, (con p).1 = eV a 1) ∧ ∃ p, (con p).1 = eV a (-1))
    (u : Fin 3 → ℝ) (hu : ∀ p, (con p).ok u) (e : Fin 3 → ℝ) (he : e ≠ 0)
    (hT : ∀ p, Tight con p u → dot (con p).1 e = 0) (hq : 0 ≤ qf Q e)
    (hD : 0 ≤ deriv g Q u e) :
    ∃ v : Fin 3 → ℝ, (∀ p, (con p).ok v) ∧ qfun c g Q u ≤ qfun c g Q v ∧
      (∀ p, Tight con p u → Tight con p v) ∧ ∃ p, ¬ Tight con p u ∧ Tight con p v := by
  classical
  have := Fintype.ofFinite ι
  set S := univ.filter (fun p => 0 < dot (con p).1 e) with hS
  have hSne : S.Nonempty := by
    obtain ⟨a, ha⟩ : ∃ a, e a ≠ 0 := by
      by_contra h; push Not at h; exact he (funext h)
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · obtain ⟨p, hp⟩ := (hbox a).2
      refine ⟨p, ?_⟩
      rw [hS, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [hp]; simp [dot, eV]; linarith
    · obtain ⟨p, hp⟩ := (hbox a).1
      refine ⟨p, ?_⟩
      rw [hS, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [hp]; simp [dot, eV]; linarith
  let slack : ι → ℝ := fun p => (con p).2 - ∑ a, (con p).1 a * u a
  have hsl : ∀ p, 0 ≤ slack p := fun p => by
    have := hu p; simp only [Row.ok] at this; simp [slack]; linarith
  obtain ⟨p0, hp0, hmin⟩ := S.exists_min_image (fun p => slack p / dot (con p).1 e) hSne
  have hp0' : 0 < dot (con p0).1 e := by simpa [hS] using hp0
  set ε := slack p0 / dot (con p0).1 e with hε
  have hε0 : 0 ≤ ε := div_nonneg (hsl p0) hp0'.le
  have hlin : ∀ p, ∑ a, (con p).1 a * (u a + ε * e a) =
      ∑ a, (con p).1 a * u a + ε * dot (con p).1 e := fun p => by
    simp only [dot, Fin.sum_univ_three]; ring
  refine ⟨fun a => u a + ε * e a, fun p => ?_, ?_, fun p hp => ?_, p0, fun h => ?_, ?_⟩
  · simp only [Row.ok]
    rw [hlin]
    by_cases hpS : p ∈ S
    · have hpos : 0 < dot (con p).1 e := by simpa [hS] using hpS
      have := hmin p hpS
      have : ε * dot (con p).1 e ≤ slack p := by
        rw [← le_div_iff₀ hpos]; exact this
      simp only [slack] at this; linarith
    · have : dot (con p).1 e ≤ 0 := by simpa [hS] using hpS
      have := mul_nonpos_of_nonneg_of_nonpos hε0 this
      have := hu p; simp only [Row.ok] at this; linarith
  · rw [qfun_ray]
    have := mul_nonneg hε0 hD
    have := mul_nonneg (sq_nonneg ε) hq
    linarith
  · simp only [Tight] at hp ⊢
    rw [hlin, hT p hp, mul_zero, add_zero, hp]
  · rw [hT p0 h] at hp0'; exact lt_irrefl _ hp0'
  · simp only [Tight]
    rw [hlin, hε, div_mul_cancel₀ _ hp0'.ne']
    simp [slack]

/-- One step of the walk along a direction with `dᵀ Q d ≥ 0` (or its opposite). -/
theorem step (con : ι → Row 3) (c : ℝ) (g : Fin 3 → ℝ) (Q : Fin 3 → Fin 3 → ℝ)
    (hbox : ∀ a : Fin 3, (∃ p, (con p).1 = eV a 1) ∧ ∃ p, (con p).1 = eV a (-1))
    (u : Fin 3 → ℝ) (hu : ∀ p, (con p).ok u) (d : Fin 3 → ℝ) (hd : d ≠ 0)
    (hT : ∀ p, Tight con p u → dot (con p).1 d = 0) (hq : 0 ≤ qf Q d) :
    ∃ v : Fin 3 → ℝ, (∀ p, (con p).ok v) ∧ qfun c g Q u ≤ qfun c g Q v ∧
      (∀ p, Tight con p u → Tight con p v) ∧ ∃ p, ¬ Tight con p u ∧ Tight con p v := by
  rcases le_total 0 (deriv g Q u d) with hD | hD
  · exact step_pos con c g Q hbox u hu d hd hT hq hD
  · refine step_pos con c g Q hbox u hu (-d) (neg_ne_zero.mpr hd) (fun p hp => ?_)
      (by rwa [qf_neg]) (by rw [deriv_neg]; linarith)
    have := hT p hp
    simp only [dot, Pi.neg_apply, mul_neg, sum_neg_distrib] at this ⊢
    linarith

/-- **The walk**: from any point of the polytope, a point where three tight constraints have
independent normals and the row is not smaller. -/
theorem exists_vertex (con : ι → Row 3) (c : ℝ) (g : Fin 3 → ℝ) (Q : Fin 3 → Fin 3 → ℝ)
    (hbox : ∀ a : Fin 3, (∃ p, (con p).1 = eV a 1) ∧ ∃ p, (con p).1 = eV a (-1))
    (hQ : ∀ p q, 0 ≤ qf Q (cross (con p).1 (con q).1)) :
    ∀ u : Fin 3 → ℝ, (∀ p, (con p).ok u) → ∃ v : Fin 3 → ℝ, (∀ p, (con p).ok v) ∧
      qfun c g Q u ≤ qfun c g Q v ∧ ∃ p q r, Tight con p v ∧ Tight con q v ∧ Tight con r v ∧
        det3 (con p).1 (con q).1 (con r).1 ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ n, ∀ u : Fin 3 → ℝ, (univ.filter fun p => ¬ Tight con p u).card = n →
      (∀ p, (con p).ok u) → ∃ v : Fin 3 → ℝ, (∀ p, (con p).ok v) ∧
      qfun c g Q u ≤ qfun c g Q v ∧ ∃ p q r, Tight con p v ∧ Tight con q v ∧ Tight con r v ∧
        det3 (con p).1 (con q).1 (con r).1 ≠ 0 from fun u hu => H _ u rfl hu
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn hu
    rcases witness con Q (fun a => (hbox a).1) hQ (univ.filter fun p => Tight con p u) with
      ⟨p, hp, q, hq, r, hr, hdet⟩ | ⟨d, hd, hdT, hdq⟩
    · simp only [mem_filter, mem_univ, true_and] at hp hq hr
      exact ⟨u, hu, le_rfl, p, q, r, hp, hq, hr, hdet⟩
    · obtain ⟨v, hv, hfv, hkeep, p0, hp0u, hp0v⟩ := step con c g Q hbox u hu d hd
        (fun p hp => hdT p (by simpa using hp)) hdq
      have hlt : (univ.filter fun p => ¬ Tight con p v).card < n := by
        rw [← hn]
        apply card_lt_card
        refine ⟨fun p hp => ?_, fun hsub => ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at hp ⊢
          exact fun h => hp (hkeep p h)
        · have := hsub (show p0 ∈ univ.filter fun p => ¬ Tight con p u by simpa using hp0u)
          simp only [mem_filter, mem_univ, true_and] at this
          exact this hp0v
      obtain ⟨w, hw, hfw, rest⟩ := ih _ hlt v rfl hv
      exact ⟨w, hw, hfv.trans hfw, rest⟩

end Walk

/-- Three constraints with independent normals can be listed in increasing order. -/
theorem exists_sorted {N : ℕ} (nrm : Fin N → Fin 3 → ℝ) (P : Fin N → Prop) (p q r : Fin N)
    (hp : P p) (hq : P q) (hr : P r) (hdet : det3 (nrm p) (nrm q) (nrm r) ≠ 0) :
    ∃ i j k, i < j ∧ j < k ∧ P i ∧ P j ∧ P k ∧ det3 (nrm i) (nrm j) (nrm k) ≠ 0 := by
  have npq : p ≠ q := by rintro rfl; exact hdet (det3_self12 _ _)
  have npr : p ≠ r := by rintro rfl; exact hdet (det3_self13 _ _)
  have nqr : q ≠ r := by rintro rfl; exact hdet (det3_self23 _ _)
  have s12 := det3_swap12 (nrm p) (nrm q) (nrm r)
  have s23 := det3_swap23 (nrm p) (nrm q) (nrm r)
  have ro := det3_rot (nrm p) (nrm q) (nrm r)
  have ro2 := det3_rot (nrm q) (nrm r) (nrm p)
  have s12b := det3_swap12 (nrm q) (nrm r) (nrm p)
  have s23b := det3_swap23 (nrm q) (nrm r) (nrm p)
  rcases lt_or_gt_of_ne npq with h1 | h1 <;> rcases lt_or_gt_of_ne nqr with h2 | h2 <;>
    rcases lt_or_gt_of_ne npr with h3 | h3
  all_goals try first
    | exact absurd (h1.trans h2) (not_lt.mpr h3.le)
    | exact absurd (h2.trans h1) (not_lt.mpr h3.le)
  · exact ⟨p, q, r, h1, h2, hp, hq, hr, hdet⟩
  · exact ⟨p, r, q, h3, h2, hp, hr, hq, by rw [s23]; exact neg_ne_zero.mpr hdet⟩
  · exact ⟨r, p, q, h3, h1, hr, hp, hq, by rw [ro2, ro]; exact hdet⟩
  · exact ⟨q, p, r, h1, h3, hq, hp, hr, by rw [s12]; exact neg_ne_zero.mpr hdet⟩
  · exact ⟨q, r, p, h2, h3, hq, hr, hp, by rw [ro]; exact hdet⟩
  · exact ⟨r, q, p, h2, h1, hr, hq, hp, by
      rw [s12b, ro]; exact neg_ne_zero.mpr hdet⟩

/-! ### Triple pieces -/

/-- A cap `x ≤ c₀ + Σ σ_a u_a` as a row `Σ (−σ_a) u_a ≤ c₀ − x`. -/
def capRow (c : Cap 3) (x : ℝ) : Row 3 := (fun a => -c.2 a, c.1 - x)

/-- The constraints of a piece at the cosines `x`: its rows, then the caps of the sides `01`, `02`,
`12`. -/
def cons (rows : List (Row 3)) (c01 c02 c12 : Cap 3) (x : Fin 3 → ℝ) :
    Fin (rows.length + 3) → Row 3 :=
  Fin.append (fun i => rows.get i) (fun e => capRow (![c01, c02, c12] e) (x e))

/-- The normals of the constraints (independent of the cosines). -/
def nrm (rows : List (Row 3)) (c01 c02 c12 : Cap 3) : Fin (rows.length + 3) → Fin 3 → ℝ :=
  Fin.append (fun i => (rows.get i).1) (fun e => fun a => -(![c01, c02, c12] e).2 a)

theorem cons_fst (rows : List (Row 3)) (c01 c02 c12 : Cap 3) (x : Fin 3 → ℝ)
    (p : Fin (rows.length + 3)) : (cons rows c01 c02 c12 x p).1 = nrm rows c01 c02 c12 p := by
  refine Fin.addCases (fun i => ?_) (fun e => ?_) p
  · simp [cons, nrm]
  · simp [cons, nrm, capRow]

/-- The constraint `p` is tight at the cosines `x` and the marks `u`. -/
def PTight (rows : List (Row 3)) (c01 c02 c12 : Cap 3) (x : Fin 3 → ℝ)
    (p : Fin (rows.length + 3)) (u : Fin 3 → ℝ) : Prop :=
  Tight (cons rows c01 c02 c12 x) p u

/-- A piece row tight: `Σ_a c_a u_a = k`. -/
theorem pTight_row (rows : List (Row 3)) (c01 c02 c12 : Cap 3) (x : Fin 3 → ℝ)
    (i : Fin rows.length) (u : Fin 3 → ℝ) :
    PTight rows c01 c02 c12 x (Fin.castAdd 3 i) u ↔
      ∑ a, (rows.get i).1 a * u a = (rows.get i).2 := by
  simp [PTight, Tight, cons]

/-- A cap tight: the cosine of the side equals its cap. -/
theorem pTight_cap (rows : List (Row 3)) (c01 c02 c12 : Cap 3) (x : Fin 3 → ℝ)
    (e : Fin 3) (u : Fin 3 → ℝ) :
    PTight rows c01 c02 c12 x (Fin.natAdd rows.length e) u ↔ x e = (![c01, c02, c12] e).val u := by
  simp only [PTight, Tight, cons, Fin.append_right, capRow, Cap.val, neg_mul, sum_neg_distrib]
  constructor <;> intro h <;> linarith

/-- The box normals `±e_a` are among the piece's rows (the box rows of `markBranches` are). -/
def HasBoxNormals (rows : List (Row 3)) : Prop :=
  ∀ a : Fin 3, (∃ ρ ∈ rows, ρ.1 = eV a 1) ∧ ∃ ρ ∈ rows, ρ.1 = eV a (-1)

/-- **The check**: `dᵀ Q d ≥ 0` for the cross product `d` of any two constraint normals. -/
def QuadOK (rows : List (Row 3)) (c01 c02 c12 : Cap 3) (Q : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ p q : Fin (rows.length + 3), p < q →
    0 ≤ qf Q (cross (nrm rows c01 c02 c12 p) (nrm rows c01 c02 c12 q))

/-- **The vertex charts** of a triple piece: for three constraints `i < j < k` with independent
normals, the row is at most `L` on the part of the piece where the three are tight. -/
def VertexCharts (rows : List (Row 3)) (c01 c02 c12 : Cap 3) (L : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ i j k : Fin (rows.length + 3), i < j → j < k →
    det3 (nrm rows c01 c02 c12 i) (nrm rows c01 c02 c12 j) (nrm rows c01 c02 c12 k) ≠ 0 →
    ∀ X Y Z (u : Fin 3 → ℝ), (∀ ρ ∈ rows, ρ.ok u) → -1 ≤ X → X ≤ c01.val u → -1 ≤ Y →
      Y ≤ c02.val u → -1 ≤ Z → Z ≤ c12.val u → 0 ≤ 1 + 2 * X * Y * Z - X ^ 2 - Y ^ 2 - Z ^ 2 →
      PTight rows c01 c02 c12 ![X, Y, Z] i u → PTight rows c01 c02 c12 ![X, Y, Z] j u →
      PTight rows c01 c02 c12 ![X, Y, Z] k u → R X Y Z (u 0) (u 1) (u 2) ≤ L

theorem quadOK_all {rows : List (Row 3)} {c01 c02 c12 : Cap 3} {Q : Fin 3 → Fin 3 → ℝ}
    (hQ : QuadOK rows c01 c02 c12 Q) (p q : Fin (rows.length + 3)) :
    0 ≤ qf Q (cross (nrm rows c01 c02 c12 p) (nrm rows c01 c02 c12 q)) := by
  rcases lt_trichotomy p q with h | rfl | h
  · exact hQ p q h
  · rw [cross_self]; simp [qf]
  · rw [cross_swap, qf_neg]; exact hQ q p h

theorem cons_ok (rows : List (Row 3)) (c01 c02 c12 : Cap 3) (X Y Z : ℝ) (u : Fin 3 → ℝ)
    (hr : ∀ ρ ∈ rows, ρ.ok u) (hX : X ≤ c01.val u) (hY : Y ≤ c02.val u) (hZ : Z ≤ c12.val u) :
    ∀ p, (cons rows c01 c02 c12 ![X, Y, Z] p).ok u := by
  intro p
  refine Fin.addCases (fun i => ?_) (fun e => ?_) p
  · simpa [cons] using hr _ (List.get_mem rows i)
  · simp only [cons, Fin.append_right, capRow, Row.ok, neg_mul, sum_neg_distrib]
    fin_cases e <;> simp [Cap.val] at hX hY hZ ⊢ <;> linarith

theorem ok_of_cons (rows : List (Row 3)) (c01 c02 c12 : Cap 3) (X Y Z : ℝ) (u : Fin 3 → ℝ)
    (h : ∀ p, (cons rows c01 c02 c12 ![X, Y, Z] p).ok u) :
    (∀ ρ ∈ rows, ρ.ok u) ∧ X ≤ c01.val u ∧ Y ≤ c02.val u ∧ Z ≤ c12.val u := by
  refine ⟨fun ρ hρ => ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := List.get_of_mem hρ
    simpa [cons] using h (Fin.castAdd 3 i)
  · have h0 := h (Fin.natAdd rows.length 0)
    simp only [cons, Fin.append_right, capRow, Row.ok, neg_mul, sum_neg_distrib] at h0
    simp [Cap.val] at h0 ⊢; linarith
  · have h0 := h (Fin.natAdd rows.length 1)
    simp only [cons, Fin.append_right, capRow, Row.ok, neg_mul, sum_neg_distrib] at h0
    simp [Cap.val] at h0 ⊢; linarith
  · have h0 := h (Fin.natAdd rows.length 2)
    simp only [cons, Fin.append_right, capRow, Row.ok, neg_mul, sum_neg_distrib] at h0
    simp [Cap.val] at h0 ⊢; linarith

/-- **Vertex charts suffice for a quadratic triple row.** A triple row
`R = A + B₀ a + B₁ b + B₂ d + (a, b, d) Q (a, b, d)ᵀ` with a constant quadratic form `Q` is at most
`L` on a piece whose rows contain the box normals, once `QuadOK` holds and the row is at most `L`
on every vertex chart. -/
theorem triplePiece_of_vertexCharts {rows : List (Row 3)} {c01 c02 c12 : Cap 3} {L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (A B0 B1 B2 : ℝ → ℝ → ℝ → ℝ) (Q : Fin 3 → Fin 3 → ℝ)
    (hR : ∀ X Y Z a b d, R X Y Z a b d =
      A X Y Z + B0 X Y Z * a + B1 X Y Z * b + B2 X Y Z * d + qf Q ![a, b, d])
    (hbox : HasBoxNormals rows) (hQ : QuadOK rows c01 c02 c12 Q)
    (hch : VertexCharts rows c01 c02 c12 L R) : TriplePiece rows c01 c02 c12 L R := by
  intro X Y Z u hr hX0 hX hY0 hY hZ0 hZ hg
  set con := cons rows c01 c02 c12 ![X, Y, Z]
  have hb : ∀ a : Fin 3, (∃ p, (con p).1 = eV a 1) ∧ ∃ p, (con p).1 = eV a (-1) := by
    intro a
    obtain ⟨⟨ρ, hρ, h1⟩, ⟨ρ', hρ', h2⟩⟩ := hbox a
    obtain ⟨i, rfl⟩ := List.get_of_mem hρ
    obtain ⟨j, rfl⟩ := List.get_of_mem hρ'
    exact ⟨⟨Fin.castAdd 3 i, by simpa [con, cons] using h1⟩,
      ⟨Fin.castAdd 3 j, by simpa [con, cons] using h2⟩⟩
  have hq : ∀ p q, 0 ≤ qf Q (cross (con p).1 (con q).1) := fun p q => by
    simp only [con, cons_fst]; exact quadOK_all hQ p q
  let g : Fin 3 → ℝ := ![B0 X Y Z, B1 X Y Z, B2 X Y Z]
  have hf : ∀ v : Fin 3 → ℝ, R X Y Z (v 0) (v 1) (v 2) = qfun (A X Y Z) g Q v := fun v => by
    have hv : (![v 0, v 1, v 2] : Fin 3 → ℝ) = v := by
      funext i; fin_cases i <;> rfl
    rw [hR, hv]
    simp [qfun, g, Fin.sum_univ_three, add_assoc]
  obtain ⟨v, hv, hle, p, q, r, hp, hq', hr', hdet⟩ :=
    exists_vertex con (A X Y Z) g Q hb hq u (cons_ok rows c01 c02 c12 X Y Z u hr hX hY hZ)
  simp only [con, cons_fst] at hdet
  obtain ⟨i, j, k, hij, hjk, hi, hj, hk, hd⟩ :=
    exists_sorted (nrm rows c01 c02 c12) (fun p => Tight con p v) p q r hp hq' hr' hdet
  obtain ⟨hrv, hXv, hYv, hZv⟩ := ok_of_cons rows c01 c02 c12 X Y Z v hv
  have := hch i j k hij hjk hd X Y Z v hrv hX0 hXv hY0 hYv hZ0 hZv hg hi hj hk
  rw [hf u]; rw [hf v] at this
  linarith

/-- Rows affine in the marks need no check. -/
theorem quadOK_zero (rows : List (Row 3)) (c01 c02 c12 : Cap 3) :
    QuadOK rows c01 c02 c12 (fun _ _ => 0) := fun _ _ _ => by simp [qf]

end D4Packing.CasePairs.T2f.Quad
