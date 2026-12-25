/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Domains

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

/-!
# The marked-certificate bridge: decompositions, the mean mode and mark moments

`rowIdentity_of` proves the identity (4.3) for `FormData.ups`, whose one-point part `G1` is affine
in the mark. The certificates of the deposit's mean mode (`checker/marked/two_class/products.py`,
`fixed_steps/lower23.py`) add terms whose one-point parts are quadratic in the mark: the mean forms
of Lemma 4.3 (`p_iᵗ Q p_i`), and the mark moments of Lemma 4.6 and of lem:outermoments (squares
`c (u_i − ν)²`, clips `c u_i (ū_r − u_i)`, prices and combined moments in the outer marks, `mass`
and `spread`). All of them are, on marks of sum `1`, a constant plus a one-point part plus a pair
part by classes.

* `Decomp S Υ c0 g1 g2 g3`: `Υ = c0 + Σ_i g1 + Σ_{i ≠ j} g2 + Σ_{i,j,l distinct} g3` on unit
  vectors and marks of sum `1`; closed under sums (`Decomp.add`, `Decomp.sum`).
* `Decomp.quad`: a quadratic one-point part `α + β a + γ a²` becomes the affine `α + (β + γ) a`,
  the pair part gaining `− γ_r a b` (`u_i² = u_i − Σ_{j ≠ i} u_i u_j`), as the deposit does.
* `rowIdentity_of_decomp`: `rowIdentity_of` for any decomposition with an affine one-point part.
* Decompositions of the random form (`decomp_grand`), the mean form (`decomp_gmean`), the
  discount correction (`decomp_disc`), the three-point forms (`FormData.decomp_ups`) and the
  class-structured moments (`ClassPoly2.decomp`), each with its affine version.
-/

namespace D4Packing.MarkedBridge

open Finset Matrix D4Packing.PackingBounds D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-! ## Decompositions -/

/-- `Υ` is, on unit vectors and marks of sum `1`, the constant `c0` plus the one-point part `g1`,
the pair part `g2` (over ordered pairs of distinct points) and the triple part `g3` (over ordered
triples of distinct points). -/
def Decomp (S : System C ι) (Υ : (ι → E4) → (ι → ℝ) → ℝ) (c0 : ℝ) (g1 : C → ℝ → ℝ)
    (g2 : C → C → ℝ → ℝ → ℝ → ℝ) (g3 : Fn3 C) : Prop :=
  ∀ x u, (∀ i, ‖x i‖ = 1) → ∑ i, u i = 1 →
    Υ x u = c0 + ∑ i, g1 (S.cls i) (u i)
      + sum2 (fun i j => g2 (S.cls i) (S.cls j) (inner ℝ (x i) (x j)) (u i) (u j))
      + sum3 (at3 S g3 x u)

/-- A one-point part affine in the mark. -/
def Affine1 (g1 : C → ℝ → ℝ) : Prop := ∀ q a, g1 q a = g1 q 0 + a * (g1 q 1 - g1 q 0)

namespace Decomp

variable {S : System C ι}

theorem congr {Υ Υ' : (ι → E4) → (ι → ℝ) → ℝ} {c0 c0' : ℝ} {g1 g1' : C → ℝ → ℝ}
    {g2 g2' : C → C → ℝ → ℝ → ℝ → ℝ} {g3 g3' : Fn3 C} (h : Decomp S Υ c0 g1 g2 g3)
    (hΥ : ∀ x u, Υ' x u = Υ x u) (hc : c0' = c0) (h1 : ∀ q a, g1' q a = g1 q a)
    (h2 : ∀ r s y a b, g2' r s y a b = g2 r s y a b)
    (h3 : ∀ r s t X Y Z A B D, g3' r s t X Y Z A B D = g3 r s t X Y Z A B D) :
    Decomp S Υ' c0' g1' g2' g3' := by
  intro x u hx hu
  rw [hΥ, h x u hx hu, hc]
  simp only [h1, h2]
  congr 2
  unfold at3; simp only [h3]

theorem zero : Decomp S (fun _ _ => 0) 0 (fun _ _ => 0) (fun _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ _ => 0) := by
  intro x u _ _
  simp [sum2, sum3, at3]

theorem add {Υ Υ' : (ι → E4) → (ι → ℝ) → ℝ} {c0 c0' : ℝ} {g1 g1' : C → ℝ → ℝ}
    {g2 g2' : C → C → ℝ → ℝ → ℝ → ℝ} {g3 g3' : Fn3 C} (h : Decomp S Υ c0 g1 g2 g3)
    (h' : Decomp S Υ' c0' g1' g2' g3') :
    Decomp S (fun x u => Υ x u + Υ' x u) (c0 + c0') (fun q a => g1 q a + g1' q a)
      (fun r s y a b => g2 r s y a b + g2' r s y a b)
      (fun r s t X Y Z A B D => g3 r s t X Y Z A B D + g3' r s t X Y Z A B D) := by
  intro x u hx hu
  dsimp only
  rw [h x u hx hu, h' x u hx hu, sum_add_distrib, sum2_add]
  have : sum3 (at3 S (fun r s t X Y Z A B D => g3 r s t X Y Z A B D + g3' r s t X Y Z A B D) x u)
      = sum3 (at3 S g3 x u) + sum3 (at3 S g3' x u) := by
    rw [← sum3_add]; rfl
  rw [this]; ring

theorem smul {Υ : (ι → E4) → (ι → ℝ) → ℝ} {c0 : ℝ} {g1 : C → ℝ → ℝ}
    {g2 : C → C → ℝ → ℝ → ℝ → ℝ} {g3 : Fn3 C} (h : Decomp S Υ c0 g1 g2 g3) (w : ℝ) :
    Decomp S (fun x u => w * Υ x u) (w * c0) (fun q a => w * g1 q a)
      (fun r s y a b => w * g2 r s y a b)
      (fun r s t X Y Z A B D => w * g3 r s t X Y Z A B D) := by
  intro x u hx hu
  dsimp only
  rw [h x u hx hu]
  unfold sum2 sum3 at3
  simp only [mul_add, mul_sum]

/-- Sums over a finite set of decompositions. -/
theorem sum {κ : Type} (s : Finset κ) {Υ : κ → (ι → E4) → (ι → ℝ) → ℝ} {c0 : κ → ℝ}
    {g1 : κ → C → ℝ → ℝ} {g2 : κ → C → C → ℝ → ℝ → ℝ → ℝ} {g3 : κ → Fn3 C}
    (h : ∀ k ∈ s, Decomp S (Υ k) (c0 k) (g1 k) (g2 k) (g3 k)) :
    Decomp S (fun x u => ∑ k ∈ s, Υ k x u) (∑ k ∈ s, c0 k) (fun q a => ∑ k ∈ s, g1 k q a)
      (fun r s' y a b => ∑ k ∈ s, g2 k r s' y a b)
      (fun r s' t X Y Z A B D => ∑ k ∈ s, g3 k r s' t X Y Z A B D) := by
  intro x u hx hu
  dsimp only
  rw [sum_congr rfl fun k hk => h k hk x u hx hu, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, sum_comm (s := s) (t := univ)]
  unfold sum2 sum3 at3
  rw [sum_comm (s := s) (t := univ), sum_comm (s := s) (t := univ)]
  congr 1
  · congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]

/-- **The quadratic reduction.** On marks of sum `1`, `Σ_i γ_{r_i} u_i² =
Σ_i γ_{r_i} u_i − Σ_{i ≠ j} γ_{r_i} u_i u_j`: a one-point part `α + β a + γ a²` is replaced by the
affine `α + (β + γ) a` and the pair part gains `− γ_r a b`. -/
theorem quad {Υ : (ι → E4) → (ι → ℝ) → ℝ} {c0 : ℝ} {g1 : C → ℝ → ℝ}
    {g2 : C → C → ℝ → ℝ → ℝ → ℝ} {g3 : Fn3 C} (h : Decomp S Υ c0 g1 g2 g3)
    (al be ga : C → ℝ) (hg : ∀ q a, g1 q a = al q + be q * a + ga q * a ^ 2) :
    Decomp S Υ c0 (fun q a => al q + (be q + ga q) * a)
      (fun r s y a b => g2 r s y a b - ga r * a * b) g3 := by
  intro x u hx hu
  rw [h x u hx hu]
  have hi : ∀ i, g1 (S.cls i) (u i) = al (S.cls i) + (be (S.cls i) + ga (S.cls i)) * u i
      + ∑ j ∈ univ.erase i, (- (ga (S.cls i) * u i * u j)) := by
    intro i
    have e : ∑ j ∈ univ.erase i, u j = 1 - u i := by
      rw [← hu, ← add_sum_erase _ _ (mem_univ i)]; ring
    rw [hg, sum_neg_distrib, ← mul_sum, e]; ring
  rw [sum_congr rfl fun i _ => hi i, sum_add_distrib]
  have : sum2 (fun i j => g2 (S.cls i) (S.cls j) (inner ℝ (x i) (x j)) (u i) (u j)
      - ga (S.cls i) * u i * u j) =
      sum2 (fun i j => g2 (S.cls i) (S.cls j) (inner ℝ (x i) (x j)) (u i) (u j))
        + ∑ i, ∑ j ∈ univ.erase i, (- (ga (S.cls i) * u i * u j)) := by
    unfold sum2; rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_; ring
  rw [this]; ring

end Decomp

theorem Affine1.add {g1 g1' : C → ℝ → ℝ} (h : Affine1 g1) (h' : Affine1 g1') :
    Affine1 (fun q a => g1 q a + g1' q a) := by
  intro q a; simp only; rw [h q a, h' q a]; ring

theorem Affine1.sum {κ : Type} (s : Finset κ) {g1 : κ → C → ℝ → ℝ} (h : ∀ k ∈ s, Affine1 (g1 k)) :
    Affine1 (fun q a => ∑ k ∈ s, g1 k q a) := by
  intro q a
  simp only
  rw [sum_congr rfl fun k hk => h k hk q a, sum_add_distrib, ← mul_sum, sum_sub_distrib]

theorem affine1_lin (al be : C → ℝ) : Affine1 (fun q a => al q + be q * a) := by
  intro q a; ring

/-! ## The identity (4.3) from a decomposition -/

/-- The pair rows `mainP g2 + movP` with sets `Dp` and bounds `Lp`. -/
noncomputable def pairRowsG (S : System C ι) (g2 : C → C → ℝ → ℝ → ℝ → ℝ) (M : MoveData C)
    (Dp : C × C → Set (ℝ × ℝ × ℝ)) (Lp : C × C → ℝ) : List (PairRow C) :=
  M.ps.map fun p => ⟨p.1, p.2, fun y a b => mainP S g2 p.1 p.2 y a b + M.movP p y a b,
    Dp p, Lp p⟩

/-- The triple rows `mainT g3 + movT` with sets `Dt` and bounds `Lt`. -/
noncomputable def tripleRowsG (S : System C ι) (g3 : Fn3 C) (M : MoveData C)
    (Dt : C × C × C → Set ((ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ)) (Lt : C × C × C → ℝ) :
    List (TripleRow C) :=
  M.ts.map fun t => ⟨t.1, t.2.1, t.2.2, fun X Y Z A B D =>
    mainT S g3 t.1 t.2.1 t.2.2 X Y Z A B D + M.movT S t X Y Z A B D, Dt t, Lt t⟩

theorem pairRows_eq (S : System C ι) (fd : FormData C) (M : MoveData C)
    (Dp : C × C → Set (ℝ × ℝ × ℝ)) (Lp : C × C → ℝ) :
    pairRows S fd M Dp Lp = pairRowsG S (fd.G2 S) M Dp Lp := rfl

theorem tripleRows_eq (S : System C ι) (fd : FormData C) (M : MoveData C)
    (Dt : C × C × C → Set ((ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ)) (Lt : C × C × C → ℝ) :
    tripleRows S fd M Dt Lt = tripleRowsG S (fd.G3 S) M Dt Lt := rfl

/-- **The identity (4.3) from a decomposition** with an affine one-point part: `rowIdentity_of`
with `FormData`'s `G1`, `G2`, `G3` replaced by `g1`, `g2`, `g3`, and the constant `c0`. -/
theorem rowIdentity_of_decomp (S : System C ι) {Υ : (ι → E4) → (ι → ℝ) → ℝ} {c0 : ℝ}
    {g1 : C → ℝ → ℝ} {g2 : C → C → ℝ → ℝ → ℝ → ℝ} {g3 : Fn3 C}
    (hD : Decomp S Υ c0 g1 g2 g3) (hA : Affine1 g1) (M : MoveData C)
    (Dp : C × C → Set (ℝ × ℝ × ℝ)) (Lp : C × C → ℝ)
    (Dt : C × C × C → Set ((ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ)) (Lt : C × C × C → ℝ) (c : ℝ)
    (hP : ∀ p ∈ M.ps, (S.pairTuples p.1 p.2).Nonempty)
    (hT : ∀ t ∈ M.ts, (S.tripleTuples t.1 t.2.1 t.2.2).Nonempty)
    (hWP : ∀ i j, i ≠ j → wP M.ps (S.cls i) (S.cls j) = 1)
    (hWT : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT M.ts (S.cls i) (S.cls j) (S.cls l) = 1)
    (hside : ∀ t ∈ M.ts, ∀ e, (M.ps.map fun p => ind (sideT t e = p)).sum = 1)
    (hW : ∀ p ∈ M.ps, ∀ q, ncl S.cls q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE M.ts p q = 1)
    (hc : c + M.lam = c0 + ∑ q, ncl S.cls q * g1 q 0)
    (hS : ∀ q, ncl S.cls q ≠ 0 →
      (shC M q - mgC M q) / ncl S.cls q = g1 q 1 - g1 q 0 + M.lam) :
    D4Packing.MarkedExplicit.RowIdentity S Υ c (pairRowsG S g2 M Dp Lp)
      (tripleRowsG S g3 M Dt Lt) := by
  refine ⟨fun ρ hρ => ?_, fun ρ hρ => ?_, fun x u hx hu => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hρ
    exact hP p hp
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hρ
    exact hT t ht
  obtain ⟨_, hu1⟩ := hu
  rw [hD x u hx hu1]
  unfold pairRowsG tripleRowsG
  rw [List.map_map, List.map_map]
  have eP : ∀ p : C × C, S.pairMean ⟨p.1, p.2, fun y a b => mainP S g2 p.1 p.2 y a b
      + M.movP p y a b, Dp p, Lp p⟩ x u = meanP S (mainP S g2 p.1 p.2) p.1 p.2 x u
        + meanP S (M.movP p) p.1 p.2 x u := fun p => meanP_add S _ _ _ _ x u
  have eT : ∀ t : C × C × C, S.tripleMean ⟨t.1, t.2.1, t.2.2, fun X Y Z A B D =>
      mainT S g3 t.1 t.2.1 t.2.2 X Y Z A B D + M.movT S t X Y Z A B D, Dt t, Lt t⟩ x u =
        meanT S (mainT S g3 t.1 t.2.1 t.2.2) t.1 t.2.1 t.2.2 x u
        + meanT S (M.movT S t) t.1 t.2.1 t.2.2 x u := fun t => meanT_add S _ _ _ _ _ x u
  simp only [Function.comp_def]
  rw [List.map_congr_left fun p _ => eP p, List.map_congr_left fun t _ => eT t, list_sum_add,
    list_sum_add, sum_meanP_main S g2 M.ps hWP x u, sum_meanT_main S g3 M.ts hWT x u]
  have hmov := moved_total M S x u hP hT hside hW hu1
  have hG1 : ∑ i, g1 (S.cls i) (u i) = ∑ q, ncl S.cls q * g1 q 0
      + ∑ q, ucl S.cls u q * (g1 q 1 - g1 q 0) := by
    simp_rw [hA _ (u _)]
    rw [sum_add_distrib, sum_cls S.cls (fun q => g1 q 0),
      sum_cls_u S.cls u (fun q => g1 q 1 - g1 q 0)]
  have hq : ∀ q, (shC M q - mgC M q) * (ucl S.cls u q / ncl S.cls q) =
      ucl S.cls u q * (g1 q 1 - g1 q 0) + M.lam * ucl S.cls u q := by
    intro q
    by_cases hn : ncl S.cls q = 0
    · rw [ucl_eq_zero S.cls u q hn]; simp
    · have e : (shC M q - mgC M q) * (ucl S.cls u q / ncl S.cls q) =
          (shC M q - mgC M q) / ncl S.cls q * ucl S.cls u q := by ring
      rw [e, hS q hn]
      ring
  rw [sum_congr rfl fun q _ => hq q, sum_add_distrib, ← mul_sum, sum_ucl, hu1] at hmov
  linear_combination hG1 - hmov - hc

/-! ## The forms of Lemma 4.3 over points -/

variable (S : System C ι) (hpos : ∀ r, 0 < S.h r)

/-- `p_rᵗ Q p_s` for `p_r = (1 − a) e_r + a e_{r′}`, `p_s = (1 − b) e_s + b e_{s′}`. -/
noncomputable def pq (Q : Matrix S.Lab S.Lab ℝ) (r s : C) (a b : ℝ) : ℝ :=
  (1 - a) * (1 - b) * Q (S.plain r) (S.plain s) + a * (1 - b) * Q (mkd S hpos r) (S.plain s)
    + (1 - a) * b * Q (S.plain r) (mkd S hpos s) + a * b * Q (mkd S hpos r) (mkd S hpos s)

theorem sum_pvec (u : ι → ℝ) (i : ι) (f : S.Lab → ℝ) :
    ∑ l, S.pvec u i l * f l =
      (1 - u i) * f (S.plain (S.cls i)) + u i * f (mkd S hpos (S.cls i)) := by
  have hne : S.plain (S.cls i) ≠ mkd S hpos (S.cls i) := fun e => by
    have := congrArg (fun l : S.Lab => l.1.2) e
    simp [System.plain, mkd, System.marked] at this
  rw [Fintype.sum_eq_add _ _ hne]
  · simp [System.pvec, System.plain, mkd, System.marked]
  · intro l ⟨h1, h2⟩
    have h1' : l.1 ≠ (S.cls i, false) := fun e => h1 (Subtype.ext e)
    have h2' : l.1 ≠ (S.cls i, true) := fun e => h2 (Subtype.ext e)
    simp [System.pvec, h1', h2']

theorem pvec_dot (Q : Matrix S.Lab S.Lab ℝ) (u : ι → ℝ) (i j : ι) :
    S.pvec u i ⬝ᵥ Q *ᵥ S.pvec u j = pq S hpos Q (S.cls i) (S.cls j) (u i) (u j) := by
  have e : ∀ l, (Q *ᵥ S.pvec u j) l = ∑ l', S.pvec u j l' * Q l l' := fun l => by
    simp only [mulVec, dotProduct]; exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [dotProduct, e, sum_pvec S hpos]
  unfold pq; ring

/-- **The mean form over points**: one-point part `p_rᵗ Q p_r` (`Z_k(1) = 1`) and pair part
`p_rᵗ Q p_s Z_k(x)`. -/
theorem decomp_gmean (k : ℕ) (Q : Matrix S.Lab S.Lab ℝ) :
    Decomp S (S.Gmean k Q) 0 (fun r a => pq S hpos Q r r a a)
      (fun r s y a b => pq S hpos Q r s a b * D4Packing.Engine.Zk k y)
      (fun _ _ _ _ _ _ _ _ _ => 0) := by
  intro x u hx _
  have hxx : ∀ i, inner ℝ (x i) (x i) = (1 : ℝ) := fun i => by
    rw [real_inner_self_eq_norm_sq, hx i, one_pow]
  unfold System.Gmean
  simp only [pvec_dot S hpos]
  rw [sum_sum_eq_diag_add]
  simp only [hxx, D4Packing.Engine.Zk_one, mul_one]
  simp [sum3, at3]

/-- The mean form's one-point part as `α + β a + γ a²`, `γ = V(r, r)`. -/
theorem pq_diag (Q : Matrix S.Lab S.Lab ℝ) (r : C) (a : ℝ) :
    pq S hpos Q r r a a = Q (S.plain r) (S.plain r)
      + (Q (mkd S hpos r) (S.plain r) + Q (S.plain r) (mkd S hpos r) - 2 * Q (S.plain r) (S.plain r)) * a
      + (Q (mkd S hpos r) (mkd S hpos r) - Q (mkd S hpos r) (S.plain r)
          - Q (S.plain r) (mkd S hpos r) + Q (S.plain r) (S.plain r)) * a ^ 2 := by
  unfold pq; ring

/-- The mean form with an affine one-point part (`Decomp.quad`). -/
theorem decomp_gmean_aff (k : ℕ) (Q : Matrix S.Lab S.Lab ℝ) :
    Decomp S (S.Gmean k Q) 0
      (fun r a => Q (S.plain r) (S.plain r)
        + (Q (mkd S hpos r) (mkd S hpos r) - Q (S.plain r) (S.plain r)) * a)
      (fun r s y a b => pq S hpos Q r s a b * D4Packing.Engine.Zk k y
        - (Q (mkd S hpos r) (mkd S hpos r) - Q (mkd S hpos r) (S.plain r)
          - Q (S.plain r) (mkd S hpos r) + Q (S.plain r) (S.plain r)) * a * b)
      (fun _ _ _ _ _ _ _ _ _ => 0) := by
  refine ((decomp_gmean S hpos k Q).quad _ _ _ (pq_diag S hpos Q)).congr (fun _ _ => rfl) rfl
    (fun r a => ?_) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ => rfl)
  ring

/-- **The random form over points** (`grand_eq`). -/
theorem decomp_grand (k : ℕ) (Q : Matrix S.Lab S.Lab ℝ) :
    Decomp S (S.Grand k Q) 0
      (fun r a => a * Q (mkd S hpos r) (mkd S hpos r) + (1 - a) * Q (S.plain r) (S.plain r))
      (fun r s y a b => (a * Q (mkd S hpos r) (S.plain s) + b * Q (S.plain r) (mkd S hpos s)
          + (1 - a - b) * Q (S.plain r) (S.plain s)) * D4Packing.Engine.Zk k y)
      (fun _ _ _ _ _ _ _ _ _ => 0) := by
  intro x u hx hu
  have hxx : ∀ i, inner ℝ (x i) (x i) = (1 : ℝ) := fun i => by
    rw [real_inner_self_eq_norm_sq, hx i, one_pow]
  rw [grand_eq S hpos k Q x u hu]
  simp only [hxx, D4Packing.Engine.Zk_one, mul_one]
  simp [sum3, at3]

/-- The correction `− Σ_i u_i δ_{r_i} V(r_i, r_i)` of the discount form of Lemma C.1 (b):
`Gdisc = Grand + discCorr`. -/
theorem gdisc_eq (k : ℕ) (Q : Matrix S.Lab S.Lab ℝ) (δ : C → ℝ) (x : ι → E4) (u : ι → ℝ) :
    S.Gdisc k Q δ x u = S.Grand k Q x u
      + ∑ i, (- (δ (S.cls i) * S.V Q (S.cls i) (S.cls i) (hpos _) (hpos _)) * u i) := by
  unfold System.Gdisc
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [hpos (S.cls i), ↓reduceDIte]; ring

/-- A one-point part linear in the mark. -/
theorem decomp_lin (f : C → ℝ) :
    Decomp S (fun _ u => ∑ i, f (S.cls i) * u i) 0 (fun r a => f r * a)
      (fun _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ _ => 0) := by
  intro x u _ _
  simp [sum2, sum3, at3]

/-- **The discount form over points**: the random form's parts, the one-point part gaining
`− δ_r V(r, r) a`. -/
theorem decomp_gdisc (k : ℕ) (Q : Matrix S.Lab S.Lab ℝ) (δ : C → ℝ) :
    Decomp S (S.Gdisc k Q δ) 0
      (fun r a => a * Q (mkd S hpos r) (mkd S hpos r) + (1 - a) * Q (S.plain r) (S.plain r)
        + - (δ r * S.V Q r r (hpos r) (hpos r)) * a)
      (fun r s y a b => (a * Q (mkd S hpos r) (S.plain s) + b * Q (S.plain r) (mkd S hpos s)
          + (1 - a - b) * Q (S.plain r) (S.plain s)) * D4Packing.Engine.Zk k y)
      (fun _ _ _ _ _ _ _ _ _ => 0) :=
  ((decomp_grand S hpos k Q).add (decomp_lin S fun r => - (δ r * S.V Q r r (hpos r) (hpos r)))).congr
    (fun x u => gdisc_eq S hpos k Q δ x u) (by ring) (fun _ _ => rfl) (fun _ _ _ _ _ => by ring)
    (fun _ _ _ _ _ _ _ _ _ => by ring)

/-! ## The three-point forms -/

include hpos in
/-- **`FormData.ups` over points** (`ups_eq`): `G1` affine (`G1_affine`). -/
theorem FormData.decomp_ups (fd : FormData C) :
    Decomp S (fd.ups S) 0 (fd.G1 S) (fd.G2 S) (fd.G3 S) := by
  intro x u hx hu
  rw [fd.ups_eq S hpos x hx u hu]; ring

omit [Fintype ι] in
theorem FormData.affine1_G1 (fd : FormData C) : Affine1 (fd.G1 S) := fd.G1_affine S

/-! ## Mark moments with coefficients by class -/

/-- A polynomial of degree at most `2` in the marks whose coefficients depend on the classes only:
`c0 + Σ_i (e_{r_i} + b_{r_i} u_i + d_{r_i} u_i²) + Σ_{i ≠ j} A_{r_i r_j} u_i u_j`. -/
structure ClassPoly2 (C : Type) where
  /-- The constant. -/
  c0 : ℚ
  /-- The constant per point of class `r`. -/
  e : C → ℚ
  /-- The linear coefficient of a mark of class `r`. -/
  b : C → ℚ
  /-- The coefficient of the square of a mark of class `r`. -/
  d : C → ℚ
  /-- The coefficient of the product of the marks of two distinct points of classes `r`, `s`. -/
  A : C → C → ℚ

namespace ClassPoly2

variable (m : ClassPoly2 C)

/-- The value at the marks `u`. -/
noncomputable def eval (u : ι → ℝ) : ℝ :=
  (m.c0 : ℝ) + ∑ i, ((m.e (S.cls i) : ℝ) + (m.b (S.cls i) : ℝ) * u i
    + (m.d (S.cls i) : ℝ) * u i ^ 2) + sum2 (fun i j => (m.A (S.cls i) (S.cls j) : ℝ) * u i * u j)

/-- The term of `IsTermF.moment` it is. -/
theorem eval_eq_poly2 (u : ι → ℝ) :
    m.eval S u = System.poly2 ((m.c0 : ℝ) + ∑ i, (m.e (S.cls i) : ℝ)) (fun i => (m.b (S.cls i) : ℝ))
      (fun i j => if i = j then (m.d (S.cls i) : ℝ) else m.A (S.cls i) (S.cls j)) u := by
  unfold eval System.poly2
  rw [sum_sum_eq_diag_add, sum_add_distrib, sum_add_distrib]
  simp only [↓reduceIte]
  have : sum2 (fun i j => (if i = j then (m.d (S.cls i) : ℝ) else m.A (S.cls i) (S.cls j)) * u i
      * u j) = sum2 (fun i j => (m.A (S.cls i) (S.cls j) : ℝ) * u i * u j) := by
    unfold sum2
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    dsimp only
    simp only [Ne.symm (ne_of_mem_erase hj), ↓reduceIte]
  rw [this]
  have e : ∀ i, (m.d (S.cls i) : ℝ) * u i ^ 2 = (m.d (S.cls i) : ℝ) * u i * u i := fun i => by ring
  simp only [e]; ring

/-- A moment nonnegative on `𝒰` is a term of `IsTermF`. -/
theorem isTermF (hN : ∀ u ∈ S.U, 0 ≤ m.eval S u) :
    D4Packing.MarkedExplicit.IsTermF S (fun _ u => m.eval S u) := by
  have e : (fun (_ : ι → E4) u => m.eval S u) = fun _ u => System.poly2
      ((m.c0 : ℝ) + ∑ i, (m.e (S.cls i) : ℝ))
      (fun i => (m.b (S.cls i) : ℝ))
      (fun i j => if i = j then (m.d (S.cls i) : ℝ) else m.A (S.cls i) (S.cls j)) u := by
    funext _ u; exact m.eval_eq_poly2 S u
  rw [e]
  exact .moment _ _ _ fun u hu => (m.eval_eq_poly2 S u) ▸ hN u hu

/-- **A moment over points**, with its one-point part made affine (`Decomp.quad`). -/
theorem decomp :
    Decomp S (fun _ u => m.eval S u) (m.c0 : ℝ)
      (fun r a => (m.e r : ℝ) + (m.b r : ℝ) * a + (m.d r : ℝ) * a)
      (fun r s _ a b => ((m.A r s : ℝ) - m.d r) * a * b) (fun _ _ _ _ _ _ _ _ _ => 0) := by
  have h0 : Decomp S (fun _ u => m.eval S u) (m.c0 : ℝ)
      (fun r a => (m.e r : ℝ) + (m.b r : ℝ) * a + (m.d r : ℝ) * a ^ 2)
      (fun r s _ a b => (m.A r s : ℝ) * a * b) (fun _ _ _ _ _ _ _ _ _ => 0) := by
    intro x u _ _
    simp [eval, sum3, at3]
  refine (h0.quad (fun r => (m.e r : ℝ)) (fun r => (m.b r : ℝ)) (fun r => (m.d r : ℝ))
    (fun q a => by ring)).congr (fun _ _ => rfl) rfl (fun q a => by ring)
    (fun r s y a b => by ring) (fun _ _ _ _ _ _ _ _ _ => rfl)

/-- The sum of two moments. -/
def add (m m' : ClassPoly2 C) : ClassPoly2 C :=
  ⟨m.c0 + m'.c0, fun r => m.e r + m'.e r, fun r => m.b r + m'.b r, fun r => m.d r + m'.d r,
    fun r s => m.A r s + m'.A r s⟩

theorem eval_add (m m' : ClassPoly2 C) (u : ι → ℝ) :
    (m.add m').eval S u = m.eval S u + m'.eval S u := by
  unfold add eval sum2
  push_cast
  simp only [add_mul, sum_add_distrib]
  ring

/-- A nonnegative multiple of a moment. -/
def smul (w : ℚ) (m : ClassPoly2 C) : ClassPoly2 C :=
  ⟨w * m.c0, fun r => w * m.e r, fun r => w * m.b r, fun r => w * m.d r,
    fun r s => w * m.A r s⟩

theorem eval_smul (w : ℚ) (m : ClassPoly2 C) (u : ι → ℝ) :
    (m.smul w).eval S u = w * m.eval S u := by
  unfold smul eval sum2
  push_cast
  rw [mul_add, mul_add, mul_sum, mul_sum]
  congr 1
  · congr 1
    exact sum_congr rfl fun i _ => by ring
  · exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring

end ClassPoly2

end D4Packing.MarkedBridge
