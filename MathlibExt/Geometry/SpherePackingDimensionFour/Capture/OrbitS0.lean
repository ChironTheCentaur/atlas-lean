/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitFamily

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# Orbit sums of a sum of squares of quadratics

The generator certificate of a class B row has a dense part `S = Σ_j q_j²`, with `17` quadratics
`q_j` in the `96` equivariant coordinates. This file reduces the orbit sum `Σ_k S(famW k z)` to
`Σ_o A_o · Σ_k r_o(famW k z)` over orbit representatives `r_o`, from data a kernel can check.

Monomials of degree at most `4` are sorted lists `[a, b, c, d]` of indices `≤ 96`, the index `96`
standing for the constant `1` (`yh`). The set of them is `C4` (`3,921,225` lists).

* `sq_eq_C4` (**splits**): `Σ_j q_j² = Σ_{m ∈ C4} coefF m · m`, where `coefF m` sums the Gram
  entries `G(u, v) = Σ_j q_j(u) q_j(v)` over the pairs of quadratic monomials whose product is
  `m`; `coefF_eq` computes it from at most three entries (`kform`).
* `reyn_route` (**routing**): if `m` is a reordering of the image of `r` under a stored signed
  permutation, the orbit sum of `m` is `±` that of `r`.
* `sum_C4_eq_list` (**partition**): a duplicate-free list of `3,921,225` codes of members of
  `C4` lists all of `C4`.
-/

open Finset

namespace D4Packing.Capture.Files

open OrbitSum

/-! ### Monomials as lists of indices -/

/-- `ŷ_i`: the coordinate `z_i` for `i < 96`, and `1` otherwise (the padding index `96`). -/
def yh (z : Fin 96 → ℝ) (i : ℕ) : ℝ := if h : i < 96 then z ⟨i, h⟩ else 1

/-- The monomial `Π_{i ∈ l} ŷ_i` of a list of indices. -/
def evL (l : List ℕ) (z : Fin 96 → ℝ) : ℝ := (l.map (yh z)).prod

lemma evL_perm {l l' : List ℕ} (h : l.Perm l') (z : Fin 96 → ℝ) : evL l z = evL l' z :=
  (h.map _).prod_eq

lemma evL_four (a b c d : ℕ) (z : Fin 96 → ℝ) :
    evL [a, b, c, d] z = yh z a * yh z b * yh z c * yh z d := by
  simp [evL]; ring

/-- The index map of a signed permutation on `ℕ`, fixing every index `≥ 96`. -/
def pN (σ : SPerm 96) (i : ℕ) : ℕ := if h : i < 96 then (σ.p ⟨i, h⟩).val else i

/-- The sign of a signed permutation at an index (`1` at indices `≥ 96`). -/
def sN (σ : SPerm 96) (i : ℕ) : ℝ := if h : i < 96 then (if σ.neg ⟨i, h⟩ then -1 else 1) else 1

lemma pN_lt (σ : SPerm 96) {i : ℕ} (h : i < 96) : pN σ i < 96 := by
  simp only [pN, h, dite_true]; exact (σ.p _).2

lemma pN_le (σ : SPerm 96) {i : ℕ} (h : i ≤ 96) : pN σ i ≤ 96 := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact (pN_lt σ h).le
  · simp [pN]

lemma sN_mul_self (σ : SPerm 96) (i : ℕ) : sN σ i * sN σ i = 1 := by
  unfold sN; split_ifs <;> norm_num

lemma yh_act (σ : SPerm 96) (z : Fin 96 → ℝ) (i : ℕ) :
    yh (σ.act z) i = sN σ i * yh z (pN σ i) := by
  by_cases h : i < 96
  · have h' : (σ.p ⟨i, h⟩).val < 96 := (σ.p _).2
    simp only [yh, sN, pN, h, h', dite_true, SPerm.act]
    split_ifs <;> simp
  · simp [yh, sN, pN, h]

/-- A signed permutation sends the monomial of `l` to that of `l.map (pN σ)`, times its sign. -/
lemma evL_act (σ : SPerm 96) (l : List ℕ) (z : Fin 96 → ℝ) :
    evL l (σ.act z) = (l.map (sN σ)).prod * evL (l.map (pN σ)) z := by
  induction l with
  | nil => simp [evL]
  | cons i l ih =>
    simp only [evL, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, yh_act]; ring

lemma prod_sN_sq (σ : SPerm 96) (l : List ℕ) : (l.map (sN σ)).prod * (l.map (sN σ)).prod = 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    calc sN σ i * (l.map (sN σ)).prod * (sN σ i * (l.map (sN σ)).prod)
        = (sN σ i * sN σ i) * ((l.map (sN σ)).prod * (l.map (sN σ)).prod) := by ring
      _ = 1 := by rw [sN_mul_self, ih, one_mul]

/-- The orbit sum `Σ_k m(famW k z)` of a monomial. -/
noncomputable def orbE (m : List ℕ) (z : Fin 96 → ℝ) : ℝ := ∑ k : Fin 1152, evL m (famW k z)

/-- **Routing.** If `m` is a reordering of the image of `r` under the stored element `w`, the
orbit sum of `m` is the sign of `w` on `r` times the orbit sum of `r`. -/
theorem reyn_route (w : Fin 1152) (r m : List ℕ) (h : (r.map (pN (famS w))).Perm m)
    (z : Fin 96 → ℝ) :
    orbE m z = (r.map (sN (famS w))).prod * orbE r z := by
  have hv : ∀ v, evL m v = (r.map (sN (famS w))).prod * evL r (famW w v) := by
    intro v
    rw [famW, evL_act, ← evL_perm h, ← mul_assoc, prod_sN_sq, one_mul]
  unfold orbE
  simp only [hv, ← Finset.mul_sum]
  exact congrArg _ (sum_fam_comp_left (famPerm_famW w) (fun y => evL r y) z)

/-! ### Stored elements at the level of index maps -/

lemma p_eq_of_act_eq (σ τ : SPerm 96) (h : σ.act = τ.act) (c : Fin 96) : σ.p c = τ.p c := by
  by_contra hne
  have := congrFun (congrFun h (fun d => if d = σ.p c then (1 : ℝ) else 0)) c
  simp only [SPerm.act, if_pos rfl, if_neg (Ne.symm hne)] at this
  split_ifs at this <;> norm_num at this

/-- `famW w ∘ famW j = famW k` read on index maps: `pN_j ∘ pN_w = pN_k`. -/
lemma pN_comp_of (w j k : Fin 1152) (h : famW w ∘ famW j = famW k) (i : ℕ) :
    pN (famS j) (pN (famS w) i) = pN (famS k) i := by
  have hc : ((famS w).comp (famS j)).act = (famS k).act := by
    have h' : (famS w).act ∘ (famS j).act = (famS k).act := h
    rw [← h']; funext y; exact (SPerm.act_comp _ _ y).symm
  by_cases hi : i < 96
  · have hp := p_eq_of_act_eq _ _ hc ⟨i, hi⟩
    simp only [SPerm.comp] at hp
    simp only [pN, hi, dite_true, (famS w).p ⟨i, hi⟩ |>.2, hp]
  · simp [pN, hi]

/-- Index maps of stored elements compose inside the family. -/
lemma exists_pN_comp (w j : Fin 1152) : ∃ k : Fin 1152, ∀ i,
    pN (famS j) (pN (famS w) i) = pN (famS k) i := by
  obtain ⟨π, hπ⟩ := famPerm_famW w
  exact ⟨π j, pN_comp_of w j (π j) (hπ j)⟩

lemma pN_famS_zero (i : ℕ) : pN (famS 0) i = i := by
  by_cases hi : i < 96
  · simp [pN, hi, (root_ok ⟨i, hi⟩).1]
  · simp [pN, hi]

/-- Every stored index map has a left inverse in the family. -/
lemma exists_pN_inv (w : Fin 1152) : ∃ j : Fin 1152, ∀ i, pN (famS j) (pN (famS w) i) = i := by
  obtain ⟨π, hπ⟩ := famPerm_famW w
  refine ⟨π.symm 0, fun i => ?_⟩
  rw [pN_comp_of w (π.symm 0) 0 (by rw [hπ, Equiv.apply_symm_apply]) i]
  exact pN_famS_zero i

/-! ### A sorting network on four indices -/

/-- `min` in kernel-friendly form. -/
def mnK (x y : ℕ) : ℕ := cond (Nat.ble x y) x y

/-- `max` in kernel-friendly form. -/
def mxK (x y : ℕ) : ℕ := cond (Nat.ble x y) y x

lemma mnK_eq (x y : ℕ) : mnK x y = min x y := by
  unfold mnK
  cases h : Nat.ble x y
  · have : ¬ x ≤ y := fun h' => by simp [Nat.ble_eq_true_of_le h'] at h
    simp; omega
  · have := Nat.le_of_ble_eq_true h
    simp; omega

lemma mxK_eq (x y : ℕ) : mxK x y = max x y := by
  unfold mxK
  cases h : Nat.ble x y
  · have : ¬ x ≤ y := fun h' => by simp [Nat.ble_eq_true_of_le h'] at h
    simp; omega
  · have := Nat.le_of_ble_eq_true h
    simp; omega

/-- A five-comparator sorting network on four numbers. -/
def net (x0 x1 x2 x3 : ℕ) : List ℕ :=
  let y0 := mnK x0 x1; let y1 := mxK x0 x1; let y2 := mnK x2 x3; let y3 := mxK x2 x3
  let z0 := mnK y0 y2; let z2 := mxK y0 y2; let z1 := mnK y1 y3; let z3 := mxK y1 y3
  [z0, mnK z1 z2, mxK z1 z2, z3]

lemma net_eq (x0 x1 x2 x3 : ℕ) : net x0 x1 x2 x3 =
    [min (min x0 x1) (min x2 x3), min (min (max x0 x1) (max x2 x3)) (max (min x0 x1) (min x2 x3)),
      max (min (max x0 x1) (max x2 x3)) (max (min x0 x1) (min x2 x3)),
      max (max x0 x1) (max x2 x3)] := by
  simp only [net, mnK_eq, mxK_eq]

lemma cs_perm (a b : ℕ) : [min a b, max a b].Perm [a, b] := by
  rcases le_total a b with h | h
  · simp [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; exact List.Perm.swap _ _ _

lemma net_perm (x0 x1 x2 x3 : ℕ) : (net x0 x1 x2 x3).Perm [x0, x1, x2, x3] := by
  simp only [net, mnK_eq, mxK_eq]
  set y0 := min x0 x1; set y1 := max x0 x1; set y2 := min x2 x3; set y3 := max x2 x3
  have h1 : [y0, y1, y2, y3].Perm [x0, x1, x2, x3] :=
    (cs_perm x0 x1).append (cs_perm x2 x3)
  set z0 := min y0 y2; set z2 := max y0 y2; set z1 := min y1 y3; set z3 := max y1 y3
  have mid : ∀ a b c d : ℕ, [a, b, c, d].Perm [a, c, b, d] :=
    fun a b c d => List.Perm.cons a (List.Perm.swap c b [d])
  have h2 : [z0, z1, z2, z3].Perm [y0, y1, y2, y3] :=
    (mid _ _ _ _).trans (((cs_perm y0 y2).append (cs_perm y1 y3)).trans (mid _ _ _ _))
  have h3 : [z0, min z1 z2, max z1 z2, z3].Perm [z0, z1, z2, z3] :=
    List.Perm.cons z0 ((cs_perm z1 z2).append (List.Perm.refl [z3]))
  exact h3.trans (h2.trans h1)

lemma pairwise_four {a b c d : ℕ} : [a, b, c, d].Pairwise (· ≤ ·) ↔ a ≤ b ∧ b ≤ c ∧ c ≤ d := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  constructor
  · intro h; omega
  · intro h; omega

lemma net_sorted (x0 x1 x2 x3 : ℕ) : (net x0 x1 x2 x3).Pairwise (· ≤ ·) := by
  rw [net_eq, pairwise_four]; omega

/-- Two sorted reorderings of one list are equal. -/
lemma eq_of_perm_sorted {l l' : List ℕ} (h : l.Perm l') (hl : l.Pairwise (· ≤ ·))
    (hl' : l'.Pairwise (· ≤ ·)) : l = l' :=
  List.Perm.eq_of_pairwise' hl hl' h

/-! ### The monomials of degree at most two and four -/

/-- The quadratic monomials `a ≤ b ≤ 96`. -/
@[irreducible] def C2 : Finset (ℕ × ℕ) := (Finset.range 97 ×ˢ Finset.range 97).filter fun p => p.1 ≤ p.2

/-- The monomials of degree at most four: sorted lists `[a, b, c, d]` with `d ≤ 96`. -/
@[irreducible] def C4 : Finset (List ℕ) :=
  (range 97).biUnion fun d => (range (d + 1)).biUnion fun c => (range (c + 1)).biUnion fun b =>
    (range (b + 1)).image fun a => [a, b, c, d]

lemma mem_C4 {m : List ℕ} :
    m ∈ C4 ↔ ∃ a b c d, m = [a, b, c, d] ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d < 97 := by
  unfold C4
  simp only [mem_biUnion, mem_image, mem_range]
  constructor
  · rintro ⟨d, hd, c, hc, b, hb, a, ha, rfl⟩
    exact ⟨a, b, c, d, rfl, by omega, by omega, by omega, hd⟩
  · rintro ⟨a, b, c, d, rfl, h1, h2, h3, h4⟩
    exact ⟨d, h4, c, by omega, b, by omega, a, by omega, rfl⟩

lemma four_mem_C4 {a b c d : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (h4 : d < 97) :
    [a, b, c, d] ∈ C4 := mem_C4.2 ⟨a, b, c, d, rfl, h1, h2, h3, h4⟩

theorem count_C4 : ∑ d ∈ range 97, ∑ c ∈ range (d + 1), ∑ b ∈ range (c + 1), (b + 1) = 3921225 := by
  decide +kernel

theorem card_C4_le : C4.card ≤ 3921225 := by
  calc C4.card ≤ ∑ d ∈ range 97, ∑ c ∈ range (d + 1), ∑ b ∈ range (c + 1), (b + 1) := by
        unfold C4
        refine card_biUnion_le.trans (sum_le_sum fun d _ => card_biUnion_le.trans
          (sum_le_sum fun c _ => card_biUnion_le.trans (sum_le_sum fun b _ => ?_)))
        exact card_image_le.trans (by simp)
    _ = 3921225 := count_C4

/-! ### Codes of monomials -/

/-- The four indices of the code `a + 2⁷b + 2¹⁴c + 2²¹d`. -/
def dec (e : ℕ) : List ℕ := [e % 128, e / 128 % 128, e / 16384 % 128, e / 2097152 % 128]

lemma dec_inj {e e' : ℕ} (he : e < 2 ^ 28) (he' : e' < 2 ^ 28) (h : dec e = dec e') : e = e' := by
  simp only [dec, List.cons.injEq, and_true] at h
  omega

/-- **Partition.** A duplicate-free list of `3,921,225` codes below `2²⁸` of members of `C4`
lists every member of `C4` once. -/
theorem sum_C4_eq_list (L : List ℕ) (hnd : L.Nodup) (hlt : ∀ e ∈ L, e < 2 ^ 28)
    (hin : ∀ e ∈ L, dec e ∈ C4) (hlen : L.length = 3921225) (f : List ℕ → ℝ) :
    ∑ m ∈ C4, f m = (L.map fun e => f (dec e)).sum := by
  have hnd' : (L.map dec).Nodup :=
    (List.nodup_map_iff_inj_on hnd).2 fun e he e' he' h => dec_inj (hlt e he) (hlt e' he') h
  have hsub : (L.map dec).toFinset ⊆ C4 := by
    intro m hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hm)
    exact hin e he
  have hcard : C4.card ≤ (L.map dec).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd', List.length_map, hlen]
    exact card_C4_le
  rw [← Finset.eq_of_subset_of_card_le hsub hcard, List.sum_toFinset _ hnd', List.map_map]
  rfl

/-! ### Splits: a sum of squares of quadratics in the monomials of degree four -/

/-- The pair code `pid a b` of the quadratic monomial `a ≤ b`, in `0..4752`. -/
def pid (x y : ℕ) : ℕ := Nat.add (Nat.sub (Nat.mul x 97) (Nat.div (Nat.mul x (Nat.sub x 1)) 2))
  (Nat.sub y x)

/-- The quadratic monomial of a pair. -/
def ev2 (u : ℕ × ℕ) (z : Fin 96 → ℝ) : ℝ := yh z u.1 * yh z u.2

/-- The sum of squares `Σ_{j < 17} (Σ_{u ∈ C2} q_j(pid u) · u)²`. -/
noncomputable def sqS (q : ℕ → ℕ → ℤ) (z : Fin 96 → ℝ) : ℝ :=
  ∑ j ∈ range 17, (∑ u ∈ C2, (q j (pid u.1 u.2) : ℝ) * ev2 u z) ^ 2

/-- The Gram entry `G(u, v) = Σ_j q_j(u) q_j(v)` of two quadratic monomials. -/
def gram (q : ℕ → ℕ → ℤ) (u v : ℕ × ℕ) : ℤ := ∑ j ∈ range 17, q j (pid u.1 u.2) * q j (pid v.1 v.2)

lemma gram_comm (q : ℕ → ℕ → ℤ) (u v : ℕ × ℕ) : gram q u v = gram q v u := by
  unfold gram; exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The sorted product monomial of two quadratic monomials. -/
def srt (p : (ℕ × ℕ) × (ℕ × ℕ)) : List ℕ := net p.1.1 p.1.2 p.2.1 p.2.2

lemma srt_mem (p : (ℕ × ℕ) × (ℕ × ℕ)) (hp : p ∈ C2 ×ˢ C2) : srt p ∈ C4 := by
  simp only [C2, mem_product, mem_filter, mem_range] at hp
  rw [srt, net_eq]
  exact four_mem_C4 (by omega) (by omega) (by omega) (by omega)

/-- The coefficient of the monomial `m` in `Σ_j q_j²`: the Gram entries of its splits. -/
def coefF (q : ℕ → ℕ → ℤ) (m : List ℕ) : ℤ :=
  ∑ p ∈ (C2 ×ˢ C2).filter (fun p => srt p = m), gram q p.1 p.2

/-- **Splits.** `Σ_j q_j² = Σ_{m ∈ C4} coefF m · m`. -/
theorem sq_eq_C4 (q : ℕ → ℕ → ℤ) (z : Fin 96 → ℝ) :
    sqS q z = ∑ m ∈ C4, (coefF q m : ℝ) * evL m z := by
  have h1 : sqS q z = ∑ p ∈ C2 ×ˢ C2, (gram q p.1 p.2 : ℝ) * evL (srt p) z := by
    unfold sqS
    simp only [sq, Finset.sum_mul_sum, Finset.sum_product, gram]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [srt, evL_perm (net_perm _ _ _ _), evL_four]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ev2]; ring
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := srt) (t := C4) srt_mem]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coefF, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [(Finset.mem_filter.1 hp).2]

/-! ### The coefficient from at most three Gram entries -/

/-- The coefficient of `[a, b, c, d]` from the Gram entries of its (at most three) splits. -/
def kform (G : ℕ × ℕ → ℕ × ℕ → ℤ) (a b c d : ℕ) : ℤ :=
  (if a = d then 1 else 2) * G (a, b) (c, d) +
  (if b = c then 0 else (if a = b ∧ c = d then 1 else 2) * G (a, c) (b, d)) +
  (if a = b ∨ c = d then 0 else 2 * G (a, d) (b, c))

/-- The ordered splits of `[a, b, c, d]` into two quadratic monomials. -/
def splitsF (a b c d : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  {((a, b), (c, d)), ((c, d), (a, b)), ((a, c), (b, d)), ((b, d), (a, c)), ((a, d), (b, c)),
    ((b, c), (a, d))}

lemma fiber_eq {a b c d : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (h4 : d < 97) :
    (C2 ×ˢ C2).filter (fun p => srt p = [a, b, c, d]) = splitsF a b c d := by
  ext ⟨⟨x, y⟩, ⟨u, v⟩⟩
  unfold C2
  simp only [mem_filter, mem_product, mem_range, srt, net_eq, List.cons.injEq, and_true,
    splitsF, mem_insert, mem_singleton, Prod.mk.injEq]
  omega

lemma sum_insert_ite {α : Type*} [DecidableEq α] (f : α → ℤ) (x : α) (s : Finset α) :
    ∑ y ∈ insert x s, f y = (if x ∈ s then 0 else f x) + ∑ y ∈ s, f y := by
  split_ifs with h
  · rw [Finset.insert_eq_of_mem h, zero_add]
  · rw [Finset.sum_insert h]

lemma sum_splitsF (G : ℕ × ℕ → ℕ × ℕ → ℤ) (hG : ∀ u v, G u v = G v u) {a b c d : ℕ}
    (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) :
    ∑ p ∈ splitsF a b c d, G p.1 p.2 = kform G a b c d := by
  unfold splitsF kform
  have s1 := hG (c, d) (a, b)
  have s2 := hG (b, d) (a, c)
  have s3 := hG (b, c) (a, d)
  rcases Nat.lt_or_eq_of_le h1 with h1 | rfl <;> rcases Nat.lt_or_eq_of_le h2 with h2 | rfl <;>
    rcases Nat.lt_or_eq_of_le h3 with h3 | rfl <;>
    simp (disch := omega) only [sum_insert_ite, sum_singleton, mem_insert, mem_singleton,
      Prod.mk.injEq, if_pos, if_neg, true_and, and_true, true_or, or_true, and_self, or_self,
      zero_add, add_zero, if_true, if_false, ite_true, ite_false] <;>
    omega

/-- The coefficient `coefF` of a monomial of `C4` is the kernel's formula `kform`. -/
theorem coefF_eq (q : ℕ → ℕ → ℤ) {a b c d : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d)
    (h4 : d < 97) : coefF q [a, b, c, d] = kform (gram q) a b c d := by
  rw [coefF, fiber_eq h1 h2 h3 h4]
  exact sum_splitsF (gram q) (gram_comm q) h1 h2 h3

/-! ### Packed lanes: seventeen products from one multiplication -/

/-- Base-`B` digits: `X = Σ_{j < n} (X / Bʲ mod B) Bʲ` for `X < Bⁿ`. -/
theorem digits_sum (B : ℕ) (hB : 0 < B) :
    ∀ (n X : ℕ), X < B ^ n → ∑ j ∈ range n, X / B ^ j % B * B ^ j = X
  | 0, X, h => by simp at h; simp [h]
  | n + 1, X, h => by
    rw [Finset.sum_range_succ']
    have ih := digits_sum B hB n (X / B) (by
      rw [Nat.div_lt_iff_lt_mul hB]; rwa [pow_succ] at h)
    have e : ∀ j, X / B ^ (j + 1) % B * B ^ (j + 1) = B * (X / B / B ^ j % B * B ^ j) := by
      intro j; rw [Nat.div_div_eq_div_mul, ← pow_succ']; ring
    simp only [e, ← Finset.mul_sum, ih, pow_zero, Nat.div_one, mul_one]
    exact Nat.div_add_mod X B

/-- **Packed lanes.** With lanes below `2⁴²`, the middle lane of the product of
`Σ_i a_i Bⁱ` and `Σ_j b_j B¹⁶⁻ʲ` (`B = 2¹²⁸`) is `Σ_j a_j b_j`. -/
theorem lane_eq (B : ℕ) (hB93 : 2 ^ 93 ≤ B) (a b : ℕ → ℕ) (ha : ∀ j < 17, a j < 2 ^ 42)
    (hb : ∀ j < 17, b j < 2 ^ 42) :
    (∑ i ∈ range 17, a i * B ^ i) * (∑ j ∈ range 17, b j * B ^ (16 - j)) / B ^ 16 % B =
      ∑ j ∈ range 17, a j * b j := by
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hB93
  -- the three parts of the product
  let X : ℕ → ℕ → ℕ := fun i j => if i < j then a i * b j * B ^ (i + (16 - j)) else 0
  let Y : ℕ → ℕ → ℕ := fun i j => if i = j then a i * b j else 0
  let Z : ℕ → ℕ → ℕ := fun i j => if j < i then a i * b j * B ^ (i - j - 1) else 0
  set low := ∑ i ∈ range 17, ∑ j ∈ range 17, X i j with hlow
  set mid := ∑ j ∈ range 17, a j * b j with hmid
  set high := ∑ i ∈ range 17, ∑ j ∈ range 17, Z i j with hhigh
  have hpt : ∀ i ∈ range 17, ∀ j ∈ range 17, a i * B ^ i * (b j * B ^ (16 - j)) =
      X i j + B ^ 16 * (Y i j + B * Z i j) := by
    intro i hi j hj
    have hi' := Finset.mem_range.1 hi
    have hj' := Finset.mem_range.1 hj
    simp only [X, Y, Z]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, h.ne, not_lt.2 h.le, if_true, if_false, add_zero, mul_zero]
      rw [pow_add]; ring
    · simp only [lt_irrefl, if_false, if_true, zero_add, add_zero, mul_zero]
      have e : B ^ i * B ^ (16 - i) = B ^ 16 := by rw [← pow_add, show i + (16 - i) = 16 by omega]
      calc a i * B ^ i * (b i * B ^ (16 - i)) = a i * b i * (B ^ i * B ^ (16 - i)) := by ring
        _ = _ := by rw [e]; ring
    · simp only [not_lt.2 h.le, h.ne', h, if_false, if_true, zero_add]
      have e : B ^ i * B ^ (16 - j) = B ^ 16 * (B * B ^ (i - j - 1)) := by
        rw [← pow_succ', ← pow_add, ← pow_add, show i + (16 - j) = 16 + (i - j - 1 + 1) by omega]
      calc a i * B ^ i * (b j * B ^ (16 - j)) = a i * b j * (B ^ i * B ^ (16 - j)) := by ring
        _ = _ := by rw [e]; ring
  have hY : ∑ i ∈ range 17, ∑ j ∈ range 17, Y i j = mid := by
    rw [hmid]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Y]
    rw [Finset.sum_ite_eq]; simp [Finset.mem_range.1 hi]
  have e1 : ∑ i ∈ range 17, ∑ j ∈ range 17, (X i j + B ^ 16 * (Y i j + B * Z i j)) =
      (∑ i ∈ range 17, ∑ j ∈ range 17, X i j) + B ^ 16 *
        ((∑ i ∈ range 17, ∑ j ∈ range 17, Y i j) + B * ∑ i ∈ range 17, ∑ j ∈ range 17, Z i j) := by
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have hsplit : (∑ i ∈ range 17, a i * B ^ i) * (∑ j ∈ range 17, b j * B ^ (16 - j)) =
      low + B ^ 16 * (mid + B * high) := by
    rw [Finset.sum_mul_sum,
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpt i hi j hj, e1, hY]
  have hlowlt : low < B ^ 16 := by
    have hle : low ≤ ∑ i ∈ range 17, ∑ j ∈ range 17, 2 ^ 84 * B ^ 15 := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      simp only [X]
      split_ifs with h
      · have h1 := ha i (Finset.mem_range.1 hi)
        have h2 := hb j (Finset.mem_range.1 hj)
        have hab : a i * b j ≤ 2 ^ 84 := by
          have := Nat.mul_lt_mul'' h1 h2; norm_num at this ⊢; omega
        have hp : B ^ (i + (16 - j)) ≤ B ^ 15 :=
          Nat.pow_le_pow_right hB (by have := Finset.mem_range.1 hj; omega)
        exact Nat.mul_le_mul hab hp
      · exact Nat.zero_le _
    refine lt_of_le_of_lt hle ?_
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    calc 17 * (17 * (2 ^ 84 * B ^ 15)) < 2 ^ 93 * B ^ 15 := by
          have : 0 < B ^ 15 := by positivity
          nlinarith
      _ ≤ B * B ^ 15 := Nat.mul_le_mul_right _ hB93
      _ = B ^ 16 := by ring
  have hmidlt : mid < B := by
    have hle : mid ≤ ∑ j ∈ range 17, 2 ^ 84 := by
      refine Finset.sum_le_sum fun j hj => ?_
      have h1 := ha j (Finset.mem_range.1 hj)
      have h2 := hb j (Finset.mem_range.1 hj)
      have := Nat.mul_lt_mul'' h1 h2; norm_num at this ⊢; omega
    refine lt_of_le_of_lt hle ?_
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact lt_of_lt_of_le (by norm_num) hB93
  rw [hsplit, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlowlt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmidlt]

/-! ### Kernel arithmetic helpers -/

lemma beqK (x y : ℕ) : Nat.beq x y = decide (x = y) := by
  rw [Bool.eq_iff_iff]; simp

lemma bleK (x y : ℕ) : Nat.ble x y = decide (x ≤ y) := by
  rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]

lemma bltK (x y : ℕ) : Nat.blt x y = decide (x < y) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt_eq]

lemma testBitK (S c : ℕ) : Nat.beq (Nat.land (Nat.shiftRight S c) 1) 1 = S.testBit c := by
  rw [beqK, Nat.testBit_eq_decide_div_mod_eq]
  congr 1
  rw [show Nat.land (Nat.shiftRight S c) 1 = (S >>> c) &&& 1 from rfl, Nat.and_one_is_mod,
    Nat.shiftRight_eq_div_pow]

lemma landK (e k : ℕ) : Nat.land e (2 ^ k - 1) = e % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod e k

lemma shrK (e k : ℕ) : Nat.shiftRight e k = e / 2 ^ k := Nat.shiftRight_eq_div_pow e k

/-- The digits of a code, as the kernel reads them. -/
def dg0 (e : ℕ) : ℕ := Nat.land e 127
/-- The second digit. -/
def dg1 (e : ℕ) : ℕ := Nat.land (Nat.shiftRight e 7) 127
/-- The third digit. -/
def dg2 (e : ℕ) : ℕ := Nat.land (Nat.shiftRight e 14) 127
/-- The fourth digit. -/
def dg3 (e : ℕ) : ℕ := Nat.land (Nat.shiftRight e 21) 127
/-- The sign bit (bit `28`) of a member entry. -/
def sbK (e : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight e 28) 1) 1
/-- The code (bits `0..27`) of a member entry. -/
def codeK (e : ℕ) : ℕ := Nat.mod e 268435456

lemma dec_dg (e : ℕ) : dec e = [dg0 e, dg1 e, dg2 e, dg3 e] := by
  simp only [dec, dg0, dg1, dg2, dg3, shrK, show (127 : ℕ) = 2 ^ 7 - 1 from rfl, landK]
  norm_num [Nat.div_div_eq_div_mul]

lemma dg_lt (e : ℕ) : dg0 e < 128 ∧ dg1 e < 128 ∧ dg2 e < 128 ∧ dg3 e < 128 := by
  simp only [dg0, dg1, dg2, dg3, show (127 : ℕ) = 2 ^ 7 - 1 from rfl, landK]
  omega

lemma codeK_lt (e : ℕ) : codeK e < 2 ^ 28 := Nat.mod_lt _ (by norm_num)

/-- The sign `±1` of a bit. -/
def sgnR (b : Bool) : ℝ := cond b (-1) 1

/-- The sign `±1` of a bit, in `ℤ`. -/
def sgnZ (b : Bool) : ℤ := cond b (-1) 1

lemma sgnR_mul_self (b : Bool) : sgnR b * sgnR b = 1 := by cases b <;> norm_num [sgnR]

lemma sgnR_eq (b : Bool) : sgnR b = (sgnZ b : ℝ) := by cases b <;> simp [sgnR, sgnZ]

/-- The code of a list of four digits. -/
def encL : List ℕ → ℕ
  | [a, b, c, d] => Nat.add a (Nat.add (Nat.mul 128 b) (Nat.add (Nat.mul 16384 c) (Nat.mul 2097152 d)))
  | _ => 0

lemma dec_encL {a b c d : ℕ} (ha : a < 128) (hb : b < 128) (hc : c < 128) (hd : d < 128) :
    dec (encL [a, b, c, d]) = [a, b, c, d] := by
  simp only [encL, dec, Nat.add_eq, Nat.mul_eq, List.cons.injEq, and_true]
  omega

lemma encL_dec {e : ℕ} (he : e < 2 ^ 28) : encL (dec e) = e := by
  simp only [encL, dec, Nat.add_eq, Nat.mul_eq]
  omega

/-! ### The q table and the Gram entries from packed lanes -/

/-- A binary tree of leaves `(X, Y)`. -/
inductive NT where
  /-- A leaf. -/
  | lf (a b : ℕ)
  /-- A node. -/
  | nd (l r : NT)

/-- The leaf at index `i` of a tree of depth `d` (low bits of `i` choose the branch first). -/
def NT.get : ℕ → NT → ℕ → ℕ × ℕ :=
  fun d => Nat.rec (motive := fun _ => NT → ℕ → ℕ × ℕ)
    (fun t _ => NT.casesOn (motive := fun _ => ℕ × ℕ) t (fun a b => (a, b)) (fun _ _ => (0, 0)))
    (fun _ ih t i => NT.casesOn (motive := fun _ => ℕ × ℕ) t (fun _ _ => (0, 0))
      (fun l r => cond (Nat.beq (Nat.land i 1) 0) (ih l (Nat.shiftRight i 1))
        (ih r (Nat.shiftRight i 1)))) d

/-- The lane base `2¹²⁸`. -/
def BB : ℕ := 2 ^ 128
/-- The lane offset `C = 2⁴¹`. -/
def KC : ℕ := 2 ^ 41
/-- The offset `2¹²⁶` that keeps the `κ` field nonnegative. -/
def KO : ℕ := 2 ^ 126
/-- `2²¹⁷⁶`. -/
def M2176 : ℕ := 2 ^ 2176
/-- `2¹²⁸`. -/
def M128 : ℕ := 2 ^ 128
/-- `2 · 2¹²⁶`. -/
def KO2 : ℕ := 2 * 2 ^ 126

/-- Lane `j` of a packed number. -/
def laneOf (X j : ℕ) : ℕ := X / BB ^ j % BB

/-- A leaf `(X, Y)` of the q table: `X = Σ_j (q_j + C) Bʲ` with lanes below `2⁴²`, the low part of
`Y` is `X` with its lanes reversed, and the high part is `C Σ_j (q_j + C) + 2¹²⁶ − 17 C²/2`. -/
def LeafOK (p : ℕ × ℕ) : Prop :=
  p.1 < BB ^ 17 ∧ (∀ j < 17, laneOf p.1 j < 2 ^ 42) ∧
  p.2 % M2176 = ∑ j ∈ range 17, laneOf p.1 j * BB ^ (16 - j) ∧
  p.2 / M2176 = KC * ∑ j ∈ range 17, laneOf p.1 j + KO - 17 * KC * KC / 2

instance (p : ℕ × ℕ) : Decidable (LeafOK p) := by unfold LeafOK; infer_instance

/-- The generator coefficients `q_j(u) = lane_j − C` of a q table. -/
def qv (T : NT) (j u : ℕ) : ℤ := (laneOf (NT.get 13 T u).1 j : ℤ) - KC

/-- The packed product: `Σ_j (q_j(u) + C)(q_j(v) + C) + 2 · 2¹²⁶`. -/
def laneK (eu ev : ℕ × ℕ) : ℕ :=
  Nat.add (Nat.mod (Nat.shiftRight (Nat.mul eu.1 (Nat.mod ev.2 M2176)) 2048) M128) KO2

/-- `κ_u + κ_v + 2 · 2¹²⁶`. -/
def kapK (eu ev : ℕ × ℕ) : ℕ := Nat.add (Nat.shiftRight eu.2 2176) (Nat.shiftRight ev.2 2176)

lemma sum_sub_mul_sub (a b : ℕ → ℤ) (C : ℤ) :
    ∑ j ∈ range 17, (a j - C) * (b j - C) =
      ∑ j ∈ range 17, a j * b j - C * ∑ j ∈ range 17, a j - C * ∑ j ∈ range 17, b j + 17 * C * C := by
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

/-- **The Gram entry from packed lanes.** -/
theorem laneK_sub_kapK {eu ev : ℕ × ℕ} (hu : LeafOK eu) (hv : LeafOK ev) :
    (laneK eu ev : ℤ) - kapK eu ev =
      ∑ j ∈ range 17, ((laneOf eu.1 j : ℤ) - KC) * ((laneOf ev.1 j : ℤ) - KC) := by
  obtain ⟨hu1, hu2, -, hu4⟩ := hu
  obtain ⟨-, hv2, hv3, hv4⟩ := hv
  have hX : eu.1 = ∑ i ∈ range 17, laneOf eu.1 i * BB ^ i :=
    (digits_sum BB (by norm_num [BB]) 17 eu.1 hu1).symm
  have hlane : Nat.mod (Nat.shiftRight (Nat.mul eu.1 (Nat.mod ev.2 M2176)) 2048) M128 =
      ∑ j ∈ range 17, laneOf eu.1 j * laneOf ev.1 j := by
    have h2048 : (2 : ℕ) ^ 2048 = BB ^ 16 := by rw [BB, ← pow_mul]
    rw [show Nat.mod (Nat.shiftRight (Nat.mul eu.1 (Nat.mod ev.2 M2176)) 2048) M128 =
      eu.1 * (ev.2 % M2176) / 2 ^ 2048 % BB from by rw [shrK]; rfl, h2048, hv3]
    conv_lhs => rw [hX]
    exact lane_eq BB (by norm_num [BB]) _ _ hu2 hv2
  have hk : 17 * KC * KC / 2 ≤ KO := by norm_num [KC, KO]
  have hkap : (kapK eu ev : ℤ) = (KC * ∑ j ∈ range 17, laneOf eu.1 j + KO - 17 * KC * KC / 2 : ℕ) +
      (KC * ∑ j ∈ range 17, laneOf ev.1 j + KO - 17 * KC * KC / 2 : ℕ) := by
    simp only [kapK, Nat.add_eq, shrK, ← hu4, ← hv4, M2176]; push_cast; rfl
  have h17 : ((17 * KC * KC / 2 : ℕ) : ℤ) = 17 * KC * KC / 2 := by norm_num [KC]
  rw [laneK, Nat.add_eq, hlane, hkap, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
    sum_sub_mul_sub]
  push_cast
  have e2 : ((17 * KC * KC / 2 : ℕ) : ℤ) * 2 = 17 * (KC : ℤ) * KC := by norm_num [KC]
  simp only [KO2, KO] at *
  push_cast
  linarith [e2]

/-! ### The kernel's orbit-sum accumulator -/

/-- The value `A − B` of an accumulator pair. -/
def dZ (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

/-- Add `±w · G(u, v)` to the accumulator. -/
def addT (T : NT) (s : Bool) (w u v : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let eu := NT.get 13 T u; let ev := NT.get 13 T v
  let L := Nat.mul w (laneK eu ev); let K := Nat.mul w (kapK eu ev)
  cond s (Nat.add acc.1 K, Nat.add acc.2 L) (Nat.add acc.1 L, Nat.add acc.2 K)

/-- The Gram entry of two pair codes, as the kernel computes it. -/
def gK (T : NT) (u v : ℕ × ℕ) : ℤ :=
  (laneK (NT.get 13 T (pid u.1 u.2)) (NT.get 13 T (pid v.1 v.2)) : ℤ) -
    kapK (NT.get 13 T (pid u.1 u.2)) (NT.get 13 T (pid v.1 v.2))

lemma addT_spec (T : NT) (s : Bool) (w u v : ℕ) (acc : ℕ × ℕ) :
    dZ (addT T s w u v acc) = dZ acc + sgnZ s * w *
      ((laneK (NT.get 13 T u) (NT.get 13 T v) : ℤ) - kapK (NT.get 13 T u) (NT.get 13 T v)) := by
  cases s <;> simp only [addT, dZ, sgnZ, cond_true, cond_false, Nat.add_eq, Nat.mul_eq] <;>
    push_cast <;> ring

/-- Add `± coef(m)` of one member `m` (code and sign bit) to the accumulator. -/
def memAdd (T : NT) (e : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let a := dg0 e; let b := dg1 e; let c := dg2 e; let d := dg3 e; let s := sbK e
  let acc1 := addT T s (cond (Nat.beq a d) 1 2) (pid a b) (pid c d) acc
  let acc2 := cond (Nat.beq b c) acc1
    (addT T s (cond (Nat.beq a b && Nat.beq c d) 1 2) (pid a c) (pid b d) acc1)
  cond (Nat.beq a b || Nat.beq c d) acc2 (addT T s 2 (pid a d) (pid b c) acc2)

lemma memAdd_spec (T : NT) (e : ℕ) (acc : ℕ × ℕ) :
    dZ (memAdd T e acc) = dZ acc + sgnZ (sbK e) * kform (gK T) (dg0 e) (dg1 e) (dg2 e) (dg3 e) := by
  simp only [memAdd, kform, gK, beqK, ← Bool.decide_and, ← Bool.decide_or, Bool.cond_decide]
  split_ifs <;> simp only [addT_spec] <;> push_cast <;> ring

/-- The signed sum of the coefficients of a list of members. -/
def gsum (T : NT) : List ℕ → ℕ × ℕ :=
  fun l => List.rec (motive := fun _ => ℕ × ℕ) (0, 0) (fun e _ ih => memAdd T e ih) l

lemma gsum_spec (T : NT) (l : List ℕ) :
    dZ (gsum T l) =
      (l.map fun e => sgnZ (sbK e) * kform (gK T) (dg0 e) (dg1 e) (dg2 e) (dg3 e)).sum := by
  induction l with
  | nil => simp [gsum, dZ]
  | cons e l ih =>
    rw [show gsum T (e :: l) = memAdd T e (gsum T l) from rfl, memAdd_spec, ih, List.map_cons,
      List.sum_cons]
    ring

/-- The per-orbit value check: each group's signed sum is `vp − vn`. -/
def gok (T : NT) : List ((ℕ × List ℕ) × (ℕ × ℕ)) → Bool :=
  fun l => List.rec (motive := fun _ => Bool) true
    (fun g _ ih => (let r := gsum T g.1.2; Nat.beq (Nat.add r.1 g.2.2) (Nat.add r.2 g.2.1)) && ih) l

lemma gok_spec (T : NT) (l : List ((ℕ × List ℕ) × (ℕ × ℕ))) (h : gok T l = true) :
    ∀ g ∈ l, dZ (gsum T g.1.2) = (g.2.1 : ℤ) - g.2.2 := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [show gok T (g :: l) = ((let r := gsum T g.1.2;
      Nat.beq (Nat.add r.1 g.2.2) (Nat.add r.2 g.2.1)) && gok T l) from rfl] at h
    rw [Bool.and_eq_true, beqK, decide_eq_true_iff] at h
    intro g' hg'
    rcases List.mem_cons.1 hg' with rfl | hg'
    · have := h.1; simp only [Nat.add_eq, dZ] at this ⊢; omega
    · exact ih h.2 g' hg'

/-! ### The routing and minimality checks -/

/-- The image of an index `≤ 96` under a stored code `P` (`96` is fixed). -/
def imPK (P c : ℕ) : ℕ := cond (Nat.beq c 96) 96 (Nat.mod (Nat.mod (Nat.shiftRight P (Nat.mul 7 c)) 128) 96)

/-- The sign bit of an index under a stored sign code `S` (`false` at `96`). -/
def imSK (S c : ℕ) : Bool := cond (Nat.beq c 96) false (Nat.beq (Nat.land (Nat.shiftRight S c) 1) 1)

lemma imPK_eq (w : ℕ) {c : ℕ} (hc : c ≤ 96) : imPK (codeAt w).1 c = pN (famS w) c := by
  rcases Nat.lt_or_eq_of_le hc with hc | rfl
  · have : Nat.beq c 96 = false := by rw [beqK]; simp; omega
    have hp : pN (famS w) c = ((codeAt w).1 >>> (7 * c)) % 2 ^ 7 % 96 := by
      simp only [pN, hc, dite_true]; rfl
    rw [hp, imPK, this, cond_false, shrK, Nat.shiftRight_eq_div_pow]
    rfl
  · simp [imPK, pN]

lemma imSK_eq (w : ℕ) {c : ℕ} (hc : c ≤ 96) : sN (famS w) c = sgnR (imSK (codeAt w).2 c) := by
  rcases Nat.lt_or_eq_of_le hc with hc | rfl
  · have : Nat.beq c 96 = false := by rw [beqK]; simp; omega
    have hs : (famS w).neg ⟨c, hc⟩ = (codeAt w).2.testBit c := rfl
    simp only [sN, hc, dite_true, hs, imSK, this, cond_false, testBitK, sgnR]
    rcases Bool.eq_false_or_eq_true ((codeAt w).2.testBit c) with h | h <;> simp [h]
  · simp [imSK, sN, sgnR]

/-- The code of the sorted image of the monomial with code `r` under the stored code `P`. -/
def imgEnc (P r : ℕ) : ℕ :=
  encL (net (imPK P (dg0 r)) (imPK P (dg1 r)) (imPK P (dg2 r)) (imPK P (dg3 r)))

/-- `x = y` for bits, kernel-friendly. -/
def eqB (x y : Bool) : Bool := cond x y (!y)

lemma eqB_iff (x y : Bool) : eqB x y = true ↔ x = y := by cases x <;> cases y <;> simp [eqB]

/-- A member entry `code + 2²⁸ s + 2²⁹ w` of the orbit of `r`: `w` is a stored element, the code
is the sorted image of `r` under `w`, and `s` is the sign of `w` on `r`. -/
def entOK (r e : ℕ) : Bool :=
  let w := Nat.shiftRight e 29; let cw := codeAt w
  Nat.blt w 1152 && Nat.beq (imgEnc cw.1 r) (codeK e) &&
    eqB (xor (xor (imSK cw.2 (dg0 r)) (imSK cw.2 (dg1 r))) (xor (imSK cw.2 (dg2 r)) (imSK cw.2 (dg3 r))))
      (sbK e)

/-- All members are entries of the orbit of `r`, with strictly increasing codes `≥ p`. -/
def routeK (r : ℕ) : List ℕ → ℕ → Bool :=
  fun l => List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun e _ ih p => entOK r e && Nat.ble p (codeK e) && ih (Nat.succ (codeK e))) l

/-- `r` is at most the code of every image of itself under the first `n` stored elements. -/
def minK (r : ℕ) : ℕ → Bool :=
  fun n => Nat.rec (motive := fun _ => Bool) true
    (fun k ih => ih && Nat.ble r (imgEnc (codeAt k).1 r)) n

/-- `r` is the code of a sorted list of indices `≤ 96`. -/
def repOK (r : ℕ) : Bool := Nat.beq (encL (net (dg0 r) (dg1 r) (dg2 r) (dg3 r))) r && Nat.ble (dg3 r) 96

/-- The routing check of one orbit group `(r, members)`. -/
def grpOK (g : ℕ × List ℕ) : Bool := repOK g.1 && minK g.1 1152 && routeK g.1 g.2 0

lemma minK_spec (r n : ℕ) (h : minK r n = true) : ∀ k < n, r ≤ imgEnc (codeAt k).1 r := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    rw [show minK r (n + 1) = (minK r n && Nat.ble r (imgEnc (codeAt n).1 r)) from rfl,
      Bool.and_eq_true, bleK, decide_eq_true_iff] at h
    intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hk | rfl
    · exact ih h.1 k hk
    · exact h.2

lemma routeK_spec (r : ℕ) (l : List ℕ) (p : ℕ) (h : routeK r l p = true) :
    (∀ e ∈ l, entOK r e = true ∧ p ≤ codeK e) ∧ (l.map codeK).Pairwise (· < ·) := by
  induction l generalizing p with
  | nil => simp
  | cons e l ih =>
    rw [show routeK r (e :: l) p = (entOK r e && Nat.ble p (codeK e) &&
      routeK r l (Nat.succ (codeK e))) from rfl, Bool.and_eq_true, Bool.and_eq_true, bleK,
      decide_eq_true_iff] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have ih' := ih _ h3
    refine ⟨fun e' he' => ?_, ?_⟩
    · rcases List.mem_cons.1 he' with rfl | he'
      · exact ⟨h1, h2⟩
      · exact ⟨(ih'.1 e' he').1, by have := (ih'.1 e' he').2; omega⟩
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun x hx => ?_, ih'.2⟩
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 hx
      have := (ih'.1 e' he').2; omega

/-- A valid representative: its digits are sorted, at most `96`, and it is below `2²⁸`. -/
lemma repOK_spec {r : ℕ} (h : repOK r = true) :
    dec r = net (dg0 r) (dg1 r) (dg2 r) (dg3 r) ∧ dg3 r ≤ 96 ∧ r < 2 ^ 28 := by
  rw [repOK, Bool.and_eq_true, beqK, decide_eq_true_iff, bleK, decide_eq_true_iff] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨l0, l1, l2, l3⟩ := dg_lt r
  have hnet := net_eq (dg0 r) (dg1 r) (dg2 r) (dg3 r)
  have hlt : ∀ x ∈ net (dg0 r) (dg1 r) (dg2 r) (dg3 r), x < 128 := by
    intro x hx; rw [hnet] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  have hdec : dec r = net (dg0 r) (dg1 r) (dg2 r) (dg3 r) := by
    conv_lhs => rw [← h1]
    rw [hnet] at hlt ⊢
    exact dec_encL (hlt _ (by simp)) (hlt _ (by simp)) (hlt _ (by simp)) (hlt _ (by simp))
  refine ⟨hdec, h2, ?_⟩
  rw [← h1, hnet]
  simp only [encL, Nat.add_eq, Nat.mul_eq]
  omega

lemma dec_sorted_of_repOK {r : ℕ} (h : repOK r = true) :
    (dec r).Pairwise (· ≤ ·) ∧ ∀ x ∈ dec r, x ≤ 96 := by
  obtain ⟨h1, h2, -⟩ := repOK_spec h
  refine ⟨h1 ▸ net_sorted _ _ _ _, fun x hx => ?_⟩
  rw [h1, net_eq] at hx
  rw [dec_dg] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  simp only [net_eq, List.cons.injEq] at h1
  omega

/-- The digits of a valid representative as a list map. -/
lemma imgs_eq_map (w : ℕ) {r : ℕ} (hr : repOK r = true) :
    [imPK (codeAt w).1 (dg0 r), imPK (codeAt w).1 (dg1 r), imPK (codeAt w).1 (dg2 r),
      imPK (codeAt w).1 (dg3 r)] = (dec r).map (pN (famS w)) := by
  have hb := (dec_sorted_of_repOK hr).2
  rw [dec_dg] at hb ⊢
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact ⟨imPK_eq w (hb _ (by simp)), imPK_eq w (hb _ (by simp)), imPK_eq w (hb _ (by simp)),
    imPK_eq w (hb _ (by simp))⟩

lemma net_le_96 {x0 x1 x2 x3 : ℕ} (h0 : x0 ≤ 96) (h1 : x1 ≤ 96) (h2 : x2 ≤ 96) (h3 : x3 ≤ 96) :
    ∀ x ∈ net x0 x1 x2 x3, x ≤ 96 := by
  intro x hx
  rw [net_eq] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  omega

lemma dec_imgEnc (w : ℕ) {r : ℕ} (hr : repOK r = true) :
    dec (imgEnc (codeAt w).1 r) = net (imPK (codeAt w).1 (dg0 r)) (imPK (codeAt w).1 (dg1 r))
      (imPK (codeAt w).1 (dg2 r)) (imPK (codeAt w).1 (dg3 r)) := by
  have hb := (dec_sorted_of_repOK hr).2
  rw [dec_dg] at hb
  have hi : ∀ c, c ≤ 96 → imPK (codeAt w).1 c ≤ 96 := fun c hc => by
    rw [imPK_eq w hc]; exact pN_le _ hc
  have hn := net_le_96 (hi _ (hb (dg0 r) (by simp))) (hi _ (hb (dg1 r) (by simp)))
    (hi _ (hb (dg2 r) (by simp))) (hi _ (hb (dg3 r) (by simp)))
  rw [imgEnc]
  rw [net_eq] at hn ⊢
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hn
  exact dec_encL (by omega) (by omega) (by omega) (by omega)

lemma sgn_four (σ : SPerm 96) (l : List ℕ) (b0 b1 b2 b3 : Bool) (hl : l.length = 4)
    (h0 : sN σ (l.getD 0 0) = sgnR b0) (h1 : sN σ (l.getD 1 0) = sgnR b1)
    (h2 : sN σ (l.getD 2 0) = sgnR b2) (h3 : sN σ (l.getD 3 0) = sgnR b3) :
    (l.map (sN σ)).prod = sgnR (xor (xor b0 b1) (xor b2 b3)) := by
  match l, hl with
  | [x0, x1, x2, x3], _ =>
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h0, h1, h2, h3]
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> norm_num [sgnR]

/-- **A routed member.** The member's monomial is a reordering of the image of the
representative under its witness, and its orbit sum is its sign times the representative's. -/
theorem entOK_spec {r e : ℕ} (hr : repOK r = true) (h : entOK r e = true) :
    ∃ w : Fin 1152, ((dec r).map (pN (famS w))).Perm (dec (codeK e)) ∧
      ((dec r).map (sN (famS w))).prod = sgnR (sbK e) := by
  simp only [entOK, Bool.and_eq_true, bltK, beqK, decide_eq_true_iff, eqB_iff] at h
  obtain ⟨⟨hw, hc⟩, hs⟩ := h
  refine ⟨⟨_, hw⟩, ?_, ?_⟩
  · rw [← hc, dec_imgEnc _ hr, ← imgs_eq_map _ hr]
    exact (net_perm _ _ _ _).symm
  · have hb := (dec_sorted_of_repOK hr).2
    rw [← hs]
    rw [dec_dg] at hb ⊢
    exact sgn_four _ _ _ _ _ _ rfl (imSK_eq _ (hb _ (by simp))) (imSK_eq _ (hb _ (by simp)))
      (imSK_eq _ (hb _ (by simp))) (imSK_eq _ (hb _ (by simp)))

/-! ### Distinct representatives have disjoint orbit groups -/

/-- If the orbit groups of `r` and `r'` share a monomial, `r' ≤ r` (by the minimality of `r'`). -/
lemma rep_le {r r' : ℕ} (hr : repOK r = true) (hr' : repOK r' = true)
    (hmin' : minK r' 1152 = true) {M : List ℕ} {w w' : Fin 1152}
    (hw : ((dec r).map (pN (famS w))).Perm M) (hw' : ((dec r').map (pN (famS w'))).Perm M) :
    r' ≤ r := by
  obtain ⟨j, hj⟩ := exists_pN_inv w
  obtain ⟨k, hk⟩ := exists_pN_comp w' j
  have h1 : ((dec r).map (pN (famS w))).map (pN (famS j)) = dec r := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (dec r)]
    exact List.map_congr_left fun i _ => hj i
  have h2 : ((dec r').map (pN (famS w'))).map (pN (famS j)) = (dec r').map (pN (famS k)) := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => hk i
  have hp : (dec r).Perm ((dec r').map (pN (famS k))) := by
    rw [← h1, ← h2]
    exact (hw.map _).trans (hw'.map _).symm
  have hnet : net (imPK (codeAt k).1 (dg0 r')) (imPK (codeAt k).1 (dg1 r'))
      (imPK (codeAt k).1 (dg2 r')) (imPK (codeAt k).1 (dg3 r')) = dec r := by
    refine eq_of_perm_sorted ?_ (net_sorted _ _ _ _) (dec_sorted_of_repOK hr).1
    rw [← imgs_eq_map k hr'] at hp
    exact (net_perm _ _ _ _).trans hp.symm
  have := minK_spec r' 1152 hmin' k k.2
  rwa [imgEnc, hnet, encL_dec (repOK_spec hr).2.2] at this

/-- **Disjointness.** Two orbit groups that share a monomial have the same representative. -/
theorem rep_eq {g g' : ℕ × List ℕ} (hg : grpOK g = true) (hg' : grpOK g' = true) {e e' : ℕ}
    (he : e ∈ g.2) (he' : e' ∈ g'.2) (hc : codeK e = codeK e') : g.1 = g'.1 := by
  simp only [grpOK, Bool.and_eq_true] at hg hg'
  obtain ⟨⟨hr, hm⟩, hrt⟩ := hg
  obtain ⟨⟨hr', hm'⟩, hrt'⟩ := hg'
  obtain ⟨w, hw, -⟩ := entOK_spec hr ((routeK_spec _ _ _ hrt).1 e he).1
  obtain ⟨w', hw', -⟩ := entOK_spec hr' ((routeK_spec _ _ _ hrt').1 e' he').1
  rw [hc] at hw
  exact le_antisymm (rep_le hr' hr hm hw' hw) (rep_le hr hr' hm' hw hw')

/-! ### The assembled orbit-sum identity -/

lemma dec_codeK (e : ℕ) : dec (codeK e) = [dg0 e, dg1 e, dg2 e, dg3 e] := by
  rw [← dec_dg]
  have hc : codeK e = e % 268435456 := rfl
  rw [hc]
  simp only [dec, List.cons.injEq, and_true]
  omega

lemma entOK_mem_C4 {r e : ℕ} (hr : repOK r = true) (h : entOK r e = true) :
    dec (codeK e) ∈ C4 := by
  simp only [entOK, Bool.and_eq_true, beqK, decide_eq_true_iff] at h
  rw [← h.1.2, dec_imgEnc _ hr, net_eq]
  have hb := (dec_sorted_of_repOK hr).2
  rw [dec_dg] at hb
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hb
  have hi : ∀ c, c ≤ 96 → imPK (codeAt (Nat.shiftRight e 29)).1 c ≤ 96 := fun c hc => by
    rw [imPK_eq _ hc]; exact pN_le _ hc
  have := hi _ hb.1; have := hi _ hb.2.1; have := hi _ hb.2.2.1; have := hi _ hb.2.2.2
  exact four_mem_C4 (by omega) (by omega) (by omega) (by omega)

theorem pid_lt : ∀ a < 97, ∀ b < 97, a ≤ b → pid a b < 4753 := by decide +kernel

lemma gram_eq_gK (T : NT) (hT : ∀ u < 4753, LeafOK (NT.get 13 T u)) {u v : ℕ × ℕ}
    (hu : u.1 ≤ u.2) (hu' : u.2 < 97) (hv : v.1 ≤ v.2) (hv' : v.2 < 97) :
    gram (qv T) u v = gK T u v := by
  rw [gram, gK, laneK_sub_kapK (hT _ (pid_lt _ (by omega) _ hu' hu))
    (hT _ (pid_lt _ (by omega) _ hv' hv))]
  rfl

lemma coefF_kform (T : NT) (hT : ∀ u < 4753, LeafOK (NT.get 13 T u)) {a b c d : ℕ}
    (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (h4 : d < 97) :
    coefF (qv T) [a, b, c, d] = kform (gK T) a b c d := by
  rw [coefF_eq _ h1 h2 h3 h4, kform, kform,
    gram_eq_gK T hT (u := (a, b)) (v := (c, d)) h1 (by simp; omega) h3 h4,
    gram_eq_gK T hT (u := (a, c)) (v := (b, d)) (by simp; omega) (by simp; omega)
      (by simp; omega) h4,
    gram_eq_gK T hT (u := (a, d)) (v := (b, c)) (by simp; omega) h4 h2 (by simp; omega)]

lemma sum_flatMap' {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- **The orbit sum of the dense part.** From the routing checks of the orbit groups, the leaf
checks of the q table and the per-orbit value checks, the orbit sum of `Σ_j q_j²` is the
combination of the orbit sums of the representatives with the checked values `vp − vn`. -/
theorem reyn_sqS (T : NT) (hT : ∀ u < 4753, LeafOK (NT.get 13 T u))
    (G : List (ℕ × List ℕ)) (V : List (ℕ × ℕ)) (hGV : G.length = V.length)
    (hG : ∀ g ∈ G, grpOK g = true) (hreps : (G.map Prod.fst).Pairwise (· < ·))
    (hlen : (G.map fun g => g.2.length).sum = 3921225) (hV : gok T (G.zip V) = true)
    (z : Fin 96 → ℝ) :
    ∑ k : Fin 1152, sqS (qv T) (famW k z) =
      ((G.zip V).map fun gv => ((gv.2.1 : ℝ) - gv.2.2) * orbE (dec gv.1.1) z).sum := by
  -- the orbit sum in the monomials of `C4`
  have h1 : ∑ k : Fin 1152, sqS (qv T) (famW k z) =
      ∑ m ∈ C4, (coefF (qv T) m : ℝ) * orbE m z := by
    simp only [sq_eq_C4, orbE, Finset.mul_sum]
    exact Finset.sum_comm
  -- the partition of `C4` into the orbit groups
  set L := G.flatMap fun g => g.2.map codeK with hL
  have hnd : L.Nodup := by
    rw [hL, List.nodup_flatMap]
    refine ⟨fun g hg => ?_, ?_⟩
    · exact ((routeK_spec _ _ _ (by
        have := hG g hg; simp only [grpOK, Bool.and_eq_true] at this; exact this.2)).2).imp
          (fun h => Nat.ne_of_lt h) |>.nodup
    · rw [List.pairwise_map] at hreps
      refine List.Pairwise.imp_of_mem ?_ hreps
      intro g g' hg hg' hlt
      rw [Function.onFun, List.disjoint_left]
      intro x hx hx'
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      obtain ⟨e', he', hee⟩ := List.mem_map.1 hx'
      have := rep_eq (hG g hg) (hG g' hg') he he' hee.symm
      omega
  have hlt : ∀ e ∈ L, e < 2 ^ 28 := by
    intro e he
    obtain ⟨g, -, hx⟩ := List.mem_flatMap.1 he
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hx
    exact codeK_lt x
  have hin : ∀ e ∈ L, dec e ∈ C4 := by
    intro e he
    obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 he
    obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
    have h := hG g hg
    simp only [grpOK, Bool.and_eq_true] at h
    exact entOK_mem_C4 h.1.1 ((routeK_spec _ _ _ h.2).1 x hx').1
  have hlenL : L.length = 3921225 := by
    rw [hL, List.length_flatMap]; simpa using hlen
  rw [h1, sum_C4_eq_list L hnd hlt hin hlenL, hL, List.map_flatMap, sum_flatMap']
  -- each orbit group
  have hgrp : ∀ g ∈ G, ((g.2.map codeK).map fun e => (coefF (qv T) (dec e) : ℝ) * orbE (dec e) z).sum
      = (dZ (gsum T g.2) : ℝ) * orbE (dec g.1) z := by
    intro g hg
    have h := hG g hg
    simp only [grpOK, Bool.and_eq_true] at h
    obtain ⟨⟨hr, -⟩, hrt⟩ := h
    rw [gsum_spec, List.map_map]
    push_cast
    rw [← List.sum_map_mul_right, List.map_map]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨w, hw, hs⟩ := entOK_spec hr ((routeK_spec _ _ _ hrt).1 x hx).1
    have hmem := entOK_mem_C4 hr ((routeK_spec _ _ _ hrt).1 x hx).1
    rw [dec_codeK] at hmem
    obtain ⟨a, b, c, d, habcd, h1, h2, h3, h4⟩ := mem_C4.1 hmem
    simp only [List.cons.injEq, and_true] at habcd
    obtain ⟨rfl, rfl, rfl, rfl⟩ := habcd
    simp only [Function.comp_apply]
    rw [reyn_route w _ _ hw, hs, dec_codeK, coefF_kform T hT h1 h2 h3 h4, sgnR_eq]
    push_cast; ring
  have hfst : (G.zip V).map Prod.fst = G := List.map_fst_zip (le_of_eq hGV)
  have hval := gok_spec T _ hV
  conv_lhs => rw [← hfst, List.map_map]
  congr 1
  refine List.map_congr_left fun gv hgv => ?_
  simp only [Function.comp_apply]
  rw [hgrp gv.1 (hfst ▸ List.mem_map_of_mem hgv), hval gv hgv]
  push_cast; ring

/-! ### Pieces: the data split into files, checked one piece at a time -/

/-- All groups pass the routing check. -/
def grpAll : List (ℕ × List ℕ) → Bool :=
  fun l => List.rec (motive := fun _ => Bool) true (fun g _ ih => grpOK g && ih) l

/-- The reps are strictly increasing, the first `≥ lo` and the last `< hi`. -/
def repChain : List (ℕ × List ℕ) → ℕ → ℕ → Bool :=
  fun l => List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun lo hi => Nat.ble lo hi)
    (fun g _ ih lo hi => Nat.ble lo g.1 && ih (Nat.succ g.1) hi) l

/-- The total number of members. -/
def mlen : List (ℕ × List ℕ) → ℕ :=
  fun l => List.rec (motive := fun _ => ℕ) 0 (fun g _ ih => Nat.add g.2.length ih) l

/-- The routing check of one piece with rep bounds `lo ≤ reps < hi` and `n` members. -/
def pieceOK (G : List (ℕ × List ℕ)) (lo hi n : ℕ) : Bool :=
  grpAll G && repChain G lo hi && Nat.beq (mlen G) n

/-- The value check of one piece: the value list has the same length and every group matches. -/
def gokZ (T : NT) : List (ℕ × List ℕ) → List (ℕ × ℕ) → Bool :=
  fun G => List.rec (motive := fun _ => List (ℕ × ℕ) → Bool)
    (fun V => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) V)
    (fun g _ ih V => List.rec (motive := fun _ => Bool) false
      (fun v V' _ => (let r := gsum T g.2; Nat.beq (Nat.add r.1 v.2) (Nat.add r.2 v.1)) && ih V') V) G

lemma grpAll_spec (G : List (ℕ × List ℕ)) : grpAll G = true ↔ ∀ g ∈ G, grpOK g = true := by
  induction G with
  | nil => simp [grpAll]
  | cons g G ih =>
    rw [show grpAll (g :: G) = (grpOK g && grpAll G) from rfl, Bool.and_eq_true, ih]
    simp

lemma repChain_spec (G : List (ℕ × List ℕ)) (lo hi : ℕ) (h : repChain G lo hi = true) :
    (G.map Prod.fst).Pairwise (· < ·) ∧ ∀ g ∈ G, lo ≤ g.1 ∧ g.1 < hi := by
  induction G generalizing lo with
  | nil => simp
  | cons g G ih =>
    rw [show repChain (g :: G) lo hi = (Nat.ble lo g.1 && repChain G (Nat.succ g.1) hi) from rfl,
      Bool.and_eq_true, bleK, decide_eq_true_iff] at h
    obtain ⟨h1, h2⟩ := ih _ h.2
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun r hr => ?_, h1⟩
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hr
      have := (h2 g' hg').1; omega
    · intro g' hg'
      rcases List.mem_cons.1 hg' with rfl | hg'
      · refine ⟨h.1, ?_⟩
        cases G with
        | nil =>
          have : Nat.ble (Nat.succ g'.1) hi = true := h.2
          rw [bleK, decide_eq_true_iff] at this; omega
        | cons g'' G =>
          have := (h2 g'' (List.mem_cons_self ..)).1
          have := (h2 g'' (List.mem_cons_self ..)).2
          omega
      · have := h2 g' hg'; omega

lemma repChain_append (G1 G2 : List (ℕ × List ℕ)) (lo mid hi : ℕ) (h1 : repChain G1 lo mid = true)
    (h2 : repChain G2 mid hi = true) : repChain (G1 ++ G2) lo hi = true := by
  induction G1 generalizing lo with
  | nil =>
    have h1' : Nat.ble lo mid = true := h1
    rw [bleK, decide_eq_true_iff] at h1'
    rw [List.nil_append]
    induction G2 generalizing mid lo with
    | nil =>
      have h2' : Nat.ble mid hi = true := h2
      rw [bleK, decide_eq_true_iff] at h2'
      show Nat.ble lo hi = true
      rw [bleK, decide_eq_true_iff]; omega
    | cons g G2 _ =>
      rw [show repChain (g :: G2) mid hi = (Nat.ble mid g.1 && repChain G2 (Nat.succ g.1) hi)
        from rfl, Bool.and_eq_true, bleK, decide_eq_true_iff] at h2
      rw [show repChain (g :: G2) lo hi = (Nat.ble lo g.1 && repChain G2 (Nat.succ g.1) hi)
        from rfl, Bool.and_eq_true, bleK, decide_eq_true_iff]
      exact ⟨by omega, h2.2⟩
  | cons g G1 ih =>
    rw [show repChain (g :: G1) lo mid = (Nat.ble lo g.1 && repChain G1 (Nat.succ g.1) mid)
      from rfl, Bool.and_eq_true] at h1
    rw [List.cons_append, show repChain (g :: (G1 ++ G2)) lo hi =
      (Nat.ble lo g.1 && repChain (G1 ++ G2) (Nat.succ g.1) hi) from rfl, Bool.and_eq_true]
    exact ⟨h1.1, ih _ h1.2⟩

lemma mlen_eq (G : List (ℕ × List ℕ)) : mlen G = (G.map fun g => g.2.length).sum := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    rw [show mlen (g :: G) = Nat.add g.2.length (mlen G) from rfl, ih, List.map_cons,
      List.sum_cons]; rfl

theorem pieceOK_append {G1 G2 : List (ℕ × List ℕ)} {lo mid hi n1 n2 : ℕ}
    (h1 : pieceOK G1 lo mid n1 = true) (h2 : pieceOK G2 mid hi n2 = true) :
    pieceOK (G1 ++ G2) lo hi (n1 + n2) = true := by
  simp only [pieceOK, Bool.and_eq_true, beqK, decide_eq_true_iff, grpAll_spec, mlen_eq] at h1 h2 ⊢
  refine ⟨⟨fun g hg => ?_, repChain_append _ _ _ _ _ h1.1.2 h2.1.2⟩, ?_⟩
  · rcases List.mem_append.1 hg with hg | hg
    exacts [h1.1.1 g hg, h2.1.1 g hg]
  · rw [List.map_append, List.sum_append, h1.2, h2.2]

lemma gokZ_spec (T : NT) (G : List (ℕ × List ℕ)) (V : List (ℕ × ℕ)) (h : gokZ T G V = true) :
    G.length = V.length ∧ gok T (G.zip V) = true := by
  induction G generalizing V with
  | nil =>
    cases V with
    | nil => exact ⟨rfl, rfl⟩
    | cons v V => exact absurd h (by simp [gokZ])
  | cons g G ih =>
    cases V with
    | nil => exact absurd h (by simp [gokZ])
    | cons v V =>
      rw [show gokZ T (g :: G) (v :: V) = ((let r := gsum T g.2;
        Nat.beq (Nat.add r.1 v.2) (Nat.add r.2 v.1)) && gokZ T G V) from rfl,
        Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := ih V h.2
      refine ⟨by simp [h1], ?_⟩
      rw [List.zip_cons_cons, show gok T ((g, v) :: G.zip V) = ((let r := gsum T g.2;
        Nat.beq (Nat.add r.1 v.2) (Nat.add r.2 v.1)) && gok T (G.zip V)) from rfl,
        Bool.and_eq_true]
      exact ⟨h.1, h2⟩

theorem gokZ_append (T : NT) {G1 G2 : List (ℕ × List ℕ)} {V1 V2 : List (ℕ × ℕ)}
    (h1 : gokZ T G1 V1 = true) (h2 : gokZ T G2 V2 = true) : gokZ T (G1 ++ G2) (V1 ++ V2) = true := by
  induction G1 generalizing V1 with
  | nil =>
    cases V1 with
    | nil => exact h2
    | cons v V => exact absurd h1 (by simp [gokZ])
  | cons g G ih =>
    cases V1 with
    | nil => exact absurd h1 (by simp [gokZ])
    | cons v V =>
      rw [show gokZ T (g :: G) (v :: V) = ((let r := gsum T g.2;
        Nat.beq (Nat.add r.1 v.2) (Nat.add r.2 v.1)) && gokZ T G V) from rfl,
        Bool.and_eq_true] at h1
      rw [List.cons_append, List.cons_append, show gokZ T (g :: (G ++ G2)) (v :: (V ++ V2)) =
        ((let r := gsum T g.2; Nat.beq (Nat.add r.1 v.2) (Nat.add r.2 v.1)) &&
          gokZ T (G ++ G2) (V ++ V2)) from rfl, Bool.and_eq_true]
      exact ⟨h1.1, ih h1.2⟩

/-! ### The leaf check of a q table -/

/-- `Σ_{j < n} lane_j(X) B^(16 − j)`. -/
def revK (X : ℕ) : ℕ → ℕ :=
  fun n => Nat.rec (motive := fun _ => ℕ) 0
    (fun j ih => Nat.add ih (Nat.mul (laneOf X j) (BB ^ (16 - j)))) n

/-- `Σ_{j < n} lane_j(X)`. -/
def sumK (X : ℕ) : ℕ → ℕ :=
  fun n => Nat.rec (motive := fun _ => ℕ) 0 (fun j ih => Nat.add ih (laneOf X j)) n

/-- All lanes `j < n` of `X` are below `2⁴²`. -/
def lanesK (X : ℕ) : ℕ → Bool :=
  fun n => Nat.rec (motive := fun _ => Bool) true
    (fun j ih => ih && Nat.blt (laneOf X j) (2 ^ 42)) n

/-- The kernel leaf check. -/
def leafK (p : ℕ × ℕ) : Bool :=
  Nat.blt p.1 (BB ^ 17) && lanesK p.1 17 && Nat.beq (p.2 % M2176) (revK p.1 17) &&
    Nat.beq (p.2 / M2176) (KC * sumK p.1 17 + KO - 17 * KC * KC / 2)

/-- All leaves `u < n` of a tree pass the leaf check. -/
def leavesK (T : NT) : ℕ → Bool :=
  fun n => Nat.rec (motive := fun _ => Bool) true (fun u ih => ih && leafK (NT.get 13 T u)) n

lemma revK_eq (X n : ℕ) : revK X n = ∑ j ∈ range n, laneOf X j * BB ^ (16 - j) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

lemma sumK_eq (X n : ℕ) : sumK X n = ∑ j ∈ range n, laneOf X j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

lemma lanesK_spec (X n : ℕ) (h : lanesK X n = true) : ∀ j < n, laneOf X j < 2 ^ 42 := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [show lanesK X (n + 1) = (lanesK X n && Nat.blt (laneOf X n) (2 ^ 42)) from rfl,
      Bool.and_eq_true, bltK, decide_eq_true_iff] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    exacts [ih h.1 j hj, h.2]

lemma leafK_spec (p : ℕ × ℕ) (h : leafK p = true) : LeafOK p := by
  simp only [leafK, Bool.and_eq_true, bltK, beqK, decide_eq_true_iff, revK_eq, sumK_eq] at h
  exact ⟨h.1.1.1, lanesK_spec _ _ h.1.1.2, h.1.2, h.2⟩

theorem leavesK_spec (T : NT) (n : ℕ) (h : leavesK T n = true) : ∀ u < n, LeafOK (NT.get 13 T u) := by
  induction n with
  | zero => intro u hu; omega
  | succ n ih =>
    rw [show leavesK T (n + 1) = (leavesK T n && leafK (NT.get 13 T n)) from rfl,
      Bool.and_eq_true] at h
    intro u hu
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
    exacts [ih h.1 u hu, leafK_spec _ h.2]

/-- **The S0 orbit sum from piece checks.** The routing check `pieceOK` of the whole member list,
the value check `gokZ` and the leaf check give the Reynolds sum of `Σ_j q_j²`. -/
theorem reyn_sqS_of (T : NT) (hT : leavesK T 4753 = true) (G : List (ℕ × List ℕ))
    (V : List (ℕ × ℕ)) {lo hi : ℕ} (hG : pieceOK G lo hi 3921225 = true) (hV : gokZ T G V = true)
    (z : Fin 96 → ℝ) :
    ∑ k : Fin 1152, sqS (qv T) (famW k z) =
      ((G.zip V).map fun gv => ((gv.2.1 : ℝ) - gv.2.2) * orbE (dec gv.1.1) z).sum := by
  simp only [pieceOK, Bool.and_eq_true, beqK, decide_eq_true_iff, grpAll_spec, mlen_eq] at hG
  obtain ⟨hl, hz⟩ := gokZ_spec T G V hV
  exact reyn_sqS T (leavesK_spec T _ hT) G V hl hG.1.1 (repChain_spec G lo hi hG.1.2).1 hG.2 hz z

end D4Packing.Capture.Files
