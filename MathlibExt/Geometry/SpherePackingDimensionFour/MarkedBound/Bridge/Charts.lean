/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
# The marked-certificate bridge: charts of a row's set

A row `f(x, u)` affine in the marks `u` is bounded on the set
`{u ∈ ∏_a [0, h_a], −1 ≤ x_e ≤ cap_e(u)}`, `cap_e(u) = b_e + Σ_a w_{e,a} u_a`, as soon as it is
bounded on every chart `(F, J)`: `F` puts each mark at `0`, at `h_a` or leaves it free, `J` is a
set of sides with as many elements as there are free marks, and the chart is the part of the set
where the marks are as `F` says and the cosines of `J` equal their caps. The proof: for fixed
cosines the marks form a compact convex set, so by Krein–Milman it is enough to bound `f` at its
extreme points, and at an extreme point at least as many caps are tight as there are free marks
(otherwise a direction that keeps the tight constraints moves the point both ways).
-/

namespace D4Packing.MarkedBridge.Charts

open Finset

variable {m σ : Type} [Fintype m]

/-- The cap `b_e + Σ_a w_{e,a} u_a` of the side `e`. -/
def cap (b : σ → ℝ) (w : σ → m → ℝ) (u : m → ℝ) (e : σ) : ℝ := b e + ∑ a, w e a * u a

/-- The marks allowed at the cosines `x`: in the box, and every cosine between `−1` and its cap. -/
def Feas (h : m → ℝ) (b : σ → ℝ) (w : σ → m → ℝ) (x : σ → ℝ) : Set (m → ℝ) :=
  {u | (∀ a, 0 ≤ u a ∧ u a ≤ h a) ∧ ∀ e, -1 ≤ x e ∧ x e ≤ cap b w u e}

/-- The chart `(F, J)`: `F a = some false` puts the mark at `0`, `some true` at `h_a`, `none`
leaves it free; the cosines of `J` equal their caps. -/
def chart (h : m → ℝ) (b : σ → ℝ) (w : σ → m → ℝ) (F : m → Option Bool) (J : Finset σ) :
    Set ((σ → ℝ) × (m → ℝ)) :=
  {p | p.2 ∈ Feas h b w p.1 ∧ (∀ a, F a = some false → p.2 a = 0) ∧
    (∀ a, F a = some true → p.2 a = h a) ∧ ∀ e ∈ J, p.1 e = cap b w p.2 e}

/-- The number of free marks of `F`. -/
def nfree (F : m → Option Bool) : ℕ := (univ.filter fun a => F a = none).card

theorem convex_feas (h : m → ℝ) (b : σ → ℝ) (w : σ → m → ℝ) (x : σ → ℝ) :
    Convex ℝ (Feas h b w x) := by
  intro u hu v hv s t hs ht hst
  refine ⟨fun a => ?_, fun e => ⟨(hu.2 e).1, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hu.1 a
    obtain ⟨h3, h4⟩ := hv.1 a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · positivity
    · nlinarith
  · have e1 := (hu.2 e).2
    have e2 := (hv.2 e).2
    unfold cap at *
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib]
    have h1 : ∑ a, w e a * (s * u a) = s * ∑ a, w e a * u a := by
      rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    have h2 : ∑ a, w e a * (t * v a) = t * ∑ a, w e a * v a := by
      rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    rw [h1, h2]
    have h5 := mul_le_mul_of_nonneg_left e1 hs
    have h6 := mul_le_mul_of_nonneg_left e2 ht
    have h7 : x e = s * x e + t * x e := by rw [← add_mul, hst, one_mul]
    have h8 : b e = s * b e + t * b e := by rw [← add_mul, hst, one_mul]
    linarith

theorem isCompact_feas (h : m → ℝ) (b : σ → ℝ) (w : σ → m → ℝ) (x : σ → ℝ) :
    IsCompact (Feas h b w x) := by
  have e : Feas h b w x = (⋂ a, {u : m → ℝ | 0 ≤ u a ∧ u a ≤ h a}) ∩
      ⋂ e, {u : m → ℝ | -1 ≤ x e ∧ x e ≤ cap b w u e} := by
    ext u; simp [Feas]
  have hc : IsClosed (Feas h b w x) := by
    rw [e]
    refine IsClosed.inter (isClosed_iInter fun a => ?_) (isClosed_iInter fun e => ?_)
    · exact (isClosed_le continuous_const (continuous_apply a)).inter
        (isClosed_le (continuous_apply a) continuous_const)
    · refine (isClosed_le (continuous_const : Continuous fun _ : m → ℝ => (-1 : ℝ))
        (continuous_const : Continuous fun _ : m → ℝ => x e)).inter
        (isClosed_le (continuous_const : Continuous fun _ : m → ℝ => x e) ?_)
      unfold cap
      exact continuous_const.add (continuous_finsetSum _
        fun a _ => continuous_const.mul (continuous_apply a))
  refine (isCompact_univ_pi fun a => isCompact_Icc (a := (0 : ℝ)) (b := h a)).of_isClosed_subset
    hc fun u hu => ?_
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  exact hu.1

/-- Fewer equations than free marks: a nonzero direction on the free marks along which the caps of
`T` do not move. -/
theorem exists_dir (w : σ → m → ℝ) (Fr : Finset m) (T : Finset σ)
    (hlt : T.card < Fr.card) :
    ∃ d : m → ℝ, d ≠ 0 ∧ (∀ a, a ∉ Fr → d a = 0) ∧ ∀ e ∈ T, ∑ a, w e a * d a = 0 := by
  classical
  let M : Matrix T Fr ℝ := fun e a => w e.1 a.1
  have hk : LinearMap.ker M.mulVecLin ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa [Module.finrank_fintype_fun_eq_card] using hlt
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  let d : m → ℝ := fun a => if ha : a ∈ Fr then v ⟨a, ha⟩ else 0
  have hsum : ∀ e, ∑ a, w e a * d a = ∑ a : Fr, w e a.1 * v a := by
    intro e
    rw [← sum_subset (subset_univ Fr) (fun a _ ha => by simp [d, ha]), ← sum_coe_sort Fr]
    exact sum_congr rfl fun a _ => by simp [d, a.2]
  refine ⟨d, fun h0 => hv0 ?_, fun a ha => by simp [d, ha], fun e he => ?_⟩
  · funext a
    have := congrFun h0 a.1
    simpa [d, a.2] using this
  · rw [hsum]
    have := congrFun (LinearMap.mem_ker.mp hv) ⟨e, he⟩
    rw [Matrix.mulVecLin_apply] at this
    simpa [Matrix.mulVec, dotProduct, M] using this

omit [Fintype m] in
theorem cap_add_smul [Fintype m] (b : σ → ℝ) (w : σ → m → ℝ) (u d : m → ℝ) (ε : ℝ) (e : σ) :
    cap b w (u + ε • d) e = cap b w u e + ε * ∑ a, w e a * d a := by
  unfold cap
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
  rw [add_assoc]
  congr 2
  exact sum_congr rfl fun a _ => by ring

/-- At an extreme point of the marks allowed at `x`, at least as many caps are tight as there are
free marks, so the point lies in a chart. -/
theorem extreme_chart [Finite σ] (h : m → ℝ) (b : σ → ℝ)
    (w : σ → m → ℝ) (x : σ → ℝ) (u : m → ℝ) (hu : u ∈ (Feas h b w x).extremePoints ℝ) :
    ∃ F J, J.card = nfree F ∧ (x, u) ∈ chart h b w F J := by
  classical
  have := Fintype.ofFinite σ
  have huF : u ∈ Feas h b w x := hu.1
  set Fr := univ.filter (fun a => u a ≠ 0 ∧ u a ≠ h a) with hFr
  set T := univ.filter (fun e => x e = cap b w u e) with hT
  let F : m → Option Bool := fun a => if u a = 0 then some false else
    if u a = h a then some true else none
  have hnf : nfree F = Fr.card := by
    unfold nfree
    congr 1
    ext a
    simp only [hFr, mem_filter, mem_univ, true_and, F]
    split_ifs <;> simp_all
  have hle : Fr.card ≤ T.card := by
    by_contra hlt
    replace hlt := not_le.mp hlt
    obtain ⟨d, hd0, hdF, hdT⟩ := exists_dir w Fr T hlt
    have hev : ∀ᶠ ε in nhds (0 : ℝ), u + ε • d ∈ Feas h b w x := by
      have hm : ∀ a, ∀ᶠ ε in nhds (0 : ℝ), 0 ≤ u a + ε * d a ∧ u a + ε * d a ≤ h a := by
        intro a
        by_cases ha : a ∈ Fr
        · simp only [hFr, mem_filter, mem_univ, true_and] at ha
          have h0 : 0 < u a := lt_of_le_of_ne (huF.1 a).1 (Ne.symm ha.1)
          have h1 : u a < h a := lt_of_le_of_ne (huF.1 a).2 ha.2
          have hc : ContinuousAt (fun ε : ℝ => u a + ε * d a) 0 := by fun_prop
          have e1 := hc.eventually_lt continuousAt_const (show u a + 0 * d a < h a by simpa)
          have e2 := (continuousAt_const (y := (0 : ℝ))).eventually_lt hc
            (show (0 : ℝ) < u a + 0 * d a by simpa)
          filter_upwards [e1, e2] with ε h1 h2 using ⟨h2.le, h1.le⟩
        · refine Filter.Eventually.of_forall fun ε => ?_
          rw [hdF a ha, mul_zero, add_zero]
          exact huF.1 a
      have hs : ∀ e, ∀ᶠ ε in nhds (0 : ℝ), x e ≤ cap b w u e + ε * ∑ a, w e a * d a := by
        intro e
        by_cases he : e ∈ T
        · refine Filter.Eventually.of_forall fun ε => ?_
          rw [hdT e he, mul_zero, add_zero]
          exact (huF.2 e).2
        · simp only [hT, mem_filter, mem_univ, true_and] at he
          have h1 : x e < cap b w u e := lt_of_le_of_ne (huF.2 e).2 he
          have hc : ContinuousAt (fun ε : ℝ => cap b w u e + ε * ∑ a, w e a * d a) 0 := by
            fun_prop
          filter_upwards [(continuousAt_const (y := x e)).eventually_lt hc
            (show x e < cap b w u e + 0 * ∑ a, w e a * d a by simpa)] with ε hε using hε.le
      filter_upwards [Filter.eventually_all.mpr hm, Filter.eventually_all.mpr hs] with ε h1 h2
      refine ⟨fun a => ?_, fun e => ⟨(huF.2 e).1, ?_⟩⟩
      · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1 a
      · rw [cap_add_smul]; exact h2 e
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hp : u + (δ / 2) • d ∈ Feas h b w x :=
      hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    have hn : u + (-(δ / 2)) • d ∈ Feas h b w x :=
      hball (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]; linarith)
    have hseg : u ∈ openSegment ℝ (u + (δ / 2) • d) (u + (-(δ / 2)) • d) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have := (mem_extremePoints_iff_left.mp hu).2 _ hp _ hn hseg
    apply hd0
    have h2 : (δ / 2) • d = 0 := by
      have := congrArg (fun v => v - u) this
      simpa using this
    rcases smul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact h3
  obtain ⟨J, hJT, hJ⟩ := exists_subset_card_eq (hnf ▸ hle : nfree F ≤ T.card)
  refine ⟨F, J, hJ, huF, fun a ha => ?_, fun a ha => ?_, fun e he => ?_⟩
  · simp only [F] at ha
    split_ifs at ha with h1 h2 <;> first | exact h1 | simp at ha
  · simp only [F] at ha
    split_ifs at ha with h1 h2 <;> first | exact h2 | simp at ha
  · have := hJT he
    simp only [hT, mem_filter, mem_univ, true_and] at this
    exact this

/-- **Charts suffice**: a function affine in the marks that is at most `L` on every chart is at
most `L` wherever the marks are allowed; `Gx` is a condition on the cosines alone (the Gram
determinant of a triple). -/
theorem le_of_charts [Finite σ] (h : m → ℝ) (b : σ → ℝ)
    (w : σ → m → ℝ) (f : (σ → ℝ) → (m → ℝ) → ℝ) (A : (σ → ℝ) → ℝ) (B : (σ → ℝ) → m → ℝ)
    (hf : ∀ x u, f x u = A x + ∑ a, B x a * u a) (L : ℝ) (Gx : (σ → ℝ) → Prop)
    (hch : ∀ F J, J.card = nfree F → ∀ p ∈ chart h b w F J, Gx p.1 → f p.1 p.2 ≤ L)
    (x : σ → ℝ) (hx : Gx x) (u : m → ℝ) (hu : u ∈ Feas h b w x) : f x u ≤ L := by
  set S := {v : m → ℝ | f x v ≤ L} with hS
  have hSc : IsClosed S := by
    have : S = {v : m → ℝ | A x + ∑ a, B x a * v a ≤ L} := by ext v; simp [hS, hf]
    rw [this]
    exact isClosed_le (continuous_const.add (continuous_finsetSum _
      fun a _ => continuous_const.mul (continuous_apply a))) continuous_const
  have hSv : Convex ℝ S := by
    intro v1 h1 v2 h2 s t hs ht hst
    simp only [hS, Set.mem_ofPred_eq, hf] at h1 h2 ⊢
    have e : A x + ∑ a, B x a * (s • v1 + t • v2) a =
        s * (A x + ∑ a, B x a * v1 a) + t * (A x + ∑ a, B x a * v2 a) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
      have e2 : ∑ a, B x a * (s * v1 a) = ∑ a, s * (B x a * v1 a) :=
        sum_congr rfl fun a _ => by ring
      have e3 : ∑ a, B x a * (t * v2 a) = ∑ a, t * (B x a * v2 a) :=
        sum_congr rfl fun a _ => by ring
      rw [e2, e3, ← mul_sum, ← mul_sum]
      linear_combination (-(A x)) * hst
    rw [e]
    have := mul_le_mul_of_nonneg_left h1 hs
    have := mul_le_mul_of_nonneg_left h2 ht
    have hL : L = s * L + t * L := by rw [← add_mul, hst, one_mul]
    linarith
  have hext : (Feas h b w x).extremePoints ℝ ⊆ S := fun v hv => by
    obtain ⟨F, J, hJ, hp⟩ := extreme_chart h b w x v hv
    exact hch F J hJ (x, v) hp hx
  have hK := closure_convexHull_extremePoints (isCompact_feas h b w x) (convex_feas h b w x)
  have : Feas h b w x ⊆ S := by
    rw [← hK]
    exact closure_minimal (convexHull_min hext hSv) hSc
  exact this hu

/-! ## Pairs: eight charts in one variable -/

/-- **The pair charts.** A pair row affine in its marks is at most `L` on
`{a ∈ [0, h₁], b ∈ [0, h₂], −1 ≤ y ≤ c₀ + w₁ a + w₂ b}` once it is at most `L` at the four corners
of the marks (every cosine up to the cap) and on the four edges with the cosine at its cap. -/
theorem pair_le (h1 h2 c0 w1 w2 L : ℝ) (R : ℝ → ℝ → ℝ → ℝ) (A B1 B2 : ℝ → ℝ)
    (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b)
    (hV : ∀ a b, (a = 0 ∨ a = h1) → (b = 0 ∨ b = h2) → ∀ y, -1 ≤ y → y ≤ c0 + w1 * a + w2 * b →
      R y a b ≤ L)
    (hA : ∀ a b, 0 ≤ a → a ≤ h1 → (b = 0 ∨ b = h2) → -1 ≤ c0 + w1 * a + w2 * b →
      R (c0 + w1 * a + w2 * b) a b ≤ L)
    (hB : ∀ a b, (a = 0 ∨ a = h1) → 0 ≤ b → b ≤ h2 → -1 ≤ c0 + w1 * a + w2 * b →
      R (c0 + w1 * a + w2 * b) a b ≤ L)
    (y a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ h1) (hb0 : 0 ≤ b) (hb1 : b ≤ h2) (hy0 : -1 ≤ y)
    (hy1 : y ≤ c0 + w1 * a + w2 * b) : R y a b ≤ L := by
  have hcap : ∀ u : Fin 2 → ℝ, cap (fun _ : Fin 1 => c0) (fun _ => ![w1, w2]) u 0 =
      c0 + w1 * u 0 + w2 * u 1 := fun u => by
    simp [cap, Fin.sum_univ_two, add_assoc]
  have key := le_of_charts (σ := Fin 1) ![h1, h2] (fun _ => c0) (fun _ => ![w1, w2])
    (fun x u => R (x 0) (u 0) (u 1)) (fun x => A (x 0)) (fun x => ![B1 (x 0), B2 (x 0)])
    (fun x u => by simp [hR, Fin.sum_univ_two, add_assoc]) L (fun _ => True) ?_ (fun _ => y)
    trivial ![a, b]
    ⟨fun i => by fin_cases i <;> simp [*],
      fun e => ⟨hy0, by rw [Subsingleton.elim e 0, hcap]; simpa⟩⟩
  · simpa using key
  intro F J hJ p hp _
  obtain ⟨⟨hbox, hcp⟩, hF0, hF1, hJt⟩ := hp
  have b0 := hbox 0
  have b1 := hbox 1
  have c := hcp 0
  rw [hcap] at c
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at b0 b1
  have fix0 : F 0 ≠ none → p.2 0 = 0 ∨ p.2 0 = h1 := fun hn => by
    rcases ho : F 0 with _ | (_ | _)
    · exact absurd ho hn
    · exact Or.inl (hF0 0 ho)
    · exact Or.inr (by simpa using hF1 0 ho)
  have fix1 : F 1 ≠ none → p.2 1 = 0 ∨ p.2 1 = h2 := fun hn => by
    rcases ho : F 1 with _ | (_ | _)
    · exact absurd ho hn
    · exact Or.inl (hF0 1 ho)
    · exact Or.inr (by simpa using hF1 1 ho)
  have hnf : nfree F = (if F 0 = none then 1 else 0) + (if F 1 = none then 1 else 0) := by
    unfold nfree
    rw [Finset.card_filter, Fin.sum_univ_two]
  have hJle : J.card ≤ 1 := by simpa using Finset.card_le_univ J
  by_cases n0 : F 0 = none <;> by_cases n1 : F 1 = none
  · simp only [n0, n1, ↓reduceIte] at hnf; omega
  · simp only [n0, n1, ↓reduceIte] at hnf
    have hJ0 : (0 : Fin 1) ∈ J := by
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
      rwa [Subsingleton.elim e 0] at he
    have hx := hJt 0 hJ0
    rw [hcap] at hx
    rw [hx]
    exact hA _ _ b0.1 b0.2 (fix1 n1) (hx ▸ c.1)
  · simp only [n0, n1, ↓reduceIte] at hnf
    have hJ0 : (0 : Fin 1) ∈ J := by
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
      rwa [Subsingleton.elim e 0] at he
    have hx := hJt 0 hJ0
    rw [hcap] at hx
    rw [hx]
    exact hB _ _ (fix0 n0) b1.1 b1.2 (hx ▸ c.1)
  · exact hV _ _ (fix0 n0) (fix1 n1) _ c.1 c.2

/-- A free cosine runs over `[−1, c]` as `−1 + t (c + 1)`, `t ∈ [0, 1]`. -/
theorem le_of_unit (c L : ℝ) (g : ℝ → ℝ) (hg : ∀ t, 0 ≤ t → t ≤ 1 → g (-1 + t * (c + 1)) ≤ L)
    (y : ℝ) (hy0 : -1 ≤ y) (hy1 : y ≤ c) : g y ≤ L := by
  rcases eq_or_lt_of_le (show -1 ≤ c from hy0.trans hy1) with hc | hc
  · have : y = -1 + 0 * (c + 1) := by linarith
    rw [this]; exact hg 0 le_rfl zero_le_one
  · have hpos : 0 < c + 1 := by linarith
    have : y = -1 + (y + 1) / (c + 1) * (c + 1) := by field_simp; ring
    rw [this]
    exact hg _ (div_nonneg (by linarith) hpos.le) ((div_le_one hpos).mpr (by linarith))

/-- A free mark runs over `[0, h]` as `h s`, `s ∈ [0, 1]`. -/
theorem le_of_unit_mark (h L : ℝ) (g : ℝ → ℝ) (hg : ∀ s, 0 ≤ s → s ≤ 1 → g (h * s) ≤ L)
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ h) : g a ≤ L := by
  rcases eq_or_lt_of_le (ha0.trans ha1) with hh | hh
  · have : a = h * 0 := by rw [mul_zero]; linarith
    rw [this]; exact hg 0 le_rfl zero_le_one
  · have : a = h * (a / h) := by field_simp
    rw [this]
    exact hg _ (div_nonneg ha0 hh.le) ((div_le_one hh).mpr ha1)

/-! ## Triples: the charts in three variables, with the Gram determinant -/

/-- The caps of the sides `01`, `02`, `12` of a triple as rows of slopes on the marks. -/
def triW (w01 w10 w02 w20 w12 w21 : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![w01, w10, 0], ![w02, 0, w20], ![0, w12, w21]]

/-- The Gram determinant of three cosines. -/
def gram (x : Fin 3 → ℝ) : ℝ :=
  1 + 2 * x 0 * x 1 * x 2 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2

/-- **The triple charts.** A triple row affine in its marks is at most `L` on the set of the
marks in their boxes, each cosine between `−1` and its cap and the Gram determinant nonnegative,
once it is at most `L` on every chart where the Gram determinant is nonnegative. -/
theorem triple_le (h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (A B0 B1 B2 : ℝ → ℝ → ℝ → ℝ)
    (hR : ∀ X Y Z a b d, R X Y Z a b d = A X Y Z + B0 X Y Z * a + B1 X Y Z * b + B2 X Y Z * d)
    (hch : ∀ F J, J.card = nfree F →
      ∀ p ∈ chart ![h0, h1, h2] ![b01, b02, b12] (triW w01 w10 w02 w20 w12 w21) F J,
        0 ≤ gram p.1 → R (p.1 0) (p.1 1) (p.1 2) (p.2 0) (p.2 1) (p.2 2) ≤ L)
    (X Y Z a b d : ℝ) (ha : 0 ≤ a ∧ a ≤ h0) (hb : 0 ≤ b ∧ b ≤ h1) (hd : 0 ≤ d ∧ d ≤ h2)
    (hX : -1 ≤ X ∧ X ≤ b01 + w01 * a + w10 * b) (hY : -1 ≤ Y ∧ Y ≤ b02 + w02 * a + w20 * d)
    (hZ : -1 ≤ Z ∧ Z ≤ b12 + w12 * b + w21 * d)
    (hg : 0 ≤ 1 + 2 * X * Y * Z - X ^ 2 - Y ^ 2 - Z ^ 2) : R X Y Z a b d ≤ L := by
  have key := le_of_charts ![h0, h1, h2] ![b01, b02, b12] (triW w01 w10 w02 w20 w12 w21)
    (fun x u => R (x 0) (x 1) (x 2) (u 0) (u 1) (u 2)) (fun x => A (x 0) (x 1) (x 2))
    (fun x => ![B0 (x 0) (x 1) (x 2), B1 (x 0) (x 1) (x 2), B2 (x 0) (x 1) (x 2)])
    (fun x u => by simp [hR, Fin.sum_univ_three, add_assoc]) L (fun x => 0 ≤ gram x)
    (fun F J hJ p hp hgp => hch F J hJ p hp hgp) ![X, Y, Z] (by simpa [gram] using hg) ![a, b, d]
    ⟨fun i => by fin_cases i <;> simp [*], fun e => by
      fin_cases e <;> simp [cap, triW, Fin.sum_univ_three, *] <;> linarith⟩
  simpa using key

/-- The chart conditions of `pair_le`: the four corners with every cosine up to the cap, and the
four edges with the cosine at its cap. -/
def PairCharts (h1 h2 c0 w1 w2 L : ℝ) (R : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ a b, (a = 0 ∨ a = h1) → (b = 0 ∨ b = h2) → ∀ y, -1 ≤ y → y ≤ c0 + w1 * a + w2 * b →
      R y a b ≤ L) ∧
    (∀ a b, 0 ≤ a → a ≤ h1 → (b = 0 ∨ b = h2) → -1 ≤ c0 + w1 * a + w2 * b →
      R (c0 + w1 * a + w2 * b) a b ≤ L) ∧
    ∀ a b, (a = 0 ∨ a = h1) → 0 ≤ b → b ≤ h2 → -1 ≤ c0 + w1 * a + w2 * b →
      R (c0 + w1 * a + w2 * b) a b ≤ L

/-- The chart conditions of `triple_le`. -/
def TripleCharts (h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ F J, J.card = nfree F →
    ∀ p ∈ chart ![h0, h1, h2] ![b01, b02, b12] (triW w01 w10 w02 w20 w12 w21) F J,
      0 ≤ gram p.1 → R (p.1 0) (p.1 1) (p.1 2) (p.2 0) (p.2 1) (p.2 2) ≤ L

end D4Packing.MarkedBridge.Charts
