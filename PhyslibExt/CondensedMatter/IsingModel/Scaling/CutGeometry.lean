/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Cut Geometry for the Lattice Comparison

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:raw` (piece 3d), following Section `sec:regularity`. Fix `k` pairwise distinct points
`x : Fin k → ℝ³`. For each ordered pair `a ≠ a'` and coordinate `c` choose an allowed integer
normal `b` (`e_c`, or `e_c ± e_{c'}` with `c' ≠ c`, so `b c = 1`) with `b·(x_a − x_{a'}) ≠ 0`,
and an empty gap in the projections `b·x` separating `a` from `a'`; its upper labels `R` move
along `v = b · 𝟙_R`. Then every coordinate difference of `x + Σ_t s_t v_t` is a nonconstant
affine function of `s`, and avoiding finitely many hyperplanes gives a box of parameter
intervals `[α_t, β_t] ⊂ (−u, u)` on which all coordinate orderings are strict with margin,
while all gaps survive every offset and every partial shift.

* `exists_box_avoiding`: nonconstant affine functions stay `≥ ε` in absolute value on a box of
  positive side inside `(−u, u)^J`;
* `exists_allowedNormal`, `exists_gap`: the normal and the gap;
* `exists_cuts`: cut data for every triple `(a, a', c)`;
* `exists_cut_box`: the 3d statement.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.CutGeometry

open Finset

/-! ## Avoiding finitely many hyperplanes -/

theorem dense_affine_ne {J : Type*} [Fintype J] (c : ℝ) (b : J → ℝ) (hb : ∃ j, b j ≠ 0) :
    Dense {s : J → ℝ | c + ∑ j, b j * s j ≠ 0} := by
  classical
  obtain ⟨j, hj⟩ := hb
  rw [Metric.dense_iff]
  intro s r hr
  by_cases h : c + ∑ j, b j * s j = 0
  · refine ⟨s + Pi.single j (r / 2), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      calc ‖(Pi.single j (r / 2) : J → ℝ)‖ = ‖r / 2‖ := by rw [Pi.norm_single]
        _ < r := by rw [Real.norm_of_nonneg (by positivity)]; linarith
    · simp only [Set.mem_ofPred_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      have : ∑ i, b i * (Pi.single j (r / 2) : J → ℝ) i = b j * (r / 2) := by
        simp [Pi.single_apply]
      rw [this, ← add_assoc, h, zero_add]
      exact mul_ne_zero hj (by positivity)
  · exact ⟨s, Metric.mem_ball_self hr, h⟩

theorem exists_pos_lt_all {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ ε > 0, ∀ i, ε < f i := by
  have := Fintype.ofFinite ι
  have hS : 0 < 1 + ∑ i, (f i)⁻¹ := by
    have := Finset.sum_nonneg (fun j (_ : j ∈ (univ : Finset ι)) => (inv_pos.2 (hf j)).le)
    linarith
  refine ⟨(1 + ∑ i, (f i)⁻¹)⁻¹, inv_pos.2 hS, fun i => ?_⟩
  have hi : (f i)⁻¹ < 1 + ∑ j, (f j)⁻¹ := by
    have := Finset.single_le_sum (f := fun j => (f j)⁻¹) (fun j _ => (inv_pos.2 (hf j)).le)
      (Finset.mem_univ i)
    linarith
  have := hf i
  rw [inv_lt_comm₀ hS this]
  exact hi

/-- **Avoiding finitely many hyperplanes**: nonconstant affine functions `c_p + Σ b_{p j} s_j`
stay at least `ε` in absolute value on a box `Π [α_j, β_j]`, `−u < α_j < β_j < u`. -/
theorem exists_box_avoiding {ι J : Type*} [Finite ι] [Fintype J] (c : ι → ℝ) (b : ι → J → ℝ)
    (hb : ∀ p, ∃ j, b p j ≠ 0) {u : ℝ} (hu : 0 < u) :
    ∃ α β : J → ℝ, (∀ j, -u < α j ∧ α j < β j ∧ β j < u) ∧ ∃ ε > 0,
      ∀ s : J → ℝ, (∀ j, s j ∈ Set.Icc (α j) (β j)) → ∀ p, ε ≤ |c p + ∑ j, b p j * s j| := by
  classical
  have := Fintype.ofFinite ι
  set A : ι → (J → ℝ) → ℝ := fun p s => c p + ∑ j, b p j * s j
  have hAc : ∀ p, Continuous (A p) := fun p => by fun_prop
  have hdense : Dense (⋂ p, {s : J → ℝ | A p s ≠ 0}) :=
    dense_iInter_of_isOpen (fun p => isOpen_ne_fun (hAc p) continuous_const)
      (fun p => dense_affine_ne (c p) (b p) (hb p))
  set box : Set (J → ℝ) := {s | ∀ j, s j ∈ Set.Ioo (-u) u}
  have hbox : IsOpen box := by
    simp only [box, Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun j => isOpen_Ioo.preimage (continuous_apply j))
  have hbox0 : (0 : J → ℝ) ∈ box := fun j => ⟨by simp; linarith, by simp [hu]⟩
  obtain ⟨s0, hs0b, hs0d⟩ := hdense.inter_open_nonempty box hbox ⟨0, hbox0⟩
  have hs0 : ∀ p, A p s0 ≠ 0 := fun p => by have := Set.mem_iInter.1 hs0d p; exact this
  obtain ⟨ε, hε, hεp⟩ := exists_pos_lt_all (fun p => |A p s0|) (fun p => abs_pos.2 (hs0 p))
  set U : Set (J → ℝ) := box ∩ ⋂ p, {s | ε < |A p s|}
  have hU : IsOpen U := hbox.inter (isOpen_iInter_of_finite
    (fun p => isOpen_lt continuous_const ((hAc p).abs)))
  have hs0U : s0 ∈ U := ⟨hs0b, Set.mem_iInter.2 hεp⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU s0 hs0U
  refine ⟨fun j => s0 j - r / 2, fun j => s0 j + r / 2, ?_, ε, hε, ?_⟩
  · intro j
    have h1 : s0 - Pi.single j (r / 2) ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Pi.norm_single,
        Real.norm_of_nonneg (by positivity)]; linarith)
    have h2 : s0 + Pi.single j (r / 2) ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single,
        Real.norm_of_nonneg (by positivity)]; linarith)
    have h1' := (h1.1 j).1
    have h2' := (h2.1 j).2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same] at h1' h2'
    exact ⟨h1', by linarith, h2'⟩
  · intro s hs p
    have hsU : s ∈ U := hball (by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro j
      rw [Real.dist_eq, abs_lt]
      have := hs j
      simp only [Set.mem_Icc] at this
      constructor <;> linarith)
    exact (Set.mem_iInter.1 hsU.2 p).le

/-! ## Allowed normals and gaps -/

/-- `b·z = Σ_l b_l z_l` for an integer normal `b`. -/
def dot (b : Fin 3 → ℤ) (z : Fin 3 → ℝ) : ℝ := ∑ l, (b l : ℝ) * z l

theorem dot_add (b : Fin 3 → ℤ) (z w : Fin 3 → ℝ) : dot b (z + w) = dot b z + dot b w := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_sub (b : Fin 3 → ℤ) (z w : Fin 3 → ℝ) : dot b (z - w) = dot b z - dot b w := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- An allowed normal for coordinate `c`: the axial `e_c` (as in `axialStepCrit`) or a face
diagonal `e_c ± e_{c'}`, `c' ≠ c` (as in `diagStep`). -/
def IsAllowedNormal (b : Fin 3 → ℤ) (c : Fin 3) : Prop :=
  b = Pi.single c 1 ∨
    ∃ c', c' ≠ c ∧ ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ b = Pi.single c 1 + σ • Pi.single c' 1

theorem IsAllowedNormal.apply_self {b : Fin 3 → ℤ} {c : Fin 3} (h : IsAllowedNormal b c) :
    b c = 1 := by
  rcases h with rfl | ⟨c', hc', σ, -, rfl⟩
  · simp
  · simp [Ne.symm hc']

theorem IsAllowedNormal.abs_le_one {b : Fin 3 → ℤ} {c : Fin 3} (h : IsAllowedNormal b c)
    (l : Fin 3) : |b l| ≤ 1 := by
  rcases h with rfl | ⟨c', hc', σ, hσ, rfl⟩
  · by_cases hl : l = c <;> simp [hl]
  · by_cases hl : l = c
    · subst hl; simp [Ne.symm hc']
    · by_cases hl' : l = c'
      · subst hl'; rcases hσ with rfl | rfl <;> simp [hl]
      · simp [hl, hl']

/-- **The normal** (Qiu `sec:regularity`): for `δ ≠ 0` and a coordinate `c` there is an allowed
normal `b` with `b·δ ≠ 0` (`e_c` if `c` is a largest coordinate of `δ`, else `e_c ± e_j` with `j`
largest and the sign that adds absolute values). -/
theorem exists_allowedNormal {δ : Fin 3 → ℝ} (hδ : δ ≠ 0) (c : Fin 3) :
    ∃ b, IsAllowedNormal b c ∧ dot b δ ≠ 0 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image univ (fun l => |δ l|) univ_nonempty
  have hj0 : δ j ≠ 0 := by
    intro h0
    apply hδ; funext l
    have := hj l (mem_univ l); rw [h0, abs_zero] at this
    exact abs_nonpos_iff.1 this
  by_cases hcj : c = j
  · subst hcj
    refine ⟨Pi.single c 1, Or.inl rfl, ?_⟩
    simpa [dot, Pi.single_apply] using hj0
  · by_cases hs : 0 ≤ δ c * δ j
    · refine ⟨Pi.single c 1 + (1 : ℤ) • Pi.single j 1,
        Or.inr ⟨j, Ne.symm hcj, 1, Or.inl rfl, rfl⟩, ?_⟩
      have : dot (Pi.single c 1 + (1 : ℤ) • Pi.single j 1) δ = δ c + δ j := by
        simp [dot, Pi.single_apply, add_mul, Finset.sum_add_distrib]
      rw [this]; intro h
      have : δ c = -δ j := by linarith
      rw [this] at hs; nlinarith [mul_self_pos.2 hj0]
    · refine ⟨Pi.single c 1 + (-1 : ℤ) • Pi.single j 1,
        Or.inr ⟨j, Ne.symm hcj, -1, Or.inr rfl, rfl⟩, ?_⟩
      have : dot (Pi.single c 1 + (-1 : ℤ) • Pi.single j 1) δ = δ c - δ j := by
        simp [dot, Pi.single_apply, add_mul, Finset.sum_add_distrib, sub_eq_add_neg]
      rw [this]; intro h
      have : δ c = δ j := by linarith
      rw [this] at hs; exact hs (mul_self_nonneg _)

/-- **The gap**: if `p a < p b` there is an upper set `R ∋ b`, `a ∉ R`, with an empty gap
`g > 0` between `R` and its complement. -/
theorem exists_gap {k : ℕ} (p : Fin k → ℝ) {a b : Fin k} (hab : p a < p b) :
    ∃ R : Finset (Fin k), a ∉ R ∧ b ∈ R ∧ ∃ g > 0, ∀ c ∈ R, ∀ c' ∉ R, p c' + g ≤ p c := by
  classical
  set L := univ.filter (fun c => p c < p b)
  have haL : a ∈ L := Finset.mem_filter.2 ⟨mem_univ a, hab⟩
  obtain ⟨m, hmL, hm⟩ := Finset.exists_max_image L p ⟨a, haL⟩
  have hmb : p m < p b := (Finset.mem_filter.1 hmL).2
  refine ⟨univ.filter (fun c => p b ≤ p c), by simp [not_le.2 hab], by simp, p b - p m,
    by linarith, fun c hc c' hc' => ?_⟩
  have hc1 : p b ≤ p c := (Finset.mem_filter.1 hc).2
  have hc2 : p c' < p b := by simpa using hc'
  have := hm c' (Finset.mem_filter.2 ⟨mem_univ _, hc2⟩)
  linarith

/-! ## The cuts and the parameter box -/

variable {k : ℕ}

/-- The index set: triples `(a, a', c)` (pair of labels, coordinate). -/
abbrev Idx (k : ℕ) := Fin k × Fin k × Fin 3

/-- The suffix direction `v = b · 𝟙_R`: the labels in `R` move by `b`. -/
def suffixDir (b : Fin 3 → ℤ) (R : Finset (Fin k)) : Fin k → Fin 3 → ℤ :=
  fun c => if c ∈ R then b else 0

/-- `x + y + Σ_{t ∈ S} s_t v_t`. -/
def shiftCfg (x y : Fin k → Fin 3 → ℝ) (v : Idx k → Fin k → Fin 3 → ℤ) (s : Idx k → ℝ)
    (S : Finset (Idx k)) : Fin k → Fin 3 → ℝ :=
  fun a l => x a l + y a l + ∑ t ∈ S, s t * (v t a l : ℝ)

/-- **Cut data** (Qiu `sec:raw` / `sec:regularity`): for every triple `(a, a', c)` an allowed normal
`b` for `c`, an upper set `R` separating `a ≠ a'`, and a gap `g > 0`. -/
theorem exists_cuts (x : Fin k → Fin 3 → ℝ) (hx : Function.Injective x) :
    ∃ (b : Idx k → Fin 3 → ℤ) (R : Idx k → Finset (Fin k)) (g : Idx k → ℝ),
      (∀ t, IsAllowedNormal (b t) t.2.2) ∧
      (∀ t, t.1 ≠ t.2.1 → (t.1 ∉ R t ∧ t.2.1 ∈ R t) ∨ (t.1 ∈ R t ∧ t.2.1 ∉ R t)) ∧
      (∀ t, 0 < g t) ∧
      (∀ t, ∀ c ∈ R t, ∀ c' ∉ R t, dot (b t) (x c') + g t ≤ dot (b t) (x c)) := by
  classical
  have key : ∀ t : Idx k, ∃ (bt : Fin 3 → ℤ) (Rt : Finset (Fin k)) (gt : ℝ),
      IsAllowedNormal bt t.2.2 ∧
      (t.1 ≠ t.2.1 → (t.1 ∉ Rt ∧ t.2.1 ∈ Rt) ∨ (t.1 ∈ Rt ∧ t.2.1 ∉ Rt)) ∧ 0 < gt ∧
      (∀ c ∈ Rt, ∀ c' ∉ Rt, dot bt (x c') + gt ≤ dot bt (x c)) := by
    rintro ⟨a, a', c⟩
    by_cases haa : a = a'
    · exact ⟨Pi.single c 1, ∅, 1, Or.inl rfl, fun h => absurd haa h, one_pos, by simp⟩
    · have hδ : x a - x a' ≠ 0 := sub_ne_zero.2 (fun h => haa (hx h))
      obtain ⟨bt, hbt, hdot⟩ := exists_allowedNormal hδ c
      rw [dot_sub] at hdot
      rcases lt_or_gt_of_ne hdot with h | h
      · have h' : dot bt (x a) < dot bt (x a') := by linarith
        obtain ⟨Rt, h1, h2, gt, hg, hgap⟩ := exists_gap (fun c => dot bt (x c)) h'
        exact ⟨bt, Rt, gt, hbt, fun _ => Or.inl ⟨h1, h2⟩, hg, hgap⟩
      · have h' : dot bt (x a') < dot bt (x a) := by linarith
        obtain ⟨Rt, h1, h2, gt, hg, hgap⟩ := exists_gap (fun c => dot bt (x c)) h'
        exact ⟨bt, Rt, gt, hbt, fun _ => Or.inr ⟨h2, h1⟩, hg, hgap⟩
  choose b R g hb hR hg hgap using key
  exact ⟨b, R, g, hb, hR, hg, hgap⟩

theorem abs_dot_le {b : Fin 3 → ℤ} {c : Fin 3} (hb : IsAllowedNormal b c) {z : Fin 3 → ℝ}
    {η : ℝ} (hz : ∀ l, |z l| ≤ η) : |dot b z| ≤ 3 * η := by
  unfold dot
  calc |∑ l, (b l : ℝ) * z l| ≤ ∑ l, |(b l : ℝ) * z l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin 3, η := Finset.sum_le_sum (fun l _ => by
        rw [abs_mul]
        have h1 : |(b l : ℝ)| ≤ 1 := by exact_mod_cast hb.abs_le_one l
        calc |(b l : ℝ)| * |z l| ≤ 1 * η :=
              mul_le_mul h1 (hz l) (abs_nonneg _) zero_le_one
          _ = η := one_mul η)
    _ = 3 * η := by simp

theorem abs_suffixDir_le {b : Fin 3 → ℤ} {c : Fin 3} (hb : IsAllowedNormal b c)
    (R : Finset (Fin k)) (a : Fin k) (l : Fin 3) : |(suffixDir b R a l : ℝ)| ≤ 1 := by
  unfold suffixDir
  split_ifs
  · exact_mod_cast hb.abs_le_one l
  · simp

/-- **Qiu `sec:raw`, cut geometry** (piece 3d). For pairwise distinct `x : Fin k → ℝ³` there are
cut data (allowed normals `b_t`, upper sets `R_t` separating each pair, gaps `g_t > 0`, suffix
directions `v_t = b_t 𝟙_{R_t}`) and `u₀ > 0` such that for every `0 < u ≤ u₀` there are parameter
intervals `[α_t, β_t] ⊂ (−u, u)` of positive length and `δ, ρ > 0` with:
* every gap stays `≥ δ` at `x + y + Σ_{t ∈ S} s_t v_t` for every offset `‖y‖ ≤ ρ`, every
  `|s_t| ≤ u` and every partial set `S`;
* every coordinate difference of `x + y + Σ_t s_t v_t` has size `≥ δ` for `‖y‖ ≤ ρ`,
  `s ∈ Π [α_t, β_t]`. -/
theorem exists_cut_box (x : Fin k → Fin 3 → ℝ) (hx : Function.Injective x) :
    ∃ (b : Idx k → Fin 3 → ℤ) (R : Idx k → Finset (Fin k)) (g : Idx k → ℝ),
      (∀ t, IsAllowedNormal (b t) t.2.2) ∧
      (∀ t, t.1 ≠ t.2.1 → (t.1 ∉ R t ∧ t.2.1 ∈ R t) ∨ (t.1 ∈ R t ∧ t.2.1 ∉ R t)) ∧
      (∀ t, 0 < g t) ∧
      (∀ t, ∀ c ∈ R t, ∀ c' ∉ R t, dot (b t) (x c') + g t ≤ dot (b t) (x c)) ∧
      ∃ u₀ > 0, ∃ γ > 0,
        (∀ y : Fin k → Fin 3 → ℝ, ‖y‖ ≤ γ / 12 → ∀ s : Idx k → ℝ, (∀ t, |s t| ≤ u₀) →
          ∀ S : Finset (Idx k), ∀ t, ∀ c ∈ R t, ∀ c' ∉ R t,
            dot (b t) (shiftCfg x y (fun t => suffixDir (b t) (R t)) s S c') + γ ≤
              dot (b t) (shiftCfg x y (fun t => suffixDir (b t) (R t)) s S c)) ∧
        ∀ u, 0 < u → u ≤ u₀ →
        ∃ α β : Idx k → ℝ, (∀ t, -u < α t ∧ α t < β t ∧ β t < u) ∧ ∃ δ > 0, ∃ ρ > 0,
          (∀ y : Fin k → Fin 3 → ℝ, ‖y‖ ≤ ρ → ∀ s : Idx k → ℝ, (∀ t, |s t| ≤ u) →
            ∀ S : Finset (Idx k), ∀ t, ∀ c ∈ R t, ∀ c' ∉ R t,
              dot (b t) (shiftCfg x y (fun t => suffixDir (b t) (R t)) s S c') + δ ≤
                dot (b t) (shiftCfg x y (fun t => suffixDir (b t) (R t)) s S c)) ∧
          (∀ y : Fin k → Fin 3 → ℝ, ‖y‖ ≤ ρ → ∀ s : Idx k → ℝ,
            (∀ t, s t ∈ Set.Icc (α t) (β t)) → ∀ a a', a ≠ a' → ∀ l,
              δ ≤ |shiftCfg x y (fun t => suffixDir (b t) (R t)) s univ a l -
                shiftCfg x y (fun t => suffixDir (b t) (R t)) s univ a' l|) := by
  classical
  obtain ⟨b, R, g, hb, hR, hg, hgap⟩ := exists_cuts x hx
  refine ⟨b, R, g, hb, hR, hg, hgap, ?_⟩
  set v : Idx k → Fin k → Fin 3 → ℤ := fun t => suffixDir (b t) (R t)
  obtain ⟨gm, hgm, hgmt⟩ := exists_pos_lt_all g hg
  set N : ℝ := (Fintype.card (Idx k) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set u₀ : ℝ := gm / (24 * (N + 1)) with hu₀def
  have hu₀ : 0 < u₀ := by positivity
  have hstrong : ∀ y : Fin k → Fin 3 → ℝ, ‖y‖ ≤ gm / 2 / 12 → ∀ s : Idx k → ℝ,
      (∀ t, |s t| ≤ u₀) → ∀ S : Finset (Idx k), ∀ t, ∀ c ∈ R t, ∀ c' ∉ R t,
        dot (b t) (shiftCfg x y v s S c') + gm / 2 ≤ dot (b t) (shiftCfg x y v s S c) := by
    intro y hy s hs S t c hc c' hc'
    set u := u₀
    have hyc : ∀ a l, |y a l| ≤ gm / 24 := fun a l =>
      ((norm_le_pi_norm (y a) l).trans (norm_le_pi_norm y a)).trans (hy.trans (by linarith))
    have hΔ : ∀ a l, |shiftCfg x y v s S a l - x a l| ≤ gm / 24 + N * u := by
      intro a l
      have hsum : |∑ t' ∈ S, s t' * (v t' a l : ℝ)| ≤ N * u := by
        calc |∑ t' ∈ S, s t' * (v t' a l : ℝ)| ≤ ∑ t' ∈ S, |s t' * (v t' a l : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t' ∈ S, u := Finset.sum_le_sum (fun t' _ => by
              rw [abs_mul]
              calc |s t'| * |(v t' a l : ℝ)| ≤ u * 1 :=
                    mul_le_mul (hs t') (abs_suffixDir_le (hb t') _ a l) (abs_nonneg _) hu₀.le
                _ = u := mul_one u)
          _ ≤ ∑ _t' : Idx k, u := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S)
              (fun _ _ _ => hu₀.le)
          _ = N * u := by simp [N]
      have : shiftCfg x y v s S a l - x a l = y a l + ∑ t' ∈ S, s t' * (v t' a l : ℝ) := by
        simp only [shiftCfg]; ring
      rw [this]
      calc |y a l + ∑ t' ∈ S, s t' * (v t' a l : ℝ)|
          ≤ |y a l| + |∑ t' ∈ S, s t' * (v t' a l : ℝ)| := abs_add_le _ _
        _ ≤ gm / 24 + N * u := add_le_add (hyc a l) hsum
    have hNu : N * u ≤ gm / 24 := by
      calc N * u ≤ (N + 1) * (gm / (24 * (N + 1))) := by
            gcongr; linarith
        _ = gm / 24 := by field_simp
    have hdc : ∀ a, |dot (b t) (shiftCfg x y v s S a) - dot (b t) (x a)| ≤ 3 * (gm / 12) := by
      intro a
      rw [← dot_sub]
      exact abs_dot_le (hb t) (fun l => by
        have := hΔ a l
        simp only [Pi.sub_apply]; linarith)
    have h1 := hgap t c hc c' hc'
    have h2 := abs_le.1 (hdc c)
    have h3 := abs_le.1 (hdc c')
    have h4 := hgmt t
    linarith [h2.1, h3.2]
  refine ⟨u₀, hu₀, gm / 2, by positivity, hstrong, fun u hu huu => ?_⟩
  -- the box
  let P := {p : Idx k // p.1 ≠ p.2.1}
  have hcoef : ∀ p : P, ∃ t, ((v t p.1.1 p.1.2.2 : ℝ) - v t p.1.2.1 p.1.2.2) ≠ 0 := by
    intro p
    refine ⟨p.1, ?_⟩
    have h1 := (hb p.1).apply_self
    rcases hR p.1 p.2 with ⟨ha, ha'⟩ | ⟨ha, ha'⟩
    · simp [v, suffixDir, ha, ha', h1]
    · simp [v, suffixDir, ha, ha', h1]
  obtain ⟨α, β, hαβ, ε, hε, hbox⟩ := exists_box_avoiding
    (fun p : P => x p.1.1 p.1.2.2 - x p.1.2.1 p.1.2.2)
    (fun p t => (v t p.1.1 p.1.2.2 : ℝ) - v t p.1.2.1 p.1.2.2) hcoef hu
  refine ⟨α, β, hαβ, min (ε / 2) (gm / 2), by positivity, min (ε / 4) (gm / 24), by positivity,
    ?_, ?_⟩
  · -- gaps
    intro y hy s hs S t c hc c' hc'
    have := hstrong y (hy.trans ((min_le_right _ _).trans (by linarith))) s
      (fun t => (hs t).trans huu) S t c hc c' hc'
    have h5 : min (ε / 2) (gm / 2) ≤ gm / 2 := min_le_right _ _
    linarith
  · -- coordinate differences
    intro y hy s hs a a' haa l
    have hyc : ∀ a l, |y a l| ≤ ε / 4 := fun a l =>
      (((norm_le_pi_norm (y a) l).trans (norm_le_pi_norm y a)).trans hy).trans (min_le_left _ _)
    have hb0 := hbox s hs ⟨(a, a', l), haa⟩
    have heq : shiftCfg x y v s univ a l - shiftCfg x y v s univ a' l =
        (x a l - x a' l + ∑ t, ((v t a l : ℝ) - v t a' l) * s t) + (y a l - y a' l) := by
      simp only [shiftCfg, sub_mul, Finset.sum_sub_distrib]
      rw [show ∑ t, s t * (v t a l : ℝ) = ∑ t, (v t a l : ℝ) * s t from
          Finset.sum_congr rfl (fun _ _ => mul_comm _ _),
        show ∑ t, s t * (v t a' l : ℝ) = ∑ t, (v t a' l : ℝ) * s t from
          Finset.sum_congr rfl (fun _ _ => mul_comm _ _)]
      ring
    rw [heq]
    have hy2 : |y a l - y a' l| ≤ ε / 2 := by
      calc |y a l - y a' l| ≤ |y a l| + |y a' l| := abs_sub _ _
        _ ≤ ε / 4 + ε / 4 := add_le_add (hyc a l) (hyc a' l)
        _ = ε / 2 := by ring
    have := abs_add_le (x a l - x a' l + ∑ t, ((v t a l : ℝ) - v t a' l) * s t +
      (y a l - y a' l)) (-(y a l - y a' l))
    rw [add_neg_cancel_right, abs_neg] at this
    have h6 : min (ε / 2) (gm / 2) ≤ ε / 2 := min_le_left _ _
    linarith

end StatMech.Ising.Scaling.CutGeometry
