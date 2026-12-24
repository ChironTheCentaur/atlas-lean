/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lagrange Interpolation with a Contour Remainder

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:raw` (piece 3c of the lattice comparison): if `f` is holomorphic and bounded by `C`
on the disc `|z - c| ≤ 8u`, and `|f| ≤ C e^{-M}` at `ℓ` real nodes `c + t_k` in `[-u, u]` with
pairwise spacing `≥ c₂/ℓ`, then `|f(c)| ≤ C (B^ℓ e^{-M} + 3^{-ℓ})`; choosing `ℓ ≍ M` gives
`|f(c)| ≤ C' e^{-θ M}`.

Proof: the partial-fraction (Hermite) identity
`Σ_i f(v_i) / Π_{j ≠ i}(v_i - v_j) = (2πi)⁻¹ ∮ f(z) / Π_i (z - v_i) dz` over the nodes and the
centre, from `Σ_i Π_{j≠i}(z - v_j)/(v_i - v_j) = 1` (Mathlib's `Lagrange.sum_basis`) and Cauchy's
formula; the Lagrange weights are bounded through
`Π_{j ≠ k} |t_k - t_j| ≥ (c₂/ℓ)^{ℓ-1} (ℓ-1)! / 2^{ℓ-1}` (nodes to the right of `t_k` sit at
distances `≥ δ, 2δ, …`, likewise to the left).

* `prod_sub_ge`, `prod_abs_sub_ge`: the spacing products;
* `sum_nodeWeight_mul_prod`, `inv_prod_eq_sum`, `sum_nodeWeight_mul_eq_circleIntegral`: the
  Hermite identity for any finite injective family of nodes in the disc;
* `norm_le_lagrange_contour`: the bound `|f(c)| ≤ C (B^ℓ e^{-M} + 3^{-ℓ})`,
  `B = e · max 1 (2u/c₂)`;
* `norm_le_exp_neg`: with `ℓ = max 1 ⌊γ M⌋₊`, `|f(c)| ≤ C (B + 3) e^{-θ M}`,
  `θ = min (1/2) (γ log 3)`, for any `0 < γ` with `γ log B ≤ 1/2`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.LagrangeContour

open Complex Metric Finset

/-! ## Spacing products -/

theorem card_mul_le_of_spaced {δ x0 : ℝ} (S : Finset ℝ) :
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) → (∀ x ∈ S, δ ≤ x - x0) →
      ∀ y ∈ S, (∀ x ∈ S, x ≤ y) → (S.card : ℝ) * δ ≤ y - x0 := by
  induction S using Finset.induction_on_max with
  | empty => intro _ _ y hy; simp at hy
  | insert a s hlt ih =>
    intro hsp h0 y hy hmax
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hya : y = a := by
      rcases Finset.mem_insert.1 hy with h | h
      · exact h
      · exact absurd (hmax a (Finset.mem_insert_self a s)) (not_le.2 (hlt y h))
    subst hya
    rw [Finset.card_insert_of_notMem has, Nat.cast_succ]
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs; simpa using h0 y (Finset.mem_insert_self y ∅)
    · have hm := s.max'_mem hs
      have ih' := ih (fun x hx z hz => hsp x (Finset.mem_insert_of_mem hx) z
        (Finset.mem_insert_of_mem hz)) (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
        (s.max' hs) hm (fun x hx => s.le_max' x hx)
      have hgap : δ ≤ y - s.max' hs := by
        have := hsp y (Finset.mem_insert_self y s) (s.max' hs) (Finset.mem_insert_of_mem hm)
          (ne_of_gt (hlt _ hm))
        rwa [abs_of_pos (sub_pos.2 (hlt _ hm))] at this
      linarith

/-- Points spaced by `δ` and all at distance `≥ δ` to the right of `x0`:
`Π (x - x0) ≥ δ^{|S|} |S|!`. -/
theorem prod_sub_ge {δ x0 : ℝ} (hδ : 0 ≤ δ) (S : Finset ℝ) :
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) → (∀ x ∈ S, δ ≤ x - x0) →
      δ ^ S.card * (S.card.factorial : ℝ) ≤ ∏ x ∈ S, (x - x0) := by
  induction S using Finset.induction_on_max with
  | empty => intro _ _; simp
  | insert a s hlt ih =>
    intro hsp h0
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hsp' : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ |x - y| := fun x hx z hz =>
      hsp x (Finset.mem_insert_of_mem hx) z (Finset.mem_insert_of_mem hz)
    have h0' : ∀ x ∈ s, δ ≤ x - x0 := fun x hx => h0 x (Finset.mem_insert_of_mem hx)
    have hcard := card_mul_le_of_spaced (insert a s) hsp h0 a (Finset.mem_insert_self a s)
      (fun x hx => by
        rcases Finset.mem_insert.1 hx with h | h
        · exact h.le
        · exact (hlt x h).le)
    rw [Finset.card_insert_of_notMem has] at hcard ⊢
    rw [Finset.prod_insert has, Nat.factorial_succ, pow_succ]
    have hih := ih hsp' h0'
    have hnn : 0 ≤ δ ^ s.card * (s.card.factorial : ℝ) := by positivity
    push_cast at hcard ⊢
    calc δ ^ s.card * δ * ((s.card + 1) * (s.card.factorial : ℝ))
        = ((s.card + 1) * δ) * (δ ^ s.card * (s.card.factorial : ℝ)) := by ring
      _ ≤ (a - x0) * ∏ x ∈ s, (x - x0) :=
          mul_le_mul hcard hih hnn
            (by linarith [mul_nonneg (by positivity : (0:ℝ) ≤ s.card + 1) hδ])

/-- **Spacing product**: for `ℓ` reals with pairwise spacing `≥ δ`,
`Π_{j ≠ k} |t_k - t_j| ≥ δ^{ℓ-1} (ℓ-1)! / 2^{ℓ-1}`. -/
theorem prod_abs_sub_ge {l : ℕ} {δ : ℝ} (hδ : 0 < δ) (t : Fin l → ℝ)
    (hsp : ∀ i j, i ≠ j → δ ≤ |t i - t j|) (k : Fin l) :
    δ ^ (l - 1) * ((l - 1).factorial : ℝ) / 2 ^ (l - 1) ≤
      ∏ j ∈ univ.erase k, |t k - t j| := by
  have hinj : Function.Injective t := fun i j h => by
    by_contra hij; have := hsp i j hij; rw [h, sub_self, abs_zero] at this; linarith
  set A := (univ.erase k).filter (fun j => t k < t j)
  set Bf := (univ.erase k).filter (fun j => ¬ t k < t j)
  have hsplit := Finset.prod_filter_mul_prod_filter_not (univ.erase k) (fun j => t k < t j)
    (fun j => |t k - t j|)
  have hA : ∏ j ∈ A, |t k - t j| = ∏ x ∈ A.image t, (x - t k) := by
    rw [Finset.prod_image (fun i _ j _ h => hinj h)]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have := (Finset.mem_filter.1 hj).2
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 this)]
  have hB : ∏ j ∈ Bf, |t k - t j| = ∏ x ∈ Bf.image (fun j => -t j), (x - -t k) := by
    rw [Finset.prod_image (fun i _ j _ h => hinj (neg_injective h))]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have := (Finset.mem_filter.1 hj).2
    rw [abs_of_nonneg (by linarith [not_lt.1 this])]; ring
  have hAc : (A.image t).card = A.card := Finset.card_image_of_injective _ hinj
  have hBc : (Bf.image (fun j => -t j)).card = Bf.card :=
    Finset.card_image_of_injective _ (fun i j h => hinj (neg_injective h))
  have hPA := prod_sub_ge hδ.le (A.image t) (x0 := t k)
    (by
      intro x hx y hy hxy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      exact hsp i j (fun h => hxy (h ▸ rfl)))
    (by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      have hj' := Finset.mem_filter.1 hj
      have := hsp j k (Finset.ne_of_mem_erase hj'.1)
      rwa [abs_of_pos (sub_pos.2 hj'.2)] at this)
  have hPB := prod_sub_ge hδ.le (Bf.image (fun j => -t j)) (x0 := -t k)
    (by
      intro x hx y hy hxy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      have := hsp i j (fun h => hxy (h ▸ rfl))
      rwa [show -t i - -t j = -(t i - t j) by ring, abs_neg])
    (by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      have hj' := Finset.mem_filter.1 hj
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj'.1
      have := hsp k j (Ne.symm hjk)
      have hlt : t j < t k := lt_of_le_of_ne (not_lt.1 hj'.2) (fun h => hjk (hinj h))
      rw [abs_of_pos (sub_pos.2 hlt)] at this
      linarith)
  rw [hAc] at hPA; rw [hBc] at hPB
  have hcard : A.card + Bf.card = l - 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin]
  rw [← hsplit, hA, hB]
  have hfac : ((l - 1).factorial : ℝ) / 2 ^ (l - 1) ≤
      (A.card.factorial : ℝ) * (Bf.card.factorial : ℝ) := by
    rw [div_le_iff₀ (by positivity), ← hcard]
    have h1 := Nat.add_choose_mul_factorial_mul_factorial A.card Bf.card
    have h2 := Nat.choose_le_two_pow (A.card + Bf.card) Bf.card
    have : ((A.card + Bf.card).factorial : ℝ) ≤
        (A.card.factorial : ℝ) * (Bf.card.factorial : ℝ) * 2 ^ (A.card + Bf.card) := by
      rw [← h1]; push_cast
      have : ((A.card + Bf.card).choose Bf.card : ℝ) ≤ 2 ^ (A.card + Bf.card) := by
        exact_mod_cast h2
      nlinarith [Nat.factorial_pos A.card, Nat.factorial_pos Bf.card,
        (by positivity : (0:ℝ) ≤ (A.card.factorial : ℝ) * (Bf.card.factorial : ℝ))]
    exact this
  calc δ ^ (l - 1) * ((l - 1).factorial : ℝ) / 2 ^ (l - 1)
      = δ ^ (l - 1) * (((l - 1).factorial : ℝ) / 2 ^ (l - 1)) := by ring
    _ ≤ δ ^ (A.card + Bf.card) * ((A.card.factorial : ℝ) * (Bf.card.factorial : ℝ)) := by
        rw [hcard]; gcongr
    _ = (δ ^ A.card * A.card.factorial) * (δ ^ Bf.card * Bf.card.factorial) := by ring
    _ ≤ _ := mul_le_mul hPA hPB (by positivity)
        (Finset.prod_nonneg (fun x hx => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
          have := (Finset.mem_filter.1 hj).2; linarith))

/-! ## The Hermite identity -/

section Hermite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The node weight `1 / Π_{j ≠ i} (v_i - v_j)`. -/
noncomputable def nodeWeight (v : ι → ℂ) (i : ι) : ℂ := (∏ j ∈ univ.erase i, (v i - v j))⁻¹

/-- `Σ_i Π_{j ≠ i} (z - v_j) / (v_i - v_j) = 1` (Lagrange interpolation of `1`). -/
theorem sum_nodeWeight_mul_prod [Nonempty ι] {v : ι → ℂ} (hv : Function.Injective v) (z : ℂ) :
    ∑ i, nodeWeight v i * ∏ j ∈ univ.erase i, (z - v j) = 1 := by
  have h := congrArg (Polynomial.eval z)
    (Lagrange.sum_basis (s := (univ : Finset ι)) (v := v) hv.injOn univ_nonempty)
  rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at h
  rw [← h]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Lagrange.basis, Polynomial.eval_prod, nodeWeight, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp [Lagrange.basisDivisor]

/-- **Partial fractions**: `(Π_i (z - v_i))⁻¹ = Σ_i w_i (z - v_i)⁻¹` off the nodes. -/
theorem inv_prod_eq_sum [Nonempty ι] {v : ι → ℂ} (hv : Function.Injective v) {z : ℂ}
    (hz : ∀ i, z ≠ v i) :
    (∏ i, (z - v i))⁻¹ = ∑ i, nodeWeight v i * (z - v i)⁻¹ := by
  have hP : (∏ i, (z - v i)) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => sub_ne_zero.2 (hz i))
  have hterm : ∀ i, (z - v i)⁻¹ = (∏ j ∈ univ.erase i, (z - v j)) * (∏ i, (z - v i))⁻¹ := by
    intro i
    rw [← Finset.mul_prod_erase univ (fun j => z - v j) (Finset.mem_univ i)]
    have hi : z - v i ≠ 0 := sub_ne_zero.2 (hz i)
    have hE : (∏ j ∈ univ.erase i, (z - v j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun j _ => sub_ne_zero.2 (hz j))
    field_simp
  simp_rw [hterm, ← mul_assoc, ← Finset.sum_mul, sum_nodeWeight_mul_prod hv z, one_mul]

/-- **Hermite identity**: for nodes inside the disc, `Σ_i w_i f(v_i)` is the contour integral
`(2πi)⁻¹ ∮ f(z) / Π_i (z - v_i) dz`. -/
theorem sum_nodeWeight_mul_eq_circleIntegral [Nonempty ι] {v : ι → ℂ}
    (hv : Function.Injective v) {c : ℂ} {R : ℝ} (hvR : ∀ i, v i ∈ ball c R) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball c R)) :
    ∑ i, nodeWeight v i * f (v i) =
      (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(c, R), (∏ i, (z - v i))⁻¹ • f z := by
  have hR : 0 < R := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact lt_of_le_of_lt dist_nonneg (hvR i)
  have hne : ∀ z ∈ sphere c R, ∀ i, z ≠ v i := by
    intro z hz i h
    have h1 := hvR i; rw [← h, mem_ball] at h1; rw [mem_sphere] at hz; linarith
  have hcongr : Set.EqOn (fun z => (∏ i, (z - v i))⁻¹ • f z)
      (fun z => ∑ i, nodeWeight v i • ((z - v i)⁻¹ • f z)) (sphere c R) := by
    intro z hz
    simp only [smul_eq_mul]
    rw [inv_prod_eq_sum hv (hne z hz), Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hint : ∀ i, CircleIntegrable (fun z => nodeWeight v i • ((z - v i)⁻¹ • f z)) c R := by
    intro i
    refine ContinuousOn.circleIntegrable hR.le ?_
    simp only [smul_eq_mul]
    refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
    · exact (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => sub_ne_zero.2 (hne z hz i))
    · exact hf.continuousOn.mono (by rw [closure_ball c hR.ne']; exact sphere_subset_closedBall)
  rw [circleIntegral.integral_congr hR.le hcongr,
    circleIntegral.integral_fun_sum (fun i _ => hint i),
    Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [circleIntegral.integral_smul, smul_comm,
    hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (hvR i),
    smul_eq_mul]

end Hermite

/-! ## The interpolation bound -/

section Bound

theorem prod_erase_eq_update {α : Type*} [Fintype α] [DecidableEq α] (G : α → ℂ) (i : α) :
    ∏ j ∈ univ.erase i, G j = ∏ j, Function.update G i 1 j := by
  rw [← Finset.prod_erase_mul univ (Function.update G i 1) (Finset.mem_univ i),
    Function.update_self, mul_one]
  exact Finset.prod_congr rfl
    (fun j hj => (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _).symm)

/-- The interpolation constant `B = e² · max 1 (2u/c₂)`. -/
noncomputable def lagrangeB (u c₂ : ℝ) : ℝ := Real.exp 2 * max 1 (2 * u / c₂)

theorem one_le_lagrangeB (u c₂ : ℝ) : 1 ≤ lagrangeB u c₂ := by
  have h1 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have h2 : (1 : ℝ) ≤ max 1 (2 * u / c₂) := le_max_left _ _
  unfold lagrangeB; nlinarith

/-- The real weight estimate: `u^m 2^m / ((c₂/(m+1))^m m!) ≤ e^{m+1} K^{m+1}`. -/
theorem weight_arith {u c₂ : ℝ} (hu : 0 < u) (hc₂ : 0 < c₂) (m : ℕ) :
    u ^ m / ((c₂ / (m + 1)) ^ m * (m.factorial : ℝ) / 2 ^ m) ≤
      Real.exp (m + 1) * (max 1 (2 * u / c₂)) ^ (m + 1) := by
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have heq : u ^ m / ((c₂ / (m + 1)) ^ m * (m.factorial : ℝ) / 2 ^ m) =
      (2 * u / c₂) ^ m * (((m : ℝ) + 1) ^ m / m.factorial) := by
    rw [div_pow, div_pow, mul_pow]
    field_simp
  rw [heq]
  have hf : ((m : ℝ) + 1) ^ m / m.factorial ≤ Real.exp (m + 1) :=
    Real.pow_div_factorial_le_exp (x := (m : ℝ) + 1) (by positivity) m
  have hK : (2 * u / c₂) ^ m ≤ (max 1 (2 * u / c₂)) ^ (m + 1) := by
    calc (2 * u / c₂) ^ m ≤ (max 1 (2 * u / c₂)) ^ m :=
          pow_le_pow_left₀ (by positivity) (le_max_right _ _) m
      _ ≤ (max 1 (2 * u / c₂)) ^ (m + 1) :=
          pow_le_pow_right₀ (le_max_left _ _) (Nat.le_succ m)
  calc (2 * u / c₂) ^ m * (((m : ℝ) + 1) ^ m / m.factorial)
      ≤ (max 1 (2 * u / c₂)) ^ (m + 1) * Real.exp (m + 1) :=
        mul_le_mul hK hf (by positivity) (by positivity)
    _ = _ := mul_comm _ _

/-- **Qiu `sec:raw`, Lagrange interpolation with contour remainder** (piece 3c). If `f` is
holomorphic on `|z - c| ≤ 8u` and bounded there by `C`, and `|f| ≤ C e^{-M}` at the `ℓ ≥ 1`
nodes `c + t_k`, `|t_k| ≤ u`, with pairwise spacing `|t_i - t_j| ≥ c₂/ℓ`, then
`|f(c)| ≤ C (B^ℓ e^{-M} + 3^{-ℓ})`, `B = e² max 1 (2u/c₂)`. -/
theorem norm_le_lagrange_contour {c : ℂ} {u c₂ C M : ℝ} (hu : 0 < u) (hc₂ : 0 < c₂)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall c (8 * u)))
    (hC : ∀ z ∈ closedBall c (8 * u), ‖f z‖ ≤ C) {l : ℕ} (hl : 1 ≤ l) (t : Fin l → ℝ)
    (ht : ∀ k, |t k| ≤ u) (hsp : ∀ i j, i ≠ j → c₂ / l ≤ |t i - t j|)
    (hnode : ∀ k, ‖f (c + t k)‖ ≤ C * Real.exp (-M)) :
    ‖f c‖ ≤ C * (lagrangeB u c₂ ^ l * Real.exp (-M) + (1 / 3) ^ l) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC c (mem_closedBall_self (by positivity)))
  have hB1 := one_le_lagrangeB u c₂
  have hBl : 1 ≤ lagrangeB u c₂ ^ l := one_le_pow₀ hB1
  have hE0 : 0 ≤ Real.exp (-M) := (Real.exp_pos _).le
  have h3 : (0 : ℝ) ≤ (1 / 3) ^ l := by positivity
  have hδ : 0 < c₂ / l := div_pos hc₂ (by exact_mod_cast hl)
  have hinj : Function.Injective t := fun i j h => by
    by_contra hij; have := hsp i j hij; rw [h, sub_self, abs_zero] at this; linarith
  by_cases h0 : ∃ k, t k = 0
  · obtain ⟨k, hk⟩ := h0
    have := hnode k
    rw [hk, Complex.ofReal_zero, add_zero] at this
    calc ‖f c‖ ≤ C * Real.exp (-M) := this
      _ ≤ C * (lagrangeB u c₂ ^ l * Real.exp (-M) + (1 / 3) ^ l) := by
          apply mul_le_mul_of_nonneg_left _ hC0; nlinarith
  push Not at h0
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  -- the nodes, with the centre
  let v : Option (Fin (m + 1)) → ℂ := fun o => Option.elim o c (fun k => c + t k)
  have hv : Function.Injective v := by
    intro a b hab
    cases a with
    | none => cases b with
      | none => rfl
      | some j => exfalso; simp only [v, Option.elim] at hab
                  exact h0 j (by exact_mod_cast (by linear_combination -hab : (t j : ℂ) = 0))
    | some i => cases b with
      | none => exfalso; simp only [v, Option.elim] at hab
                exact h0 i (by exact_mod_cast (by linear_combination hab : (t i : ℂ) = 0))
      | some j =>
        simp only [v, Option.elim, add_right_inj, Complex.ofReal_inj] at hab
        rw [hinj hab]
  have hR : 0 < 8 * u := by positivity
  have hvR : ∀ o, v o ∈ ball c (8 * u) := by
    intro o; cases o with
    | none => exact mem_ball_self hR
    | some k =>
      simp only [v, Option.elim, mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs]
      linarith [ht k]
  have H := sum_nodeWeight_mul_eq_circleIntegral hv hvR (hf.diffContOnCl_ball subset_rfl)
  rw [Fintype.sum_option] at H
  set I0 := (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(c, 8 * u), (∏ i, (z - v i))⁻¹ • f z
  set ω0 : ℂ := ∏ k, (-(t k : ℂ))
  have hω0 : ω0 ≠ 0 := Finset.prod_ne_zero_iff.2 (fun k _ => by
    simpa using h0 k)
  have hw0 : nodeWeight v none = ω0⁻¹ := by
    rw [nodeWeight, prod_erase_eq_update, Fintype.prod_option, Function.update_self, one_mul]
    congr 1
    refine Finset.prod_congr rfl (fun k _ => ?_)
    rw [Function.update_of_ne (Option.some_ne_none k)]
    simp [v]
  have hwk : ∀ k, ω0 * nodeWeight v (some k) =
      -((∏ j ∈ univ.erase k, (-(t j : ℂ))) * (∏ j ∈ univ.erase k, ((t k : ℂ) - t j))⁻¹) := by
    intro k
    have hP : ∏ j ∈ univ.erase (some k), (v (some k) - v j) =
        (t k : ℂ) * ∏ j ∈ univ.erase k, ((t k : ℂ) - t j) := by
      rw [prod_erase_eq_update, Fintype.prod_option,
        Function.update_of_ne (Option.some_ne_none k).symm,
        prod_erase_eq_update]
      congr 1
      · simp [v]
      · refine Finset.prod_congr rfl (fun j _ => ?_)
        by_cases hjk : j = k
        · subst hjk; simp
        · rw [Function.update_of_ne (fun h => hjk (Option.some_injective _ h)),
            Function.update_of_ne hjk]
          simp [v]
    have htk : (t k : ℂ) ≠ 0 := by exact_mod_cast h0 k
    rw [nodeWeight, hP, show ω0 = ∏ k, (-(t k : ℂ)) from rfl,
      ← Finset.mul_prod_erase univ (fun j => -(t j : ℂ)) (Finset.mem_univ k)]
    have hE : (∏ j ∈ univ.erase k, ((t k : ℂ) - t j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun j hj => sub_ne_zero.2 (by
        exact_mod_cast fun h => (Finset.ne_of_mem_erase hj) (hinj h).symm))
    field_simp
  -- solve for f c
  have hfc : f c = ω0 * I0 - ∑ k, (ω0 * nodeWeight v (some k)) * f (c + t k) := by
    have H' : nodeWeight v none * f c = I0 - ∑ k, nodeWeight v (some k) * f (v (some k)) := by
      rw [← H]; simp only [v, Option.elim]; ring
    rw [hw0] at H'
    have : f c = ω0 * (I0 - ∑ k, nodeWeight v (some k) * f (v (some k))) := by
      rw [← H']; field_simp
    rw [this, mul_sub, Finset.mul_sum]
    simp only [v, Option.elim, mul_assoc]
  -- the contour term
  have hω0n : ‖ω0‖ ≤ u ^ (m + 1) := by
    rw [norm_prod]
    calc ∏ k, ‖-(t k : ℂ)‖ ≤ ∏ _k : Fin (m + 1), u :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => by
            rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact ht k)
      _ = u ^ (m + 1) := by simp
  have hI0 : ‖I0‖ ≤ 8 * u * (C / (8 * u * (7 * u) ^ (m + 1))) := by
    refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le (fun z hz => ?_)
    rw [mem_sphere, dist_eq_norm] at hz
    have hlow : 8 * u * (7 * u) ^ (m + 1) ≤ ‖∏ i, (z - v i)‖ := by
      rw [norm_prod, Fintype.prod_option]
      simp only [v, Option.elim]
      rw [hz]
      refine mul_le_mul_of_nonneg_left ?_ hR.le
      calc (7 * u) ^ (m + 1) = ∏ _k : Fin (m + 1), 7 * u := by simp
        _ ≤ ∏ k, ‖z - (c + t k)‖ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun k _ => by
            have h1 : ‖z - c‖ ≤ ‖z - (c + t k)‖ + ‖(t k : ℂ)‖ := by
              calc ‖z - c‖ = ‖(z - (c + t k)) + (t k : ℂ)‖ := by ring_nf
                _ ≤ _ := norm_add_le _ _
            rw [Complex.norm_real, Real.norm_eq_abs] at h1
            linarith [ht k])
    have hpos : 0 < 8 * u * (7 * u) ^ (m + 1) := by positivity
    rw [norm_smul, norm_inv, mul_comm, ← div_eq_mul_inv]
    exact div_le_div₀ hC0 (hC z (by rw [mem_closedBall, dist_eq_norm, hz])) hpos hlow
  -- the node terms
  have hwkn : ∀ k, ‖ω0 * nodeWeight v (some k)‖ ≤
      Real.exp (m + 1) * (max 1 (2 * u / c₂)) ^ (m + 1) := by
    intro k
    rw [hwk k, norm_neg, norm_mul, norm_inv, norm_prod, norm_prod]
    have hnum : ∏ j ∈ univ.erase k, ‖-(t j : ℂ)‖ ≤ u ^ m := by
      calc ∏ j ∈ univ.erase k, ‖-(t j : ℂ)‖ ≤ ∏ _j ∈ univ.erase k, u :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => by
              rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact ht j)
        _ = u ^ m := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
              Fintype.card_fin, Nat.add_sub_cancel]
    have hden := prod_abs_sub_ge hδ t hsp k
    simp only [Nat.add_sub_cancel] at hden
    have hden' : (c₂ / ((m + 1 : ℕ) : ℝ)) ^ m * (m.factorial : ℝ) / 2 ^ m ≤
        ∏ j ∈ univ.erase k, ‖(t k : ℂ) - t j‖ := by
      refine hden.trans_eq (Finset.prod_congr rfl (fun j _ => ?_))
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hdpos : 0 < (c₂ / ((m + 1 : ℕ) : ℝ)) ^ m * (m.factorial : ℝ) / 2 ^ m := by positivity
    calc (∏ j ∈ univ.erase k, ‖-(t j : ℂ)‖) * (∏ j ∈ univ.erase k, ‖(t k : ℂ) - t j‖)⁻¹
        ≤ u ^ m * ((c₂ / ((m + 1 : ℕ) : ℝ)) ^ m * (m.factorial : ℝ) / 2 ^ m)⁻¹ :=
          mul_le_mul hnum (inv_anti₀ hdpos hden') (by positivity) (by positivity)
      _ = u ^ m / ((c₂ / (m + 1)) ^ m * (m.factorial : ℝ) / 2 ^ m) := by
          push_cast; ring
      _ ≤ _ := weight_arith hu hc₂ m
  -- assemble
  set K := max 1 (2 * u / c₂)
  have hsum : ‖∑ k, (ω0 * nodeWeight v (some k)) * f (c + t k)‖ ≤
      (m + 1) * (Real.exp (m + 1) * K ^ (m + 1)) * (C * Real.exp (-M)) := by
    calc ‖∑ k, (ω0 * nodeWeight v (some k)) * f (c + t k)‖
        ≤ ∑ k, ‖ω0 * nodeWeight v (some k)‖ * ‖f (c + t k)‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun k _ => norm_mul _ _)))
      _ ≤ ∑ _k : Fin (m + 1), (Real.exp (m + 1) * K ^ (m + 1)) * (C * Real.exp (-M)) :=
          Finset.sum_le_sum (fun k _ => mul_le_mul (hwkn k) (hnode k) (norm_nonneg _)
            (by positivity))
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hm : ((m : ℝ) + 1) ≤ Real.exp (m + 1) := by
    have := Real.add_one_le_exp ((m : ℝ) + 1); linarith
  have hBpow : lagrangeB u c₂ ^ (m + 1) = Real.exp (m + 1) * Real.exp (m + 1) * K ^ (m + 1) := by
    have h2 : Real.exp 2 ^ (m + 1) = Real.exp (m + 1) * Real.exp (m + 1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
    simp only [lagrangeB, K]; rw [mul_pow, h2]
  have h7 : (1 / 7 : ℝ) ^ (m + 1) ≤ (1 / 3) ^ (m + 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hT1 : ‖ω0 * I0‖ ≤ C * (1 / 3) ^ (m + 1) := by
    rw [norm_mul]
    calc ‖ω0‖ * ‖I0‖ ≤ u ^ (m + 1) * (8 * u * (C / (8 * u * (7 * u) ^ (m + 1)))) :=
          mul_le_mul hω0n hI0 (norm_nonneg _) (by positivity)
      _ = C * (1 / 7) ^ (m + 1) := by rw [mul_pow, one_div_pow]; field_simp
      _ ≤ C * (1 / 3) ^ (m + 1) := mul_le_mul_of_nonneg_left h7 hC0
  have hT2 : (m + 1) * (Real.exp (m + 1) * K ^ (m + 1)) * (C * Real.exp (-M)) ≤
      C * (lagrangeB u c₂ ^ (m + 1) * Real.exp (-M)) := by
    rw [hBpow]
    have hK0 : 0 ≤ K ^ (m + 1) := by positivity
    have hX : 0 ≤ Real.exp (m + 1) * K ^ (m + 1) * (C * Real.exp (-M)) := by positivity
    nlinarith
  rw [hfc]
  calc ‖ω0 * I0 - ∑ k, (ω0 * nodeWeight v (some k)) * f (c + t k)‖
      ≤ ‖ω0 * I0‖ + ‖∑ k, (ω0 * nodeWeight v (some k)) * f (c + t k)‖ := norm_sub_le _ _
    _ ≤ C * (1 / 3) ^ (m + 1) + C * (lagrangeB u c₂ ^ (m + 1) * Real.exp (-M)) :=
        add_le_add hT1 (hsum.trans hT2)
    _ = _ := by ring

/-- The decay rate `θ = min (1/2) (γ log 3)`. -/
noncomputable def lagrangeθ (γ : ℝ) : ℝ := min (1 / 2) (γ * Real.log 3)

theorem lagrangeθ_pos {γ : ℝ} (hγ : 0 < γ) : 0 < lagrangeθ γ :=
  lt_min (by norm_num) (mul_pos hγ (Real.log_pos (by norm_num)))

/-- **Qiu `sec:raw`, interpolation corollary** (piece 3c): with `ℓ = max 1 ⌊γ M⌋₊` nodes,
`0 ≤ M`, `0 < γ` and `γ log B ≤ 1/2`, `|f(c)| ≤ C (B + 3) e^{-θ M}`, `θ = min (1/2) (γ log 3)`. -/
theorem norm_le_exp_neg {c : ℂ} {u c₂ C M γ : ℝ} (hu : 0 < u) (hc₂ : 0 < c₂) (hM : 0 ≤ M)
    (hγ : 0 < γ) (hγB : γ * Real.log (lagrangeB u c₂) ≤ 1 / 2)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall c (8 * u)))
    (hC : ∀ z ∈ closedBall c (8 * u), ‖f z‖ ≤ C) {l : ℕ} (hl : l = max 1 ⌊γ * M⌋₊)
    (t : Fin l → ℝ) (ht : ∀ k, |t k| ≤ u) (hsp : ∀ i j, i ≠ j → c₂ / l ≤ |t i - t j|)
    (hnode : ∀ k, ‖f (c + t k)‖ ≤ C * Real.exp (-M)) :
    ‖f c‖ ≤ C * (lagrangeB u c₂ + 3) * Real.exp (-(lagrangeθ γ * M)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC c (mem_closedBall_self (by positivity)))
  have hl1 : 1 ≤ l := hl ▸ le_max_left _ _
  have hmain := norm_le_lagrange_contour hu hc₂ hf hC hl1 t ht hsp hnode
  set B := lagrangeB u c₂
  have hB1 : 1 ≤ B := one_le_lagrangeB u c₂
  have hB0 : 0 < B := by linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hγM : 0 ≤ γ * M := mul_nonneg hγ.le hM
  have hlup : (l : ℝ) ≤ 1 + γ * M := by
    rw [hl]; push_cast
    rcases le_total 1 ⌊γ * M⌋₊ with h | h
    · rw [max_eq_right (by exact_mod_cast h)]; linarith [Nat.floor_le hγM]
    · rw [max_eq_left (by exact_mod_cast h)]; linarith
  have hllow : γ * M - 1 ≤ (l : ℝ) := by
    have h1 := Nat.lt_floor_add_one (γ * M)
    have h2 : (⌊γ * M⌋₊ : ℝ) ≤ l := by rw [hl]; exact_mod_cast le_max_right _ _
    linarith
  have hθ1 : lagrangeθ γ ≤ 1 / 2 := min_le_left _ _
  have hθ2 : lagrangeθ γ ≤ γ * Real.log 3 := min_le_right _ _
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hBl : B ^ l * Real.exp (-M) ≤ B * Real.exp (-(lagrangeθ γ * M)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB0, ← Real.exp_add]
    calc Real.exp (Real.log B * l + -M) ≤ Real.exp (Real.log B + -(lagrangeθ γ * M)) := by
          apply Real.exp_le_exp.2
          have : Real.log B * l ≤ Real.log B * (1 + γ * M) := mul_le_mul_of_nonneg_left hlup hlogB
          have : Real.log B * (γ * M) ≤ M / 2 := by nlinarith
          nlinarith
      _ = B * Real.exp (-(lagrangeθ γ * M)) := by rw [Real.exp_add, Real.exp_log hB0]
  have h3l : (1 / 3 : ℝ) ^ l ≤ 3 * Real.exp (-(lagrangeθ γ * M)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]
    calc Real.exp (-Real.log 3 * l) ≤ Real.exp (Real.log 3 + -(lagrangeθ γ * M)) := by
          apply Real.exp_le_exp.2
          have : Real.log 3 * (γ * M - 1) ≤ Real.log 3 * l :=
            mul_le_mul_of_nonneg_left hllow hlog3.le
          have : lagrangeθ γ * M ≤ γ * Real.log 3 * M := mul_le_mul_of_nonneg_right hθ2 hM
          nlinarith
      _ = 3 * Real.exp (-(lagrangeθ γ * M)) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
  calc ‖f c‖ ≤ C * (B ^ l * Real.exp (-M) + (1 / 3) ^ l) := hmain
    _ ≤ C * (B * Real.exp (-(lagrangeθ γ * M)) + 3 * Real.exp (-(lagrangeθ γ * M))) :=
        mul_le_mul_of_nonneg_left (add_le_add hBl h3l) hC0
    _ = C * (B + 3) * Real.exp (-(lagrangeθ γ * M)) := by ring

end Bound

end StatMech.Ising.Scaling.LagrangeContour
