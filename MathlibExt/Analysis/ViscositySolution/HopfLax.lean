/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ViscositySolution.Comparison
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The Hopf–Lax formula for Hamilton–Jacobi equations

Proves that for a convex superlinear Hamiltonian `H : (E →L[ℝ] ℝ) → ℝ` on the dual of a
finite-dimensional real inner product space `E` and a bounded Lipschitz initial datum `g : E → ℝ`,
the Hopf–Lax formula
`u(x, t) = ⨅ y : E, (t * L (t⁻¹ • (x - y)) + g y)`
(where `L(v) = ⨆ p : E →L[ℝ] ℝ, (p v - H p)` is the Legendre transform of `H`) is a viscosity
solution of the Cauchy problem `u_t + H(D_x u) = 0` on `E × (0, ∞)` and satisfies
`u(x', t) → g(x)` as `(x', t) → (x, 0)` with `t > 0`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, Chapter 10 (§10.3.4).
* J. Calder, *Lecture notes on viscosity solutions*, version of 30 July 2024, §6.2.
-/

@[expose] public section

namespace MathlibExt.Analysis.ViscositySolutionWanted

open Filter Topology Set Metric MathlibExt.Analysis.ViscositySolution

section HopfLaxHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Legendre transform `L(v) = ⨆ p, (p v - H p)`. -/
private noncomputable def legendre (H : (E →L[ℝ] ℝ) → ℝ) (v : E) : ℝ :=
  ⨆ p : E →L[ℝ] ℝ, (p v - H p)

/-- Hopf–Lax function `u(x, t) = ⨅ y, (t * L (t⁻¹ • (x - y)) + g y)`. -/
private noncomputable def hopfLax (H : (E →L[ℝ] ℝ) → ℝ) (g : E → ℝ) (q : E × ℝ) : ℝ :=
  ⨅ y : E, (q.2 * legendre H (q.2⁻¹ • (q.1 - y)) + g y)

omit [FiniteDimensional ℝ E] in
/-- Superlinearity of `H` implies that for every slope `A : ℝ`, `A * ‖p‖ ≤ H p` outside some ball
of radius `R ≥ 1`. -/
private lemma exists_radius_mul_norm_le (H : (E →L[ℝ] ℝ) → ℝ)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop) (A : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ p : E →L[ℝ] ℝ, R < ‖p‖ → A * ‖p‖ ≤ H p := by
  have hev : {p : E →L[ℝ] ℝ | A ≤ H p / ‖p‖} ∈ cocompact (E →L[ℝ] ℝ) :=
    hsuper.eventually (eventually_ge_atTop A)
  obtain ⟨R₀, hR₀⟩ := closedBall_compl_subset_of_mem_cocompact hev (0 : E →L[ℝ] ℝ)
  refine ⟨max 1 R₀, le_max_left _ _, fun p hp => ?_⟩
  have hp_compl : p ∈ (closedBall (0 : E →L[ℝ] ℝ) R₀)ᶜ := by
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    exact lt_of_le_of_lt (le_max_right (1 : ℝ) R₀) hp
  have hdiv : A ≤ H p / ‖p‖ := hR₀ hp_compl
  have hnorm_pos : 0 < ‖p‖ := by linarith [le_max_left (1 : ℝ) R₀]
  exact (le_div_iff₀ hnorm_pos).1 hdiv

/-- For each `v : E`, `p ↦ p v - H p` is bounded above. -/
private lemma bddAbove_legendre_range (H : (E →L[ℝ] ℝ) → ℝ) (hH_cont : Continuous H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop) (v : E) :
    BddAbove (range fun p : E →L[ℝ] ℝ => p v - H p) := by
  obtain ⟨R, hR1, hR⟩ := exists_radius_mul_norm_le H hsuper (‖v‖ + 1)
  have hR_nn : 0 ≤ R := by linarith
  have hcont_f : Continuous fun p : E →L[ℝ] ℝ => p v - H p :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous).sub hH_cont
  obtain ⟨p_max, _, hp_max⟩ := (isCompact_closedBall (0 : E →L[ℝ] ℝ) R).exists_isMaxOn
    (nonempty_closedBall.2 hR_nn) hcont_f.continuousOn
  refine ⟨max 0 (p_max v - H p_max), ?_⟩
  rintro _ ⟨p, rfl⟩
  by_cases hp : ‖p‖ ≤ R
  · have hmem : p ∈ closedBall (0 : E →L[ℝ] ℝ) R := by rwa [mem_closedBall, dist_zero_right]
    have hle : p v - H p ≤ p_max v - H p_max := hp_max hmem
    exact hle.trans (le_max_right _ _)
  · push Not at hp
    have h1 : (‖v‖ + 1) * ‖p‖ ≤ H p := hR p hp
    have h2 : p v ≤ ‖p‖ * ‖v‖ := (le_abs_self _).trans (by
      simpa [Real.norm_eq_abs] using p.le_opNorm v)
    have h3 : p v - H p ≤ 0 := by nlinarith [norm_nonneg p]
    exact h3.trans (le_max_left _ _)

/-- Basic properties of the Legendre transform `L(v) = ⨆ p, (p v - H p)`: Fenchel inequality,
convexity, continuity, and linear lower bounds of arbitrarily large slope. -/
private lemma legendre_properties (H : (E →L[ℝ] ℝ) → ℝ) (hconv : ConvexOn ℝ univ H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop) :
    Continuous H ∧
    (∀ v p, p v - H p ≤ legendre H v) ∧
    ConvexOn ℝ univ (legendre H) ∧
    Continuous (legendre H) ∧
    (∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, ∀ v : E, M * ‖v‖ - C ≤ legendre H v) := by
  have hH_cont : Continuous H :=
    continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
  have hbdd : ∀ v : E, BddAbove (range fun p : E →L[ℝ] ℝ => p v - H p) :=
    bddAbove_legendre_range H hH_cont hsuper
  have hfenchel : ∀ v p, p v - H p ≤ legendre H v := fun v p => le_ciSup (hbdd v) p
  have hL_conv : ConvexOn ℝ univ (legendre H) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    refine ciSup_le fun p => ?_
    have h1 : p (a • x + b • y) - H p = a * (p x - H p) + b * (p y - H p) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hH_split : H p = (a + b) * H p := by rw [hab, one_mul]
      linarith
    rw [h1]
    exact add_le_add (mul_le_mul_of_nonneg_left (hfenchel x p) ha)
      (mul_le_mul_of_nonneg_left (hfenchel y p) hb)
  have hL_cont : Continuous (legendre H) :=
    continuousOn_univ.1 (hL_conv.continuousOn isOpen_univ)
  have hL_super : ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, ∀ v : E, M * ‖v‖ - C ≤ legendre H v := by
    intro M hM
    obtain ⟨p_max, _, hp_max⟩ := (isCompact_closedBall (0 : E →L[ℝ] ℝ) M).exists_isMaxOn
      (nonempty_closedBall.2 hM) hH_cont.continuousOn
    refine ⟨H p_max, fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv
      have h0_mem : (0 : E →L[ℝ] ℝ) ∈ closedBall 0 M := by simp [mem_closedBall, hM]
      have hH0 : H 0 ≤ H p_max := hp_max h0_mem
      have h0 : (0 : E →L[ℝ] ℝ) 0 - H 0 ≤ legendre H 0 := hfenchel 0 0
      simp only [norm_zero, mul_zero, zero_sub, zero_apply] at h0 ⊢
      linarith
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      let p : E →L[ℝ] ℝ := (M / ‖v‖) • (InnerProductSpace.toDual ℝ E v)
      have hp_norm : ‖p‖ ≤ M := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hM hv_pos.le),
          LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hv_pos.ne']
      have hp_mem : p ∈ closedBall (0 : E →L[ℝ] ℝ) M := by
        rwa [mem_closedBall, dist_zero_right]
      have hp_val : p v = M * ‖v‖ := by
        simp only [p, smul_apply, smul_eq_mul,
          InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
        field_simp [hv_pos.ne']
      have hHp : H p ≤ H p_max := hp_max hp_mem
      linarith [hfenchel v p]
  exact ⟨hH_cont, hfenchel, hL_conv, hL_cont, hL_super⟩

/-- Every continuous linear functional on `E →L[ℝ] ℝ` is evaluation at a vector `v : E`. -/
private lemma exists_eval_eq (φ : (E →L[ℝ] ℝ) →L[ℝ] ℝ) :
    ∃ v : E, ∀ p : E →L[ℝ] ℝ, φ p = p v := by
  let ψ : E →L[ℝ] ℝ := φ.comp (InnerProductSpace.toDual ℝ E).toContinuousLinearMap
  refine ⟨(InnerProductSpace.toDual ℝ E).symm ψ, fun p => ?_⟩
  let w : E := (InnerProductSpace.toDual ℝ E).symm p
  have hp : p = InnerProductSpace.toDual ℝ E w :=
    ((InnerProductSpace.toDual ℝ E).apply_symm_apply p).symm
  rw [hp, InnerProductSpace.toDual_apply_apply, real_inner_comm,
    InnerProductSpace.toDual_symm_apply]
  rfl

/-- **Fenchel–Moreau biconjugation** for finite-valued convex superlinear `H`:
`H p = ⨆ v : E, (p v - L v)`. -/
private lemma fenchel_moreau (H : (E →L[ℝ] ℝ) → ℝ) (hconv : ConvexOn ℝ univ H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop)
    (p₀ : E →L[ℝ] ℝ) : H p₀ = ⨆ v : E, (p₀ v - legendre H v) := by
  obtain ⟨hH_cont, hfenchel, _, _, hL_super⟩ := legendre_properties H hconv hsuper
  have hbdd_v : BddAbove (range fun v : E => p₀ v - legendre H v) := by
    obtain ⟨C, hC⟩ := hL_super ‖p₀‖ (norm_nonneg p₀)
    refine ⟨C, ?_⟩
    rintro _ ⟨v, rfl⟩
    have h1 : p₀ v ≤ ‖p₀‖ * ‖v‖ := (le_abs_self _).trans (by
      simpa [Real.norm_eq_abs] using p₀.le_opNorm v)
    linarith [hC v]
  apply le_antisymm
  · refine le_of_forall_lt fun α hα => ?_
    let epi : Set ((E →L[ℝ] ℝ) × ℝ) := {q | H q.1 ≤ q.2}
    have hepi_conv : Convex ℝ epi := by
      rintro ⟨p₁, r₁⟩ h1 ⟨p₂, r₂⟩ h2 a b ha hb hab
      change H (a • p₁ + b • p₂) ≤ a * r₁ + b * r₂
      have hcv := hconv.2 (mem_univ p₁) (mem_univ p₂) ha hb hab
      have hle1 : a * H p₁ ≤ a * r₁ := mul_le_mul_of_nonneg_left h1 ha
      have hle2 : b * H p₂ ≤ b * r₂ := mul_le_mul_of_nonneg_left h2 hb
      simp only [smul_eq_mul] at hcv
      linarith
    have hepi_closed : IsClosed epi :=
      isClosed_le (hH_cont.comp continuous_fst) continuous_snd
    have hnot_mem : (p₀, α) ∉ epi := by
      change ¬ H p₀ ≤ α
      linarith
    obtain ⟨f, u, hfx, hfepi⟩ := geometric_hahn_banach_point_closed hepi_conv hepi_closed hnot_mem
    let φ : (E →L[ℝ] ℝ) →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ (E →L[ℝ] ℝ) ℝ)
    let c : ℝ := f (0, 1)
    have hf_split : ∀ p r, f (p, r) = φ p + c * r := fun p r => by
      have hdecomp : (p, r) =
          ContinuousLinearMap.inl ℝ (E →L[ℝ] ℝ) ℝ p + r • ((0, 1) : (E →L[ℝ] ℝ) × ℝ) := by
        ext <;> simp
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, smul_eq_mul, mul_comm]
      rfl
    have hc_pos : 0 < c := by
      by_contra hc_le
      push Not at hc_le
      rcases lt_or_eq_of_le hc_le with hc_neg | hc_zero
      · let t : ℝ := max 0 ((u - φ p₀) / c - H p₀ + 1)
        have ht_nn : 0 ≤ t := le_max_left _ _
        have hmem : (p₀, H p₀ + t) ∈ epi := by change H p₀ ≤ H p₀ + t; linarith
        have hgt := hfepi _ hmem
        rw [hf_split] at hgt
        have ht_ge : (u - φ p₀) / c - H p₀ + 1 ≤ t := le_max_right _ _
        have hmul : c * (H p₀ + t) ≤ c * ((u - φ p₀) / c + 1) :=
          mul_le_mul_of_nonpos_left (by linarith) hc_neg.le
        have hsimp : c * ((u - φ p₀) / c + 1) = (u - φ p₀) + c := by
          field_simp [hc_neg.ne]
        linarith
      · have hmem : (p₀, H p₀) ∈ epi := by change H p₀ ≤ H p₀; exact le_rfl
        have hgt := hfepi _ hmem
        rw [hf_split, hc_zero, zero_mul, add_zero] at hgt
        rw [hf_split, hc_zero, zero_mul, add_zero] at hfx
        linarith
    obtain ⟨v, hv⟩ := exists_eval_eq (-(c⁻¹) • φ)
    have hL_le : legendre H v ≤ -(u / c) := by
      refine ciSup_le fun p => ?_
      have hmem : (p, H p) ∈ epi := by change H p ≤ H p; exact le_rfl
      have hgt := hfepi _ hmem
      rw [hf_split] at hgt
      have hpv : p v = -(c⁻¹) * φ p := by
        have h1 := (hv p).symm
        simpa [smul_apply, neg_apply, smul_eq_mul] using h1
      rw [hpv]
      have hdiv := (div_lt_div_iff_of_pos_right hc_pos).2 hgt
      rw [add_div, mul_div_cancel_left₀ _ hc_pos.ne'] at hdiv
      have h1 : -(c⁻¹) * φ p = -(φ p / c) := by ring
      rw [h1]
      linarith
    have hα_lt : α < p₀ v - legendre H v := by
      rw [hf_split] at hfx
      have hpv : p₀ v = -(c⁻¹) * φ p₀ := by
        have h1 := (hv p₀).symm
        simpa [smul_apply, neg_apply, smul_eq_mul] using h1
      have hdiv := (div_lt_div_iff_of_pos_right hc_pos).2 hfx
      rw [add_div, mul_div_cancel_left₀ _ hc_pos.ne'] at hdiv
      have h1 : -(c⁻¹) * φ p₀ = -(φ p₀ / c) := by ring
      rw [hpv, h1]
      linarith
    exact lt_of_lt_of_le hα_lt (le_ciSup hbdd_v v)
  · refine ciSup_le fun v => ?_
    linarith [hfenchel v p₀]

/-- Existence and uniform linear-in-`t` localization of minimizers in the Hopf–Lax infimum. -/
private lemma hopfLax_minimizer_localization (H : (E →L[ℝ] ℝ) → ℝ) (hconv : ConvexOn ℝ univ H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop)
    (g : E → ℝ) {K_g : NNReal} (hgLip : LipschitzWith K_g g) :
    ∃ R₀ : ℝ, 0 < R₀ ∧
      (∀ x : E, ∀ t : ℝ, 0 < t →
        BddBelow (range fun y : E => t * legendre H (t⁻¹ • (x - y)) + g y)) ∧
      (∀ x : E, ∀ t : ℝ, 0 < t → ∃ y : E, ‖x - y‖ ≤ R₀ * t ∧
        hopfLax H g (x, t) = t * legendre H (t⁻¹ • (x - y)) + g y) := by
  obtain ⟨_, _, _, hL_cont, hL_super⟩ := legendre_properties H hconv hsuper
  obtain ⟨C_M, hC_M⟩ := hL_super ((K_g : ℝ) + 1) (by positivity)
  let R₀ : ℝ := max 1 (legendre H 0 + C_M + 1)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmain : ∀ (x : E) (t : ℝ), 0 < t →
      ∃ y_min : E, ‖x - y_min‖ ≤ R₀ * t ∧
        ∀ y : E, t * legendre H (t⁻¹ • (x - y_min)) + g y_min ≤
          t * legendre H (t⁻¹ • (x - y)) + g y := by
    intro x t ht
    let Φ : E → ℝ := fun y => t * legendre H (t⁻¹ • (x - y)) + g y
    have hΦ_cont : Continuous Φ :=
      (continuous_const.mul (hL_cont.comp
        (continuous_const.smul (continuous_const.sub continuous_id)))).add hgLip.continuous
    have hrad_nn : 0 ≤ R₀ * t := mul_nonneg hR₀_pos.le ht.le
    obtain ⟨y_min, hy_min_mem, hy_min⟩ := (isCompact_closedBall x (R₀ * t)).exists_isMinOn
      (nonempty_closedBall.2 hrad_nn) hΦ_cont.continuousOn
    have hy_min_dist : ‖x - y_min‖ ≤ R₀ * t := by
      rw [mem_closedBall, dist_comm, dist_eq_norm] at hy_min_mem
      exact hy_min_mem
    refine ⟨y_min, hy_min_dist, fun y => ?_⟩
    by_cases hy : y ∈ closedBall x (R₀ * t)
    · exact hy_min hy
    · have hgt : R₀ * t < ‖x - y‖ := by
        rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hy
        exact hy
      have hgx : g x - (K_g : ℝ) * ‖x - y‖ ≤ g y := by
        have h1 := hgLip.dist_le_mul x y
        rw [Real.dist_eq, dist_eq_norm] at h1
        linarith [(abs_le.1 h1).2]
      have hLv : ((K_g : ℝ) + 1) * (t⁻¹ * ‖x - y‖) - C_M ≤ legendre H (t⁻¹ • (x - y)) := by
        have h1 := hC_M (t⁻¹ • (x - y))
        rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht)] at h1
      have hmul : t * (((K_g : ℝ) + 1) * (t⁻¹ * ‖x - y‖) - C_M) ≤
          t * legendre H (t⁻¹ • (x - y)) :=
        mul_le_mul_of_nonneg_left hLv ht.le
      have hsimp : t * (((K_g : ℝ) + 1) * (t⁻¹ * ‖x - y‖) - C_M) =
          ((K_g : ℝ) + 1) * ‖x - y‖ - t * C_M := by
        field_simp [ht.ne']
      rw [hsimp] at hmul
      have hΦx : Φ y_min ≤ t * legendre H 0 + g x := by
        have h1 : Φ y_min ≤ Φ x := hy_min (mem_closedBall_self hrad_nn)
        simpa [Φ] using h1
      have hR₀_ge : (legendre H 0 + C_M + 1) * t ≤ R₀ * t :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le
      change Φ y_min ≤ t * legendre H (t⁻¹ • (x - y)) + g y
      linarith
  refine ⟨R₀, hR₀_pos, fun x t ht => ?_, fun x t ht => ?_⟩
  · obtain ⟨y_min, _, hmin⟩ := hmain x t ht
    exact ⟨t * legendre H (t⁻¹ • (x - y_min)) + g y_min, by rintro _ ⟨y, rfl⟩; exact hmin y⟩
  · obtain ⟨y_min, hdist, hmin⟩ := hmain x t ht
    refine ⟨y_min, hdist, le_antisymm ?_ (le_ciInf hmin)⟩
    exact ciInf_le ⟨t * legendre H (t⁻¹ • (x - y_min)) + g y_min,
      by rintro _ ⟨y, rfl⟩; exact hmin y⟩ y_min

/-- Continuity of the Hopf–Lax function on `E × (0, ∞)` and convergence to `g` as `t → 0⁺`. -/
private lemma hopfLax_continuous_and_initial (H : (E →L[ℝ] ℝ) → ℝ) (hconv : ConvexOn ℝ univ H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop)
    (g : E → ℝ) {K_g : NNReal} (hgLip : LipschitzWith K_g g) :
    ContinuousOn (hopfLax H g) (univ ×ˢ Ioi 0) ∧
      ∀ x : E, Tendsto (hopfLax H g) (𝓝[univ ×ˢ Ioi 0] (x, 0)) (𝓝 (g x)) := by
  obtain ⟨_, hfenchel, _, hL_cont, _⟩ := legendre_properties H hconv hsuper
  obtain ⟨R₀, hR₀_pos, hbdd, hmin⟩ := hopfLax_minimizer_localization H hconv hsuper g hgLip
  constructor
  · intro q₀ hq₀
    rcases q₀ with ⟨x₀, t₀⟩
    have ht₀ : 0 < t₀ := hq₀.2
    refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    let Q : Set (E × ℝ) := closedBall x₀ 1 ×ˢ Icc (t₀ / 2) (2 * t₀)
    let K : Set E := closedBall x₀ (1 + R₀ * (2 * t₀))
    have hQ_comp : IsCompact Q := (isCompact_closedBall x₀ 1).prod isCompact_Icc
    have hK_comp : IsCompact K := isCompact_closedBall x₀ (1 + R₀ * (2 * t₀))
    let F : (E × ℝ) × E → ℝ := fun p => p.1.2 * legendre H (p.1.2⁻¹ • (p.1.1 - p.2)) + g p.2
    have hF_cont : ContinuousOn F (Q ×ˢ K) := by
      intro p hp
      have hp_t : p.1.2 ≠ 0 := by linarith [hp.1.2.1]
      have h1 : ContinuousAt (fun z : (E × ℝ) × E => z.1.2) p :=
        continuousAt_snd.comp continuousAt_fst
      have h2 : ContinuousAt (fun z : (E × ℝ) × E => z.1.2⁻¹ • (z.1.1 - z.2)) p :=
        (h1.inv₀ hp_t).smul ((continuousAt_fst.comp continuousAt_fst).sub continuousAt_snd)
      have h3 : ContinuousAt (fun z : (E × ℝ) × E => legendre H (z.1.2⁻¹ • (z.1.1 - z.2))) p :=
        hL_cont.continuousAt.comp h2
      have h4 : ContinuousAt (fun z : (E × ℝ) × E => g z.2) p :=
        hgLip.continuous.continuousAt.comp continuousAt_snd
      exact ((h1.mul h3).add h4).continuousWithinAt
    have hF_unif : UniformContinuousOn F (Q ×ˢ K) :=
      (hQ_comp.prod hK_comp).uniformContinuousOn_of_continuous hF_cont
    rw [Metric.uniformContinuousOn_iff] at hF_unif
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hF_unif (ε / 2) (half_pos hε)
    let δ : ℝ := min (min 1 (t₀ / 2)) δ₁
    have hδ_pos : 0 < δ := lt_min (lt_min zero_lt_one (half_pos ht₀)) hδ₁_pos
    refine ⟨δ, hδ_pos, fun q hq => ?_⟩
    have hq_dist1 : dist q.1 x₀ < δ := lt_of_le_of_lt (le_max_left _ _) hq
    have hq_dist2 : dist q.2 t₀ < δ := lt_of_le_of_lt (le_max_right _ _) hq
    have hq_Q : q ∈ Q := by
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_closedBall]
        exact hq_dist1.le.trans ((min_le_left _ _).trans (min_le_left _ _))
      · rw [Real.dist_eq] at hq_dist2
        have hle := hq_dist2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
        linarith [(abs_le.1 hle).1]
      · rw [Real.dist_eq] at hq_dist2
        have hle := hq_dist2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
        linarith [(abs_le.1 hle).2]
    have hq₀_Q : (x₀, t₀) ∈ Q := ⟨mem_closedBall_self zero_le_one, by linarith, by linarith⟩
    have hqt_pos : 0 < q.2 := by linarith [hq_Q.2.1]
    obtain ⟨y₀, hy₀_dist, hy₀_eq⟩ := hmin x₀ t₀ ht₀
    obtain ⟨y, hy_dist, hy_eq⟩ := hmin q.1 q.2 hqt_pos
    have hy₀_K : y₀ ∈ K := by
      rw [mem_closedBall, dist_comm, dist_eq_norm]
      have : R₀ * t₀ ≤ 1 + R₀ * (2 * t₀) := by nlinarith
      exact hy₀_dist.trans this
    have hy_K : y ∈ K := by
      rw [mem_closedBall, dist_comm, dist_eq_norm]
      have h1 : ‖x₀ - y‖ ≤ ‖x₀ - q.1‖ + ‖q.1 - y‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x₀ - q.1) (q.1 - y)
      have h2 : ‖x₀ - q.1‖ ≤ 1 := by
        rw [← dist_eq_norm, dist_comm]
        exact hq_Q.1
      have h3 : R₀ * q.2 ≤ R₀ * (2 * t₀) := mul_le_mul_of_nonneg_left hq_Q.2.2 hR₀_pos.le
      linarith
    have hq_lt_δ₁ : dist q (x₀, t₀) < δ₁ := lt_of_lt_of_le hq (min_le_right _ _)
    have hdiff_y₀ : |F (q, y₀) - F ((x₀, t₀), y₀)| < ε / 2 := by
      have hdist_p : dist (q, y₀) ((x₀, t₀), y₀) < δ₁ := by
        simpa [Prod.dist_eq, hδ₁_pos] using hq_lt_δ₁
      have h1 := hδ₁ (q, y₀) ⟨hq_Q, hy₀_K⟩ ((x₀, t₀), y₀) ⟨hq₀_Q, hy₀_K⟩ hdist_p
      rwa [Real.dist_eq] at h1
    have hdiff_y : |F (q, y) - F ((x₀, t₀), y)| < ε / 2 := by
      have hdist_p : dist (q, y) ((x₀, t₀), y) < δ₁ := by
        simpa [Prod.dist_eq, hδ₁_pos] using hq_lt_δ₁
      have h1 := hδ₁ (q, y) ⟨hq_Q, hy_K⟩ ((x₀, t₀), y) ⟨hq₀_Q, hy_K⟩ hdist_p
      rwa [Real.dist_eq] at h1
    have huq_le : hopfLax H g q ≤ F (q, y₀) := ciInf_le (hbdd q.1 q.2 hqt_pos) y₀
    have huq₀_le : hopfLax H g (x₀, t₀) ≤ F ((x₀, t₀), y) := ciInf_le (hbdd x₀ t₀ ht₀) y
    have hup : hopfLax H g q - hopfLax H g (x₀, t₀) ≤ ε / 2 := by
      rw [hy₀_eq]
      change hopfLax H g q - F ((x₀, t₀), y₀) ≤ ε / 2
      linarith [(abs_lt.1 hdiff_y₀).2]
    have hlo : -(ε / 2) ≤ hopfLax H g q - hopfLax H g (x₀, t₀) := by
      rw [show hopfLax H g q = hopfLax H g (q.1, q.2) from rfl, hy_eq]
      change -(ε / 2) ≤ F (q, y) - hopfLax H g (x₀, t₀)
      linarith [(abs_lt.1 hdiff_y).1]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · intro x
    let C_init : ℝ := |legendre H 0| + |H 0| + (K_g : ℝ) * R₀
    have hbound : ∀ q ∈ (univ ×ˢ Ioi (0 : ℝ) : Set (E × ℝ)),
        ‖hopfLax H g q - g x‖ ≤ C_init * q.2 + (K_g : ℝ) * ‖q.1 - x‖ := by
      rintro ⟨x', t⟩ hqt
      have ht : 0 < t := hqt.2
      have hupper : hopfLax H g (x', t) - g x ≤ |legendre H 0| * t + (K_g : ℝ) * ‖x' - x‖ := by
        have h1 : hopfLax H g (x', t) ≤ t * legendre H 0 + g x' := by
          have hci := ciInf_le (hbdd x' t ht) x'
          simpa [hopfLax] using hci
        have h2 : g x' - g x ≤ (K_g : ℝ) * ‖x' - x‖ := by
          have h1 := hgLip.dist_le_mul x' x
          rw [Real.dist_eq, dist_eq_norm] at h1
          exact (le_abs_self _).trans h1
        have h3 : t * legendre H 0 ≤ |legendre H 0| * t := by
          nlinarith [le_abs_self (legendre H 0)]
        linarith
      have hlower : -(|H 0| * t + (K_g : ℝ) * (‖x' - x‖ + R₀ * t)) ≤
          hopfLax H g (x', t) - g x := by
        obtain ⟨y, hy_dist, hy_eq⟩ := hmin x' t ht
        have hL_ge : -H 0 ≤ legendre H (t⁻¹ • (x' - y)) := by
          have h1 := hfenchel (t⁻¹ • (x' - y)) 0
          simpa only [zero_apply, zero_sub] using h1
        have hg_ge : g x - (K_g : ℝ) * ‖x' - x‖ - (K_g : ℝ) * (R₀ * t) ≤ g y := by
          have h1 := hgLip.dist_le_mul y x
          rw [Real.dist_eq, dist_eq_norm] at h1
          have h2 : ‖y - x‖ ≤ ‖y - x'‖ + ‖x' - x‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (y - x') (x' - x)
          have h3 : ‖y - x'‖ = ‖x' - y‖ := norm_sub_rev y x'
          have h4 : (K_g : ℝ) * ‖y - x‖ ≤ (K_g : ℝ) * (‖x' - x‖ + R₀ * t) :=
            mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg K_g)
          linarith [(abs_le.1 h1).1]
        have hH_le : -|H 0| * t ≤ t * (-H 0) := by
          nlinarith [le_abs_self (H 0)]
        have htmul : t * (-H 0) ≤ t * legendre H (t⁻¹ • (x' - y)) :=
          mul_le_mul_of_nonneg_left hL_ge ht.le
        rw [hy_eq]
        linarith
      have hC_split : C_init * t =
          |legendre H 0| * t + |H 0| * t + (K_g : ℝ) * (R₀ * t) := by
        dsimp only [C_init]; ring
      have hn1 : 0 ≤ |legendre H 0| * t := mul_nonneg (abs_nonneg _) ht.le
      have hn2 : 0 ≤ |H 0| * t := mul_nonneg (abs_nonneg _) ht.le
      have hn3 : 0 ≤ (K_g : ℝ) * (R₀ * t) :=
        mul_nonneg (NNReal.coe_nonneg K_g) (mul_nonneg hR₀_pos.le ht.le)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hzero : Tendsto (fun q : E × ℝ => C_init * q.2 + (K_g : ℝ) * ‖q.1 - x‖)
        (𝓝[univ ×ˢ Ioi 0] (x, 0)) (𝓝 0) := by
      have h1 : Tendsto (fun q : E × ℝ => C_init * q.2 + (K_g : ℝ) * ‖q.1 - x‖)
          (𝓝 (x, 0)) (𝓝 (C_init * 0 + (K_g : ℝ) * ‖x - x‖)) :=
        (continuous_const.mul continuous_snd).continuousAt.add
          (continuous_const.mul (continuous_fst.sub continuous_const).norm).continuousAt
      simp only [mul_zero, sub_self, norm_zero, add_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hsub : Tendsto (fun q => hopfLax H g q - g x) (𝓝[univ ×ˢ Ioi 0] (x, 0)) (𝓝 0) :=
      squeeze_zero_norm' (eventually_nhdsWithin_of_forall hbound) hzero
    simpa using hsub.add_const (g x)

/-- **Dynamic programming principle** for the Hopf–Lax formula: both the upper semigroup bound
and the localized attained lower bound. -/
private lemma hopfLax_dpp (H : (E →L[ℝ] ℝ) → ℝ) (hconv : ConvexOn ℝ univ H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop)
    (g : E → ℝ) {K_g : NNReal} (hgLip : LipschitzWith K_g g) :
    ∃ R₀ : ℝ, 0 < R₀ ∧
      (∀ (x y : E) (t h : ℝ), 0 < t → 0 < h →
        hopfLax H g (x, t + h) ≤ h * legendre H (h⁻¹ • (x - y)) + hopfLax H g (y, t)) ∧
      (∀ (x : E) (t h : ℝ), 0 < t → 0 < h →
        ∃ y : E, ‖x - y‖ ≤ R₀ * h ∧
          h * legendre H (h⁻¹ • (x - y)) + hopfLax H g (y, t) ≤ hopfLax H g (x, t + h)) := by
  obtain ⟨_, _, hL_conv, _, _⟩ := legendre_properties H hconv hsuper
  obtain ⟨R₀, hR₀_pos, hbdd, hmin⟩ := hopfLax_minimizer_localization H hconv hsuper g hgLip
  refine ⟨R₀, hR₀_pos, ?_, ?_⟩
  · intro x y t h ht hh
    have hth : 0 < t + h := add_pos ht hh
    obtain ⟨z, _, hz_eq⟩ := hmin y t ht
    have hcomb : (t + h)⁻¹ • (x - z) =
        (h / (t + h)) • (h⁻¹ • (x - y)) + (t / (t + h)) • (t⁻¹ • (y - z)) := by
      rw [smul_smul, smul_smul,
        show h / (t + h) * h⁻¹ = (t + h)⁻¹ by field_simp [hh.ne', hth.ne'],
        show t / (t + h) * t⁻¹ = (t + h)⁻¹ by field_simp [ht.ne', hth.ne'],
        ← smul_add, sub_add_sub_cancel]
    have hcv := hL_conv.2 (mem_univ (h⁻¹ • (x - y))) (mem_univ (t⁻¹ • (y - z)))
      (div_nonneg hh.le hth.le) (div_nonneg ht.le hth.le) (by field_simp [hth.ne']; ring)
    rw [← hcomb] at hcv
    simp only [smul_eq_mul] at hcv
    have hmul := mul_le_mul_of_nonneg_left hcv hth.le
    have hrhs : (t + h) * (h / (t + h) * legendre H (h⁻¹ • (x - y)) +
        t / (t + h) * legendre H (t⁻¹ • (y - z))) =
        h * legendre H (h⁻¹ • (x - y)) + t * legendre H (t⁻¹ • (y - z)) := by
      field_simp [hth.ne']
    rw [hrhs] at hmul
    have hu_le : hopfLax H g (x, t + h) ≤ (t + h) * legendre H ((t + h)⁻¹ • (x - z)) + g z :=
      ciInf_le (hbdd x (t + h) hth) z
    rw [hz_eq]
    linarith
  · intro x t h ht hh
    have hth : 0 < t + h := add_pos ht hh
    obtain ⟨z, hz_dist, hz_eq⟩ := hmin x (t + h) hth
    let y : E := (t / (t + h)) • x + (h / (t + h)) • z
    have hsum1 : t / (t + h) + h / (t + h) = 1 := by field_simp [hth.ne']
    have hxy : x - y = (h / (t + h)) • (x - z) := by
      calc x - y
          = ((t / (t + h)) • x + (h / (t + h)) • x) - ((t / (t + h)) • x + (h / (t + h)) • z) := by
            rw [← add_smul, hsum1, one_smul]
        _ = (h / (t + h)) • x - (h / (t + h)) • z := by abel
        _ = (h / (t + h)) • (x - z) := (smul_sub _ _ _).symm
    have hyz : y - z = (t / (t + h)) • (x - z) := by
      calc y - z
          = ((t / (t + h)) • x + (h / (t + h)) • z) - ((t / (t + h)) • z + (h / (t + h)) • z) := by
            rw [← add_smul, hsum1, one_smul]
        _ = (t / (t + h)) • x - (t / (t + h)) • z := by abel
        _ = (t / (t + h)) • (x - z) := (smul_sub _ _ _).symm
    have hxy_norm : ‖x - y‖ ≤ R₀ * h := by
      rw [hxy, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hh hth)]
      calc (h / (t + h)) * ‖x - z‖
          ≤ (h / (t + h)) * (R₀ * (t + h)) :=
            mul_le_mul_of_nonneg_left hz_dist (div_nonneg hh.le hth.le)
        _ = R₀ * h := by field_simp [hth.ne']
    have hv1 : h⁻¹ • (x - y) = (t + h)⁻¹ • (x - z) := by
      rw [hxy, smul_smul]; congr 1; field_simp [hh.ne', hth.ne']
    have hv2 : t⁻¹ • (y - z) = (t + h)⁻¹ • (x - z) := by
      rw [hyz, smul_smul]; congr 1; field_simp [ht.ne', hth.ne']
    have huy_le : hopfLax H g (y, t) ≤ t * legendre H (t⁻¹ • (y - z)) + g z :=
      ciInf_le (hbdd y t ht) z
    refine ⟨y, hxy_norm, ?_⟩
    rw [hz_eq, hv1]
    rw [hv2] at huy_le
    linarith

end HopfLaxHelpers

/-- **The Hopf–Lax formula** (Hopf 1965, Lax 1957; Calder, *Lecture notes on viscosity
solutions*, 2024, §6.2, which defers the full proof to Evans, *Partial Differential Equations*,
Chapter 10). Let `H` be a convex superlinear Hamiltonian on the dual `E*` of a
finite-dimensional real inner product space (`H(p)/‖p‖ → ∞`), `L(v) = sup_p (p v - H(p))` its
Legendre transform, and `g` bounded and Lipschitz. Then
`u(x, t) = inf_y (t L((x - y)/t) + g(y))`
is a viscosity solution of `u_t + H(D_x u) = 0` on `E × (0, ∞)` (the gradient of a function on
`E × ℝ` is a functional `p`, with time component `p (0, 1)` and space component `p ∘ inl`), and
`u(x, t) → g(x)` as `(x', t) → (x, 0)` with `t > 0`. Under these hypotheses `L` and `u` are real
valued. Calder also states that `u` is the unique viscosity solution; uniqueness is not part of
this statement. -/
public theorem hopfLax_isViscositySolution
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (H : (E →L[ℝ] ℝ) → ℝ) (hconv : ConvexOn ℝ univ H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop)
    (g : E → ℝ) (hgLip : ∃ K, LipschitzWith K g) (_hgb : ∃ C, ∀ x, |g x| ≤ C) :
    let L : E → ℝ := fun v => ⨆ p : E →L[ℝ] ℝ, (p v - H p)
    let u : E × ℝ → ℝ := fun q => ⨅ y : E, (q.2 * L (q.2⁻¹ • (q.1 - y)) + g y)
    IsViscositySolution (fun _ _ p => p (0, 1) + H (p.comp (ContinuousLinearMap.inl ℝ E ℝ)))
        (univ ×ˢ Ioi 0) u ∧
      ∀ x : E, Tendsto u (𝓝[univ ×ˢ Ioi 0] (x, 0)) (𝓝 (g x)) := by
  change IsViscositySolution (fun _ _ p => p (0, 1) + H (p.comp (ContinuousLinearMap.inl ℝ E ℝ)))
      (univ ×ˢ Ioi 0) (hopfLax H g) ∧
    ∀ x : E, Tendsto (hopfLax H g) (𝓝[univ ×ˢ Ioi 0] (x, 0)) (𝓝 (g x))
  obtain ⟨K_g, hKg⟩ := hgLip
  obtain ⟨hH_cont, hfenchel, _, _, _⟩ := legendre_properties H hconv hsuper
  have hFM : ∀ p₀ : E →L[ℝ] ℝ, H p₀ = ⨆ v : E, (p₀ v - legendre H v) :=
    fenchel_moreau H hconv hsuper
  obtain ⟨hu_cont, hu_init⟩ := hopfLax_continuous_and_initial H hconv hsuper g hKg
  obtain ⟨R₀, hR₀_pos, hdpp_le, hdpp_ge⟩ := hopfLax_dpp H hconv hsuper g hKg
  have hopen : IsOpen (univ ×ˢ Ioi (0 : ℝ) : Set (E × ℝ)) := isOpen_univ.prod isOpen_Ioi
  refine ⟨⟨⟨hu_cont.upperSemicontinuousOn, ?_⟩, ⟨hu_cont.lowerSemicontinuousOn, ?_⟩⟩, hu_init⟩
  · -- Viscosity subsolution
    rintro ⟨x₀, t₀⟩ hq₀ φ hφ hmax
    have ht₀ : 0 < t₀ := hq₀.2
    have hloc : ∀ᶠ q in 𝓝 (x₀, t₀), hopfLax H g q - φ q ≤ hopfLax H g (x₀, t₀) - φ (x₀, t₀) :=
      hmax.isLocalMax (hopen.mem_nhds hq₀)
    let p : (E × ℝ) →L[ℝ] ℝ := fderiv ℝ φ (x₀, t₀)
    change p (0, 1) + H (p.comp (ContinuousLinearMap.inl ℝ E ℝ)) ≤ 0
    rw [hFM]
    have hbound : ∀ v : E,
        (p.comp (ContinuousLinearMap.inl ℝ E ℝ)) v - legendre H v ≤ -p (0, 1) := by
      intro v
      let γ : ℝ → E × ℝ := fun h => (x₀ - h • v, t₀ - h)
      have hγ0 : γ 0 = (x₀, t₀) := by simp [γ]
      have hγ_deriv : HasDerivAt γ (-v, -1) 0 := by
        have h1 : HasDerivAt (fun h : ℝ => x₀ - h • v) (-v) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) x₀).fun_sub ((hasDerivAt_id (0 : ℝ)).smul_const v)
        have h2 : HasDerivAt (fun h : ℝ => t₀ - h) (-1) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) t₀).fun_sub (hasDerivAt_id (0 : ℝ))
        exact h1.prodMk h2
      have hψ_deriv : HasDerivAt (fun h => φ (γ h)) (-p (v, 1)) 0 := by
        have hφd : HasFDerivAt φ p (γ 0) := by
          rw [hγ0]; exact (hφ.differentiable one_ne_zero (x₀, t₀)).hasFDerivAt
        have hcomp : HasDerivAt (fun h => φ (γ h)) (p (-v, -1)) 0 :=
          hφd.comp_hasDerivAt 0 hγ_deriv
        have hneg : (-v, (-1 : ℝ)) = -(v, (1 : ℝ)) := by ext <;> simp
        rwa [hneg, map_neg] at hcomp
      have hslope : Tendsto (fun h : ℝ => (φ (x₀, t₀) - φ (γ h)) / h)
          (𝓝[>] (0 : ℝ)) (𝓝 (p (v, 1))) := by
        have h1 := hψ_deriv.tendsto_slope_zero_right.neg
        rw [neg_neg] at h1
        refine h1.congr' (eventually_nhdsWithin_of_forall fun h _ => ?_)
        simp only [zero_add, hγ0, smul_eq_mul]
        ring
      have hev_h : ∀ᶠ h in 𝓝[>] (0 : ℝ), (φ (x₀, t₀) - φ (γ h)) / h ≤ legendre H v := by
        have hγ_cont : ContinuousAt γ 0 := hγ_deriv.continuousAt
        have hloc_h : ∀ᶠ h in 𝓝 (0 : ℝ),
            hopfLax H g (γ h) - φ (γ h) ≤ hopfLax H g (x₀, t₀) - φ (x₀, t₀) :=
          hγ_cont.eventually (by rwa [hγ0])
        have hlt_t₀ : ∀ᶠ h in 𝓝 (0 : ℝ), h < t₀ := eventually_lt_nhds ht₀
        filter_upwards [nhdsWithin_le_nhds hloc_h, nhdsWithin_le_nhds hlt_t₀,
          self_mem_nhdsWithin] with h hle hlt hh_pos
        have hh_pos' : 0 < h := hh_pos
        have hdpp := hdpp_le x₀ (x₀ - h • v) (t₀ - h) h (by linarith) hh_pos'
        rw [sub_add_cancel, sub_sub_cancel, inv_smul_smul₀ hh_pos'.ne'] at hdpp
        rw [div_le_iff₀ hh_pos']
        have h1 : φ (x₀, t₀) - φ (γ h) ≤ hopfLax H g (x₀, t₀) - hopfLax H g (γ h) := by linarith
        have h2 : hopfLax H g (x₀, t₀) - hopfLax H g (γ h) ≤ h * legendre H v := by
          change hopfLax H g (x₀, t₀) - hopfLax H g (x₀ - h • v, t₀ - h) ≤ h * legendre H v
          linarith
        linarith
      have hpv_le : p (v, 1) ≤ legendre H v := le_of_tendsto hslope hev_h
      have hdecomp : (v, (1 : ℝ)) = ContinuousLinearMap.inl ℝ E ℝ v + (0, 1) := by ext <;> simp
      rw [hdecomp, map_add] at hpv_le
      change p (ContinuousLinearMap.inl ℝ E ℝ v) - legendre H v ≤ -p (0, 1)
      linarith
    have hsup_le : (⨆ v : E,
        ((p.comp (ContinuousLinearMap.inl ℝ E ℝ)) v - legendre H v)) ≤ -p (0, 1) :=
      ciSup_le hbound
    linarith
  · -- Viscosity supersolution
    rintro ⟨x₀, t₀⟩ hq₀ φ hφ hmin
    have ht₀ : 0 < t₀ := hq₀.2
    have hloc : ∀ᶠ q in 𝓝 (x₀, t₀), hopfLax H g (x₀, t₀) - φ (x₀, t₀) ≤ hopfLax H g q - φ q :=
      hmin.isLocalMin (hopen.mem_nhds hq₀)
    by_contra hneg
    push Not at hneg
    let p₀ : (E × ℝ) →L[ℝ] ℝ := fderiv ℝ φ (x₀, t₀)
    let θ : ℝ := -(p₀ (0, 1) + H (p₀.comp (ContinuousLinearMap.inl ℝ E ℝ))) / 2
    have hθ_pos : 0 < θ := by dsimp only [θ, p₀]; linarith
    let G : E × ℝ → ℝ := fun q =>
      fderiv ℝ φ q (0, 1) + H ((fderiv ℝ φ q).comp (ContinuousLinearMap.inl ℝ E ℝ))
    have hG_cont : Continuous G := by
      have hdf : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
      have h1 : Continuous fun q => fderiv ℝ φ q (0, 1) :=
        (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : E × ℝ)).continuous.comp hdf
      have h2 : Continuous fun q => (fderiv ℝ φ q).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
        ((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip
          (ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp hdf
      exact h1.add (hH_cont.comp h2)
    have hG_ev : ∀ᶠ q in 𝓝 (x₀, t₀), G q ≤ -θ := by
      have hlt : G (x₀, t₀) < -θ := by dsimp only [G, θ, p₀]; linarith
      exact (hG_cont.continuousAt.eventually (eventually_lt_nhds hlt)).mono fun _ h => h.le
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 (hloc.and hG_ev)
    let h : ℝ := min (t₀ / 2) (δ / (2 * max R₀ 1))
    have hh_pos : 0 < h := lt_min (half_pos ht₀) (div_pos hδ_pos (by positivity))
    have hh_lt_t₀ : h < t₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self ht₀)
    have hh_lt_δ : h < δ := by
      have h1 : h ≤ δ / (2 * max R₀ 1) := min_le_right _ _
      have h2 : 1 ≤ max R₀ 1 := le_max_right _ _
      have h3 : δ / (2 * max R₀ 1) ≤ δ / 2 :=
        div_le_div_of_nonneg_left hδ_pos.le (by positivity) (by linarith)
      linarith
    have hR₀h_lt_δ : R₀ * h < δ := by
      have h1 : h ≤ δ / (2 * max R₀ 1) := min_le_right _ _
      have h2 : R₀ ≤ max R₀ 1 := le_max_left _ _
      have h3 : R₀ * h ≤ R₀ * (δ / (2 * max R₀ 1)) := mul_le_mul_of_nonneg_left h1 hR₀_pos.le
      have h4 : R₀ * (δ / (2 * max R₀ 1)) ≤ (max R₀ 1) * (δ / (2 * max R₀ 1)) :=
        mul_le_mul_of_nonneg_right h2 (div_nonneg hδ_pos.le (by positivity))
      have hmax_pos : (0 : ℝ) < max R₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have h5 : (max R₀ 1) * (δ / (2 * max R₀ 1)) = δ / 2 := by
        field_simp [hmax_pos.ne']
      linarith
    obtain ⟨y, hy_dist, hdpp⟩ := hdpp_ge x₀ (t₀ - h) h (by linarith) hh_pos
    rw [sub_add_cancel] at hdpp
    let v : E := h⁻¹ • (x₀ - y)
    let γ : ℝ → E × ℝ := fun s => (y + s • v, t₀ - h + s)
    have hγ0 : γ 0 = (y, t₀ - h) := by simp [γ]
    have hγh : γ h = (x₀, t₀) := by
      ext
      · simp [γ, v, smul_inv_smul₀ hh_pos.ne']
      · simp [γ]
    have hγ_ball : ∀ s ∈ Icc (0 : ℝ) h, dist (γ s) (x₀, t₀) < δ := by
      intro s hs
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm]
        have hsub : (y + s • v) - x₀ = (1 - s / h) • (y - x₀) := by
          dsimp only [v]
          rw [smul_smul, sub_smul, one_smul, div_eq_mul_inv]
          have h1 : (s * h⁻¹) • (x₀ - y) = -((s * h⁻¹) • (y - x₀)) := by
            rw [← smul_neg, neg_sub]
          rw [h1]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
        have hfac_nn : 0 ≤ 1 - s / h := by
          rw [sub_nonneg, div_le_one hh_pos]; exact hs.2
        have hfac_le : 1 - s / h ≤ 1 := by
          have : 0 ≤ s / h := div_nonneg hs.1 hh_pos.le; linarith
        rw [abs_of_nonneg hfac_nn]
        calc (1 - s / h) * ‖x₀ - y‖
            ≤ 1 * (R₀ * h) := mul_le_mul hfac_le hy_dist (norm_nonneg _) zero_le_one
          _ < δ := by linarith
      · rw [Real.dist_eq]
        have h1 : t₀ - h + s - t₀ = -(h - s) := by ring
        rw [h1, abs_neg, abs_of_nonneg (by linarith [hs.2])]
        linarith [hs.1]
    have hψ_deriv : ∀ s : ℝ, HasDerivAt (fun s => φ (γ s)) (fderiv ℝ φ (γ s) (v, 1)) s := by
      intro s
      have hγd : HasDerivAt γ (v, 1) s := by
        have h1 : HasDerivAt (fun s : ℝ => y + s • v) v s := by
          simpa using (hasDerivAt_const s y).fun_add ((hasDerivAt_id s).smul_const v)
        have h2 : HasDerivAt (fun s : ℝ => t₀ - h + s) 1 s := by
          simpa using (hasDerivAt_const s (t₀ - h)).fun_add (hasDerivAt_id s)
        exact h1.prodMk h2
      exact ((hφ.differentiable one_ne_zero (γ s)).hasFDerivAt).comp_hasDerivAt s hγd
    have hψ_cont : ContinuousOn (fun s => φ (γ s)) (Icc 0 h) :=
      fun s _ => (hψ_deriv s).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => φ (γ s))
      (fun s => fderiv ℝ φ (γ s) (v, 1)) hh_pos hψ_cont (fun s _ => hψ_deriv s)
    rw [hγh, hγ0, sub_zero] at hslope
    have hG_c : G (γ c) ≤ -θ := (hδ (hγ_ball c (Ioo_subset_Icc_self hc))).2
    have hderiv_le : fderiv ℝ φ (γ c) (v, 1) ≤ -θ + legendre H v := by
      have hdecomp : (v, (1 : ℝ)) = ContinuousLinearMap.inl ℝ E ℝ v + (0, 1) := by ext <;> simp
      rw [hdecomp, map_add]
      have hfenc := hfenchel v ((fderiv ℝ φ (γ c)).comp (ContinuousLinearMap.inl ℝ E ℝ))
      change (fderiv ℝ φ (γ c)).comp (ContinuousLinearMap.inl ℝ E ℝ) v +
          fderiv ℝ φ (γ c) (0, 1) ≤ -θ + legendre H v
      dsimp only [G] at hG_c
      linarith
    have hφ_diff : φ (x₀, t₀) - φ (y, t₀ - h) ≤ h * (-θ + legendre H v) := by
      rw [hslope] at hderiv_le
      have := (div_le_iff₀ hh_pos).1 hderiv_le
      linarith
    have hloc_y : hopfLax H g (x₀, t₀) - φ (x₀, t₀) ≤
        hopfLax H g (y, t₀ - h) - φ (y, t₀ - h) := by
      have := (hδ (hγ_ball 0 ⟨le_rfl, hh_pos.le⟩)).1
      rwa [hγ0] at this
    have hθh_pos : 0 < h * θ := mul_pos hh_pos hθ_pos
    change h * legendre H v + hopfLax H g (y, t₀ - h) ≤ hopfLax H g (x₀, t₀) at hdpp
    linarith

end MathlibExt.Analysis.ViscositySolutionWanted
