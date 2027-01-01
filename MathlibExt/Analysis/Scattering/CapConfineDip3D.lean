/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The dip lemma of cap confinement (tensor rigidity, (L) lemma P)

A real function `X` (the height `‖z + d x₀‖ − s₀` of a geodesic above the cap floor) with
`X(0) = x > 0`, `X′(0) = u`, bounded above by `X_max`, and with `X″ ≥ m` wherever `X > 0` and
`−δ < X′ < 0` (the bend bound holds only inside the region and only for small normal speed), stays
above `x − u² / (2m) > 0` as long as `u² < 2 m x` (the shallow launch, (S)) and `2 m X_max ≤ δ²`.

The proof runs the energy `E = X − min(X′, 0)² / (2m)`: it is nondecreasing wherever the bend bound
holds (`E′ = X′ ≥ 0` when rising, `E′ = X′ (1 − X″/m) ≥ 0` when falling), and `E ≥ L` keeps `X > 0`
and `X′ > −δ` at the first time either could fail (end/c1/PAPER_L_CONFINE.md, step 3).

No mathematical novelty is claimed.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.CapConfineDip3D

open Set Filter Topology

/-- `w ↦ min w 0 ²` is differentiable, with derivative `2 min v 0`. -/
theorem hasDerivAt_minSq (v : ℝ) :
    HasDerivAt (fun w : ℝ => min w 0 ^ 2) (2 * min v 0) v := by
  rcases lt_trichotomy v 0 with h | rfl | h
  · have he : (fun w : ℝ => min w 0 ^ 2) =ᶠ[𝓝 v] fun w => w ^ 2 := by
      filter_upwards [Iio_mem_nhds h] with w hw
      rw [min_eq_left (le_of_lt hw)]
    rw [min_eq_left h.le]
    exact ((hasDerivAt_pow 2 v).congr_deriv (by ring)).congr_of_eventuallyEq he
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hb : (fun h : ℝ => min (0 + h) 0 ^ 2 - min (0 : ℝ) 0 ^ 2 - h • (2 * min (0 : ℝ) 0)) =O[𝓝 0]
        fun h : ℝ => h ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)
      simp only [zero_add, min_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, mul_zero, smul_zero, Real.norm_eq_abs, one_mul]
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0]; nlinarith [sq_nonneg h]
    exact hb.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
  · have he : (fun w : ℝ => min w 0 ^ 2) =ᶠ[𝓝 v] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with w hw
      rw [min_eq_right (le_of_lt hw)]; norm_num
    rw [min_eq_right h.le, mul_zero]
    exact (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq he

/-- **The energy step.** If the bend bound holds at every time of `(0, σ)` where the curve is
descending (it is given only where `X > 0` and `−δ < X′`, which holds on `[0, σ)`), then the energy
`E = X − min(X′, 0)² / (2m)` is nondecreasing on `[0, σ]`. -/
theorem energy_mono {X X' X'' : ℝ → ℝ} {σ m : ℝ} (hm : 0 < m)
    (hX : ∀ s ∈ Icc 0 σ, HasDerivAt X (X' s) s)
    (hX' : ∀ s ∈ Icc 0 σ, HasDerivAt X' (X'' s) s)
    (hbend : ∀ s ∈ Ioo 0 σ, X' s < 0 → m ≤ X'' s) :
    MonotoneOn (fun t => X t - min (X' t) 0 ^ 2 / (2 * m)) (Icc 0 σ) := by
  have hE : ∀ t ∈ Icc 0 σ, HasDerivAt (fun t => X t - min (X' t) 0 ^ 2 / (2 * m))
      (X' t - 2 * min (X' t) 0 * X'' t / (2 * m)) t := fun t ht =>
    (hX t ht).sub (((hasDerivAt_minSq (X' t)).comp t (hX' t ht)).div_const (2 * m))
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
  · exact fun t ht => (hE t ht).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun t ht => (hE t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hE t (Ioo_subset_Icc_self ht)).deriv]
    rcases le_or_gt 0 (X' t) with h | h
    · rw [min_eq_right h]; simpa using h
    · rw [min_eq_left h.le]
      have hb := hbend t ht h
      have : 2 * X' t * X'' t / (2 * m) = X' t * (X'' t / m) := by field_simp
      rw [this]
      have h1 : 1 ≤ X'' t / m := by rw [le_div_iff₀ hm]; linarith
      nlinarith

/-- **Lemma P (the dip lemma).** `X(0) = x > 0`, `X′(0) = u` with `u² < 2 m x` (shallow),
`X ≤ X_max` on `[0, T]` with `2 m X_max ≤ δ²`, and `X″ ≥ m` wherever `X > 0` and `−δ < X′ < 0`.
Then `X ≥ x − u²/(2m) > 0` on `[0, T]`. -/
theorem dip_lower {X X' X'' : ℝ → ℝ} {T x u m δ Xmax : ℝ} (hm : 0 < m) (hδ0 : 0 < δ)
    (hX : ∀ s ∈ Icc 0 T, HasDerivAt X (X' s) s)
    (hX' : ∀ s ∈ Icc 0 T, HasDerivAt X' (X'' s) s)
    (hX0 : X 0 = x) (hX'0 : X' 0 = u) (hS : u ^ 2 < 2 * m * x)
    (hmax : ∀ s ∈ Icc 0 T, X s ≤ Xmax) (hδ : 2 * m * Xmax ≤ δ ^ 2)
    (hbend : ∀ s ∈ Icc 0 T, 0 < X s → -δ < X' s → X' s < 0 → m ≤ X'' s) :
    ∀ s ∈ Icc 0 T, x - u ^ 2 / (2 * m) ≤ X s := by
  set L := x - u ^ 2 / (2 * m) with hLdef
  have hL : 0 < L := by
    rw [hLdef, sub_pos, div_lt_iff₀ (by positivity)]; linarith
  set E : ℝ → ℝ := fun t => X t - min (X' t) 0 ^ 2 / (2 * m) with hEdef
  have hE0 : L ≤ E 0 := by
    simp only [hEdef, hX0, hX'0, hLdef]
    have : min u 0 ^ 2 ≤ u ^ 2 := by
      rcases le_total u 0 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h]; nlinarith [sq_nonneg u]
    have := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 * m)
    linarith
  -- at a time `σ ≤ T` before which all is good, the energy gives the bound and goodness at `σ`
  have hstep : ∀ σ ∈ Icc 0 T, (∀ t ∈ Ico 0 σ, 0 < X t ∧ -δ < X' t) →
      L ≤ X σ ∧ 0 < X σ ∧ -δ < X' σ := by
    intro σ hσ hgood
    have hsub : Icc 0 σ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hσ.2
    have hmono := energy_mono (σ := σ) hm (fun t ht => hX t (hsub ht)) (fun t ht => hX' t (hsub ht))
      (fun t ht hneg => hbend t (hsub (Ioo_subset_Icc_self ht)) (hgood t ⟨ht.1.le, ht.2⟩).1
        (hgood t ⟨ht.1.le, ht.2⟩).2 hneg)
    have hEσ : L ≤ E σ := hE0.trans (hmono ⟨le_rfl, hσ.1⟩ ⟨hσ.1, le_rfl⟩ hσ.1)
    have hq : 0 ≤ min (X' σ) 0 ^ 2 / (2 * m) := by positivity
    have hXσ : L ≤ X σ := by simp only [hEdef] at hEσ; linarith
    refine ⟨hXσ, hL.trans_le hXσ, ?_⟩
    by_contra hc
    push Not at hc
    have hmin : min (X' σ) 0 = X' σ := min_eq_left (hc.trans (by linarith))
    have hsq : δ ^ 2 ≤ X' σ ^ 2 := by nlinarith [hc]
    have hEσ' : X' σ ^ 2 ≤ 2 * m * (X σ - L) := by
      simp only [hEdef, hmin] at hEσ
      have h3 : X' σ ^ 2 / (2 * m) ≤ X σ - L := by linarith
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * m)).1 h3
      linarith
    nlinarith [hmax σ hσ]
  -- no first bad time
  have hall : ∀ s ∈ Icc 0 T, 0 < X s ∧ -δ < X' s := by
    by_contra hneg
    push Not at hneg
    obtain ⟨s₀, hs₀, hbad⟩ := hneg
    have hcX : ContinuousOn X (Icc 0 s₀) := fun t ht =>
      (hX t ⟨ht.1, ht.2.trans hs₀.2⟩).continuousAt.continuousWithinAt
    have hcX' : ContinuousOn X' (Icc 0 s₀) := fun t ht =>
      (hX' t ⟨ht.1, ht.2.trans hs₀.2⟩).continuousAt.continuousWithinAt
    set Z := (Icc 0 s₀ ∩ X ⁻¹' Iic 0) ∪ (Icc 0 s₀ ∩ X' ⁻¹' Iic (-δ)) with hZ
    have hcl : IsClosed Z :=
      (hcX.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).union
        (hcX'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    have hne : Z.Nonempty := by
      by_cases h : 0 < X s₀
      · exact ⟨s₀, Or.inr ⟨⟨hs₀.1, le_rfl⟩, Set.mem_Iic.2 (hbad h)⟩⟩
      · exact ⟨s₀, Or.inl ⟨⟨hs₀.1, le_rfl⟩, Set.mem_Iic.2 (not_lt.1 h)⟩⟩
    have hbdd : BddBelow Z := ⟨0, fun t ht => by rcases ht with h | h <;> exact h.1.1⟩
    set σ := sInf Z with hσdef
    have hσZ : σ ∈ Z := hcl.csInf_mem hne hbdd
    have hσI : σ ∈ Icc 0 s₀ := by rcases hσZ with h | h <;> exact h.1
    have hgood : ∀ t ∈ Ico 0 σ, 0 < X t ∧ -δ < X' t := by
      intro t ht
      have htI : t ∈ Icc 0 s₀ := ⟨ht.1, ht.2.le.trans hσI.2⟩
      by_contra h
      rw [not_and_or, not_lt, not_lt] at h
      have : t ∈ Z := by
        rcases h with h | h
        · exact Or.inl ⟨htI, h⟩
        · exact Or.inr ⟨htI, h⟩
      exact absurd (csInf_le hbdd this) (not_le.2 ht.2)
    obtain ⟨-, h1, h2⟩ := hstep σ ⟨hσI.1, hσI.2.trans hs₀.2⟩ hgood
    rcases hσZ with h | h
    · exact absurd (Set.mem_Iic.1 h.2) (not_le.2 h1)
    · exact absurd (Set.mem_Iic.1 h.2) (not_le.2 h2)
  intro s hs
  exact (hstep s hs fun t ht => hall t ⟨ht.1, ht.2.le.trans hs.2⟩).1

/-! ## The bend along a non-tangent velocity -/

section Split

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Splitting off the normal part.** For a bilinear form `Q` with `Q(v, v) ≥ m ‖v‖²` on the plane
`n⊥` (`‖n‖ = 1`) and `|Q(a, b)| ≤ H ‖a‖ ‖b‖`, a vector `w` with normal part `α = ⟪n, w⟫` has
`Q(w, w) ≥ m (‖w‖² − α²) − 2 H |α| ‖w‖ − H α²`. -/
theorem quad_split (Q : F →L[ℝ] F →L[ℝ] ℝ) {n : F} (hn : ‖n‖ = 1) {m H : ℝ} (hH : 0 ≤ H)
    (htan : ∀ v, inner ℝ n v = 0 → m * ‖v‖ ^ 2 ≤ Q v v)
    (hQ : ∀ a b, |Q a b| ≤ H * ‖a‖ * ‖b‖) (w : F) :
    m * (‖w‖ ^ 2 - inner ℝ n w ^ 2) - 2 * H * |inner ℝ n w| * ‖w‖ - H * inner ℝ n w ^ 2 ≤
      Q w w := by
  set α := inner ℝ n w with hα
  set v := w - α • n with hv
  have hnn : inner ℝ n n = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hnv : inner ℝ n v = (0 : ℝ) := by
    rw [hv, inner_sub_right, inner_smul_right, hnn, ← hα]; ring
  have hw : w = v + α • n := by rw [hv]; abel
  have hvn' : inner ℝ v n = (0 : ℝ) := by rw [real_inner_comm]; exact hnv
  have hvn : ‖w‖ ^ 2 = ‖v‖ ^ 2 + α ^ 2 := by
    rw [hw, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hvn', hnv, hnn, RCLike.conj_to_real]
    ring
  have hvle : ‖v‖ ≤ ‖w‖ := by
    have : ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 := by rw [hvn]; nlinarith [sq_nonneg α]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  have hexp : Q w w = Q v v + α * Q v n + α * Q n v + α ^ 2 * Q n n := by
    rw [hw]; simp only [map_add, map_smul, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]; ring
  have h1 := htan v hnv
  have h2 : |α * Q v n| ≤ |α| * (H * ‖w‖) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((hQ v n).trans ?_) (abs_nonneg _)
    rw [hn, mul_one]; exact mul_le_mul_of_nonneg_left hvle hH
  have h3 : |α * Q n v| ≤ |α| * (H * ‖w‖) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((hQ n v).trans ?_) (abs_nonneg _)
    rw [hn, mul_one]; exact mul_le_mul_of_nonneg_left hvle hH
  have h4 : |Q n n| ≤ H := by have := hQ n n; rwa [hn, mul_one, mul_one] at this
  have h4' : -H ≤ Q n n := (abs_le.1 h4).1
  have hvsq : ‖v‖ ^ 2 = ‖w‖ ^ 2 - α ^ 2 := by linarith
  rw [hexp]
  nlinarith [(abs_le.1 h2).1, (abs_le.1 h3).1, sq_nonneg α, mul_le_mul_of_nonneg_left h4'
    (sq_nonneg α), hvsq ▸ h1]

/-- **The bend at small normal speed.** With the split and `v₀ ≤ ‖w‖ ≤ v₁`, a normal part
`|⟪n, w⟫| ≤ δ` gives `Q(w, w) ≥ m v₀² / 2` once `(m + H) δ² + 2 H δ v₁ ≤ m v₀² / 2` (`m ≥ 0`). -/
theorem quad_ge_of_small (Q : F →L[ℝ] F →L[ℝ] ℝ) {n : F} (hn : ‖n‖ = 1) {m H v₀ v₁ δ : ℝ}
    (hm : 0 ≤ m) (hH : 0 ≤ H)
    (htan : ∀ v, inner ℝ n v = 0 → m * ‖v‖ ^ 2 ≤ Q v v)
    (hQ : ∀ a b, |Q a b| ≤ H * ‖a‖ * ‖b‖) {w : F} (hv₀ : v₀ ≤ ‖w‖) (hv₁ : ‖w‖ ≤ v₁)
    (hv₀0 : 0 ≤ v₀) (hα : |inner ℝ n w| ≤ δ)
    (hδ : (m + H) * δ ^ 2 + 2 * H * δ * v₁ ≤ m * v₀ ^ 2 / 2) :
    m * v₀ ^ 2 / 2 ≤ Q w w := by
  have hs := quad_split Q hn hH htan hQ w
  set α := inner ℝ n w
  have hα2 : α ^ 2 ≤ δ ^ 2 := by
    have := sq_abs α ▸ pow_le_pow_left₀ (abs_nonneg α) hα 2; exact this
  have hw2 : v₀ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ hv₀0 hv₀ 2
  have hδ0 : 0 ≤ δ := (abs_nonneg α).trans hα
  have hx : |α| * ‖w‖ ≤ δ * v₁ := mul_le_mul hα hv₁ (norm_nonneg _) hδ0
  nlinarith [mul_le_mul_of_nonneg_left hx hH, mul_le_mul_of_nonneg_left hα2 hH,
    mul_le_mul_of_nonneg_left hw2 hm, mul_le_mul_of_nonneg_left hα2 hm]

/-! ## No return once rising, in a band where critical points are strict minima -/

/-- **Once rising, always rising.** If every critical point of `f` in `[a, b]` at a level
`≥ f a` has `f″ > 0` (in the band, the sphere form gives this for `f = ‖γ‖²`), and `f′(a) ≥ 0`,
then `f′ ≥ 0` on all of `[a, b]`. At the last time `s₁` before which `f′ ≥ 0`, either `f′(s₁) > 0`
or `f′(s₁) = 0 < f″(s₁)`; both keep `f′ > 0` just after `s₁`. -/
theorem deriv_nonneg_of_crit {f f' f'' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t)
    (hcrit : ∀ t ∈ Icc a b, f a ≤ f t → f' t = 0 → 0 < f'' t) (h0 : 0 ≤ f' a) :
    ∀ t ∈ Icc a b, 0 ≤ f' t := by
  by_contra hneg
  push Not at hneg
  obtain ⟨s, hs, hfs⟩ := hneg
  set A := {t ∈ Icc a s | ∀ u ∈ Icc a t, 0 ≤ f' u} with hA
  have haA : a ∈ A := ⟨⟨le_rfl, hs.1⟩, fun u hu => by rw [le_antisymm hu.2 hu.1]; exact h0⟩
  have hbdd : BddAbove A := ⟨s, fun t ht => ht.1.2⟩
  set s₁ := sSup A with hs₁
  have has₁ : a ≤ s₁ := le_csSup hbdd haA
  have hs₁s : s₁ ≤ s := csSup_le ⟨a, haA⟩ fun t ht => ht.1.2
  have hsb : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2
  -- `f′ ≥ 0` on `[a, s₁)`
  have hlt : ∀ u ∈ Ico a s₁, 0 ≤ f' u := by
    intro u hu
    obtain ⟨t, htA, hut⟩ := exists_lt_of_lt_csSup ⟨a, haA⟩ hu.2
    exact htA.2 u ⟨hu.1, hut.le⟩
  -- and at `s₁`, by continuity from the left
  have hs₁0 : 0 ≤ f' s₁ := by
    rcases eq_or_lt_of_le has₁ with h | h
    · rw [← h]; exact h0
    · have hc := (hf' s₁ (hsb ⟨has₁, hs₁s⟩)).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio s₁))
      refine ge_of_tendsto hc ?_
      filter_upwards [Ioo_mem_nhdsLT h] with u hu using hlt u ⟨hu.1.le, hu.2⟩
  have hle : ∀ u ∈ Icc a s₁, 0 ≤ f' u := fun u hu =>
    (eq_or_lt_of_le hu.2).elim (fun h => h ▸ hs₁0) fun h => hlt u ⟨hu.1, h⟩
  have hs₁lt : s₁ < s := lt_of_le_of_ne hs₁s fun h => by
    have := hle s ⟨hs.1, h.ge⟩; linarith
  -- `f` has not dropped by `s₁`
  have hmono : MonotoneOn f (Icc a s₁) := by
    have hsub : Icc a s₁ ⊆ Icc a b := Icc_subset_Icc le_rfl (hs₁s.trans hs.2)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact fun t ht => (hf t (hsub ht)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht =>
        (hf t (hsub (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hf t (hsub (Ioo_subset_Icc_self ht))).deriv]
      exact hle t (Ioo_subset_Icc_self ht)
  have hfa : f a ≤ f s₁ := hmono ⟨le_rfl, has₁⟩ ⟨has₁, le_rfl⟩ has₁
  have hs₁I : s₁ ∈ Icc a b := hsb ⟨has₁, hs₁s⟩
  -- `f′ > 0` just after `s₁`
  have hev : ∀ᶠ t in 𝓝[>] s₁, 0 < f' t := by
    rcases eq_or_lt_of_le hs₁0 with h | h
    · have hpos := hcrit s₁ hs₁I hfa h.symm
      have ht := (hasDerivAt_iff_tendsto_slope.1 (hf' s₁ hs₁I)).mono_left
        (nhdsGT_le_nhdsNE s₁)
      filter_upwards [ht.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with t ht1 ht2
      rw [slope_def_field, ← h, sub_zero] at ht1
      exact (div_pos_iff_of_pos_right (sub_pos.2 ht2)).1 ht1
    · exact ((hf' s₁ hs₁I).continuousAt.eventually (lt_mem_nhds h)).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  set t := min ((s₁ + u) / 2) s with ht
  have hu' : s₁ < u := hu
  have ht1 : s₁ < t := lt_min (by linarith) hs₁lt
  have ht2 : t < u := (min_le_left _ _).trans_lt (by linarith)
  have htA : t ∈ A := by
    refine ⟨⟨has₁.trans ht1.le, min_le_right _ _⟩, fun v hv => ?_⟩
    rcases le_or_gt v s₁ with h | h
    · exact hle v ⟨hv.1, h⟩
    · exact (hsub ⟨h, hv.2.trans_lt ht2⟩).le
  exact absurd (le_csSup hbdd htA) (not_le.2 ht1)

end Split

end MathlibExt.Analysis.Scattering.CapConfineDip3D
