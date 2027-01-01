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
public import Mathlib.Analysis.InnerProductSpace.Calculus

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

/-- **The bend at small normal speed, for a form given pointwise, with slack `ε`.** As
`quad_ge_of_small`, with `Q : F → F → ℝ` and, in place of bilinearity, only the expansion along `n`
(`hexp`); the normal part costs a fraction `ε` of `m v₀²` (not a fixed half), so the floor is
`(1 − ε) m v₀²`. This is the shape in which `hessG G X z` arrives (`BendPositivity3D.hessG_X`). -/
theorem quad_ge_of_small_fun (Q : F → F → ℝ) {n : F} (hn : ‖n‖ = 1) {m H v₀ v₁ δ ε : ℝ}
    (hm : 0 ≤ m) (hH : 0 ≤ H)
    (hexp : ∀ v : F, ∀ α : ℝ,
      Q (v + α • n) (v + α • n) = Q v v + α * Q v n + α * Q n v + α ^ 2 * Q n n)
    (htan : ∀ v, inner ℝ n v = 0 → m * ‖v‖ ^ 2 ≤ Q v v)
    (hQ : ∀ a b, |Q a b| ≤ H * ‖a‖ * ‖b‖) {w : F} (hv₀ : v₀ ≤ ‖w‖) (hv₁ : ‖w‖ ≤ v₁)
    (hv₀0 : 0 ≤ v₀) (hα : |inner ℝ n w| ≤ δ)
    (hδ : (m + H) * δ ^ 2 + 2 * H * δ * v₁ ≤ ε * m * v₀ ^ 2) :
    (1 - ε) * m * v₀ ^ 2 ≤ Q w w := by
  set α := inner ℝ n w with hαdef
  set v := w - α • n with hv
  have hnn : inner ℝ n n = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hnv : inner ℝ n v = (0 : ℝ) := by
    rw [hv, inner_sub_right, inner_smul_right, hnn, ← hαdef]; ring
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
  have hs : m * (‖w‖ ^ 2 - α ^ 2) - 2 * H * |α| * ‖w‖ - H * α ^ 2 ≤ Q w w := by
    rw [hw, hexp, ← hw]
    nlinarith [(abs_le.1 h2).1, (abs_le.1 h3).1, sq_nonneg α, mul_le_mul_of_nonneg_left h4'
      (sq_nonneg α), hvsq ▸ h1]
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

/-- A continuous function below `K` on `[a, c)` is `≤ K` at `c` (`a < c`). -/
theorem le_of_lt_before {g : ℝ → ℝ} {a c K : ℝ} (hg : ContinuousAt g c) (hac : a < c)
    (h : ∀ t ∈ Ico a c, g t < K) : g c ≤ K := by
  refine le_of_tendsto (hg.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio c))) ?_
  filter_upwards [Ioo_mem_nhdsLT hac] with t ht using (h t ⟨ht.1.le, ht.2⟩).le

/-- **Cap confinement, forward half** ((L), end/c1/PAPER_L_CONFINE.md steps 3-4). A curve `γ`
launched in the region `{X > 0, ‖z‖ < ρ}` (`X = ‖z + p‖ − s₀`, the height above the cap floor)
with a shallow normal speed (S), the dip-form bend inside the region, and the sphere form on the
band `[τlo, R₁]` (`τlo ≤ ρ < R₁`), which reaches `‖γ‖ ≥ R₁` at some forward time, first reaches
`‖γ‖ ≥ R₁` at a time `b`, and on `[0, b]` every time with `‖γ t‖ < ρ` is a region time (`X > 0`):
it leaves only through the roof `‖z‖ = ρ` and does not come back below it. -/
theorem capConfine_fwd {γ γ' γ'' : ℝ → F} {X' X'' : ℝ → ℝ} {p : F}
    {s₀ ρ R₁ τlo κ v₀ C₁ m δ Xmax : ℝ}
    (hm : 0 < m) (hδ0 : 0 < δ) (hκ : 0 < κ) (hv₀ : 0 < v₀) (hρR : ρ < R₁) (hτρ : τlo ≤ ρ)
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hX : ∀ t, HasDerivAt (fun s => ‖γ s + p‖ - s₀) (X' t) t)
    (hX' : ∀ t, HasDerivAt X' (X'' t) t)
    (h0 : ‖γ 0‖ < ρ)
    (hS : X' 0 ^ 2 < 2 * m * (‖γ 0 + p‖ - s₀)) (hδ : 2 * m * Xmax ≤ δ ^ 2)
    (hmax : ∀ t, ‖γ t‖ ≤ ρ → ‖γ t + p‖ - s₀ ≤ Xmax)
    (hbend : ∀ t, ‖γ t‖ ≤ ρ → 0 < ‖γ t + p‖ - s₀ → -δ < X' t → X' t < 0 → m ≤ X'' t)
    (hform : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ →
      κ * ‖γ' t‖ ^ 2 - C₁ * inner ℝ (γ t) (γ' t) ^ 2 ≤ ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t))
    (hspeed : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ → v₀ ≤ ‖γ' t‖)
    (hexit : ∃ T, 0 ≤ T ∧ R₁ ≤ ‖γ T‖) :
    ∃ b, 0 ≤ b ∧ R₁ ≤ ‖γ b‖ ∧ ∀ t ∈ Icc 0 b, ‖γ t‖ < ρ → 0 < ‖γ t + p‖ - s₀ := by
  obtain ⟨T, hT0, hTR⟩ := hexit
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans h0.le
  have hcγ : Continuous fun t => ‖γ t‖ :=
    (continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt).norm
  -- the roof time `t₊`: the first time `‖γ‖ ≥ ρ`
  set Z₁ := Icc 0 T ∩ {t | ρ ≤ ‖γ t‖} with hZ₁
  have hZ₁c : IsClosed Z₁ := isClosed_Icc.inter (isClosed_le continuous_const hcγ)
  have hZ₁n : Z₁.Nonempty := ⟨T, ⟨hT0, le_rfl⟩, hρR.le.trans hTR⟩
  have hZ₁b : BddBelow Z₁ := ⟨0, fun t ht => ht.1.1⟩
  set tp := sInf Z₁ with htp
  have htpZ : tp ∈ Z₁ := hZ₁c.csInf_mem hZ₁n hZ₁b
  have htp0 : 0 < tp := lt_of_le_of_ne htpZ.1.1 fun h => by
    have h2 : ρ ≤ ‖γ tp‖ := htpZ.2
    rw [← h] at h2; linarith
  have hbefore : ∀ t ∈ Ico 0 tp, ‖γ t‖ < ρ := by
    intro t ht
    by_contra hc
    push Not at hc
    exact absurd (csInf_le hZ₁b ⟨⟨ht.1, ht.2.le.trans htpZ.1.2⟩, hc⟩) (not_le.2 ht.2)
  have htpρ : ‖γ tp‖ = ρ :=
    le_antisymm (le_of_lt_before hcγ.continuousAt htp0 hbefore) htpZ.2
  have hleρ : ∀ t ∈ Icc 0 tp, ‖γ t‖ ≤ ρ := fun t ht =>
    (eq_or_lt_of_le ht.2).elim (fun h => h ▸ htpρ.le) fun h => (hbefore t ⟨ht.1, h⟩).le
  -- the dip lemma on `[0, t₊]`
  have hdip := dip_lower (X := fun s => ‖γ s + p‖ - s₀) (T := tp) hm hδ0
    (fun s _ => hX s) (fun s _ => hX' s) rfl rfl hS (fun t ht => hmax t (hleρ t ht)) hδ
    (fun t ht => hbend t (hleρ t ht))
  have hL : 0 < ‖γ 0 + p‖ - s₀ - X' 0 ^ 2 / (2 * m) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
  -- the band exit time `b`: the first time after `t₊` with `‖γ‖ ≥ R₁`
  have htpT : tp ≤ T := htpZ.1.2
  set Z₂ := Icc tp T ∩ {t | R₁ ≤ ‖γ t‖} with hZ₂
  have hZ₂c : IsClosed Z₂ := isClosed_Icc.inter (isClosed_le continuous_const hcγ)
  have hZ₂n : Z₂.Nonempty := ⟨T, ⟨htpT, le_rfl⟩, hTR⟩
  have hZ₂b : BddBelow Z₂ := ⟨tp, fun t ht => ht.1.1⟩
  set b := sInf Z₂ with hb
  have hbZ : b ∈ Z₂ := hZ₂c.csInf_mem hZ₂n hZ₂b
  have htpb : tp < b := lt_of_le_of_ne hbZ.1.1 fun h => by
    have h2 : R₁ ≤ ‖γ b‖ := hbZ.2
    rw [← h, htpρ] at h2; linarith
  have hbefore₂ : ∀ t ∈ Ico tp b, ‖γ t‖ < R₁ := by
    intro t ht
    by_contra hc
    push Not at hc
    exact absurd (csInf_le hZ₂b ⟨⟨ht.1, ht.2.le.trans hbZ.1.2⟩, hc⟩) (not_le.2 ht.2)
  have hleR : ∀ t ∈ Icc tp b, ‖γ t‖ ≤ R₁ := fun t ht =>
    (eq_or_lt_of_le ht.2).elim
      (fun h => h ▸ le_of_lt_before hcγ.continuousAt htpb hbefore₂)
      fun h => (hbefore₂ t ⟨ht.1, h⟩).le
  -- `f = ‖γ‖²` rises on `[t₊, b]`
  have hφ : ∀ t, HasDerivAt (fun s => ‖γ s‖ ^ 2) (2 * inner ℝ (γ t) (γ' t)) t :=
    fun t => (hγ t).norm_sq
  have hφ' : ∀ t, HasDerivAt (fun s => 2 * inner ℝ (γ s) (γ' s))
      (2 * (‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t))) t := by
    intro t
    have := ((hγ t).inner ℝ (hγ' t)).const_mul 2
    convert this using 1
    rw [real_inner_self_eq_norm_sq]; ring
  have hf0 : 0 ≤ 2 * inner ℝ (γ tp) (γ' tp) := by
    have ht := (hasDerivAt_iff_tendsto_slope.1 (hφ tp)).mono_left (nhdsLT_le_nhdsNE tp)
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT htp0] with t ht
    rw [slope_def_field]
    have h1 : ‖γ t‖ ^ 2 < ‖γ tp‖ ^ 2 := by
      rw [htpρ]; exact pow_lt_pow_left₀ (hbefore t ⟨ht.1.le, ht.2⟩) (norm_nonneg _) two_ne_zero
    exact div_nonneg_of_nonpos (by linarith) (by linarith [ht.2])
  have hrise := deriv_nonneg_of_crit (a := tp) (b := b) (f := fun s => ‖γ s‖ ^ 2)
    (fun t _ => hφ t) (fun t _ => hφ' t) (fun t ht hft hf't => by
      have hge : ρ ≤ ‖γ t‖ := by
        have : ρ ^ 2 ≤ ‖γ t‖ ^ 2 := by rw [← htpρ]; exact hft
        exact (pow_le_pow_iff_left₀ hρ0 (norm_nonneg _) two_ne_zero).1 this
      have hin : inner ℝ (γ t) (γ' t) = 0 := by linarith
      have h1 := hform t (hτρ.trans hge) (hleR t ht)
      have h2 := hspeed t (hτρ.trans hge) (hleR t ht)
      rw [hin] at h1
      have : 0 < κ * ‖γ' t‖ ^ 2 := mul_pos hκ (pow_pos (hv₀.trans_le h2) 2)
      nlinarith) hf0
  have hmono : MonotoneOn (fun s => ‖γ s‖ ^ 2) (Icc tp b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact fun t _ => (hφ t).continuousAt.continuousWithinAt
    · exact fun t _ => (hφ t).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hφ t).deriv]
      exact hrise t (Ioo_subset_Icc_self ht)
  refine ⟨b, htp0.le.trans htpb.le, hbZ.2, fun t ht hlt => ?_⟩
  rcases le_or_gt t tp with h | h
  · exact hL.trans_le (hdip t ⟨ht.1, h⟩)
  · have := hmono ⟨le_rfl, htpb.le⟩ ⟨h.le, ht.2⟩ h.le
    simp only [htpρ] at this
    have := (pow_le_pow_iff_left₀ hρ0 (norm_nonneg _) two_ne_zero).1 this
    linarith

/-- **Cap confinement, backward half**: `capConfine_fwd` for `t ↦ γ (−t)`. Backward in time the
descent is `0 < X′ < δ`, so the bend is asked there. -/
theorem capConfine_bwd {γ γ' γ'' : ℝ → F} {X' X'' : ℝ → ℝ} {p : F}
    {s₀ ρ R₁ τlo κ v₀ C₁ m δ Xmax : ℝ}
    (hm : 0 < m) (hδ0 : 0 < δ) (hκ : 0 < κ) (hv₀ : 0 < v₀) (hρR : ρ < R₁) (hτρ : τlo ≤ ρ)
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hX : ∀ t, HasDerivAt (fun s => ‖γ s + p‖ - s₀) (X' t) t)
    (hX' : ∀ t, HasDerivAt X' (X'' t) t) (h0 : ‖γ 0‖ < ρ)
    (hS : X' 0 ^ 2 < 2 * m * (‖γ 0 + p‖ - s₀)) (hδ : 2 * m * Xmax ≤ δ ^ 2)
    (hmax : ∀ t, ‖γ t‖ ≤ ρ → ‖γ t + p‖ - s₀ ≤ Xmax)
    (hbend : ∀ t, ‖γ t‖ ≤ ρ → 0 < ‖γ t + p‖ - s₀ → 0 < X' t → X' t < δ → m ≤ X'' t)
    (hform : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ →
      κ * ‖γ' t‖ ^ 2 - C₁ * inner ℝ (γ t) (γ' t) ^ 2 ≤ ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t))
    (hspeed : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ → v₀ ≤ ‖γ' t‖)
    (hexit : ∃ T, 0 ≤ T ∧ R₁ ≤ ‖γ (-T)‖) :
    ∃ b, 0 ≤ b ∧ R₁ ≤ ‖γ (-b)‖ ∧ ∀ t ∈ Icc 0 b, ‖γ (-t)‖ < ρ → 0 < ‖γ (-t) + p‖ - s₀ := by
  have hn : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -t) (-1) t := fun t => hasDerivAt_neg t
  refine capConfine_fwd (γ := fun t => γ (-t)) (γ' := fun t => -γ' (-t)) (γ'' := fun t => γ'' (-t))
    (X' := fun t => -X' (-t)) (X'' := fun t => X'' (-t)) (p := p) (s₀ := s₀) hm hδ0 hκ hv₀ hρR hτρ
    (fun t => ((hγ (-t)).scomp t (hn t)).congr_deriv (by simp))
    (fun t => ((hγ' (-t)).scomp t (hn t)).neg.congr_deriv (by simp))
    (fun t => ((hX (-t)).comp t (hn t)).congr_deriv (by ring))
    (fun t => ((hX' (-t)).comp t (hn t)).neg.congr_deriv (by ring))
    (by simpa using h0) (by simpa using hS) hδ (fun t ht => hmax (-t) ht)
    (fun t ht hx h1 h2 => hbend (-t) ht hx (by linarith) (by linarith))
    (fun t h1 h2 => by simpa [inner_neg_right] using hform (-t) h1 h2)
    (fun t h1 h2 => by simpa using hspeed (-t) h1 h2) hexit

/-- **The second derivative of `f` along a curve**: if `γ' = γ'` and `γ'' = a` at `t`, then
`t ↦ Df(γ t)(γ' t)` has derivative `D²f(γ t)(v, v) + Df(γ t) a`. Along a geodesic `a` is the
Christoffel term, which gives `X'' = hessG G f (γ t) v v` in the wiring. -/
theorem hasDerivAt_fderiv_along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : E → E →L[ℝ] ℝ} {D2 : E →L[ℝ] E →L[ℝ] ℝ} {γ γ' : ℝ → E} {t : ℝ} {v a : E}
    (hD : HasFDerivAt D D2 (γ t)) (hγ : HasDerivAt γ v t) (hγ' : HasDerivAt γ' a t)
    (hv : γ' t = v) :
    HasDerivAt (fun s => D (γ s) (γ' s)) (D2 v v + D (γ t) a) t := by
  have h1 := hD.comp_hasDerivAt t hγ
  have := h1.clm_apply hγ'
  simpa [hv, add_comm] using this

/-- **At a first hitting time the derivative is `≥ 0`.** If `f < c` on `(a, b)` and `c ≤ f b`, then
`f′(b) ≥ 0`: every left slope at `b` is `≥ 0`. -/
theorem deriv_nonneg_of_first_hit {f : ℝ → ℝ} {d a b c : ℝ} (hd : HasDerivAt f d b)
    (hab : a < b) (hlt : ∀ t ∈ Ioo a b, f t < c) (hc : c ≤ f b) : 0 ≤ d := by
  have h := hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt (s := Iio b))
  have hIio : Iio b \ {b} = Iio b := sdiff_singleton_eq_self (by simp)
  rw [hIio] at h
  apply ge_of_tendsto h
  filter_upwards [Ioo_mem_nhdsLT hab] with t ht
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith [hlt t ht]) (by linarith [ht.2])

/-- **No return after the exit (C-b).** If `f < c` just before `b`, `c ≤ f b`, and every critical
point of `f` on `[b, T]` at a level `≥ f b` has `f″ > 0` (outside the lens `G = δ`, so
`f = ‖γ‖²` has `f″ = 2‖γ′‖² > 0`), then `c ≤ f` on all of `[b, T]`. -/
theorem no_return {f f' f'' : ℝ → ℝ} {a b T c : ℝ}
    (hf : ∀ t ∈ Icc b T, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc b T, HasDerivAt f' (f'' t) t)
    (hcrit : ∀ t ∈ Icc b T, f b ≤ f t → f' t = 0 → 0 < f'' t) (hab : a < b)
    (hlt : ∀ t ∈ Ioo a b, f t < c) (hc : c ≤ f b) : ∀ t ∈ Icc b T, c ≤ f t := by
  intro t ht
  have hbT : b ≤ T := ht.1.trans ht.2
  have h0 : 0 ≤ f' b := deriv_nonneg_of_first_hit (hf b ⟨le_rfl, hbT⟩) hab hlt hc
  have hnn := deriv_nonneg_of_crit hf hf' hcrit h0
  have hmono : MonotoneOn f (Icc b T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact fun u hu => (hf u hu).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun u hu => (hf u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      rw [(hf u (Ioo_subset_Icc_self hu)).deriv]
      exact hnn u (Ioo_subset_Icc_self hu)
  exact hc.trans (hmono ⟨le_rfl, hbT⟩ ht ht.1)

/-- **`hexit` from the family's exits** (`ShellLaunchSlopeCap3D.capExits_of_class` gives the
squared form `R² + xw / 2 ≤ ‖Φ t‖²`; `capConfine_fwd` takes `R₁ ≤ ‖γ T‖`, `R₁² = R² + xw / 2`). -/
theorem exit_of_sq {E : Type*} [NormedAddCommGroup E] {γ : ℝ → E} {R₁ A : ℝ} (hR₁ : 0 < R₁)
    (hA : R₁ ^ 2 = A)
    (h : ∃ t, 0 ≤ t ∧ A ≤ ‖γ t‖ ^ 2) : ∃ t, 0 ≤ t ∧ R₁ ≤ ‖γ t‖ := by
  obtain ⟨t, ht, hA'⟩ := h
  exact ⟨t, ht, (pow_le_pow_iff_left₀ hR₁.le (norm_nonneg _) two_ne_zero).1 (hA ▸ hA')⟩

end Split

end MathlibExt.Analysis.Scattering.CapConfineDip3D
