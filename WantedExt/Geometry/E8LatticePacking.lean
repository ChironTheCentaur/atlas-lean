/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import WantedExt.Geometry.KeplerConjectureWanted

/-!
# The `E₈` lattice packing has density `π⁴/384`

Source: J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed.,
Chapter 4, Section 8.1 (the lattice `E₈`: minimal norm `2`, determinant `1`, centre density
`1/16`); M. S. Viazovska, *The sphere packing problem in dimension 8*, Ann. of Math. (2) 185
(2017), 991--1015, introduction (`Δ₈ = π⁴/384`, the density of the `E₈` packing).

Densities are those of `WantedExt.Geometry.KeplerConjectureWanted` (open unit balls, the
limit superior of the covered fraction of `B_R(0)`).

* `density_eq_of_isFundamentalCell`: in any dimension, a unit packing `X` that has a fundamental
  cell `C` (its `X`-translates cover the space and meet only once, `C` bounded and measurable)
  has covered fraction tending to `vol(B₁)/vol(C)`, so its density is exactly that ratio. The
  count of centres in a ball is kept as a `tsum` in `ℝ≥0∞`, so no finiteness is needed; cells
  give `vol(B_{R-D}) ≤ N(R)·vol C ≤ vol(B_{R+D})`, and disjoint unit balls give the same count
  against the covered volume.
* `e8`: `E₈ = {x ∈ ℤ⁸ ∪ (ℤ + ½)⁸ : ∑ xᵢ even}` as an additive subgroup of `ℝ⁸`, written in
  doubled coordinates `x = z/2`. `two_le_norm_sq_of_mem_e8` and `norm_e8Root`: minimal norm `√2`.
  `isFundamentalCell_e8Cell`, `volume_e8Cell`, `isAddFundamentalDomain_e8Cell`: the box
  `[0,½) × [0,1)⁶ × [0,2)` is a fundamental domain of `E₈` of volume `1` (covolume `1`).
* `e8Packing = √2 • E₈`, `isPacking_e8Packing`, `density_e8Packing : density e8Packing = π⁴/384`,
  `pi_pow_four_div_384_le_Δ_eight : π⁴/384 ≤ Δ 8`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Metric Filter
open scoped Pointwise
open MathlibExt.Geometry.KeplerConjectureWanted.Geometry.KeplerConjectureProblem

noncomputable section

namespace WantedExt.Geometry.E8LatticePacking

/-! ### Density of a packing with a fundamental cell, in any dimension -/

section General

variable {d : ℕ}

/-- **Fundamental cell of a centre set.** `C` is a measurable set of vectors of norm at most `D`
whose translates `c + C`, `c ∈ X`, cover the space and are pairwise disjoint. -/
structure IsFundamentalCell (X C : Set (E d)) (D : ℝ) : Prop where
  measurableSet : MeasurableSet C
  norm_le : ∀ v ∈ C, ‖v‖ ≤ D
  cover : ∀ y, ∃ c ∈ X, y - c ∈ C
  unique : ∀ c ∈ X, ∀ c' ∈ X, ∀ y, y - c ∈ C → y - c' ∈ C → c = c'

/-- The centre set of a unit packing is countable (its open unit balls are disjoint). -/
theorem isPacking_countable {X : Set (E d)} (hX : IsPacking X) : X.Countable :=
  Set.PairwiseDisjoint.countable_of_isOpen (s := fun x => ball x 1) hX
    (fun _ _ => isOpen_ball) fun x _ => ⟨x, mem_ball_self one_pos⟩

/-- Centres of `X` in the open ball `B_r(0)`. -/
def centersIn (X : Set (E d)) (r : ℝ) : Set (E d) := {c | c ∈ X ∧ ‖c‖ < r}

/-- The number of centres of `X` in `B_r(0)`, as an element of `ℝ≥0∞`. -/
def count (X : Set (E d)) (r : ℝ) : ENNReal := ∑' _c : centersIn X r, (1 : ENNReal)

/-- The union of the open unit balls about the centres. -/
def covered (X : Set (E d)) : Set (E d) := ⋃ x ∈ X, ball x 1

/-- Volume of the open ball of radius `r ≥ 0`. -/
theorem volume_ball_zero [NeZero d] {r : ℝ} (hr : 0 ≤ r) :
    volume (ball (0 : E d) r) = ENNReal.ofReal (r ^ d) * volume (ball (0 : E d) 1) := by
  rw [Measure.addHaar_ball volume 0 hr, finrank_euclideanSpace_fin]

/-- The open unit ball has finite nonzero volume. -/
theorem volume_ball_one_ne_zero : volume (ball (0 : E d) 1) ≠ 0 :=
  (measure_ball_pos volume 0 one_pos).ne'

theorem volume_ball_one_ne_top : volume (ball (0 : E d) 1) ≠ ⊤ :=
  measure_ball_lt_top.ne

/-- **Cells against the count.** Translates of a fundamental cell about the centres in `B_r`
cover `B_{r-D}` and are disjoint inside `B_{r+D}`. -/
theorem volume_ball_sub_le_count_mul {X C : Set (E d)} {D : ℝ} (hX : IsPacking X)
    (hC : IsFundamentalCell X C D) (r : ℝ) :
    volume (ball (0 : E d) (r - D)) ≤ count X r * volume C := by
  have hS : (centersIn X r).Countable := (isPacking_countable hX).mono fun c hc => hc.1
  have hsub : ball (0 : E d) (r - D) ⊆ ⋃ c ∈ centersIn X r, (fun x => x + -c) ⁻¹' C := by
    intro y hy
    obtain ⟨c, hc, hyc⟩ := hC.cover y
    have hD := hC.norm_le _ hyc
    refine Set.mem_biUnion ⟨hc, ?_⟩ (by simpa [sub_eq_add_neg] using hyc)
    rw [mem_ball_zero_iff] at hy
    calc ‖c‖ = ‖y - (y - c)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖y‖ + ‖y - c‖ := norm_sub_le _ _
      _ < (r - D) + D := add_lt_add_of_lt_of_le hy hD
      _ = r := by ring
  calc volume (ball (0 : E d) (r - D))
      ≤ volume (⋃ c ∈ centersIn X r, (fun x => x + -c) ⁻¹' C) := measure_mono hsub
    _ ≤ ∑' c : centersIn X r, volume ((fun x => x + -(c : E d)) ⁻¹' C) :=
        measure_biUnion_le volume hS _
    _ = count X r * volume C := by
        rw [count, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun c => by rw [measure_preimage_add_right, one_mul]

theorem count_mul_le_volume_ball_add {X C : Set (E d)} {D : ℝ} (hX : IsPacking X)
    (hC : IsFundamentalCell X C D) (r : ℝ) :
    count X r * volume C ≤ volume (ball (0 : E d) (r + D)) := by
  have hS : (centersIn X r).Countable := (isPacking_countable hX).mono fun c hc => hc.1
  have hdisj : (centersIn X r).PairwiseDisjoint (fun c => (fun x => x + -c) ⁻¹' C) := by
    intro c hc c' hc' hne
    refine Set.disjoint_left.2 fun y hy hy' => hne ?_
    simp only [Set.mem_preimage, ← sub_eq_add_neg] at hy hy'
    exact hC.unique c hc.1 c' hc'.1 y hy hy'
  have hsub : (⋃ c ∈ centersIn X r, (fun x => x + -c) ⁻¹' C) ⊆ ball (0 : E d) (r + D) := by
    refine Set.iUnion₂_subset fun c hc y hy => ?_
    simp only [Set.mem_preimage, ← sub_eq_add_neg] at hy
    have hD := hC.norm_le _ hy
    rw [mem_ball_zero_iff]
    calc ‖y‖ = ‖(y - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
      _ < D + r := add_lt_add_of_le_of_lt hD hc.2
      _ = r + D := by ring
  calc count X r * volume C
      = ∑' c : centersIn X r, volume ((fun x => x + -(c : E d)) ⁻¹' C) := by
        rw [count, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun c => by rw [measure_preimage_add_right, one_mul]
    _ = volume (⋃ c ∈ centersIn X r, (fun x => x + -c) ⁻¹' C) :=
        (measure_biUnion hS hdisj fun c _ => hC.measurableSet.preimage (measurable_add_const _))
          |>.symm
    _ ≤ volume (ball (0 : E d) (r + D)) := measure_mono hsub

/-- **Balls against the count, below.** The disjoint unit balls about the centres in
`B_{R-1}` lie in the covered part of `B_R`. -/
theorem count_mul_le_volume_covered {X : Set (E d)} (hX : IsPacking X) (R : ℝ) :
    count X (R - 1) * volume (ball (0 : E d) 1) ≤ volume (covered X ∩ ball 0 R) := by
  have hS : (centersIn X (R - 1)).Countable := (isPacking_countable hX).mono fun c hc => hc.1
  have hsub : (⋃ c ∈ centersIn X (R - 1), ball c 1) ⊆ covered X ∩ ball 0 R := by
    refine Set.iUnion₂_subset fun c hc x hx => ⟨Set.mem_biUnion hc.1 hx, ?_⟩
    rw [mem_ball_zero_iff]
    rw [mem_ball, dist_eq_norm] at hx
    calc ‖x‖ = ‖(x - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
      _ < 1 + (R - 1) := add_lt_add hx hc.2
      _ = R := by ring
  have hdisj : (centersIn X (R - 1)).PairwiseDisjoint (fun c => ball c 1) :=
    (show X.PairwiseDisjoint (fun c => ball c 1) from hX).subset fun c hc => hc.1
  calc count X (R - 1) * volume (ball (0 : E d) 1)
      = ∑' c : centersIn X (R - 1), volume (ball (c : E d) 1) := by
        rw [count, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun c => by
          rw [one_mul, Measure.addHaar_ball_center volume (c : E d)]
    _ = volume (⋃ c ∈ centersIn X (R - 1), ball c 1) :=
        (measure_biUnion hS hdisj fun _ _ => measurableSet_ball).symm
    _ ≤ volume (covered X ∩ ball 0 R) := measure_mono hsub

/-- **Balls against the count, above.** Every point of the covered part of `B_R` lies in a unit
ball about a centre in `B_{R+1}`. -/
theorem volume_covered_le_count_mul {X : Set (E d)} (hX : IsPacking X) (R : ℝ) :
    volume (covered X ∩ ball 0 R) ≤ count X (R + 1) * volume (ball (0 : E d) 1) := by
  have hS : (centersIn X (R + 1)).Countable := (isPacking_countable hX).mono fun c hc => hc.1
  have hsub : covered X ∩ ball 0 R ⊆ ⋃ c ∈ centersIn X (R + 1), ball c 1 := by
    rintro x ⟨hx, hxR⟩
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
    refine Set.mem_biUnion ⟨hc, ?_⟩ hxc
    rw [mem_ball_zero_iff] at hxR
    rw [mem_ball, dist_eq_norm] at hxc
    calc ‖c‖ = ‖x - (x - c)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖x‖ + ‖x - c‖ := norm_sub_le _ _
      _ < R + 1 := add_lt_add hxR hxc
  calc volume (covered X ∩ ball 0 R)
      ≤ volume (⋃ c ∈ centersIn X (R + 1), ball c 1) := measure_mono hsub
    _ ≤ ∑' c : centersIn X (R + 1), volume (ball (c : E d) 1) := measure_biUnion_le volume hS _
    _ = count X (R + 1) * volume (ball (0 : E d) 1) := by
        rw [count, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun c => by
          rw [one_mul, Measure.addHaar_ball_center volume (c : E d)]

/-- The covered fraction is the covered volume over `R^d · vol(B₁)` for `R > 0`. -/
theorem coveredFraction_eq [NeZero d] {X : Set (E d)} {R : ℝ} (hR : 0 < R) :
    coveredFraction X R =
      (volume (covered X ∩ ball 0 R)).toReal / (R ^ d * (volume (ball (0 : E d) 1)).toReal) := by
  rw [coveredFraction, volume_ball_zero hR.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR.le d)]
  rfl

/-- **Density of a packing with a fundamental cell.** If the unit packing `X` has a fundamental
cell `C` of volume `V`, then its covered fraction tends to `vol(B₁)/V`, so
`density X = vol(B₁)/V`. -/
theorem density_eq_of_isFundamentalCell [NeZero d] {X C : Set (E d)} {D V : ℝ} (hX : IsPacking X)
    (hC : IsFundamentalCell X C D) (hV : 0 < V) (hCV : volume C = ENNReal.ofReal V) :
    density X = (volume (ball (0 : E d) 1)).toReal / V := by
  set ω := volume (ball (0 : E d) 1)
  set w := ω.toReal
  have hw : 0 < w := ENNReal.toReal_pos volume_ball_one_ne_zero volume_ball_one_ne_top
  have hD : 0 ≤ D := by
    obtain ⟨c, hc, hyc⟩ := hC.cover 0
    exact (norm_nonneg _).trans (hC.norm_le _ hyc)
  set K := 1 + D
  have hK : 0 < K := by unfold K; linarith
  -- upper bound on the covered volume, in reals
  have hup : ∀ R : ℝ, 0 < R →
      (volume (covered X ∩ ball 0 R)).toReal * V ≤ w * ((R + K) ^ d * w) := by
    intro R hR
    have h1 := volume_covered_le_count_mul hX R
    have h2 := count_mul_le_volume_ball_add hX hC (R + 1)
    rw [hCV] at h2
    rw [volume_ball_zero (by linarith : (0 : ℝ) ≤ R + 1 + D)] at h2
    have h3 : volume (covered X ∩ ball 0 R) * ENNReal.ofReal V ≤
        ω * (ENNReal.ofReal ((R + 1 + D) ^ d) * ω) :=
      calc volume (covered X ∩ ball 0 R) * ENNReal.ofReal V
          ≤ count X (R + 1) * ω * ENNReal.ofReal V := by gcongr
        _ = ω * (count X (R + 1) * ENNReal.ofReal V) := by ring
        _ ≤ ω * (ENNReal.ofReal ((R + 1 + D) ^ d) * ω) := by gcongr
    have h4 := ENNReal.toReal_mono (by
      exact ENNReal.mul_ne_top volume_ball_one_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_ball_one_ne_top)) h3
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hV.le,
      ENNReal.toReal_ofReal (pow_nonneg (by linarith : (0 : ℝ) ≤ R + 1 + D) d)] at h4
    have : R + 1 + D = R + K := by unfold K; ring
    rw [this] at h4
    exact h4
  -- lower bound on the covered volume, in reals
  have hlo : ∀ R : ℝ, K ≤ R →
      w * ((R - K) ^ d * w) ≤ (volume (covered X ∩ ball 0 R)).toReal * V := by
    intro R hR
    have h1 := count_mul_le_volume_covered hX R
    have h2 := volume_ball_sub_le_count_mul hX hC (R - 1)
    rw [hCV, volume_ball_zero (by unfold K at hR; linarith : (0 : ℝ) ≤ R - 1 - D)] at h2
    have h3 : ω * (ENNReal.ofReal ((R - 1 - D) ^ d) * ω) ≤
        volume (covered X ∩ ball 0 R) * ENNReal.ofReal V :=
      calc ω * (ENNReal.ofReal ((R - 1 - D) ^ d) * ω)
          ≤ ω * (count X (R - 1) * ENNReal.ofReal V) := by gcongr
        _ = count X (R - 1) * ω * ENNReal.ofReal V := by ring
        _ ≤ volume (covered X ∩ ball 0 R) * ENNReal.ofReal V := by gcongr
    have hfin : volume (covered X ∩ ball 0 R) ≠ ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top |>.ne
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top) h3
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hV.le,
      ENNReal.toReal_ofReal (pow_nonneg (by unfold K at hR; linarith : (0 : ℝ) ≤ R - 1 - D) d)]
      at h4
    have : R - 1 - D = R - K := by unfold K; ring
    rw [this] at h4
    exact h4
  -- squeeze
  have hlim : ∀ s : ℝ, Tendsto (fun R : ℝ => w / V * (1 + s / R) ^ d) atTop (nhds (w / V)) := by
    intro s
    have := (((tendsto_const_nhds (x := s)).div_atTop tendsto_id).const_add 1).pow d
      |>.const_mul (w / V)
    simpa using this
  have hfr : Tendsto (coveredFraction X) atTop (nhds (w / V)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (-K)) (hlim K) ?_ ?_
    · filter_upwards [eventually_ge_atTop K] with R hR
      have hR0 : 0 < R := hK.trans_le hR
      rw [coveredFraction_eq hR0, le_div_iff₀ (by positivity)]
      have h := hlo R hR
      have e : w / V * (1 + -K / R) ^ d * (R ^ d * w) * V = w * ((R - K) ^ d * w) := by
        rw [show 1 + -K / R = (R - K) / R by field_simp; ring, div_pow]
        field_simp
      nlinarith [e]
    · filter_upwards [eventually_gt_atTop 0] with R hR0
      rw [coveredFraction_eq hR0, div_le_iff₀ (by positivity)]
      have h := hup R hR0
      have e : w / V * (1 + K / R) ^ d * (R ^ d * w) * V = w * ((R + K) ^ d * w) := by
        rw [show 1 + K / R = (R + K) / R by field_simp, div_pow]
        field_simp
      nlinarith [e]
  exact hfr.limsup_eq

/-- Every covered fraction lies in `[0, 1]`. -/
theorem coveredFraction_mem_Icc (X : Set (E d)) (R : ℝ) : coveredFraction X R ∈ Set.Icc 0 1 := by
  refine ⟨div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  refine div_le_one_of_le₀ ?_ ENNReal.toReal_nonneg
  exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)

/-- Every density is at most `1`. -/
theorem density_le_one (X : Set (E d)) : density X ≤ 1 :=
  limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun R => (coveredFraction_mem_Icc X R).1)
    (Eventually.of_forall fun R => (coveredFraction_mem_Icc X R).2)

/-- The densities of packings are bounded above, so `Δ d` is a genuine supremum. -/
theorem bddAbove_densities :
    BddAbove {δ : ℝ | ∃ X : Set (E d), IsPacking X ∧ density X = δ} :=
  ⟨1, fun _ ⟨X, _, hX⟩ => hX ▸ density_le_one X⟩

/-- A packing's density is at most `Δ d`. -/
theorem density_le_Δ {X : Set (E d)} (hX : IsPacking X) : density X ≤ Δ d :=
  le_csSup bddAbove_densities ⟨X, hX, rfl⟩

/-- **Scaling a fundamental cell.** If `C` is a fundamental cell of `L` with bound `D`, then
`a • C` is one of `a • L` with bound `a · D`, for `a > 0`. -/
theorem IsFundamentalCell.smul {L C : Set (E d)} {D : ℝ} (hC : IsFundamentalCell L C D)
    {a : ℝ} (ha : 0 < a) : IsFundamentalCell (a • L) (a • C) (a * D) where
  measurableSet := hC.measurableSet.const_smul₀ a
  norm_le := by
    rintro _ ⟨v, hv, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left (hC.norm_le v hv) ha.le
  cover := by
    intro y
    obtain ⟨c, hc, hyc⟩ := hC.cover (a⁻¹ • y)
    refine ⟨a • c, Set.smul_mem_smul_set hc, ⟨a⁻¹ • y - c, hyc, ?_⟩⟩
    change a • (a⁻¹ • y - c) = y - a • c
    rw [smul_sub, smul_inv_smul₀ ha.ne']
  unique := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ y ⟨u, hu, hyu⟩ ⟨u', hu', hyu'⟩
    change a • u = y - a • c at hyu
    change a • u' = y - a • c' at hyu'
    have e1 : a⁻¹ • y - c = u := by
      rw [← (smul_right_injective (E d) ha.ne').eq_iff, smul_sub, smul_inv_smul₀ ha.ne', hyu]
    have e2 : a⁻¹ • y - c' = u' := by
      rw [← (smul_right_injective (E d) ha.ne').eq_iff, smul_sub, smul_inv_smul₀ ha.ne', hyu']
    rw [hC.unique c hc c' hc' (a⁻¹ • y) (e1 ▸ hu) (e2 ▸ hu')]

end General

/-! ### The lattice `E₈` -/

/-- **Short vectors of the even sublattice.** A nonzero `z ∈ ℤ⁸` with every coordinate even and
coordinate sum divisible by `4` has `∑ zᵢ² ≥ 8`. -/
theorem eight_le_sum_sq_of_even {z : Fin 8 → ℤ} (hz : z ≠ 0) (he : ∀ i, Even (z i))
    (h4 : 4 ∣ ∑ i, z i) : 8 ≤ ∑ i, z i ^ 2 := by
  choose w hw using he
  have hzw : ∀ i, z i = 2 * w i := fun i => by rw [hw i]; ring
  have hsw : ∑ i, z i = 2 * ∑ i, w i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hzw i
  have hsq : ∑ i, z i ^ 2 = 4 * ∑ i, w i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hzw i]; ring
  have hev : Even (∑ i, w i) := by
    obtain ⟨k, hk⟩ := h4
    exact ⟨k, by omega⟩
  have hsq2 : Even (∑ i, w i ^ 2) := by
    have h : ∑ i, w i ^ 2 = ∑ i, w i + ∑ i, w i * (w i - 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h]
    exact hev.add (Finset.even_sum _ fun i _ => Int.even_mul_pred_self (w i))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
  replace hj : w j ≠ 0 := by
    intro h; apply hj; simp [hzw j, h]
  have h1 : 1 ≤ ∑ i, w i ^ 2 :=
    calc (1 : ℤ) ≤ w j ^ 2 := by
          have : 0 < w j ^ 2 := by positivity
          omega
      _ ≤ ∑ i, w i ^ 2 :=
          Finset.single_le_sum (f := fun i => w i ^ 2) (fun i _ => sq_nonneg (w i))
            (Finset.mem_univ j)
  obtain ⟨k, hk⟩ := hsq2
  omega

/-- A `z ∈ ℤ⁸` with every coordinate odd has `∑ zᵢ² ≥ 8`. -/
theorem eight_le_sum_sq_of_odd {z : Fin 8 → ℤ} (ho : ∀ i, Odd (z i)) : 8 ≤ ∑ i, z i ^ 2 := by
  have h : ∀ i, 1 ≤ z i ^ 2 := fun i => by
    obtain ⟨k, hk⟩ := ho i
    have : 0 ≤ k * (k + 1) := by
      rcases le_or_gt 0 k with h | h <;> nlinarith
    rw [hk]; nlinarith
  calc (8 : ℤ) = ∑ _i : Fin 8, 1 := by simp
    _ ≤ ∑ i, z i ^ 2 := Finset.sum_le_sum fun i _ => h i

/-- **The `E₈` condition in doubled coordinates.** `z ∈ ℤ⁸` has all coordinates of one parity and
coordinate sum divisible by `4`; then `x = z/2` lies in `ℤ⁸ ∪ (ℤ + ½)⁸` with `∑ xᵢ` even. -/
def E8Doubled (z : Fin 8 → ℤ) : Prop := (∀ i, Even (z i - z 0)) ∧ 4 ∣ ∑ i, z i

/-- **The lattice `E₈`.** The points `x ∈ ℝ⁸` whose coordinates are all integers or all in
`ℤ + ½`, with even coordinate sum (Conway–Sloane, Chapter 4, (98)), in doubled coordinates
`x = z/2`. -/
def e8Set : Set (E 8) := {x | ∃ z : Fin 8 → ℤ, E8Doubled z ∧ ∀ i, x i = z i / 2}

theorem zero_mem_e8Set : (0 : E 8) ∈ e8Set :=
  ⟨0, ⟨fun _ => by simp, by simp⟩, fun _ => by simp⟩

theorem add_mem_e8Set {x y : E 8} (hx : x ∈ e8Set) (hy : y ∈ e8Set) : x + y ∈ e8Set := by
  obtain ⟨z, ⟨hp, hs⟩, hz⟩ := hx
  obtain ⟨z', ⟨hp', hs'⟩, hz'⟩ := hy
  refine ⟨z + z', ⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · have := (hp i).add (hp' i)
    simp only [Pi.add_apply]
    convert this using 1; ring
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact dvd_add hs hs'
  · simp [PiLp.add_apply, hz i, hz' i]; ring

theorem neg_mem_e8Set {x : E 8} (hx : x ∈ e8Set) : -x ∈ e8Set := by
  obtain ⟨z, ⟨hp, hs⟩, hz⟩ := hx
  refine ⟨-z, ⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · have := (hp i).neg
    simp only [Pi.neg_apply]
    convert this using 1; ring
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    exact (dvd_neg).2 hs
  · simp [PiLp.neg_apply, hz i]; ring

/-- **`E₈` as an additive subgroup of `ℝ⁸`.** -/
def e8 : AddSubgroup (E 8) where
  carrier := e8Set
  zero_mem' := zero_mem_e8Set
  add_mem' := add_mem_e8Set
  neg_mem' := neg_mem_e8Set

theorem mem_e8 {x : E 8} : x ∈ e8 ↔ ∃ z : Fin 8 → ℤ, E8Doubled z ∧ ∀ i, x i = z i / 2 :=
  Iff.rfl

/-- **`E₈` in the textbook form** (Conway–Sloane, Chapter 4, (98)): all coordinates integers or
all in `ℤ + ½`, and the coordinate sum even. -/
theorem mem_e8_iff {x : E 8} : x ∈ e8 ↔
    ((∀ i, ∃ m : ℤ, x i = m) ∨ (∀ i, ∃ m : ℤ, x i = m + 1 / 2)) ∧
      ∃ m : ℤ, ∑ i, x i = 2 * m := by
  constructor
  · rintro ⟨z, ⟨hp, hs⟩, hz⟩
    obtain ⟨q, hq⟩ := hs
    refine ⟨?_, ⟨q, ?_⟩⟩
    · rcases Int.even_or_odd (z 0) with h0 | h0
      · refine Or.inl fun i => ?_
        obtain ⟨m, hm⟩ := (hp i).add h0
        refine ⟨m, ?_⟩
        rw [hz i, show z i = m + m by simpa using hm]
        push_cast; ring
      · refine Or.inr fun i => ?_
        obtain ⟨m, hm⟩ := (hp i).add_odd h0
        refine ⟨m, ?_⟩
        rw [hz i, show z i = 2 * m + 1 by simpa using hm]
        push_cast; ring
    · have : ∑ i, x i = ((∑ i, z i : ℤ) : ℝ) / 2 := by
        push_cast; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => hz i
      rw [this, hq]; push_cast; ring
  · rintro ⟨h | h, ⟨q, hq⟩⟩
    · choose m hm using h
      refine ⟨fun i => 2 * m i, ⟨fun i => ⟨m i - m 0, by ring⟩, ⟨q, ?_⟩⟩, fun i => ?_⟩
      · have : ((∑ i, m i : ℤ) : ℝ) = ((2 * q : ℤ) : ℝ) := by
          push_cast; rw [← hq]; exact Finset.sum_congr rfl fun i _ => (hm i).symm
        have h2 : ∑ i, m i = 2 * q := by exact_mod_cast this
        rw [← Finset.mul_sum, h2]; ring
      · rw [hm i]; push_cast; ring
    · choose m hm using h
      refine ⟨fun i => 2 * m i + 1, ⟨fun i => ⟨m i - m 0, by ring⟩, ⟨q, ?_⟩⟩, fun i => ?_⟩
      · have : ((∑ i, m i : ℤ) : ℝ) = ((2 * q - 4 : ℤ) : ℝ) := by
          push_cast
          have e : ∑ i, x i = ∑ i, ((m i : ℝ) + 1 / 2) := Finset.sum_congr rfl fun i _ => hm i
          rw [Finset.sum_add_distrib] at e
          simp at e
          linarith
        have h2 : ∑ i, m i = 2 * q - 4 := by exact_mod_cast this
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, h2]; simp; ring
      · rw [hm i]; push_cast; ring

/-- `‖x‖² = (∑ zᵢ²)/4` in doubled coordinates. -/
theorem norm_sq_eq {x : E 8} {z : Fin 8 → ℤ} (hz : ∀ i, x i = z i / 2) :
    ‖x‖ ^ 2 = ((∑ i, z i ^ 2 : ℤ) : ℝ) / 4 := by
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, hz i]; ring

/-- **Minimal norm of `E₈`.** Every nonzero vector of `E₈` has `‖x‖² ≥ 2`. -/
theorem two_le_norm_sq_of_mem_e8 {x : E 8} (hx : x ∈ e8) (hne : x ≠ 0) : 2 ≤ ‖x‖ ^ 2 := by
  obtain ⟨z, ⟨hp, hs⟩, hz⟩ := hx
  rw [norm_sq_eq hz]
  have hz0 : z ≠ 0 := by
    rintro rfl
    apply hne
    ext i
    simp [hz i]
  have h8 : 8 ≤ ∑ i, z i ^ 2 := by
    rcases Int.even_or_odd (z 0) with h0 | h0
    · refine eight_le_sum_sq_of_even hz0 (fun i => ?_) hs
      have := (hp i).add h0
      simpa using this
    · refine eight_le_sum_sq_of_odd fun i => ?_
      have := (hp i).add_odd h0
      simpa using this
  have : (8 : ℝ) ≤ ((∑ i, z i ^ 2 : ℤ) : ℝ) := by exact_mod_cast h8
  linarith

/-- Distinct points of `E₈` are at distance at least `√2`. -/
theorem sqrt_two_le_norm_of_mem_e8 {x : E 8} (hx : x ∈ e8) (hne : x ≠ 0) :
    Real.sqrt 2 ≤ ‖x‖ := by
  rw [show ‖x‖ = Real.sqrt (‖x‖ ^ 2) from (Real.sqrt_sq (norm_nonneg x)).symm]
  exact Real.sqrt_le_sqrt (two_le_norm_sq_of_mem_e8 hx hne)

/-- **A root of `E₈`.** The vector `e₀ + e₁`. -/
def e8Root : E 8 := WithLp.toLp 2 (fun i => if i = 0 ∨ i = 1 then 1 else 0)

theorem e8Root_mem : e8Root ∈ e8 := by
  refine ⟨fun i => if i = 0 ∨ i = 1 then 2 else 0, ⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · fin_cases i <;> decide
  · simp only [Fin.sum_univ_eight]
    decide
  · fin_cases i <;> simp [e8Root]

/-- The minimal norm `√2` is attained. -/
theorem norm_e8Root : ‖e8Root‖ = Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  rw [Fin.sum_univ_eight]
  simp [e8Root]
  norm_num

/-- `E₈` has minimal norm exactly `√2`. -/
theorem e8_minimal_norm :
    (∀ x ∈ e8, x ≠ 0 → Real.sqrt 2 ≤ ‖x‖) ∧ ∃ x ∈ e8, x ≠ 0 ∧ ‖x‖ = Real.sqrt 2 :=
  ⟨fun _ hx hne => sqrt_two_le_norm_of_mem_e8 hx hne,
    e8Root, e8Root_mem, fun h => by
      have := norm_e8Root; rw [h, norm_zero] at this
      exact absurd this.symm (by positivity), norm_e8Root⟩

/-! ### A fundamental cell of `E₈` of volume `1` -/

/-- Side lengths of the cell `[0,½) × [0,1)⁶ × [0,2)`. -/
def e8Side (i : Fin 8) : ℝ := if i = 0 then 1 / 2 else if i = 7 then 2 else 1

/-- **The cell `[0,½) × [0,1)⁶ × [0,2)`**, a fundamental domain of `E₈`. -/
def e8Cell : Set (E 8) := {v | ∀ i, v i ∈ Set.Ico (0 : ℝ) (e8Side i)}

theorem e8Cell_eq : e8Cell = (WithLp.ofLp (p := 2) (V := Fin 8 → ℝ)) ⁻¹'
    Set.pi Set.univ (fun i => Set.Ico (0 : ℝ) (e8Side i)) := by
  ext v
  simp [e8Cell]

theorem measurableSet_e8Cell : MeasurableSet e8Cell := by
  rw [e8Cell_eq]
  exact (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (Fin 8)).measurable

/-- **Covolume of `E₈`.** The cell has volume `1`. -/
theorem volume_e8Cell : volume e8Cell = 1 := by
  rw [e8Cell_eq, (PiLp.volume_preserving_ofLp (Fin 8)).measure_preimage
    (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico).nullMeasurableSet]
  simp only [volume_pi_pi, Real.volume_Ico, sub_zero, Fin.prod_univ_eight, e8Side]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  simp only [ENNReal.ofReal_one, mul_one]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The cell lies in `closedBall 0 4`. -/
theorem norm_le_four_of_mem_e8Cell {v : E 8} (hv : v ∈ e8Cell) : ‖v‖ ≤ 4 := by
  rw [EuclideanSpace.norm_eq]
  have h : ∀ i, ‖v i‖ ^ 2 ≤ e8Side i ^ 2 := by
    intro i
    obtain ⟨h0, h1⟩ := hv i
    rw [Real.norm_eq_abs, sq_abs]
    have : 0 ≤ e8Side i := by unfold e8Side; split_ifs <;> norm_num
    nlinarith
  have hs : ∑ i, ‖v i‖ ^ 2 ≤ 16 := by
    calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, e8Side i ^ 2 := Finset.sum_le_sum fun i _ => h i
      _ ≤ 16 := by simp [Fin.sum_univ_eight, e8Side]; norm_num
  rw [Real.sqrt_le_left (by norm_num)]
  linarith

/-- **The `E₈`-translates of the cell cover `ℝ⁸`.** In doubled coordinates: `z₀ = ⌊2y₀⌋` fixes
the parity `e`, coordinates `1, …, 6` are `2⌊yᵢ - e/2⌋ + e`, and `z₇` is chosen in the right
class mod `4`. -/
theorem exists_e8_sub_mem_e8Cell (y : E 8) : ∃ c ∈ e8, y - c ∈ e8Cell := by
  set n : ℤ := ⌊2 * y 0⌋
  set e : ℤ := n % 2
  have he : e = 0 ∨ e = 1 := by omega
  have hne : n = e + 2 * (n / 2) := by omega
  set a : Fin 8 → ℤ := fun i => 2 * ⌊y i - e / 2⌋ + e
  set s : ℤ := n + a 1 + a 2 + a 3 + a 4 + a 5 + a 6
  set k : ℤ := ⌊(y 7 + s / 2) / 2⌋
  set z : Fin 8 → ℤ := ![n, a 1, a 2, a 3, a 4, a 5, a 6, -s + 4 * k]
  refine ⟨WithLp.toLp 2 (fun i => (z i : ℝ) / 2), ⟨z, ⟨fun i => ?_, ?_⟩, fun i => rfl⟩, ?_⟩
  · have ha : ∀ j, Even (a j - n) := fun j => ⟨⌊y j - e / 2⌋ - n / 2, by simp only [a]; omega⟩
    fin_cases i
    · simp [z]
    · exact ha 1
    · exact ha 2
    · exact ha 3
    · exact ha 4
    · exact ha 5
    · exact ha 6
    · refine ⟨-(s + n) / 2 + 2 * k, ?_⟩
      simp only [z, s, a]
      simp
      omega
  · refine ⟨k, ?_⟩
    simp [Fin.sum_univ_eight, z, s]
    ring
  · have hfl : ∀ t : ℝ, t - ⌊t⌋ ∈ Set.Ico (0 : ℝ) 1 := fun t =>
      ⟨sub_nonneg.2 (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
    have hmid : ∀ j, y j - (a j : ℝ) / 2 ∈ Set.Ico (0 : ℝ) 1 := fun j => by
      have := hfl (y j - e / 2)
      have e2 : y j - (a j : ℝ) / 2 = y j - e / 2 - ⌊y j - e / 2⌋ := by
        simp only [a]; push_cast; ring
      rw [e2]; exact this
    intro i
    change y i - (z i : ℝ) / 2 ∈ Set.Ico 0 (e8Side i)
    fin_cases i
    · have h1 : (n : ℝ) ≤ 2 * y 0 := Int.floor_le _
      have h2 : 2 * y 0 < n + 1 := Int.lt_floor_add_one _
      simp only [z, e8Side]
      simp
      constructor <;> linarith
    · simpa [z, e8Side] using hmid 1
    · simpa [z, e8Side] using hmid 2
    · simpa [z, e8Side] using hmid 3
    · simpa [z, e8Side] using hmid 4
    · simpa [z, e8Side] using hmid 5
    · simpa [z, e8Side] using hmid 6
    · have hk1 : (k : ℝ) ≤ (y 7 + s / 2) / 2 := Int.floor_le _
      have hk2 : (y 7 + s / 2) / 2 < k + 1 := Int.lt_floor_add_one _
      simp only [z, e8Side]
      simp
      constructor <;> linarith

/-- **The translates of the cell are disjoint.** Two points of `E₈` whose cells share a point
are equal: their difference `w/2` has `|w₀| < 1`, so it is integral, then `|wᵢ| < 2` kills
coordinates `1, …, 6`, and `|w₇| < 4` with `4 ∣ ∑ w` kills the last. -/
theorem e8_eq_of_sub_mem_e8Cell {c c' : E 8} (hc : c ∈ e8) (hc' : c' ∈ e8) {y : E 8}
    (hy : y - c ∈ e8Cell) (hy' : y - c' ∈ e8Cell) : c = c' := by
  obtain ⟨z, ⟨hp, hs⟩, hz⟩ := hc
  obtain ⟨z', ⟨hp', hs'⟩, hz'⟩ := hc'
  set w : Fin 8 → ℤ := z - z'
  -- coordinate bounds: |w i| < 2 * side i
  have hb : ∀ i, |(w i : ℝ)| < 2 * e8Side i := by
    intro i
    have h1 := hy i
    have h2 := hy' i
    simp only [PiLp.sub_apply, Set.mem_Ico] at h1 h2
    have : (w i : ℝ) = 2 * ((y i - c' i) - (y i - c i)) := by
      simp only [w, Pi.sub_apply, Int.cast_sub, hz i, hz' i]; ring
    rw [this, abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hbi : ∀ i, |w i| < 2 * (if i = 0 then 1 else if i = 7 then 4 else 2) / 2 := by
    intro i
    have := hb i
    have hcast : (2 * e8Side i : ℝ) =
        (((2 * (if i = 0 then 1 else if i = 7 then 4 else 2) / 2 : ℤ)) : ℝ) := by
      unfold e8Side; split_ifs <;> norm_num
    rw [hcast, ← Int.cast_abs] at this
    exact_mod_cast this
  have hpw : ∀ i, Even (w i - w 0) := fun i => by
    have := (hp i).sub (hp' i)
    simp only [w, Pi.sub_apply]
    convert this using 1; ring
  have hsw : 4 ∣ ∑ i, w i := by
    simp only [w, Pi.sub_apply, Finset.sum_sub_distrib]
    exact dvd_sub hs hs'
  have h0 : w 0 = 0 := by
    have : |w 0| < 1 := by simpa using hbi 0
    rw [abs_lt] at this
    omega
  have hmid : ∀ i, i ≠ 0 → i ≠ 7 → w i = 0 := by
    intro i hi0 hi7
    have := hbi i
    simp only [hi0, hi7, ite_false] at this
    obtain ⟨m, hm⟩ := hpw i
    rw [h0] at hm
    rw [abs_lt] at this
    omega
  have h7 : w 7 = 0 := by
    have : |w 7| < 4 := by simpa using hbi 7
    obtain ⟨m, hm⟩ := hpw 7
    rw [h0] at hm
    rw [Fin.sum_univ_eight, h0, hmid 1 (by decide) (by decide), hmid 2 (by decide) (by decide),
      hmid 3 (by decide) (by decide), hmid 4 (by decide) (by decide),
      hmid 5 (by decide) (by decide), hmid 6 (by decide) (by decide)] at hsw
    rw [abs_lt] at this
    obtain ⟨q, hq⟩ := hsw
    omega
  have hw : ∀ i, w i = 0 := by
    intro i
    by_cases hi0 : i = 0
    · rw [hi0]; exact h0
    by_cases hi7 : i = 7
    · rw [hi7]; exact h7
    exact hmid i hi0 hi7
  ext i
  have := hw i
  simp only [w, Pi.sub_apply, sub_eq_zero] at this
  rw [hz i, hz' i, this]

/-- **`e8Cell` is a fundamental cell of `E₈`.** -/
theorem isFundamentalCell_e8Cell : IsFundamentalCell (e8 : Set (E 8)) e8Cell 4 where
  measurableSet := measurableSet_e8Cell
  norm_le := fun _ hv => norm_le_four_of_mem_e8Cell hv
  cover := exists_e8_sub_mem_e8Cell
  unique := fun _ hc _ hc' _ hy hy' => e8_eq_of_sub_mem_e8Cell hc hc' hy hy'

/-- **`e8Cell` is a fundamental domain of `E₈` acting by translation** (Mathlib's notion), of
volume `1`: `E₈` has covolume `1`. -/
theorem isAddFundamentalDomain_e8Cell : IsAddFundamentalDomain e8 e8Cell volume where
  nullMeasurableSet := measurableSet_e8Cell.nullMeasurableSet
  ae_covers := Eventually.of_forall fun y => by
    obtain ⟨c, hc, hyc⟩ := exists_e8_sub_mem_e8Cell y
    exact ⟨⟨-c, neg_mem hc⟩, by simpa [sub_eq_neg_add] using hyc⟩
  aedisjoint := by
    intro g g' hne
    refine Disjoint.aedisjoint (Set.disjoint_left.2 fun y hy hy' => hne ?_)
    rw [Set.mem_vadd_set_iff_neg_vadd_mem] at hy hy'
    have h1 : y - (g : E 8) ∈ e8Cell := by
      convert hy using 1; rw [sub_eq_neg_add]; rfl
    have h2 : y - (g' : E 8) ∈ e8Cell := by
      convert hy' using 1; rw [sub_eq_neg_add]; rfl
    exact Subtype.ext (e8_eq_of_sub_mem_e8Cell g.2 g'.2 h1 h2)

/-! ### The `E₈` packing -/

/-- **The `E₈` packing.** Unit balls about the points of `√2 · E₈` (minimal distance `2`). -/
def e8Packing : Set (E 8) := Real.sqrt 2 • (e8 : Set (E 8))

/-- The `E₈` packing is a unit packing. -/
theorem isPacking_e8Packing : IsPacking e8Packing := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  refine ball_disjoint_ball ?_
  have hxy : x - y ≠ 0 := sub_ne_zero.2 fun h => hne (by rw [h])
  have h := sqrt_two_le_norm_of_mem_e8 (sub_mem hx hy) hxy
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  calc (1 : ℝ) + 1 = Real.sqrt 2 * Real.sqrt 2 := by
        rw [Real.mul_self_sqrt (by norm_num)]; norm_num
    _ ≤ Real.sqrt 2 * ‖x - y‖ := by gcongr

/-- The unit ball of `ℝ⁸` has volume `π⁴/24`. -/
theorem volume_ball_one_eight :
    (volume (ball (0 : E 8) 1)).toReal = Real.pi ^ 4 / 24 := by
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]
  have hg : Real.Gamma ((8 : ℕ) / 2 + 1) = 24 := by
    rw [show ((8 : ℕ) : ℝ) / 2 + 1 = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hs : Real.sqrt Real.pi ^ 8 = Real.pi ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  rw [hg, hs]

/-- **The `E₈` packing has density `π⁴/384`.** -/
theorem density_e8Packing : density e8Packing = Real.pi ^ 4 / 384 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hcell := isFundamentalCell_e8Cell.smul hs
  have hvol : volume (Real.sqrt 2 • e8Cell) = ENNReal.ofReal 16 := by
    rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, volume_e8Cell, mul_one]
    congr 1
    rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [density_eq_of_isFundamentalCell isPacking_e8Packing hcell (by norm_num) hvol,
    volume_ball_one_eight]
  ring

/-- **Lower bound for `Δ 8`.** The optimal packing density of `ℝ⁸` is at least `π⁴/384`, the
density of the `E₈` packing. -/
theorem pi_pow_four_div_384_le_Δ_eight : Real.pi ^ 4 / 384 ≤ Δ 8 :=
  density_e8Packing ▸ density_le_Δ isPacking_e8Packing

end WantedExt.Geometry.E8LatticePacking
