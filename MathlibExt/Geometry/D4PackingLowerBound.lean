/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDensityFour

/-!
# The `D₄` packing has density `π²/16`

Source: D. de Laat, F. M. de Oliveira Filho and F. Vallentin, *Upper bounds for packings of
spheres of several radii*, Forum of Mathematics, Sigma 2 (2014), Table 1 (center-density lower
bound `1/8` in dimension four, attained by `D₄`); J. H. Conway and N. J. A. Sloane, *Sphere
Packings, Lattices and Groups*, Chapter 4, Section 7.2 (the checkerboard lattice `D₄`).

`D₄ = {z ∈ ℤ⁴ : z₀ + z₁ + z₂ + z₃ even}` has minimal distance `√2`, so the balls of radius
`√2/2` about its points form a packing. Its upper density is at least `π²/16`, so the
sphere-packing density of `ℝ⁴` is at least `π²/16`.

The count is the reverse of the fundamental-domain count for periodic packings: the
translates `c + C`, `c ∈ D₄`, of the box `C = [0,1)³ × [0,2)` (volume `2`, contained in
`closedBall 0 3`) cover `ℝ⁴`, so `vol B(p, R - √2/2 - 3) ≤ 2 · #(D₄ ∩ B(p, R - √2/2))`, while
the disjoint balls about those points lie in `B(p, R)`. The count is kept as a `tsum` in
`ℝ≥0∞`, so no finiteness argument is needed.

* `d4_two_le_sum_sq`: a nonzero `z ∈ ℤ⁴` with even coordinate sum has `∑ zᵢ² ≥ 2`.
* `d4Packing`: the `D₄` packing of radius `√2/2`.
* `exists_d4_sub_mem_cell`: every point lies in `c + C` for some `c ∈ D₄`.
* `finiteRadiusDensity_d4_ge`: the density in every ball `B(p, R)`, `R ≥ √2/2 + 3`, is at
  least `π²/16 · (1 - (√2/2 + 3)/R)⁴`.
* `upperDensity_d4Packing_ge`, `pi_sq_div_sixteen_le_spherePackingDensity4`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Metric
open MathlibExt.Geometry.SpherePackingDensityFourWanted

noncomputable section

namespace MathlibExt.Geometry.D4PackingLowerBound

/-- **Short vectors of `D₄`.** A nonzero integer vector in `ℤ⁴` with even coordinate sum has
squared length at least `2`. -/
theorem d4_two_le_sum_sq (w : Fin 4 → ℤ) (hw : w ≠ 0) (he : Even (∑ i, w i)) :
    2 ≤ ∑ i, w i ^ 2 := by
  have hsq : Even (∑ i, w i ^ 2) := by
    have h : ∑ i, w i ^ 2 = ∑ i, w i + ∑ i, w i * (w i - 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h]
    refine he.add (Finset.even_sum _ fun i _ => ?_)
    exact Int.even_mul_pred_self (w i)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
  replace hj : w j ≠ 0 := hj
  have h1 : 1 ≤ ∑ i, w i ^ 2 := by
    calc (1 : ℤ) ≤ w j ^ 2 := by
          have : 0 < w j ^ 2 := by positivity
          omega
      _ ≤ ∑ i, w i ^ 2 :=
          Finset.single_le_sum (f := fun i => w i ^ 2) (fun i _ => sq_nonneg (w i))
            (Finset.mem_univ j)
  obtain ⟨k, hk⟩ := hsq
  omega

/-- **The checkerboard lattice `D₄`.** The points of `ℝ⁴` with integer coordinates whose sum
is even. -/
def d4Set : Set Space :=
  {x | ∃ z : Fin 4 → ℤ, Even (∑ i, z i) ∧ ∀ i, x i = z i}

/-- **The packing radius of `D₄`.** -/
def d4Radius : ℝ := Real.sqrt 2 / 2

/-- The packing radius `√2/2` is positive. -/
theorem d4Radius_pos : 0 < d4Radius := by
  unfold d4Radius; positivity

/-- **Minimal distance of `D₄`.** Distinct points of `D₄` are at distance at least `√2`. -/
theorem sqrt_two_le_dist {x y : Space} (hx : x ∈ d4Set) (hy : y ∈ d4Set) (hne : x ≠ y) :
    Real.sqrt 2 ≤ dist x y := by
  obtain ⟨zx, hzx, hx⟩ := hx
  obtain ⟨zy, hzy, hy⟩ := hy
  have hw : zx - zy ≠ 0 := by
    intro h
    apply hne
    ext i
    have : zx i = zy i := by
      have := congrFun h i
      simpa [sub_eq_zero] using this
    rw [hx i, hy i, this]
  have he : Even (∑ i, (zx - zy) i) := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    exact hzx.sub hzy
  have h2 := d4_two_le_sum_sq _ hw he
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  have hcast : (∑ i, dist (x i) (y i) ^ 2) = ((∑ i, (zx - zy) i ^ 2 : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.dist_eq, sq_abs, hx i, hy i, Pi.sub_apply]
    push_cast
    rfl
  rw [hcast]
  exact_mod_cast h2

/-- **The `D₄` packing.** Balls of radius `√2/2` about the points of `D₄`. -/
def d4Packing : Packing where
  radius := d4Radius
  radius_pos := d4Radius_pos
  centers := d4Set
  interior_disjoint := by
    intro x hx y hy hne
    refine Set.disjoint_left.2 fun v hvx hvy => ?_
    have h := sqrt_two_le_dist hx hy hne
    rw [mem_ball] at hvx hvy
    have : dist x y < Real.sqrt 2 := by
      calc dist x y ≤ dist v x + dist v y := dist_triangle_left x y v
        _ < d4Radius + d4Radius := add_lt_add hvx hvy
        _ = Real.sqrt 2 := by unfold d4Radius; ring
    linarith

/-- Side lengths of the cell `C = [0,1)³ × [0,2)`. -/
def cellSide (i : Fin 4) : ℝ := if i = 3 then 2 else 1

/-- **The cell `C = [0,1)³ × [0,2)`.** Its `D₄`-translates cover `ℝ⁴`. -/
def cell : Set Space := {v | ∀ i, v i ∈ Set.Ico (0 : ℝ) (cellSide i)}

/-- The cell is the preimage of a product of half-open intervals. -/
theorem cell_eq : cell = (WithLp.ofLp (p := 2) (V := Fin 4 → ℝ)) ⁻¹'
    Set.pi Set.univ (fun i => Set.Ico (0 : ℝ) (cellSide i)) := by
  ext v
  simp [cell]

/-- The cell is measurable. -/
theorem measurableSet_cell : MeasurableSet cell := by
  rw [cell_eq]
  exact (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (Fin 4)).measurable

/-- The cell `[0,1)³ × [0,2)` has volume `2`, the covolume of `D₄`. -/
theorem volume_cell : volume cell = 2 := by
  rw [cell_eq, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico).nullMeasurableSet]
  simp [volume_pi_pi, Real.volume_Ico, Fin.prod_univ_four, cellSide]

/-- The cell lies in `closedBall 0 3` (its points have norm `< √7`). -/
theorem norm_le_three_of_mem_cell {v : Space} (hv : v ∈ cell) : ‖v‖ ≤ 3 := by
  rw [EuclideanSpace.norm_eq]
  have h : ∀ i, ‖v i‖ ^ 2 ≤ cellSide i ^ 2 := by
    intro i
    obtain ⟨h0, h1⟩ := hv i
    rw [Real.norm_eq_abs, sq_abs]
    have : 0 ≤ cellSide i := by unfold cellSide; split_ifs <;> norm_num
    nlinarith
  have hs : ∑ i, ‖v i‖ ^ 2 ≤ 9 := by
    calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, cellSide i ^ 2 := Finset.sum_le_sum fun i _ => h i
      _ ≤ 9 := by simp [Fin.sum_univ_four, cellSide]; norm_num
  rw [Real.sqrt_le_left (by norm_num)]
  linarith

/-- **The `D₄`-translates of the cell cover `ℝ⁴`.** Every `y` has `y - c ∈ C` for some
`c ∈ D₄`: floor the first three coordinates, then choose the last of the right parity. -/
theorem exists_d4_sub_mem_cell (y : Space) : ∃ c ∈ d4Set, y - c ∈ cell := by
  set s : ℤ := ⌊y 0⌋ + ⌊y 1⌋ + ⌊y 2⌋
  set k : ℤ := ⌊(y 3 - s) / 2⌋
  set z : Fin 4 → ℤ := ![⌊y 0⌋, ⌊y 1⌋, ⌊y 2⌋, 2 * k + s]
  refine ⟨WithLp.toLp 2 (fun i => (z i : ℝ)), ⟨z, ?_, fun i => rfl⟩, ?_⟩
  · refine ⟨s + k, ?_⟩
    simp [Fin.sum_univ_four, z, s]
    ring
  · have hk1 : (k : ℝ) ≤ (y 3 - s) / 2 := Int.floor_le _
    have hk2 : (y 3 - s) / 2 < k + 1 := Int.lt_floor_add_one _
    have hfl : ∀ t : ℝ, t - ⌊t⌋ ∈ Set.Ico (0 : ℝ) 1 := fun t =>
      ⟨sub_nonneg.2 (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
    intro i
    change y i - (z i : ℝ) ∈ Set.Ico 0 (cellSide i)
    fin_cases i
    · exact hfl (y 0)
    · exact hfl (y 1)
    · exact hfl (y 2)
    · change y 3 - ((2 * k + s : ℤ) : ℝ) ∈ Set.Ico 0 2
      push_cast
      constructor <;> linarith

/-- A ball of radius `r ≥ 0` in `ℝ⁴` has volume `r⁴ · π²/2`. -/
theorem volume_ball_eq (x : Space) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball x r) = ENNReal.ofReal (r ^ 4 * (Real.pi ^ 2 / 2)) := by
  rw [Measure.addHaar_ball volume x hr, finrank_euclideanSpace_fin, ← unitBallVolume4,
    unitBallVolume4_eq, ENNReal.ofReal_mul (pow_nonneg hr 4)]

/-- **Density of `D₄` in one ball.** For `R ≥ √2/2 + 3` and any centre `p`, the `D₄` packing
covers at least `π²/16 · (1 - (√2/2 + 3)/R)⁴` of `B(p, R)`. -/
theorem finiteRadiusDensity_d4_ge (p : Space) (R : PositiveRadius)
    (hR : d4Radius + 3 ≤ (R : ℝ)) :
    ENNReal.ofReal (Real.pi ^ 2 / 16 * (1 - (d4Radius + 3) / R) ^ 4) ≤
      finiteRadiusDensity d4Packing p R := by
  set r := d4Radius
  set K := r + 3
  have hRpos : (0 : ℝ) < R := R.2
  have hr : 0 < r := d4Radius_pos
  have hr4 : r ^ 4 = 1 / 4 := by
    have : r ^ 2 = 1 / 2 := by
      simp only [r, d4Radius, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = 1 / 4 := by rw [this]; norm_num
  set S : Set Space := {c | c ∈ d4Set ∧ dist c p < R - r}
  have hSc : S.Countable :=
    (centers_countable d4Packing).mono fun c hc => hc.1
  set T : ENNReal := ∑' _c : S, (1 : ENNReal)
  set U := packingRegion d4Packing ∩ ball p R
  -- the disjoint balls about the points of `S` lie in `U`
  have hlow : T * ENNReal.ofReal (r ^ 4 * (Real.pi ^ 2 / 2)) ≤ volume U := by
    have hsub : (⋃ c ∈ S, ball c r) ⊆ U := by
      refine Set.iUnion₂_subset fun c hc => fun x hx => ⟨?_, ?_⟩
      · exact Set.mem_biUnion hc.1 (ball_subset_closedBall hx)
      · rw [mem_ball] at hx ⊢
        have := hc.2
        calc dist x p ≤ dist x c + dist c p := dist_triangle _ _ _
          _ < r + (R - r) := add_lt_add hx this
          _ = R := by ring
    have hdisj : S.PairwiseDisjoint (fun c => ball c r) :=
      d4Packing.interior_disjoint.subset fun c hc => hc.1
    calc T * ENNReal.ofReal (r ^ 4 * (Real.pi ^ 2 / 2))
        = ∑' c : S, volume (ball (c : Space) r) := by
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr fun c => by rw [one_mul, volume_ball_eq _ hr.le]
      _ = volume (⋃ c ∈ S, ball c r) :=
          (measure_biUnion hSc hdisj fun _ _ => measurableSet_ball).symm
      _ ≤ volume U := measure_mono hsub
  -- the cells about the points of `S` cover `B(p, R - K)`
  have hhigh : volume (ball p (R - K)) ≤ T * 2 := by
    have hsub : ball p (R - K) ⊆ ⋃ c ∈ S, (fun x => x + -c) ⁻¹' cell := by
      intro y hy
      obtain ⟨c, hc, hyc⟩ := exists_d4_sub_mem_cell y
      have h3 := norm_le_three_of_mem_cell hyc
      refine Set.mem_biUnion ⟨hc, ?_⟩ (by simpa [sub_eq_add_neg] using hyc)
      rw [mem_ball] at hy
      calc dist c p ≤ dist c y + dist y p := dist_triangle _ _ _
        _ < 3 + (R - K) := by
            rw [dist_comm, dist_eq_norm]
            exact add_lt_add_of_le_of_lt h3 hy
        _ = R - r := by ring
    calc volume (ball p (R - K))
        ≤ volume (⋃ c ∈ S, (fun x => x + -c) ⁻¹' cell) := measure_mono hsub
      _ ≤ ∑' c : S, volume ((fun x => x + -(c : Space)) ⁻¹' cell) :=
          measure_biUnion_le volume hSc _
      _ = T * 2 := by
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr fun c => by rw [measure_preimage_add_right, volume_cell, one_mul]
  -- combine
  have hK : 0 ≤ (R : ℝ) - K := by linarith
  rw [volume_ball_eq p hK] at hhigh
  have hU : ENNReal.ofReal (Real.pi ^ 2 / 16 * ((R : ℝ) - K) ^ 4 * (Real.pi ^ 2 / 2)) ≤
      volume U := by
    refine le_trans ?_ hlow
    refine (ENNReal.mul_le_mul_iff_left two_ne_zero ENNReal.ofNat_ne_top).1 ?_
    calc ENNReal.ofReal (Real.pi ^ 2 / 16 * ((R : ℝ) - K) ^ 4 * (Real.pi ^ 2 / 2)) * 2
        = ENNReal.ofReal (r ^ 4 * (Real.pi ^ 2 / 2)) *
            ENNReal.ofReal (((R : ℝ) - K) ^ 4 * (Real.pi ^ 2 / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by positivity), hr4]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (r ^ 4 * (Real.pi ^ 2 / 2)) * (T * 2) := by gcongr
      _ = T * ENNReal.ofReal (r ^ 4 * (Real.pi ^ 2 / 2)) * 2 := by ring
  rw [finiteRadiusDensity, ENNReal.le_div_iff_mul_le (Or.inl (observationVolume_ne_zero p R))
    (Or.inl (observationVolume_ne_top p R)), volume_ball_eq p hRpos.le,
    ← ENNReal.ofReal_mul (by positivity)]
  refine le_trans (le_of_eq ?_) hU
  congr 1
  have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
  field_simp

/-- **Upper density of `D₄`.** The `D₄` packing has upper density at least `π²/16`. -/
theorem upperDensity_d4Packing_ge :
    ENNReal.ofReal (Real.pi ^ 2 / 16) ≤ upperDensity d4Packing := by
  set K := d4Radius + 3
  have hK : 0 < K := by have := d4Radius_pos; unfold K; linarith
  have : Nonempty PositiveRadius := ⟨⟨1, one_pos⟩⟩
  have hcoe : Tendsto (fun R : PositiveRadius => (R : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.2 fun x => ⟨⟨max x 1, by positivity⟩, fun R hR =>
      (le_max_left x 1).trans (Subtype.coe_le_coe.2 hR)⟩
  have ht : Tendsto (fun R : PositiveRadius =>
      ENNReal.ofReal (Real.pi ^ 2 / 16 * (1 - K / R) ^ 4)) atTop
      (nhds (ENNReal.ofReal (Real.pi ^ 2 / 16))) := by
    have h := (((tendsto_const_nhds (x := K)).div_atTop hcoe).const_sub 1).pow 4
      |>.const_mul (Real.pi ^ 2 / 16)
    simpa using ENNReal.tendsto_ofReal h
  have hev : ∀ᶠ R : PositiveRadius in atTop,
      ENNReal.ofReal (Real.pi ^ 2 / 16 * (1 - K / R) ^ 4) ≤ centeredRadiusDensity d4Packing R :=
    eventually_atTop.2 ⟨⟨K, hK⟩, fun R hR =>
      (finiteRadiusDensity_d4_ge 0 R (Subtype.coe_le_coe.2 hR)).trans
        (le_iSup (fun p => finiteRadiusDensity d4Packing p R) 0)⟩
  calc ENNReal.ofReal (Real.pi ^ 2 / 16)
      = limsup (fun R : PositiveRadius =>
          ENNReal.ofReal (Real.pi ^ 2 / 16 * (1 - K / R) ^ 4)) atTop := ht.limsup_eq.symm
    _ ≤ limsup (centeredRadiusDensity d4Packing) atTop := limsup_le_limsup hev
    _ = upperDensity d4Packing := rfl

/-- **Lower bound for sphere packing in dimension four.** The sphere packing density
`Δ₄` of `ℝ⁴` satisfies `π²/16 ≤ Δ₄`, witnessed by `D₄`. -/
theorem pi_sq_div_sixteen_le_spherePackingDensity4 :
    ENNReal.ofReal (Real.pi ^ 2 / 16) ≤ spherePackingDensity4 :=
  upperDensity_d4Packing_ge.trans (le_iSup upperDensity d4Packing)

end MathlibExt.Geometry.D4PackingLowerBound
