/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepMatch
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepBlock

/-!
# Separation of the Two Clusters at Independent Offsets (rung TS3, geometry)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:two`: "separation holds uniformly for the independent offsets in these compact
supports" and "the minimum separation stays bounded below for every `r > 0`".

* `slotSet`: the places of the two centres and of the outer points in Qiu's configuration, slot by
  slot; `exists_slotSet_sep`: they are `δ`-separated, uniformly in `r ≥ 0` and `θ`;
* `IsQiuSide`: the edge tests of one side are Qiu's: block at `2h n + h A'`, outer tests at
  `2h n + h A`, transverse profile the planar mass of the centre test;
* `clusterSep_of_isQiuSide`, `pairFamily_separated`: for `h` small against `δ` the two clusters
  stay separated at all offsets, which is the separation input of the pairing representation and of
  the regularity of the pairing kernel.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.TwoSep

open MeasureTheory Set Function Filter Topology
open StatMech.Ising.Scaling.Transfer hiding coordFrame
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.AngularInduction
open StatMech.Ising.Scaling.TorusFourierDecay StatMech.Ising.Scaling.TorusInversion

variable {d n : ℕ}

/-! ## The places of the slots -/

section Slot

variable {i j : Fin d}

/-- The places of the four groups of slots of Qiu's configuration at displacement `r R_θ e`. -/
def slotSet (hij : i ≠ j) (c : TwoConfig d n i j) (θ r : ℝ) :
    Fin ((1 + n) + (1 + n)) → Set (Fin d → ℝ) :=
  quad {z | ∃ p ∈ tsupport c.fm, z = (coordFrame hij).perp p}
    (fun l => {z | rotTests i j c.gm.g θ l z ≠ 0})
    {z | ∃ p ∈ tsupport c.fp, z = (coordFrame hij).perp p + r • planeRot i j θ (coordFrame hij).e}
    fun l => {z | rotTests i j c.gp.g θ l (z - r • planeRot i j θ (coordFrame hij).e) ≠ 0}

/-- **Qiu's configuration is separated uniformly in `r ≥ 0` and `θ`**, slot by slot. -/
theorem exists_slotSet_sep (hij : i ≠ j) (c : TwoConfig d n i j)
    (hperp : Disjoint ((coordFrame hij).perp '' tsupport c.fm)
      ((coordFrame hij).perp '' tsupport c.fp)) :
    ∃ δ > 0, ∀ θ r : ℝ, 0 ≤ r → ∀ a b, a ≠ b → ∀ p ∈ slotSet hij c θ r a,
      ∀ q ∈ slotSet hij c θ r b, δ ≤ dist p q := by
  classical
  obtain ⟨a0, ha0, hma⟩ := exists_coord_le_neg (i := i)
    (isCompact_iUnion fun l => (c.gm.cpt l).isCompact) fun z hz => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hz
      exact (c.gm.sub l hl).1
  obtain ⟨b0, hb0, hpb⟩ := exists_le_coord_pos (i := i)
    (isCompact_iUnion fun l => (c.gp.cpt l).isCompact) fun z hz => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hz
      exact (c.gp.sub l hl).1
  have hgrp : ∀ {U : Set (Fin d → ℝ)} (g : GroupData d n U), ∃ ε > 0, ∀ l l', l ≠ l' →
      ∀ p ∈ tsupport (g.g l), ∀ q ∈ tsupport (g.g l'), ε ≤ dist p q := fun g => by
    obtain ⟨ε, hε, h⟩ := exists_pos_le_dist
      (D := ⋃ p : {p : Fin n × Fin n // p.1 ≠ p.2}, tsupport (g.g p.1.1) ×ˢ tsupport (g.g p.1.2))
      (isCompact_iUnion fun p => (g.cpt _).isCompact.prod (g.cpt _).isCompact)
      fun q hq => by
        obtain ⟨p, hp⟩ := mem_iUnion.1 hq
        refine dist_pos.2 fun h => Set.disjoint_left.1 (g.sep p.2) hp.1 ?_
        rw [h]; exact hp.2
    exact ⟨ε, hε, fun l l' hl p hp q hq => h (p, q) (mem_iUnion.2 ⟨⟨(l, l'), hl⟩, hp, hq⟩)⟩
  obtain ⟨εm, hεm, hdm⟩ := hgrp c.gm
  obtain ⟨εp, hεp, hdp⟩ := hgrp c.gp
  obtain ⟨εc, hεc, hdc⟩ := exists_pos_le_dist
    ((c.fm_cpt.isCompact.image (continuous_perp hij)).prod
      (c.fp_cpt.isCompact.image (continuous_perp hij)))
    fun q hq => by
      refine dist_pos.2 fun h => Set.disjoint_left.1 hperp hq.1 ?_
      rw [h]; exact hq.2
  set δ := min (min a0 b0) (min (min εm εp) εc)
  have hδ : 0 < δ := lt_min (lt_min ha0 hb0) (lt_min (lt_min hεm hεp) hεc)
  have hδa : δ ≤ a0 := (min_le_left _ _).trans (min_le_left _ _)
  have hδb : δ ≤ b0 := (min_le_left _ _).trans (min_le_right _ _)
  have hδm : δ ≤ εm := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδp : δ ≤ εp := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδc : δ ≤ εc := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ / 2, half_pos hδ, fun θ r hr a b hab p hp q hq => ?_⟩
  set P := coordFrame hij
  set W := r • planeRot i j θ P.e with hW
  have hw : planeRot i j (-θ) W = r • Pi.single i 1 := by
    rw [hW, planeRot_smul', planeRot_neg_planeRot hij]; rfl
  suffices h : δ ≤ dist (planeRot i j (-θ) p) (planeRot i j (-θ) q) by
    linarith [dist_planeRot_le hij (-θ) p q]
  -- the slots in the frame rotated back
  have hoL : ∀ l z, z ∈ slotSet hij c θ r (outL l) → planeRot i j (-θ) z ∈ tsupport (c.gm.g l) :=
    fun l z hz => by
      simp only [slotSet, quad_outL] at hz
      exact subset_tsupport _ hz
  have hoR : ∀ l z, z ∈ slotSet hij c θ r (outR l) →
      planeRot i j (-θ) z - r • Pi.single i 1 ∈ tsupport (c.gp.g l) := fun l z hz => by
    simp only [slotSet, quad_outR] at hz
    rw [← hw, ← planeRot_sub']
    exact subset_tsupport _ hz
  have hbL : ∀ z, z ∈ slotSet hij c θ r (blkL n n) →
      ∃ p ∈ tsupport c.fm, planeRot i j (-θ) z = P.perp p := fun z hz => by
    simp only [slotSet, quad_blkL] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    exact ⟨p, hp, planeRot_perp hij _ _⟩
  have hbR : ∀ z, z ∈ slotSet hij c θ r (blkR n n) →
      ∃ p ∈ tsupport c.fp, planeRot i j (-θ) z = P.perp p + r • Pi.single i 1 := fun z hz => by
    simp only [slotSet, quad_blkR] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    exact ⟨p, hp, by rw [planeRot_add', hw, planeRot_perp hij]⟩
  -- their `i`-coordinates
  have coL : ∀ l z, z ∈ slotSet hij c θ r (outL l) → planeRot i j (-θ) z i ≤ -a0 :=
    fun l z hz => hma _ (mem_iUnion.2 ⟨l, hoL l z hz⟩)
  have coR : ∀ l z, z ∈ slotSet hij c θ r (outR l) → r + b0 ≤ planeRot i j (-θ) z i :=
    fun l z hz => by
      have := hpb _ (mem_iUnion.2 ⟨l, hoR l z hz⟩)
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at this
      linarith
  have cbL : ∀ z, z ∈ slotSet hij c θ r (blkL n n) → planeRot i j (-θ) z i = 0 := fun z hz => by
    obtain ⟨p, -, h⟩ := hbL z hz
    rw [h]; exact perp_apply_i hij p
  have cbR : ∀ z, z ∈ slotSet hij c θ r (blkR n n) → planeRot i j (-θ) z i = r := fun z hz => by
    obtain ⟨p, -, h⟩ := hbR z hz
    rw [h]; simp [P, perp_apply_i hij]
  have hLR : ∀ p q, p ∈ slotSet hij c θ r (blkL n n) → q ∈ slotSet hij c θ r (blkR n n) →
      δ ≤ dist (planeRot i j (-θ) p) (planeRot i j (-θ) q) := fun p q hp hq => by
    obtain ⟨p1, hp1, e1⟩ := hbL p hp
    obtain ⟨p2, hp2, e2⟩ := hbR q hq
    rw [e1, e2]
    exact (hδc.trans (hdc (_, _) ⟨⟨p1, hp1, rfl⟩, ⟨p2, hp2, rfl⟩⟩)).trans
      (dist_perp_le hij p1 p2 r)
  revert hab hp hq
  refine slot_cases (p := fun a => a ≠ b → p ∈ slotSet hij c θ r a → q ∈ slotSet hij c θ r b → _)
    ?_ (fun l => ?_) ?_ (fun l => ?_) a <;>
  refine slot_cases (p := fun b => _ ≠ b → p ∈ slotSet hij c θ r _ →
    q ∈ slotSet hij c θ r b → _) ?_ (fun l' => ?_) ?_ (fun l' => ?_) b <;>
  intro hab hp hq
  · exact absurd rfl hab
  · rw [dist_comm]; exact le_dist_of_coord_le i (by linarith [coL _ _ hq, cbL _ hp])
  · exact hLR p q hp hq
  · exact le_dist_of_coord_le i (by linarith [coR _ _ hq, cbL _ hp])
  · exact le_dist_of_coord_le i (by linarith [coL _ _ hp, cbL _ hq])
  · exact hδm.trans (hdm l l' (fun h => hab (by rw [h])) _ (hoL _ _ hp) _ (hoL _ _ hq))
  · exact le_dist_of_coord_le i (by linarith [coL _ _ hp, cbR _ hq])
  · exact le_dist_of_coord_le i (by linarith [coL _ _ hp, coR _ _ hq])
  · rw [dist_comm]; exact hLR q p hq hp
  · rw [dist_comm]; exact le_dist_of_coord_le i (by linarith [coL _ _ hq, cbR _ hp])
  · exact absurd rfl hab
  · exact le_dist_of_coord_le i (by linarith [coR _ _ hq, cbR _ hp])
  · rw [dist_comm]; exact le_dist_of_coord_le i (by linarith [coR _ _ hp, cbL _ hq])
  · rw [dist_comm]; exact le_dist_of_coord_le i (by linarith [coL _ _ hq, coR _ _ hp])
  · rw [dist_comm]; exact le_dist_of_coord_le i (by linarith [coR _ _ hp, cbR _ hq])
  · rw [← dist_sub_right _ _ (r • Pi.single i 1)]
    exact hδp.trans (hdp l l' (fun h => hab (by rw [h])) _ (hoR _ _ hp) _ (hoR _ _ hq))

/-- Points near a common translate of the slots stay separated. -/
theorem le_dist_of_near_slot {A : Fin ((1 + n) + (1 + n)) → Set (Fin d → ℝ)} {δ ε : ℝ}
    (h : ∀ a b, a ≠ b → ∀ p ∈ A a, ∀ q ∈ A b, δ ≤ dist p q) {a b : Fin ((1 + n) + (1 + n))}
    (hab : a ≠ b) (s : Fin d → ℝ) {y y' v v' : Fin d → ℝ} (hv : ‖v‖ ≤ ε) (hv' : ‖v'‖ ≤ ε)
    (hy : y - s - v ∈ A a) (hy' : y' - s - v' ∈ A b) : δ - 2 * ε ≤ dist y y' := by
  have h1 := h a b hab _ hy _ hy'
  have h2 : dist (y - s - v) (y' - s - v') ≤ dist y y' + ‖v‖ + ‖v'‖ := by
    rw [dist_eq_norm, dist_eq_norm,
      show y - s - v - (y' - s - v') = (y - y') - v + v' by abel]
    exact (norm_add_le _ _).trans (by linarith [norm_sub_le (y - y') v])
  linarith

end Slot

/-! ## The edge tests of Qiu's blocks -/

section Side

variable {T : TestFamily d} [hd' : Fact (2 < d)] {c : ChartMirror d} {k : ℕ}

/-- The transverse profile of an `EdgeTests` may be changed where the planar density vanishes. -/
noncomputable def EdgeTests.withProfile [MomentScales d] {χ : ℝ × ℝ → ℝ}
    {g : ℤ × ℤ → ℝ × ℝ → LawSlab.halfV (T := T) (posIdx T c.real) hd'.out}
    (E : EdgeTests (T := T) (c := c) χ g k) (φ : (Fin d → ℝ) → ℝ)
    (h : ∀ z, E.amp (E.Q.pos z) ≠ 0 → E.φ z = φ z) : EdgeTests (T := T) (c := c) χ g k :=
  { E with
    φ := φ
    phase := fun m z => by
      rw [E.phase]
      by_cases h0 : E.amp (E.Q.pos z) = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [h z h0] }

/-- **The edge tests of one side are Qiu's** (`sec:two`): the block sits at `2h n + h A'`, the outer
tests are the base tests at `2h n + h A`, and the transverse profile of the block is the planar mass
of the centre test. `σ` is the reflection on the left side and the identity on the right side. -/
structure IsQiuSide [MomentScales d] {χ : ℝ × ℝ → ℝ}
    {gE : ℤ × ℤ → ℝ × ℝ → LawSlab.halfV (T := T) (posIdx T c.real) hd'.out}
    (E : EdgeTests (T := T) (c := c) χ gE k) (P : PlanarFrame d) (e u : Fin d → ℝ) (h : ℝ)
    (σ : (Fin d → ℝ) → Fin d → ℝ) (ρ : ℝ × ℝ → ℝ) (f : (Fin d → ℝ) → ℝ)
    (g : Fin k → (Fin d → ℝ) → ℝ) : Prop where
  move_zero : ∀ z, E.Q.move z 0 = P.perp z + (2 * h) • e
  D_eq : ∀ p, E.Q.D p = σ (h • (p 0 • e + p 1 • u))
  φ_eq : ∀ z, E.φ z = fibreMass P E.Q ρ f z
  φ_cont : Continuous E.φ
  amp_cont : Continuous E.amp
  amp_supp : ∀ p, E.amp p ≠ 0 → ∀ i, |p i| ≤ 1
  amp_int : ∫ p, E.amp p = 1
  Gb_cont : ∀ s n, Continuous (E.Gb s n)
  G_eq : ∀ p : Fin 2 → ℝ, χ (RealAxisPairing.toPair p) ≠ 0 → ∀ i z,
    E.G (RealAxisPairing.toPair p) i z = g i (σ (z - (2 * h) • e - E.Q.D p))

namespace IsQiuSide

variable [MomentScales d]

variable {χ : ℝ × ℝ → ℝ}
  {gE : ℤ × ℤ → ℝ × ℝ → LawSlab.halfV (T := T) (posIdx T c.real) hd'.out}
  {E : EdgeTests (T := T) (c := c) χ gE k} {P : PlanarFrame d} {e u : Fin d → ℝ} {h : ℝ}
  {σ : (Fin d → ℝ) → Fin d → ℝ} {ρ : ℝ × ℝ → ℝ} {f : (Fin d → ℝ) → ℝ}
  {g : Fin k → (Fin d → ℝ) → ℝ}

theorem φ_move (H : IsQiuSide E P e u h σ ρ f g) (z : Fin d → ℝ) (p : Fin 2 → ℝ) :
    E.φ (E.Q.move z p) = E.φ (E.Q.move z 0) := by
  rw [H.φ_eq, H.φ_eq]; simp only [fibreMass, PosMap.move_move]

theorem perp_move (H : IsQiuSide E P e u h σ ρ f g) (z : Fin d → ℝ) (p : Fin 2 → ℝ) :
    P.perp (E.Q.move z p) = P.perp z := by
  have h := H.move_zero (E.Q.move z p)
  rw [E.Q.move_move, H.move_zero z] at h
  exact (add_right_cancel h).symm

/-- Where the transverse profile does not vanish, the axis point is over the centre test. -/
theorem perp_mem_of_φ (H : IsQiuSide E P e u h σ ρ f g) {z : Fin d → ℝ} (hz : E.φ z ≠ 0) :
    ∃ p ∈ tsupport f, P.perp z = P.perp p := by
  obtain ⟨p, hp⟩ : ∃ p, ρ (P.L (E.Q.move z p), P.Y (E.Q.move z p)) * f (E.Q.move z p) ≠ 0 := by
    by_contra hcon; push Not at hcon
    refine hz ?_
    rw [H.φ_eq, fibreMass]
    exact integral_eq_zero_of_ae (Eventually.of_forall hcon)
  exact ⟨_, subset_tsupport _ (right_ne_zero_of_mul hp), (H.perp_move z p).symm⟩

theorem eq_perp_add (H : IsQiuSide E P e u h σ ρ f g) (z : Fin d → ℝ) :
    z = P.perp z + (2 * h) • e + E.Q.D (E.Q.pos z) := by
  rw [← H.move_zero, ← E.Q.move_eq, E.Q.move_pos]

/-- A nonzero real or imaginary block test is at a planar position of the density, over the
centre test. -/
theorem of_Gb_ne_zero (H : IsQiuSide E P e u h σ ρ f g) {s : Bool} {m : ℤ × ℤ} {z : Fin d → ℝ}
    (hz : E.Gb s m z ≠ 0) : (∀ i, |E.Q.pos z i| ≤ 1) ∧ ∃ p ∈ tsupport f, P.perp z = P.perp p := by
  have hne : E.amp (E.Q.pos z) * E.φ z ≠ 0 := fun h0 => by
    have h1 := E.phase m z
    rw [h0, Complex.ofReal_zero, zero_mul] at h1
    have h2 : E.Gb true m z = 0 := by simpa using congrArg Complex.re h1
    have h3 : E.Gb false m z = 0 := by simpa using congrArg Complex.im h1
    cases s
    · exact hz h3
    · exact hz h2
  exact ⟨H.amp_supp _ (left_ne_zero_of_mul hne), H.perp_mem_of_φ (right_ne_zero_of_mul hne)⟩

end IsQiuSide

end Side

/-! ## Separation of the two clusters -/

section Clusters

variable [MomentScales d]

variable {i j : Fin d} {T : TestFamily d} [hd' : Fact (2 < d)] {c : ChartMirror d}
  {χm χp : ℝ × ℝ → ℝ} {gm gp : ℤ × ℤ → ℝ × ℝ → LawSlab.halfV (T := T) (posIdx T c.real) hd'.out}
  {Em : EdgeTests (T := T) (c := c) χm gm n} {Ep : EdgeTests (T := T) (c := c) χp gp n}
  {hij : i ≠ j} {cfg : TwoConfig d n i j} {Fr : ShiftFrame c.real} {h θ r : ℝ}

omit hd' [MomentScales d] in
/-- The planar vector of a relative position is small with `h`. -/
theorem norm_planar_le {e u : Fin d → ℝ} (hh : 0 ≤ h) {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    ‖h • (a • e + b • u)‖ ≤ M * h * (‖e‖ + ‖u‖) := by
  have h1 : ‖a • e‖ ≤ M * ‖e‖ := by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  have h2 : ‖b • u‖ ≤ M * ‖u‖ := by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  rw [norm_smul, Real.norm_of_nonneg hh]
  nlinarith [norm_add_le (a • e) (b • u)]

/-- **The clusters are near a common translate of Qiu's slots**: the left block at planar position
`a'`, the right block at `b'`, the outer groups at the offsets `x'`, with relative translation `w`
which puts the outer groups exactly at displacement `r R_θ e`. -/
theorem near_slot (hτP : ∀ z, c.real.τ ((coordFrame hij).perp z) = (coordFrame hij).perp z)
    (Hm : IsQiuSide Em (coordFrame hij) Fr.n Fr.m h c.real.τ cfg.ρ cfg.fm
      (rotTests i j cfg.gm.g θ))
    (Hp : IsQiuSide Ep (coordFrame hij) Fr.n Fr.m h id cfg.ρ cfg.fp (rotTests i j cfg.gp.g θ))
    (hh : 0 ≤ h) {x' y : Fin 4 → ℝ} (hx' : ∀ i, |x' i| ≤ 2) (hy : ∀ i, |y i| ≤ 2)
    {w : Fin d → ℝ} (hw : w + Ep.Q.D (sndHalf x') - c.real.τ (Em.Q.D (fstHalf x')) +
      (4 * h) • Fr.n = r • planeRot i j θ (coordFrame hij).e) :
    let s : Fin d → ℝ := c.real.τ (Em.Q.D (fstHalf x')) - (2 * h) • Fr.n
    ∃ v v' : Fin d → ℝ, ‖v‖ ≤ 4 * h * (‖Fr.n‖ + ‖Fr.m‖) ∧ ‖v'‖ ≤ 4 * h * (‖Fr.n‖ + ‖Fr.m‖) ∧
      (∀ z, (∃ p ∈ tsupport cfg.fm, (coordFrame hij).perp z = (coordFrame hij).perp p) →
        c.real.τ (Em.Q.move z (fstHalf y)) - s - v ∈ slotSet hij cfg θ r (blkL n n)) ∧
      (∀ l z, rotTests i j cfg.gm.g θ l (c.real.τ (z - (2 * h) • Fr.n)) ≠ 0 →
        c.real.τ (z + Em.Q.D (fstHalf x')) - s - 0 ∈ slotSet hij cfg θ r (outL l)) ∧
      (∀ z, (∃ p ∈ tsupport cfg.fp, (coordFrame hij).perp z = (coordFrame hij).perp p) →
        Ep.Q.move z (sndHalf y) + w - s - v' ∈ slotSet hij cfg θ r (blkR n n)) ∧
      (∀ l z, rotTests i j cfg.gp.g θ l (z - (2 * h) • Fr.n) ≠ 0 →
        z + Ep.Q.D (sndHalf x') + w - s - 0 ∈ slotSet hij cfg θ r (outR l)) := by
  intro s
  have hτn : c.real.τ ((2 * h) • Fr.n) = -((2 * h) • Fr.n) := by rw [Fr.τsmul, Fr.τn, smul_neg]
  have h2h : (4 * h) • Fr.n = (2 * h) • Fr.n + (2 * h) • Fr.n := by module
  refine ⟨c.real.τ (Em.Q.D (fstHalf y)) - c.real.τ (Em.Q.D (fstHalf x')),
    Ep.Q.D (sndHalf y) - Ep.Q.D (sndHalf x'), ?_, ?_, fun z hz => ?_, fun l z hz => ?_,
    fun z hz => ?_, fun l z hz => ?_⟩
  · have e1 : c.real.τ (Em.Q.D (fstHalf y)) - c.real.τ (Em.Q.D (fstHalf x')) =
        h • ((y 0 - x' 0) • Fr.n + (y 1 - x' 1) • Fr.m) := by
      rw [Hm.D_eq, Hm.D_eq, c.tau_tau, c.tau_tau]
      change h • (y 0 • Fr.n + y 1 • Fr.m) - h • (x' 0 • Fr.n + x' 1 • Fr.m) = _
      module
    rw [e1]
    exact norm_planar_le hh ((abs_sub _ _).trans (by linarith [hy 0, hx' 0]))
      ((abs_sub _ _).trans (by linarith [hy 1, hx' 1]))
  · have e1 : Ep.Q.D (sndHalf y) - Ep.Q.D (sndHalf x') =
        h • ((y 2 - x' 2) • Fr.n + (y 3 - x' 3) • Fr.m) := by
      rw [Hp.D_eq, Hp.D_eq]
      change h • (y 2 • Fr.n + y 3 • Fr.m) - h • (x' 2 • Fr.n + x' 3 • Fr.m) = _
      module
    rw [e1]
    exact norm_planar_le hh ((abs_sub _ _).trans (by linarith [hy 2, hx' 2]))
      ((abs_sub _ _).trans (by linarith [hy 3, hx' 3]))
  · obtain ⟨p, hp, hzp⟩ := hz
    simp only [slotSet, quad_blkL]
    refine ⟨p, hp, ?_⟩
    rw [Em.Q.move_eq, Hm.move_zero, tau_add, tau_add, hτP, hτn, hzp]
    simp only [s]; abel
  · simp only [slotSet, quad_outL]
    have e1 : c.real.τ (z + Em.Q.D (fstHalf x')) - s - 0 = c.real.τ (z - (2 * h) • Fr.n) := by
      rw [tau_add, Fr.τsub, hτn]; simp only [s]; abel
    rw [e1]; exact hz
  · obtain ⟨p, hp, hzp⟩ := hz
    simp only [slotSet, quad_blkR]
    refine ⟨p, hp, ?_⟩
    rw [Ep.Q.move_eq, Hp.move_zero, hzp, ← hw, h2h]
    simp only [s]; abel
  · simp only [slotSet, quad_outR]
    have e1 : z + Ep.Q.D (sndHalf x') + w - s - 0 -
        r • planeRot i j θ (coordFrame hij).e = z - (2 * h) • Fr.n := by
      rw [← hw, h2h]; simp only [s]; abel
    change rotTests i j cfg.gp.g θ l _ ≠ 0
    rw [e1]; exact hz

theorem abs_glue_le {p q : Fin 2 → ℝ} {M : ℝ} (hp : ∀ i, |p i| ≤ M) (hq : ∀ i, |q i| ≤ M)
    (i : Fin 4) : |glue p q i| ≤ M := by
  refine Fin.addCases (m := 2) (n := 2) (motive := fun i => |glue p q i| ≤ M) (fun i => ?_)
    (fun i => ?_) i
  · exact (congrArg abs (congrFun (fstHalf_glue p q) i)).trans_le (hp i)
  · exact (congrArg abs (congrFun (sndHalf_glue p q) i)).trans_le (hq i)

/-- **The separation input of the pairing representation** (`ClusterSep`): for `h` small against
the separation of Qiu's configuration, the two clusters are separated at every offset. -/
theorem clusterSep_of_isQiuSide
    (hτP : ∀ z, c.real.τ ((coordFrame hij).perp z) = (coordFrame hij).perp z)
    (Hm : IsQiuSide Em (coordFrame hij) Fr.n Fr.m h c.real.τ cfg.ρ cfg.fm
      (rotTests i j cfg.gm.g θ))
    (Hp : IsQiuSide Ep (coordFrame hij) Fr.n Fr.m h id cfg.ρ cfg.fp (rotTests i j cfg.gp.g θ))
    (hh : 0 ≤ h) {δ : ℝ} (hδ : 0 < δ) (hr : ∀ a b, a ≠ b → ∀ p ∈ slotSet hij cfg θ r a,
      ∀ q ∈ slotSet hij cfg θ r b, δ ≤ dist p q)
    (hhδ : 16 * h * (‖Fr.n‖ + ‖Fr.m‖) ≤ δ) {x' : Fin 4 → ℝ} (hx' : ∀ i, |x' i| ≤ 2)
    (hA : χm (offL x') ≠ 0) (hB : χp (offR x') ≠ 0)
    {w : Fin d → ℝ} (hw : w + Ep.Q.D (sndHalf x') - c.real.τ (Em.Q.D (fstHalf x')) +
      (4 * h) • Fr.n = r • planeRot i j θ (coordFrame hij).e) :
    ClusterSep Em Ep w x' := by
  intro s t m m'
  set ε := 4 * h * (‖Fr.n‖ + ‖Fr.m‖) with hε
  have hε0 : 0 ≤ ε := by positivity
  set s₀ : Fin d → ℝ := c.real.τ (Em.Q.D (fstHalf x')) - (2 * h) • Fr.n
  have h0 : ∀ i : Fin 2, |(0 : Fin 2 → ℝ) i| ≤ 2 := fun i => by simp
  have key : ∀ a y, pairTests c.real.τ (Fin.append (fun _ : Fin 1 => Em.Gb s m) (Em.G (offL x')))
      (Fin.append (fun _ : Fin 1 => Ep.Gb t m') (Ep.G (offR x'))) w a y ≠ 0 →
      ∃ v : Fin d → ℝ, ‖v‖ ≤ ε ∧ y - s₀ - v ∈ slotSet hij cfg θ r a := by
    intro a
    refine slot_cases (p := fun a => ∀ y, pairTests c.real.τ
      (Fin.append (fun _ : Fin 1 => Em.Gb s m) (Em.G (offL x')))
      (Fin.append (fun _ : Fin 1 => Ep.Gb t m') (Ep.G (offR x'))) w a y ≠ 0 →
      ∃ v : Fin d → ℝ, ‖v‖ ≤ ε ∧ y - s₀ - v ∈ slotSet hij cfg θ r a)
      (fun y hy => ?_) (fun l y hy => ?_) (fun y hy => ?_) (fun l y hy => ?_) a
    · simp only [pairTests, blkL, Fin.append_left] at hy
      obtain ⟨h1, h2⟩ := Hm.of_Gb_ne_zero hy
      obtain ⟨v, v', hv, hv', k1, k2, k3, k4⟩ := near_slot (r := r) hτP Hm Hp hh hx'
        (abs_glue_le (p := Em.Q.pos (c.real.τ y)) (fun i => (h1 i).trans one_le_two) h0) hw
      refine ⟨v, hv, ?_⟩
      have := k1 (c.real.τ y) h2
      rwa [fstHalf_glue, Em.Q.move_pos, c.tau_tau] at this
    · simp only [pairTests, outL, Fin.append_left, Fin.append_right] at hy
      rw [offL, Hm.G_eq _ hA] at hy
      obtain ⟨v, v', hv, hv', k1, k2, k3, k4⟩ := near_slot (r := r) hτP Hm Hp hh hx' hx' hw
      refine ⟨0, by simpa using hε0, ?_⟩
      have := k2 l (c.real.τ y - Em.Q.D (fstHalf x')) (by
        rwa [show c.real.τ y - Em.Q.D (fstHalf x') - (2 * h) • Fr.n =
          c.real.τ y - (2 * h) • Fr.n - Em.Q.D (fstHalf x') by abel])
      rwa [sub_add_cancel, c.tau_tau] at this
    · simp only [pairTests, blkR, Fin.append_left, Fin.append_right] at hy
      obtain ⟨h1, h2⟩ := Hp.of_Gb_ne_zero hy
      obtain ⟨v, v', hv, hv', k1, k2, k3, k4⟩ := near_slot (r := r) hτP Hm Hp hh hx'
        (abs_glue_le (q := Ep.Q.pos (y - w)) h0 (fun i => (h1 i).trans one_le_two)) hw
      refine ⟨v', hv', ?_⟩
      have := k3 (y - w) h2
      rwa [sndHalf_glue, Ep.Q.move_pos, sub_add_cancel] at this
    · simp only [pairTests, outR, Fin.append_right] at hy
      rw [offR, Hp.G_eq _ hB] at hy
      obtain ⟨v, v', hv, hv', k1, k2, k3, k4⟩ := near_slot (r := r) hτP Hm Hp hh hx' hx' hw
      refine ⟨0, by simpa using hε0, ?_⟩
      have := k4 l (y - w - Ep.Q.D (sndHalf x')) (by
        rw [id] at hy
        rwa [show y - w - Ep.Q.D (sndHalf x') - (2 * h) • Fr.n =
          y - w - (2 * h) • Fr.n - Ep.Q.D (sndHalf x') by abel])
      rwa [sub_add_cancel, sub_add_cancel] at this
  refine ⟨δ - 2 * ε, by nlinarith, fun a => ?_, fun a b hab y y' hy hy' => ?_⟩
  · refine slot_cases (p := fun a => Continuous (pairTests c.real.τ
      (Fin.append (fun _ : Fin 1 => Em.Gb s m) (Em.G (offL x')))
      (Fin.append (fun _ : Fin 1 => Ep.Gb t m') (Ep.G (offR x'))) w a)) ?_ (fun l => ?_) ?_
      (fun l => ?_) a
    · simp only [pairTests, blkL, Fin.append_left]
      exact (Hm.Gb_cont s m).comp c.real.cont
    · simp only [pairTests, outL, Fin.append_left, Fin.append_right, offL]
      simp only [Hm.G_eq _ hA]
      exact ((cfg.gm.cont l).comp (continuous_planeRot' (-θ))).comp (c.real.cont.comp
        ((c.real.cont.sub continuous_const).sub continuous_const))
    · simp only [pairTests, blkR, Fin.append_left, Fin.append_right]
      exact (Hp.Gb_cont t m').comp (continuous_id.sub continuous_const)
    · simp only [pairTests, outR, Fin.append_right, offR]
      simp only [Hp.G_eq _ hB]
      exact ((cfg.gp.cont l).comp (continuous_planeRot' (-θ))).comp
        (((continuous_id.sub continuous_const).sub continuous_const).sub continuous_const)
  · obtain ⟨v, hv, hv1⟩ := key a y hy
    obtain ⟨v', hv', hv1'⟩ := key b y' hy'
    exact le_dist_of_near_slot hr hab s₀ hv hv' hv1 hv1'

/-- **The separation input of the regularity of the pairing kernel**: where the fixed test does not
vanish, the configurations of `pairFamily` are separated, uniformly in the offsets `x'` and the
block positions `y`. -/
theorem pairFamily_separated
    (hτP : ∀ z, c.real.τ ((coordFrame hij).perp z) = (coordFrame hij).perp z)
    (Hm : IsQiuSide Em (coordFrame hij) Fr.n Fr.m h c.real.τ cfg.ρ cfg.fm
      (rotTests i j cfg.gm.g θ))
    (Hp : IsQiuSide Ep (coordFrame hij) Fr.n Fr.m h id cfg.ρ cfg.fp (rotTests i j cfg.gp.g θ))
    (hh : 0 ≤ h) {δ : ℝ} (hr : ∀ a b, a ≠ b → ∀ p ∈ slotSet hij cfg θ r a,
      ∀ q ∈ slotSet hij cfg θ r b, δ ≤ dist p q)
    (hhδ : 16 * h * (‖Fr.n‖ + ‖Fr.m‖) ≤ δ) {x' y : Fin 4 → ℝ} (hx' : ∀ i, |x' i| ≤ 2)
    (hy : ∀ i, |y i| ≤ 2) {w : (Fin 4 → ℝ) → Fin d → ℝ}
    (hw : w x' + Ep.Q.D (sndHalf x') - c.real.τ (Em.Q.D (fstHalf x')) +
      (4 * h) • Fr.n = r • planeRot i j θ (coordFrame hij).e) {m : (Fin 4 → ℝ) → ℝ}
    {X : Fin ((1 + n) + (1 + n)) → Fin d → ℝ}
    (hX : baseTest Em.Q Ep.Q m Em.φ Ep.φ
      (fun l z => rotTests i j cfg.gm.g θ l (c.real.τ (z - (2 * h) • Fr.n)))
      (fun l z => rotTests i j cfg.gp.g θ l (z - (2 * h) • Fr.n)) X ≠ 0) :
    ∀ a b, a ≠ b → δ / 2 ≤ dist
      (pairFamily c.real.τ Em.Q Ep.Q w (fun x' => Em.Q.D (fstHalf x'))
        (fun x' => Ep.Q.D (sndHalf x')) ((y, x'), X) a)
      (pairFamily c.real.τ Em.Q Ep.Q w (fun x' => Em.Q.D (fstHalf x'))
        (fun x' => Ep.Q.D (sndHalf x')) ((y, x'), X) b) := by
  obtain ⟨v, v', hv, hv', k1, k2, k3, k4⟩ := near_slot (r := r) hτP Hm Hp hh hx' hy hw
  set ε := 4 * h * (‖Fr.n‖ + ‖Fr.m‖) with hε
  have hε0 : 0 ≤ ε := by positivity
  set s₀ : Fin d → ℝ := c.real.τ (Em.Q.D (fstHalf x')) - (2 * h) • Fr.n
  simp only [baseTest, ne_eq, mul_eq_zero, not_or, Finset.prod_eq_zero_iff, Finset.mem_univ,
    true_and, not_exists] at hX
  obtain ⟨-, ⟨h1, h2⟩, h3, h4⟩ := hX
  have key : ∀ a, ∃ v : Fin d → ℝ, ‖v‖ ≤ ε ∧
      pairFamily c.real.τ Em.Q Ep.Q w (fun x' => Em.Q.D (fstHalf x'))
        (fun x' => Ep.Q.D (sndHalf x')) ((y, x'), X) a - s₀ - v ∈ slotSet hij cfg θ r a := by
    refine slot_cases ⟨v, hv, ?_⟩ (fun l => ⟨0, by simpa using hε0, ?_⟩) ⟨v', hv', ?_⟩
      fun l => ⟨0, by simpa using hε0, ?_⟩
    · have e1 : pairFamily c.real.τ Em.Q Ep.Q w (fun x' => Em.Q.D (fstHalf x'))
          (fun x' => Ep.Q.D (sndHalf x')) ((y, x'), X) (blkL n n) =
          c.real.τ (Em.Q.move (X (blkL n n)) (fstHalf y)) := by
        unfold pairFamily pairMap
        refine (Fin.append_left _ _ _).trans ?_
        change c.real.τ ((pairPos n n Em.Q Ep.Q).move _ _ (blkL n n)) = _
        simp
      rw [e1]
      obtain ⟨p, hp, h5⟩ := Hm.perp_mem_of_φ h1
      exact k1 _ ⟨p, hp, by rw [← h5, Hm.perp_move]⟩
    · have e1 : pairFamily c.real.τ Em.Q Ep.Q w (fun x' => Em.Q.D (fstHalf x'))
          (fun x' => Ep.Q.D (sndHalf x')) ((y, x'), X) (outL l) =
          c.real.τ (X (outL l) + Em.Q.D (fstHalf x')) := by
        unfold pairFamily pairMap
        refine (Fin.append_left _ _ _).trans ?_
        change c.real.τ ((pairPos n n Em.Q Ep.Q).move _ _ (outL l)) = _
        simp
      rw [e1]
      exact k2 l _ (h3 l)
    · have e1 : pairFamily c.real.τ Em.Q Ep.Q w (fun x' => Em.Q.D (fstHalf x'))
          (fun x' => Ep.Q.D (sndHalf x')) ((y, x'), X) (blkR n n) =
          Ep.Q.move (X (blkR n n)) (sndHalf y) + w x' := by
        unfold pairFamily pairMap
        refine (Fin.append_right _ _ _).trans ?_
        change (pairPos n n Em.Q Ep.Q).move _ _ (blkR n n) + _ = _
        simp
      rw [e1]
      obtain ⟨p, hp, h5⟩ := Hp.perp_mem_of_φ h2
      exact k3 _ ⟨p, hp, by rw [← h5, Hp.perp_move]⟩
    · have e1 : pairFamily c.real.τ Em.Q Ep.Q w (fun x' => Em.Q.D (fstHalf x'))
          (fun x' => Ep.Q.D (sndHalf x')) ((y, x'), X) (outR l) =
          X (outR l) + Ep.Q.D (sndHalf x') + w x' := by
        unfold pairFamily pairMap
        refine (Fin.append_right _ _ _).trans ?_
        change (pairPos n n Em.Q Ep.Q).move _ _ (outR l) + _ = _
        simp
      rw [e1]
      exact k4 l _ (h4 l)
  intro a b hab
  obtain ⟨u, hu, hu1⟩ := key a
  obtain ⟨u', hu', hu1'⟩ := key b
  have := le_dist_of_near_slot hr hab s₀ hu hu' hu1 hu1'
  linarith

end Clusters

end StatMech.Ising.Scaling.Law.TwoSep
