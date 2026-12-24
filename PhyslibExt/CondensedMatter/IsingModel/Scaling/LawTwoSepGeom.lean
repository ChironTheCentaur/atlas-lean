/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepMatch
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepTransfer

/-!
# Separation of the Two Clusters at Independent Offsets (rung TS3, geometry)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:two`: "separation holds uniformly for the independent offsets in these compact
supports" and "the minimum separation stays bounded below for every `r > 0`".

* `slotSet`: the places of the two centres and of the outer points in Qiu's configuration, slot by
  slot; `exists_slotSet_sep`: they are `δ`-separated, uniformly in `r ≥ 0` and `θ`;
* `IsQiuSide`: the edge tests of one side are Qiu's: block at `2h n + h A'`, outer tests at
  `2h n + h A`, transverse profile the planar mass of the centre test;
* `clusterSep_of_isQiuSide`, `pairFamily_mem_sepBox`: for `h` small against `δ` the two clusters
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

end StatMech.Ising.Scaling.Law.TwoSep
