/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularPinned

/-!
# The uniform-in-`r` bound on `Q_r` in even order (`EvenQBounded`)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models*, `angle.tex`,
`sec:two` (l.190): "For the real integral the minimum separation stays bounded below for every
`r > 0`. Indeed the middle tests have disjoint third-coordinate supports, and in the unrotated
frame the outer groups lie strictly to the left and right. The uniform density bound in
Section `sec:regularity` therefore gives absolute convergence of (qg)."

* `SepUniformBound S`: Qiu's diameter-independent density bound (`reflection.tex`,
  `sec:regularity`, order `0`): for every order `n` and separation `δ > 0` there is `C` with
  `|S n x| ≤ C` at every configuration of minimum (sup) separation `≥ δ`, whatever its diameter.
  A named input: not proved here.
* `twoConfig_sep`: the geometry. In the frame rotated back by `θ`, the slots of a two-centre
  configuration lie in `negSector` (outer `−`), on the axis (centre `1`), on the axis shifted by
  `r e_i` (centre `2`), and in `r e_i + posSector` (outer `+`); all pairs are separated by one
  `δ > 0` that does not depend on `r ≥ 0`. The two centres are separated by the hypothesis that
  their tests have disjoint supports after `perp` (Qiu: "disjoint compact supports in the third
  coordinate"). `TwoConfig.f_disj` (disjointness in `ℝ^d`) is NOT enough: the centres then
  collide as `r → 0`.
* `evenQr_bounded`: `SepUniformBound S` and perp-disjoint centre tests give
  `∃ C, ∀ r > 0, ‖evenQr hij S m c r θ‖ ≤ C`.
* `evenQBounded_of_sepUniformBound`: `EvenQBounded hij S` (AngularPinned) for every
  configuration family whose centre tests are perp-disjoint.

No rotation invariance, correlation decay or lower-order result is used.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.AngularInduction

open MeasureTheory Set Function
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law.SepBlock

variable {d : ℕ}

/-- **Qiu's diameter-independent density bound** (`sec:regularity`, order `0`): at every order
`n`, the density is bounded on configurations of minimum sup-separation at least `δ`, uniformly
in the diameter. -/
def SepUniformBound (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ) : Prop :=
  ∀ n (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ x : Fin n → Fin d → ℝ,
    (∀ a b, a ≠ b → δ ≤ dist (x a) (x b)) → |S n x| ≤ C

/-! ## Plane rotations, linear facts -/

section rot

variable {i j : Fin d}

theorem continuous_planeRot' (s : ℝ) : Continuous (planeRot i j s) :=
  (contDiff_planeRot (i := i) (j := j)).continuous.comp (continuous_const.prodMk continuous_id)

theorem planeRot_sub' (s : ℝ) (p q : Fin d → ℝ) :
    planeRot i j s (p - q) = planeRot i j s p - planeRot i j s q := by
  funext l; simp only [planeRot, Pi.sub_apply]; split_ifs <;> ring

theorem planeRot_add' (s : ℝ) (p q : Fin d → ℝ) :
    planeRot i j s (p + q) = planeRot i j s p + planeRot i j s q := by
  funext l; simp only [planeRot, Pi.add_apply]; split_ifs <;> ring

theorem planeRot_smul' (s c : ℝ) (p : Fin d → ℝ) :
    planeRot i j s (c • p) = c • planeRot i j s p := by
  funext l; simp only [planeRot, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

theorem planeRot_neg_planeRot (hij : i ≠ j) (s : ℝ) (z : Fin d → ℝ) :
    planeRot i j (-s) (planeRot i j s z) = z := by
  rw [planeRot_add hij, neg_add_cancel, planeRot_zero]

/-- A plane rotation at most doubles sup distances. -/
theorem dist_planeRot_le (hij : i ≠ j) (s : ℝ) (p q : Fin d → ℝ) :
    dist (planeRot i j s p) (planeRot i j s q) ≤ 2 * dist p q := by
  rw [dist_eq_norm, ← planeRot_sub']
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  rw [Real.norm_eq_abs]
  refine abs_planeRot_le hij s (p - q) (dist p q) (fun l' => ?_) l
  rw [← Real.norm_eq_abs, dist_eq_norm]
  exact norm_le_pi_norm (p - q) l'

/-! ## The axis projection of the coordinate frame -/

theorem perp_apply_i (hij : i ≠ j) (z : Fin d → ℝ) : (coordFrame hij).perp z i = 0 :=
  (coordFrame hij).L_perp z

theorem perp_apply_j (hij : i ≠ j) (z : Fin d → ℝ) : (coordFrame hij).perp z j = 0 :=
  (coordFrame hij).Y_perp z

theorem perp_apply_other (hij : i ≠ j) {k : Fin d} (hki : k ≠ i) (hkj : k ≠ j)
    (z : Fin d → ℝ) : (coordFrame hij).perp z k = z k := by
  simp [PlanarFrame.perp, coordFrame, hki, hkj]

theorem planeRot_perp (hij : i ≠ j) (s : ℝ) (z : Fin d → ℝ) :
    planeRot i j s ((coordFrame hij).perp z) = (coordFrame hij).perp z := by
  funext l
  by_cases hli : l = i
  · rw [hli, planeRot_i, perp_apply_i hij, perp_apply_j hij]; ring
  by_cases hlj : l = j
  · rw [hlj, planeRot_j hij, perp_apply_i hij, perp_apply_j hij]; ring
  rw [planeRot_other hli hlj]

theorem continuous_perp (hij : i ≠ j) : Continuous (coordFrame hij).perp := by
  unfold PlanarFrame.perp
  exact (continuous_id.sub
    (((coordFrame hij).L.continuous_of_finiteDimensional).smul continuous_const)).sub
    (((coordFrame hij).Y.continuous_of_finiteDimensional).smul continuous_const)

theorem dist_perp_le (hij : i ≠ j) (p q : Fin d → ℝ) (r : ℝ) :
    dist ((coordFrame hij).perp p) ((coordFrame hij).perp q) ≤
      dist ((coordFrame hij).perp p) ((coordFrame hij).perp q + r • Pi.single i 1) := by
  refine (dist_pi_le_iff dist_nonneg).2 fun k => ?_
  by_cases hk : k = i
  · rw [hk, perp_apply_i hij, perp_apply_i hij, dist_self]; exact dist_nonneg
  · have e : ((coordFrame hij).perp q + r • (Pi.single i 1 : Fin d → ℝ)) k =
        (coordFrame hij).perp q k := by
      simp [hk]
    rw [← e]
    exact dist_le_pi_dist _ _ k

theorem hasCompactSupport_comp_rot_sub (hij : i ≠ j) {g : (Fin d → ℝ) → ℝ}
    (hg : HasCompactSupport g) (s : ℝ) (a : Fin d → ℝ) :
    HasCompactSupport (fun z => g (planeRot i j s (z - a))) := by
  have hc : Continuous fun q : Fin d → ℝ => planeRot i j (-s) q + a :=
    (continuous_planeRot' (-s)).add continuous_const
  refine HasCompactSupport.intro (K := (fun q => planeRot i j (-s) q + a) '' tsupport g)
    (hg.isCompact.image hc) fun z hz => ?_
  by_contra hne
  exact hz ⟨planeRot i j s (z - a), subset_tsupport _ hne, by
    show planeRot i j (-s) (planeRot i j s (z - a)) + a = z
    rw [planeRot_neg_planeRot hij, sub_add_cancel]⟩

theorem hasCompactSupport_comp_rot (hij : i ≠ j) {g : (Fin d → ℝ) → ℝ}
    (hg : HasCompactSupport g) (s : ℝ) :
    HasCompactSupport (fun z => g (planeRot i j s z)) := by
  have := hasCompactSupport_comp_rot_sub hij hg s 0
  simp only [sub_zero] at this
  exact this

end rot

/-! ## Compactness margins -/

theorem exists_pos_le_dist {E : Type*} [PseudoMetricSpace E] {D : Set (E × E)}
    (hD : IsCompact D) (h : ∀ p ∈ D, 0 < dist p.1 p.2) :
    ∃ δ > 0, ∀ p ∈ D, δ ≤ dist p.1 p.2 := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨p0, hp0, hmin⟩ :=
    hD.exists_isMinOn hne (continuous_fst.dist continuous_snd).continuousOn
  exact ⟨_, h p0 hp0, fun p hp => hmin hp⟩

theorem exists_coord_le_neg {K : Set (Fin d → ℝ)} (hK : IsCompact K) {i : Fin d}
    (h : ∀ z ∈ K, z i < 0) : ∃ a > 0, ∀ z ∈ K, z i ≤ -a := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨z0, hz0, hmax⟩ := hK.exists_isMaxOn hne (continuous_apply i).continuousOn
  refine ⟨-(z0 i), by linarith [h z0 hz0], fun z hz => ?_⟩
  have := hmax hz
  simp only [Set.mem_setOf_eq] at this
  linarith

theorem exists_le_coord_pos {K : Set (Fin d → ℝ)} (hK : IsCompact K) {i : Fin d}
    (h : ∀ z ∈ K, 0 < z i) : ∃ b > 0, ∀ z ∈ K, b ≤ z i := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hne (continuous_apply i).continuousOn
  exact ⟨z0 i, h z0 hz0, fun z hz => hmin hz⟩

theorem le_dist_of_coord_le {p q : Fin d → ℝ} (k : Fin d) {η : ℝ} (h : p k + η ≤ q k) :
    η ≤ dist p q := by
  have h1 : |p k - q k| ≤ dist p q := by rw [← Real.dist_eq]; exact dist_le_pi_dist p q k
  have h2 : q k - p k ≤ |p k - q k| := by rw [abs_sub_comm]; exact le_abs_self _
  linarith

/-! ## The slots of a two-centre configuration -/

theorem slot_cases {m : ℕ} (a : Fin (m + (2 + m))) :
    (∃ l : Fin m, a = Fin.castAdd (2 + m) l) ∨ a = centreIdx₁ m ∨ a = centreIdx₂ m ∨
      ∃ l : Fin m, a = Fin.natAdd m (Fin.natAdd 2 l) := by
  induction a using Fin.addCases with
  | left l => exact Or.inl ⟨l, rfl⟩
  | right b =>
    induction b using Fin.addCases with
    | left c =>
      fin_cases c
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    | right l => exact Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))

theorem castAdd_ne_c₁ {m : ℕ} (l : Fin m) : Fin.castAdd (2 + m) l ≠ centreIdx₁ m := by
  intro h; have := congrArg Fin.val h; simp [centreIdx₁] at this <;> omega

theorem castAdd_ne_c₂ {m : ℕ} (l : Fin m) : Fin.castAdd (2 + m) l ≠ centreIdx₂ m := by
  intro h; have := congrArg Fin.val h; simp [centreIdx₂] at this <;> omega

theorem natAdd_ne_c₁ {m : ℕ} (l : Fin m) : Fin.natAdd m (Fin.natAdd 2 l) ≠ centreIdx₁ m := by
  intro h; have := congrArg Fin.val h; simp [centreIdx₁] at this <;> omega

theorem natAdd_ne_c₂ {m : ℕ} (l : Fin m) : Fin.natAdd m (Fin.natAdd 2 l) ≠ centreIdx₂ m := by
  intro h; have := congrArg Fin.val h; simp [centreIdx₂] at this <;> omega

theorem c₁_ne_c₂ (m : ℕ) : centreIdx₁ m ≠ centreIdx₂ m := by
  intro h; have := congrArg Fin.val h; simp [centreIdx₁, centreIdx₂] at this

/-- The configuration at which `twoLineMoment` reads `S`. -/
noncomputable def twoPoint (P : PlanarFrame d) {m : ℕ} (x : Fin (m + (2 + m)) → Fin d → ℝ)
    (w : Fin d → ℝ) : Fin (m + (2 + m)) → Fin d → ℝ :=
  Function.update (Function.update x (centreIdx₁ m) (P.perp (x (centreIdx₁ m))))
    (centreIdx₂ m) (P.perp (x (centreIdx₂ m)) + w)

section slots

variable (P : PlanarFrame d) {m : ℕ} (x : Fin (m + (2 + m)) → Fin d → ℝ) (w : Fin d → ℝ)

theorem twoPoint_castAdd (l : Fin m) :
    twoPoint P x w (Fin.castAdd (2 + m) l) = x (Fin.castAdd (2 + m) l) := by
  rw [twoPoint, Function.update_apply, if_neg (castAdd_ne_c₂ l), Function.update_apply,
    if_neg (castAdd_ne_c₁ l)]

theorem twoPoint_c₁ : twoPoint P x w (centreIdx₁ m) = P.perp (x (centreIdx₁ m)) := by
  rw [twoPoint, Function.update_apply, if_neg (c₁_ne_c₂ m), Function.update_apply, if_pos rfl]

theorem twoPoint_c₂ : twoPoint P x w (centreIdx₂ m) = P.perp (x (centreIdx₂ m)) + w := by
  rw [twoPoint, Function.update_apply, if_pos rfl]

theorem twoPoint_natAdd (l : Fin m) :
    twoPoint P x w (Fin.natAdd m (Fin.natAdd 2 l)) = x (Fin.natAdd m (Fin.natAdd 2 l)) := by
  rw [twoPoint, Function.update_apply, if_neg (natAdd_ne_c₂ l), Function.update_apply,
    if_neg (natAdd_ne_c₁ l)]

variable (gm gp : Fin m → (Fin d → ℝ) → ℝ) (ρ : ℝ × ℝ → ℝ) (fm fp : (Fin d → ℝ) → ℝ)

theorem twoTests_castAdd (l : Fin m) :
    twoTests P gm gp ρ fm fp w (Fin.castAdd (2 + m) l) = gm l := by
  simp [twoTests, Fin.append_left]

theorem twoTests_c₁ :
    twoTests P gm gp ρ fm fp w (centreIdx₁ m) = fun z => ρ (P.L z, P.Y z) * fm z := by
  simp [twoTests, centreIdx₁, Fin.append_left, Fin.append_right]

theorem twoTests_c₂ :
    twoTests P gm gp ρ fm fp w (centreIdx₂ m) = fun z => ρ (P.L z, P.Y z) * fp z := by
  simp [twoTests, centreIdx₂, Fin.append_left, Fin.append_right]

theorem twoTests_natAdd (l : Fin m) :
    twoTests P gm gp ρ fm fp w (Fin.natAdd m (Fin.natAdd 2 l)) = fun z => gp l (z - w) := by
  simp [twoTests, Fin.append_right]

theorem integral_norm_twoTests (l : Fin (m + (2 + m))) :
    ∫ z, ‖twoTests P gm gp ρ fm fp w l z‖ = ∫ z, ‖twoTests P gm gp ρ fm fp 0 l z‖ := by
  rcases slot_cases l with ⟨l, rfl⟩ | rfl | rfl | ⟨l, rfl⟩
  · rw [twoTests_castAdd, twoTests_castAdd]
  · rw [twoTests_c₁, twoTests_c₁]
  · rw [twoTests_c₂, twoTests_c₂]
  · rw [twoTests_natAdd, twoTests_natAdd]
    simp only [sub_zero]
    exact integral_sub_right_eq_self (fun z => ‖gp l z‖) w

end slots

/-! ## The geometry: separation uniform in `r` -/

/-- **Separation of a two-centre configuration, uniform in `r ≥ 0`** (in the frame rotated back
by `θ`): outer `−` slots in the supports of `gm`, centre `1` on the axis over `fm`, centre `2` on
the axis over `fp` shifted by `r e_i`, outer `+` slots in `r e_i +` the supports of `gp`. -/
theorem twoConfig_sep {i j : Fin d} (hij : i ≠ j) {m : ℕ} (c : TwoConfig d m i j)
    (hperp : Disjoint ((coordFrame hij).perp '' tsupport c.fm)
      ((coordFrame hij).perp '' tsupport c.fp)) :
    ∃ δ > 0, ∀ r : ℝ, 0 ≤ r → ∀ u : Fin (m + (2 + m)) → Fin d → ℝ,
      (∀ l, u (Fin.castAdd (2 + m) l) ∈ tsupport (c.gm.g l)) →
      (∃ p ∈ tsupport c.fm, u (centreIdx₁ m) = (coordFrame hij).perp p) →
      (∃ p ∈ tsupport c.fp,
        u (centreIdx₂ m) = (coordFrame hij).perp p + r • Pi.single i 1) →
      (∀ l, u (Fin.natAdd m (Fin.natAdd 2 l)) - r • Pi.single i 1 ∈ tsupport (c.gp.g l)) →
      ∀ a b, a ≠ b → δ ≤ dist (u a) (u b) := by
  classical
  obtain ⟨a0, ha0, hma⟩ := exists_coord_le_neg (i := i)
    (isCompact_iUnion fun l => (c.gm.cpt l).isCompact) fun z hz => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hz
      exact (c.gm.sub l hl).1
  obtain ⟨b0, hb0, hpb⟩ := exists_le_coord_pos (i := i)
    (isCompact_iUnion fun l => (c.gp.cpt l).isCompact) fun z hz => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hz
      exact (c.gp.sub l hl).1
  obtain ⟨εm, hεm, hdm⟩ := exists_pos_le_dist
    (D := ⋃ p : {p : Fin m × Fin m // p.1 ≠ p.2},
      tsupport (c.gm.g p.1.1) ×ˢ tsupport (c.gm.g p.1.2))
    (isCompact_iUnion fun p => (c.gm.cpt _).isCompact.prod (c.gm.cpt _).isCompact)
    fun q hq => by
      obtain ⟨p, hp⟩ := mem_iUnion.1 hq
      refine dist_pos.2 fun h => Set.disjoint_left.1 (c.gm.sep p.2) hp.1 ?_
      rw [h]; exact hp.2
  obtain ⟨εp, hεp, hdp⟩ := exists_pos_le_dist
    (D := ⋃ p : {p : Fin m × Fin m // p.1 ≠ p.2},
      tsupport (c.gp.g p.1.1) ×ˢ tsupport (c.gp.g p.1.2))
    (isCompact_iUnion fun p => (c.gp.cpt _).isCompact.prod (c.gp.cpt _).isCompact)
    fun q hq => by
      obtain ⟨p, hp⟩ := mem_iUnion.1 hq
      refine dist_pos.2 fun h => Set.disjoint_left.1 (c.gp.sep p.2) hp.1 ?_
      rw [h]; exact hp.2
  obtain ⟨εc, hεc, hdc⟩ := exists_pos_le_dist
    ((c.fm_cpt.isCompact.image (continuous_perp hij)).prod
      (c.fp_cpt.isCompact.image (continuous_perp hij)))
    fun q hq => by
      refine dist_pos.2 fun h => Set.disjoint_left.1 hperp hq.1 ?_
      rw [h]; exact hq.2
  refine ⟨min (min a0 b0) (min (min εm εp) εc),
    lt_min (lt_min ha0 hb0) (lt_min (lt_min hεm hεp) hεc), ?_⟩
  intro r hr u hM h1 h2 hP
  set δ := min (min a0 b0) (min (min εm εp) εc)
  have hδa : δ ≤ a0 := (min_le_left _ _).trans (min_le_left _ _)
  have hδb : δ ≤ b0 := (min_le_left _ _).trans (min_le_right _ _)
  have hδm : δ ≤ εm := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδp : δ ≤ εp := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδc : δ ≤ εc := (min_le_right _ _).trans (min_le_right _ _)
  have hMi : ∀ l, u (Fin.castAdd (2 + m) l) i ≤ -a0 := fun l =>
    hma _ (mem_iUnion.2 ⟨l, hM l⟩)
  obtain ⟨p1, hp1, hu1⟩ := h1
  obtain ⟨p2, hp2, hu2⟩ := h2
  have h1i : u (centreIdx₁ m) i = 0 := by rw [hu1]; exact perp_apply_i hij p1
  have h2i : u (centreIdx₂ m) i = r := by rw [hu2]; simp [perp_apply_i hij]
  have hPi : ∀ l, r + b0 ≤ u (Fin.natAdd m (Fin.natAdd 2 l)) i := fun l => by
    have := hpb _ (mem_iUnion.2 ⟨l, hP l⟩)
    simp at this
    linarith
  have hc12 : δ ≤ dist (u (centreIdx₁ m)) (u (centreIdx₂ m)) := by
    rw [hu1, hu2]
    exact (hδc.trans (hdc (_, _) ⟨⟨p1, hp1, rfl⟩, ⟨p2, hp2, rfl⟩⟩)).trans
      (dist_perp_le hij p1 p2 r)
  intro a b hab
  rcases slot_cases a with ⟨l, rfl⟩ | rfl | rfl | ⟨l, rfl⟩ <;>
    rcases slot_cases b with ⟨l', rfl⟩ | rfl | rfl | ⟨l', rfl⟩
  -- outer − / outer −
  · have hll : l ≠ l' := fun h => hab (by rw [h])
    exact hδm.trans (hdm (u _, u _) (mem_iUnion.2 ⟨⟨(l, l'), hll⟩, hM l, hM l'⟩))
  · exact le_dist_of_coord_le i (by linarith [hMi l])
  · exact le_dist_of_coord_le i (by linarith [hMi l])
  · exact le_dist_of_coord_le i (by linarith [hMi l, hPi l'])
  -- centre 1
  · rw [dist_comm]; exact le_dist_of_coord_le i (by linarith [hMi l'])
  · exact absurd rfl hab
  · exact hc12
  · exact le_dist_of_coord_le i (by linarith [hPi l'])
  -- centre 2
  · rw [dist_comm]; exact le_dist_of_coord_le i (by linarith [hMi l'])
  · rw [dist_comm]; exact hc12
  · exact absurd rfl hab
  · exact le_dist_of_coord_le i (by linarith [hPi l'])
  -- outer +
  · rw [dist_comm]; exact le_dist_of_coord_le i (by linarith [hMi l', hPi l])
  · rw [dist_comm]; exact le_dist_of_coord_le i (by linarith [hPi l])
  · rw [dist_comm]; exact le_dist_of_coord_le i (by linarith [hPi l])
  · have hll : l ≠ l' := fun h => hab (by rw [h])
    rw [← dist_sub_right _ _ (r • Pi.single i 1)]
    exact hδp.trans (hdp (_, _) (mem_iUnion.2 ⟨⟨(l, l'), hll⟩, hP l, hP l'⟩))

/-- On the support of the test product, the configuration read by `evenQr` is `δ / 2`-separated,
with `δ` from `twoConfig_sep` (independent of `r`). -/
theorem sep_twoPoint {i j : Fin d} (hij : i ≠ j) {m : ℕ} (c : TwoConfig d m i j) (θ : ℝ)
    {δ : ℝ}
    (hsep : ∀ r : ℝ, 0 ≤ r → ∀ u : Fin (m + (2 + m)) → Fin d → ℝ,
      (∀ l, u (Fin.castAdd (2 + m) l) ∈ tsupport (c.gm.g l)) →
      (∃ p ∈ tsupport c.fm, u (centreIdx₁ m) = (coordFrame hij).perp p) →
      (∃ p ∈ tsupport c.fp,
        u (centreIdx₂ m) = (coordFrame hij).perp p + r • Pi.single i 1) →
      (∀ l, u (Fin.natAdd m (Fin.natAdd 2 l)) - r • Pi.single i 1 ∈ tsupport (c.gp.g l)) →
      ∀ a b, a ≠ b → δ ≤ dist (u a) (u b))
    {r : ℝ} (hr : 0 ≤ r) (x : Fin (m + (2 + m)) → Fin d → ℝ)
    (h0 : ∏ l, twoTests (coordFrame hij) (rotTests i j c.gm.g θ) (rotTests i j c.gp.g θ) c.ρ
      c.fm c.fp (r • planeRot i j θ (coordFrame hij).e) l (x l) ≠ 0) :
    ∀ a b, a ≠ b → δ / 2 ≤
      dist (twoPoint (coordFrame hij) x (r • planeRot i j θ (coordFrame hij).e) a)
        (twoPoint (coordFrame hij) x (r • planeRot i j θ (coordFrame hij).e) b) := by
  set P := coordFrame hij
  set w := r • planeRot i j θ P.e
  have hprod := fun l => Finset.prod_ne_zero_iff.1 h0 l (Finset.mem_univ l)
  have hw : planeRot i j (-θ) w = r • Pi.single i 1 := by
    rw [planeRot_smul', planeRot_neg_planeRot hij]; rfl
  set u : Fin (m + (2 + m)) → Fin d → ℝ := fun a => planeRot i j (-θ) (twoPoint P x w a)
  have hM : ∀ l, u (Fin.castAdd (2 + m) l) ∈ tsupport (c.gm.g l) := fun l => by
    have := hprod (Fin.castAdd (2 + m) l)
    rw [twoTests_castAdd] at this
    simp only [u, twoPoint_castAdd]
    exact subset_tsupport _ this
  have h1 : ∃ p ∈ tsupport c.fm, u (centreIdx₁ m) = P.perp p := by
    have := hprod (centreIdx₁ m)
    rw [twoTests_c₁] at this
    exact ⟨_, subset_tsupport _ (right_ne_zero_of_mul this), by
      simp only [u, twoPoint_c₁, P, planeRot_perp hij]⟩
  have h2 : ∃ p ∈ tsupport c.fp, u (centreIdx₂ m) = P.perp p + r • Pi.single i 1 := by
    have := hprod (centreIdx₂ m)
    rw [twoTests_c₂] at this
    refine ⟨_, subset_tsupport _ (right_ne_zero_of_mul this), ?_⟩
    simp only [u, twoPoint_c₂]
    rw [planeRot_add', hw, planeRot_perp hij]
  have hP : ∀ l, u (Fin.natAdd m (Fin.natAdd 2 l)) - r • Pi.single i 1 ∈
      tsupport (c.gp.g l) := fun l => by
    have := hprod (Fin.natAdd m (Fin.natAdd 2 l))
    rw [twoTests_natAdd] at this
    have e : u (Fin.natAdd m (Fin.natAdd 2 l)) - r • Pi.single i 1 =
        planeRot i j (-θ) (x (Fin.natAdd m (Fin.natAdd 2 l)) - w) := by
      simp only [u, twoPoint_natAdd]
      rw [planeRot_sub', hw]
    rw [e]
    exact subset_tsupport _ this
  intro a b hab
  have h := hsep r hr u hM h1 h2 hP a b hab
  have h' := dist_planeRot_le hij (-θ) (twoPoint P x w a) (twoPoint P x w b)
  linarith

/-! ## Integrability of the tests -/

theorem integrable_twoTests {i j : Fin d} (hij : i ≠ j) {m : ℕ} (c : TwoConfig d m i j)
    (θ : ℝ) (w : Fin d → ℝ) (l : Fin (m + (2 + m))) :
    Integrable (fun z => ‖twoTests (coordFrame hij) (rotTests i j c.gm.g θ)
      (rotTests i j c.gp.g θ) c.ρ c.fm c.fp w l z‖) := by
  refine Integrable.norm ?_
  have hLY : Continuous fun z : Fin d → ℝ => ((coordFrame hij).L z, (coordFrame hij).Y z) :=
    ((coordFrame hij).L.continuous_of_finiteDimensional).prodMk
      ((coordFrame hij).Y.continuous_of_finiteDimensional)
  rcases slot_cases l with ⟨l, rfl⟩ | rfl | rfl | ⟨l, rfl⟩
  · rw [twoTests_castAdd]
    exact ((c.gm.cont l).comp (continuous_planeRot' (-θ))).integrable_of_hasCompactSupport
      (hasCompactSupport_comp_rot hij (c.gm.cpt l) (-θ))
  · rw [twoTests_c₁]
    exact ((c.ρ_cont.comp hLY).mul c.fm_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := fun z => c.ρ ((coordFrame hij).L z, (coordFrame hij).Y z))
        c.fm_cpt)
  · rw [twoTests_c₂]
    exact ((c.ρ_cont.comp hLY).mul c.fp_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := fun z => c.ρ ((coordFrame hij).L z, (coordFrame hij).Y z))
        c.fp_cpt)
  · rw [twoTests_natAdd]
    exact ((c.gp.cont l).comp ((continuous_planeRot' (-θ)).comp
      (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
      (hasCompactSupport_comp_rot_sub hij (c.gp.cpt l) (-θ) w)

/-! ## The bound -/

/-- **`Q_r` is bounded uniformly in `r > 0`** (Qiu `sec:two`, l.190), from the
diameter-independent density bound and third-coordinate-disjoint centre tests. -/
theorem evenQr_bounded {i j : Fin d} (hij : i ≠ j) {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ}
    (hS : SepUniformBound S) {m : ℕ} (c : TwoConfig d m i j)
    (hperp : Disjoint ((coordFrame hij).perp '' tsupport c.fm)
      ((coordFrame hij).perp '' tsupport c.fp)) (θ : ℝ) :
    ∃ C : ℝ, ∀ r > 0, ‖evenQr hij S m c r θ‖ ≤ C := by
  classical
  obtain ⟨δ, hδ, hsep⟩ := twoConfig_sep hij c hperp
  obtain ⟨C, hC⟩ := hS (m + (2 + m)) (δ / 2) (by positivity)
  set P := coordFrame hij
  set gm' := rotTests i j c.gm.g θ
  set gp' := rotTests i j c.gp.g θ
  refine ⟨C * ∏ l, ∫ z, ‖twoTests P gm' gp' c.ρ c.fm c.fp 0 l z‖, fun r hr => ?_⟩
  set w := r • planeRot i j θ P.e
  have e : evenQr hij S m c r θ =
      ∫ x, S (m + (2 + m)) (twoPoint P x w) * ∏ l, twoTests P gm' gp' c.ρ c.fm c.fp w l (x l) :=
    rfl
  have hpt : ∀ x : Fin (m + (2 + m)) → Fin d → ℝ,
      ‖S (m + (2 + m)) (twoPoint P x w) * ∏ l, twoTests P gm' gp' c.ρ c.fm c.fp w l (x l)‖ ≤
        C * ∏ l, ‖twoTests P gm' gp' c.ρ c.fm c.fp w l (x l)‖ := by
    intro x
    by_cases h0 : ∏ l, twoTests P gm' gp' c.ρ c.fm c.fp w l (x l) = 0
    · rw [h0, mul_zero, norm_zero, ← norm_prod, h0, norm_zero, mul_zero]
    · rw [norm_mul, norm_prod]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      rw [Real.norm_eq_abs]
      exact hC _ (sep_twoPoint hij c θ hsep hr.le x h0)
  have hint : Integrable (fun x : Fin (m + (2 + m)) → Fin d → ℝ =>
      C * ∏ l, ‖twoTests P gm' gp' c.ρ c.fm c.fp w l (x l)‖) :=
    (Integrable.fintype_prod fun l => integrable_twoTests hij c θ w l).const_mul C
  rw [e]
  refine (norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
    (fun l z => ‖twoTests P gm' gp' c.ρ c.fm c.fp w l z‖)]
  congr 1
  exact Finset.prod_congr rfl fun l _ => integral_norm_twoTests P w gm' gp' c.ρ c.fm c.fp l

/-- **`EvenQBounded`** (AngularPinned) from the diameter-independent density bound, for
configurations whose centre tests are disjoint after the axis projection (Qiu's "disjoint compact
supports in the third coordinate"; becomes `c.f_perp` once `TwoConfig` carries that field). -/
theorem evenQBounded_of_sepUniformBound {i j : Fin d} (hij : i ≠ j)
    {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ} (hS : SepUniformBound S)
    (hperp : ∀ m (c : TwoConfig d m i j), Disjoint ((coordFrame hij).perp '' tsupport c.fm)
      ((coordFrame hij).perp '' tsupport c.fp)) :
    EvenQBounded hij S :=
  fun m c θ => evenQr_bounded hij hS c (hperp m c) θ

end StatMech.Ising.Scaling.AngularInduction
