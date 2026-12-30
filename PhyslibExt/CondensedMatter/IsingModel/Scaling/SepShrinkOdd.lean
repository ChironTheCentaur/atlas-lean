/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepExtensionMoment
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularPinned

/-!
# Shrinking the smeared odd-order line function to points (rung E5a)

Qiu, `angle.tex` l.200: "concentrate the test functions ... shrink". For the pinned odd-order
angular function `oddQ hij S m c` (#1202, `AngularPinned`):

* `eq_zero_of_pos_tests`: a function continuous on an open `V` whose integral against
  nonnegative tests concentrated at `x₀` (positive at `x₀`, support in any small ball) vanishes is
  zero at `x₀`.
* `oddQ_eq_integral`: the change of variables that moves the rotation from the outer tests onto
  the density: `oddQ θ = ∫ S (R_{-θ} (Φ x)) ∏ tests(x)`, `Φ` the projection of the centre slot
  onto the axis (`R_θ` fixes the axis).
* `rot_invariant_of_oddQ_const`: constant `oddQ` for every configuration gives `S ∘ R_θ = S` at
  every separated configuration with centre on the axis and outer groups in the two narrow
  sectors (point tents, `eq_zero_of_pos_tests`).
* `oddU`: those configurations, translated: a nonempty open subset of `sepSet` on which
  `S ∘ R_θ = S` (translation invariance of `S`).
* `extConst_pinned`: the `extConst` field of `PinnedInputs` (#1202 @ 0caff0f46e), exactly as
  stated, from real analyticity of the separated density on `sepSet` (named hypothesis `han`,
  owned by the analyticity thread) via `rotInvariantSep_of_open` (#1214).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.SepExtension

open Set Filter Topology MeasureTheory Metric
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.AngularInduction
open StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ}

/-! ## Concentrated nonnegative tests detect the value at a point -/

/-- **Pointwise value from concentrated tests.** If `g` is continuous on the open set `V ∋ x₀`
and `∫ g T = 0` for nonnegative continuous tests `T` with `T x₀ > 0` supported in arbitrarily
small closed balls around `x₀`, then `g x₀ = 0`. -/
theorem eq_zero_of_pos_tests {n : ℕ} {g : (Fin n → Fin d → ℝ) → ℝ}
    {V : Set (Fin n → Fin d → ℝ)} (hV : IsOpen V) (hg : ContinuousOn g V)
    {x₀ : Fin n → Fin d → ℝ} (hx₀ : x₀ ∈ V)
    (h : ∀ ε > 0, closedBall x₀ ε ⊆ V → ∃ T : (Fin n → Fin d → ℝ) → ℝ, Continuous T ∧
      (∀ x, 0 ≤ T x) ∧ 0 < T x₀ ∧ tsupport T ⊆ closedBall x₀ ε ∧ ∫ x, g x * T x = 0) :
    g x₀ = 0 := by
  by_contra hne
  set g' : (Fin n → Fin d → ℝ) → ℝ := fun x => g x₀ * g x with hg'
  have hpos : 0 < g' x₀ := by simp only [hg']; exact mul_self_pos.2 hne
  have hcont : ContinuousAt g' x₀ :=
    (continuousOn_const.mul hg).continuousAt (hV.mem_nhds hx₀)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hcont.eventually (lt_mem_nhds hpos)).and (hV.mem_nhds hx₀))
  have hcl : closedBall x₀ (ε / 2) ⊆ ball x₀ ε := closedBall_subset_ball (by linarith)
  obtain ⟨T, hTc, hT0, hTx, hTs, hTi⟩ :=
    h (ε / 2) (by linarith) (fun x hx => (hball (hcl hx)).2)
  have hInt : Integrable (fun x => g' x * T x) :=
    integrable_of_tsupport hV ((continuousOn_const.mul hg).mul hTc.continuousOn)
      (isCompact_closedBall x₀ (ε / 2)) (fun x hx => (hball (hcl hx)).2)
      (tsupport_mul_subset_right.trans hTs)
  have hnn : 0 ≤ fun x => g' x * T x := by
    intro x
    by_cases hx : T x = 0
    · simp [hx]
    · exact mul_nonneg (hball (hcl (hTs (subset_tsupport _ hx)))).1.le (hT0 x)
  have hsupp : Function.support T ⊆ Function.support (fun x => g' x * T x) := by
    intro x hx
    exact mul_ne_zero (hball (hcl (hTs (subset_tsupport _ hx)))).1.ne' hx
  have hposI : 0 < ∫ x, g' x * T x := by
    rw [integral_pos_iff_support_of_nonneg hnn hInt]
    exact (IsOpen.measure_pos volume hTc.isOpen_support ⟨x₀, hTx.ne'⟩).trans_le
      (measure_mono hsupp)
  have : ∫ x, g' x * T x = g x₀ * ∫ x, g x * T x := by
    rw [← integral_const_mul]; congr 1; funext x; simp only [hg']; ring
  rw [this, hTi, mul_zero] at hposI
  exact lt_irrefl _ hposI

/-! ## Tents -/

theorem tsupport_tent_subset (p : Fin d → ℝ) (r : ℝ) : tsupport (tent p r) ⊆ closedBall p r :=
  closure_minimal (fun y hy => le_of_lt (tent_ne_zero_iff.1 hy)) isClosed_closedBall

theorem hasCompactSupport_tent (p : Fin d → ℝ) (r : ℝ) : HasCompactSupport (tent p r) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_tent_subset p r)

theorem tent_self (p : Fin d → ℝ) (r : ℝ) : tent p r p = max 0 r := by simp [tent]

/-- A group of smooth tents of radius `r` at the points `p l`. -/
noncomputable def tentGroup {n : ℕ} (U : Set (Fin d → ℝ)) (p : Fin n → Fin d → ℝ) (r : ℝ)
    (hU : ∀ l, closedBall (p l) r ⊆ U) (hsep : ∀ l l', l ≠ l' → r + r < dist (p l) (p l')) :
    GroupData d n U where
  g l := stent (p l) r
  smooth l := contDiff_stent _ _
  cont l := continuous_stent _ _
  cpt l := hasCompactSupport_stent _ _
  sub l := (tsupport_stent_subset _ _).trans (hU l)
  sep l l' hll' := ((closedBall_disjoint_closedBall (hsep l l' hll')).mono
    (tsupport_stent_subset _ _) (tsupport_stent_subset _ _))

/-- The planar tent `q ↦ max 0 (r - dist q 0)` on `ℝ × ℝ`. -/
noncomputable def planarTent (r : ℝ) (q : ℝ × ℝ) : ℝ := max 0 (r - dist q 0)

theorem continuous_planarTent (r : ℝ) : Continuous (planarTent r) :=
  continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))

theorem tsupport_planarTent (r : ℝ) : tsupport (planarTent r) ⊆ closedBall 0 r := by
  refine closure_minimal (fun q hq => ?_) isClosed_closedBall
  rw [mem_closedBall]
  by_contra h
  exact hq (max_eq_left (by linarith [not_le.1 h]))

theorem planarTent_sub {r : ℝ} (hr : r < 1) :
    tsupport (planarTent r) ⊆ Ioo (-1) 1 ×ˢ Ioo (-1) 1 := by
  refine (tsupport_planarTent r).trans fun q hq => ?_
  rw [mem_closedBall, Prod.dist_eq] at hq
  have h1 := (le_max_left _ _).trans hq
  have h2 := (le_max_right _ _).trans hq
  rw [Real.dist_eq, Prod.fst_zero, sub_zero] at h1
  rw [Real.dist_eq, Prod.snd_zero, sub_zero] at h2
  exact ⟨⟨by linarith [neg_abs_le q.1], by linarith [le_abs_self q.1]⟩,
    ⟨by linarith [neg_abs_le q.2], by linarith [le_abs_self q.2]⟩⟩

theorem hasCompactSupport_planarTent (r : ℝ) : HasCompactSupport (planarTent r) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_planarTent r)

/-! ## Small radii -/

theorem eventually_closedBall_subset {E : Type*} [PseudoMetricSpace E] {U : Set E}
    (hU : IsOpen U) {p : E} (hp : p ∈ U) : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall p r ⊆ U := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU p hp
  have : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ε :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)
  exact this.mono fun r hr => (closedBall_subset_ball hr).trans hb

theorem eventually_mul_lt (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ r in 𝓝[>] (0 : ℝ), a * r < b := by
  have h : Tendsto (fun r : ℝ => a * r) (𝓝 0) (𝓝 (a * 0)) := tendsto_const_nhds.mul tendsto_id
  rw [mul_zero] at h
  exact (h.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hb)

theorem eventually_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r :=
  eventually_mem_nhdsWithin.mono fun _ hr => hr

/-- Eventually in `r → 0⁺`, `r + r` is below the distance of any two distinct points of a
configuration. -/
theorem eventually_sep {n : ℕ} {p : Fin n → Fin d → ℝ} (hp : Pairwise fun a b => p a ≠ p b) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b, a ≠ b → r + r < dist (p a) (p b) := by
  refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
  by_cases hab : a = b
  · exact Eventually.of_forall fun _ h => absurd hab h
  · exact ((eventually_mul_lt 2 (dist_pos.2 (hp hab))).mono fun r hr _ => by linarith)

/-! ## Axis and plane -/

theorem coordFrame_perp {i j : Fin d} (hij : i ≠ j) (z : Fin d → ℝ) :
    (AngularInduction.coordFrame hij).perp z = z - z i • Pi.single i 1 - z j • Pi.single j 1 := rfl

theorem coordFrame_perp_i {i j : Fin d} (hij : i ≠ j) (z : Fin d → ℝ) :
    (AngularInduction.coordFrame hij).perp z i = 0 := by
  simpa [AngularInduction.coordFrame] using (AngularInduction.coordFrame hij).L_perp z

theorem coordFrame_perp_j {i j : Fin d} (hij : i ≠ j) (z : Fin d → ℝ) :
    (AngularInduction.coordFrame hij).perp z j = 0 := by
  simpa [AngularInduction.coordFrame] using (AngularInduction.coordFrame hij).Y_perp z

theorem coordFrame_perp_of_axis {i j : Fin d} (hij : i ≠ j) {z : Fin d → ℝ} (hzi : z i = 0)
    (hzj : z j = 0) : (AngularInduction.coordFrame hij).perp z = z := by
  rw [coordFrame_perp hij, hzi, hzj]; simp

theorem continuous_perp (P : PlanarFrame d) : Continuous P.perp := by
  have hL := P.L.continuous_of_finiteDimensional
  have hY := P.Y.continuous_of_finiteDimensional
  unfold PlanarFrame.perp
  fun_prop

theorem planeRot_of_axis {i j : Fin d} (s : ℝ) {z : Fin d → ℝ} (hzi : z i = 0)
    (hzj : z j = 0) : planeRot i j s z = z := by
  funext l
  by_cases hli : l = i
  · subst hli; simp [planeRot, hzi, hzj]
  by_cases hlj : l = j
  · subst hlj; simp [planeRot, hli, hzi, hzj]
  · simp [planeRot, hli, hlj]

theorem rot_perp {i j : Fin d} (hij : i ≠ j) (s : ℝ) (z : Fin d → ℝ) :
    (coordRot hij).rot s ((AngularInduction.coordFrame hij).perp z) = (AngularInduction.coordFrame hij).perp z :=
  planeRot_of_axis _ (coordFrame_perp_i hij z) (coordFrame_perp_j hij z)

theorem planeRot_add_vec (i j : Fin d) (s : ℝ) (a b : Fin d → ℝ) :
    planeRot i j s (a + b) = planeRot i j s a + planeRot i j s b := by
  funext l
  simp only [planeRot, Pi.add_apply]
  split_ifs <;> ring

theorem rot_add_vec {i j : Fin d} (hij : i ≠ j) (s : ℝ) (a b : Fin d → ℝ) :
    (coordRot hij).rot s (a + b) = (coordRot hij).rot s a + (coordRot hij).rot s b :=
  planeRot_add_vec i j _ a b

theorem rotTests_rot {i j : Fin d} (hij : i ≠ j) {n : ℕ} (g : Fin n → (Fin d → ℝ) → ℝ) (θ : ℝ)
    (l : Fin n) (z : Fin d → ℝ) : rotTests i j g θ l ((coordRot hij).rot (-θ) z) = g l z := by
  show g l (planeRot i j (-θ) (planeRot i j (- -θ) z)) = g l z
  rw [planeRot_add hij]; simp [planeRot_zero]

/-! ## The partial rotation and the change of variables -/

/-- Rotate slot `l` by the angle `τ l`. -/
noncomputable def partRot {i j : Fin d} (hij : i ≠ j) {n : ℕ} (τ : Fin n → ℝ)
    (x : Fin n → Fin d → ℝ) : Fin n → Fin d → ℝ :=
  fun l => (coordRot hij).rot (τ l) (x l)

theorem partRot_measurePreserving {i j : Fin d} (hij : i ≠ j) {n : ℕ} (τ : Fin n → ℝ) :
    MeasurePreserving (partRot hij τ) volume volume :=
  measurePreserving_pi (fun _ => volume) (fun _ => volume) fun l =>
    planeRot_measurePreserving hij (-(τ l))

theorem partRot_measurableEmbedding {i j : Fin d} (hij : i ≠ j) {n : ℕ} (τ : Fin n → ℝ) :
    MeasurableEmbedding (partRot hij τ) :=
  (Homeomorph.piCongrRight fun l : Fin n =>
    (coordRot hij).homeo (τ l)).toMeasurableEquiv.measurableEmbedding

/-- The angles of the odd change of variables: `θ` on the outer slots, `0` at the centre. -/
noncomputable def oddτ (m : ℕ) (θ : ℝ) : Fin (m + (1 + m)) → ℝ :=
  Fin.append (fun _ => θ) (Fin.append (fun _ => 0) (fun _ => θ))

theorem oddτ_centre (m : ℕ) (θ : ℝ) : oddτ m θ (centreIdx m m) = 0 := by
  simp [oddτ, centreIdx]

theorem oddτ_of_ne {m : ℕ} (θ : ℝ) {l : Fin (m + (1 + m))} (hl : l ≠ centreIdx m m) :
    oddτ m θ l = θ := by
  refine Fin.addCases (motive := fun l => l ≠ centreIdx m m → oddτ m θ l = θ)
    (fun a _ => by simp [oddτ]) (fun b => ?_) l hl
  refine Fin.addCases (motive := fun b => Fin.natAdd m b ≠ centreIdx m m →
    oddτ m θ (Fin.natAdd m b) = θ) (fun c hc => ?_) (fun a _ => by simp [oddτ]) b
  exact absurd (by rw [Subsingleton.elim c 0]; rfl) hc

/-- The projection of the centre slot onto the axis (the argument of `S` in `lineMoment`). -/
noncomputable def oddΦ {i j : Fin d} (hij : i ≠ j) (m : ℕ) (x : Fin (m + (1 + m)) → Fin d → ℝ) :
    Fin (m + (1 + m)) → Fin d → ℝ :=
  Function.update x (centreIdx m m) ((AngularInduction.coordFrame hij).perp (x (centreIdx m m)))

theorem continuous_oddΦ {i j : Fin d} (hij : i ≠ j) (m : ℕ) : Continuous (oddΦ hij m) :=
  continuous_id.update _ ((continuous_perp _).comp (continuous_apply _))

theorem oddΦ_partRot {i j : Fin d} (hij : i ≠ j) (m : ℕ) (θ : ℝ)
    (x : Fin (m + (1 + m)) → Fin d → ℝ) :
    oddΦ hij m (partRot hij (oddτ m θ) x) = slotRot hij θ (oddΦ hij m x) := by
  funext l
  by_cases hl : l = centreIdx m m
  · subst hl
    simp only [oddΦ, Function.update_self, partRot, slotRot, oddτ_centre, (coordRot hij).zero]
    rw [rot_perp]
  · simp only [oddΦ, Function.update_of_ne hl, partRot, slotRot, oddτ_of_ne θ hl]

/-- The test product of a line configuration. -/
noncomputable def lineProd (P : PlanarFrame d) {m : ℕ} (gm gp : Fin m → (Fin d → ℝ) → ℝ)
    (ρ : ℝ × ℝ → ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin (m + (1 + m)) → Fin d → ℝ) : ℝ :=
  ∏ l, lineTests P gm gp ρ f l (x l)

theorem lineTests_rot {i j : Fin d} (hij : i ≠ j) {m : ℕ} (gm gp : Fin m → (Fin d → ℝ) → ℝ)
    (ρ : ℝ × ℝ → ℝ) (f : (Fin d → ℝ) → ℝ) (θ : ℝ) (l : Fin (m + (1 + m))) (z : Fin d → ℝ) :
    lineTests (AngularInduction.coordFrame hij) (rotTests i j gm θ) (rotTests i j gp θ) ρ f l
      ((coordRot hij).rot (oddτ m (-θ) l) z) = lineTests (AngularInduction.coordFrame hij) gm gp ρ f l z := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) l
  · simp only [lineTests, oddτ, Fin.append_left]; exact rotTests_rot hij gm θ a z
  refine Fin.addCases (fun c => ?_) (fun a => ?_) b
  · simp only [lineTests, oddτ, Fin.append_left, Fin.append_right, (coordRot hij).zero]
  · simp only [lineTests, oddτ, Fin.append_right]; exact rotTests_rot hij gp θ a z

/-- **The change of variables** (outer slots rotated back): the rotation of the outer tests in
`oddQ` becomes a rotation of the configuration in the density. -/
theorem oddQ_eq_integral {i j : Fin d} (hij : i ≠ j) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ)
    (m : ℕ) (c : OddConfig d m i j) (θ : ℝ) :
    oddQ hij S m c θ = ((∫ x, S (m + (1 + m)) (slotRot hij (-θ) (oddΦ hij m x)) *
      lineProd (AngularInduction.coordFrame hij) c.gm.g c.gp.g c.ρ c.f x : ℝ) : ℂ) := by
  simp only [oddQ, lineQ, lineMoment]
  congr 1
  rw [← (partRot_measurePreserving hij (oddτ m (-θ))).integral_comp
    (partRot_measurableEmbedding hij (oddτ m (-θ)))]
  congr 1
  funext x
  change S _ (oddΦ hij m (partRot hij (oddτ m (-θ)) x)) * _ = _
  rw [oddΦ_partRot]
  congr 1
  exact Finset.prod_congr rfl fun l _ => lineTests_rot hij _ _ _ _ θ l (x l)

/-! ## Point tests -/

theorem lineTests_nonneg {P : PlanarFrame d} {m : ℕ} {gm gp : Fin m → (Fin d → ℝ) → ℝ}
    {ρ : ℝ × ℝ → ℝ} {f : (Fin d → ℝ) → ℝ} (hgm : ∀ a z, 0 ≤ gm a z) (hgp : ∀ a z, 0 ≤ gp a z)
    (hρ : ∀ q, 0 ≤ ρ q) (hf : ∀ z, 0 ≤ f z) (l : Fin (m + (1 + m))) (z : Fin d → ℝ) :
    0 ≤ lineTests P gm gp ρ f l z := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) l
  · simp only [lineTests, Fin.append_left]; exact hgm a z
  refine Fin.addCases (fun c => ?_) (fun a => ?_) b
  · simp only [lineTests, Fin.append_left, Fin.append_right]; exact mul_nonneg (hρ _) (hf z)
  · simp only [lineTests, Fin.append_right]; exact hgp a z

theorem continuous_lineTests {P : PlanarFrame d} {m : ℕ} {gm gp : Fin m → (Fin d → ℝ) → ℝ}
    {ρ : ℝ × ℝ → ℝ} {f : (Fin d → ℝ) → ℝ} (hgm : ∀ a, Continuous (gm a))
    (hgp : ∀ a, Continuous (gp a)) (hρ : Continuous ρ) (hf : Continuous f)
    (l : Fin (m + (1 + m))) : Continuous (lineTests P gm gp ρ f l) := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) l
  · simp only [lineTests, Fin.append_left]; exact hgm a
  refine Fin.addCases (fun c => ?_) (fun a => ?_) b
  · simp only [lineTests, Fin.append_left, Fin.append_right]
    exact (hρ.comp (P.L.continuous_of_finiteDimensional.prodMk
      P.Y.continuous_of_finiteDimensional)).mul hf
  · simp only [lineTests, Fin.append_right]; exact hgp a

/-- **The odd base set**: separated configurations with the centre on the axis and the outer
groups in the negative and positive narrow sectors. -/
def oddBase {i j : Fin d} (_hij : i ≠ j) (m : ℕ) : Set (Fin (m + (1 + m)) → Fin d → ℝ) :=
  {x | x ∈ sepSet d (m + (1 + m)) ∧ x (centreIdx m m) i = 0 ∧ x (centreIdx m m) j = 0 ∧
    (∀ a : Fin m, x (Fin.castAdd (1 + m) a) ∈ negSector i j) ∧
    (∀ a : Fin m, x (Fin.natAdd m (Fin.natAdd 1 a)) ∈ posSector i j)}

theorem oddΦ_of_base {i j : Fin d} (hij : i ≠ j) {m : ℕ} {x : Fin (m + (1 + m)) → Fin d → ℝ}
    (hx : x ∈ oddBase hij m) : oddΦ hij m x = x := by
  simp only [oddΦ]
  rw [coordFrame_perp_of_axis hij hx.2.1 hx.2.2.1, Function.update_eq_self]

/-- **Shrinking to points (odd order)**: if `oddQ` is constant for every configuration, the
separated density is rotation invariant at every point of the base set. -/
theorem rot_invariant_of_oddQ_const [MomentScales d]
    {hd : 2 < d} {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ}
    (hS : ∀ n, IsSepDensity hd n (S n)) {i j : Fin d} (hij : i ≠ j) (m : ℕ)
    (hQ : ∀ c : OddConfig d m i j, ∀ x : ℝ, oddQ hij S m c x = oddQ hij S m c 0) (θ : ℝ)
    {X₀ : Fin (m + (1 + m)) → Fin d → ℝ} (hX₀ : X₀ ∈ oddBase hij m) :
    S _ (slotRot hij θ X₀) = S _ X₀ := by
  obtain ⟨hsep, hci, hcj, hneg, hpos⟩ := hX₀
  set V : Set (Fin (m + (1 + m)) → Fin d → ℝ) := oddΦ hij m ⁻¹' sepSet d _ with hV
  have hVo : IsOpen V := sepSet_isOpen.preimage (continuous_oddΦ hij m)
  have hcA : ContinuousOn (fun x => S _ (slotRot hij θ (oddΦ hij m x))) V :=
    (hS _).1.comp ((continuous_slotRot_joint hij).comp
      (continuous_const.prodMk (continuous_oddΦ hij m))).continuousOn
      fun x hx => slotRot_mem_sepSet hij θ hx
  have hcB : ContinuousOn (fun x => S _ (oddΦ hij m x)) V :=
    (hS _).1.comp (continuous_oddΦ hij m).continuousOn fun x hx => hx
  have hΦ : oddΦ hij m X₀ = X₀ := oddΦ_of_base hij ⟨hsep, hci, hcj, hneg, hpos⟩
  have hX₀V : X₀ ∈ V := by simp only [hV, mem_preimage, hΦ]; exact hsep
  have key := eq_zero_of_pos_tests (g := fun x => S _ (slotRot hij θ (oddΦ hij m x)) -
    S _ (oddΦ hij m x)) hVo (hcA.sub hcB) hX₀V ?_
  · simp only [hΦ] at key; linarith
  intro ε hε hεV
  -- the radius
  have hsepm : Pairwise fun a b : Fin m => X₀ (Fin.castAdd (1 + m) a) ≠ X₀ (Fin.castAdd (1 + m) b) :=
    fun a b hab h => hsep (fun e => hab (Fin.castAdd_injective _ _ e)) h
  have hsepp : Pairwise fun a b : Fin m => X₀ (Fin.natAdd m (Fin.natAdd 1 a)) ≠
      X₀ (Fin.natAdd m (Fin.natAdd 1 b)) :=
    fun a b hab h => hsep (fun e => hab (Fin.natAdd_injective _ _ (Fin.natAdd_injective _ _ e))) h
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < ε ∧ r < 1 ∧
      (∀ a, closedBall (X₀ (Fin.castAdd (1 + m) a)) r ⊆ negSector i j) ∧
      (∀ a, closedBall (X₀ (Fin.natAdd m (Fin.natAdd 1 a))) r ⊆ posSector i j) ∧
      (∀ a b, a ≠ b → r + r < dist (X₀ (Fin.castAdd (1 + m) a)) (X₀ (Fin.castAdd (1 + m) b))) ∧
      (∀ a b, a ≠ b → r + r < dist (X₀ (Fin.natAdd m (Fin.natAdd 1 a)))
        (X₀ (Fin.natAdd m (Fin.natAdd 1 b)))) := by
    refine eventually_pos.and (((eventually_mul_lt 1 hε).mono fun r h => by simpa using h).and
      (((eventually_mul_lt 1 one_pos).mono fun r h => by simpa using h).and
      ((Filter.eventually_all.2 fun a => eventually_closedBall_subset (isOpen_negSector i j)
        (hneg a)).and ((Filter.eventually_all.2 fun a => eventually_closedBall_subset
        (isOpen_posSector i j) (hpos a)).and ((eventually_sep hsepm).and (eventually_sep hsepp))))))
  obtain ⟨r, hr0, hrε, hr1, hbm, hbp, hdm, hdp⟩ := hev.exists
  let c : OddConfig d m i j :=
    { gm := tentGroup _ (fun a => X₀ (Fin.castAdd (1 + m) a)) r hbm hdm
      gp := tentGroup _ (fun a => X₀ (Fin.natAdd m (Fin.natAdd 1 a))) r hbp hdp
      ρ := planarTent r, ρ_cont := continuous_planarTent r
      ρ_cpt := hasCompactSupport_planarTent r, ρ_sub := planarTent_sub hr1
      f := tent (X₀ (centreIdx m m)) r, f_cont := continuous_tent _ _
      f_cpt := hasCompactSupport_tent _ _ }
  set T := lineProd (AngularInduction.coordFrame hij) c.gm.g c.gp.g c.ρ c.f with hT
  have hTc : Continuous T :=
    continuous_finsetProd _ fun l _ => (continuous_lineTests (fun a => continuous_stent _ _)
      (fun a => continuous_stent _ _) (continuous_planarTent r) (continuous_tent _ _) l).comp
      (continuous_apply l)
  have hT0 : ∀ x, 0 ≤ T x := fun x => Finset.prod_nonneg fun l _ =>
    lineTests_nonneg (fun a z => stent_nonneg _ _ _) (fun a z => stent_nonneg _ _ _)
      (fun q => le_max_left _ _) (fun z => tent_nonneg _ _ _) l (x l)
  -- each factor: nonzero only within `r` of `X₀ l`, positive at `X₀ l`
  have hfac : ∀ l (z : Fin d → ℝ),
      lineTests (AngularInduction.coordFrame hij) c.gm.g c.gp.g c.ρ c.f l z ≠ 0 → dist z (X₀ l) < r := by
    intro l
    refine Fin.addCases (fun a => ?_) (fun b => ?_) l
    · intro z hz; simp only [lineTests, Fin.append_left] at hz; exact stent_ne_zero_iff.1 hz
    refine Fin.addCases (fun e => ?_) (fun a => ?_) b
    · intro z hz
      simp only [lineTests, Fin.append_left, Fin.append_right] at hz
      have := tent_ne_zero_iff.1 (right_ne_zero_of_mul hz)
      rwa [show Fin.natAdd m (Fin.castAdd m e) = centreIdx m m by
        rw [Subsingleton.elim e 0]; rfl]
    · intro z hz; simp only [lineTests, Fin.append_right] at hz; exact stent_ne_zero_iff.1 hz
  have hfac0 : ∀ l, 0 < lineTests (AngularInduction.coordFrame hij) c.gm.g c.gp.g c.ρ c.f l (X₀ l) := by
    intro l
    refine Fin.addCases (fun a => ?_) (fun b => ?_) l
    · simp only [lineTests, Fin.append_left, c, tentGroup]; exact stent_self_pos _ hr0
    refine Fin.addCases (fun e => ?_) (fun a => ?_) b
    · have he : Fin.natAdd m (Fin.castAdd m e) = centreIdx m m := by
        rw [Subsingleton.elim e 0]; rfl
      simp only [lineTests, Fin.append_left, Fin.append_right, c]
      rw [he, tent_self]
      have hL : (AngularInduction.coordFrame hij).L (X₀ (centreIdx m m)) = 0 := by simpa [AngularInduction.coordFrame] using hci
      have hY : (AngularInduction.coordFrame hij).Y (X₀ (centreIdx m m)) = 0 := by simpa [AngularInduction.coordFrame] using hcj
      rw [hL, hY]
      simp only [planarTent, Prod.mk_zero_zero, dist_self, sub_zero]
      exact mul_pos (lt_max_of_lt_right hr0) (lt_max_of_lt_right hr0)
    · simp only [lineTests, Fin.append_right, c, tentGroup]; exact stent_self_pos _ hr0
  have hTX : 0 < T X₀ := Finset.prod_pos fun l _ => hfac0 l
  have hTs : tsupport T ⊆ closedBall X₀ r := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    refine ball_subset_closedBall ((mem_ball.2 ((dist_pi_lt_iff hr0).2 fun l => ?_)))
    exact hfac l (x l) fun h0 => hx (Finset.prod_eq_zero (Finset.mem_univ l) h0)
  have hKV : closedBall X₀ r ⊆ V := (closedBall_subset_closedBall hrε.le).trans hεV
  refine ⟨T, hTc, hT0, hTX, hTs.trans (closedBall_subset_closedBall hrε.le), ?_⟩
  -- the integral vanishes
  have hIA : Integrable fun x => S _ (slotRot hij θ (oddΦ hij m x)) * T x :=
    integrable_of_tsupport hVo (hcA.mul hTc.continuousOn) (isCompact_closedBall X₀ r) hKV
      (tsupport_mul_subset_right.trans hTs)
  have hIB : Integrable fun x => S _ (oddΦ hij m x) * T x :=
    integrable_of_tsupport hVo (hcB.mul hTc.continuousOn) (isCompact_closedBall X₀ r) hKV
      (tsupport_mul_subset_right.trans hTs)
  have hq := hQ c (-θ)
  rw [oddQ_eq_integral, oddQ_eq_integral, neg_neg, neg_zero] at hq
  simp only [slotRot_zero] at hq
  have hq' := Complex.ofReal_injective hq
  simp only [sub_mul]
  rw [integral_sub hIA hIB]
  exact sub_eq_zero.2 hq'

/-! ## The open set and `extConst` -/

/-- The planar part of a point of the plane `(i, j)`. -/
noncomputable def planarPart {i j : Fin d} (hij : i ≠ j) (z : Fin d → ℝ) : Fin d → ℝ :=
  z - (AngularInduction.coordFrame hij).perp z

theorem continuous_planarPart {i j : Fin d} (hij : i ≠ j) : Continuous (planarPart hij) :=
  continuous_id.sub (continuous_perp _)

/-- **The odd open set**: the base set translated by every vector, i.e. the separated
configurations whose outer groups lie in the narrow sectors seen from the centre's planar
position. -/
def oddU {i j : Fin d} (hij : i ≠ j) (m : ℕ) : Set (Fin (m + (1 + m)) → Fin d → ℝ) :=
  sepSet d _ ∩ (⋂ a : Fin m, {x | x (Fin.castAdd (1 + m) a) -
      planarPart hij (x (centreIdx m m)) ∈ negSector i j}) ∩
    ⋂ a : Fin m, {x | x (Fin.natAdd m (Fin.natAdd 1 a)) -
      planarPart hij (x (centreIdx m m)) ∈ posSector i j}

theorem isOpen_oddU {i j : Fin d} (hij : i ≠ j) (m : ℕ) : IsOpen (oddU hij m) := by
  refine (sepSet_isOpen.inter (isOpen_iInter_of_finite fun a => ?_)).inter
    (isOpen_iInter_of_finite fun a => ?_)
  · exact (isOpen_negSector i j).preimage ((continuous_apply _).sub
      ((continuous_planarPart hij).comp (continuous_apply _)))
  · exact (isOpen_posSector i j).preimage ((continuous_apply _).sub
      ((continuous_planarPart hij).comp (continuous_apply _)))

theorem oddU_subset {i j : Fin d} (hij : i ≠ j) (m : ℕ) : oddU hij m ⊆ sepSet d _ :=
  fun _ hx => hx.1.1

theorem tanδ_pos : 0 < tanδ := lt_trans (by norm_num) tanδ_gt

/-- The axis points `(l - m) e_i`. -/
noncomputable def oddWitness (i : Fin d) (m : ℕ) : Fin (m + (1 + m)) → Fin d → ℝ :=
  fun l => (((l : ℕ) : ℝ) - m) • Pi.single i 1

theorem oddU_nonempty {i j : Fin d} (hij : i ≠ j) (m : ℕ) : (oddU hij m).Nonempty := by
  have hc : oddWitness i m (centreIdx m m) = 0 := by
    simp [oddWitness, centreIdx]
  have hpl : planarPart hij (oddWitness i m (centreIdx m m)) = 0 := by
    rw [hc]; simp [planarPart, coordFrame_perp]
  refine ⟨oddWitness i m, ⟨⟨fun a b hab h => hab ?_, ?_⟩, ?_⟩⟩
  · have := congrFun h i
    simp only [oddWitness, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at this
    exact Fin.ext (by exact_mod_cast (sub_left_inj.1 this))
  · refine mem_iInter.2 fun a => ?_
    show oddWitness i m (Fin.castAdd (1 + m) a) - planarPart hij (oddWitness i m (centreIdx m m)) ∈
      negSector i j
    rw [hpl, sub_zero]
    simp only [oddWitness]
    have ha : ((Fin.castAdd (1 + m) a : ℕ) : ℝ) < m := by simp
    refine ⟨by simpa using ha, ?_⟩
    simp [hij.symm]
    have := tanδ_pos; nlinarith
  · refine mem_iInter.2 fun a => ?_
    show oddWitness i m (Fin.natAdd m (Fin.natAdd 1 a)) -
      planarPart hij (oddWitness i m (centreIdx m m)) ∈ posSector i j
    rw [hpl, sub_zero]
    simp only [oddWitness]
    have ha : (m : ℝ) < ((Fin.natAdd m (Fin.natAdd 1 a) : ℕ) : ℝ) := by
      simp; linarith [(Nat.cast_nonneg (a : ℕ) : (0 : ℝ) ≤ a)]
    refine ⟨by simpa using ha, ?_⟩
    simp [hij.symm]
    have := tanδ_pos; nlinarith

/-- **Invariance on the odd open set**: from constant `oddQ`, `S ∘ R_θ = S` on `oddU`. -/
theorem rot_invariant_on_oddU [MomentScales d] {hd : 2 < d} {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ}
    (hS : ∀ n, IsSepDensity hd n (S n)) {i j : Fin d} (hij : i ≠ j) (m : ℕ)
    (hQ : ∀ c : OddConfig d m i j, ∀ x : ℝ, oddQ hij S m c x = oddQ hij S m c 0) (θ : ℝ)
    {x : Fin (m + (1 + m)) → Fin d → ℝ} (hx : x ∈ oddU hij m) :
    S _ (slotRot hij θ x) = S _ x := by
  obtain ⟨⟨hsep, hneg⟩, hpos⟩ := hx
  set p := planarPart hij (x (centreIdx m m)) with hp
  set X₀ : Fin (m + (1 + m)) → Fin d → ℝ := fun l => x l + -p with hX₀
  have hX₀s : X₀ ∈ sepSet d _ := fun a b hab h => hsep hab (add_right_cancel h)
  have hX₀c : X₀ (centreIdx m m) = (AngularInduction.coordFrame hij).perp (x (centreIdx m m)) := by
    simp only [hX₀, hp, planarPart]; abel
  have hbase : X₀ ∈ oddBase hij m := by
    refine ⟨hX₀s, by rw [hX₀c]; exact coordFrame_perp_i hij _,
      by rw [hX₀c]; exact coordFrame_perp_j hij _, fun a => ?_, fun a => ?_⟩
    · have := mem_iInter.1 hneg a; simpa [hX₀, sub_eq_add_neg] using this
    · have := mem_iInter.1 hpos a; simpa [hX₀, sub_eq_add_neg] using this
  have hx : x = fun l => X₀ l + p := by funext l; simp [hX₀]
  have hrot : slotRot hij θ x = fun l => slotRot hij θ X₀ l + (coordRot hij).rot θ p := by
    funext l; rw [hx]; simp only [slotRot]; rw [rot_add_vec hij]
  rw [hrot, (hS _).translate _ (slotRot_mem_sepSet hij θ hX₀s),
    rot_invariant_of_oddQ_const hS hij m hQ θ hbase, hx, (hS _).translate _ hX₀s]

/-- **`extConst` of the pinned inputs** (#1202 @ 0caff0f46e), exactly as stated there, from the
real analyticity of the separated densities on `sepSet` (named hypothesis `han`). -/
theorem extConst_pinned [MomentScales d] (hd : 2 < d) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ)
    (hS : ∀ n, IsSepDensity hd n (S n)) (han : ∀ n, AnalyticOnNhd ℝ (S n) (sepSet d n))
    {i j : Fin d} (hij : i ≠ j) :
    ∀ m : ℕ, (∀ c : OddConfig d m i j, ∀ x : ℝ, oddQ hij S m c x = oddQ hij S m c 0) →
      RotInvariantSep (isingMoment hd) (coordRot hij).rot (2 * m + 1) := by
  intro m hQ
  rw [show 2 * m + 1 = m + (1 + m) by omega]
  exact rotInvariantSep_of_open (by omega) (hS _) (han _) hij (isOpen_oddU hij m)
    (oddU_nonempty hij m) (oddU_subset hij m) fun θ x hx => rot_invariant_on_oddU hS hij m hQ θ hx

end StatMech.Ising.Scaling.SepExtension
