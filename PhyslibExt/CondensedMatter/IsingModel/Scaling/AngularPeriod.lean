/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularMirrorRefute
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RotationGenerate

/-!
# Cubic period `π/2` of the pinned line functions (`perOdd`, `perEven`)

The fields `perOdd` and `perEven` of `AngularPinned.PinnedInputs`: Qiu's line functions are
`π/2`-periodic, by the cubic symmetry of the lattice.

The quarter turn `P = R_{π/2}` of the plane `(i, j)` is a signed permutation, so it leaves the limit
moments unchanged (`IsMomentLimit.signedPerm_invariant`, #1074) and therefore the separated density
(`IsSepDensity.comp_isometry`): `S (P ∘ x) = S x` on `sepSet`. Rotating the outer tests by `θ + π/2`
and substituting `x = P y` in the outer slots gives the configuration at angle `θ` with `P` applied
to every point: the centre slots are read on the axis `{x_i = x_j = 0}`, which `P` fixes, and the
second centre of the even configuration moves by `P w`. The centre profiles are not moved.

`S` is only pinned on `sepSet`, so the substitution is made under the integral where the
configuration has distinct points; the coincidence sets are null (`ae_ne_comp`).

* `oddQ_add_pi_div_two`, `evenQ_add_pi_div_two`: the two periods, from `IsSepDensity` alone;
* `perOdd_holds`, `perEven_holds`: the fields in the exact shape of `AngularInputs.perOdd`,
  `AngularInputs.perEven` for `Qo = oddQ hij S`, `Qe = evenQ hij S`.

Nothing about `S` beyond `IsSepDensity` is used. No rotation invariance at any order is used.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.AngularInduction

open MeasureTheory Set Filter Matrix
open scoped Real
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.SepDensity

variable {d : ℕ}

/-! ## The quarter turn -/

section quarter

variable {i j : Fin d}

theorem planeRot_sub (s : ℝ) (x y : Fin d → ℝ) :
    planeRot i j s (x - y) = planeRot i j s x - planeRot i j s y := by
  rw [← planeMat_mulVec, ← planeMat_mulVec, ← planeMat_mulVec, Matrix.mulVec_sub]

theorem planeRot_add' (s : ℝ) (x y : Fin d → ℝ) :
    planeRot i j s (x + y) = planeRot i j s x + planeRot i j s y := by
  rw [← planeMat_mulVec, ← planeMat_mulVec, ← planeMat_mulVec, Matrix.mulVec_add]

theorem planeRot_smul (s r : ℝ) (x : Fin d → ℝ) :
    planeRot i j s (r • x) = r • planeRot i j s x := by
  rw [← planeMat_mulVec, ← planeMat_mulVec, Matrix.mulVec_smul]

theorem sin_mul_cos_pi_div_two : Real.sin (π / 2) * Real.cos (π / 2) = 0 := by
  rw [Real.cos_pi_div_two, mul_zero]

/-- The quarter turn as an isometry of the sup norm. -/
noncomputable def quarterIso (hij : i ≠ j) : (Fin d → ℝ) ≃ᵢ (Fin d → ℝ) where
  toFun := planeRot i j (π / 2)
  invFun := planeRot i j (-(π / 2))
  left_inv z := by rw [planeRot_add hij, neg_add_cancel, planeRot_zero]
  right_inv z := by rw [planeRot_add hij, add_neg_cancel, planeRot_zero]
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← planeRot_sub,
      norm_planeRot_eq hij sin_mul_cos_pi_div_two]

theorem quarterIso_apply (hij : i ≠ j) (z : Fin d → ℝ) :
    quarterIso hij z = planeRot i j (π / 2) z := rfl

theorem measurePreserving_planeRot (hij : i ≠ j) (s : ℝ) :
    MeasurePreserving (planeRot i j s) (volume : Measure (Fin d → ℝ)) volume := by
  have h : IsOrth (planeMat (d := d) i j s) := planeMat_orth hij s
  have e : (planeMat (d := d) i j s).mulVec = planeRot i j s := funext (planeMat_mulVec i j s)
  rw [← e]
  exact h.measurePreserving_mulVec

/-- The quarter turn is a signed permutation. -/
theorem planeRot_pi_div_two_eq_signedPermR (hij : i ≠ j) :
    planeRot i j (π / 2) =
      signedPermR (Equiv.swap i j) (fun l => if l = i then -1 else 1) := by
  funext z l
  by_cases hli : l = i
  · subst hli
    simp [planeRot_i, signedPermR, Real.cos_pi_div_two, Real.sin_pi_div_two]
  by_cases hlj : l = j
  · subst hlj
    simp [planeRot_j hij, signedPermR, Real.cos_pi_div_two, Real.sin_pi_div_two, hli,
      Equiv.swap_apply_right]
  rw [planeRot_other hli hlj]
  simp [signedPermR, hli, Equiv.swap_apply_of_ne_of_ne hli hlj]

/-- **The limit moments are unchanged by the quarter turn** (cubic symmetry, any boxes). -/
theorem isingMoment_quarter [MomentScales d] (hd : 2 < d) (hij : i ≠ j) {k : ℕ}
    (t : Fin k → (Fin d → ℝ) → ℝ) (A A' : Fin k → ℕ) (ht : ∀ l, Continuous (t l))
    (hA : ∀ l, 1 ≤ A l) (hA' : ∀ l, 1 ≤ A' l) (hs : ∀ l, SupportedIn (A l : ℝ) (t l))
    (hs' : ∀ l, SupportedIn (A' l : ℝ) (fun y => t l ((quarterIso hij).symm y))) :
    isingMoment hd k A' (fun l y => t l ((quarterIso hij).symm y)) = isingMoment hd k A t := by
  have hφ := tendsto_isingSubseq hd
  have hM := isMomentLimit_isingMoment hd
  set B : Fin k → ℕ := fun l => A l + A' l
  have hc' : ∀ l, Continuous (fun y => t l ((quarterIso hij).symm y)) := fun l =>
    (ht l).comp (quarterIso hij).symm.continuous
  have e1 := hM.box_indep hφ (A := A') (A' := B) (fun l => by simp [B]) hA' hc' hs'
  have e2 := hM.box_indep hφ (A := A) (A' := B) (fun l => by simp [B]) hA ht hs
  have e3 := hM.signedPerm_invariant B (fun l => (hA l).trans (by simp [B]))
    (fun l y => t l ((quarterIso hij).symm y)) hc' (Equiv.swap i j)
    (fun l => if l = i then -1 else 1)
  have e4 : (fun l => (fun y => t l ((quarterIso hij).symm y)) ∘
      signedPermR (Equiv.swap i j) (fun l => if l = i then -1 else 1)) = t := by
    funext l z
    rw [Function.comp, ← planeRot_pi_div_two_eq_signedPermR hij, ← quarterIso_apply hij,
      IsometryEquiv.symm_apply_apply]
  rw [e4] at e3
  rw [e1, e2, ← e3]

/-- **The separated density is invariant under the quarter turn** on `sepSet`. -/
theorem IsSepDensity.quarter [MomentScales d] {hd : 2 < d} {k : ℕ} {S : (Fin k → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd k S) (hij : i ≠ j) {x : Fin k → Fin d → ℝ} (hx : x ∈ sepSet d k) :
    S (fun l => planeRot i j (π / 2) (x l)) = S x :=
  hS.comp_isometry (quarterIso hij) (measurePreserving_planeRot hij _)
    (fun t A A' ht hA hA' hs hs' => isingMoment_quarter hd hij t A A' ht hA hA' hs hs') hx

/-- Rotations of the plane `(i, j)` fix the axis `{x_i = x_j = 0}`. -/
theorem planeRot_perp (hij : i ≠ j) (s : ℝ) (z : Fin d → ℝ) :
    planeRot i j s ((coordFrame hij).perp z) = (coordFrame hij).perp z := by
  have hi : (coordFrame hij).perp z i = 0 := (coordFrame hij).L_perp z
  have hj : (coordFrame hij).perp z j = 0 := (coordFrame hij).Y_perp z
  funext l
  by_cases hli : l = i
  · subst hli; rw [planeRot_i, hi, hj]; ring
  by_cases hlj : l = j
  · subst hlj; rw [planeRot_j hij, hi, hj]; ring
  rw [planeRot_other hli hlj]

end quarter

/-! ## Coincidence sets are null -/

/-- For `a ≠ b` and continuous `G`, the set `{y | y a = G (y b)}` is null. -/
theorem ae_ne_comp (hd : 0 < d) {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    {G : (Fin d → ℝ) → (Fin d → ℝ)} (hG : Continuous G) :
    ∀ᵐ y : Fin n → Fin d → ℝ, y a ≠ G (y b) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [ae_iff]
  simp only [ne_eq, not_not]
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Fin d → ℝ) (fun l => l = a)
  have hmp := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n => Fin d → ℝ)
    (fun l => l = a)
  set T : Set (({l // l = a} → Fin d → ℝ) × ({l // ¬ l = a} → Fin d → ℝ)) :=
    {p | p.1 ⟨a, rfl⟩ = G (p.2 ⟨b, hab.symm⟩)} with hT
  have hTm : MeasurableSet T :=
    (isClosed_eq ((continuous_apply _).comp continuous_fst)
      (hG.comp ((continuous_apply _).comp continuous_snd))).measurableSet
  have hpre : {y : Fin n → Fin d → ℝ | y a = G (y b)} = e ⁻¹' T := by
    ext y; simp [e, hT, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  rw [hpre, hmp.measure_preimage hTm.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm hTm]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun v => ?_)
  simp only [Pi.zero_apply]
  let : Fintype {l // l = a} := Subtype.fintype _
  exact Measure.pi_hyperplane (fun _ : {l // l = a} => (volume : Measure (Fin d → ℝ)))
    (⟨a, rfl⟩ : {l // l = a}) (G (v ⟨b, hab.symm⟩))

/-- Off a null set, the configurations of `sepSet` built by moving finitely many slots. -/
theorem ae_ne_all (hd : 0 < d) {n : ℕ} {G : (Fin d → ℝ) → (Fin d → ℝ)} (hG : Continuous G) :
    ∀ᵐ y : Fin n → Fin d → ℝ, ∀ a b, a ≠ b → y a ≠ G (y b) := by
  rw [ae_all_iff]; intro a
  rw [ae_all_iff]; intro b
  by_cases hab : a = b
  · exact Eventually.of_forall fun _ h => absurd hab h
  · filter_upwards [ae_ne_comp hd hab hG] with y hy using fun _ => hy

/-- An update of a configuration with distinct other points, by a new point, is in `sepSet`. -/
theorem update_mem_sepSet {n : ℕ} (x : Fin n → Fin d → ℝ) (c : Fin n) (v : Fin d → ℝ)
    (h1 : ∀ a b, a ≠ c → b ≠ c → a ≠ b → x a ≠ x b) (h2 : ∀ a, a ≠ c → x a ≠ v) :
    Function.update x c v ∈ sepSet d n := by
  intro a b hab
  by_cases ha : a = c
  · subst ha
    have hb : b ≠ a := fun e => hab e.symm
    rw [Function.update_self, Function.update_of_ne hb]
    exact (h2 b hb).symm
  by_cases hb : b = c
  · subst hb
    rw [Function.update_self, Function.update_of_ne ha]
    exact h2 a ha
  rw [Function.update_of_ne ha, Function.update_of_ne hb]
  exact h1 a b ha hb hab

/-! ## The slot rotation -/

/-- Rotate the slots outside `p` by the plane rotation `planeRot i j s`. -/
noncomputable def slotRotFun (i j : Fin d) {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (s : ℝ)
    (l : Fin n) : (Fin d → ℝ) → (Fin d → ℝ) :=
  if p l then id else planeRot i j s

theorem measurable_slotRotFun (i j : Fin d) {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (s : ℝ) : Measurable (fun (y : Fin n → Fin d → ℝ) l => slotRotFun i j p s l (y l)) := by
  refine measurable_pi_iff.2 fun l => ?_
  simp only [slotRotFun]
  split_ifs
  · exact measurable_pi_apply l
  · have : Continuous (planeRot i j s) := by
      rw [← funext (planeMat_mulVec i j s)]
      exact continuous_const.matrix_mulVec continuous_id
    exact this.measurable.comp (measurable_pi_apply l)

/-- The slot rotation as a measurable equivalence. -/
noncomputable def slotRot {i j : Fin d} (hij : i ≠ j) {n : ℕ} (p : Fin n → Prop)
    [DecidablePred p] (s : ℝ) : (Fin n → Fin d → ℝ) ≃ᵐ (Fin n → Fin d → ℝ) where
  toFun y l := slotRotFun i j p s l (y l)
  invFun y l := slotRotFun i j p (-s) l (y l)
  left_inv y := funext fun l => by
    simp only [slotRotFun]; split_ifs
    · rfl
    · simp only [planeRot_add hij, neg_add_cancel, planeRot_zero]
  right_inv y := funext fun l => by
    simp only [slotRotFun]; split_ifs
    · rfl
    · simp only [planeRot_add hij, add_neg_cancel, planeRot_zero]
  measurable_toFun := measurable_slotRotFun i j p s
  measurable_invFun := measurable_slotRotFun i j p (-s)

theorem slotRot_apply {i j : Fin d} (hij : i ≠ j) {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (s : ℝ) (y : Fin n → Fin d → ℝ) (l : Fin n) :
    slotRot hij p s y l = if p l then y l else planeRot i j s (y l) := by
  change slotRotFun i j p s l (y l) = _
  unfold slotRotFun
  split_ifs <;> rfl

theorem measurePreserving_slotRot {i j : Fin d} (hij : i ≠ j) {n : ℕ} (p : Fin n → Prop)
    [DecidablePred p] (s : ℝ) : MeasurePreserving (slotRot hij p s) volume volume := by
  change MeasurePreserving (fun (y : Fin n → Fin d → ℝ) l => slotRotFun i j p s l (y l)) _ _
  have := measurePreserving_pi (fun _ : Fin n => (volume : Measure (Fin d → ℝ)))
    (fun _ => volume) (f := fun l => slotRotFun i j p s l) fun l => by
      simp only [slotRotFun]; split_ifs
      · exact MeasurePreserving.id _
      · exact measurePreserving_planeRot hij s
  exact this

/-! ## Odd orders -/

section odd

variable {i j : Fin d}

/-- The outer tests rotated by `θ + π/2`, at the quarter-turned point, are the tests at `θ`. -/
theorem rotTests_quarter (hij : i ≠ j) {n : ℕ} (g : Fin n → (Fin d → ℝ) → ℝ) (θ : ℝ) (l : Fin n)
    (z : Fin d → ℝ) :
    rotTests i j g (θ + π / 2) l (planeRot i j (π / 2) z) = rotTests i j g θ l z := by
  simp only [rotTests]
  rw [planeRot_add hij]
  congr 2; ring

theorem centreIdx_ne_castAdd (m : ℕ) (a : Fin m) :
    (Fin.castAdd (1 + m) a : Fin (m + (1 + m))) ≠ centreIdx m m := by
  intro h
  have := congrArg Fin.val h
  simp [centreIdx] at this
  omega

theorem centreIdx_ne_natAdd_natAdd (m : ℕ) (b : Fin m) :
    (Fin.natAdd m (Fin.natAdd 1 b) : Fin (m + (1 + m))) ≠ centreIdx m m := by
  intro h
  have := congrArg Fin.val h
  simp [centreIdx] at this

/-- The test list of the odd configuration, termwise. -/
theorem lineTests_quarter (hij : i ≠ j) {m : ℕ} (c : OddConfig d m i j) (θ : ℝ)
    (l : Fin (m + (1 + m))) (z : Fin d → ℝ) :
    lineTests (coordFrame hij) (rotTests i j c.gm.g (θ + π / 2))
        (rotTests i j c.gp.g (θ + π / 2)) c.ρ c.f l
        (if l = centreIdx m m then z else planeRot i j (π / 2) z) =
      lineTests (coordFrame hij) (rotTests i j c.gm.g θ) (rotTests i j c.gp.g θ) c.ρ c.f l z := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) l
  · rw [ite_eq_right (centreIdx_ne_castAdd m a)]
    simp only [lineTests, Fin.append_left]
    exact rotTests_quarter hij _ θ a z
  · refine Fin.addCases (fun b0 => ?_) (fun b' => ?_) b
    · have hb0 : b0 = 0 := Subsingleton.elim _ _
      subst hb0
      have : (Fin.natAdd m (Fin.castAdd m (0 : Fin 1)) : Fin (m + (1 + m))) = centreIdx m m := rfl
      rw [ite_eq_left this]
      simp only [lineTests, Fin.append_right, Fin.append_left]
    · rw [ite_eq_right (centreIdx_ne_natAdd_natAdd m b')]
      simp only [lineTests, Fin.append_right]
      exact rotTests_quarter hij _ θ b' z

/-- **Cubic period of the odd line function**: `oddQ (θ + π/2) = oddQ θ`. -/
theorem oddQ_add_pi_div_two [MomentScales d]
    (hij : i ≠ j) (hd : 2 < d) {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ}
    {m : ℕ} (hS : IsSepDensity hd (m + (1 + m)) (S (m + (1 + m)))) (c : OddConfig d m i j)
    (θ : ℝ) : oddQ hij S m c (θ + π / 2) = oddQ hij S m c θ := by
  unfold oddQ lineQ
  congr 1
  unfold lineMoment
  set P := coordFrame hij
  set cI := centreIdx m m
  set Φ := slotRot hij (fun l => l = cI) (π / 2)
  refine ((measurePreserving_slotRot hij (fun l => l = cI) (π / 2)).integral_comp' _).symm.trans
    (integral_congr_ae ?_)
  have hd0 : 0 < d := by omega
  filter_upwards [ae_ne_all hd0 (n := m + (1 + m)) continuous_id,
    ae_ne_all hd0 (n := m + (1 + m)) (G := P.perp) (by
      change Continuous fun z => z - P.L z • P.e - P.Y z • P.u
      fun_prop)] with y h1 h2
  have hΦ : ∀ l, Φ y l = if l = cI then y l else planeRot i j (π / 2) (y l) := fun l =>
    slotRot_apply hij _ _ y l
  have hprod : ∏ l, lineTests P (rotTests i j c.gm.g (θ + π / 2))
      (rotTests i j c.gp.g (θ + π / 2)) c.ρ c.f l (Φ y l) =
      ∏ l, lineTests P (rotTests i j c.gm.g θ) (rotTests i j c.gp.g θ) c.ρ c.f l (y l) := by
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [hΦ l]
    by_cases hl : l = cI
    · have := lineTests_quarter hij c θ l (y l)
      rw [ite_eq_left hl] at this ⊢; exact this
    · have := lineTests_quarter hij c θ l (y l)
      rw [ite_eq_right hl] at this ⊢; exact this
  have hcfg : Function.update (Φ y) cI (P.perp (Φ y cI)) =
      fun l => planeRot i j (π / 2) (Function.update y cI (P.perp (y cI)) l) := by
    funext l
    have hc : Φ y cI = y cI := by rw [hΦ, ite_eq_left rfl]
    by_cases hl : l = cI
    · subst hl; rw [Function.update_self, Function.update_self, hc, planeRot_perp hij]
    · rw [Function.update_of_ne hl, Function.update_of_ne hl, hΦ, ite_eq_right hl]
  have hsep : Function.update y cI (P.perp (y cI)) ∈ sepSet d (m + (1 + m)) :=
    update_mem_sepSet y cI _ (fun a b _ _ hab => h1 a b hab) (fun a ha => h2 a cI ha)
  rw [hprod, hcfg, IsSepDensity.quarter hS hij hsep]

/-- **`perOdd`** of `PinnedInputs`, from `IsSepDensity` at every order. -/
theorem perOdd_holds [MomentScales d]
    (hij : i ≠ j) (hd : 2 < d) {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ}
    (hS : ∀ n, IsSepDensity hd n (S n)) :
    ∀ m (c : OddConfig d m i j) (x : ℝ), oddQ hij S m c (x + π / 2) = oddQ hij S m c x :=
  fun _ c x => oddQ_add_pi_div_two hij hd (hS _) c x

end odd

/-! ## Even orders -/

section even

variable {i j : Fin d}

theorem centreIdx₁_ne_centreIdx₂ (m : ℕ) : centreIdx₁ m ≠ centreIdx₂ m := by
  intro h
  have := congrArg Fin.val h
  simp [centreIdx₁, centreIdx₂] at this

/-- The test list of the even configuration, termwise. `w' = P w`. -/
theorem twoTests_quarter (hij : i ≠ j) {m : ℕ} (c : TwoConfig d m i j) (θ : ℝ) (w : Fin d → ℝ)
    (l : Fin (m + (2 + m))) (z : Fin d → ℝ) :
    twoTests (coordFrame hij) (rotTests i j c.gm.g (θ + π / 2))
        (rotTests i j c.gp.g (θ + π / 2)) c.ρ c.fm c.fp (planeRot i j (π / 2) w) l
        (if l = centreIdx₁ m ∨ l = centreIdx₂ m then z else planeRot i j (π / 2) z) =
      twoTests (coordFrame hij) (rotTests i j c.gm.g θ) (rotTests i j c.gp.g θ) c.ρ c.fm c.fp
        w l z := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) l
  · rw [ite_eq_right]
    · simp only [twoTests, Fin.append_left]
      exact rotTests_quarter hij _ θ a z
    · rintro (h | h) <;>
      · have := congrArg Fin.val h
        simp [centreIdx₁, centreIdx₂] at this; omega
  · refine Fin.addCases (fun b0 => ?_) (fun b' => ?_) b
    · rw [ite_eq_left]
      · simp only [twoTests, Fin.append_right, Fin.append_left]
      · fin_cases b0
        · left; rfl
        · right; rfl
    · rw [ite_eq_right]
      · simp only [twoTests, Fin.append_right]
        rw [← planeRot_sub]
        exact rotTests_quarter hij _ θ b' (z - w)
      · rintro (h | h)
        · have := congrArg Fin.val h
          simp [centreIdx₁] at this
        · have := congrArg Fin.val h
          simp [centreIdx₂] at this
          omega

/-- **The two-centre moment at `θ + π/2`** equals the one at `θ`, for every `r ≠ 0`. -/
theorem evenQr_add_pi_div_two [MomentScales d]
    (hij : i ≠ j) (hd : 2 < d) {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ}
    {m : ℕ} (hS : IsSepDensity hd (m + (2 + m)) (S (m + (2 + m)))) (c : TwoConfig d m i j)
    {r : ℝ} (hr : r ≠ 0) (θ : ℝ) : evenQr hij S m c r (θ + π / 2) = evenQr hij S m c r θ := by
  unfold evenQr twoLineMoment
  set P := coordFrame hij
  set c₁ := centreIdx₁ m
  set c₂ := centreIdx₂ m
  set w : Fin d → ℝ := r • planeRot i j θ P.e with hw
  have hw' : r • planeRot i j (θ + π / 2) P.e = planeRot i j (π / 2) w := by
    rw [hw, planeRot_smul, planeRot_add hij, add_comm]
  rw [hw']
  set Φ := slotRot hij (fun l => l = c₁ ∨ l = c₂) (π / 2)
  refine ((measurePreserving_slotRot hij (fun l => l = c₁ ∨ l = c₂) (π / 2)).integral_comp'
    _).symm.trans (integral_congr_ae ?_)
  have hd0 : 0 < d := by omega
  have hperp : Continuous P.perp := by
    change Continuous fun z => z - P.L z • P.e - P.Y z • P.u
    fun_prop
  filter_upwards [ae_ne_all hd0 (n := m + (2 + m)) continuous_id,
    ae_ne_all hd0 (n := m + (2 + m)) hperp,
    ae_ne_all hd0 (n := m + (2 + m)) (hperp.add continuous_const : Continuous
      fun z => P.perp z + w)] with y h1 h2 h3
  have hΦ : ∀ l, Φ y l = if l = c₁ ∨ l = c₂ then y l else planeRot i j (π / 2) (y l) :=
    fun l => slotRot_apply hij _ _ y l
  have hprod : ∏ l, twoTests P (rotTests i j c.gm.g (θ + π / 2))
      (rotTests i j c.gp.g (θ + π / 2)) c.ρ c.fm c.fp (planeRot i j (π / 2) w) l (Φ y l) =
      ∏ l, twoTests P (rotTests i j c.gm.g θ) (rotTests i j c.gp.g θ) c.ρ c.fm c.fp w l (y l) := by
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [hΦ l]
    exact twoTests_quarter hij c θ w l (y l)
  have hne := centreIdx₁_ne_centreIdx₂ m
  have hc1 : Φ y c₁ = y c₁ := by rw [hΦ, ite_eq_left (Or.inl rfl)]
  have hc2 : Φ y c₂ = y c₂ := by rw [hΦ, ite_eq_left (Or.inr rfl)]
  have hcfg : Function.update (Function.update (Φ y) c₁ (P.perp (Φ y c₁))) c₂
      (P.perp (Φ y c₂) + planeRot i j (π / 2) w) =
      fun l => planeRot i j (π / 2) (Function.update (Function.update y c₁ (P.perp (y c₁))) c₂
        (P.perp (y c₂) + w) l) := by
    funext l
    by_cases hl2 : l = c₂
    · subst hl2
      rw [Function.update_self, Function.update_self, hc2, planeRot_add', planeRot_perp hij]
    by_cases hl1 : l = c₁
    · subst hl1
      rw [Function.update_of_ne hl2, Function.update_of_ne hl2, Function.update_self,
        Function.update_self, hc1, planeRot_perp hij]
    rw [Function.update_of_ne hl2, Function.update_of_ne hl2, Function.update_of_ne hl1,
      Function.update_of_ne hl1, hΦ, ite_eq_right (by tauto)]
  -- the two centres are distinct: their planar parts are `0` and `w ≠ 0`
  have hcc : P.perp (y c₁) ≠ P.perp (y c₂) + w := by
    intro h
    have hi := congrFun h i
    have hj := congrFun h j
    have e1 : P.perp (y c₁) i = 0 := P.L_perp _
    have e2 : P.perp (y c₂) i = 0 := P.L_perp _
    have e3 : P.perp (y c₁) j = 0 := P.Y_perp _
    have e4 : P.perp (y c₂) j = 0 := P.Y_perp _
    have hei : P.e i = 1 := by simp [P, coordFrame]
    have hej : P.e j = 0 := by simp [P, coordFrame, hij.symm]
    rw [Pi.add_apply, e1, e2, hw, Pi.smul_apply, planeRot_i, hei, hej] at hi
    rw [Pi.add_apply, e3, e4, hw, Pi.smul_apply, planeRot_j hij, hei, hej] at hj
    simp only [mul_one, mul_zero, sub_zero, add_zero, zero_add, smul_eq_mul] at hi hj
    have hsc := Real.sin_sq_add_cos_sq θ
    have : r ^ 2 = 0 := by nlinarith
    exact hr (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
  have hsep : Function.update (Function.update y c₁ (P.perp (y c₁))) c₂ (P.perp (y c₂) + w) ∈
      sepSet d (m + (2 + m)) := by
    refine update_mem_sepSet _ c₂ _ (fun a b ha hb hab => ?_) (fun a ha => ?_)
    · by_cases ha1 : a = c₁
      · have hb1 : b ≠ c₁ := fun e => hab (ha1.trans e.symm)
        rw [ha1, Function.update_self, Function.update_of_ne hb1]
        exact (h2 b c₁ hb1).symm
      by_cases hb1 : b = c₁
      · rw [hb1, Function.update_self, Function.update_of_ne ha1]
        exact h2 a c₁ ha1
      rw [Function.update_of_ne ha1, Function.update_of_ne hb1]
      exact h1 a b hab
    · by_cases ha1 : a = c₁
      · rw [ha1, Function.update_self]
        exact hcc
      rw [Function.update_of_ne ha1]
      exact h3 a c₂ ha
  rw [hprod, hcfg, IsSepDensity.quarter hS hij hsep]

/-- **Cubic period of the even line function**: `evenQ (θ + π/2) = evenQ θ`. -/
theorem evenQ_add_pi_div_two [MomentScales d]
    (hij : i ≠ j) (hd : 2 < d) {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ}
    {m : ℕ} (hS : IsSepDensity hd (m + (2 + m)) (S (m + (2 + m)))) (c : TwoConfig d m i j)
    (θ : ℝ) : evenQ hij S m c (θ + π / 2) = evenQ hij S m c θ := by
  unfold evenQ
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [evenQr_add_pi_div_two hij hd hS c (ne_of_gt (mem_Ioi.1 hr))]

/-- **`perEven`** of `PinnedInputs`, from `IsSepDensity` at every order. -/
theorem perEven_holds [MomentScales d]
    (hij : i ≠ j) (hd : 2 < d) {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ}
    (hS : ∀ n, IsSepDensity hd n (S n)) :
    ∀ m (c : TwoConfig d m i j) (x : ℝ), evenQ hij S m c (x + π / 2) = evenQ hij S m c x :=
  fun _ c x => evenQ_add_pi_div_two hij hd (hS _) c x

end even

end StatMech.Ising.Scaling.AngularInduction
