/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.EvenQCont
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepRegular

/-!
# The Diagonal Value of the Pairing Kernel is `Q_r(θ)` (rung TS3, matching)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:two`: on the diagonal the two block points and the two outer groups form Qiu's
two-centre configuration at displacement `r R_θ e`, so the configuration kernel is `Q_r(θ)`.

* `IsSepDensity.comp_equiv`: a separated density read in another order of the slots;
* `PosMap.integral_eq_integral_fiber`: `∫ F = ∫ x, m (pos x) ∫ y, F (move x y)`;
* `sepConf_zero_eq_evenQr`: `sepConf` at the base position equals `evenQr`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.SepDensity

open MeasureTheory Set Function
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law.SepBlock

variable {d : ℕ} {hd : 2 < d}

/-- **A separated density read in another order of the slots** is a separated density. -/
theorem isSepDensity_comp_equiv [MomentScales d] {k k' : ℕ}
    (e : Fin k ≃ Fin k') {S : (Fin k → Fin d → ℝ) → ℝ} (hS : IsSepDensity hd k S) :
    IsSepDensity hd k' (fun x => S (x ∘ e)) := by
  obtain rfl : k = k' := by simpa using Fintype.card_congr e
  refine ⟨hS.1.comp (Continuous.continuousOn (by fun_prop))
    fun x hx a b hab => hx (e.injective.ne hab), fun δ hδ A hA t ht hs => ?_⟩
  have h1 := hS.2 δ hδ (A ∘ e) (fun i => hA _) (t ∘ e)
    ⟨fun i => ht.1 _, fun a b hab => ht.2 _ _ (e.injective.ne hab)⟩ (fun i => hs _)
  have h2 : isingMoment hd k (A ∘ e) (t ∘ e) = isingMoment hd k A t :=
    limit_perm e (tendsto_isingMoment hd ht.1 hA)
      (tendsto_isingMoment hd (fun i => ht.1 _) fun i => hA _)
  rw [← h2, h1]
  refine Eq.trans ?_
    ((volume_measurePreserving_piCongrLeft (fun _ => Fin d → ℝ) e).integral_comp' _)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hx : ∀ i, (MeasurableEquiv.piCongrLeft (fun _ => Fin d → ℝ) e) x (e i) = x i := fun i => by
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  simp only
  rw [← Equiv.prod_comp e fun i =>
    t i ((MeasurableEquiv.piCongrLeft (fun _ => Fin d → ℝ) e) x i)]
  simp only [hx, comp_apply]
  congr 2
  exact (funext hx).symm

end StatMech.Ising.Scaling.SepDensity

namespace StatMech.Ising.Scaling.Law.TwoSep

open MeasureTheory Set Function Filter Topology
open StatMech.Ising.Scaling.Transfer hiding coordFrame
open StatMech.Ising.Scaling.SepDensity
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.AngularInduction

/-- **Reading an integral on the fibres of the position**: for a weight `m` of total mass one,
`∫ F = ∫ x, m (pos x) ∫ y, F (move x y)`. -/
theorem PosMap.integral_eq_integral_fiber {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasureSpace P] [BorelSpace P]
    [(volume : Measure P).IsAddHaarMeasure] (Q : PosMap E P) {F : E → ℝ} (hF : Integrable F)
    {m : P → ℝ} (hm : Integrable m) (hm1 : ∫ p, m p = 1) :
    ∫ x, F x = ∫ x, m (Q.pos x) * ∫ y, F (Q.move x y) := by
  have := FiniteDimensional.proper_real E
  have := FiniteDimensional.proper_real P
  have hint : Integrable (fun p : E × P => F p.1 * m p.2) := hF.mul_prod hm
  have h1 : ∫ p : E × P, F p.1 * m p.2 = ∫ x, F x := by
    have h := integral_prod_mul (μ := (volume : Measure E)) (ν := (volume : Measure P)) F m
    rw [hm1, mul_one] at h
    exact h
  have hmp := Q.measurePreserving_swap
  have he : MeasurableEmbedding Q.swap := Q.swapEquiv.measurableEmbedding
  have hint' : Integrable (fun p : E × P => F (Q.move p.1 p.2) * m (Q.pos p.1)) :=
    (hmp.integrable_comp_emb he).2 hint
  rw [← h1, ← hmp.integral_comp he]
  refine (integral_prod _ hint').trans ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [integral_mul_const, mul_comm]

/-- An integral over `ℝ⁴` of a product of functions of the two halves. -/
theorem integral_halves (g h : (Fin 2 → ℝ) → ℝ) :
    ∫ y : Fin 4 → ℝ, g (fstHalf y) * h (sndHalf y) = (∫ p, g p) * ∫ p, h p := by
  have h1 := (measurePreserving_appendME (E := ℝ) 2 2).integral_comp'
    (fun y : Fin 4 → ℝ => g (fstHalf y) * h (sndHalf y))
  rw [← h1, ← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have e1 : fstHalf (appendME 2 2 ℝ p) = p.1 := by
    rw [appendME_apply]; exact funext fun i => Fin.append_left _ _ i
  have e2 : sndHalf (appendME 2 2 ℝ p) = p.2 := by
    rw [appendME_apply]; exact funext fun i => Fin.append_right _ _ i
  simp only
  rw [e1, e2]

variable {d n : ℕ}

/-- The slot equivalence from (block, outer, block, outer) to (outer, block, block, outer). -/
noncomputable def slotEquiv (n : ℕ) : Fin ((1 + n) + (1 + n)) ≃ Fin (n + (2 + n)) :=
  Equiv.ofBijective (quad (centreIdx₁ n) (fun l => Fin.castAdd (2 + n) l) (centreIdx₂ n)
    fun l => Fin.natAdd n (Fin.natAdd 2 l)) <| by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun a => ?_, by simp; ring⟩
    rcases AngularInduction.slot_cases a with ⟨l, rfl⟩ | rfl | rfl | ⟨l, rfl⟩
    · exact ⟨outL l, quad_outL ..⟩
    · exact ⟨blkL n n, quad_blkL ..⟩
    · exact ⟨blkR n n, quad_blkR ..⟩
    · exact ⟨outR l, quad_outR ..⟩

@[simp] theorem slotEquiv_blkL : slotEquiv n (blkL n n) = centreIdx₁ n := quad_blkL ..
@[simp] theorem slotEquiv_blkR : slotEquiv n (blkR n n) = centreIdx₂ n := quad_blkR ..
@[simp] theorem slotEquiv_outL (l : Fin n) : slotEquiv n (outL l) = Fin.castAdd (2 + n) l :=
  quad_outL ..
@[simp] theorem slotEquiv_outR (l : Fin n) :
    slotEquiv n (outR l) = Fin.natAdd n (Fin.natAdd 2 l) := quad_outR ..

/-- The integrand of `evenQr` is continuous and integrable. -/
theorem integrable_evenQr_integrand {i j : Fin d} (hij : i ≠ j)
    {S : (Fin (n + (2 + n)) → Fin d → ℝ) → ℝ} (hS : ContinuousOn S (sepSet d (n + (2 + n))))
    (c : TwoConfig d n i j) (hperp : Disjoint ((coordFrame hij).perp '' tsupport c.fm)
      ((coordFrame hij).perp '' tsupport c.fp)) (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable fun x : Fin (n + (2 + n)) → Fin d → ℝ =>
      S (twoPoint (coordFrame hij) x (r • planeRot i j θ (coordFrame hij).e)) *
        ∏ l, twoTests (coordFrame hij) (rotTests i j c.gm.g θ) (rotTests i j c.gp.g θ) c.ρ c.fm
          c.fp (r • planeRot i j θ (coordFrame hij).e) l (x l) := by
  obtain ⟨δ, hδ, hsep⟩ := twoConfig_sep hij c hperp
  set P := coordFrame hij
  set w := r • planeRot i j θ P.e
  set t := twoTests P (rotTests i j c.gm.g θ) (rotTests i j c.gp.g θ) c.ρ c.fm c.fp w with ht
  have hpt : Continuous fun x : Fin (n + (2 + n)) → Fin d → ℝ => twoPoint P x w :=
    (continuous_twoPoint P (continuous_perp hij)).comp (continuous_const.prodMk continuous_id)
  have hprod : Continuous fun x : Fin (n + (2 + n)) → Fin d → ℝ => ∏ l, t l (x l) :=
    continuous_finsetProd _ fun l _ =>
      (continuous_twoTests hij c θ l).comp (continuous_const.prodMk (continuous_apply l))
  have hcont : Continuous fun x => S (twoPoint P x w) * ∏ l, t l (x l) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    set A : Set (Fin (n + (2 + n)) → Fin d → ℝ) := {x | ∏ l, t l (x l) ≠ 0} with hA
    by_cases hcl : x₀ ∈ closure A
    · have hsub : closure A ⊆ {x | ∀ a b, a ≠ b → δ / 2 ≤
          dist (twoPoint P x w a) (twoPoint P x w b)} := by
        refine closure_minimal (fun x hx => sep_twoPoint hij c θ hsep hr x hx) ?_
        simp only [ofPred_forall]
        refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
        exact isClosed_le continuous_const
          (((continuous_apply a).comp hpt).dist ((continuous_apply b).comp hpt))
      have hmem : twoPoint P x₀ w ∈ sepSet d (n + (2 + n)) := fun a b hab h => by
        have := hsub hcl a b hab
        rw [h, dist_self] at this
        linarith
      exact (ContinuousAt.comp (f := fun x => twoPoint P x w)
        (hS.continuousAt ((isOpen_sepSet _).mem_nhds hmem)) hpt.continuousAt).mul
          hprod.continuousAt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with x hx
      have : ∏ l, t l (x l) = 0 := by_contra fun h => hx (subset_closure h)
      rw [this, mul_zero]
  choose K hK hK0 using exists_compact_twoTests hij c θ (isCompact_singleton (x := w))
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi hK) fun x hx => ?_)
  rw [Set.mem_pi]
  intro l _
  by_contra h
  refine hx ?_
  simp only
  rw [Finset.prod_eq_zero (Finset.mem_univ l) (hK0 l _ (mem_singleton _) _ h), mul_zero]

/-! ## The matching -/

/-- The configuration of `evenQr`, in the slot order of `sepConf`. -/
noncomputable def matchConf (P : PlanarFrame d) (W : Fin d → ℝ)
    (x : Fin ((1 + n) + (1 + n)) → Fin d → ℝ) : Fin ((1 + n) + (1 + n)) → Fin d → ℝ :=
  quad (P.perp (x (blkL n n))) (fun l => x (outL l)) (P.perp (x (blkR n n)) + W)
    fun l => x (outR l)

theorem twoPoint_comp_slotEquiv (P : PlanarFrame d) (W : Fin d → ℝ)
    (y : Fin (n + (2 + n)) → Fin d → ℝ) :
    twoPoint P y W ∘ slotEquiv n = matchConf P W (y ∘ slotEquiv n) := by
  refine slot_ext ?_ (fun l => ?_) ?_ (fun l => ?_)
  · simp [matchConf, twoPoint_c₁]
  · simp [matchConf, twoPoint_castAdd]
  · simp [matchConf, twoPoint_c₂]
  · simp [matchConf, twoPoint_natAdd]

theorem prod_twoTests_slotEquiv (P : PlanarFrame d) (gm gp : Fin n → (Fin d → ℝ) → ℝ)
    (ρ : ℝ × ℝ → ℝ) (fm fp : (Fin d → ℝ) → ℝ) (W : Fin d → ℝ)
    (y : Fin (n + (2 + n)) → Fin d → ℝ) :
    ∏ l, twoTests P gm gp ρ fm fp W l (y l) =
      (ρ (P.L (y (centreIdx₁ n)), P.Y (y (centreIdx₁ n))) * fm (y (centreIdx₁ n))) *
        (ρ (P.L (y (centreIdx₂ n)), P.Y (y (centreIdx₂ n))) * fp (y (centreIdx₂ n))) *
        ((∏ l, gm l (y (Fin.castAdd (2 + n) l))) *
          ∏ l, gp l (y (Fin.natAdd n (Fin.natAdd 2 l)) - W)) := by
  rw [← Equiv.prod_comp (slotEquiv n), Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_add,
    Fin.prod_univ_one, Fin.prod_univ_one]
  change (twoTests P gm gp ρ fm fp W (slotEquiv n (blkL n n)) (y (slotEquiv n (blkL n n))) *
    ∏ l, twoTests P gm gp ρ fm fp W (slotEquiv n (outL l)) (y (slotEquiv n (outL l)))) *
    (twoTests P gm gp ρ fm fp W (slotEquiv n (blkR n n)) (y (slotEquiv n (blkR n n))) *
    ∏ l, twoTests P gm gp ρ fm fp W (slotEquiv n (outR l)) (y (slotEquiv n (outR l)))) = _
  simp only [slotEquiv_blkL, slotEquiv_blkR, slotEquiv_outL, slotEquiv_outR, twoTests_castAdd,
    twoTests_c₁, twoTests_c₂, twoTests_natAdd]
  ring

/-- The planar mass of a centre test on the fibre of the position map through `z`. -/
noncomputable def fibreMass (P : PlanarFrame d) (Q : PosMap (Fin d → ℝ) (Fin 2 → ℝ))
    (ρ : ℝ × ℝ → ℝ) (f : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) : ℝ :=
  ∫ p, ρ (P.L (Q.move z p), P.Y (Q.move z p)) * f (Q.move z p)

section Match

variable {i j : Fin d} {hd : 2 < d}

/-- **The diagonal value** (Qiu, `sec:two`): at the base position the configuration kernel is
`Q_r(θ)`, when the two blocks sit at `P.perp z + a`, `P.perp z + b`, the outer tests are Qiu's
rotated groups around these points (the left one reflected), the transverse profiles are the planar
masses of the centre tests, and the relative translation of the centres is `r R_θ e`. -/
theorem sepConf_zero_eq_evenQr [MomentScales d]
    (hij : i ≠ j) {S₁ : (Fin ((1 + n) + (1 + n)) → Fin d → ℝ) → ℝ}
    (h₁ : IsSepDensity hd _ S₁) {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ}
    (h₂ : IsSepDensity hd _ (S (n + (2 + n)))) (c : TwoConfig d n i j)
    (hperp : Disjoint ((coordFrame hij).perp '' tsupport c.fm)
      ((coordFrame hij).perp '' tsupport c.fp)) {r θ : ℝ} (hr : 0 ≤ r)
    {τ : (Fin d → ℝ) → Fin d → ℝ} (hττ : ∀ z, τ (τ z) = z) (hτc : Continuous τ)
    (hτa : ∀ z z', τ (z + z') = τ z + τ z') (hτm : MeasurePreserving τ volume volume)
    (hτP : ∀ z, τ ((coordFrame hij).perp z) = (coordFrame hij).perp z)
    {Qm Qp : PosMap (Fin d → ℝ) (Fin 2 → ℝ)} {a b : Fin d → ℝ}
    (hQm : ∀ z, Qm.move z 0 = (coordFrame hij).perp z + a)
    (hQp : ∀ z, Qp.move z 0 = (coordFrame hij).perp z + b)
    {m : (Fin 4 → ℝ) → ℝ} (hm : Integrable m) (hm1 : ∫ p, m p = 1)
    {φm φp : (Fin d → ℝ) → ℝ}
    (hφm : ∀ z, φm (Qm.move z 0) = fibreMass (coordFrame hij) Qm c.ρ c.fm z)
    (hφp : ∀ z, φp (Qp.move z 0) = fibreMass (coordFrame hij) Qp c.ρ c.fp z)
    {G0m G0p : Fin n → (Fin d → ℝ) → ℝ}
    (hGm : ∀ l z, G0m l (z + a) = rotTests i j c.gm.g θ l (τ z))
    (hGp : ∀ l z, G0p l (z + b) = rotTests i j c.gp.g θ l z)
    {w : Fin d → ℝ} (hw : w + b - τ a = r • planeRot i j θ (coordFrame hij).e) :
    sepConf S₁ τ Qm Qp m φm φp G0m G0p w 0 = (evenQr hij S n c r θ : ℂ) := by
  set P := coordFrame hij with hP
  set W := r • planeRot i j θ P.e with hW
  set gm := rotTests i j c.gm.g θ with hgm
  set gp := rotTests i j c.gp.g θ with hgp
  obtain ⟨δ, hδ, hsep⟩ := twoConfig_sep hij c hperp
  set e := slotEquiv n
  -- the outer part of the integrand and the integrand of `evenQr`
  set O : (Fin ((1 + n) + (1 + n)) → Fin d → ℝ) → ℝ := fun x =>
    (∏ l, gm l (x (outL l))) * ∏ l, gp l (x (outR l) - W) with hO
  set cm : (Fin d → ℝ) → ℝ := fun z => c.ρ (P.L z, P.Y z) * c.fm z with hcm
  set cp : (Fin d → ℝ) → ℝ := fun z => c.ρ (P.L z, P.Y z) * c.fp z with hcp
  set F : (Fin ((1 + n) + (1 + n)) → Fin d → ℝ) → ℝ := fun x =>
    S₁ (matchConf P W x) * (cm (x (blkL n n)) * cp (x (blkR n n)) * O x) with hF
  set F' : (Fin (n + (2 + n)) → Fin d → ℝ) → ℝ := fun y =>
    S (n + (2 + n)) (twoPoint P y W) * ∏ l, twoTests P gm gp c.ρ c.fm c.fp W l (y l) with hF'
  have hprod : ∀ y : Fin (n + (2 + n)) → Fin d → ℝ,
      ∏ l, twoTests P gm gp c.ρ c.fm c.fp W l (y l) =
        cm ((y ∘ e) (blkL n n)) * cp ((y ∘ e) (blkR n n)) * O (y ∘ e) := fun y => by
    rw [prod_twoTests_slotEquiv]
    simp only [hcm, hcp, hO, e, comp_apply, slotEquiv_blkL, slotEquiv_blkR, slotEquiv_outL,
      slotEquiv_outR]
  -- separation of the configuration where the tests live
  have hsepJ : ∀ y : Fin (n + (2 + n)) → Fin d → ℝ,
      cm ((y ∘ e) (blkL n n)) * cp ((y ∘ e) (blkR n n)) * O (y ∘ e) ≠ 0 →
      twoPoint P y W ∈ sepSet d (n + (2 + n)) := fun y h0 u v huv h => by
    have := sep_twoPoint hij c θ hsep hr y (by rw [← hprod y] at h0; exact h0) u v huv
    rw [h, dist_self] at this
    linarith
  have hsepI : ∀ x : Fin ((1 + n) + (1 + n)) → Fin d → ℝ,
      cm (x (blkL n n)) * cp (x (blkR n n)) * O x ≠ 0 →
      matchConf P W x ∈ sepSet d ((1 + n) + (1 + n)) := fun x h0 => by
    have hx : (x ∘ e.symm) ∘ e = x := by funext i; simp
    have h := hsepJ (x ∘ e.symm) (by rw [hx]; exact h0)
    have h2 := twoPoint_comp_slotEquiv P W (x ∘ e.symm)
    rw [show (x ∘ e.symm) ∘ slotEquiv n = x from hx] at h2
    rw [← h2]
    exact fun u v huv => h (e.injective.ne huv)
  -- `evenQr` in the slot order of `sepConf`
  have hFF' : ∀ y, F (y ∘ e) = F' y := fun y => by
    simp only [hF, hF', hprod y]
    by_cases h0 : cm ((y ∘ e) (blkL n n)) * cp ((y ∘ e) (blkR n n)) * O (y ∘ e) = 0
    · rw [h0, mul_zero, mul_zero]
    congr 1
    rw [← twoPoint_comp_slotEquiv]
    exact (isSepDensity_comp_equiv e h₁).eqOn h₂ (hsepJ y h0)
  have hmpe := volume_measurePreserving_piCongrLeft (fun _ => Fin d → ℝ) e
  have hex : ∀ x : Fin ((1 + n) + (1 + n)) → Fin d → ℝ,
      (MeasurableEquiv.piCongrLeft (fun _ => Fin d → ℝ) e) x ∘ e = x := fun x => by
    funext i
    rw [comp_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have hF'e : ∀ x, F' ((MeasurableEquiv.piCongrLeft (fun _ => Fin d → ℝ) e) x) = F x := fun x => by
    rw [← hFF', hex]
  have hF'i : Integrable F' := integrable_evenQr_integrand hij h₂.1 c hperp θ hr
  have hFi : Integrable F := by
    have := (hmpe.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF'i
    exact this.congr (Eventually.of_forall hF'e)
  have hQ : evenQr hij S n c r θ = ∫ x, F x := by
    change ∫ y, F' y = _
    rw [← hmpe.integral_comp']
    exact integral_congr_ae (Eventually.of_forall hF'e)
  -- the position maps move in the plane of the frame only
  have hmove : ∀ (Q : PosMap (Fin d → ℝ) (Fin 2 → ℝ)) (v : Fin d → ℝ),
      (∀ z, Q.move z 0 = P.perp z + v) → ∀ z p, P.perp (Q.move z p) = P.perp z := by
    intro Q v hQ z p
    have h := hQ (Q.move z p)
    rw [Q.move_move, hQ z] at h
    exact (add_right_cancel h).symm
  -- integrate over the planar positions of the blocks
  have hfib : ∀ x, ∫ y, F ((pairPos n n Qm Qp).move x y) =
      S₁ (matchConf P W x) * (φm (Qm.move (x (blkL n n)) 0) * φp (Qp.move (x (blkR n n)) 0) *
        O x) := fun x => by
    have e1 : ∀ y, F ((pairPos n n Qm Qp).move x y) = (S₁ (matchConf P W x) * O x) *
        (cm (Qm.move (x (blkL n n)) (fstHalf y)) * cp (Qp.move (x (blkR n n)) (sndHalf y))) :=
      fun y => by
        have hc : matchConf P W ((pairPos n n Qm Qp).move x y) = matchConf P W x := by
          simp only [matchConf, move_blkL, move_blkR, move_outL, move_outR, hmove Qm a hQm,
            hmove Qp b hQp]
        simp only [hF, hc, hO, move_blkL, move_blkR, move_outL, move_outR]
        ring
    simp only [e1]
    rw [integral_const_mul, integral_halves (fun p => cm (Qm.move (x (blkL n n)) p))
      fun p => cp (Qp.move (x (blkR n n)) p), hφm, hφp]
    simp only [fibreMass, hcm, hcp]
    ring
  rw [hQ, (pairPos n n Qm Qp).integral_eq_integral_fiber hFi hm hm1]
  simp only [hfib]
  -- the change of variables on the outer points
  set T : (Fin ((1 + n) + (1 + n)) → Fin d → ℝ) → Fin ((1 + n) + (1 + n)) → Fin d → ℝ := fun x =>
    quad (x (blkL n n)) (fun l => τ (x (outL l)) + a) (x (blkR n n))
      fun l => x (outR l) + (b - W) with hT
  have hTc : Continuous T := by
    refine continuous_pi (slot_cases ?_ (fun l => ?_) ?_ fun l => ?_) <;>
      simp only [hT, quad_blkL, quad_outL, quad_blkR, quad_outR]
    · exact continuous_apply _
    · exact (hτc.comp (continuous_apply _)).add continuous_const
    · exact continuous_apply _
    · exact (continuous_apply _).add continuous_const
  have hTi : Injective T := fun x x' h => by
    refine slot_ext ?_ (fun l => ?_) ?_ (fun l => ?_)
    · simpa [hT] using congrFun h (blkL n n)
    · have := congrFun h (outL l)
      simp only [hT, quad_outL] at this
      rw [← hττ (x _), add_right_cancel this, hττ]
    · simpa [hT] using congrFun h (blkR n n)
    · simpa [hT] using congrFun h (outR l)
  have hTm : MeasurePreserving T volume volume := by
    have h := measurePreserving_pi
      (fun _ : Fin ((1 + n) + (1 + n)) => (volume : Measure (Fin d → ℝ))) (fun _ => volume)
      (f := quad (k₁ := n) (k₂ := n) id (fun _ z => τ z + a) id fun _ z => z + (b - W))
      (slot_cases (by simpa using MeasurePreserving.id _)
        (fun l => by
          simpa [comp_def] using (measurePreserving_add_right volume a).comp hτm)
        (by simpa using MeasurePreserving.id _)
        fun l => by simpa using measurePreserving_add_right volume (b - W))
    convert h using 1
    funext x
    refine slot_ext ?_ (fun l => ?_) ?_ (fun l => ?_) <;> simp [hT]
  rw [sepConf, ← hTm.integral_comp (hTc.measurableEmbedding hTi), ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h1 : (pairPos n n Qm Qp).pos (T x) = (pairPos n n Qm Qp).pos x :=
    half_ext (by simp only [fstHalf_pos, hT, quad_blkL]) (by simp only [sndHalf_pos, hT, quad_blkR])
  have h2 : pairMap τ w ((pairPos n n Qm Qp).move (T x) 0) = fun i => matchConf P W x i + τ a := by
    have hw' : b + w = W + τ a := by rw [← hw]; abel
    have e1 : fstHalf (0 : Fin 4 → ℝ) = 0 := rfl
    have e2 : sndHalf (0 : Fin 4 → ℝ) = 0 := rfl
    refine slot_ext ?_ (fun l => ?_) ?_ (fun l => ?_)
    · refine (Fin.append_left _ _ _).trans ?_
      change τ ((pairPos n n Qm Qp).move (T x) 0 (blkL n n)) = _
      simp only [move_blkL, e1, hQm, hT, quad_blkL, matchConf, hτa, hτP]
    · refine (Fin.append_left _ _ _).trans ?_
      change τ ((pairPos n n Qm Qp).move (T x) 0 (outL l)) = _
      simp only [move_outL, hT, quad_outL, matchConf, hτa, hττ]
    · refine (Fin.append_right _ _ _).trans ?_
      change (pairPos n n Qm Qp).move (T x) 0 (blkR n n) + w = _
      simp only [move_blkR, e2, hQp, hT, quad_blkR, matchConf]
      rw [add_assoc, hw', add_assoc]
    · refine (Fin.append_right _ _ _).trans ?_
      change (pairPos n n Qm Qp).move (T x) 0 (outR l) + w = _
      simp only [move_outR, hT, quad_outR, matchConf]
      rw [add_assoc, show b - W + w = τ a by rw [sub_add_eq_add_sub, hw']; abel]
  have h3 : ∀ l, G0m l ((pairPos n n Qm Qp).move (T x) 0 (outL l)) =
      gm l (x (outL l)) := fun l => by
    simp only [move_outL, hT, quad_outL, hGm, hττ]
  have h4 : ∀ l, G0p l ((pairPos n n Qm Qp).move (T x) 0 (outR l)) = gp l (x (outR l) - W) :=
    fun l => by
      simp only [move_outR, hT, quad_outR]
      rw [show x (outR l) + (b - W) = x (outR l) - W + b by abel, hGp]
  have h5 : (pairPos n n Qm Qp).move (T x) 0 (blkL n n) = Qm.move (x (blkL n n)) 0 := by
    simp only [move_blkL, hT, quad_blkL]; rfl
  have h6 : (pairPos n n Qm Qp).move (T x) 0 (blkR n n) = Qp.move (x (blkR n n)) 0 := by
    simp only [move_blkR, hT, quad_blkR]; rfl
  simp only
  rw [h1, confFn, h2, ← Complex.ofReal_mul]
  simp only [h3, h4, h5, h6]
  congr 2
  by_cases h0 : φm (Qm.move (x (blkL n n)) 0) * φp (Qp.move (x (blkR n n)) 0) * O x = 0
  · rw [h0, mul_zero, mul_zero]
  congr 1
  -- some point of the fibre has nonzero centre tests
  obtain ⟨h7, hOx⟩ := mul_ne_zero_iff.1 h0
  obtain ⟨h8, h9⟩ := mul_ne_zero_iff.1 h7
  obtain ⟨p, hp⟩ : ∃ p, cm (Qm.move (x (blkL n n)) p) ≠ 0 := by
    by_contra hcon; push Not at hcon
    refine h8 ?_
    rw [hφm, fibreMass]
    exact integral_eq_zero_of_ae (Eventually.of_forall hcon)
  obtain ⟨q, hq⟩ : ∃ q, cp (Qp.move (x (blkR n n)) q) ≠ 0 := by
    by_contra hcon; push Not at hcon
    refine h9 ?_
    rw [hφp, fibreMass]
    exact integral_eq_zero_of_ae (Eventually.of_forall hcon)
  have hmem := hsepI ((pairPos n n Qm Qp).move x (glue p q)) (by
    simp only [hO, move_blkL, move_blkR, move_outL, move_outR, fstHalf_glue, sndHalf_glue]
    exact mul_ne_zero (mul_ne_zero hp hq) hOx)
  have hc : matchConf P W ((pairPos n n Qm Qp).move x (glue p q)) = matchConf P W x := by
    simp only [matchConf, move_blkL, move_blkR, move_outL, move_outR, hmove Qm a hQm,
      hmove Qp b hQp]
  rw [hc] at hmem
  exact h₁.translate (τ a) hmem

end Match

end StatMech.Ising.Scaling.Law.TwoSep
