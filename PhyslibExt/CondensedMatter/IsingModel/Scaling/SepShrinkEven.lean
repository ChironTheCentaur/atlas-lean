/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepShrinkOdd

/-!
# Shrinking the smeared even-order line function to points (rung E5b, part 1)

For the pinned even-order angular function `evenQ hij S m c = ∫_{r>0} Q_r g(log r) dr/r`
(#1202, `AngularPinned`):

* `evenQr_eq_integral`: the change of variables (outer slots rotated back, the outer group of the
  second centre translated back by `w = r R_θ e`): `Q_r(θ) = ∫ S (R_{-θ} (Ψ_r x)) ∏ tests(x)`, with
  `Ψ_r` the two-centre configuration map (centres projected to the axis, the second centre and
  its group moved by `r e`).
* `twoΨ_mem_sepSet`: for `r > 0` and tests in the narrow sectors, `Ψ_r x` is separated (the `i`-th
  coordinates of the four groups are `< 0`, `0`, `r`, `> r`).
* `continuousOn_evenQr`: `r ↦ Q_r(θ)` is continuous on `(0, ∞)`.
* `evenQ_eq_gaussian`: `evenQ θ = ∫ Q_{e^u}(θ) d N(mean, var)(u)`.
* `eq_zero_of_gaussian`: a bounded continuous `h` with `∫ h dN(μ, v) = 0` for all `μ`, `v ≠ 0`
  vanishes (concentration `v → 0`).
* `evenQr_shift_eq_zero`: band-form `evenQ` for every configuration and `EvenQBounded` give the
  shift identity of `r ↦ Q_r` at every `r > 0`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.SepExtension

open Set Filter Topology MeasureTheory Metric Complex
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.AngularInduction
open StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ}

/-! ## Slots of a two-centre configuration -/

theorem val_centreIdx₁ (m : ℕ) : ((centreIdx₁ m : Fin (m + (2 + m))) : ℕ) = m := by
  simp [centreIdx₁]

theorem val_centreIdx₂ (m : ℕ) : ((centreIdx₂ m : Fin (m + (2 + m))) : ℕ) = m + 1 := by
  simp [centreIdx₂]

theorem two_cases {m : ℕ} (l : Fin (m + (2 + m))) :
    (∃ a : Fin m, l = Fin.castAdd (2 + m) a) ∨ l = centreIdx₁ m ∨ l = centreIdx₂ m ∨
      ∃ a : Fin m, l = Fin.natAdd m (Fin.natAdd 2 a) := by
  refine Fin.addCases (fun a => Or.inl ⟨a, rfl⟩) (fun b => ?_) l
  refine Fin.addCases (fun c => ?_) (fun a => Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))) b
  fin_cases c
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))

theorem gm_ne_c₁ {m : ℕ} (a : Fin m) : (Fin.castAdd (2 + m) a : Fin (m + (2 + m))) ≠ centreIdx₁ m :=
  Fin.ne_of_val_ne (by rw [val_centreIdx₁]; simp only [Fin.coe_castAdd]; omega)

theorem gm_ne_c₂ {m : ℕ} (a : Fin m) : (Fin.castAdd (2 + m) a : Fin (m + (2 + m))) ≠ centreIdx₂ m :=
  Fin.ne_of_val_ne (by rw [val_centreIdx₂]; simp; omega)

theorem gp_ne_c₁ {m : ℕ} (a : Fin m) :
    (Fin.natAdd m (Fin.natAdd 2 a) : Fin (m + (2 + m))) ≠ centreIdx₁ m :=
  Fin.ne_of_val_ne (by rw [val_centreIdx₁]; simp)

theorem gp_ne_c₂ {m : ℕ} (a : Fin m) :
    (Fin.natAdd m (Fin.natAdd 2 a) : Fin (m + (2 + m))) ≠ centreIdx₂ m :=
  Fin.ne_of_val_ne (by rw [val_centreIdx₂]; simp; omega)

theorem c₁_ne_c₂ (m : ℕ) : (centreIdx₁ m : Fin (m + (2 + m))) ≠ centreIdx₂ m :=
  Fin.ne_of_val_ne (by rw [val_centreIdx₁, val_centreIdx₂]; omega)

/-- `1` on the outer group of the second centre, `0` elsewhere. -/
noncomputable def evenInd (m : ℕ) : Fin (m + (2 + m)) → ℝ :=
  Fin.append (fun _ => 0) (Fin.append (fun _ => 0) (fun _ => 1))

/-- Angles of the even change of variables: `θ` on the outer slots, `0` at the centres. -/
noncomputable def evenτ (m : ℕ) (θ : ℝ) : Fin (m + (2 + m)) → ℝ :=
  Fin.append (fun _ => θ) (Fin.append (fun _ => 0) (fun _ => θ))

section slots
variable {m : ℕ}

@[simp] theorem evenInd_gm (a : Fin m) : evenInd m (Fin.castAdd (2 + m) a) = 0 := by simp [evenInd]
@[simp] theorem evenInd_c₁ : evenInd m (centreIdx₁ m) = 0 := by simp [evenInd, centreIdx₁]
@[simp] theorem evenInd_c₂ : evenInd m (centreIdx₂ m) = 0 := by simp [evenInd, centreIdx₂]
@[simp] theorem evenInd_gp (a : Fin m) : evenInd m (Fin.natAdd m (Fin.natAdd 2 a)) = 1 := by
  simp [evenInd]
@[simp] theorem evenτ_gm (θ : ℝ) (a : Fin m) : evenτ m θ (Fin.castAdd (2 + m) a) = θ := by
  simp [evenτ]
@[simp] theorem evenτ_c₁ (θ : ℝ) : evenτ m θ (centreIdx₁ m) = 0 := by simp [evenτ, centreIdx₁]
@[simp] theorem evenτ_c₂ (θ : ℝ) : evenτ m θ (centreIdx₂ m) = 0 := by simp [evenτ, centreIdx₂]
@[simp] theorem evenτ_gp (θ : ℝ) (a : Fin m) : evenτ m θ (Fin.natAdd m (Fin.natAdd 2 a)) = θ := by
  simp [evenτ]

variable (P : PlanarFrame d) (gm gp : Fin m → (Fin d → ℝ) → ℝ) (ρ : ℝ × ℝ → ℝ)
  (fm fp : (Fin d → ℝ) → ℝ) (w : Fin d → ℝ)

@[simp] theorem twoTests_gm (a : Fin m) :
    twoTests P gm gp ρ fm fp w (Fin.castAdd (2 + m) a) = gm a := by simp [twoTests]
@[simp] theorem twoTests_c₁ :
    twoTests P gm gp ρ fm fp w (centreIdx₁ m) = fun z => ρ (P.L z, P.Y z) * fm z := by
  simp [twoTests, centreIdx₁]
@[simp] theorem twoTests_c₂ :
    twoTests P gm gp ρ fm fp w (centreIdx₂ m) = fun z => ρ (P.L z, P.Y z) * fp z := by
  simp [twoTests, centreIdx₂]
@[simp] theorem twoTests_gp (a : Fin m) :
    twoTests P gm gp ρ fm fp w (Fin.natAdd m (Fin.natAdd 2 a)) = fun z => gp a (z - w) := by
  simp [twoTests]

end slots

/-! ## The two-centre configuration map -/

/-- **The two-centre configuration map** `Ψ_r`: centres projected to the axis, the second centre
and its outer group moved by `r e_i`. -/
noncomputable def twoΨ {i j : Fin d} (hij : i ≠ j) (m : ℕ) (r : ℝ)
    (x : Fin (m + (2 + m)) → Fin d → ℝ) : Fin (m + (2 + m)) → Fin d → ℝ :=
  Function.update (Function.update (fun l => x l + evenInd m l • (r • Pi.single i 1))
    (centreIdx₁ m) ((AngularInduction.coordFrame hij).perp (x (centreIdx₁ m))))
    (centreIdx₂ m) ((AngularInduction.coordFrame hij).perp (x (centreIdx₂ m)) + r • Pi.single i 1)

section twoΨ
variable {i j : Fin d} (hij : i ≠ j) {m : ℕ} (r : ℝ) (x : Fin (m + (2 + m)) → Fin d → ℝ)

@[simp] theorem twoΨ_gm (a : Fin m) : twoΨ hij m r x (Fin.castAdd (2 + m) a) = x (Fin.castAdd (2 + m) a) := by
  simp [twoΨ, Function.update_of_ne (gm_ne_c₂ a), Function.update_of_ne (gm_ne_c₁ a)]
@[simp] theorem twoΨ_c₁ :
    twoΨ hij m r x (centreIdx₁ m) = (AngularInduction.coordFrame hij).perp (x (centreIdx₁ m)) := by
  simp [twoΨ, Function.update_of_ne (c₁_ne_c₂ m)]
@[simp] theorem twoΨ_c₂ : twoΨ hij m r x (centreIdx₂ m) =
    (AngularInduction.coordFrame hij).perp (x (centreIdx₂ m)) + r • Pi.single i 1 := by
  simp [twoΨ]
@[simp] theorem twoΨ_gp (a : Fin m) : twoΨ hij m r x (Fin.natAdd m (Fin.natAdd 2 a)) =
    x (Fin.natAdd m (Fin.natAdd 2 a)) + r • Pi.single i 1 := by
  simp [twoΨ, Function.update_of_ne (gp_ne_c₂ a), Function.update_of_ne (gp_ne_c₁ a)]

end twoΨ

theorem continuous_twoΨ {i j : Fin d} (hij : i ≠ j) (m : ℕ) :
    Continuous fun p : ℝ × (Fin (m + (2 + m)) → Fin d → ℝ) => twoΨ hij m p.1 p.2 := by
  unfold twoΨ
  refine Continuous.update (Continuous.update ?_ _ ?_) _ ?_
  · exact continuous_pi fun l => by fun_prop
  · exact (continuous_perp _).comp ((continuous_apply _).comp continuous_snd)
  · exact ((continuous_perp _).comp ((continuous_apply _).comp continuous_snd)).add
      (continuous_fst.smul continuous_const)

theorem planeRot_smul (i j : Fin d) (s r : ℝ) (z : Fin d → ℝ) :
    planeRot i j s (r • z) = r • planeRot i j s z := by
  funext l
  simp only [planeRot, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem rot_smul {i j : Fin d} (hij : i ≠ j) (s r : ℝ) (z : Fin d → ℝ) :
    (coordRot hij).rot s (r • z) = r • (coordRot hij).rot s z :=
  planeRot_smul i j _ r z

/-- The test product of a two-centre configuration, outer group of the second centre at `0`. -/
noncomputable def twoProd {i j : Fin d} (hij : i ≠ j) {m : ℕ} (c : TwoConfig d m i j)
    (x : Fin (m + (2 + m)) → Fin d → ℝ) : ℝ :=
  ∏ l, twoTests (AngularInduction.coordFrame hij) c.gm.g c.gp.g c.ρ c.fm c.fp 0 l (x l)

/-- **The change of variables** for `Q_r(θ)`. -/
theorem evenQr_eq_integral {i j : Fin d} (hij : i ≠ j) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ)
    (m : ℕ) (c : TwoConfig d m i j) (r θ : ℝ) :
    evenQr hij S m c r θ =
      ∫ x, S _ (slotRot hij (-θ) (twoΨ hij m r x)) * twoProd hij c x := by
  set P := AngularInduction.coordFrame hij with hP
  set w : Fin d → ℝ := r • planeRot i j θ P.e with hw
  have hwe : w = (coordRot hij).rot (-θ) (r • Pi.single i 1) := by
    rw [hw, rot_smul]; show _ = r • planeRot i j (- -θ) _; rw [neg_neg]; rfl
  set b : Fin (m + (2 + m)) → Fin d → ℝ := fun l => evenInd m l • w with hb
  set τ := evenτ m (-θ) with hτ
  set F : (Fin (m + (2 + m)) → Fin d → ℝ) → ℝ := fun x =>
    S _ (Function.update (Function.update x (centreIdx₁ m) (P.perp (x (centreIdx₁ m))))
      (centreIdx₂ m) (P.perp (x (centreIdx₂ m)) + w)) *
      ∏ l, twoTests P (rotTests i j c.gm.g θ) (rotTests i j c.gp.g θ) c.ρ c.fm c.fp w l (x l)
    with hF
  have h1 : evenQr hij S m c r θ = ∫ x, F x := rfl
  have h2 : ∫ x, F x = ∫ x, F (partRot hij τ x + b) :=
    (((partRot_measurePreserving hij τ).integral_comp (partRot_measurableEmbedding hij τ)
      (fun y => F (y + b))).trans (integral_add_right_eq_self F b)).symm
  rw [h1, h2]
  congr 1
  funext x
  simp only [hF]
  congr 1
  · congr 1
    funext l
    rcases two_cases l with ⟨a, rfl⟩ | rfl | rfl | ⟨a, rfl⟩
    · rw [Function.update_of_ne (gm_ne_c₂ a), Function.update_of_ne (gm_ne_c₁ a)]
      simp [hb, hτ, partRot, slotRot]
    · rw [Function.update_of_ne (c₁_ne_c₂ m), Function.update_self]
      simp only [hb, hτ, partRot, slotRot, Pi.add_apply, evenτ_c₁, evenInd_c₁, zero_smul,
        add_zero, (coordRot hij).zero, twoΨ_c₁]
      rw [rot_perp]
    · rw [Function.update_self]
      simp only [hb, hτ, partRot, slotRot, Pi.add_apply, evenτ_c₂, evenInd_c₂, zero_smul,
        add_zero, (coordRot hij).zero, twoΨ_c₂]
      rw [rot_add_vec, rot_perp, hwe]
    · rw [Function.update_of_ne (gp_ne_c₂ a), Function.update_of_ne (gp_ne_c₁ a)]
      simp only [hb, hτ, partRot, slotRot, Pi.add_apply, evenτ_gp, evenInd_gp, one_smul,
        twoΨ_gp]
      rw [rot_add_vec, hwe]
  · refine Finset.prod_congr rfl fun l _ => ?_
    rcases two_cases l with ⟨a, rfl⟩ | rfl | rfl | ⟨a, rfl⟩
    · simp only [twoTests_gm, hb, hτ, partRot, Pi.add_apply, evenτ_gm, evenInd_gm, zero_smul,
        add_zero]
      exact rotTests_rot hij _ θ a _
    · simp [hb, hτ, partRot, (coordRot hij).zero, hP]
    · simp [hb, hτ, partRot, (coordRot hij).zero, hP]
    · simp only [twoTests_gp, hb, hτ, partRot, Pi.add_apply, evenτ_gp, evenInd_gp, one_smul,
        add_sub_cancel_right, sub_zero]
      exact rotTests_rot hij _ θ a _

/-! ## Separation of the two-centre configurations -/

theorem twoΨ_mem_sepSet {i j : Fin d} (hij : i ≠ j) {m : ℕ} {r : ℝ} (hr : 0 < r)
    {x : Fin (m + (2 + m)) → Fin d → ℝ}
    (hneg : ∀ a : Fin m, x (Fin.castAdd (2 + m) a) ∈ negSector i j)
    (hpos : ∀ a : Fin m, x (Fin.natAdd m (Fin.natAdd 2 a)) ∈ posSector i j)
    (hdm : Pairwise fun a b : Fin m => x (Fin.castAdd (2 + m) a) ≠ x (Fin.castAdd (2 + m) b))
    (hdp : Pairwise fun a b : Fin m =>
      x (Fin.natAdd m (Fin.natAdd 2 a)) ≠ x (Fin.natAdd m (Fin.natAdd 2 b))) :
    twoΨ hij m r x ∈ sepSet d _ := by
  have hn : ∀ a, x (Fin.castAdd (2 + m) a) i < 0 := fun a => (hneg a).1
  have hp : ∀ a, 0 < x (Fin.natAdd m (Fin.natAdd 2 a)) i := fun a => (hpos a).1
  have hpi : ∀ z, (AngularInduction.coordFrame hij).perp z i = 0 := coordFrame_perp_i hij
  intro a b hab h
  have hi := congrFun h i
  rcases two_cases a with ⟨a, rfl⟩ | rfl | rfl | ⟨a, rfl⟩ <;>
    rcases two_cases b with ⟨b, rfl⟩ | rfl | rfl | ⟨b, rfl⟩ <;>
    simp only [twoΨ_gm, twoΨ_c₁, twoΨ_c₂, twoΨ_gp, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one, hpi] at h hi
  all_goals first
    | exact hab rfl
    | (have := hn a; have := hn b; have := hp a; have := hp b; linarith)
    | (have := hn a; linarith)
    | (have := hn b; linarith)
    | (have := hp a; linarith)
    | (have := hp b; linarith)
    | linarith
    | skip
  · exact hdm (fun e => hab (by rw [e])) h
  · exact hdp (fun e => hab (by rw [e])) (add_right_cancel h)

/-! ## Continuity in `r` -/

/-- A parametric integral `r ↦ ∫ S (Ψ r x) T x` is continuous on `(0, ∞)` when `Ψ` is jointly
continuous, `T` is continuous and vanishes off a compact `K`, and `Ψ r` maps `K` into `sepSet`
for `r > 0`. -/
theorem continuousOn_param_integral {n : ℕ} {S : (Fin n → Fin d → ℝ) → ℝ}
    (hS : ContinuousOn S (sepSet d n)) {Ψ : ℝ → (Fin n → Fin d → ℝ) → (Fin n → Fin d → ℝ)}
    (hΨ : Continuous fun p : ℝ × (Fin n → Fin d → ℝ) => Ψ p.1 p.2)
    {T : (Fin n → Fin d → ℝ) → ℝ} (hT : Continuous T) {K : Set (Fin n → Fin d → ℝ)}
    (hK : IsCompact K) (hTK : ∀ x, x ∉ K → T x = 0)
    (hsep : ∀ r, 0 < r → ∀ x ∈ K, Ψ r x ∈ sepSet d n) :
    ContinuousOn (fun r => ∫ x, S (Ψ r x) * T x) (Ioi 0) := by
  intro r₀ hr₀
  have hr₀' : (0 : ℝ) < r₀ := hr₀
  refine ContinuousAt.continuousWithinAt ?_
  set I : Set ℝ := Icc (r₀ / 2) (2 * r₀) with hI
  have hIn : I ∈ 𝓝 r₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hIpos : ∀ r ∈ I, 0 < r := fun r hr => by linarith [hr.1]
  have hFc : ContinuousOn (fun p : ℝ × (Fin n → Fin d → ℝ) => S (Ψ p.1 p.2) * T p.2) (I ×ˢ K) :=
    (hS.comp (hΨ.continuousOn (s := I ×ˢ K)) fun p hp => hsep p.1 (hIpos p.1 hp.1) p.2 hp.2).mul
      (hT.comp continuous_snd).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hFc
  have hmeas : ∀ r ∈ I, Integrable fun x => S (Ψ r x) * T x := by
    intro r hr
    have hc : ContinuousOn (fun x => S (Ψ r x) * T x) K :=
      (hS.comp (hΨ.comp (Continuous.prodMk_right r)).continuousOn
        fun x hx => hsep r (hIpos r hr) x hx).mul hT.continuousOn
    refine (hc.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero fun x hx => ?_
    simp [hTK x hx]
  refine continuousAt_of_dominated (bound := K.indicator fun _ => C)
    (Filter.eventually_of_mem hIn fun r hr => (hmeas r hr).aestronglyMeasurable)
    (Filter.eventually_of_mem hIn fun r hr => Eventually.of_forall fun x => ?_)
    ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet)
    (Eventually.of_forall fun x => ?_)
  · by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]; exact hC (r, x) ⟨hr, hx⟩
    · rw [indicator_of_notMem hx, hTK x hx, mul_zero, norm_zero]
  · by_cases hx : x ∈ K
    · refine ContinuousAt.mul ?_ continuousAt_const
      have hg : ContinuousAt (fun r => Ψ r x) r₀ :=
        (hΨ.comp (Continuous.prodMk_left x)).continuousAt
      exact ContinuousAt.comp (g := S) (f := fun r => Ψ r x) (x := r₀)
        (hS.continuousAt (sepSet_isOpen.mem_nhds (hsep r₀ hr₀' x hx))) hg
    · simp only [hTK x hx, mul_zero]; exact continuousAt_const

section tests
variable {i j : Fin d} (hij : i ≠ j) {m : ℕ} (c : TwoConfig d m i j)

theorem twoTests_zero_gp (a : Fin m) :
    twoTests (AngularInduction.coordFrame hij) c.gm.g c.gp.g c.ρ c.fm c.fp 0
      (Fin.natAdd m (Fin.natAdd 2 a)) = c.gp.g a := by
  rw [twoTests_gp]; funext z; rw [sub_zero]

theorem continuous_twoTests (l : Fin (m + (2 + m))) :
    Continuous (twoTests (AngularInduction.coordFrame hij) c.gm.g c.gp.g c.ρ c.fm c.fp 0 l) := by
  have hLY := (AngularInduction.coordFrame hij).L.continuous_of_finiteDimensional.prodMk
    (AngularInduction.coordFrame hij).Y.continuous_of_finiteDimensional
  rcases two_cases l with ⟨a, rfl⟩ | rfl | rfl | ⟨a, rfl⟩
  · rw [twoTests_gm]; exact c.gm.cont a
  · rw [twoTests_c₁]; exact (c.ρ_cont.comp hLY).mul c.fm_cont
  · rw [twoTests_c₂]; exact (c.ρ_cont.comp hLY).mul c.fp_cont
  · rw [twoTests_zero_gp]; exact c.gp.cont a

theorem hasCompactSupport_twoTests (l : Fin (m + (2 + m))) :
    HasCompactSupport
      (twoTests (AngularInduction.coordFrame hij) c.gm.g c.gp.g c.ρ c.fm c.fp 0 l) := by
  rcases two_cases l with ⟨a, rfl⟩ | rfl | rfl | ⟨a, rfl⟩
  · rw [twoTests_gm]; exact c.gm.cpt a
  · rw [twoTests_c₁]; exact c.fm_cpt.mul_left
  · rw [twoTests_c₂]; exact c.fp_cpt.mul_left
  · rw [twoTests_zero_gp]; exact c.gp.cpt a

theorem continuous_twoProd : Continuous (twoProd hij c) :=
  continuous_finsetProd _ fun l _ => (continuous_twoTests hij c l).comp (continuous_apply l)

/-- The compact box of the two-centre test product. -/
noncomputable def twoBox : Set (Fin (m + (2 + m)) → Fin d → ℝ) :=
  suppBox (twoTests (AngularInduction.coordFrame hij) c.gm.g c.gp.g c.ρ c.fm c.fp 0)

theorem isCompact_twoBox : IsCompact (twoBox hij c) :=
  isCompact_univ_pi fun l => hasCompactSupport_twoTests hij c l

theorem twoProd_eq_zero {x : Fin (m + (2 + m)) → Fin d → ℝ} (hx : x ∉ twoBox hij c) :
    twoProd hij c x = 0 :=
  prod_eq_zero_of_not_mem_suppBox hx

theorem twoΨ_mem_sepSet_of_box {r : ℝ} (hr : 0 < r) {x : Fin (m + (2 + m)) → Fin d → ℝ}
    (hx : x ∈ twoBox hij c) : twoΨ hij m r x ∈ sepSet d _ := by
  have hmem : ∀ l, x l ∈ tsupport
      (twoTests (AngularInduction.coordFrame hij) c.gm.g c.gp.g c.ρ c.fm c.fp 0 l) :=
    fun l => hx l (mem_univ l)
  have hgm : ∀ a, x (Fin.castAdd (2 + m) a) ∈ tsupport (c.gm.g a) := fun a => by
    have := hmem (Fin.castAdd (2 + m) a); rwa [twoTests_gm] at this
  have hgp : ∀ a, x (Fin.natAdd m (Fin.natAdd 2 a)) ∈ tsupport (c.gp.g a) := fun a => by
    have := hmem (Fin.natAdd m (Fin.natAdd 2 a)); rwa [twoTests_zero_gp] at this
  refine twoΨ_mem_sepSet hij hr (fun a => c.gm.sub a (hgm a)) (fun a => c.gp.sub a (hgp a))
    (fun a b hab h => Set.disjoint_left.1 (c.gm.sep hab) (hgm a) (h ▸ hgm b))
    (fun a b hab h => Set.disjoint_left.1 (c.gp.sep hab) (hgp a) (h ▸ hgp b))

end tests

/-- **`r ↦ Q_r(θ)` is continuous on `(0, ∞)`.** -/
theorem continuousOn_evenQr {hd : 2 < d} {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ}
    (hS : ∀ n, IsSepDensity hd n (S n)) {i j : Fin d} (hij : i ≠ j) (m : ℕ)
    (c : TwoConfig d m i j) (θ : ℝ) :
    ContinuousOn (fun r => evenQr hij S m c r θ) (Ioi 0) := by
  have e : (fun r => evenQr hij S m c r θ) =
      fun r => ∫ x, S _ (slotRot hij (-θ) (twoΨ hij m r x)) * twoProd hij c x :=
    funext fun r => evenQr_eq_integral hij S m c r θ
  rw [e]
  exact continuousOn_param_integral (Ψ := fun r x => slotRot hij (-θ) (twoΨ hij m r x)) (hS _).1
    ((continuous_slotRot_joint hij).comp (continuous_const.prodMk (continuous_twoΨ hij m)))
    (continuous_twoProd hij c) (isCompact_twoBox hij c) (fun x hx => twoProd_eq_zero hij c hx)
    fun r hr x hx => slotRot_mem_sepSet hij _ (twoΨ_mem_sepSet_of_box hij c hr hx)

/-! ## The log-Gaussian weight -/

/-- **`evenQ` as a Gaussian integral** in `u = log r`. -/
theorem evenQ_eq_gaussian {i j : Fin d} (hij : i ≠ j) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ)
    (m : ℕ) (c : TwoConfig d m i j) (θ : ℝ) :
    evenQ hij S m c θ = ((∫ u, evenQr hij S m c (Real.exp u) θ
      ∂(ProbabilityTheory.gaussianReal c.mean c.var) : ℝ) : ℂ) := by
  simp only [evenQ]
  congr 1
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul c.var_ne,
    ← integral_comp_log_Ioi_zero]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  simp only [smul_eq_mul, Real.exp_log hr]
  field_simp

/-- **Gaussian concentration**: a bounded continuous `h` whose integral against every Gaussian
`N(μ, v)`, `v ≠ 0`, vanishes is zero. -/
theorem eq_zero_of_gaussian {h : ℝ → ℝ} (hc : Continuous h) {C : ℝ} (hC : ∀ u, ‖h u‖ ≤ C)
    (h0 : ∀ (μ : ℝ) (v : NNReal), v ≠ 0 → ∫ u, h u ∂(ProbabilityTheory.gaussianReal μ v) = 0)
    (μ : ℝ) : h μ = 0 := by
  set γ := ProbabilityTheory.gaussianReal 0 1
  -- `N(μ, ε²) = (t ↦ ε t + μ)_* N(0, 1)`
  have hmap : ∀ ε : ℝ, ∫ u, h u ∂(ProbabilityTheory.gaussianReal μ (⟨ε ^ 2, sq_nonneg _⟩ * 1)) =
      ∫ t, h (ε * t + μ) ∂γ := by
    intro ε
    have e1 : ProbabilityTheory.gaussianReal μ (⟨ε ^ 2, sq_nonneg _⟩ * 1) =
        (γ.map (ε * ·)).map (· + μ) := by
      rw [ProbabilityTheory.gaussianReal_map_const_mul, ProbabilityTheory.gaussianReal_map_add_const]
      simp only [mul_zero, zero_add]
      rfl
    have hc' : Continuous fun x => h (x + μ) := hc.comp (continuous_id.add continuous_const)
    rw [e1, integral_map (by fun_prop) hc.aestronglyMeasurable,
      integral_map (by fun_prop) hc'.aestronglyMeasurable]
  have hlim : Tendsto (fun ε : ℝ => ∫ t, h (ε * t + μ) ∂γ) (𝓝[>] 0) (𝓝 (∫ _t, h μ ∂γ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun ε => (hc.comp ((continuous_const.mul continuous_id).add
        continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun ε => Eventually.of_forall fun t => hC _) (integrable_const C)
      (Eventually.of_forall fun t => ?_)
    have : Tendsto (fun ε : ℝ => ε * t + μ) (𝓝 0) (𝓝 (0 * t + μ)) :=
      ((continuous_id.mul continuous_const).add continuous_const).tendsto 0
    rw [zero_mul, zero_add] at this
    exact (hc.tendsto μ).comp (this.mono_left nhdsWithin_le_nhds)
  have hzero : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ t, h (ε * t + μ) ∂γ = 0 := by
    filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← hmap ε]
    refine h0 μ _ ?_
    refine mul_ne_zero (fun h' => pow_ne_zero 2 hε.ne' ?_) one_ne_zero
    exact congrArg Subtype.val h'
  have hl0 := (tendsto_congr' hzero).1 hlim
  rw [integral_const, probReal_univ, one_smul] at hl0
  exact tendsto_nhds_unique hl0 tendsto_const_nhds

end StatMech.Ising.Scaling.SepExtension
