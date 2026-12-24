/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepProfile
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularPeriod

/-!
# The line-centre moment through the separated kernel, with Qiu's profile

The pinned odd function `oddQ` (`AngularPinned`) is a line-centre moment `lineMoment` whose centre
carries an arbitrary planar profile `ρ` and an arbitrary test `f`. The block identity
(`sepBlockIdentity_of_sep`) wants the value `∫ w, ρ₀(L w, Y w) f₀(w) K(perp w)` for a profile with
`f₀` constant along the plane near the axis. This file joins the two:

* `lineMoment_eq_sepKernel`: the centre split, `lineMoment = ∫ w, ρ(L w, Y w) f(w) K(perp w)` with
  `K = sepKernel S gm gp`, for outer tests with disjoint closed supports off the axis;
* `integral_planar_swap`: `(∫ ζ) ∫ ρ f K(perp) = ∫ ζ(L, Y) F(perp) K(perp)` for an even weight `ζ`,
  `F v = ∫ A, ρ(A) f(v + A₁ e + A₂ u)`: only the planar average of `ρ f` enters the line value;
* `lineProfile`: the resulting `QiuProfile` (`ρ₀ = cρ`, `f₀ = (∫ cρ)⁻¹ F(perp) cφ`), and
  `lineMoment_eq_lineProfile`: the line-centre moment in the form of `hQ`.

Credit: Qiu, arXiv:2612.26587 (`sec:odd`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.SepBlock

open MeasureTheory Filter Topology Set
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.AngularInduction
open StatMech.Ising.Scaling.LawPairing

variable {d : ℕ}

/-! ## The planar part -/

/-- The planar coordinates of a point. -/
def planarPt (P : PlanarFrame d) (z : Fin d → ℝ) : ℝ × ℝ := (P.L z, P.Y z)

/-- The planar vector with given coordinates. -/
def planarVec (P : PlanarFrame d) (A : ℝ × ℝ) : Fin d → ℝ := A.1 • P.e + A.2 • P.u

theorem continuous_planarPt (P : PlanarFrame d) : Continuous (planarPt P) :=
  P.L.continuous_of_finiteDimensional.prodMk P.Y.continuous_of_finiteDimensional

theorem continuous_planarVec (P : PlanarFrame d) : Continuous (planarVec P) := by
  unfold planarVec; fun_prop

theorem continuous_perp (P : PlanarFrame d) : Continuous P.perp := by
  have hL : Continuous P.L := P.L.continuous_of_finiteDimensional
  have hY : Continuous P.Y := P.Y.continuous_of_finiteDimensional
  unfold PlanarFrame.perp
  fun_prop

theorem perp_add_planarVec (P : PlanarFrame d) (z : Fin d → ℝ) :
    P.perp z + planarVec P (planarPt P z) = z := P.perp_add z

theorem planarPt_perp_add (P : PlanarFrame d) (z : Fin d → ℝ) (A : ℝ × ℝ) :
    planarPt P (P.perp z + planarVec P A) = A := by
  simp [planarPt, planarVec, P.L_perp, P.Y_perp, P.L_e, P.L_u, P.Y_e, P.Y_u]

theorem perp_perp_add (P : PlanarFrame d) (z : Fin d → ℝ) (A : ℝ × ℝ) :
    P.perp (P.perp z + planarVec P A) = P.perp z := by
  have h := perp_add_planarVec P (P.perp z + planarVec P A)
  rw [planarPt_perp_add] at h
  exact add_right_cancel h

theorem norm_planarVec_le (P : PlanarFrame d) {A : ℝ × ℝ} {r : ℝ} (h1 : |A.1| ≤ r)
    (h2 : |A.2| ≤ r) : ‖planarVec P A‖ ≤ r * (‖P.e‖ + ‖P.u‖) := by
  unfold planarVec
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
  gcongr

/-! ## The centre split of the line-centre moment -/

section Split

variable (P : PlanarFrame d) {k₁ k₂ : ℕ} {S : (Fin (k₁ + (1 + k₂)) → Fin d → ℝ) → ℝ}
  {gm : Fin k₁ → (Fin d → ℝ) → ℝ} {gp : Fin k₂ → (Fin d → ℝ) → ℝ} {ρ : ℝ × ℝ → ℝ}
  {f : (Fin d → ℝ) → ℝ}

theorem update_append_centre (y₁ : Fin k₁ → Fin d → ℝ) (z : Fin 1 → Fin d → ℝ)
    (y₂ : Fin k₂ → Fin d → ℝ) (w : Fin d → ℝ) :
    Function.update (β := fun _ => Fin d → ℝ) (Fin.append y₁ (Fin.append z y₂))
        (centreIdx k₁ k₂) w = Fin.append y₁ (Fin.append (fun _ => w) y₂) := by
  funext l
  refine Fin.addCases (fun a => ?_) (fun b => ?_) l
  · rw [Function.update_of_ne, Fin.append_left, Fin.append_left]
    intro h
    have := congrArg Fin.val h
    simp [centreIdx] at this
    omega
  · refine Fin.addCases (fun b0 => ?_) (fun b' => ?_) b
    · have hb0 : b0 = 0 := Subsingleton.elim _ _
      subst hb0
      change Function.update (β := fun _ => Fin d → ℝ) _ (centreIdx k₁ k₂) w (centreIdx k₁ k₂) = _
      rw [Function.update_self, Fin.append_right, Fin.append_left]
    · rw [Function.update_of_ne]
      · simp only [Fin.append_right]
      · intro h
        have := congrArg Fin.val h
        simp [centreIdx] at this

theorem append_centre (y₁ : Fin k₁ → Fin d → ℝ) (z : Fin 1 → Fin d → ℝ)
    (y₂ : Fin k₂ → Fin d → ℝ) :
    Fin.append y₁ (Fin.append z y₂) (centreIdx k₁ k₂) = z 0 := by
  simp only [centreIdx, Fin.append_right, Fin.append_left]

/-- **The integrand of the line-centre moment is integrable** for continuous compactly supported
tests whose outer closed supports are pairwise disjoint and miss the axis. -/
theorem integrable_lineMoment (hS : ContinuousOn S (sepSet d _))
    (hgm : ∀ l, Continuous (gm l)) (hgp : ∀ l, Continuous (gp l))
    (hgmc : ∀ l, HasCompactSupport (gm l)) (hgpc : ∀ l, HasCompactSupport (gp l))
    (hρ : Continuous ρ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hmm : Pairwise fun a b => Disjoint (tsupport (gm a)) (tsupport (gm b)))
    (hpp : Pairwise fun a b => Disjoint (tsupport (gp a)) (tsupport (gp b)))
    (hmp : ∀ a b, Disjoint (tsupport (gm a)) (tsupport (gp b)))
    (hm0 : ∀ a, ∀ z ∈ tsupport (gm a), P.L z ≠ 0) (hp0 : ∀ a, ∀ z ∈ tsupport (gp a), P.L z ≠ 0) :
    Integrable fun x : Fin (k₁ + (1 + k₂)) → Fin d → ℝ =>
      S (Function.update x (centreIdx k₁ k₂) (P.perp (x (centreIdx k₁ k₂)))) *
        ∏ i, lineTests P gm gp ρ f i (x i) := by
  set cI := centreIdx k₁ k₂ with hcI
  set t := lineTests P gm gp ρ f with ht
  have htc : ∀ l, Continuous (t l) ∧ HasCompactSupport (t l) := by
    intro l
    refine Fin.addCases (fun a => ?_) (fun b => ?_) l
    · simp only [ht, lineTests, Fin.append_left]; exact ⟨hgm a, hgmc a⟩
    · refine Fin.addCases (fun b0 => ?_) (fun b' => ?_) b
      · simp only [ht, lineTests, Fin.append_right, Fin.append_left]
        exact ⟨(hρ.comp (continuous_planarPt P)).mul hf, hfc.mul_left⟩
      · simp only [ht, lineTests, Fin.append_right]; exact ⟨hgp b', hgpc b'⟩
  set u : (Fin (k₁ + (1 + k₂)) → Fin d → ℝ) → (Fin (k₁ + (1 + k₂)) → Fin d → ℝ) :=
    fun x => Function.update x cI (P.perp (x cI)) with hu
  have huc : Continuous u :=
    continuous_id.update cI ((continuous_perp P).comp (continuous_apply cI))
  set K : Set (Fin (k₁ + (1 + k₂)) → Fin d → ℝ) := Set.pi univ fun l => tsupport (t l) with hK
  have hKc : IsCompact K := isCompact_univ_pi fun l => (htc l).2
  have hsupp : tsupport (fun x => S (u x) * ∏ i, t i (x i)) ⊆ K := by
    refine closure_minimal (fun x hx l _ => ?_) hKc.isClosed
    have h1 := right_ne_zero_of_mul (Function.mem_support.1 hx)
    exact subset_tsupport _ ((Finset.prod_ne_zero_iff.1 h1) l (Finset.mem_univ l))
  refine integrable_of_tsupport (sepSet_isOpen.preimage huc)
    ((hS.comp huc.continuousOn fun x hx => hx).mul
      (continuous_finsetProd _ fun i _ => (htc i).1.comp (continuous_apply i)).continuousOn)
    hKc ?_ hsupp
  intro x hx
  have hxm : ∀ a, x (Fin.castAdd _ a) ∈ tsupport (gm a) := fun a => by
    have := hx (Fin.castAdd _ a) (mem_univ _)
    simpa only [ht, lineTests, Fin.append_left] using this
  have hxp : ∀ b, x (Fin.natAdd k₁ (Fin.natAdd 1 b)) ∈ tsupport (gp b) := fun b => by
    have := hx (Fin.natAdd k₁ (Fin.natAdd 1 b)) (mem_univ _)
    simpa only [ht, lineTests, Fin.append_right] using this
  -- the outer slots, and the centre slot
  have hcase : ∀ l, l ≠ cI →
      (∃ a, l = Fin.castAdd _ a) ∨ ∃ b, l = Fin.natAdd k₁ (Fin.natAdd 1 b) := by
    intro l hl
    revert hl
    refine Fin.addCases (fun a _ => Or.inl ⟨a, rfl⟩) (fun b => ?_) l
    refine Fin.addCases (fun b0 h => ?_) (fun b' _ => Or.inr ⟨b', rfl⟩) b
    have hb0 : b0 = 0 := Subsingleton.elim _ _
    subst hb0; exact absurd rfl h
  refine update_mem_sepSet x cI _ (fun a b ha hb hab => ?_) (fun a ha => ?_)
  · rcases hcase a ha with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hcase b hb with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact (hmm fun h => hab (by rw [h])).ne_of_mem (hxm a) (hxm b)
    · exact (hmp a b).ne_of_mem (hxm a) (hxp b)
    · exact ((hmp b a).ne_of_mem (hxm b) (hxp a)).symm
    · exact (hpp fun h => hab (by rw [h])).ne_of_mem (hxp a) (hxp b)
  · intro h
    have h0 : P.L (x a) = 0 := by rw [h, P.L_perp]
    rcases hcase a ha with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact hm0 a _ (hxm a) h0
    · exact hp0 a _ (hxp a) h0

/-- **The centre split of the line-centre moment**: the value is the integral of the centre
profile against the separated kernel read on the axis, and this integrand is integrable. -/
theorem lineMoment_eq_sepKernel (hint : Integrable fun x : Fin (k₁ + (1 + k₂)) → Fin d → ℝ =>
      S (Function.update x (centreIdx k₁ k₂) (P.perp (x (centreIdx k₁ k₂)))) *
        ∏ i, lineTests P gm gp ρ f i (x i)) :
    (Integrable fun w => ρ (planarPt P w) * f w * sepKernel S gm gp (fun _ => P.perp w)) ∧
      lineMoment P S gm gp ρ f =
        ∫ w, ρ (planarPt P w) * f w * sepKernel S gm gp (fun _ => P.perp w) := by
  set G : (Fin d → ℝ) → ℝ :=
    fun w => ρ (planarPt P w) * f w * sepKernel S gm gp (fun _ => P.perp w) with hG
  have key : ∀ z : Fin 1 → Fin d → ℝ, (∫ y : (Fin k₁ → Fin d → ℝ) × (Fin k₂ → Fin d → ℝ),
      S (Function.update (Fin.append y.1 (Fin.append z y.2)) (centreIdx k₁ k₂)
        (P.perp (Fin.append y.1 (Fin.append z y.2) (centreIdx k₁ k₂)))) *
        ∏ i, lineTests P gm gp ρ f i (Fin.append y.1 (Fin.append z y.2) i)) = G (z default) := by
    intro z
    simp only [append_centre, update_append_centre, lineTests, prod_append3, hG, sepKernel,
      Fin.prod_univ_one]
    rw [← integral_const_mul]
    congr 1; funext y
    simp only [planarPt, Fin.default_eq_zero]; ring
  have hmpv := volume_preserving_funUnique (Fin 1) (Fin d → ℝ)
  refine ⟨?_, ?_⟩
  · have hi := (measurePreserving_centreME (E := Fin d → ℝ) k₁ 1 k₂).integrable_comp_emb
      (centreME k₁ 1 k₂ _).measurableEmbedding |>.2 hint
    have h2 := hi.integral_prod_left
    simp only [Function.comp_apply, centreME_apply, key] at h2
    exact (hmpv.integrable_comp_emb (MeasurableEquiv.funUnique _ _).measurableEmbedding).1 h2
  · unfold lineMoment
    rw [integral_centre_split hint]
    simp only [key]
    exact hmpv.integral_comp' G

end Split

/-! ## Only the planar average of the centre profile enters -/

section Swap

variable (P : PlanarFrame d)

/-- The planar average `F v = ∫ A, ρ(A) f(v + A₁ e + A₂ u)`. -/
noncomputable def planarAvg (ρ : ℝ × ℝ → ℝ) (f : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ) : ℝ :=
  ∫ A : ℝ × ℝ, ρ A * f (v + planarVec P A)

/-- The planar swap `(w, A) ↦ (perp w + A₁ e + A₂ u, -(L w, Y w))`. -/
def planarSwap (q : (Fin d → ℝ) × (ℝ × ℝ)) : (Fin d → ℝ) × (ℝ × ℝ) :=
  (P.perp q.1 + planarVec P q.2, -planarPt P q.1)

/-- **The planar swap preserves Lebesgue measure** (three shears). -/
theorem measurePreserving_planarSwap :
    MeasurePreserving (planarSwap P) (volume : Measure ((Fin d → ℝ) × (ℝ × ℝ))) volume := by
  have hV := (continuous_planarVec P).measurable
  have hp := (continuous_planarPt P).measurable
  have hb : MeasurePreserving (fun q : (Fin d → ℝ) × (ℝ × ℝ) => (q.1, q.2 + -planarPt P q.1))
      (volume.prod volume) (volume.prod volume) :=
    MeasurePreserving.skew_product (g := fun w A => A + -planarPt P w) (MeasurePreserving.id _)
      (measurable_snd.add (hp.comp measurable_fst).neg)
      (Eventually.of_forall fun w => (measurePreserving_add_right volume _).map_eq)
  have ha' : MeasurePreserving (fun q : (ℝ × ℝ) × (Fin d → ℝ) => (q.1, q.2 + planarVec P q.1))
      (volume.prod volume) (volume.prod volume) :=
    MeasurePreserving.skew_product (g := fun A w => w + planarVec P A) (MeasurePreserving.id _)
      (measurable_snd.add (hV.comp measurable_fst))
      (Eventually.of_forall fun A => (measurePreserving_add_right volume _).map_eq)
  have ha : MeasurePreserving (fun q : (Fin d → ℝ) × (ℝ × ℝ) => (q.1 + planarVec P q.2, q.2))
      (volume.prod volume) (volume.prod volume) :=
    (Measure.measurePreserving_swap.comp ha').comp Measure.measurePreserving_swap
  have h := (ha.comp hb).comp ha
  rw [← Measure.volume_eq_prod] at h
  convert h using 1
  funext q
  have e : planarPt P (q.1 + planarVec P q.2) = planarPt P q.1 + q.2 := by
    refine Prod.ext ?_ ?_ <;> simp [planarPt, planarVec, P.L_e, P.L_u, P.Y_e, P.Y_u]
  have e2 : planarVec P (-planarPt P q.1) = -planarVec P (planarPt P q.1) := by
    simp only [planarVec, Prod.fst_neg, Prod.snd_neg]; module
  have e3 : q.2 + -planarPt P (q.1 + planarVec P q.2) = -planarPt P q.1 := by rw [e]; abel
  simp only [Function.comp_apply, planarSwap, e3, e2]
  refine Prod.ext ?_ rfl
  have h1 : P.perp q.1 = q.1 - planarVec P (planarPt P q.1) :=
    eq_sub_of_add_eq (perp_add_planarVec P q.1)
  simp only [h1]; abel

/-- **Only the planar average enters**: for an even integrable weight `ζ`,
`(∫ ζ) ∫ ρ f K(perp) = ∫ ζ(L, Y) F(perp) K(perp)`. -/
theorem integral_planar_swap {ρ ζ : ℝ × ℝ → ℝ} {f K : (Fin d → ℝ) → ℝ}
    (hg : Integrable fun w => ρ (planarPt P w) * f w * K (P.perp w)) (hζ : Integrable ζ)
    (hev : ∀ A, ζ (-A) = ζ A) :
    (∫ A, ζ A) * ∫ w, ρ (planarPt P w) * f w * K (P.perp w) =
      ∫ w, ζ (planarPt P w) * planarAvg P ρ f (P.perp w) * K (P.perp w) := by
  set g : (Fin d → ℝ) → ℝ := fun w => ρ (planarPt P w) * f w * K (P.perp w) with hgdef
  have hH : Integrable (fun q : (Fin d → ℝ) × (ℝ × ℝ) => g q.1 * ζ q.2)
      (volume.prod volume) := hg.mul_prod hζ
  have hT := measurePreserving_planarSwap P
  rw [Measure.volume_eq_prod] at hT
  have hHT := hT.integrable_comp_of_integrable hH
  have e1 : ∫ q, g q.1 * ζ q.2 ∂((volume : Measure (Fin d → ℝ)).prod
      (volume : Measure (ℝ × ℝ))) = (∫ w, g w) * ∫ A, ζ A := integral_prod_mul g ζ
  have e2 : ∫ q, g q.1 * ζ q.2 ∂((volume : Measure (Fin d → ℝ)).prod
      (volume : Measure (ℝ × ℝ))) =
      ∫ q, g (planarSwap P q).1 * ζ (planarSwap P q).2
        ∂((volume : Measure (Fin d → ℝ)).prod (volume : Measure (ℝ × ℝ))) := by
    conv_lhs => rw [← hT.map_eq]
    exact integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact hH.1)
  rw [mul_comm, ← e1, e2]
  refine (integral_prod _ hHT).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Function.comp_apply, planarSwap, hgdef, planarPt_perp_add, perp_perp_add, hev,
    planarAvg]
  rw [mul_assoc, ← integral_mul_const, ← integral_const_mul]
  congr 1; funext A; ring

theorem continuous_planarAvg {ρ : ℝ × ℝ → ℝ} {f : (Fin d → ℝ) → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) (hf : Continuous f) : Continuous (planarAvg P ρ f) := by
  have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure (ℝ × ℝ)))
    (f := fun (v : Fin d → ℝ) (A : ℝ × ℝ) => ρ A * f (v + planarVec P A))
    ((hρ.comp continuous_snd).mul (hf.comp
      (continuous_fst.add ((continuous_planarVec P).comp continuous_snd)))) hρc.isCompact
  convert h using 1
  funext v
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun A hA => ?_).symm
  rw [image_eq_zero_of_notMem_tsupport hA, zero_mul]

end Swap

/-! ## Qiu's profile of a line configuration -/

section Profile

variable (P : PlanarFrame d) (ρ : ℝ × ℝ → ℝ) (f : (Fin d → ℝ) → ℝ)

theorem cρ_neg (A : ℝ × ℝ) : cρ (-A) = cρ A := (sqBump _ _ _ _).neg A

theorem integrable_cρ : Integrable cρ :=
  continuous_cρ.integrable_of_hasCompactSupport (sqBump _ _ _ _).hasCompactSupport

theorem integral_cρ_pos : 0 < ∫ A, cρ A := (sqBump _ _ _ _).integral_pos

/-- **The centre test of the equivalent Qiu profile**: the planar average of `ρ f` read on the
axis, cut off in the plane. -/
noncomputable def lineTest (z : Fin d → ℝ) : ℝ :=
  (∫ A, cρ A)⁻¹ * planarAvg P ρ f (P.perp z) * cφ (planarPt P z)

variable {ρ f}

theorem continuous_lineTest (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (hf : Continuous f) :
    Continuous (lineTest P ρ f) :=
  (continuous_const.mul ((continuous_planarAvg P hρ hρc hf).comp (continuous_perp P))).mul
    ((sqBump _ _ _ _).continuous.comp (continuous_planarPt P))

theorem lineTest_plane (z : Fin d → ℝ) (h1 : |P.L z| < 1) (h2 : |P.Y z| < 1) :
    lineTest P ρ f z = lineTest P ρ f (P.perp z) := by
  have e : cφ (planarPt P z) = 1 := cφ_eq_one h1.le h2.le
  have e' : cφ (planarPt P (P.perp z)) = 1 := by
    simp only [planarPt, P.L_perp, P.Y_perp]
    exact cφ_eq_one (by simp) (by simp)
  rw [lineTest, lineTest, perp_perp, e, e']

theorem exists_lineTest_supp (hρs : ∀ p, ρ p ≠ 0 → |p.1| < 1 ∧ |p.2| < 1)
    (hfc : HasCompactSupport f) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ z, lineTest P ρ f z ≠ 0 → ‖z‖ ≤ A := by
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.exists_norm_le
  refine ⟨⌈|R| + 3 * (‖P.e‖ + ‖P.u‖)⌉₊ + 1, by omega, fun z hz => ?_⟩
  have h1 : planarAvg P ρ f (P.perp z) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
  obtain ⟨a1, a2⟩ := cφ_supp (right_ne_zero_of_mul hz)
  obtain ⟨A, hA⟩ : ∃ A, ρ A * f (P.perp z + planarVec P A) ≠ 0 := by
    by_contra h
    push Not at h
    exact h1 (by simp [planarAvg, h])
  obtain ⟨b1, b2⟩ := hρs A (left_ne_zero_of_mul hA)
  have h3 := hR _ (subset_tsupport _ (right_ne_zero_of_mul hA))
  have h4 := norm_planarVec_le P b1.le b2.le
  have h5 := norm_planarVec_le P (A := planarPt P z) a1.le a2.le
  have h6 : ‖P.perp z‖ ≤ |R| + 1 * (‖P.e‖ + ‖P.u‖) := by
    have := norm_sub_le (P.perp z + planarVec P A) (planarVec P A)
    rw [add_sub_cancel_right] at this
    linarith [le_abs_self R]
  have h7 : ‖z‖ ≤ ‖P.perp z‖ + ‖planarVec P (planarPt P z)‖ := by
    conv_lhs => rw [← perp_add_planarVec P z]
    exact norm_add_le _ _
  have h8 := Nat.le_ceil (|R| + 3 * (‖P.e‖ + ‖P.u‖))
  push_cast
  linarith

theorem exists_lineTest_bound (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hρs : ∀ p, ρ p ≠ 0 → |p.1| < 1 ∧ |p.2| < 1) (hf : Continuous f)
    (hfc : HasCompactSupport f) : ∃ B : ℝ, ∀ z, |lineTest P ρ f z| ≤ B := by
  obtain ⟨A, -, hA⟩ := exists_lineTest_supp P hρs hfc
  have : HasCompactSupport (lineTest P ρ f) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Fin d → ℝ) A) fun z hz => by
      by_contra h
      exact hz (by rw [Metric.mem_closedBall, dist_zero_right]; exact hA z h)
  exact this.exists_bound_of_continuous (continuous_lineTest P hρ hρc hf)

/-- **The Qiu profile of a line configuration** (its scale `1/4` is replaced by `qiuProfileAt`). -/
noncomputable def lineProfile (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hρs : ∀ p, ρ p ≠ 0 → |p.1| < 1 ∧ |p.2| < 1) (hf : Continuous f)
    (hfc : HasCompactSupport f) : QiuProfile d where
  h := 1 / 4
  Y := P.Y
  ρ := cρ
  f := lineTest P ρ f
  A := (exists_lineTest_supp P hρs hfc).choose
  Bρ := 1
  Bf := (exists_lineTest_bound P hρ hρc hρs hf hfc).choose
  h_pos := by norm_num
  h_le := le_rfl
  one_le := (exists_lineTest_supp P hρs hfc).choose_spec.1
  Y_cont := P.Y.continuous_of_finiteDimensional
  ρ_cont := continuous_cρ
  f_cont := continuous_lineTest P hρ hρc hf
  ρ_bdd := abs_cρ_le
  f_bdd := (exists_lineTest_bound P hρ hρc hρs hf hfc).choose_spec
  ρ_supp p hp := by obtain ⟨h1, _⟩ := cρ_supp hp; linarith
  f_supp z hz k := by
    have h1 := norm_le_pi_norm z k
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((exists_lineTest_supp P hρs hfc).choose_spec.2 z hz)

/-- **The line value with Qiu's profile**: replacing `(ρ, f)` by `(cρ, lineTest)` does not change
the integral against any kernel of the axis part. -/
theorem integral_lineTest {K : (Fin d → ℝ) → ℝ}
    (hg : Integrable fun w => ρ (planarPt P w) * f w * K (P.perp w)) :
    ∫ w, ρ (planarPt P w) * f w * K (P.perp w) =
      ∫ w, cρ (planarPt P w) * lineTest P ρ f w * K (P.perp w) := by
  have h := integral_planar_swap P hg integrable_cρ cρ_neg
  have hI := integral_cρ_pos.ne'
  rw [← mul_right_inj' hI, h, ← integral_const_mul]
  congr 1; funext w
  by_cases h0 : cρ (planarPt P w) = 0
  · rw [h0]; ring
  · obtain ⟨h1, h2⟩ := cρ_supp h0
    have e : cφ (planarPt P w) = 1 := cφ_eq_one (by linarith) (by linarith)
    rw [lineTest, e]
    field_simp

end Profile

end StatMech.Ising.Scaling.Law.SepBlock
