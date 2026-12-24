/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepDensity

/-!
# The Centre Split of a Separated Moment

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`: the moment of a separated configuration is integrated first over the outer
labels, leaving a kernel in the position of the middle labels.

Rung SD3 (centre split half) of the separated-block identity (`SepBlockIdentity`, `LawQiuBlocks`).
The middle group is general (any number `k₂` of middle labels), so the same split serves the
one-insertion block identity (`k₂ = 1`) and the two-insertion identity of eq.(two)
(`TwoSepIdentity`, #1192).

* `sepBox d k δ R`: the configurations in the cube of radius `R` whose points are `δ` apart;
  `isCompact_sepBox`, `sepBox_subset_sepSet`: **a compact subset of the separated set**;
* `mem_sepBox_of_prod_ne`: the support of a product of `δ`-separated tests in the cube `R` lies in
  `sepBox`; `integrable_sep`: hence `S · ∏ t` is integrable for any `S` continuous on `sepSet`;
  `exists_bound_sepBox`: and `S` is bounded there;
* `appendME`, `measurePreserving_appendME`: `Fin.append` as a measure-preserving equivalence;
* `centreME`, `measurePreserving_centreME`: `(z, (y', y'')) ↦ y' ++ z ++ y''`;
* `integral_centre_split`: **the centre split**,
  `∫ x, Φ x = ∫ z, ∫ y, Φ (y.1 ++ z ++ y.2)` for integrable `Φ`;
* `sepKernel`, `integral_sep_centre`: for a separated density `S` and tests `Gm ++ Gb ++ Gp`,
  `∫ S ∏ (Gm ++ Gb ++ Gp) = ∫ z, (∏ Gb (z)) · K(z)`, with
  `K(z) = ∫ y, S (y.1 ++ z ++ y.2) ∏ Gm (y.1) ∏ Gp (y.2)`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.SepBlock

open MeasureTheory Filter Topology Metric Set
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.SepDensity

variable {d : ℕ}

/-! ## A compact piece of the separated set -/

/-- The configurations in the cube of radius `R` whose points are `δ` apart (sup distance). -/
def sepBox (d k : ℕ) (δ R : ℝ) : Set (Fin k → Fin d → ℝ) :=
  {x | (∀ i, ‖x i‖ ≤ R) ∧ ∀ i j, i ≠ j → δ ≤ dist (x i) (x j)}

theorem isClosed_sepBox (k : ℕ) (δ R : ℝ) : IsClosed (sepBox d k δ R) := by
  have : sepBox d k δ R = (⋂ i, {x : Fin k → Fin d → ℝ | ‖x i‖ ≤ R}) ∩
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {x : Fin k → Fin d → ℝ | δ ≤ dist (x i) (x j)} := by
    ext x; simp [sepBox]
  rw [this]
  refine (isClosed_iInter fun i => isClosed_le (continuous_apply i).norm continuous_const).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j)))

theorem isCompact_sepBox (k : ℕ) (δ R : ℝ) : IsCompact (sepBox d k δ R) := by
  refine (isCompact_univ_pi fun _ => isCompact_closedBall (0 : Fin d → ℝ) R).of_isClosed_subset
    (isClosed_sepBox k δ R) fun x hx i _ => ?_
  rw [mem_closedBall, dist_zero_right]; exact hx.1 i

theorem sepBox_subset_sepSet {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    sepBox d k δ R ⊆ sepSet d k := by
  intro x hx i j hij h
  have := hx.2 i j hij
  rw [h, dist_self] at this
  linarith

/-- The support of a product of `δ`-separated tests in the cube `R` lies in `sepBox d k δ R`. -/
theorem mem_sepBox_of_prod_ne {k : ℕ} {δ R : ℝ} (hR : 0 ≤ R)
    {t : Fin k → (Fin d → ℝ) → ℝ} (ht : SepProdTest δ t) (hs : ∀ i, SupportedIn R (t i))
    {x : Fin k → Fin d → ℝ} (hx : ∏ i, t i (x i) ≠ 0) : x ∈ sepBox d k δ R := by
  have hne : ∀ i, t i (x i) ≠ 0 := fun i => (Finset.prod_ne_zero_iff.1 hx) i (Finset.mem_univ i)
  refine ⟨fun i => ?_, fun i j hij => ht.2 i j hij _ _ (hne i) (hne j)⟩
  refine (pi_norm_le_iff_of_nonneg hR).2 fun c => ?_
  rw [Real.norm_eq_abs]; exact hs i _ (hne i) c

theorem continuous_prod_tests {k : ℕ} {t : Fin k → (Fin d → ℝ) → ℝ} (ht : ∀ i, Continuous (t i)) :
    Continuous fun x : Fin k → Fin d → ℝ => ∏ i, t i (x i) :=
  continuous_finsetProd _ fun i _ => (ht i).comp (continuous_apply i)

theorem tsupport_prod_subset_sepBox {k : ℕ} {δ R : ℝ} (hR : 0 ≤ R)
    {t : Fin k → (Fin d → ℝ) → ℝ} (ht : SepProdTest δ t) (hs : ∀ i, SupportedIn R (t i))
    (g : (Fin k → Fin d → ℝ) → ℝ) :
    tsupport (fun x => g x * ∏ i, t i (x i)) ⊆ sepBox d k δ R :=
  closure_minimal (fun _ hx => mem_sepBox_of_prod_ne hR ht hs (right_ne_zero_of_mul hx))
    (isClosed_sepBox k δ R)

/-- **`S · ∏ t` is integrable** for `S` continuous on the separated set and `δ`-separated tests
in a cube. -/
theorem integrable_sep {k : ℕ} {S : (Fin k → Fin d → ℝ) → ℝ} (hS : ContinuousOn S (sepSet d k))
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) {t : Fin k → (Fin d → ℝ) → ℝ} (ht : SepProdTest δ t)
    (hs : ∀ i, SupportedIn R (t i)) : Integrable fun x => S x * ∏ i, t i (x i) :=
  integrable_of_tsupport sepSet_isOpen (hS.mul (continuous_prod_tests ht.1).continuousOn)
    (isCompact_sepBox k δ R) (sepBox_subset_sepSet hδ R) (tsupport_prod_subset_sepBox hR ht hs S)

/-- `S` is bounded on `sepBox`. -/
theorem exists_bound_sepBox {k : ℕ} {S : (Fin k → Fin d → ℝ) → ℝ}
    (hS : ContinuousOn S (sepSet d k)) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ M, ∀ x ∈ sepBox d k δ R, ‖S x‖ ≤ M :=
  (isCompact_sepBox k δ R).exists_bound_of_continuousOn (hS.mono (sepBox_subset_sepSet hδ R))

/-! ## `Fin.append` as a measure-preserving equivalence -/

variable {E : Type*} [MeasureSpace E] [SigmaFinite (volume : Measure E)]

/-- `Fin.append` as a measurable equivalence `(Fin m → E) × (Fin n → E) ≃ᵐ (Fin (m + n) → E)`. -/
noncomputable def appendME (m n : ℕ) (E : Type*) [MeasurableSpace E] :
    (Fin m → E) × (Fin n → E) ≃ᵐ (Fin (m + n) → E) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => E)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => E) finSumFinEquiv)

theorem appendME_apply {m n : ℕ} {E : Type*} [MeasurableSpace E] (y : (Fin m → E) × (Fin n → E)) :
    appendME m n E y = Fin.append y.1 y.2 := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, appendME, MeasurableEquiv.trans_apply,
      ← finSumFinEquiv_apply_left, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rfl
  · rw [Fin.append_right, appendME, MeasurableEquiv.trans_apply,
      ← finSumFinEquiv_apply_right, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rfl

theorem measurePreserving_appendME (m n : ℕ) :
    MeasurePreserving (appendME m n E) volume volume :=
  (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n => (volume : Measure E))).trans
    (measurePreserving_piCongrLeft (fun _ => (volume : Measure E)) finSumFinEquiv)

/-- `(z, (y', y'')) ↦ y' ++ (z ++ y'')`. -/
noncomputable def centreME (k₁ k₂ k₃ : ℕ) (E : Type*) [MeasurableSpace E] :
    (Fin k₂ → E) × ((Fin k₁ → E) × (Fin k₃ → E)) ≃ᵐ (Fin (k₁ + (k₂ + k₃)) → E) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _)).trans
      (MeasurableEquiv.prodAssoc.trans
        ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (appendME k₂ k₃ E)).trans
          (appendME k₁ (k₂ + k₃) E))))

theorem centreME_apply {k₁ k₂ k₃ : ℕ} {E : Type*} [MeasurableSpace E]
    (p : (Fin k₂ → E) × ((Fin k₁ → E) × (Fin k₃ → E))) :
    centreME k₁ k₂ k₃ E p = Fin.append p.2.1 (Fin.append p.1 p.2.2) := by
  change appendME k₁ (k₂ + k₃) E (p.2.1, appendME k₂ k₃ E (p.1, p.2.2)) = _
  rw [appendME_apply, appendME_apply]

theorem measurePreserving_centreME (k₁ k₂ k₃ : ℕ) :
    MeasurePreserving (centreME k₁ k₂ k₃ E) volume volume := by
  have h1 := (measurePreserving_prodAssoc (volume : Measure (Fin k₂ → E))
    (volume : Measure (Fin k₁ → E)) (volume : Measure (Fin k₃ → E))).symm
  have h2 : MeasurePreserving (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm
      (MeasurableEquiv.refl (Fin k₃ → E)))
      (((volume : Measure (Fin k₂ → E)).prod volume).prod volume)
      (((volume : Measure (Fin k₁ → E)).prod volume).prod volume) :=
    (Measure.measurePreserving_swap).prod (MeasurePreserving.id _)
  have h3 := measurePreserving_prodAssoc (volume : Measure (Fin k₁ → E))
    (volume : Measure (Fin k₂ → E)) (volume : Measure (Fin k₃ → E))
  have h4 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Fin k₁ → E))
      (appendME k₂ k₃ E)) ((volume : Measure (Fin k₁ → E)).prod
        ((volume : Measure (Fin k₂ → E)).prod volume))
      ((volume : Measure (Fin k₁ → E)).prod volume) :=
    (MeasurePreserving.id _).prod (measurePreserving_appendME k₂ k₃)
  exact h1.trans (h2.trans (h3.trans (h4.trans (measurePreserving_appendME k₁ (k₂ + k₃)))))

/-- **The centre split**: `∫ x, Φ x = ∫ z, ∫ y, Φ (y.1 ++ (z ++ y.2))`. -/
theorem integral_centre_split {k₁ k₂ k₃ : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {Φ : (Fin (k₁ + (k₂ + k₃)) → E) → G} (hΦ : Integrable Φ) :
    ∫ x, Φ x = ∫ z : Fin k₂ → E, ∫ y : (Fin k₁ → E) × (Fin k₃ → E),
      Φ (Fin.append y.1 (Fin.append z y.2)) := by
  have hmp := measurePreserving_centreME (E := E) k₁ k₂ k₃
  rw [← hmp.integral_comp' Φ]
  have hint : Integrable (fun p => Φ (centreME k₁ k₂ k₃ E p))
      ((volume : Measure (Fin k₂ → E)).prod volume) := hmp.integrable_comp_emb
    (centreME k₁ k₂ k₃ E).measurableEmbedding |>.2 hΦ
  change ∫ p, Φ (centreME k₁ k₂ k₃ E p) ∂((volume : Measure (Fin k₂ → E)).prod volume) = _
  rw [integral_prod _ hint]
  simp only [centreME_apply]

/-! ## The kernel of the outer labels -/

/-- **The outer kernel** at the middle configuration `z`:
`K(z) = ∫ y, S (y.1 ++ z ++ y.2) ∏ Gm (y.1) ∏ Gp (y.2)`. -/
noncomputable def sepKernel {k₁ k₂ k₃ : ℕ} (S : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ)
    (Gm : Fin k₁ → (Fin d → ℝ) → ℝ) (Gp : Fin k₃ → (Fin d → ℝ) → ℝ)
    (z : Fin k₂ → Fin d → ℝ) : ℝ :=
  ∫ y : (Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ),
    S (Fin.append y.1 (Fin.append z y.2)) * ((∏ i, Gm i (y.1 i)) * ∏ i, Gp i (y.2 i))

theorem prod_append3 {k₁ k₂ k₃ : ℕ} (Gm : Fin k₁ → (Fin d → ℝ) → ℝ)
    (Gb : Fin k₂ → (Fin d → ℝ) → ℝ) (Gp : Fin k₃ → (Fin d → ℝ) → ℝ)
    (y₁ : Fin k₁ → Fin d → ℝ) (z : Fin k₂ → Fin d → ℝ) (y₃ : Fin k₃ → Fin d → ℝ) :
    ∏ i, Fin.append Gm (Fin.append Gb Gp) i (Fin.append y₁ (Fin.append z y₃) i) =
      (∏ i, Gm i (y₁ i)) * ((∏ i, Gb i (z i)) * ∏ i, Gp i (y₃ i)) := by
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- **The separated moment through the centre split**: for an integrable `S · ∏ tests`,
`∫ S ∏ (Gm ++ Gb ++ Gp) = ∫ z, (∏ Gb (z)) · K(z)`. -/
theorem integral_sep_centre {k₁ k₂ k₃ : ℕ} {S : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ}
    {Gm : Fin k₁ → (Fin d → ℝ) → ℝ} {Gb : Fin k₂ → (Fin d → ℝ) → ℝ}
    {Gp : Fin k₃ → (Fin d → ℝ) → ℝ}
    (hint : Integrable fun x => S x * ∏ i, Fin.append Gm (Fin.append Gb Gp) i (x i)) :
    ∫ x, S x * ∏ i, Fin.append Gm (Fin.append Gb Gp) i (x i) =
      ∫ z, (∏ i, Gb i (z i)) * sepKernel S Gm Gp z := by
  rw [integral_centre_split hint]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [sepKernel, prod_append3]
  rw [← integral_const_mul]
  congr 1; funext y; ring

end StatMech.Ising.Scaling.Law.SepBlock
