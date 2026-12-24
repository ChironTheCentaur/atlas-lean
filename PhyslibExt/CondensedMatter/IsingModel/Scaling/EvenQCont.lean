/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.EvenQBound
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepDensity

/-!
# Continuity of `Q_r` in the Distance `r` of the Two Centres

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:two`. The integral of eq. `(qg)` over `r` and its dyadic pieces use that
`r ↦ Q_r(θ)` is continuous. `EvenQBound.sep_twoPoint` keeps the configuration read by `Q_r`
separated, uniformly in `r ≥ 0`, on the support of the tests, and a separated density is continuous
on separated configurations (`IsSepDensity`), so the integrand is jointly continuous in `(r, x)`
and supported in a fixed compact set for `r` in a bounded interval.

* `continuousOn_evenQr`: `r ↦ Q_r(θ)` is continuous on `r ≥ 0`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.AngularInduction

open MeasureTheory Set Function Filter Topology
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law.SepBlock
open StatMech.Ising.Scaling.SepDensity

variable {d : ℕ}

theorem isOpen_sepSet (k : ℕ) : IsOpen (sepSet d k) := by
  have e : sepSet d k = ⋂ a : Fin k, ⋂ b : Fin k, {x | a ≠ b → x a ≠ x b} := by
    ext x; simp only [sepSet, Pairwise, mem_ofPred_eq, mem_iInter]
  rw [e]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
  by_cases h : a = b
  · simp [h]
  · simpa [h] using isOpen_ne_fun (continuous_apply a) (continuous_apply b)

theorem continuous_twoPoint (P : PlanarFrame d) (hP : Continuous P.perp) {m : ℕ} :
    Continuous fun p : (Fin d → ℝ) × (Fin (m + (2 + m)) → Fin d → ℝ) => twoPoint P p.2 p.1 := by
  unfold twoPoint
  exact (continuous_snd.update _ (hP.comp ((continuous_apply _).comp continuous_snd))).update _
    ((hP.comp ((continuous_apply _).comp continuous_snd)).add continuous_fst)

/-- The test product of `evenQr` is jointly continuous in the displacement and the variables. -/
theorem continuous_twoTests {i j : Fin d} (hij : i ≠ j) {m : ℕ} (c : TwoConfig d m i j) (θ : ℝ)
    (l : Fin (m + (2 + m))) :
    Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) => twoTests (coordFrame hij)
      (rotTests i j c.gm.g θ) (rotTests i j c.gp.g θ) c.ρ c.fm c.fp p.1 l p.2 := by
  have hLY : Continuous fun z : Fin d → ℝ => ((coordFrame hij).L z, (coordFrame hij).Y z) :=
    ((coordFrame hij).L.continuous_of_finiteDimensional).prodMk
      ((coordFrame hij).Y.continuous_of_finiteDimensional)
  rcases slot_cases l with ⟨l, rfl⟩ | rfl | rfl | ⟨l, rfl⟩
  · simp only [twoTests_castAdd]
    exact (c.gm.cont l).comp ((continuous_planeRot' (-θ)).comp continuous_snd)
  · simp only [twoTests_c₁]
    exact ((c.ρ_cont.comp hLY).mul c.fm_cont).comp continuous_snd
  · simp only [twoTests_c₂]
    exact ((c.ρ_cont.comp hLY).mul c.fp_cont).comp continuous_snd
  · simp only [twoTests_natAdd]
    exact (c.gp.cont l).comp ((continuous_planeRot' (-θ)).comp (continuous_snd.sub continuous_fst))

/-- For displacements in a compact set, each test lives in one compact set. -/
theorem exists_compact_twoTests {i j : Fin d} (hij : i ≠ j) {m : ℕ} (c : TwoConfig d m i j)
    (θ : ℝ) {W : Set (Fin d → ℝ)} (hW : IsCompact W) (l : Fin (m + (2 + m))) :
    ∃ K : Set (Fin d → ℝ), IsCompact K ∧ ∀ w ∈ W, ∀ z, z ∉ K → twoTests (coordFrame hij)
      (rotTests i j c.gm.g θ) (rotTests i j c.gp.g θ) c.ρ c.fm c.fp w l z = 0 := by
  rcases slot_cases l with ⟨l, rfl⟩ | rfl | rfl | ⟨l, rfl⟩
  · refine ⟨_, (hasCompactSupport_comp_rot hij (c.gm.cpt l) (-θ)).isCompact, fun w _ z hz => ?_⟩
    rw [twoTests_castAdd]
    exact image_eq_zero_of_notMem_tsupport hz
  · refine ⟨_, c.fm_cpt.isCompact, fun w _ z hz => ?_⟩
    simp [twoTests_c₁, image_eq_zero_of_notMem_tsupport hz]
  · refine ⟨_, c.fp_cpt.isCompact, fun w _ z hz => ?_⟩
    simp [twoTests_c₂, image_eq_zero_of_notMem_tsupport hz]
  · refine ⟨_, ((hasCompactSupport_comp_rot hij (c.gp.cpt l) (-θ)).isCompact.prod hW).image
      (continuous_fst.add continuous_snd), fun w hw z hz => ?_⟩
    rw [twoTests_natAdd]
    by_contra h
    exact hz ⟨(z - w, w), ⟨subset_tsupport (fun y => c.gp.g l (planeRot i j (-θ) y)) h, hw⟩,
      sub_add_cancel z w⟩

/-- **`r ↦ Q_r(θ)` is continuous on `r ≥ 0`** for a density continuous on separated configurations
and centre tests that stay disjoint after the axis projection (Qiu: "disjoint compact supports in
the third coordinate"). -/
theorem continuousOn_evenQr {i j : Fin d} (hij : i ≠ j) {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ}
    {m : ℕ} (hS : ContinuousOn (S (m + (2 + m))) (sepSet d (m + (2 + m)))) (c : TwoConfig d m i j)
    (hperp : Disjoint ((coordFrame hij).perp '' tsupport c.fm)
      ((coordFrame hij).perp '' tsupport c.fp)) (θ : ℝ) :
    ContinuousOn (fun r => evenQr hij S m c r θ) (Ici 0) := by
  classical
  obtain ⟨δ, hδ, hsep⟩ := twoConfig_sep hij c hperp
  set P := coordFrame hij
  set e := planeRot i j θ P.e
  set t : (Fin d → ℝ) → Fin (m + (2 + m)) → (Fin d → ℝ) → ℝ := fun w =>
    twoTests P (rotTests i j c.gm.g θ) (rotTests i j c.gp.g θ) c.ρ c.fm c.fp w with ht
  set f : ℝ → (Fin (m + (2 + m)) → Fin d → ℝ) → ℝ := fun r x =>
    S (m + (2 + m)) (twoPoint P x (r • e)) * ∏ l, t (r • e) l (x l) with hf
  have hre : Continuous fun r : ℝ => r • e := continuous_id.smul continuous_const
  have hpt : Continuous fun p : ℝ × (Fin (m + (2 + m)) → Fin d → ℝ) =>
      twoPoint P p.2 (p.1 • e) :=
    (continuous_twoPoint P (continuous_perp hij)).comp
      ((hre.comp continuous_fst).prodMk continuous_snd)
  have hprod : Continuous fun p : ℝ × (Fin (m + (2 + m)) → Fin d → ℝ) =>
      ∏ l, t (p.1 • e) l (p.2 l) := continuous_finsetProd _ fun l _ =>
    (continuous_twoTests hij c θ l).comp
      ((hre.comp continuous_fst).prodMk ((continuous_apply l).comp continuous_snd))
  -- joint continuity on `r ≥ 0`
  have hjoint : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ) := by
    rintro ⟨r₀, x₀⟩ ⟨hr₀, -⟩
    set A : Set (ℝ × (Fin (m + (2 + m)) → Fin d → ℝ)) :=
      {p | 0 ≤ p.1 ∧ ∏ l, t (p.1 • e) l (p.2 l) ≠ 0} with hA
    by_cases hcl : (r₀, x₀) ∈ closure A
    · -- the closure of the support stays separated
      have hsub : closure A ⊆ {p | ∀ a b, a ≠ b → δ / 2 ≤
          dist (twoPoint P p.2 (p.1 • e) a) (twoPoint P p.2 (p.1 • e) b)} := by
        refine closure_minimal (fun p hp => sep_twoPoint hij c θ hsep hp.1 p.2 hp.2) ?_
        simp only [ofPred_forall]
        refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
        exact isClosed_le continuous_const
          (((continuous_apply a).comp hpt).dist ((continuous_apply b).comp hpt))
      have hmem : twoPoint P x₀ (r₀ • e) ∈ sepSet d (m + (2 + m)) := fun a b hab h => by
        have := hsub hcl a b hab
        rw [h, dist_self] at this
        linarith
      have h1 := (hS.continuousAt ((isOpen_sepSet _).mem_nhds hmem))
      exact ((ContinuousAt.comp (x := (r₀, x₀)) (f := fun p : ℝ × _ => twoPoint P p.2 (p.1 • e))
        h1 hpt.continuousAt).mul hprod.continuousAt).continuousWithinAt
    · -- off the closure the integrand vanishes near the point
      have hz : ∀ p : ℝ × (Fin (m + (2 + m)) → Fin d → ℝ), 0 ≤ p.1 → p ∉ A →
          uncurry f p = 0 := fun p hp hpA => by
        have : ∏ l, t (p.1 • e) l (p.2 l) = 0 := by_contra fun h => hpA ⟨hp, h⟩
        simp only [uncurry, hf, this, mul_zero]
      have hev : uncurry f =ᶠ[𝓝[Ici 0 ×ˢ univ] (r₀, x₀)] fun _ => 0 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          (isClosed_closure.isOpen_compl.mem_nhds hcl), self_mem_nhdsWithin] with p hp hp0
        exact hz p hp0.1 fun h => hp (subset_closure h)
      exact continuousWithinAt_const.congr_of_eventuallyEq hev
        (hz _ hr₀ fun h => hcl (subset_closure h))
  -- a fixed compact support on `[0, M]`
  have hM : ∀ M : ℝ, ContinuousOn (fun r => evenQr hij S m c r θ) (Icc 0 M) := by
    intro M
    choose K hK hK0 using exists_compact_twoTests hij c θ
      ((isCompact_Icc (a := (0 : ℝ)) (b := M)).image hre)
    refine continuousOn_integral_of_compact_support (k := Set.pi univ K) (f := f)
      (isCompact_univ_pi hK) (hjoint.mono (prod_mono Icc_subset_Ici_self le_rfl)) ?_
    intro r x hr hx
    obtain ⟨l, hl⟩ : ∃ l, x l ∉ K l := by simpa [Set.mem_pi] using hx
    simp only [hf]
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (hK0 l _ (mem_image_of_mem _ hr) _ hl), mul_zero]
  intro r hr
  have h := hM (r + 1) r ⟨hr, by linarith⟩
  refine h.mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith)))

end StatMech.Ising.Scaling.AngularInduction
