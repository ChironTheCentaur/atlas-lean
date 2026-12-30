/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSmearedProd

/-!
# The Concrete Offset-Coefficient Representation of the Outer Coefficients

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`: `A_p` is the offset Fourier coefficient, taken in `L⁴`, of the product of
smeared fields of the shifted outer tests. This file builds that object on the limit law and
proves it is an `OffsetCoeffRep` (the interface of `LawMonoApprox` consumed by the separated
block identity):

* `eLpNorm_smeared_sub_le`: the smeared field is **Lipschitz in the sup norm on its cube**,
  `‖X(g) - X(g')‖_p ≤ K A p · sup_{[-A,A]^d} |g - g'|`;
* `allLpConv_smeared_of_unif`: uniformly convergent tests give smeared fields converging in every
  `Lᵖ`;
* `continuous_smearedProdL4`: for tests depending on an offset `A`, continuously in the sup norm,
  `A ↦ ∏ X(G A i)` is continuous into `L⁴`;
* `offsetCoeffRep_smearedProd`: **the concrete representation**: with
  `u A = ∏ X(G A i)` and `a p = coeffE χ u p`, the data `OffsetCoeffRep T hd χ a G R`, with the
  uniform bound `Mb = M + 1` from a sup bound `M` of all the tests;
* `IsOffsetTranslate.supCont`: translates of a fixed continuous compactly supported test depend
  on the offset continuously in the sup norm (so `offsetCoeffRep_smearedProd` applies to the
  shifted outer tests of `IsOffsetTranslate`).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.LawL4

open Filter Topology MeasureTheory Set
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing
open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open scoped ENNReal

variable {d : ℕ} {T : TestFamily d} {hd : 2 < d} {Rs : SiteReflection d} {ρ : RealReflection Rs}

/-! ## Lipschitz bound -/

/-- **The smeared field is Lipschitz in the sup norm on its cube.** -/
theorem eLpNorm_smeared_sub_le [MomentScales d] (hT : IsSuppDense T ρ) {A : ℕ} (hA : 1 ≤ A)
    {g g' : (Fin d → ℝ) → ℝ} (hg : Continuous g) (hs : ∀ z, g z ≠ 0 → 0 ≤ ρ.L z)
    (hsupp : SupportedIn (A : ℝ) g) (hg' : Continuous g') (hs' : ∀ z, g' z ≠ 0 → 0 ≤ ρ.L z)
    (hsupp' : SupportedIn (A : ℝ) g') {δ : ℝ} (hδ : 0 ≤ δ)
    (hgg : ∀ z ∈ Law.cube d A, |g z - g' z| ≤ δ) {p : ℕ} (hp : 1 ≤ p) :
    eLpNorm (fun x => smeared hT hA hg hs hsupp x - smeared hT hA hg' hs' hsupp' x) p
      (isingLaw T hd : Measure (ℕ → ℝ)) ≤ ENNReal.ofReal (momK d A p * δ) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hK := momK_nonneg d A p
  refine le_of_forall_pos_le_add fun η hη => ?_
  -- an approximant of `g` within `ε` with `2 K ε ≤ η`
  obtain ⟨ε, hε, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal (momK d A p * ε) +
      ENNReal.ofReal (momK d A p * ε) ≤ η := by
    rcases eq_or_ne η ∞ with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · have hη0 := ENNReal.toReal_pos hη.ne' h
      refine ⟨η.toReal / (2 * (momK d A p + 1)), by positivity, ?_⟩
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (ENNReal.ofReal_le_iff_le_toReal h).2 ?_
      have h1 : momK d A p * (η.toReal / (2 * (momK d A p + 1))) ≤ η.toReal / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
  set j := fieldIdx hT hA hg hs hsupp
  obtain ⟨n, hn⟩ : ∃ n, (1 / 2 : ℝ) ^ n ≤ ε := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, hn.le⟩
  have hj := fieldIdx_spec hT hA hg hs hsupp n
  have h1 := eLpNorm_sub_smeared_le (hd := hd) hT hA hg hs hsupp hj.1 hε.le
    (fun z hz => (hj.2.2 z hz).trans hn) hp
  have h2 := eLpNorm_sub_smeared_le (hd := hd) hT hA hg' hs' hsupp' hj.1 (by positivity : 0 ≤ ε + δ)
    (fun z hz => by
      have := abs_sub_le (T.f (j n) z) (g z) (g' z)
      linarith [hj.2.2 z hz, hgg z hz]) hp
  have hsplit : (fun x => smeared hT hA hg hs hsupp x - smeared hT hA hg' hs' hsupp' x) =
      (fun x => x (j n) - smeared hT hA hg' hs' hsupp' x) -
        fun x => x (j n) - smeared hT hA hg hs hsupp x := by
    funext x; simp
  rw [hsplit]
  calc eLpNorm ((fun x => x (j n) - smeared hT hA hg' hs' hsupp' x) -
        fun x => x (j n) - smeared hT hA hg hs hsupp x) p (isingLaw T hd : Measure (ℕ → ℝ))
      ≤ eLpNorm (fun x => x (j n) - smeared hT hA hg' hs' hsupp' x) p
          (isingLaw T hd : Measure (ℕ → ℝ)) +
        eLpNorm (fun x => x (j n) - smeared hT hA hg hs hsupp x) p
          (isingLaw T hd : Measure (ℕ → ℝ)) :=
        eLpNorm_sub_le hp1
    _ ≤ ENNReal.ofReal (momK d A p * (ε + δ)) + ENNReal.ofReal (momK d A p * ε) :=
        add_le_add h2 h1
    _ = ENNReal.ofReal (momK d A p * δ) + (ENNReal.ofReal (momK d A p * ε) +
          ENNReal.ofReal (momK d A p * ε)) := by
        rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]; ring
    _ ≤ ENNReal.ofReal (momK d A p * δ) + η := add_le_add le_rfl hεη

/-- **Uniformly convergent tests give smeared fields converging in every `Lᵖ`.** -/
theorem allLpConv_smeared_of_unif [MomentScales d] (hT : IsSuppDense T ρ) {A : ℕ} (hA : 1 ≤ A)
    {G : ℕ → (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → ℝ} (hG : ∀ n, Continuous (G n))
    (hGs : ∀ n z, G n z ≠ 0 → 0 ≤ ρ.L z) (hGsupp : ∀ n, SupportedIn (A : ℝ) (G n))
    (hg : Continuous g) (hs : ∀ z, g z ≠ 0 → 0 ≤ ρ.L z) (hsupp : SupportedIn (A : ℝ) g)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ Law.cube d A, |G n z - g z| ≤ ε) :
    AllLpConv (isingLaw T hd : Measure (ℕ → ℝ))
      (fun n => smeared hT hA (hG n) (hGs n) (hGsupp n))
      (smeared hT hA hg hs hsupp) := by
  intro q hq
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hK := momK_nonneg d A q
  obtain ⟨δ, hδ, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal (momK d A q * δ) ≤ η := by
    rcases eq_or_ne η ∞ with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · refine ⟨η.toReal / (momK d A q + 1), by
        have := ENNReal.toReal_pos hη.ne' h; positivity, ?_⟩
      refine (ENNReal.ofReal_le_iff_le_toReal h).2 ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have := ENNReal.toReal_nonneg (a := η)
      nlinarith
  filter_upwards [hunif δ hδ] with n hn
  exact (eLpNorm_smeared_sub_le hT hA (hG n) (hGs n) (hGsupp n) hg hs hsupp hδ.le hn hq).trans hδη

/-! ## Continuity in the offset and the representation -/

/-- Offset tests depending on `A` continuously in the sup norm on the cube `[-R, R]^d`. -/
def SupCont {k : ℕ} (G : ℝ × ℝ → Fin k → (Fin d → ℝ) → ℝ) (R : Fin k → ℕ) : Prop :=
  ∀ A i, ∀ ε > 0, ∀ᶠ A' in 𝓝 A, ∀ z ∈ Law.cube d (R i), |G A' i z - G A i z| ≤ ε

/-- **Continuity of the product of smeared fields in the offset**, into `L⁴`. -/
theorem continuous_smearedProdL4 [MomentScales d] (hT : IsSuppDense T ρ) {k : ℕ} {R : Fin k → ℕ}
    (hR : ∀ i, 1 ≤ R i) {G : ℝ × ℝ → Fin k → (Fin d → ℝ) → ℝ} (hG : ∀ A i, Continuous (G A i))
    (hs : ∀ A i z, G A i z ≠ 0 → 0 ≤ ρ.L z) (hsupp : ∀ A i, SupportedIn (R i : ℝ) (G A i))
    (hc : SupCont G R) :
    Continuous fun A => smearedProdL4 (hd := hd) hT hR (hG A) (hs A) (hsupp A) := by
  refine continuous_iff_seqContinuous.2 fun {An A} hAn => ?_
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (p := 4) _
    (fun n => (allLp_smearedProd hT hR (hG (An n)) (hs (An n)) (hsupp (An n)) 4).ofReal (K := ℂ)) _
    ((allLp_smearedProd hT hR (hG A) (hs A) (hsupp A) 4).ofReal (K := ℂ))).2 ?_
  have hconv := allLpConv_prod (μ := (isingLaw T hd : Measure (ℕ → ℝ)))
    (F := fun n i => smeared hT (hR i) (hG (An n) i) (hs (An n) i) (hsupp (An n) i))
    (f := fun i => smeared hT (hR i) (hG A i) (hs A i) (hsupp A i))
    (fun i => allLp_smeared hT (hR i) (hG A i) (hs A i) (hsupp A i))
    (fun n i => allLp_smeared hT (hR i) (hG (An n) i) (hs (An n) i)
      (hsupp (An n) i))
    (fun i => allLpConv_smeared_of_unif hT (hR i) (fun n => hG (An n) i) (fun n => hs (An n) i)
      (fun n => hsupp (An n) i) (hG A i) (hs A i) (hsupp A i)
      fun ε hε => hAn.eventually (hc A i ε hε))
    4 (by norm_num)
  refine hconv.congr fun n => ?_
  refine eLpNorm_congr_norm_ae
    (((allLp_smearedProd hT hR (hG (An n)) (hs (An n)) (hsupp (An n))).aestronglyMeasurable).sub
      (allLp_smearedProd hT hR (hG A) (hs A) (hsupp A)).aestronglyMeasurable)
    ((((allLp_smearedProd hT hR (hG (An n)) (hs (An n)) (hsupp (An n))) 4).ofReal
      (K := ℂ)).aestronglyMeasurable.sub
      (((allLp_smearedProd hT hR (hG A) (hs A) (hsupp A)) 4).ofReal (K := ℂ)).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply, smearedProd]
  erw [← Complex.ofReal_sub, Complex.norm_real]
  simp

/-- **The concrete offset-coefficient representation**: `u A = ∏ X(G A i)` in `L⁴` and
`a p = coeffE χ u p` form an `OffsetCoeffRep` with the uniform bound `M + 1`. -/
theorem offsetCoeffRep_smearedProd [MomentScales d] (hT : IsSuppDense T ρ) {k : ℕ}
    {R : Fin k → ℕ} (hR : ∀ i, 1 ≤ R i) {G : ℝ × ℝ → Fin k → (Fin d → ℝ) → ℝ}
    (hG : ∀ A i, Continuous (G A i)) (hs : ∀ A i z, G A i z ≠ 0 → 0 ≤ ρ.L z)
    (hsupp : ∀ A i, SupportedIn (R i : ℝ) (G A i)) {M : ℝ} (hM : ∀ A i z, |G A i z| ≤ M)
    (hc : SupCont G R) {χ : ℝ × ℝ → ℝ} (hχ : Continuous χ) :
    Nonempty (OffsetCoeffRep T hd χ
      (coeffE χ fun A => smearedProdL4 (hd := hd) hT hR (hG A) (hs A) (hsupp A)) G R) := by
  choose ap hap using fun A => exists_monoApprox_smearedProd (hd := hd) hT hR (hG A) (hs A)
    (hsupp A) (hM A)
  exact ⟨{
    u := fun A => smearedProdL4 hT hR (hG A) (hs A) (hsupp A)
    cont := (Complex.continuous_ofReal.comp hχ).smul (continuous_smearedProdL4 hT hR hG hs hsupp hc)
    coeff := fun _ => rfl
    approx := fun A _ => ap A
    Gcont := hG
    Mb := M + 1
    approx_Mb := fun A _ => (hap A).le }⟩

/-- **Translates of fixed continuous compactly supported tests are `SupCont`**: the shifted outer
tests of `IsOffsetTranslate` depend on the offset continuously in the sup norm (on all of `ℝ^d`,
hence on every cube). -/
theorem IsOffsetTranslate.supCont {k : ℕ} {G : ℝ × ℝ → Fin k → (Fin d → ℝ) → ℝ}
    {G0 : Fin k → (Fin d → ℝ) → ℝ} {h s : ℝ} {e u : Fin d → ℝ}
    (hGt : IsOffsetTranslate G G0 h s e u) (hG0 : ∀ i, Continuous (G0 i))
    (hG0c : ∀ i, HasCompactSupport (G0 i)) (R : Fin k → ℕ) : SupCont G R := by
  intro A i ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuous_iff.1
    ((hG0c i).uniformContinuous_of_continuous (hG0 i)) ε hε
  set φ : ℝ × ℝ → Fin d → ℝ := fun A => h • ((2 + s * A.1) • e) - h • (A.2 • u)
  have hφ : Continuous φ := by fun_prop
  filter_upwards [Metric.tendsto_nhds.1 (hφ.tendsto A) δ hδ] with A' hA' z _
  rw [hGt A' i z, hGt A i z]
  have hd : dist (z + h • ((2 + s * A'.1) • e) - h • (A'.2 • u))
      (z + h • ((2 + s * A.1) • e) - h • (A.2 • u)) < δ := by
    have : dist (z + φ A') (z + φ A) < δ := by rwa [dist_add_left]
    simpa only [φ, add_sub_assoc] using this
  have := hδε hd
  rw [Real.dist_eq] at this
  exact this.le

end StatMech.Ising.Scaling.LawL4
