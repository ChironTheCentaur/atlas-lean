/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TransferSlice
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SmearedCorrelation

/-!
# The holomorphic slice of a smeared correlation across one cut (Qiu, `sec:raw`, piece 3e-3c)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:raw`: for a cut with normal step `β` (axial, `axialStepCrit`, or face diagonal,
`diagStep`), a split of the labels into the upper set `U` and the rest, and smeared spins whose
sites sit `ℓ` steps inside the two half spaces, the correlation with the labels of `U` moved by
`j β` has a bounded holomorphic interpolation in `s = j / n` on `|s| ≤ 8u` (`8un < 2ℓ`):

* `cut_slice`: the slice, bounded by the `L²` norms of the two products;
* `cut_diff`: "the remaining difference of order `q` has spectral multiplier `t^{2ℓ}(t-1)^q`":
  the `q`-th difference in `j` of the same correlations is at most `‖a‖ ‖c‖ (q / (2ℓ))^q`.
-/

@[expose] public section

open MeasureTheory Finset Metric
open scoped BoundedContinuousFunction

namespace StatMech.Ising.Scaling.CutSlice

open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.TransferStep StatMech.Ising.Scaling.TransferStepLattice
open StatMech.Ising.Scaling.SmearedCorrelation StatMech.Ising.Scaling.TransferSlice
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.SmearedObservables

variable {d k : ℕ} (R₀ : SiteReflection d)

/-- **The cut slice.** -/
theorem cut_slice (hd : 2 < d) [Fact (2 < d)] (A β : Site d)
    (D : StepData (reflL2 (R₀.actAt A) (R₀.measurePreserving_actAt hd A))
      (halfL2 (critFree d) {x | 0 ≤ R₀.ℓ (x - A)}))
    (hU : ∀ x, D.U x = stepL2 hd β x) (hU' : ∀ x, D.U' x = stepL2 hd (-β) x)
    (Y : Fin k → Site d) (φ : Fin k → Site d →₀ ℂ) (U : Finset (Fin k)) (ℓ : ℕ)
    (hup : ∀ i ∈ U, ∀ z ∈ (φ i).support, 0 ≤ R₀.ℓ (Y i + z - (ℓ : ℤ) • β - A))
    (hlo : ∀ i ∈ Uᶜ, ∀ z ∈ (φ i).support, 0 ≤ R₀.ℓ (R₀.θ (Y i + z - A) - (ℓ : ℤ) • β))
    {u : ℝ} {n : ℕ} (hn : 0 < n) (h8 : 8 * u * n < 2 * ℓ) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall 0 (8 * u)) ∧
      (∀ z ∈ closedBall (0 : ℂ) (8 * u), ‖f z‖ ≤
        ‖(∏ i ∈ Uᶜ, star (smAt (Y i) (φ i))).toLp 2 (critFree d) ℂ‖ *
          ‖(∏ i ∈ U, smAt (Y i) (φ i)).toLp 2 (critFree d) ℂ‖) ∧
      ∀ j : ℤ, -(2 * ℓ : ℤ) < j → f (((j : ℝ) / n : ℝ) : ℂ) =
        ∫ ω, (∏ i, smAt (Y i + if i ∈ U then j • β else 0) (φ i)) ω ∂(critFree d) := by
  set a := (∏ i ∈ Uᶜ, star (smAt (Y i) (φ i))).toLp 2 (critFree d) ℂ
  set c := (∏ i ∈ U, smAt (Y i) (φ i)).toLp 2 (critFree d) ℂ
  have ha0 : a ∈ halfL2 (critFree d) {y | ∃ i ∈ Uᶜ, ∃ z ∈ (φ i).support, y = Y i + z} :=
    toLp_prod_star_smAt_mem _ _ _ _ fun i hi z hz => ⟨i, hi, z, hz, rfl⟩
  have hc0 : c ∈ halfL2 (critFree d) {y | ∃ i ∈ U, ∃ z ∈ (φ i).support, y = Y i + z} :=
    toLp_prod_smAt_mem _ _ _ _ fun i hi z hz => ⟨i, hi, z, hz, rfl⟩
  have ha := iterate_U'_refl_mem R₀ hd A β D hU' ha0 ℓ (by
    rintro _ ⟨i, hi, z, hz, rfl⟩; exact hlo i hi z hz)
  have hc := iterate_U'_mem R₀ hd A β D hU' hc0 ℓ (by
    rintro _ ⟨i, hi, z, hz, rfl⟩; exact hup i hi z hz)
  obtain ⟨f, hf, hfb, hfv⟩ := exists_slice hd D β hU hU' a c ℓ ha hc hn h8
  exact ⟨f, hf, hfb, fun j hj => by rw [hfv j hj, integral_prod_smAt_shift]⟩

/-- **The difference decay across a cut.** -/
theorem cut_diff (hd : 2 < d) [Fact (2 < d)] (A β : Site d)
    (D : StepData (reflL2 (R₀.actAt A) (R₀.measurePreserving_actAt hd A))
      (halfL2 (critFree d) {x | 0 ≤ R₀.ℓ (x - A)}))
    (hU : ∀ x, D.U x = stepL2 hd β x) (hU' : ∀ x, D.U' x = stepL2 hd (-β) x)
    (Y : Fin k → Site d) (φ : Fin k → Site d →₀ ℂ) (U : Finset (Fin k)) (ℓ q : ℕ) (hℓ : 1 ≤ ℓ)
    (hup : ∀ i ∈ U, ∀ z ∈ (φ i).support, 0 ≤ R₀.ℓ (Y i + z - (ℓ : ℤ) • β - A))
    (hlo : ∀ i ∈ Uᶜ, ∀ z ∈ (φ i).support, 0 ≤ R₀.ℓ (R₀.θ (Y i + z - A) - (ℓ : ℤ) • β)) :
    ‖∑ j ∈ range (q + 1), ((-1 : ℂ) ^ (q - j) * (q.choose j : ℂ)) *
        ∫ ω, (∏ i, smAt (Y i + if i ∈ U then (j : ℤ) • β else 0) (φ i)) ω ∂(critFree d)‖ ≤
      ‖(∏ i ∈ Uᶜ, star (smAt (Y i) (φ i))).toLp 2 (critFree d) ℂ‖ *
        ‖(∏ i ∈ U, smAt (Y i) (φ i)).toLp 2 (critFree d) ℂ‖ * ((q : ℝ) / (2 * ℓ)) ^ q := by
  set a := (∏ i ∈ Uᶜ, star (smAt (Y i) (φ i))).toLp 2 (critFree d) ℂ
  set c := (∏ i ∈ U, smAt (Y i) (φ i)).toLp 2 (critFree d) ℂ
  have ha0 : a ∈ halfL2 (critFree d) {y | ∃ i ∈ Uᶜ, ∃ z ∈ (φ i).support, y = Y i + z} :=
    toLp_prod_star_smAt_mem _ _ _ _ fun i hi z hz => ⟨i, hi, z, hz, rfl⟩
  have hc0 : c ∈ halfL2 (critFree d) {y | ∃ i ∈ U, ∃ z ∈ (φ i).support, y = Y i + z} :=
    toLp_prod_smAt_mem _ _ _ _ fun i hi z hz => ⟨i, hi, z, hz, rfl⟩
  have ha := iterate_U'_refl_mem R₀ hd A β D hU' ha0 ℓ (by
    rintro _ ⟨i, hi, z, hz, rfl⟩; exact hlo i hi z hz)
  have hc := iterate_U'_mem R₀ hd A β D hU' hc0 ℓ (by
    rintro _ ⟨i, hi, z, hz, rfl⟩; exact hup i hi z hz)
  have key := TransferDecay.StepData'.norm_diff_le D a c ℓ q hℓ ha hc
  have e : (⇑D.U) = ⇑(stepL2 hd β) := funext hU
  convert key using 2
  unfold TransferDecay.StepData'.diff
  refine sum_congr rfl fun j _ => ?_
  rw [integral_prod_smAt_shift, e, iterate_stepL2]

/-! ### `L²` norms of the two products (`eq:fixed`) -/

open scoped ComplexConjugate

theorem norm_toLp_sq (μ : Measure (ConfigSpace (Site d))) [IsFiniteMeasure μ]
    (F : ConfigSpace (Site d) →ᵇ ℂ) : ‖F.toLp 2 μ ℂ‖ ^ 2 = ∫ ω, ‖F ω‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, BoundedContinuousFunction.inner_toLp]
  have : (fun x => F x * conj (F x)) = fun x => ((‖F x‖ ^ 2 : ℝ) : ℂ) := by
    funext x; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this, integral_complex_ofReal, RCLike.re_to_complex, Complex.ofReal_re]

theorem smAt_eq_smeared (Y : Site d) (φ : Site d →₀ ℂ) :
    smAt Y φ = smeared (φ.support.image (Y + ·)) (fun x => φ (x - Y)) := rfl

theorem sum_norm_sq_image (Y : Site d) (φ : Site d →₀ ℂ) :
    ∑ x ∈ φ.support.image (Y + ·), ‖φ (x - Y)‖ ^ 2 = ∑ z ∈ φ.support, ‖φ z‖ ^ 2 := by
  rw [sum_image (fun x _ y _ h => add_left_cancel h)]
  simp

/-- **`eq:fixed` for a product of smeared spins**: with all sites in `[-R, R]^d`, `R ≤ K n`,
`n ≥ 2`, and `Σ_z ‖φ_i z‖² ≤ C` for each factor,
`‖[∏_{i ∈ s} smAt]‖² ≤ 2^{2|s|} · 4 · fixedRoot d K n (2|s|) C^{2|s|}`. -/
theorem norm_toLp_prod_smAt_sq_le (hd : 2 < d) {K n R : ℕ} (hn : 2 ≤ n) (hR : R ≤ K * n)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (Y : ι → Site d) (φ : ι → Site d →₀ ℂ)
    (hY : ∀ i ∈ s, ∀ z ∈ (φ i).support, Y i + z ∈ symBox d R) {C : ℝ}
    (hC : ∀ i ∈ s, ∑ z ∈ (φ i).support, ‖φ i z‖ ^ 2 ≤ C) :
    ‖(∏ i ∈ s, smAt (Y i) (φ i)).toLp 2 (critFree d) ℂ‖ ^ 2 ≤
      2 ^ ((2 * s.card : ℕ) : ℝ) * 4 *
        fixedRoot d K n ((2 * s.card : ℕ) : ℝ) C ^ ((2 * s.card : ℕ) : ℝ) := by
  rw [norm_toLp_sq]
  simp_rw [prod_apply']
  exact critical_smeared_prod_sq_le hd hn hR s hs (fun i => (φ i).support.image (Y i + ·))
    (fun i hi x hx => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx; exact hY i hi z hz)
    (fun i x => φ i (x - Y i)) (fun i hi => (sum_norm_sq_image _ _).le.trans (hC i hi))

/-- The conjugated product has the same norm. -/
theorem norm_toLp_prod_star_smAt_sq_le (hd : 2 < d) {K n R : ℕ} (hn : 2 ≤ n) (hR : R ≤ K * n)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (Y : ι → Site d) (φ : ι → Site d →₀ ℂ)
    (hY : ∀ i ∈ s, ∀ z ∈ (φ i).support, Y i + z ∈ symBox d R) {C : ℝ}
    (hC : ∀ i ∈ s, ∑ z ∈ (φ i).support, ‖φ i z‖ ^ 2 ≤ C) :
    ‖(∏ i ∈ s, star (smAt (Y i) (φ i))).toLp 2 (critFree d) ℂ‖ ^ 2 ≤
      2 ^ ((2 * s.card : ℕ) : ℝ) * 4 *
        fixedRoot d K n ((2 * s.card : ℕ) : ℝ) C ^ ((2 * s.card : ℕ) : ℝ) := by
  refine le_of_eq_of_le ?_ (norm_toLp_prod_smAt_sq_le hd hn hR s hs Y φ hY hC)
  rw [norm_toLp_sq, norm_toLp_sq]
  congr 1; funext ω
  simp only [prod_apply', BoundedContinuousFunction.star_apply, norm_prod, norm_star]

end StatMech.Ising.Scaling.CutSlice
