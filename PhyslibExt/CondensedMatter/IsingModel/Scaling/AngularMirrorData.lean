/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularMirrorWitness
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepExtensionMoment

/-!
# Two-mirror data at every even order (mirror input, rungs R5 and R6)

Last rungs of the `mirror` input of `AngularInduction.AngularInputs` (Qiu `lem:two-mirrors`).

* R5, density level: a separated density `S` of order `p + p` (`p ≥ 1`), smooth on the separated
  configurations, with the band form at order `p + p`, is invariant under the rotations of the
  coordinate plane `(i, j)` at every separated configuration (`rot_eq_density`). A configuration
  whose `i`-coordinates are distinct is, after a permutation of its points
  (`IsSepDensity.perm`, new here) and a translation along `e_i` (`IsSepDensity.translate`), of the
  form `(Θ A, B)` of rung R4, so its fourth harmonics vanish (`rot_eq_of_generic`); such
  configurations are dense and both sides are continuous.
* R6, test level: then the limit moments are rotation invariant (`rotInvariantSep_of_density`), a
  band representation of a rotation-invariant function has `c₄ = c₋₄ = 0`
  (`eq_zero_of_band_const`), and `TwoMirrorWitness 0 0` is trivial: `mirrorData_of_band`.

`mirror_ising` is the `mirror` field of `AngularFinal.PinnedOpen` for the 3D Ising density, with no
hypothesis beyond the band form that the field itself assumes.
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.AngularInduction

open MeasureTheory Set Filter Metric Topology
open scoped Real ContDiff
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.SepDensity
open StatMech.Ising.Scaling.SepExtension

variable {d : ℕ}

/-! ## Permutation symmetry of the density -/

/-- The limit moments are symmetric under permutations of the slots. -/
theorem isingMoment_perm [MomentScales d]
    (hd : 2 < d) {k : ℕ} (A : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ)
    (σ : Equiv.Perm (Fin k)) : isingMoment hd k (A ∘ σ) (f ∘ σ) = isingMoment hd k A f := by
  simp only [isingMoment, fieldMoment_perm]

theorem perm_mem_sepSet {k : ℕ} (σ : Equiv.Perm (Fin k)) {x : Fin k → Fin d → ℝ}
    (hx : x ∈ sepSet d k) : x ∘ σ ∈ sepSet d k :=
  fun _ _ hab e => hx (σ.injective.ne hab) e

/-- **Permutation symmetry of a separated density**: `S (x ∘ σ) = S x` on `sepSet`. -/
theorem _root_.StatMech.Ising.Scaling.Law.SepBlock.IsSepDensity.perm [MomentScales d]
    {hd : 2 < d} {k : ℕ}
    {S : (Fin k → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd k S) (σ : Equiv.Perm (Fin k)) {x : Fin k → Fin d → ℝ}
    (hx : x ∈ sepSet d k) : S (x ∘ σ) = S x := by
  let E : (Fin k → Fin d → ℝ) ≃ᵐ (Fin k → Fin d → ℝ) :=
    MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl _)
  have hE : ∀ x, E x = x ∘ σ := fun x => by
    funext l
    simp [E, MeasurableEquiv.arrowCongr', Equiv.arrowCongr']
  have hEmp : MeasurePreserving E volume volume :=
    volume_preserving_arrowCongr' _ _ (MeasurePreserving.id volume)
  have hcont : ContinuousOn (fun x => S (x ∘ σ)) (sepSet d k) :=
    hS.1.comp (continuous_pi fun l => continuous_apply (σ l)).continuousOn
      fun y hy => perm_mem_sepSet σ hy
  have key := eq_zero_of_integral_tents (g := fun x => S (x ∘ σ) - S x) (hcont.sub hS.1) ?_ hx
  · exact sub_eq_zero.1 key
  intro x₀ hx₀ r hr hclU hsep
  set A : Fin k → ℕ := fun l => ⌈‖x₀ l‖ + r⌉₊ + 1 with hAdef
  have hA1 : ∀ l, 1 ≤ A l := fun _ => Nat.le_add_left _ _
  have hrep := hS.2 r hr A hA1 _ (sepTests_tent hsep) fun l => tent_supportedIn (x₀ l)
  have hsep' : ∀ a b, a ≠ b → 3 * r < dist ((x₀ ∘ σ) a) ((x₀ ∘ σ) b) :=
    fun a b hab => hsep _ _ (σ.injective.ne hab)
  have hrep' := hS.2 r hr (A ∘ σ) (fun l => hA1 _) _ (sepTests_tent hsep')
    fun l => tent_supportedIn (x₀ (σ l))
  have hm := isingMoment_perm hd A (fun l => tent (x₀ l) r) σ
  have e1 : (fun l => tent (x₀ l) r) ∘ σ = fun l => tent ((x₀ ∘ σ) l) r := rfl
  rw [e1, hrep', hrep] at hm
  have hcov : ∫ x, S (x ∘ σ) * tentProd x₀ r x =
      ∫ x, S x * ∏ l, tent ((x₀ ∘ σ) l) r (x l) := by
    rw [← hEmp.integral_comp' (fun y => S y * ∏ l, tent ((x₀ ∘ σ) l) r (y l))]
    congr 1
    funext x
    rw [hE, tentProd]
    congr 1
    exact (Equiv.prod_comp σ fun l => tent (x₀ l) r (x l)).symm
  have hsuppT := tsupport_tentProd_subset x₀ hr
  have hI1 : Integrable fun x => S (x ∘ σ) * tentProd x₀ r x :=
    integrable_of_tsupport sepSet_isOpen (hcont.mul (continuous_tentProd x₀ r).continuousOn)
      (isCompact_closedBall x₀ r) hclU (tsupport_mul_subset_right.trans hsuppT)
  have hI2 : Integrable fun x => S x * tentProd x₀ r x :=
    integrable_of_tsupport sepSet_isOpen (hS.1.mul (continuous_tentProd x₀ r).continuousOn)
      (isCompact_closedBall x₀ r) hclU (tsupport_mul_subset_right.trans hsuppT)
  have hsplit : (fun x => (S (x ∘ σ) - S x) * tentProd x₀ r x) =
      fun x => S (x ∘ σ) * tentProd x₀ r x - S x * tentProd x₀ r x := by
    funext x; ring
  rw [hsplit, integral_sub hI1 hI2, hcov, hm]
  simp only [tentProd, sub_self]

/-! ## Rung R5: rotation invariance of the density -/

section density

variable {i j : Fin d} {p : ℕ}

/-- At a configuration with distinct `i`-coordinates the density is rotation invariant: sort the
points by `x_i`, translate the middle gap to `x_i = 0`, and apply rung R4. -/
theorem rot_eq_of_generic [MomentScales d]
    (hd : 2 < d) (hij : i ≠ j) {S : (Fin (p + p) → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd (p + p) S) (hsm : ContDiffOn ℝ ∞ S (sepSet d (p + p)))
    (hb : BandSep (isingMoment hd) (coordRot hij) (p + p)) (hp : 0 < p)
    {x : Fin (p + p) → Fin d → ℝ} (hx : x ∈ sepSet d (p + p))
    (hgen : Function.Injective fun l => x l i) (θ : ℝ) :
    S (fun l => planeRot i j θ (x l)) = S x := by
  classical
  set σ := Tuple.sort fun l => x l i with hσ
  set y := x ∘ σ with hydef
  have hy : y ∈ sepSet d (p + p) := perm_mem_sepSet σ hx
  have hmono : StrictMono fun l => y l i :=
    (Tuple.monotone_sort _).strictMono_of_injective (hgen.comp σ.injective)
  set a : Fin (p + p) := ⟨p - 1, by omega⟩ with ha
  set b : Fin (p + p) := ⟨p, by omega⟩ with hb'
  set t : ℝ := (y a i + y b i) / 2 with ht
  have hab : y a i < y b i := hmono (by rw [Fin.lt_def]; simp only [a, b]; omega)
  have hlow : ∀ l : Fin p, y (Fin.castAdd p l) i < t := fun l => by
    have : y (Fin.castAdd p l) i ≤ y a i :=
      hmono.monotone (by rw [Fin.le_def]; simp only [a, Fin.val_castAdd]; omega)
    linarith
  have hhigh : ∀ l : Fin p, t < y (Fin.natAdd p l) i := fun l => by
    have : y b i ≤ y (Fin.natAdd p l) i :=
      hmono.monotone (by rw [Fin.le_def]; simp only [b, Fin.val_natAdd]; omega)
    linarith
  set c : Fin d → ℝ := Pi.single i (-t) with hc
  set z : Fin (p + p) → Fin d → ℝ := fun l => y l + c with hzdef
  have hz : z ∈ sepSet d (p + p) := fun l l' hll e => hy hll (add_right_cancel e)
  have hzi : ∀ l, z l i = y l i - t := fun l => by
    simp [z, c, sub_eq_add_neg]
  have hτ : ∀ w : Fin d → ℝ, ((coordReal i).τ w) i = -w i := fun w => by
    simp [coordReal]
  have hinv := (signedMirror_coord i).invol
  set A : Fin p → Fin d → ℝ := fun l => (coordReal i).τ (z (Fin.castAdd p l)) with hAdef
  set B : Fin p → Fin d → ℝ := fun l => z (Fin.natAdd p l) with hBdef
  have hA : A ∈ HalfConf (coordReal i) p := by
    refine ⟨fun l l' hll e => ?_, fun l => ?_⟩
    · have e' := congrArg (coordReal i).τ e
      simp only [A, hinv] at e'
      exact hz (fun h => hll (Fin.castAdd_injective _ _ h)) e'
    · change 0 < ((coordReal i).τ (z (Fin.castAdd p l))) i
      rw [hτ, hzi]
      linarith [hlow l]
  have hB : B ∈ HalfConf (coordReal i) p := by
    refine ⟨fun l l' hll e => hz (fun h => hll (Fin.natAdd_injective _ _ h)) e, fun l => ?_⟩
    change 0 < z (Fin.natAdd p l) i
    rw [hzi]
    linarith [hhigh l]
  have hzm : mirrorConf (coordReal i) A B = z := by
    funext m
    refine Fin.addCases (fun l => ?_) (fun l => ?_) m
    · simp only [mirrorConf, Fin.append_left, A, hinv]
    · simp only [mirrorConf, Fin.append_right, B]
  obtain ⟨c0, c4, cm4, hband⟩ := bandSep_density hd hij hS hb hz
  rw [← hzm] at hband
  obtain ⟨h4, hm4⟩ := fourthHarmonics_eq_zero_of_band hd hij hS hsm hb hA hB hband
  rw [hzm] at hband
  have hzθ : S (fun l => planeRot i j θ (z l)) = S z := by
    have e1 := hband θ
    have e0 := hband 0
    simp only [h4, hm4, zero_mul, add_zero, planeRot_zero] at e1 e0
    exact_mod_cast e1.trans e0.symm
  have hyθ : (fun l => planeRot i j θ (y l)) ∈ sepSet d (p + p) := planeRot_mem_sepSet hij θ hy
  calc S (fun l => planeRot i j θ (x l))
      = S ((fun l => planeRot i j θ (x l)) ∘ σ) :=
        (hS.perm σ (planeRot_mem_sepSet hij θ hx)).symm
    _ = S (fun l => planeRot i j θ (y l) + planeRot i j θ c) :=
        (hS.translate _ hyθ).symm
    _ = S (fun l => planeRot i j θ (z l)) := by simp only [z, planeRot_add']
    _ = S z := hzθ
    _ = S y := hS.translate c hy
    _ = S x := hS.perm σ hx

/-- **Rung R5**: the density is invariant under the rotations of the plane `(i, j)` at every
separated configuration (order `p + p`, `p ≥ 1`, `S` smooth on `sepSet`, band form). -/
theorem rot_eq_density [MomentScales d]
    (hd : 2 < d) (hij : i ≠ j) {S : (Fin (p + p) → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd (p + p) S) (hsm : ContDiffOn ℝ ∞ S (sepSet d (p + p)))
    (hb : BandSep (isingMoment hd) (coordRot hij) (p + p)) (hp : 0 < p)
    {x : Fin (p + p) → Fin d → ℝ} (hx : x ∈ sepSet d (p + p)) (θ : ℝ) :
    S (fun l => planeRot i j θ (x l)) = S x := by
  set g : (Fin (p + p) → Fin d → ℝ) → ℝ := fun w => S (fun l => planeRot i j θ (w l)) - S w
    with hgdef
  have hg : ContinuousOn g (sepSet d (p + p)) :=
    (hS.1.comp (continuous_pi fun l =>
        (continuous_planeRot_of θ).comp (continuous_apply l)).continuousOn
      fun w hw => planeRot_mem_sepSet hij θ hw).sub hS.1
  set w : Fin (p + p) → Fin d → ℝ := fun l => ((l : ℕ) : ℝ) • Pi.single i 1 with hwdef
  set f : ℝ → (Fin (p + p) → Fin d → ℝ) := fun s => x + s • w with hfdef
  have hf : Tendsto f (𝓝[≠] 0) (𝓝 x) := by
    have hc : Continuous f := by fun_prop
    have h := hc.tendsto 0
    simp only [f, zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev_mem : ∀ᶠ s in 𝓝[≠] (0 : ℝ), f s ∈ sepSet d (p + p) :=
    hf (sepSet_isOpen.mem_nhds hx)
  have hpair : ∀ a b : Fin (p + p), a ≠ b → ∀ᶠ s in 𝓝[≠] (0 : ℝ), f s a i ≠ f s b i := by
    intro a b hab
    have hfi : ∀ s, f s a i - f s b i = (x a i - x b i) + s * (((a : ℕ) : ℝ) - b) :=
      fun s => by simp [f, w]; ring
    have hm : (((a : ℕ) : ℝ) - b) ≠ 0 :=
      sub_ne_zero.2 (by exact_mod_cast Fin.val_injective.ne hab)
    by_cases hc : x a i - x b i = 0
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [← sub_ne_zero, hfi, hc, zero_add]
      exact mul_ne_zero hs hm
    · have hcont : Continuous fun s : ℝ => (x a i - x b i) + s * (((a : ℕ) : ℝ) - b) := by
        fun_prop
      have h0 := (hcont.tendsto 0).eventually_ne (by simpa using hc)
      filter_upwards [h0.filter_mono nhdsWithin_le_nhds] with s hs
      rw [← sub_ne_zero, hfi]
      exact hs
  have hev_gen : ∀ᶠ s in 𝓝[≠] (0 : ℝ), Function.Injective fun l => f s l i := by
    have hall : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ a b : Fin (p + p), a ≠ b → f s a i ≠ f s b i := by
      refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
      by_cases hab : a = b
      · exact Eventually.of_forall fun _ h => absurd hab h
      · exact (hpair a b hab).mono fun s hs _ => hs
    filter_upwards [hall] with s hs
    intro a b e
    by_contra hne
    exact hs a b hne e
  have hzero : ∀ᶠ s in 𝓝[≠] (0 : ℝ), g (f s) = 0 := by
    filter_upwards [hev_mem, hev_gen] with s h1 h2
    simp only [g]
    rw [rot_eq_of_generic hd hij hS hsm hb hp h1 h2 θ, sub_self]
  have hlim : Tendsto (g ∘ f) (𝓝[≠] 0) (𝓝 (g x)) :=
    (hg x hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hf, hev_mem⟩)
  have h0 : g x = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hzero.mono fun s hs => hs.symm))
  exact sub_eq_zero.1 h0

end density

/-! ## Rung R6: back to the tests -/

/-- A band function that does not depend on the angle has no fourth harmonics. -/
theorem eq_zero_of_band_const {c0 c4 cm4 : ℂ}
    (h : ∀ θ : ℝ, c0 + c4 * Complex.exp (4 * Complex.I * θ) +
      cm4 * Complex.exp (-4 * Complex.I * θ) = c0 + c4 + cm4) :
    c4 = 0 ∧ cm4 = 0 := by
  have h1 := h (π / 4)
  have h2 := h (π / 8)
  have e1 : 4 * Complex.I * ((π / 4 : ℝ) : ℂ) = π * Complex.I := by push_cast; ring
  have e1' : -4 * Complex.I * ((π / 4 : ℝ) : ℂ) = -(π * Complex.I) := by push_cast; ring
  have e2 : 4 * Complex.I * ((π / 8 : ℝ) : ℂ) = π / 2 * Complex.I := by push_cast; ring
  have e2' : -4 * Complex.I * ((π / 8 : ℝ) : ℂ) = -(π / 2 * Complex.I) := by push_cast; ring
  rw [e1, e1', Complex.exp_neg, Complex.exp_pi_mul_I] at h1
  rw [e2, e2', Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I] at h2
  norm_num at h1 h2
  have hs : c4 + cm4 = 0 := by linear_combination -h1 / 2
  have hd : c4 - cm4 = 0 := by
    have : Complex.I * (c4 - cm4) = 0 := by linear_combination h2 + hs
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h Complex.I_ne_zero
    · exact h
  exact ⟨by linear_combination (hs + hd) / 2, by linear_combination (hs - hd) / 2⟩

/-- The trivial witness. -/
theorem twoMirrorWitness_zero : TwoMirrorWitness 0 0 :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, 0, 0, 1, 0, 0, 0, contDiff_const,
    contDiff_const, one_pos, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp, fun _ _ => by simp⟩

section data

variable {i j : Fin d} {p : ℕ}

/-- **Two-mirror data at order `p + p`** (rungs R5 + R6, any `d > 2`): for a separated density
smooth on the separated configurations, the band form at order `p + p` gives `MirrorData`. -/
theorem mirrorData_of_band [MomentScales d]
    (hd : 2 < d) (hij : i ≠ j) {S : (Fin (p + p) → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd (p + p) S) (hsm : ContDiffOn ℝ ∞ S (sepSet d (p + p)))
    (hb : BandSep (isingMoment hd) (coordRot hij) (p + p)) (hp : 0 < p) :
    MirrorData (isingMoment hd) (coordRot hij) (p + p) := by
  set C := coordRot hij with hC
  have hinv : RotInvariantSep (isingMoment hd) C.rot (p + p) :=
    rotInvariantSep_of_density hS hij fun θ x hx => by
      exact rot_eq_density hd hij hS hsm hb hp hx (-θ)
  intro N h hN hc hs hdis c0 c4 cm4 hband
  have hconst : ∀ θ : ℝ, c0 + c4 * Complex.exp (4 * Complex.I * θ) +
      cm4 * Complex.exp (-4 * Complex.I * θ) = c0 + c4 + cm4 := by
    intro θ
    have hs2 : ∀ l, SupportedIn ((2 * N : ℕ) : ℝ) (h l) := fun l =>
      (hs l).mono (by push_cast; linarith [(Nat.one_le_cast (α := ℝ)).2 hN])
    have hsθ : ∀ l, SupportedIn ((2 * N : ℕ) : ℝ) (h l ∘ C.rot θ) := by
      intro l y hy m
      have hb2 := planeRot_bound hij (-θ) y N (fun m' => hs l _ hy m') m
      push_cast
      exact hb2
    have hback : ∀ l, (h l ∘ C.rot θ) ∘ C.rot (-θ) = h l := fun l => by
      funext z
      simp only [Function.comp, hC, coordRot_rot, neg_neg, planeRot_add hij, neg_add_cancel,
        planeRot_zero]
    have hdisθ : Pairwise fun a b =>
        Disjoint (tsupport (h a ∘ C.rot θ)) (tsupport (h b ∘ C.rot θ)) :=
      disjoint_of_rot C (-θ) (h := fun l => h l ∘ C.rot θ) (by simpa only [hback] using hdis)
    have e := hinv (2 * N) h θ (by omega) hc hs2 hsθ hdisθ
    have hθ := hband θ
    have h0 := hband 0
    have e0 : (fun l => h l ∘ C.rot 0) = h := by
      funext l z
      simp [hC, coordRot_rot, planeRot_zero]
    rw [e0] at h0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
    rw [← hθ, ← h0, e]
  obtain ⟨h4, hm4⟩ := eq_zero_of_band_const hconst
  rw [h4, hm4]
  exact twoMirrorWitness_zero

end data

/-! ## The 3D Ising limit -/

/-- **The `mirror` field of `AngularFinal.PinnedOpen`** for the 3D Ising density. -/
theorem mirror_ising [MomentScales 3] {i j : Fin 3} (hij : i ≠ j) :
    ∀ m : ℕ, BandSep (isingMoment two_lt_three) (coordRot hij) (2 * m + 2) →
      MirrorData (isingMoment two_lt_three) (coordRot hij) (2 * m + 2) := by
  intro m hb
  have e : 2 * m + 2 = (m + 1) + (m + 1) := by ring
  rw [e] at hb ⊢
  exact mirrorData_of_band two_lt_three hij (isSepDensity_isingSepDensity _)
    (contDiffOn_isingSepDensity _) hb (Nat.succ_pos m)

end StatMech.Ising.Scaling.AngularInduction
