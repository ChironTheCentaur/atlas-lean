/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TransferStep
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.BondReflectionDefs

/-!
# The one-step transfer operator of the critical free state

The lattice input of Z. Qiu (arXiv:2612.26587), Section `sec:raw`: for a signed coordinate or
face-diagonal step `b` and a site plane `p_b = h` (here the mirror of a `SiteReflection` through a
base point `A`), the step `τ_b` on `L²(critFree d)` is a `TransferStep.StepData` for the reflection
space of the closed half `{p_b ≥ h}`:

* `R U = U' R` and `U V ⊆ V` hold for every site reflection `R₀` with `θ (y + b) = θ y - b` whose
  height grows along `b`;
* the one-step positivity `0 ≤ Re ⟪R a, U a⟫` is reflection positivity in the mirror `θ_A ∘ τ_{-b}`
  at height `h - d/2`. For a face-diagonal `b` this is the site plane at `h - 1`
  (`isRP_critical`, unconditional); for an axial `b = e_i` it is the bond plane
  `x_i = h - 1/2` and is exactly the hypothesis `CriticalBondRP d`.

Main results (namespace `StatMech.Ising.Scaling.TransferStepLattice`, all at `β_c(d)`, `d ≥ 3`):
* `stepMap`, `stepL2`, `reflL2_comp`, `reflL2_congr`, `halfL2_mono`, `reflL2_mem_halfL2`;
* `stepData_of_rp` (generic), `axialStep` (from `CriticalBondRP`), `diagStep`, `antiDiagStep`
  (unconditional);
* `axialStep_mesh`, `diagStep_mesh`: Qiu's `eq:mesh` on the lattice,
  `(A, T^m B) = ⟪τ_{ℓb} a, τ_{mb} τ_{-ℓb} c⟫`.
-/

@[expose] public section

open MeasureTheory UniformSpace
open scoped BoundedContinuousFunction ComplexConjugate

namespace StatMech.Ising.Scaling.TransferStepLattice

open StatMech.Lattice StatMech.ConfigSpace
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.TransferStep

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

variable {d : ℕ}

/-! ### Generic facts about `reflL2` and `halfL2` -/

section Generic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem reflL2_comp (Θ₁ Θ₂ : Ω → Ω) (h₁ : MeasurePreserving Θ₁ μ μ) (h₂ : MeasurePreserving Θ₂ μ μ)
    (f : Lp ℂ 2 μ) : reflL2 Θ₁ h₁ (reflL2 Θ₂ h₂ f) = reflL2 (Θ₂ ∘ Θ₁) (h₂.comp h₁) f := by
  change Lp.compMeasurePreserving Θ₁ h₁ (Lp.compMeasurePreserving Θ₂ h₂ f) = _
  rw [← Lp.compMeasurePreserving_comp_apply]
  rfl

theorem reflL2_congr {Θ Θ' : Ω → Ω} (hΘ : MeasurePreserving Θ μ μ) (hΘ' : MeasurePreserving Θ' μ μ)
    (h : Θ = Θ') (f : Lp ℂ 2 μ) : reflL2 Θ hΘ f = reflL2 Θ' hΘ' f := by
  subst h; rfl

end Generic

theorem halfL2_mono (μ : Measure (ConfigSpace (Site d))) [IsFiniteMeasure μ] {S S' : Set (Site d)}
    (h : S ⊆ S') : halfL2 μ S ≤ halfL2 μ S' := by
  refine Submodule.topologicalClosure_mono (Submodule.map_mono ?_)
  intro F hF ω ω' hω
  exact hF ω ω' (fun x hx => hω x (h hx))

/-- A continuous measure-preserving map that carries functions of `S` to functions of `S'` maps
`halfL2 μ S` into `halfL2 μ S'`. -/
theorem reflL2_mem_halfL2 (μ : Measure (ConfigSpace (Site d))) [IsProbabilityMeasure μ]
    {Θ : ConfigSpace (Site d) → ConfigSpace (Site d)} (hΘc : Continuous Θ)
    (hΘ : MeasurePreserving Θ μ μ) {S S' : Set (Site d)}
    (hSS' : ∀ ω ω' : ConfigSpace (Site d), (∀ x ∈ S', ω x = ω' x) → ∀ x ∈ S, Θ ω x = Θ ω' x)
    {f : Lp ℂ 2 μ} (hf : f ∈ halfL2 μ S) : reflL2 Θ hΘ f ∈ halfL2 μ S' := by
  have hmaps : Set.MapsTo (reflL2 Θ hΘ)
      ((halfBCF S).map (BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ).toLinearMap : Set _)
      (halfL2 μ S') := by
    rintro _ ⟨F, hF, rfl⟩
    let G : ConfigSpace (Site d) →ᵇ ℂ := F.compContinuous ⟨Θ, hΘc⟩
    have hG : G ∈ halfBCF S' := fun ω ω' hω => hF _ _ (hSS' ω ω' hω)
    have heq : reflL2 Θ hΘ (F.toLp 2 μ ℂ) = G.toLp 2 μ ℂ := by
      refine Lp.ext ?_
      have h1 := BoundedContinuousFunction.coeFn_toLp (E := ℂ) (p := 2) (μ := μ) ℂ F
      have h2 := Lp.coeFn_compMeasurePreserving (F.toLp 2 μ ℂ) hΘ
      have h1' := hΘ.quasiMeasurePreserving.ae_eq_comp h1
      have h3 := BoundedContinuousFunction.coeFn_toLp (E := ℂ) (p := 2) (μ := μ) ℂ G
      change (Lp.compMeasurePreserving Θ hΘ (F.toLp 2 μ ℂ) : ConfigSpace (Site d) → ℂ) =ᵐ[μ] _
      filter_upwards [h2, h1', h3] with ω e2 e1 e3
      rw [e2, e3]
      exact e1
    change reflL2 Θ hΘ (F.toLp 2 μ ℂ) ∈ _
    rw [heq]
    exact Submodule.le_topologicalClosure _ ⟨G, hG, rfl⟩
  have hcl : IsClosed (halfL2 μ S' : Set (Lp ℂ 2 μ)) := Submodule.isClosed_topologicalClosure _
  exact hcl.closure_subset (map_mem_closure (reflL2 Θ hΘ).continuous hf hmaps)

/-! ### The step `τ_b` -/

/-- The step of configurations `(τ_b ω) x = ω (x + b)`: an observable of the spins in `S`
becomes one of the spins in `S + b`. -/
def stepMap (b : Site d) (ω : ConfigSpace (Site d)) : ConfigSpace (Site d) := fun x => ω (x + b)

lemma stepMap_eq_shift (b : Site d) (ω : ConfigSpace (Site d)) :
    stepMap b ω = shift (Multiplicative.ofAdd (-b)) ω := by
  funext x
  simp only [stepMap, shift_apply, ofAdd_inv_smul, sub_neg_eq_add]

lemma continuous_stepMap (b : Site d) : Continuous (stepMap b) :=
  continuous_pi fun _ => continuous_apply _

theorem measurePreserving_stepMap (hd : 2 < d) (b : Site d) :
    MeasurePreserving (stepMap b) (critFree d) (critFree d) := by
  have h := measurePreserving_shift_at_betaC hd (Multiplicative.ofAdd (-b))
  convert h using 1
  funext ω; exact stepMap_eq_shift b ω

lemma stepMap_stepMap (b c : Site d) (ω : ConfigSpace (Site d)) :
    stepMap b (stepMap c ω) = stepMap (b + c) ω := by
  funext x; simp only [stepMap]; congr 1; abel

lemma stepMap_zero (ω : ConfigSpace (Site d)) : stepMap 0 ω = ω := by
  funext x; simp [stepMap]

/-- The step on `L²(critFree d)`, `A ↦ A ∘ τ_b`. -/
noncomputable def stepL2 (hd : 2 < d) (b : Site d) :
    Lp ℂ 2 (critFree d) →ₗᵢ[ℂ] Lp ℂ 2 (critFree d) :=
  reflL2 (stepMap b) (measurePreserving_stepMap hd b)

theorem stepL2_stepL2 (hd : 2 < d) (b c : Site d) (f : Lp ℂ 2 (critFree d)) :
    stepL2 hd b (stepL2 hd c f) = stepL2 hd (b + c) f := by
  rw [stepL2, stepL2, reflL2_comp]
  refine reflL2_congr _ _ ?_ f
  funext ω; exact stepMap_stepMap c b ω |>.trans (by rw [add_comm])

theorem stepL2_zero (hd : 2 < d) (f : Lp ℂ 2 (critFree d)) : stepL2 hd 0 f = f := by
  rw [stepL2]
  have : (stepMap (0 : Site d)) = id := funext stepMap_zero
  rw [reflL2_congr _ (MeasurePreserving.id _) this]
  exact Lp.compMeasurePreserving_id_apply f

theorem iterate_stepL2 (hd : 2 < d) (b : Site d) (n : ℕ) (f : Lp ℂ 2 (critFree d)) :
    (⇑(stepL2 hd b))^[n] f = stepL2 hd ((n : ℤ) • b) f := by
  induction n generalizing f with
  | zero => simp [stepL2_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, stepL2_stepL2]
    congr 1; push_cast; rw [add_smul, one_smul, add_comm]

/-! ### Transfer-step data from a site reflection -/

section StepOfRP

variable (R₀ : SiteReflection d)

/-- The critical reflection-space hypotheses for the site plane through `A`. -/
instance fact_critical [hd : Fact (2 < d)] (A : Site d) :
    Fact ((∀ x, reflL2 (R₀.actAt A) (R₀.measurePreserving_actAt hd.out A)
        (reflL2 (R₀.actAt A) (R₀.measurePreserving_actAt hd.out A) x) = x) ∧
      IsRP (reflL2 (R₀.actAt A) (R₀.measurePreserving_actAt hd.out A))
        (halfL2 (critFree d) {x | 0 ≤ R₀.ℓ (x - A)})) :=
  ⟨⟨R₀.reflL2_actAt_involutive hd.out A, R₀.isRP_critical hd.out A⟩⟩

/-- **Transfer-step data from a site reflection** (generic). Hypotheses: `θ (y + b) = θ y - b`
(so `Θ_A τ_b Θ_A = τ_{-b}`), the height grows along `b` (so `τ_b` preserves the half), and
reflection positivity of the mirror `Θ_A ∘ τ_{-b}` on some `W ⊇ V`. -/
noncomputable def stepData_of_rp (hd : 2 < d) (A b : Site d)
    (hθb : ∀ y, R₀.θ (y + b) = R₀.θ y - b)
    (hb : ∀ x, 0 ≤ R₀.ℓ (x - A) → 0 ≤ R₀.ℓ (x + b - A))
    (Θ' : ConfigSpace (Site d) → ConfigSpace (Site d))
    (hΘ'm : MeasurePreserving Θ' (critFree d) (critFree d))
    (hΘ' : R₀.actAt A ∘ stepMap (-b) = Θ') (W : Submodule ℂ (Lp ℂ 2 (critFree d)))
    (hVW : halfL2 (critFree d) {x | 0 ≤ R₀.ℓ (x - A)} ≤ W) (hRP : IsRP (reflL2 Θ' hΘ'm) W) :
    StepData (reflL2 (R₀.actAt A) (R₀.measurePreserving_actAt hd A))
      (halfL2 (critFree d) {x | 0 ≤ R₀.ℓ (x - A)}) where
  U := stepL2 hd b
  U' := stepL2 hd (-b)
  U_U' x := by rw [stepL2_stepL2, add_neg_cancel, stepL2_zero]
  U'_U x := by rw [stepL2_stepL2, neg_add_cancel, stepL2_zero]
  refl_U x := by
    rw [stepL2, stepL2, reflL2_comp, reflL2_comp]
    refine reflL2_congr _ _ ?_ x
    funext ω x
    simp only [Function.comp_apply, stepMap, SiteReflection.actAt]
    congr 1
    rw [show x + b - A = (x - A) + b by abel, hθb]
    abel
  mapsTo a ha := by
    refine reflL2_mem_halfL2 _ (continuous_stepMap b) _ (fun ω ω' hω x hx => hω _ ?_) ha
    exact hb x hx
  pos a ha := by
    have h1 : ⟪reflL2 (R₀.actAt A) (R₀.measurePreserving_actAt hd A) a, stepL2 hd b a⟫ =
        ⟪stepL2 hd (-b) (reflL2 (R₀.actAt A) (R₀.measurePreserving_actAt hd A) a),
          stepL2 hd (-b) (stepL2 hd b a)⟫ := (LinearIsometry.inner_map_map _ _ _).symm
    rw [h1, stepL2_stepL2, neg_add_cancel, stepL2_zero, stepL2, reflL2_comp,
      reflL2_congr _ hΘ'm hΘ' a]
    exact hRP a (hVW ha)

end StepOfRP

/-! ### Axial steps: bond-plane positivity -/

lemma bondθ_measurePreserving (hd : 2 < d) (i : Fin d) (a : ℤ) :
    MeasurePreserving (bondActAt i a) (critFree d) (critFree d) := by
  have h1 := (coordRefl i).measurePreserving_actAt hd (Pi.single i a)
  have h2 := measurePreserving_stepMap hd (-(Pi.single i 1 : Site d))
  convert h2.comp h1 using 1
  funext ω x
  simp only [bondActAt, Function.comp_apply, stepMap, SiteReflection.actAt, bondθ, coordRefl]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk; simp [Function.update]; ring
  · simp [Function.update, hk]

lemma continuous_bondActAt (i : Fin d) (a : ℤ) : Continuous (bondActAt (d := d) i a) :=
  continuous_pi fun _ => continuous_apply _

/-- Bond-plane positivity in `L²` from `CriticalBondRP`. -/
theorem isRP_bond (hd : 2 < d) (hB : CriticalBondRP d) (i : Fin d) (a : ℤ) :
    IsRP (reflL2 (bondActAt i a) (bondθ_measurePreserving hd i a))
      (halfL2 (critFree d) {x | a < x i}) :=
  isRP_halfL2_of_real _ (continuous_bondActAt i a) _ _ (fun F hF => hB i a F hF)

/-- The reflection in the site plane `x_i = h`. -/
noncomputable abbrev axialR (hd : 2 < d) (i : Fin d) (h : ℤ) :
    Lp ℂ 2 (critFree d) →ₗᵢ[ℂ] Lp ℂ 2 (critFree d) :=
  reflL2 ((coordRefl i).actAt (Pi.single i h))
    ((coordRefl i).measurePreserving_actAt hd (Pi.single i h))

/-- The local variables of the closed half `x_i ≥ h`. -/
noncomputable abbrev axialV (i : Fin d) (h : ℤ) : Submodule ℂ (Lp ℂ 2 (critFree d)) :=
  halfL2 (critFree d) {x | 0 ≤ (coordRefl i).ℓ (x - Pi.single i h)}

/-- **The axial transfer step** `τ_{e_i}` above the site plane `x_i = h`, from bond-plane reflection
positivity in `x_i = h - 1/2` (Qiu: "This uses axial bond positivity for `d = 1`"). -/
noncomputable def axialStep (hd : 2 < d) (hB : CriticalBondRP d) (i : Fin d) (h : ℤ) :
    StepData (axialR hd i h) (axialV i h) :=
  stepData_of_rp (coordRefl i) hd (Pi.single i h) (Pi.single i 1)
    (fun y => by
      funext k; by_cases hk : k = i
      · subst hk; simp [coordRefl]; ring
      · simp [coordRefl, Function.update, hk])
    (fun x hx => by simp [coordRefl] at hx ⊢; omega)
    (bondActAt i (h - 1)) (bondθ_measurePreserving hd i (h - 1))
    (by
      funext ω x
      simp only [bondActAt, Function.comp_apply, stepMap, SiteReflection.actAt, bondθ, coordRefl]
      congr 1
      funext k
      by_cases hk : k = i
      · subst hk; simp [Function.update]; ring
      · simp [Function.update, hk])
    _ (halfL2_mono _ (fun x hx => by simp [coordRefl] at hx ⊢; omega)) (isRP_bond hd hB i (h - 1))

/-- **The face-diagonal transfer step** `τ_{e_i - e_j}` above the site plane `x_i - x_j = ℓ A`:
the new mirror is the site plane through `A - e_i` (Qiu: "For `d = 2` a step raises the height by
two and the new mirror is the site plane at `h - 1`"); unconditional. -/
noncomputable def diagStep (hd : 2 < d) {i j : Fin d} (hij : i ≠ j) (A : Site d) :
    StepData (reflL2 ((diagRefl hij).actAt A) ((diagRefl hij).measurePreserving_actAt hd A))
      (halfL2 (critFree d) {x | 0 ≤ (diagRefl hij).ℓ (x - A)}) :=
  stepData_of_rp (diagRefl hij) hd A (Pi.single i 1 - Pi.single j 1)
    (fun y => by
      funext k
      simp only [diagRefl, Function.comp_apply, Pi.add_apply, Pi.sub_apply]
      by_cases hki : k = i
      · subst hki; simp [hij, Ne.symm hij]; omega
      · by_cases hkj : k = j
        · subst hkj; simp [hij, Ne.symm hij]
        · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj])
    (fun x hx => by
      simp [diagRefl, hij, Ne.symm hij] at hx ⊢; omega)
    ((diagRefl hij).actAt (A - Pi.single i 1))
    ((diagRefl hij).measurePreserving_actAt hd (A - Pi.single i 1))
    (by
      funext ω x
      simp only [Function.comp_apply, stepMap, SiteReflection.actAt, diagRefl]
      congr 1
      funext k
      simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      by_cases hki : k = i
      · subst hki; simp [hij, Ne.symm hij]; ring
      · by_cases hkj : k = j
        · subst hkj; simp [Ne.symm hij]; ring
        · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj])
    _ (halfL2_mono _ (fun x hx => by
      simp [diagRefl, Ne.symm hij] at hx ⊢; omega))
    ((diagRefl hij).isRP_critical hd (A - Pi.single i 1))

/-! ### The mesh identity on the lattice -/

/-- **Qiu `eq:mesh`, axial case**: with `A = [τ_{-ℓ e_i} Θ_h a]`, `B = [τ_{-ℓ e_i} c]`,
`(A, T^m B) = ⟪τ_{ℓ e_i} a, τ_{(m - ℓ) e_i} c⟫`, given bond-plane positivity. -/
theorem axialStep_mesh (hd : 2 < d) (hB : CriticalBondRP d) (i : Fin d) (h : ℤ)
    (a c : Lp ℂ 2 (critFree d)) (ℓ m : ℕ)
    (ha : (⇑(axialStep hd hB i h).U')^[ℓ] (axialR hd i h a) ∈ axialV i h)
    (hc : (⇑(axialStep hd hB i h).U')^[ℓ] c ∈ axialV i h) :
    haveI : Fact (2 < d) := ⟨hd⟩
    ⟪((OSVec.mk (R := axialR hd i h) _ ha) :
          Completion (OSVec (axialR hd i h) (axialV i h))),
        ((axialStep hd hB i h).S ^ m) ((OSVec.mk (R := axialR hd i h) _ hc) :
          Completion (OSVec (axialR hd i h) (axialV i h)))⟫ =
      ⟪stepL2 hd ((ℓ : ℤ) • Pi.single i 1) a,
        stepL2 hd (((m : ℤ) - ℓ) • Pi.single i 1) c⟫ := by
  have : Fact (2 < d) := ⟨hd⟩
  rw [StepData.inner_S_pow_mk]
  change ⟪(⇑(stepL2 hd (Pi.single i 1)))^[ℓ] a,
    (⇑(stepL2 hd (Pi.single i 1)))^[m] ((⇑(stepL2 hd (-Pi.single i 1)))^[ℓ] c)⟫ = _
  rw [iterate_stepL2, iterate_stepL2, iterate_stepL2, stepL2_stepL2]
  congr 2
  rw [sub_smul, smul_neg, ← sub_eq_add_neg]

end StatMech.Ising.Scaling.TransferStepLattice
