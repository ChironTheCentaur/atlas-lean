/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferSymmetry

/-!
# Reflection Positivity of the Critical Ising Field Passes to Continuum Limits

Rung T4 of the continuum transfer in Z. Qiu's Proposition `prop:transfer` (arXiv:2612.26587,
`transfer.tex`). For a site reflection `R` through the origin with real-space action `τ` and
half-space `{L ≥ 0}` (`RealReflection R`), and polynomial observables
`P_j = ∏_i Φ(F_{j,i})` of the rescaled critical field with tests supported in `{L ≥ 0}`, the
reflection form is positive semidefinite:

`0 ≤ ∑_{j,l} c_j c_l ⟨∏_i Φ(F_{j,i} ∘ τ) ∏_i Φ(F_{l,i})⟩`.

* `latticeMoment_reflection_pos`: the lattice form at every scale `n ≥ 1`, from
  `SiteReflection.freeState_refl_nonneg` (rung 3a, PR #1038) applied to
  `P = ∑_j c_j ∏_i Φ_n(F_{j,i})`, which depends only on the spins in the closed half
  `{ℓ ≥ 0}`; the reflected field is `Φ_n(f)(Θω) = Φ_n(f ∘ τ)(ω)` (`latticeField_act`).
* `IsMomentLimit.reflection_pos`: the same form for every moment limit `M` (rung T2's shape):
  the limit moment functional is reflection positive.
* Instances `coordReal i` (mirror `x_i = 0`), `diagReal` (`x_i = x_j`) and `antiDiagReal`
  (`x_i = -x_j`), giving `IsMomentLimit.reflection_pos_coord`, `..._diag`, `..._antiDiag`.
  Mirrors not through the origin follow from these and `IsMomentLimit.translate_invariant`.

The mixed moment of the pair `(j, l)` is written in rung T2's form
`∫ ∏_{i : Fin (k_j + k_l)} Φ^{A' i}(f' i)` with `A' = Fin.append (A j) (A l)` and
`f' = Fin.append (F j · ∘ τ) (F l)`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open Finset MeasureTheory Filter Topology
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Criticality StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ}

/-- Real-space data of a site reflection through the origin: its action `τ` on `ℝ^d`, compatible
with every rescaling, and a functional `L` whose half-space `{L ≥ 0}` sits over `{ℓ ≥ 0}`. -/
structure RealReflection (R : SiteReflection d) where
  /-- The reflection of `ℝ^d`. -/
  τ : (Fin d → ℝ) → (Fin d → ℝ)
  /-- The signed height over the mirror. -/
  L : (Fin d → ℝ) → ℝ
  cont : Continuous τ
  scale : ∀ n x, scalePt n (R.θ x) = τ (scalePt n x)
  half : ∀ n, 1 ≤ n → ∀ x, 0 ≤ L (scalePt n x) → 0 ≤ R.ℓ x

lemma abs_le_natCast_iff {a : ℤ} {m : ℕ} : |a| ≤ m ↔ a.natAbs ≤ m := by
  rw [Int.abs_eq_natAbs]; omega

lemma theta_mem_symBox (R : SiteReflection d) {m : ℕ} {x : Site d}
    (hx : x ∈ symBox d m) : R.θ x ∈ symBox d m := by
  have hb : x ∈ box d m := by
    rw [mem_box]; intro i; exact abs_le_natCast_iff.mp ((mem_symBox.mp hx) i)
  have := R.mem_box m x hb
  rw [mem_box] at this
  rw [mem_symBox]; intro i; exact abs_le_natCast_iff.mpr (this i)

/-- The reflected field: `Φ_n(f)(Θω) = Φ_n(f ∘ τ)(ω)`. -/
theorem latticeField_act {R : SiteReflection d} (ρ : RealReflection R) (A n : ℕ)
    (f : (Fin d → ℝ) → ℝ) (ω : ConfigSpace (Site d)) :
    latticeField d A n f (R.act ω) = latticeField d A n (f ∘ ρ.τ) ω := by
  unfold latticeField rescaledSum latticeWeighted testWeights
  congr 1
  refine sum_nbij' R.θ R.θ (fun x hx => theta_mem_symBox R hx) (fun x hx => theta_mem_symBox R hx)
    (fun x _ => R.invol x) (fun x _ => R.invol x) (fun x _ => ?_)
  have hs : spin (R.act ω) x = spin ω (R.θ x) := rfl
  rw [hs, Function.comp_apply, ← ρ.scale, R.invol]

/-- A field with test supported in `{L ≥ 0}` depends only on the spins in `{ℓ ≥ 0}`. -/
lemma latticeField_dependsOnHalf {R : SiteReflection d} (ρ : RealReflection R) (A : ℕ)
    {n : ℕ} (hn : 1 ≤ n) {f : (Fin d → ℝ) → ℝ} (hf : ∀ z, f z ≠ 0 → 0 ≤ ρ.L z) :
    R.DependsOnHalf (latticeField d A n f) := by
  intro ω ω' h
  unfold latticeField rescaledSum latticeWeighted testWeights
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : f (scalePt n x) = 0
  · rw [hx, zero_mul, zero_mul]
  · have hs : spin ω x = spin ω' x := by
      unfold spin; rw [h x (ρ.half n hn x (hf _ hx))]
    rw [hs]

lemma dependsOn_prod {S : Set (Site d)} {k : ℕ} {G : Fin k → ConfigSpace (Site d) → ℝ}
    (hG : ∀ i, LatticeReflection.DependsOn S (G i)) : LatticeReflection.DependsOn S (fun ω => ∏ i, G i ω) := fun ω ω' h =>
  prod_congr rfl fun i _ => hG i ω ω' h

lemma dependsOn_sum {S : Set (Site d)} {m : ℕ} {G : Fin m → ConfigSpace (Site d) → ℝ}
    (hG : ∀ j, LatticeReflection.DependsOn S (G j)) : LatticeReflection.DependsOn S (fun ω => ∑ j, G j ω) := fun ω ω' h =>
  sum_congr rfl fun j _ => hG j ω ω' h

lemma prod_append_latticeField {k₁ k₂ n : ℕ} (A₁ : Fin k₁ → ℕ) (A₂ : Fin k₂ → ℕ)
    (f₁ : Fin k₁ → (Fin d → ℝ) → ℝ) (f₂ : Fin k₂ → (Fin d → ℝ) → ℝ) (ω : ConfigSpace (Site d)) :
    ∏ i : Fin (k₁ + k₂), latticeField d (Fin.append A₁ A₂ i) n (Fin.append f₁ f₂ i) ω =
      (∏ i, latticeField d (A₁ i) n (f₁ i) ω) * ∏ i, latticeField d (A₂ i) n (f₂ i) ω := by
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- **Lattice reflection positivity of the field moments**, every `n ≥ 1`. -/
theorem latticeMoment_reflection_pos {R : SiteReflection d} (ρ : RealReflection R) {n : ℕ}
    (hn : 1 ≤ n) {m : ℕ} (c : Fin m → ℝ) (kk : Fin m → ℕ) (A : (j : Fin m) → Fin (kk j) → ℕ)
    (F : (j : Fin m) → Fin (kk j) → (Fin d → ℝ) → ℝ)
    (hF : ∀ j i z, F j i z ≠ 0 → 0 ≤ ρ.L z) :
    0 ≤ ∑ j, ∑ l, c j * c l * ∫ ω, ∏ i : Fin (kk j + kk l),
      latticeField d (Fin.append (A j) (A l) i) n
        (Fin.append (fun i => F j i ∘ ρ.τ) (F l) i) ω ∂(critFree d) := by
  set P : ConfigSpace (Site d) → ℝ :=
    fun ω => ∑ j, c j * ∏ i, latticeField d (A j i) n (F j i) ω with hPdef
  have hPc : Continuous P := continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_prod_latticeField _ _)
  have hPh : R.DependsOnHalf P := dependsOn_sum fun j ω ω' h => by
    have := dependsOn_prod (fun i => latticeField_dependsOnHalf ρ (A j i) hn (hF j i)) ω ω' h
    simp only at this
    rw [this]
  have hpos := R.freeState_refl_nonneg (Ising.betaC d) 0
    (BoundedContinuousFunction.mkOfCompact ⟨P, hPc⟩) hPh
  have hterm : ∀ j l, Continuous fun ω => c j * c l * ∏ i : Fin (kk j + kk l),
      latticeField d (Fin.append (A j) (A l) i) n
        (Fin.append (fun i => F j i ∘ ρ.τ) (F l) i) ω := fun j l =>
    continuous_const.mul (continuous_prod_latticeField _ _)
  have hpt : ∀ ω, BoundedContinuousFunction.mkOfCompact ⟨P, hPc⟩ (R.act ω) *
      BoundedContinuousFunction.mkOfCompact ⟨P, hPc⟩ ω =
      ∑ j, ∑ l, c j * c l * ∏ i : Fin (kk j + kk l),
        latticeField d (Fin.append (A j) (A l) i) n
          (Fin.append (fun i => F j i ∘ ρ.τ) (F l) i) ω := by
    intro ω
    simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, hPdef,
      latticeField_act ρ, prod_append_latticeField, sum_mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    simp only [Function.comp_def]
    ring
  simp_rw [hpt] at hpos
  rw [integral_finsetSum _ (fun j _ => integrable_of_continuous
    (continuous_finsetSum _ fun l _ => hterm j l))] at hpos
  simp_rw [integral_finsetSum _ (fun l _ => integrable_of_continuous (hterm _ l)),
    integral_const_mul] at hpos
  exact hpos

lemma continuous_append {k₁ k₂ : ℕ} {f₁ : Fin k₁ → (Fin d → ℝ) → ℝ}
    {f₂ : Fin k₂ → (Fin d → ℝ) → ℝ} (h₁ : ∀ i, Continuous (f₁ i)) (h₂ : ∀ i, Continuous (f₂ i)) :
    ∀ i, Continuous (Fin.append f₁ f₂ i) := fun i => by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]; exact h₁ i
  · rw [Fin.append_right]; exact h₂ i

lemma append_ge_one {k₁ k₂ : ℕ} {A₁ : Fin k₁ → ℕ} {A₂ : Fin k₂ → ℕ} (h₁ : ∀ i, 1 ≤ A₁ i)
    (h₂ : ∀ i, 1 ≤ A₂ i) : ∀ i, 1 ≤ Fin.append A₁ A₂ i := fun i => by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]; exact h₁ i
  · rw [Fin.append_right]; exact h₂ i

/-- **Reflection positivity passes to the limit**: every moment limit `M` of the critical field
gives a positive semidefinite reflection form on polynomial observables supported in
`{L ≥ 0}`. -/
theorem IsMomentLimit.reflection_pos {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {R : SiteReflection d} (ρ : RealReflection R) {m : ℕ} (c : Fin m → ℝ) (kk : Fin m → ℕ)
    (A : (j : Fin m) → Fin (kk j) → ℕ) (F : (j : Fin m) → Fin (kk j) → (Fin d → ℝ) → ℝ)
    (hA : ∀ j i, 1 ≤ A j i) (hFc : ∀ j i, Continuous (F j i)) (hF : ∀ j i z, F j i z ≠ 0 → 0 ≤ ρ.L z) :
    0 ≤ ∑ j, ∑ l, c j * c l * M (kk j + kk l) (Fin.append (A j) (A l))
      (Fin.append (fun i => F j i ∘ ρ.τ) (F l)) := by
  have hlim := tendsto_finsetSum (univ : Finset (Fin m)) fun j _ =>
    tendsto_finsetSum (univ : Finset (Fin m)) fun l _ =>
      (hM (kk j + kk l) (Fin.append (A j) (A l)) (Fin.append (fun i => F j i ∘ ρ.τ) (F l))
        (continuous_append (fun i => (hFc j i).comp ρ.cont) (hFc l))
        (append_ge_one (hA j) (hA l))).const_mul (c j * c l)
  refine ge_of_tendsto hlim ?_
  filter_upwards [hφ.eventually_ge_atTop 1] with t ht
  exact latticeMoment_reflection_pos ρ ht c kk A F hF

/-! ## The coordinate and face-diagonal mirrors through the origin -/

/-- Mirror `x_i = 0`: `τ z = z` with `z_i ↦ -z_i`, `L z = z_i`. -/
noncomputable def coordReal (i : Fin d) : RealReflection (LatticeReflection.coordRefl i) where
  τ z := fun k => (if k = i then -1 else 1) * z k
  L z := z i
  cont := continuous_pi fun k => continuous_const.mul (continuous_apply k)
  scale n x := by
    funext k
    by_cases h : k = i
    · subst h; simp [scalePt, LatticeReflection.coordRefl, neg_div]
    · simp [scalePt, LatticeReflection.coordRefl, Function.update, h]
  half n hn x hx := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ x i := by
      have := mul_nonneg hnpos.le hx
      simp only [scalePt] at this
      rwa [mul_div_cancel₀ _ hnpos.ne'] at this
    exact_mod_cast this

/-- Mirror `x_i = x_j`: swap the two coordinates, `L z = z_i - z_j`. -/
noncomputable def diagReal {i j : Fin d} (hij : i ≠ j) : RealReflection (LatticeReflection.diagRefl hij) where
  τ z := z ∘ Equiv.swap i j
  L z := z i - z j
  cont := continuous_pi fun k => continuous_apply _
  scale n x := by funext k; rfl
  half n hn x hx := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ x i - x j := by
      have := mul_nonneg hnpos.le hx
      simp only [scalePt, ← sub_div] at this
      rwa [mul_div_cancel₀ _ hnpos.ne'] at this
    change 0 ≤ x i - x j
    exact_mod_cast this

/-- Mirror `x_i = -x_j`: `(z_i, z_j) ↦ (-z_j, -z_i)`, `L z = z_i + z_j`. -/
noncomputable def antiDiagReal {i j : Fin d} (hij : i ≠ j) :
    RealReflection (LatticeReflection.antiDiagRefl hij) where
  τ z := fun k => (if k = i ∨ k = j then -1 else 1) * z (Equiv.swap i j k)
  L z := z i + z j
  cont := continuous_pi fun k => continuous_const.mul (continuous_apply _)
  scale n x := by
    funext k
    by_cases h : k = i ∨ k = j
    · simp [scalePt, LatticeReflection.antiDiagRefl, h, neg_div]
    · simp [scalePt, LatticeReflection.antiDiagRefl, h]
  half n hn x hx := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ x i + x j := by
      have := mul_nonneg hnpos.le hx
      simp only [scalePt, ← add_div] at this
      rwa [mul_div_cancel₀ _ hnpos.ne'] at this
    change 0 ≤ x i + x j
    exact_mod_cast this

/-- **RP of every moment limit in the coordinate mirror `x_i = 0`.** -/
theorem IsMomentLimit.reflection_pos_coord {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    (i₀ : Fin d) {m : ℕ} (c : Fin m → ℝ) (kk : Fin m → ℕ)
    (A : (j : Fin m) → Fin (kk j) → ℕ) (F : (j : Fin m) → Fin (kk j) → (Fin d → ℝ) → ℝ)
    (hA : ∀ j i, 1 ≤ A j i) (hFc : ∀ j i, Continuous (F j i)) (hF : ∀ j i z, F j i z ≠ 0 → 0 ≤ z i₀) :
    0 ≤ ∑ j, ∑ l, c j * c l * M (kk j + kk l) (Fin.append (A j) (A l))
      (Fin.append (fun i => F j i ∘ (coordReal i₀).τ) (F l)) :=
  hM.reflection_pos hφ (coordReal i₀) c kk A F hA hFc hF

/-- **RP of every moment limit in the diagonal mirror `x_i = x_j`.** -/
theorem IsMomentLimit.reflection_pos_diag {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {i₀ j₀ : Fin d} (hij : i₀ ≠ j₀) {m : ℕ} (c : Fin m → ℝ) (kk : Fin m → ℕ)
    (A : (j : Fin m) → Fin (kk j) → ℕ) (F : (j : Fin m) → Fin (kk j) → (Fin d → ℝ) → ℝ)
    (hA : ∀ j i, 1 ≤ A j i) (hFc : ∀ j i, Continuous (F j i)) (hF : ∀ j i z, F j i z ≠ 0 → 0 ≤ z i₀ - z j₀) :
    0 ≤ ∑ j, ∑ l, c j * c l * M (kk j + kk l) (Fin.append (A j) (A l))
      (Fin.append (fun i => F j i ∘ (diagReal hij).τ) (F l)) :=
  hM.reflection_pos hφ (diagReal hij) c kk A F hA hFc hF

/-- **RP of every moment limit in the anti-diagonal mirror `x_i = -x_j`.** -/
theorem IsMomentLimit.reflection_pos_antiDiag {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {i₀ j₀ : Fin d} (hij : i₀ ≠ j₀) {m : ℕ} (c : Fin m → ℝ) (kk : Fin m → ℕ)
    (A : (j : Fin m) → Fin (kk j) → ℕ) (F : (j : Fin m) → Fin (kk j) → (Fin d → ℝ) → ℝ)
    (hA : ∀ j i, 1 ≤ A j i) (hFc : ∀ j i, Continuous (F j i)) (hF : ∀ j i z, F j i z ≠ 0 → 0 ≤ z i₀ + z j₀) :
    0 ≤ ∑ j, ∑ l, c j * c l * M (kk j + kk l) (Fin.append (A j) (A l))
      (Fin.append (fun i => F j i ∘ (antiDiagReal hij).τ) (F l)) :=
  hM.reflection_pos hφ (antiDiagReal hij) c kk A F hA hFc hF

end StatMech.Ising.Scaling.Transfer
