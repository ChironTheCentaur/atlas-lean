/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RegularScale

/-!
# The Limit Moment Functional of the Critical Ising Field

Rung T5, part 1, of the continuum transfer (Qiu, arXiv:2612.26587, `prop:transfer`): the
properties of the subsequential limit moments that do not use symmetries or reflection
positivity. Write `fieldMoment d n k A f = ⟨∏_{i<k} Φ_n^{A i}(f i)⟩_{β_c}`, with `Φ_n^A` the
rescaled critical field on the box `Q_{A n}` (`latticeField`).

* `MomentScales d`: a strictly increasing sequence of scales along which all mixed test moments
  converge. It is the parameter of the whole development, passed as an instance argument; there is
  deliberately **no global instance**, so a theorem holds for every such sequence.
* `isingSubseq`, `isingMoment`, `tendsto_isingMoment`: the sequence of the given `MomentScales d`
  and the limit moment functional along it, defined with `limUnder`; it is the limit for continuous
  tests, `A i ≥ 1`.
* `spreadScales`: one such sequence, chosen among the spread scales (`SpreadScale`).
* `exists_momentScales_comp`: inside every sequence of scales tending to infinity there is one.
* The remaining statements hold for every limit along any `φ → ∞` (hypotheses of the form
  `Tendsto (fun n => fieldMoment d (φ n) k A f) atTop (𝓝 L)`):
  - `limit_even_moment_le`: `L_{2m}(f, …, f) ≤ 2 (√(8 (8A+2)^d (2A+1)^d 2m) ‖f‖_∞)^{2m}`, the
    moment form of Qiu's hypothesis `‖X(f)‖_p ≤ C_K p ‖f‖_∞` (here with `√p`);
  - `limit_second_moment_ge`: `L_2(f, f) ≥ 2^d` for `0 ≤ f`, `f = 1` on `[-2, 2]^d`: the limit is
    nonzero;
  - `limit_linear_slot`: the limit is linear in each test;
  - `limit_perm`: it is symmetric under permutations of the slots;
  - `limit_box_indep`: it does not depend on the box radii once each test is supported in its box.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open MeasureTheory Filter Topology Finset
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ}

/-- The mixed test moment `⟨∏_{i<k} Φ_n^{A i}(f i)⟩_{β_c}` of the rescaled critical field. -/
noncomputable def fieldMoment (d n k : ℕ) (A : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ ω, ∏ i, latticeField d (A i) n (f i) ω ∂(critFree d)

/-- **A sequence of scales along which the moments converge**: `φ` is strictly increasing, and for
every order `k`, all box radii `A i ≥ 1` and all continuous tests, `⟨∏_{i<k} Φ_{φ n}^{A i}(f i)⟩`
has a limit. This is the parameter of the limit theory (an instance argument, never a global
instance). -/
class _root_.StatMech.Ising.Scaling.MomentScales (d : ℕ) where
  /-- The scales. -/
  scale : ℕ → ℕ
  strictMono_scale : StrictMono scale
  exists_tendsto : ∀ k (A : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ),
    (∀ i, Continuous (f i)) → (∀ i, 1 ≤ A i) →
      ∃ L, Tendsto (fun n => fieldMoment d (scale n) k A f) atTop (𝓝 L)

/-- A sequence of moment scales chosen among the spread scales `2 χ_n ≤ χ_{4n}` (`SpreadScale`), so
that the limit moments do not vanish on separated tests. -/
@[instance_reducible]
noncomputable def spreadScales (hd : 2 < d) : MomentScales d where
  scale := (exists_subseq_ising_moments_tendsto_spread hd).choose
  strictMono_scale := (exists_subseq_ising_moments_tendsto_spread hd).choose_spec.1
  exists_tendsto := (exists_subseq_ising_moments_tendsto_spread hd).choose_spec.2.2

/-- Every scale of `spreadScales` is spread. -/
theorem spreadScale_spreadScales (hd : 2 < d) (n : ℕ) :
    SpreadScale d ((spreadScales hd).scale n) :=
  (exists_subseq_ising_moments_tendsto_spread hd).choose_spec.2.1 n

/-- **Moment scales exist inside every sequence of scales**: if `ψ → ∞`, some `ψ ∘ θ` with `θ → ∞`
is a sequence of moment scales. -/
theorem exists_momentScales_comp (hd : 2 < d) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    ∃ (s : MomentScales d) (θ : ℕ → ℕ), Tendsto θ atTop atTop ∧ ∀ n, s.scale n = ψ (θ n) := by
  obtain ⟨θ, hθ, hmono⟩ := strictMono_subseq_of_tendsto_atTop hψ
  obtain ⟨φ, hφ, hconv⟩ := exists_subseq_ising_moments_tendsto_comp hd hmono
  exact ⟨⟨fun n => ψ (θ (φ n)), hmono.comp hφ, hconv⟩, fun n => θ (φ n),
    (hθ.comp hφ).tendsto_atTop, fun _ => rfl⟩

/-- The scales of the given `MomentScales d`. -/
def isingSubseq [s : MomentScales d] (_hd : 2 < d) : ℕ → ℕ := s.scale

theorem strictMono_isingSubseq [s : MomentScales d] (hd : 2 < d) : StrictMono (isingSubseq hd) :=
  s.strictMono_scale

theorem tendsto_isingSubseq [MomentScales d] (hd : 2 < d) : Tendsto (isingSubseq hd) atTop atTop :=
  (strictMono_isingSubseq hd).tendsto_atTop

/-- **The limit moment functional** `M_k^A(f) = lim_n ⟨∏_{i<k} Φ_{φ n}^{A i}(f i)⟩`. -/
noncomputable def isingMoment [MomentScales d] (hd : 2 < d) (k : ℕ) (A : Fin k → ℕ)
    (f : Fin k → (Fin d → ℝ) → ℝ) : ℝ :=
  limUnder atTop fun n => fieldMoment d (isingSubseq hd n) k A f

theorem tendsto_isingMoment [s : MomentScales d] (hd : 2 < d) {k : ℕ} {A : Fin k → ℕ}
    {f : Fin k → (Fin d → ℝ) → ℝ} (hf : ∀ i, Continuous (f i)) (hA : ∀ i, 1 ≤ A i) :
    Tendsto (fun n => fieldMoment d (isingSubseq hd n) k A f) atTop
      (𝓝 (isingMoment hd k A f)) := by
  obtain ⟨L, hL⟩ := s.exists_tendsto k A f hf hA
  exact tendsto_nhds_limUnder ⟨L, hL⟩

lemma integrable_prod_latticeField {k : ℕ} (A : Fin k → ℕ) (n : ℕ)
    (f : Fin k → (Fin d → ℝ) → ℝ) :
    Integrable (fun ω => ∏ i, latticeField d (A i) n (f i) ω) (critFree d) :=
  freeState_integrable_of_continuous
    (continuous_finsetProd _ fun _ _ => continuous_latticeField _ _ _)

/-! ## The moment bound and the nonzero second moment in the limit -/

/-- **The limit satisfies Qiu's moment hypothesis** (even moments, `√p` form). -/
theorem limit_even_moment_le (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (A : ℕ)
    {m : ℕ} (hm : 1 ≤ m) {f : (Fin d → ℝ) → ℝ} {M : ℝ} (hM : ∀ y, |f y| ≤ M) {L : ℝ}
    (hL : Tendsto (fun n => fieldMoment d (φ n) (2 * m) (fun _ => A) (fun _ => f)) atTop
      (𝓝 L)) :
    L ≤ 2 * (Real.sqrt (8 * ((4 * (2 * A) + 2 : ℕ) : ℝ) ^ d * ((2 * A + 1 : ℕ) : ℝ) ^ d *
      ((2 * m : ℕ) : ℝ)) * M) ^ ((2 * m : ℕ) : ℝ) := by
  refine le_of_tendsto hL ?_
  filter_upwards [hφ.eventually_ge_atTop 2] with n hn
  have e : fieldMoment d (φ n) (2 * m) (fun _ => A) (fun _ => f) =
      ∫ ω, latticeField d A (φ n) f ω ^ (2 * m) ∂(critFree d) := by
    simp [fieldMoment, prod_const, card_univ, Fintype.card_fin]
  rw [e, integral_pow_eq_rpow]
  exact latticeField_moment_le hd A hn hM (Nat.cast_pos.mpr (by omega))

/-- **Every limit is nonzero.** -/
theorem limit_second_moment_ge (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {A : ℕ}
    (hA : 2 ≤ A) {f : (Fin d → ℝ) → ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hf1 : ∀ y, (∀ i, |y i| ≤ 2) → f y = 1) {L : ℝ}
    (hL : Tendsto (fun n => fieldMoment d (φ n) 2 (fun _ => A) (fun _ => f)) atTop (𝓝 L)) :
    (2 : ℝ) ^ d ≤ L := by
  refine ge_of_tendsto hL ?_
  filter_upwards [hφ.eventually_ge_atTop 1] with n hn
  have e : fieldMoment d (φ n) 2 (fun _ => A) (fun _ => f) =
      ∫ ω, latticeField d A (φ n) f ω ^ 2 ∂(critFree d) := by
    simp [fieldMoment, prod_const, card_univ, Fintype.card_fin]
  rw [e]
  exact latticeField_sq_ge hd hA hn hf0 hf1

/-! ## Algebraic properties of the limit -/

/-- The lattice moments are linear in each slot. -/
theorem fieldMoment_linear_slot (n k : ℕ) (A : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ)
    (i : Fin k) (a b : ℝ) (g h : (Fin d → ℝ) → ℝ) :
    fieldMoment d n k A (Function.update f i (a • g + b • h)) =
      a * fieldMoment d n k A (Function.update f i g) +
        b * fieldMoment d n k A (Function.update f i h) := by
  have hprod : ∀ v : (Fin d → ℝ) → ℝ, ∀ ω,
      ∏ j, latticeField d (A j) n (Function.update f i v j) ω =
        latticeField d (A i) n v ω * ∏ j ∈ univ.erase i, latticeField d (A j) n (f j) ω := by
    intro v ω
    rw [← mul_prod_erase univ _ (mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  set P : ConfigSpace (Site d) → ℝ := fun ω => ∏ j ∈ univ.erase i, latticeField d (A j) n (f j) ω
  have hP : Continuous P := continuous_finsetProd _ fun j _ => continuous_latticeField _ _ _
  have ig : Integrable (fun ω => latticeField d (A i) n g ω * P ω) (critFree d) :=
    freeState_integrable_of_continuous ((continuous_latticeField _ _ _).mul hP)
  have ih : Integrable (fun ω => latticeField d (A i) n h ω * P ω) (critFree d) :=
    freeState_integrable_of_continuous ((continuous_latticeField _ _ _).mul hP)
  simp only [fieldMoment, hprod]
  simp_rw [latticeField_add, latticeField_smul, add_mul, mul_assoc]
  rw [integral_add (ig.const_mul a) (ih.const_mul b), integral_const_mul, integral_const_mul]

/-- **The limit is linear in each test.** -/
theorem limit_linear_slot {φ : ℕ → ℕ} {k : ℕ} {A : Fin k → ℕ} {f : Fin k → (Fin d → ℝ) → ℝ}
    {i : Fin k} (a b : ℝ) {g h : (Fin d → ℝ) → ℝ} {Lg Lh L : ℝ}
    (hg : Tendsto (fun n => fieldMoment d (φ n) k A (Function.update f i g)) atTop (𝓝 Lg))
    (hh : Tendsto (fun n => fieldMoment d (φ n) k A (Function.update f i h)) atTop (𝓝 Lh))
    (hL : Tendsto (fun n => fieldMoment d (φ n) k A (Function.update f i (a • g + b • h)))
      atTop (𝓝 L)) :
    L = a * Lg + b * Lh := by
  refine tendsto_nhds_unique hL ?_
  simp_rw [fieldMoment_linear_slot]
  exact (hg.const_mul a).add (hh.const_mul b)

/-- The lattice moments are symmetric under permutations of the slots. -/
theorem fieldMoment_perm (n k : ℕ) (A : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ)
    (σ : Equiv.Perm (Fin k)) :
    fieldMoment d n k (A ∘ σ) (f ∘ σ) = fieldMoment d n k A f := by
  simp only [fieldMoment, Function.comp_apply]
  congr 1; funext ω
  exact Equiv.prod_comp σ (fun i => latticeField d (A i) n (f i) ω)

/-- **The limit is symmetric under permutations of the slots.** -/
theorem limit_perm {φ : ℕ → ℕ} {k : ℕ} {A : Fin k → ℕ} {f : Fin k → (Fin d → ℝ) → ℝ}
    (σ : Equiv.Perm (Fin k)) {L L' : ℝ}
    (hL : Tendsto (fun n => fieldMoment d (φ n) k A f) atTop (𝓝 L))
    (hL' : Tendsto (fun n => fieldMoment d (φ n) k (A ∘ σ) (f ∘ σ)) atTop (𝓝 L')) :
    L' = L := by
  simp_rw [fieldMoment_perm] at hL'
  exact tendsto_nhds_unique hL' hL

/-- The lattice moments do not depend on the box radii once each test is supported in its box. -/
theorem fieldMoment_box_indep {n k : ℕ} (hn : 1 ≤ n) {A A' : Fin k → ℕ} (hAA : ∀ i, A i ≤ A' i)
    {f : Fin k → (Fin d → ℝ) → ℝ} (hf : ∀ i, SupportedIn (A i : ℝ) (f i)) :
    fieldMoment d n k A f = fieldMoment d n k A' f := by
  simp only [fieldMoment]
  congr 1; funext ω
  exact prod_congr rfl fun i _ => latticeField_eq_of_le (hAA i) hn (hf i) ω

/-- **The limit does not depend on the box radii.** -/
theorem limit_box_indep {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {k : ℕ} {A A' : Fin k → ℕ}
    (hAA : ∀ i, A i ≤ A' i) {f : Fin k → (Fin d → ℝ) → ℝ}
    (hf : ∀ i, SupportedIn (A i : ℝ) (f i)) {L L' : ℝ}
    (hL : Tendsto (fun n => fieldMoment d (φ n) k A f) atTop (𝓝 L))
    (hL' : Tendsto (fun n => fieldMoment d (φ n) k A' f) atTop (𝓝 L')) :
    L = L' := by
  refine tendsto_nhds_unique hL (hL'.congr' ?_)
  filter_upwards [hφ.eventually_ge_atTop 1] with n hn
  exact (fieldMoment_box_indep hn hAA hf).symm

end StatMech.Ising.Scaling.Transfer
