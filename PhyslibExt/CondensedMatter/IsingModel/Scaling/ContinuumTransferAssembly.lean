/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferLimit
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferRP

/-!
# Assembly of the Continuum Transfer

Rung T5 of the continuum transfer (Qiu, arXiv:2612.26587, `prop:transfer`, field part): the
subsequential limit moments of the critical Ising field on `ℤ^d`, `d ≥ 3`, form a continuum moment
field with all the hypotheses of Qiu's continuum theorem (`thm:intro`), stated at the level of
moments.

* `ContinuumMomentField d M`: a moment functional `M k A f` (order `k`, box radii `A i`, tests
  `f i`) that is linear in each test, symmetric in the slots, independent of the box radii,
  satisfies the even moment bound `M_{2m}(f,…,f) ≤ 2 (√(8 (8A+2)^d (2A+1)^d 2m) ‖f‖_∞)^{2m}`
  (Qiu's `‖X(f)‖_p ≤ C_K p ‖f‖_∞`, here with `√p`), is nonzero, is invariant under the cubic group
  and under real translations, and is reflection positive in the coordinate, diagonal and
  anti-diagonal planes through the origin. All statements are for continuous tests and radii `≥ 1`.
* `IsMomentLimit.continuumMomentField`: every moment limit along `φ → ∞` is such a field
  (rungs T1, T3, T4 and T5 part 1).
* `isingMoment_continuumMomentField`: the limit `isingMoment` along the subsequence of rung T2
  exists and is such a field. This is Qiu's `prop:transfer` (tightness, symmetries, positivity
  and nonvanishing pass to the limit) at `β_c`, at the level of moments.

What it does not give: a limiting random distribution (only its moments), and the axial bond-plane
positivity behind Qiu's `eq:defect` / `eq:rawdiff`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open MeasureTheory Filter Topology Finset
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ}

/-- The moment functional type: `M k A f` for order `k`, box radii `A`, tests `f`. -/
abbrev MomentFunctional (d : ℕ) := (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ

/-- **A continuum moment field** with the hypotheses of Qiu's continuum theorem. -/
structure ContinuumMomentField (d : ℕ) (M : MomentFunctional d) : Prop where
  linear : ∀ (k : ℕ) (A : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ) (i : Fin k)
    (a b : ℝ) (g h : (Fin d → ℝ) → ℝ), (∀ j, Continuous (f j)) → Continuous g → Continuous h →
    (∀ j, 1 ≤ A j) →
    M k A (Function.update f i (a • g + b • h)) =
      a * M k A (Function.update f i g) + b * M k A (Function.update f i h)
  perm : ∀ (k : ℕ) (A : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ) (σ : Equiv.Perm (Fin k)),
    (∀ j, Continuous (f j)) → (∀ j, 1 ≤ A j) → M k (A ∘ σ) (f ∘ σ) = M k A f
  box_indep : ∀ (k : ℕ) (A A' : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ),
    (∀ j, Continuous (f j)) → (∀ j, 1 ≤ A j) → (∀ j, A j ≤ A' j) →
    (∀ j, SupportedIn (A j : ℝ) (f j)) → M k A f = M k A' f
  moment_bound : ∀ (A m : ℕ) (f : (Fin d → ℝ) → ℝ) (K : ℝ), Continuous f → 1 ≤ A → 1 ≤ m →
    (∀ y, |f y| ≤ K) →
    M (2 * m) (fun _ => A) (fun _ => f) ≤
      2 * (Real.sqrt (8 * ((4 * (2 * A) + 2 : ℕ) : ℝ) ^ d * ((2 * A + 1 : ℕ) : ℝ) ^ d *
        ((2 * m : ℕ) : ℝ)) * K) ^ ((2 * m : ℕ) : ℝ)
  nonzero : ∀ (A : ℕ) (f : (Fin d → ℝ) → ℝ), Continuous f → 2 ≤ A → (∀ y, 0 ≤ f y) →
    (∀ y, (∀ i, |y i| ≤ 2) → f y = 1) → (2 : ℝ) ^ d ≤ M 2 (fun _ => A) (fun _ => f)
  signedPerm : ∀ (k : ℕ) (A : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ)
    (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ), (∀ j, Continuous (f j)) → (∀ j, 1 ≤ A j) →
    M k A (fun i => f i ∘ signedPermR σ s) = M k A f
  translate : ∀ (k : ℕ) (A : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ) (B C : ℝ)
    (y : Fin d → ℝ), (∀ j, Continuous (f j)) → 0 ≤ B → 0 ≤ C → (∀ i, SupportedIn B (f i)) →
    (∀ j, |y j| ≤ C) → (∀ i, B + C + 1 ≤ A i) → M k A (fun i z => f i (z - y)) = M k A f
  rp_coord : ∀ (i₀ : Fin d) (m : ℕ) (c : Fin m → ℝ) (kk : Fin m → ℕ)
    (A : (j : Fin m) → Fin (kk j) → ℕ) (F : (j : Fin m) → Fin (kk j) → (Fin d → ℝ) → ℝ),
    (∀ j i, 1 ≤ A j i) → (∀ j i, Continuous (F j i)) → (∀ j i z, F j i z ≠ 0 → 0 ≤ z i₀) →
    0 ≤ ∑ j, ∑ l, c j * c l * M (kk j + kk l) (Fin.append (A j) (A l))
      (Fin.append (fun i => F j i ∘ (coordReal i₀).τ) (F l))
  rp_diag : ∀ (i₀ j₀ : Fin d) (hij : i₀ ≠ j₀) (m : ℕ) (c : Fin m → ℝ) (kk : Fin m → ℕ)
    (A : (j : Fin m) → Fin (kk j) → ℕ) (F : (j : Fin m) → Fin (kk j) → (Fin d → ℝ) → ℝ),
    (∀ j i, 1 ≤ A j i) → (∀ j i, Continuous (F j i)) →
    (∀ j i z, F j i z ≠ 0 → 0 ≤ z i₀ - z j₀) →
    0 ≤ ∑ j, ∑ l, c j * c l * M (kk j + kk l) (Fin.append (A j) (A l))
      (Fin.append (fun i => F j i ∘ (diagReal hij).τ) (F l))
  rp_antiDiag : ∀ (i₀ j₀ : Fin d) (hij : i₀ ≠ j₀) (m : ℕ) (c : Fin m → ℝ) (kk : Fin m → ℕ)
    (A : (j : Fin m) → Fin (kk j) → ℕ) (F : (j : Fin m) → Fin (kk j) → (Fin d → ℝ) → ℝ),
    (∀ j i, 1 ≤ A j i) → (∀ j i, Continuous (F j i)) →
    (∀ j i z, F j i z ≠ 0 → 0 ≤ z i₀ + z j₀) →
    0 ≤ ∑ j, ∑ l, c j * c l * M (kk j + kk l) (Fin.append (A j) (A l))
      (Fin.append (fun i => F j i ∘ (antiDiagReal hij).τ) (F l))

lemma continuous_update {k : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ} (hf : ∀ j, Continuous (f j))
    (i : Fin k) {v : (Fin d → ℝ) → ℝ} (hv : Continuous v) :
    ∀ j, Continuous (Function.update f i v j) := fun j => by
  by_cases hj : j = i
  · subst hj; simpa using hv
  · simpa [Function.update_of_ne hj] using hf j

/-- **Every moment limit is a continuum moment field** (rungs T1, T3, T4, T5). -/
theorem IsMomentLimit.continuumMomentField (hd : 2 < d) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {M : MomentFunctional d} (hM : IsMomentLimit d φ M) :
    ContinuumMomentField d M where
  linear k A f i a b g h hf hg hh hA :=
    limit_linear_slot (φ := φ) a b (hM k A _ (continuous_update hf i hg) hA)
      (hM k A _ (continuous_update hf i hh) hA)
      (hM k A _ (continuous_update hf i ((hg.const_smul a).add (hh.const_smul b))) hA)
  perm k A f σ hf hA :=
    limit_perm (φ := φ) σ (hM k A f hf hA)
      (hM k (A ∘ σ) (f ∘ σ) (fun j => hf (σ j)) (fun j => hA (σ j)))
  box_indep k A A' f hf hA hAA hs :=
    limit_box_indep hφ hAA hs (hM k A f hf hA)
      (hM k A' f hf fun j => (hA j).trans (hAA j))
  moment_bound A m f K hf hA hm hK :=
    limit_even_moment_le hd hφ A hm hK (hM (2 * m) (fun _ => A) (fun _ => f) (fun _ => hf)
      fun _ => hA)
  nonzero A f hf hA hf0 hf1 :=
    limit_second_moment_ge hd hφ hA hf0 hf1
      (hM 2 (fun _ => A) (fun _ => f) (fun _ => hf) fun _ => by omega)
  signedPerm k A f σ s hf hA := hM.signedPerm_invariant A hA f hf σ s
  translate k A f B C y hf hB hC hs hy hA := hM.translate_invariant hd hφ A f hf hB hC hs y hy hA
  rp_coord i₀ m c kk A F hA hFc hF := hM.reflection_pos_coord hφ i₀ c kk A F hA hFc hF
  rp_diag i₀ j₀ hij m c kk A F hA hFc hF := hM.reflection_pos_diag hφ hij c kk A F hA hFc hF
  rp_antiDiag i₀ j₀ hij m c kk A F hA hFc hF :=
    hM.reflection_pos_antiDiag hφ hij c kk A F hA hFc hF

/-- The limit functional of rung T2 is a moment limit along `isingSubseq`. -/
theorem isMomentLimit_isingMoment [MomentScales d] (hd : 2 < d) :
    IsMomentLimit d (isingSubseq hd) (isingMoment hd) :=
  fun _ _ _ hf hA => tendsto_isingMoment hd hf hA

/-- **Qiu's `prop:transfer` at `β_c` (field part, moment form).** For the critical Ising model on
`ℤ^d`, `d ≥ 3`, and every sequence of scales along which the mixed test moments converge, the limit
moments form a continuum moment field: linear, symmetric, with Qiu's moment bound, nonzero,
invariant under translations and the cubic group, and reflection positive in the coordinate and
diagonal planes. -/
theorem isingMoment_continuumMomentField [MomentScales d] (hd : 2 < d) :
    ContinuumMomentField d (isingMoment hd) :=
  (isMomentLimit_isingMoment hd).continuumMomentField hd (tendsto_isingSubseq hd)

end StatMech.Ising.Scaling.Transfer
