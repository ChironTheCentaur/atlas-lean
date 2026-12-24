/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSCharts

/-!
# The Tangential Derivative Falls on the Tests (rung M4b)

Rung M4b of the operator model for `ShiftOrbitTests.eq_one_of_tests` (Z. Qiu, *Universal
rotational invariance of three-dimensional spin models*, arXiv:2612.26587, `angle.tex`,
`sec:odd` step (ii): "the displacement derivative falls on the tests").

* `IsMomentLimit.linear_slot`, `IsMomentLimit.zero_slot`: the limit moments are linear in each
  slot (`limit_linear_slot`).
* `GoodTests`, `CMono.of`: admissible test tuples and their monomials.
* `hvec_slot`: **slot linearity in the OS Hilbert space**,
  `[f with slot i = u + c v] = [f with slot i = u] + c [f with slot i = v]` (the difference is a
  null vector).
* `norm_hvec_sq_le`: a monomial with one small slot is a small vector,
  `‖[f]‖² ≤ Lip · sup |f_i|` (`IsMomentLimit.sub_le` against the moment with that slot zeroed).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open Finset Filter Topology UniformSpace Set
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Criticality StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.ReflectionSemigroup
open scoped ComplexConjugate NNReal

variable {d : ℕ}

/-! ## Slot linearity of the limit moments -/

lemma continuous_update {k : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ} {i : Fin k}
    (hf : ∀ j, j ≠ i → Continuous (f j)) {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) :
    ∀ j, Continuous (Function.update f i g j) := by
  intro j
  rcases eq_or_ne j i with rfl | hj
  · simpa using hg
  · rw [Function.update_of_ne hj]; exact hf j hj

/-- **The limit moments are linear in each slot.** -/
theorem IsMomentLimit.linear_slot {φ : ℕ → ℕ}
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {k : ℕ} (A : Fin k → ℕ) (hA : ∀ i, 1 ≤ A i) (f : Fin k → (Fin d → ℝ) → ℝ) (i : Fin k)
    (hf : ∀ j, j ≠ i → Continuous (f j)) (a b : ℝ) {g h : (Fin d → ℝ) → ℝ} (hg : Continuous g)
    (hh : Continuous h) :
    M k A (Function.update f i (a • g + b • h)) =
      a * M k A (Function.update f i g) + b * M k A (Function.update f i h) :=
  limit_linear_slot a b (hM k A _ (continuous_update hf hg) hA)
    (hM k A _ (continuous_update hf hh) hA)
    (hM k A _ (continuous_update hf ((hg.const_smul a).add (hh.const_smul b))) hA)

/-- A zero slot gives a zero limit moment. -/
theorem IsMomentLimit.zero_slot {φ : ℕ → ℕ}
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {k : ℕ} (A : Fin k → ℕ) (hA : ∀ i, 1 ≤ A i) (f : Fin k → (Fin d → ℝ) → ℝ) (i : Fin k)
    (hf : ∀ j, j ≠ i → Continuous (f j)) : M k A (Function.update f i 0) = 0 := by
  have h := hM.linear_slot A hA f i hf 0 0 (g := 0) (h := 0) continuous_const continuous_const
  simpa using h

/-! ## Admissible test tuples -/

variable {R : SiteReflection d} {ρ : RealReflection R}

/-- An admissible tuple of tests: continuous, compactly supported, in the positive half. -/
structure GoodTests (ρ : RealReflection R) {k : ℕ} (f : Fin k → (Fin d → ℝ) → ℝ) : Prop where
  cont : ∀ i, Continuous (f i)
  bdd : ∃ B : ℕ, ∀ i, SupportedIn (B : ℝ) (f i)
  supp : ∀ i z, f i z ≠ 0 → 0 ≤ ρ.L z

/-- The monomial of an admissible tuple. -/
def CMono.of {k : ℕ} (f : Fin k → (Fin d → ℝ) → ℝ) (h : GoodTests ρ f) : CMono ρ :=
  ⟨k, f, h.cont, h.bdd, h.supp⟩

open Classical in
theorem CMono.box_of_le {k : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ} (h : GoodTests ρ f) {B : ℕ}
    (hB : ∀ i, SupportedIn (B : ℝ) (f i)) : (CMono.of f h).box ≤ B + 1 := by
  have := Nat.find_min' (CMono.of f h).bdd hB
  unfold CMono.box
  omega

lemma append_update_right {α : Type*} {m k : ℕ} (u : Fin m → α) (f : Fin k → α) (i : Fin k)
    (w : α) : Fin.append u (Function.update f i w) =
      Function.update (Fin.append u f) (Fin.natAdd m i) w := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.append_left, Function.update_of_ne (fun h => by
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega), Fin.append_left]
  · rw [Fin.append_right]
    rcases eq_or_ne j i with rfl | hj
    · simp
    · rw [Function.update_of_ne hj, Function.update_of_ne (fun h => hj ((Fin.natAdd_inj _).1 h)),
        Fin.append_right]

/-! ## Slot linearity in the OS Hilbert space -/

variable {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ}

/-- The kernel with a common box `N` above both canonical boxes. -/
theorem cKernel_eq_box {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M)
    (F : ShiftFrame ρ) (a b : CMono ρ) {N : ℕ} (ha : a.box ≤ N) (hb : b.box ≤ N) :
    cKernel M ρ a b = M (a.k + b.k) (fun _ => N) (Fin.append (fun i => a.f i ∘ ρ.τ) b.f) := by
  refine hM.box_indep hφ (fun i => ?_) (cfg_one a b) (cfg_cont a b) (cfg_supp F.τbox a b)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]; exact ha
  · rw [Fin.append_right]; exact hb

/-- **Right slot linearity of the reflection kernel.** -/
theorem cKernel_slot {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M)
    (F : ShiftFrame ρ) (a : CMono ρ) {k : ℕ} (f : Fin k → (Fin d → ℝ) → ℝ) (i : Fin k)
    (u v : (Fin d → ℝ) → ℝ) (c : ℝ) (h0 : GoodTests ρ (Function.update f i (u + c • v)))
    (h1 : GoodTests ρ (Function.update f i u)) (h2 : GoodTests ρ (Function.update f i v)) :
    cKernel M ρ a (CMono.of _ h0) =
      cKernel M ρ a (CMono.of _ h1) + c * cKernel M ρ a (CMono.of _ h2) := by
  obtain ⟨N, hN⟩ : ∃ N, N = a.box + (CMono.of _ h0).box + (CMono.of _ h1).box +
      (CMono.of _ h2).box := ⟨_, rfl⟩
  rw [cKernel_eq_box hφ hM F a _ (N := N) (by omega) (by omega),
    cKernel_eq_box hφ hM F a _ (N := N) (by omega) (by omega),
    cKernel_eq_box hφ hM F a _ (N := N) (by omega) (by omega)]
  change M (a.k + k) _ (Fin.append _ (Function.update f i (u + c • v))) =
    M (a.k + k) _ (Fin.append _ (Function.update f i u)) +
      c * M (a.k + k) _ (Fin.append _ (Function.update f i v))
  simp only [append_update_right]
  have hu : u = Function.update f i u i := by simp
  have hcu : Continuous u := by simpa using h1.cont i
  have hcv : Continuous v := by simpa using h2.cont i
  have hb : ∀ j, j ≠ Fin.natAdd a.k i →
      Continuous (Fin.append (fun j => a.f j ∘ ρ.τ) f j) := by
    intro j hj
    refine Fin.addCases (motive := fun j => j ≠ Fin.natAdd a.k i →
      Continuous (Fin.append (fun j => a.f j ∘ ρ.τ) f j)) (fun j _ => ?_) (fun j hj => ?_) j hj
    · rw [Fin.append_left]; exact (a.cont j).comp ρ.cont
    · rw [Fin.append_right]
      have hji : j ≠ i := fun h => hj (by rw [h])
      have := h1.cont j
      rwa [Function.update_of_ne hji] at this
  have := hM.linear_slot (fun _ => N) (fun _ => a.one_le_box.trans (by omega)) _ _ hb 1 c hcu hcv
  rw [one_smul, one_mul] at this
  exact this

variable [Fact (IsPSDKernel (cKernel M ρ))]

/-- **Slot linearity in the OS Hilbert space**: the monomial vectors are linear in each slot. -/
theorem hvec_slot {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M)
    (F : ShiftFrame ρ) {k : ℕ} (f : Fin k → (Fin d → ℝ) → ℝ) (i : Fin k)
    (u v : (Fin d → ℝ) → ℝ) (c : ℝ) (h0 : GoodTests ρ (Function.update f i (u + c • v)))
    (h1 : GoodTests ρ (Function.update f i u)) (h2 : GoodTests ρ (Function.update f i v)) :
    hvec (K := cKernel M ρ) (CMono.of _ h0) =
      hvec (CMono.of _ h1) + (c : ℂ) • hvec (CMono.of _ h2) := by
  set D : KernelHilbert (cKernel M ρ) :=
    hvec (CMono.of _ h0) - (hvec (CMono.of _ h1) + (c : ℂ) • hvec (CMono.of _ h2))
  have hD : ∀ b : CMono ρ, @inner ℂ _ _ (hvec (K := cKernel M ρ) b) D = 0 := by
    intro b
    simp only [D, inner_sub_right, inner_add_right, inner_smul_right, inner_hvec,
      cKernel_slot hφ hM F b f i u v c h0 h1 h2]
    push_cast; ring
  have h00 : @inner ℂ _ _ D D = 0 := by
    conv_lhs => rw [show D = _ from rfl]
    rw [inner_sub_left, inner_add_left, inner_smul_left, hD, hD, hD]
    simp
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h00)

/-- **A monomial with one small slot is a small vector.** -/
theorem norm_hvec_sq_le (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (F : ShiftFrame ρ) {k : ℕ} (f : Fin k → (Fin d → ℝ) → ℝ)
    (hf : GoodTests ρ f) (i : Fin k) {N : ℕ} (hN : (CMono.of f hf).box ≤ N) {Mb ε : ℝ}
    (hε : 0 < ε) (hMb0 : 0 ≤ Mb) (hMb : ∀ j z, |f j z| ≤ Mb) (hi : ∀ z, |f i z| ≤ ε) :
    ‖hvec (K := cKernel M ρ) (CMono.of f hf)‖ ^ 2 ≤ momentLipConst d (k + k) (fun _ => N) Mb * ε := by
  have h1N : 1 ≤ N := (CMono.one_le_box _).trans hN
  rw [@norm_sq_eq_re_inner ℂ, inner_hvec]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  rw [cKernel_eq_box hφ hM F _ _ hN hN]
  change M (k + k) _ (Fin.append (fun j => f j ∘ ρ.τ) f) ≤ _
  set G := Fin.append (fun j => f j ∘ ρ.τ) f
  have hG : ∀ j, Continuous (G j) := cfg_cont (CMono.of f hf) (CMono.of f hf)
  have h0 : M (k + k) (fun _ => N) (Function.update G (Fin.natAdd k i) 0) = 0 :=
    hM.zero_slot _ (fun _ => h1N) G _ (fun j _ => hG j)
  have hsub := hM.sub_le hd hφ (fun _ => N) (fun _ => h1N) G (Function.update G (Fin.natAdd k i) 0)
    hG (continuous_update (fun j _ => hG j) continuous_const) hε (Mb := Mb) (fun j z => ?_)
    (fun j z => ?_) (fun j z => ?_)
  · rw [h0, sub_zero] at hsub
    exact (le_abs_self _).trans hsub
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [G, Fin.append_left, Function.comp_apply]; exact hMb j _
    · simp only [G, Fin.append_right]; exact hMb j z
  · rcases eq_or_ne j (Fin.natAdd k i) with rfl | hj
    · simpa using hMb0
    · rw [Function.update_of_ne hj]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [G, Fin.append_left, Function.comp_apply]; exact hMb j _
      · simp only [G, Fin.append_right]; exact hMb j z
  · rcases eq_or_ne j (Fin.natAdd k i) with rfl | hj
    · simp only [Function.update_self, Pi.zero_apply, sub_zero, G, Fin.append_right]
      exact hi z
    · rw [Function.update_of_ne hj, sub_self, abs_zero]; exact hε.le

end StatMech.Ising.Scaling.Transfer
