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

lemma continuous_update_of_ne {k : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ} {i : Fin k}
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
  limit_linear_slot a b (hM k A _ (continuous_update_of_ne hf hg) hA)
    (hM k A _ (continuous_update_of_ne hf hh) hA)
    (hM k A _ (continuous_update_of_ne hf ((hg.const_smul a).add (hh.const_smul b))) hA)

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
    ‖hvec (K := cKernel M ρ) (CMono.of f hf)‖ ^ 2 ≤
      momentLipConst d (k + k) (fun _ => N) Mb * ε := by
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
    hG (continuous_update_of_ne (fun j _ => hG j) continuous_const) hε (Mb := Mb) (fun j z => ?_)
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

/-! ## Admissible single tests -/

/-- An admissible single test with support radius `B`. -/
structure GoodT (ρ : RealReflection R) (B : ℕ) (w : (Fin d → ℝ) → ℝ) : Prop where
  cont : Continuous w
  supp : SupportedIn (B : ℝ) w
  pos : ∀ z, w z ≠ 0 → 0 ≤ ρ.L z

omit [Fact (IsPSDKernel (cKernel M ρ))] in
theorem GoodT.tests {k B : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ} (h : ∀ j, GoodT ρ B (f j)) :
    GoodTests ρ f :=
  ⟨fun j => (h j).cont, ⟨B, fun j => (h j).supp⟩, fun j => (h j).pos⟩

omit [Fact (IsPSDKernel (cKernel M ρ))] in
theorem GoodT.box_le {k B : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ} (h : ∀ j, GoodT ρ B (f j)) :
    (CMono.of f (GoodT.tests h)).box ≤ B + 1 :=
  CMono.box_of_le _ fun j => (h j).supp

omit [Fact (IsPSDKernel (cKernel M ρ))] in
theorem GoodT.sub {B : ℕ} {u v : (Fin d → ℝ) → ℝ} (hu : GoodT ρ B u) (hv : GoodT ρ B v) :
    GoodT ρ B (u - v) where
  cont := hu.cont.sub hv.cont
  supp z hz := by
    by_cases h : u z = 0
    · exact hv.supp z (fun h' => hz (by simp [h, h']))
    · exact hu.supp z h
  pos z hz := by
    by_cases h : u z = 0
    · exact hv.pos z (fun h' => hz (by simp [h, h']))
    · exact hu.pos z h

omit [Fact (IsPSDKernel (cKernel M ρ))] in
theorem GoodT.add {B : ℕ} {u v : (Fin d → ℝ) → ℝ} (hu : GoodT ρ B u) (hv : GoodT ρ B v) :
    GoodT ρ B (u + v) where
  cont := hu.cont.add hv.cont
  supp z hz := by
    by_cases h : u z = 0
    · exact hv.supp z (fun h' => hz (by simp [h, h']))
    · exact hu.supp z h
  pos z hz := by
    by_cases h : u z = 0
    · exact hv.pos z (fun h' => hz (by simp [h, h']))
    · exact hu.pos z h

omit [Fact (IsPSDKernel (cKernel M ρ))] in
theorem GoodT.smul {B : ℕ} {u : (Fin d → ℝ) → ℝ} (hu : GoodT ρ B u) (c : ℝ) :
    GoodT ρ B (c • u) where
  cont := hu.cont.const_smul c
  supp z hz := hu.supp z (fun h => hz (by simp [h]))
  pos z hz := hu.pos z (fun h => hz (by simp [h]))

omit [Fact (IsPSDKernel (cKernel M ρ))] in
theorem GoodT.update {k B : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ} (h : ∀ j, GoodT ρ B (f j))
    (i : Fin k) {w : (Fin d → ℝ) → ℝ} (hw : GoodT ρ B w) :
    ∀ j, GoodT ρ B (Function.update f i w j) := by
  intro j
  rcases eq_or_ne j i with rfl | hj
  · simpa using hw
  · rw [Function.update_of_ne hj]; exact h j

omit [Fact (IsPSDKernel (cKernel M ρ))] in
/-- A tangential translate by `|t| ≤ 1` stays admissible, with the radius grown by `⌈∑|m_j|⌉`. -/
theorem GoodT.tshift (F : ShiftFrame ρ) {B : ℕ} {w : (Fin d → ℝ) → ℝ} (hw : GoodT ρ B w) {t : ℝ}
    (ht : |t| ≤ 1) : GoodT ρ (B + ⌈∑ j, |F.m j|⌉₊) (fun z => w (z - t • F.m)) where
  cont := hw.cont.comp (continuous_id.sub continuous_const)
  supp := by
    refine (supportedIn_translate hw.supp (t • F.m)).mono ?_
    have h1 : ∑ j, |(t • F.m) j| ≤ ∑ j, |F.m j| := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ht
    have h2 := Nat.le_ceil (∑ j, |F.m j|)
    push_cast
    linarith
  pos z hz := by
    have := hw.pos _ hz
    have h := F.Lm (z - t • F.m) t
    rw [sub_add_cancel] at h
    rwa [h]

omit [Fact (IsPSDKernel (cKernel M ρ))] in
theorem GoodT.mono {B B' : ℕ} {w : (Fin d → ℝ) → ℝ} (hw : GoodT ρ B w) (hB : B ≤ B') :
    GoodT ρ B' w :=
  ⟨hw.cont, hw.supp.mono (by exact_mod_cast hB), hw.pos⟩

theorem hvec_of_congr {k : ℕ} {f f' : Fin k → (Fin d → ℝ) → ℝ} (h : f = f') (hf : GoodTests ρ f)
    (hf' : GoodTests ρ f') :
    hvec (K := cKernel M ρ) (CMono.of f hf) = hvec (CMono.of f' hf') := by
  subst h; rfl

/-- `‖[f]‖ ≤ √(Lip · ε)` for a tuple with one slot below `ε`. -/
theorem norm_hvec_le (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (F : ShiftFrame ρ) {k B : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ}
    (hf : ∀ j, GoodT ρ B (f j)) (i : Fin k) {Mb ε : ℝ} (hε : 0 < ε) (hMb0 : 0 ≤ Mb)
    (hMb : ∀ j z, |f j z| ≤ Mb) (hi : ∀ z, |f i z| ≤ ε) :
    ‖hvec (K := cKernel M ρ) (CMono.of f (GoodT.tests hf))‖ ≤
      Real.sqrt (momentLipConst d (k + k) (fun _ => B + 1) Mb * ε) := by
  have h := norm_hvec_sq_le hd hφ hM F f (GoodT.tests hf) i (GoodT.box_le hf) hε hMb0 hMb hi
  have := Real.abs_le_sqrt h
  rwa [abs_norm] at this

/-! ## Switching the slots one at a time -/

/-- The tuple with the slots below `n` taken from `f'` and the others from `f`. -/
def mix {k : ℕ} (f f' : Fin k → (Fin d → ℝ) → ℝ) (n : ℕ) : Fin k → (Fin d → ℝ) → ℝ :=
  fun s => if (s : ℕ) < n then f' s else f s

omit [Fact (IsPSDKernel (cKernel M ρ))] in
theorem GoodT.mix {k B : ℕ} {f f' : Fin k → (Fin d → ℝ) → ℝ} (hf : ∀ j, GoodT ρ B (f j))
    (hf' : ∀ j, GoodT ρ B (f' j)) (n : ℕ) : ∀ j, GoodT ρ B (mix f f' n j) := fun j => by
  unfold Transfer.mix; split_ifs; exacts [hf' j, hf j]

lemma mix_zero {k : ℕ} (f f' : Fin k → (Fin d → ℝ) → ℝ) : mix f f' 0 = f := by
  funext s; simp [mix]

lemma mix_k {k : ℕ} (f f' : Fin k → (Fin d → ℝ) → ℝ) : mix f f' k = f' := by
  funext s; simp [mix, s.isLt]

lemma mix_succ {k : ℕ} (f f' : Fin k → (Fin d → ℝ) → ℝ) (i : Fin k) :
    mix f f' (i + 1) = Function.update (mix f f' i) i (f' i) := by
  funext s
  rcases eq_or_ne s i with rfl | hs
  · simp [mix]
  · have : (s : ℕ) ≠ i := fun h => hs (Fin.ext h)
    rw [Function.update_of_ne hs]
    simp only [mix]
    split_ifs with h1 h2 h2 <;> first | rfl | omega

lemma mix_self {k : ℕ} (f f' : Fin k → (Fin d → ℝ) → ℝ) (i : Fin k) :
    Function.update (mix f f' i) i (f i) = mix f f' i := by
  rw [Function.update_eq_self_iff]; simp [mix]

lemma mix_update {k : ℕ} (f f' : Fin k → (Fin d → ℝ) → ℝ) (i : Fin k) (w : (Fin d → ℝ) → ℝ) :
    mix (Function.update f i w) (Function.update f' i w) i =
      Function.update (mix f f' i) i w := by
  funext s
  rcases eq_or_ne s i with rfl | hs
  · simp [mix]
  · simp only [mix, Function.update_of_ne hs]

/-- **One switching step**: `[mix (i+1)] - [mix i] = [mix i with slot i = f'_i - f_i]`. -/
theorem hvec_mix_succ {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M)
    (F : ShiftFrame ρ) {k B : ℕ} {f f' : Fin k → (Fin d → ℝ) → ℝ} (hf : ∀ j, GoodT ρ B (f j))
    (hf' : ∀ j, GoodT ρ B (f' j)) (i : Fin k) :
    hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.mix hf hf' (i + 1)))) -
        hvec (CMono.of _ (GoodT.tests (GoodT.mix hf hf' i))) =
      hvec (CMono.of _ (GoodT.tests (GoodT.update (GoodT.mix hf hf' i) i
        ((hf' i).sub (hf i))))) := by
  have hq := GoodT.update (GoodT.mix hf hf' i) i ((hf i).add (((hf' i).sub (hf i)).smul 1))
  have e1 : mix f f' (i + 1) =
      Function.update (mix f f' i) i (f i + (1 : ℝ) • (f' i - f i)) := by
    rw [mix_succ]; congr 1; funext z; simp
  rw [hvec_of_congr e1 _ (GoodT.tests hq)]
  rw [hvec_slot hφ hM F (mix f f' i) i (f i) (f' i - f i) 1 (GoodT.tests hq)
    (GoodT.tests (GoodT.update (GoodT.mix hf hf' i) i (hf i)))
    (GoodT.tests (GoodT.update (GoodT.mix hf hf' i) i ((hf' i).sub (hf i))))]
  rw [hvec_of_congr (mix_self f f' i) _ (GoodT.tests (GoodT.mix hf hf' i))]
  simp

/-- **Switching all slots below `n` costs at most `n √(Lip ε)`** when each switch is below `ε`. -/
theorem norm_hvec_mix_sub_le (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (F : ShiftFrame ρ) {k B : ℕ} {f f' : Fin k → (Fin d → ℝ) → ℝ}
    (hf : ∀ j, GoodT ρ B (f j)) (hf' : ∀ j, GoodT ρ B (f' j)) {Mb ε : ℝ} (hε : 0 < ε)
    (hMb0 : 0 ≤ Mb) (hMbf : ∀ j z, |f j z| ≤ Mb) (hMbf' : ∀ j z, |f' j z| ≤ Mb)
    (hMbd : ∀ j z, |f' j z - f j z| ≤ Mb) (hd' : ∀ j z, |f' j z - f j z| ≤ ε) :
    ∀ n, n ≤ k → ‖hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.mix hf hf' n))) -
      hvec (CMono.of _ (GoodT.tests (GoodT.mix hf hf' 0)))‖ ≤
        n * Real.sqrt (momentLipConst d (k + k) (fun _ => B + 1) Mb * ε) := by
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have hnk : n < k := hn
    set i : Fin k := ⟨n, hnk⟩
    have key := hvec_mix_succ (M := M) hφ hM F hf hf' i
    have hB1 : ∀ j z, |Function.update (mix f f' i) i (f' i - f i) j z| ≤ Mb := by
      intro j z
      by_cases hj : j = i
      · subst hj; simpa using hMbd i z
      · rw [Function.update_of_ne hj]
        simp only [mix]; split_ifs
        exacts [hMbf' j z, hMbf j z]
    have hB2 : ∀ z, |Function.update (mix f f' i) i (f' i - f i) i z| ≤ ε := by
      intro z; simpa using hd' i z
    have hb := norm_hvec_le hd hφ hM F (GoodT.update (GoodT.mix hf hf' i) i ((hf' i).sub (hf i)))
      i hε hMb0 hB1 hB2
    calc _ = ‖(hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.mix hf hf' (i + 1)))) -
            hvec (CMono.of _ (GoodT.tests (GoodT.mix hf hf' i)))) +
          (hvec (CMono.of _ (GoodT.tests (GoodT.mix hf hf' n))) -
            hvec (CMono.of _ (GoodT.tests (GoodT.mix hf hf' 0))))‖ := by
          congr 1; simp [i]
      _ ≤ _ := norm_add_le _ _
      _ ≤ Real.sqrt (momentLipConst d (k + k) (fun _ => B + 1) Mb * ε) +
          n * Real.sqrt (momentLipConst d (k + k) (fun _ => B + 1) Mb * ε) := by
          rw [key]; exact add_le_add hb (ih hnk.le)
      _ = _ := by push_cast; ring

end StatMech.Ising.Scaling.Transfer
