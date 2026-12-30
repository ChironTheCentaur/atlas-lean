/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOS
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ReflectionSemigroup

/-!
# Time and Tangential Shifts on the OS Space of the Continuum Ising Field

Rungs M2 (algebraic part) and M3 of the operator model for `ShiftOrbitTests.eq_one_of_tests`.
In Z. Qiu's `angle.tex`, eq.(move), the slab vectors are `e^{(2 - A_t) h H} U(h A_y) V_F(z)`:
`H` generates the straight translation normal to the mirror and `U` the straight tangential
translation. Both act on monomials by translating their tests.

* `IsMomentLimit.box_indep`, `IsMomentLimit.translate_box`: the limit moments do not depend on
  the box radii of compactly supported tests, and are invariant under every real translation,
  with arbitrary admissible boxes on each side.
* `CMono ρ`: compactly supported positive-half monomials; the box radius `box` is determined by
  the tests (`Nat.find`), so translations compose exactly. `cKernel M ρ` is the reflection kernel
  on them (`isPSDKernel_cKernel`).
* `CMono.shift v`: translation of all tests by `v`; `cKernel_shift`: the kernel of two translated
  monomials depends only on `τ v - v'` (global translation invariance of the limit).
* `ShiftFrame ρ`: a mirror together with a unit normal `n` (`τ n = -n`, `L` grows along `n`) and a
  tangential vector `m` (`τ m = m`, `L` constant along `m`); instances `coordFrame`, `diagFrame`.
* `timeShift F t`, `tanShift F y` on the kernel space: `timeShift` is a semigroup of symmetric
  operators (`timeShift_zero`, `timeShift_add`, `isSymm_timeShift`), `tanShift` is isometric
  (`inner_tanShift`) and commutes with `timeShift` (`timeShift_mul_tanShift`).
* `osSemigroup`: given the two analytic inputs (`bounded`, `tendsto`: rungs M2b, M2c), the
  `RPSemigroup` of Qiu `sec:rp`, hence `transferS F = Q 1` with `0 ≤ S`, `‖S‖ ≤ 1`, and the
  extended tangential contractions `tanU F y` commuting with `S` (`commute_transferS_tanU`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open Finset MeasureTheory Filter Topology UniformSpace
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Criticality StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.ReflectionSemigroup
open scoped ComplexConjugate NNReal

variable {d : ℕ}

/-! ## Box radii and translations of moment limits -/

/-- **The limit moments do not depend on the box radii** once each test is supported in its box. -/
theorem IsMomentLimit.box_indep {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {k : ℕ} {A A' : Fin k → ℕ} (hAA : ∀ i, A i ≤ A' i) (h1 : ∀ i, 1 ≤ A i)
    {f : Fin k → (Fin d → ℝ) → ℝ} (hf : ∀ i, Continuous (f i))
    (hs : ∀ i, SupportedIn (A i : ℝ) (f i)) : M k A f = M k A' f := by
  have h0 := hM k A f hf h1
  have h1' := hM k A' f hf (fun i => (h1 i).trans (hAA i))
  refine tendsto_nhds_unique h0 (h1'.congr' ?_)
  filter_upwards [hφ.eventually_ge_atTop 1] with m hm
  exact (fieldMoment_box_indep hm hAA hs).symm

/-- **Translation invariance with arbitrary admissible boxes**: if the tests are supported in the
boxes `A` and the translated tests in the boxes `A'`, the two moments agree. -/
theorem IsMomentLimit.translate_box (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {k : ℕ} (A A' : Fin k → ℕ) (h1 : ∀ i, 1 ≤ A i) (h1' : ∀ i, 1 ≤ A' i)
    (f : Fin k → (Fin d → ℝ) → ℝ) (hf : ∀ i, Continuous (f i))
    (hs : ∀ i, SupportedIn (A i : ℝ) (f i)) (y : Fin d → ℝ)
    (hs' : ∀ i, SupportedIn (A' i : ℝ) (fun z => f i (z - y))) :
    M k A' (fun i z => f i (z - y)) = M k A f := by
  set C : ℝ := ∑ j, |y j| with hC
  set N : ℕ := (∑ i, A i) + (∑ i, A' i) + ⌈C⌉₊ + 1 with hN
  have hAN : ∀ i, A i ≤ N := fun i => by
    have := Finset.single_le_sum (f := A) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hA'N : ∀ i, A' i ≤ N := fun i => by
    have := Finset.single_le_sum (f := A') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hfy : ∀ i, Continuous fun z => f i (z - y) := fun i =>
    (hf i).comp (continuous_id.sub continuous_const)
  rw [hM.box_indep hφ (A' := fun _ => N) hA'N h1' hfy hs',
    hM.box_indep hφ (A' := fun _ => N) hAN h1 hf hs]
  have hCn : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine hM.translate_invariant hd hφ (fun _ => N) f hf (B := ∑ i, (A i : ℝ)) (C := C)
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hCn (fun i => (hs i).mono ?_) y
    (fun j => ?_) (fun i => ?_)
  · exact Finset.single_le_sum (f := fun i => (A i : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ i)
  · exact Finset.single_le_sum (f := fun j => |y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  · have hc := Nat.le_ceil C
    have hA' : (0 : ℝ) ≤ ∑ i, (A' i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    simp only [hN]
    push_cast
    linarith

/-! ## Compactly supported monomials -/

variable {R : SiteReflection d}

/-- A monomial with continuous compactly supported tests in the closed positive half `{L ≥ 0}`. -/
@[ext]
structure CMono (ρ : RealReflection R) where
  /-- Number of field factors. -/
  k : ℕ
  /-- Test functions. -/
  f : Fin k → (Fin d → ℝ) → ℝ
  cont : ∀ i, Continuous (f i)
  bdd : ∃ B : ℕ, ∀ i, SupportedIn (B : ℝ) (f i)
  supp : ∀ i z, f i z ≠ 0 → 0 ≤ ρ.L z

namespace CMono

variable {ρ : RealReflection R}

open Classical in
/-- The box radius: one more than the least integer support radius. It depends only on the
tests. -/
noncomputable def box (a : CMono ρ) : ℕ := Nat.find a.bdd + 1

open Classical in
theorem supportedIn_box (a : CMono ρ) (i : Fin a.k) : SupportedIn (a.box : ℝ) (a.f i) :=
  (Nat.find_spec a.bdd i).mono (by simp [box])

theorem one_le_box (a : CMono ρ) : 1 ≤ a.box := Nat.le_add_left 1 _

/-- The monomial with its canonical boxes. -/
noncomputable def toPos (a : CMono ρ) : PosMono ρ :=
  ⟨a.k, fun _ => a.box, a.f, fun _ => a.one_le_box, a.cont, a.supp⟩

/-- Translation of every test by `v`; `hv` says that `v` keeps the positive half. -/
def shift (v : Fin d → ℝ) (hv : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + v)) (a : CMono ρ) : CMono ρ where
  k := a.k
  f i z := a.f i (z - v)
  cont i := (a.cont i).comp (continuous_id.sub continuous_const)
  bdd := by
    obtain ⟨B, hB⟩ := a.bdd
    refine ⟨B + ⌈∑ j, |v j|⌉₊, fun i z hz j => ?_⟩
    have h := hB i (z - v) hz j
    have hv' : |v j| ≤ ∑ j, |v j| :=
      Finset.single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have hc := Nat.le_ceil (∑ j, |v j|)
    simp only [Pi.sub_apply] at h
    push_cast
    calc |z j| = |(z j - v j) + v j| := by ring_nf
      _ ≤ |z j - v j| + |v j| := abs_add_le _ _
      _ ≤ _ := by linarith
  supp i z hz := by
    have := hv _ (a.supp i _ hz)
    rwa [sub_add_cancel] at this

theorem shift_zero (h : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + 0)) (a : CMono ρ) : shift 0 h a = a :=
  CMono.ext rfl (heq_of_eq (funext fun i => funext fun z => by simp [CMono.shift]))

theorem shift_shift {v w : Fin d → ℝ} (hv : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + v))
    (hw : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + w)) (hvw : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + (w + v)))
    (a : CMono ρ) : shift v hv (shift w hw a) = shift (w + v) hvw a :=
  CMono.ext rfl (heq_of_eq (funext fun i => funext fun z => by
    simp only [CMono.shift]
    congr 1
    abel))

theorem shift_congr {v w : Fin d → ℝ} (h : v = w) (hv : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + v))
    (hw : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + w)) (a : CMono ρ) : shift v hv a = shift w hw a := by
  subst h; rfl

end CMono

open CMono

/-- **The reflection kernel on compactly supported monomials**, with canonical boxes. -/
noncomputable def cKernel (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ)
    (ρ : RealReflection R) (a b : CMono ρ) : ℝ :=
  osKernel M ρ a.toPos b.toPos

theorem IsPSDKernel.comp {ι κ : Type*} {K : ι → ι → ℝ} (hK : IsPSDKernel K) (g : κ → ι) :
    IsPSDKernel (fun a b => K (g a) (g b)) :=
  ⟨fun _ _ => hK.1 _ _, fun m h c => hK.2 m (g ∘ h) c⟩

theorem isPSDKernel_cKernel {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    (ρ : RealReflection R) (hinv : ∀ z, ρ.τ (ρ.τ z) = z)
    (hτ : ∀ (k : ℕ) (A : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ), (∀ i, 1 ≤ A i) →
      (∀ i, Continuous (f i)) → M k A (fun i => f i ∘ ρ.τ) = M k A f) :
    IsPSDKernel (cKernel M ρ) :=
  (isPSDKernel_osKernel hφ hM ρ hinv hτ).comp CMono.toPos

/-! ## Shift frames -/

/-- A mirror with a normal direction `n` and a tangential direction `m`. -/
structure ShiftFrame (ρ : RealReflection R) where
  /-- The normal direction (time). -/
  n : Fin d → ℝ
  /-- The tangential direction. -/
  m : Fin d → ℝ
  τsub : ∀ z w, ρ.τ (z - w) = ρ.τ z - ρ.τ w
  τsmul : ∀ (t : ℝ) z, ρ.τ (t • z) = t • ρ.τ z
  τinv : ∀ z, ρ.τ (ρ.τ z) = z
  τbox : ∀ (B : ℝ) g, SupportedIn B g → SupportedIn B (g ∘ ρ.τ)
  τn : ρ.τ n = -n
  τm : ρ.τ m = m
  Ln : ∀ z (t : ℝ), 0 ≤ t → 0 ≤ ρ.L z → 0 ≤ ρ.L (z + t • n)
  Lm : ∀ z (y : ℝ), ρ.L (z + y • m) = ρ.L z

namespace ShiftFrame

variable {ρ : RealReflection R}

theorem τ_zero (F : ShiftFrame ρ) : ρ.τ 0 = 0 := by
  have := F.τsub 0 0
  rwa [sub_self, sub_self] at this

end ShiftFrame

lemma cfg_one {ρ : RealReflection R} (a b : CMono ρ) :
    ∀ i, 1 ≤ Fin.append (fun _ : Fin a.k => a.box) (fun _ : Fin b.k => b.box) i :=
  append_ge_one (fun _ => a.one_le_box) (fun _ => b.one_le_box)

lemma cfg_cont {ρ : RealReflection R} (a b : CMono ρ) :
    ∀ i, Continuous (Fin.append (fun i => a.f i ∘ ρ.τ) b.f i) :=
  continuous_append (fun i => (a.cont i).comp ρ.cont) b.cont

lemma cfg_supp {ρ : RealReflection R}
    (hτbox : ∀ (B : ℝ) g, SupportedIn B g → SupportedIn B (g ∘ ρ.τ)) (a b : CMono ρ) :
    ∀ i, SupportedIn ((Fin.append (fun _ : Fin a.k => a.box) (fun _ : Fin b.k => b.box) i : ℕ) : ℝ)
      (Fin.append (fun i => a.f i ∘ ρ.τ) b.f i) := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, Fin.append_left]; exact hτbox _ _ (a.supportedIn_box i)
  · rw [Fin.append_right, Fin.append_right]; exact b.supportedIn_box i

/-- **The kernel of two translated monomials depends only on `τ v - v'`**: global translation
invariance of the limit, through the reflection. -/
theorem cKernel_shift (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {ρ : RealReflection R} (F : ShiftFrame ρ) (a b : CMono ρ) {v v' u u' : Fin d → ℝ}
    (hv : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + v)) (hv' : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + v'))
    (hu : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + u)) (hu' : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + u'))
    (h : ρ.τ v - ρ.τ u = v' - u') :
    cKernel M ρ (shift v hv a) (shift v' hv' b) = cKernel M ρ (shift u hu a) (shift u' hu' b) := by
  have hδ : ρ.τ (v' - u') = v - u := by rw [← h, ← F.τsub, F.τinv]
  set AL : Fin (a.k + b.k) → ℕ :=
    Fin.append (fun _ => (CMono.shift v hv a).box) (fun _ => (CMono.shift v' hv' b).box)
  set AR : Fin (a.k + b.k) → ℕ :=
    Fin.append (fun _ => (CMono.shift u hu a).box) (fun _ => (CMono.shift u' hu' b).box)
  set TL : Fin (a.k + b.k) → (Fin d → ℝ) → ℝ :=
    Fin.append (fun i z => a.f i (ρ.τ z - v)) (fun i z => b.f i (z - v'))
  set TR : Fin (a.k + b.k) → (Fin d → ℝ) → ℝ :=
    Fin.append (fun i z => a.f i (ρ.τ z - u)) (fun i z => b.f i (z - u'))
  have key : TL = fun i z => TR i (z - (v' - u')) := by
    funext i z
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [TL, TR, Fin.append_left]
      congr 1
      rw [F.τsub, hδ]
      abel
    · simp only [TL, TR, Fin.append_right]
      congr 1
      abel
  have hsL : ∀ i, SupportedIn (AL i : ℝ) (TL i) :=
    cfg_supp F.τbox (CMono.shift v hv a) (CMono.shift v' hv' b)
  have hsR : ∀ i, SupportedIn (AR i : ℝ) (TR i) :=
    cfg_supp F.τbox (CMono.shift u hu a) (CMono.shift u' hu' b)
  rw [key] at hsL
  change M (a.k + b.k) AL TL = M (a.k + b.k) AR TR
  rw [key]
  exact hM.translate_box hd hφ AR AL (cfg_one (CMono.shift u hu a) (CMono.shift u' hu' b))
    (cfg_one (CMono.shift v hv a) (CMono.shift v' hv' b)) TR
    (cfg_cont (CMono.shift u hu a) (CMono.shift u' hu' b)) hsR (v' - u') hsL

/-! ## Kernel forms of re-indexed vectors -/

namespace KernelSpace

variable {ι : Type*} {K : ι → ι → ℝ}

lemma form_mapDomain_left (T : ι → ι) (x y : ι →₀ ℂ) :
    form K (x.mapDomain T) y = form (fun a b => K (T a) b) x y := by
  unfold form
  rw [Finsupp.sum_mapDomain_index (fun a => by simp) (fun a u u' => by
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun b _ => by rw [map_add]; ring)]

lemma form_mapDomain_right (T : ι → ι) (x y : ι →₀ ℂ) :
    form K x (y.mapDomain T) = form (fun a b => K a (T b)) x y := by
  unfold form
  refine Finsupp.sum_congr fun a _ => ?_
  rw [Finsupp.sum_mapDomain_index (fun b => by simp) (fun b v v' => by ring)]

lemma form_congr {K' : ι → ι → ℝ} (h : ∀ a b, K a b = K' a b) (x y : ι →₀ ℂ) :
    form K x y = form K' x y := by
  unfold form
  exact Finsupp.sum_congr fun a _ => Finsupp.sum_congr fun b _ => by rw [h]

/-- The operator of a map of the index set. -/
noncomputable def reindex (T : ι → ι) : Module.End ℂ (KernelSpace K) :=
  Finsupp.lmapDomain ℂ ℂ T

theorem coeff_reindex (T : ι → ι) (x : KernelSpace K) :
    (reindex T x).coeff = x.coeff.mapDomain T := rfl

theorem reindex_comp (T T' : ι → ι) :
    reindex (K := K) (T ∘ T') = reindex T * reindex T' := by
  ext1 x
  exact Finsupp.mapDomain_comp

theorem reindex_id : reindex (K := K) id = 1 := by
  ext1 x
  exact Finsupp.mapDomain_id

variable [Fact (IsPSDKernel K)]

theorem inner_reindex_left (T : ι → ι) (x y : KernelSpace K) :
    @inner ℂ _ _ (reindex T x) y = form (fun a b => K (T a) b) x.coeff y.coeff := by
  rw [inner_def, coeff_reindex, form_mapDomain_left]

theorem inner_reindex_right (T : ι → ι) (x y : KernelSpace K) :
    @inner ℂ _ _ x (reindex T y) = form (fun a b => K a (T b)) x.coeff y.coeff := by
  rw [inner_def, coeff_reindex, form_mapDomain_right]

theorem inner_reindex_reindex (T : ι → ι) (x y : KernelSpace K) :
    @inner ℂ _ _ (reindex T x) (reindex T y) = form (fun a b => K (T a) (T b)) x.coeff y.coeff := by
  rw [inner_def, coeff_reindex, coeff_reindex, form_mapDomain_left, form_mapDomain_right]

end KernelSpace

/-! ## The time shift and the tangential shift -/

open KernelSpace

variable {ρ : RealReflection R} (F : ShiftFrame ρ)

lemma ShiftFrame.time_ok (t : ℝ≥0) : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + (t : ℝ) • F.n) :=
  fun z hz => F.Ln z t t.2 hz

lemma ShiftFrame.tan_ok (y : ℝ) : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + y • F.m) :=
  fun z hz => by rw [F.Lm]; exact hz

variable (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ)

/-- **The time shift** by `t ≥ 0` along the normal, on finite combinations of monomials. -/
noncomputable def timeShift (t : ℝ≥0) : Module.End ℂ (KernelSpace (cKernel M ρ)) :=
  reindex (shift ((t : ℝ) • F.n) (F.time_ok t))

/-- **The tangential shift** by `y ∈ ℝ`. -/
noncomputable def tanShift (y : ℝ) : Module.End ℂ (KernelSpace (cKernel M ρ)) :=
  reindex (shift (y • F.m) (F.tan_ok y))

theorem timeShift_zero : timeShift F M 0 = 1 := by
  have : shift (((0 : ℝ≥0) : ℝ) • F.n) (F.time_ok 0) = id := by
    funext a
    rw [shift_congr (w := 0) (by simp) _ (fun z hz => by simpa using hz), shift_zero]
    rfl
  rw [timeShift, this, reindex_id]

theorem timeShift_add (s t : ℝ≥0) : timeShift F M (s + t) = timeShift F M s * timeShift F M t := by
  have : shift (((s + t : ℝ≥0) : ℝ) • F.n) (F.time_ok (s + t)) =
      shift ((s : ℝ) • F.n) (F.time_ok s) ∘ shift ((t : ℝ) • F.n) (F.time_ok t) := by
    funext a
    rw [Function.comp_apply, shift_shift _ _ (fun z hz => by
      have := F.time_ok (s + t) z hz; rw [NNReal.coe_add, add_smul] at this
      convert this using 3; abel)]
    exact shift_congr (by rw [NNReal.coe_add, add_smul, add_comm]) _ _ _
  rw [timeShift, this, reindex_comp]; rfl

theorem timeShift_mul_tanShift (t : ℝ≥0) (y : ℝ) :
    timeShift F M t * tanShift F M y = tanShift F M y * timeShift F M t := by
  have hc : shift ((t : ℝ) • F.n) (F.time_ok t) ∘ shift (y • F.m) (F.tan_ok y) =
      shift (y • F.m) (F.tan_ok y) ∘ shift ((t : ℝ) • F.n) (F.time_ok t) := by
    funext a
    have h1 : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + (y • F.m + (t : ℝ) • F.n)) := fun z hz => by
      rw [← add_assoc]; exact F.time_ok t _ (F.tan_ok y z hz)
    have h2 : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + ((t : ℝ) • F.n + y • F.m)) := fun z hz => by
      convert h1 z hz using 2; abel
    rw [Function.comp_apply, Function.comp_apply, shift_shift _ _ h1, shift_shift _ _ h2]
    exact shift_congr (add_comm _ _) _ _ _
  rw [timeShift, tanShift, ← reindex_comp, hc, reindex_comp]

variable [Fact (IsPSDKernel (cKernel M ρ))]

/-- **The time shift is symmetric** for the reflection form (`Θ T_t = T_{-t} Θ`). -/
theorem isSymm_timeShift (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (t : ℝ≥0) : IsSymm (timeShift F M t) := by
  intro x y
  rw [timeShift, inner_reindex_left, inner_reindex_right]
  refine form_congr (fun a b => ?_) _ _
  have h0 : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + 0) := fun z hz => by simpa using hz
  conv_lhs => rw [← shift_zero h0 b]
  conv_rhs => rw [← shift_zero h0 a]
  refine cKernel_shift hd hφ hM F a b _ _ _ _ ?_
  simp [F.τsmul, F.τn, F.τ_zero]

/-- **The tangential shift is isometric** for the reflection form (`Θ U_y = U_y Θ`). -/
theorem inner_tanShift (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (y : ℝ) (x x' : KernelSpace (cKernel M ρ)) :
    @inner ℂ _ _ (tanShift F M y x) (tanShift F M y x') = @inner ℂ _ _ x x' := by
  rw [tanShift, inner_reindex_reindex, inner_def]
  refine form_congr (fun a b => ?_) _ _
  have h0 : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + 0) := fun z hz => by simpa using hz
  conv_rhs => rw [← shift_zero h0 a, ← shift_zero h0 b]
  refine cKernel_shift hd hφ hM F a b _ _ _ _ ?_
  simp [F.τsmul, F.τm, F.τ_zero]

theorem norm_tanShift (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (y : ℝ) (x : KernelSpace (cKernel M ρ)) :
    ‖tanShift F M y x‖ = ‖x‖ := by
  have h := inner_tanShift F M hd hφ hM y x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖tanShift F M y x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-! ## The transfer operator and the tangential contractions -/

/-- **The reflection-positive time semigroup** (Qiu `sec:rp`), given its two analytic inputs:
each orbit is bounded (rung M2b) and strongly continuous at `0` (rung M2c). -/
noncomputable def osSemigroup (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M)
    (hbdd : ∀ x : KernelSpace (cKernel M ρ), ∃ C, ∀ t, ‖timeShift F M t x‖ ≤ C)
    (hcont : ∀ x : KernelSpace (cKernel M ρ), Tendsto (fun t => timeShift F M t x) (𝓝 0) (𝓝 x)) :
    RPSemigroup (KernelSpace (cKernel M ρ)) where
  P := timeShift F M
  symm := isSymm_timeShift F M hd hφ hM
  zero := timeShift_zero F M
  add := timeShift_add F M
  bounded := hbdd
  tendsto := hcont

/-- The tangential contractions of the OS Hilbert space. -/
noncomputable def tanU (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (y : ℝ) :
    KernelHilbert (cKernel M ρ) →L[ℂ] KernelHilbert (cKernel M ρ) :=
  extend (tanShift F M y) fun x => (norm_tanShift F M hd hφ hM y x).le

theorem norm_tanU_apply_le (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (y : ℝ) (w : KernelHilbert (cKernel M ρ)) :
    ‖tanU F M hd hφ hM y w‖ ≤ ‖w‖ :=
  norm_extend_apply_le _ _ w

/-- **The transfer operator** `S = e^{-H}` of the unit time shift: a positive contraction. -/
noncomputable def transferS (S : RPSemigroup (KernelSpace (cKernel M ρ))) :
    KernelHilbert (cKernel M ρ) →L[ℂ] KernelHilbert (cKernel M ρ) :=
  S.Q 1

theorem transferS_nonneg (S : RPSemigroup (KernelSpace (cKernel M ρ))) :
    0 ≤ transferS M S :=
  ContinuousLinearMap.nonneg_iff_isPositive.2 (S.isPositive_Q 1)

theorem norm_transferS_le (S : RPSemigroup (KernelSpace (cKernel M ρ))) :
    ‖transferS M S‖ ≤ 1 :=
  S.norm_Q_le 1

/-- **The tangential contractions commute with the transfer operator.** -/
theorem commute_transferS_tanU (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M)
    (hbdd : ∀ x : KernelSpace (cKernel M ρ), ∃ C, ∀ t, ‖timeShift F M t x‖ ≤ C)
    (hcont : ∀ x : KernelSpace (cKernel M ρ), Tendsto (fun t => timeShift F M t x) (𝓝 0) (𝓝 x))
    (y : ℝ) :
    Commute (transferS M (osSemigroup F M hd hφ hM hbdd hcont)) (tanU F M hd hφ hM y) := by
  set S := osSemigroup F M hd hφ hM hbdd hcont
  have hP : ∀ x, ‖S.P 1 x‖ ≤ ‖x‖ := S.norm_P_apply_le 1
  have hU : ∀ x, ‖tanShift F M y x‖ ≤ ‖x‖ := fun x => (norm_tanShift F M hd hφ hM y x).le
  have hPU : ∀ x, ‖(S.P 1 * tanShift F M y) x‖ ≤ ‖x‖ := fun x =>
    (hP _).trans (hU x)
  have hUP : ∀ x, ‖(tanShift F M y * S.P 1) x‖ ≤ ‖x‖ := fun x =>
    (hU _).trans (hP x)
  have h1 : transferS M S = extend (S.P 1) hP := rfl
  have h2 : tanU F M hd hφ hM y = extend (tanShift F M y) hU := rfl
  rw [Commute, SemiconjBy, h1, h2, ← extend_mul hP hU hPU, ← extend_mul hU hP hUP]
  have : S.P 1 * tanShift F M y = tanShift F M y * S.P 1 := timeShift_mul_tanShift F M 1 y
  simp only [this]

/-! ## The coordinate and diagonal frames -/

/-- The frame of the coordinate mirror `x_i = 0`: normal `e_i`, tangential `e_j`. -/
noncomputable def coordFrame {i j : Fin d} (hij : i ≠ j) : ShiftFrame (coordReal i) where
  n := Pi.single i 1
  m := Pi.single j 1
  τsub z w := by funext k; simp only [coordReal, Pi.sub_apply]; ring
  τsmul t z := by funext k; simp only [coordReal, Pi.smul_apply, smul_eq_mul]; ring
  τinv := coordReal_tau_tau i
  τbox B g hg z hz k := by
    have h := hg _ hz k
    by_cases hk : k = i <;> simpa [coordReal, hk] using h
  τn := by funext k; by_cases hk : k = i <;> simp [coordReal, hk]
  τm := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [coordReal, hij]
    · simp [coordReal, hk]
  Ln z t ht hz := by
    change 0 ≤ (z + t • Pi.single i 1 : Fin d → ℝ) i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    change 0 ≤ z i at hz
    linarith
  Lm z y := by
    change (z + y • Pi.single j 1 : Fin d → ℝ) i = z i
    simp [hij]

/-- The frame of the diagonal mirror `x_i = x_j`: normal `e_i - e_j`, tangential `e_i + e_j`. -/
noncomputable def diagFrame {i j : Fin d} (hij : i ≠ j) : ShiftFrame (diagReal hij) where
  n := Pi.single i 1 - Pi.single j 1
  m := Pi.single i 1 + Pi.single j 1
  τsub z w := rfl
  τsmul t z := rfl
  τinv := diagReal_tau_tau hij
  τbox B g hg z hz k := by
    have h := hg _ hz (Equiv.swap i j k)
    simpa [diagReal, Function.comp_def] using h
  τn := by
    funext k
    change (Pi.single i 1 - Pi.single j 1 : Fin d → ℝ) (Equiv.swap i j k) = _
    rcases eq_or_ne k i with rfl | hki
    · simp [hij]
    rcases eq_or_ne k j with rfl | hkj
    · simp [hij.symm]
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  τm := by
    funext k
    change (Pi.single i 1 + Pi.single j 1 : Fin d → ℝ) (Equiv.swap i j k) = _
    rcases eq_or_ne k i with rfl | hki
    · simp [hij, add_comm]
    rcases eq_or_ne k j with rfl | hkj
    · simp [hij.symm, add_comm]
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  Ln z t ht hz := by
    change 0 ≤ (z + t • (Pi.single i 1 - Pi.single j 1) : Fin d → ℝ) i -
      (z + t • (Pi.single i 1 - Pi.single j 1) : Fin d → ℝ) j
    change 0 ≤ z i - z j at hz
    simp [hij, hij.symm]
    linarith
  Lm z y := by
    change (z + y • (Pi.single i 1 + Pi.single j 1) : Fin d → ℝ) i -
      (z + y • (Pi.single i 1 + Pi.single j 1) : Fin d → ℝ) j = z i - z j
    simp [hij, hij.symm]

/-- The compact-support reflection kernel of the Ising limit is positive semidefinite for every
chart mirror. -/
theorem isPSDKernel_cKernel_ising [MomentScales d] (hd : 2 < d) (c : ChartMirror d) :
    IsPSDKernel (cKernel (isingMoment hd) c.real) :=
  (isPSDKernel_isingKernel hd c).comp CMono.toPos

instance [MomentScales d] [hd : Fact (2 < d)] (i : Fin d) :
    Fact (IsPSDKernel (cKernel (isingMoment hd.out) (coordReal i))) :=
  ⟨isPSDKernel_cKernel_ising hd.out (.coord i)⟩

instance [MomentScales d] [hd : Fact (2 < d)] {i j : Fin d} (hij : i ≠ j) :
    Fact (IsPSDKernel (cKernel (isingMoment hd.out) (diagReal hij))) :=
  ⟨isPSDKernel_cKernel_ising hd.out (.diag i j hij)⟩

end StatMech.Ising.Scaling.Transfer
