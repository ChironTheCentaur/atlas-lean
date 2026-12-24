/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferRP
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferLimit
public import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# The Osterwalder–Schrader Space of the Continuum Critical Ising Field

Rung M1 of the operator model for `ShiftOrbitTests.eq_one_of_tests` (Z. Qiu, *Universal rotational
invariance of three-dimensional spin models*, arXiv:2612.26587, Section `sec:rp`: "Form the
Hilbert space `𝓗` by quotient and completion for `(A, B) = 𝔼[(Θ Ā) B]`"). The continuum limit of
rungs T2–T5 is only a moment functional `M`, so the space is built from the moments, not from an
`L²` space.

* `IsPSDKernel K`, `KernelSpace K`: a symmetric real kernel `K : ι → ι → ℝ` that is positive
  semidefinite on finite real families gives the pre-inner product
  `⟪x, y⟫ = ∑_{a,b} conj (x a) (y b) K a b` on finitely supported `x, y : ι →₀ ℂ`; its completion
  `KernelHilbert K` is a complex Hilbert space and `⟪kvec a, kvec b⟫ = K a b`.
* `PosMono ρ`: monomials `∏_i Φ^{A i}(f i)` of the field with continuous tests supported in the
  closed positive half-space `{L ≥ 0}` of a mirror `ρ`.
* `osKernel M ρ a b = M(Θ a · b)`, the moment of the reflected first monomial times the second.
  `isPSDKernel_osKernel`: for a moment limit that is invariant under the reflection `τ`, this
  kernel is symmetric (reflection invariance plus slot permutations, `IsMomentLimit.reindex`) and
  positive semidefinite (rung T4, `IsMomentLimit.reflection_pos`, extended to complex
  coefficients).
* `isingOS hd ρ`: the OS Hilbert space of the critical Ising continuum limit `isingMoment` for the
  coordinate mirrors `x_i = 0` and the diagonal mirrors `x_i = x_j`, with
  `inner_isingVec : ⟪[a], [b]⟫ = isingMoment (Θ a · b)`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open Finset MeasureTheory Filter Topology UniformSpace
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Criticality StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open scoped ComplexConjugate

/-! ## Positive semidefinite kernels and their Hilbert spaces -/

section Kernel

variable {ι : Type*}

/-- A real kernel that is symmetric and positive semidefinite on every finite real family. -/
def IsPSDKernel (K : ι → ι → ℝ) : Prop :=
  (∀ a b, K a b = K b a) ∧
    ∀ (m : ℕ) (g : Fin m → ι) (c : Fin m → ℝ), 0 ≤ ∑ j, ∑ l, c j * c l * K (g j) (g l)

/-- Finitely supported complex combinations of the index set, to carry the kernel form. -/
def KernelSpace (_K : ι → ι → ℝ) : Type _ := ι →₀ ℂ

namespace KernelSpace

variable {K : ι → ι → ℝ}

noncomputable instance : AddCommGroup (KernelSpace K) := inferInstanceAs (AddCommGroup (ι →₀ ℂ))
noncomputable instance : Module ℂ (KernelSpace K) := inferInstanceAs (Module ℂ (ι →₀ ℂ))

/-- The coefficients of a vector. -/
def coeff (x : KernelSpace K) : ι →₀ ℂ := x

@[simp] theorem coeff_add (x y : KernelSpace K) : (x + y).coeff = x.coeff + y.coeff := rfl
@[simp] theorem coeff_smul (r : ℂ) (x : KernelSpace K) : (r • x).coeff = r • x.coeff := rfl

/-- The kernel form `∑_{a,b} conj (x a) (y b) K a b`. -/
noncomputable def form (K : ι → ι → ℝ) (x y : ι →₀ ℂ) : ℂ :=
  x.sum fun a u => y.sum fun b v => conj u * v * (K a b : ℂ)

lemma form_add_left (x x' y : ι →₀ ℂ) : form K (x + x') y = form K x y + form K x' y := by
  unfold form
  refine Finsupp.sum_add_index' (fun a => by simp) (fun a u u' => ?_)
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun b _ => by rw [map_add]; ring

lemma form_smul_left (r : ℂ) (x y : ι →₀ ℂ) : form K (r • x) y = conj r * form K x y := by
  unfold form
  rw [Finsupp.sum_smul_index' (fun a => by simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [Finsupp.mul_sum]
  exact Finsupp.sum_congr fun b _ => by rw [smul_eq_mul, map_mul]; ring

lemma form_conj (hK : ∀ a b, K a b = K b a) (x y : ι →₀ ℂ) : conj (form K y x) = form K x y := by
  unfold form
  rw [Finsupp.sum_comm]
  simp only [Finsupp.sum, map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hK b a]; ring

/-- A finite double sum over a finset, reindexed by `Fin`. -/
lemma sum_sum_eq_fin (s : Finset ι) (F : ι → ι → ℝ) :
    ∑ a ∈ s, ∑ b ∈ s, F a b =
      ∑ j : Fin s.card, ∑ l : Fin s.card, F (s.equivFin.symm j) (s.equivFin.symm l) := by
  have h1 : ∀ G : ι → ℝ, ∑ a ∈ s, G a = ∑ j : Fin s.card, G (s.equivFin.symm j) := fun G => by
    rw [← Finset.sum_coe_sort s G]
    exact Fintype.sum_equiv s.equivFin _ _ fun a => by simp
  rw [h1]
  exact Finset.sum_congr rfl fun j _ => h1 _

lemma form_self_re_nonneg (hK : IsPSDKernel K) (x : ι →₀ ℂ) : 0 ≤ (form K x x).re := by
  have hre : (form K x x).re = ∑ a ∈ x.support, ∑ b ∈ x.support, (x a).re * (x b).re * K a b +
      ∑ a ∈ x.support, ∑ b ∈ x.support, (x a).im * (x b).im * K a b := by
    simp only [form, Finsupp.sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im]
    ring
  rw [hre]
  refine add_nonneg ?_ ?_ <;> rw [sum_sum_eq_fin] <;> exact hK.2 _ _ _

/-- The kernel form as a pre-inner product (`Fact` packages positivity). -/
noncomputable instance core [hK : Fact (IsPSDKernel K)] :
    PreInnerProductSpace.Core ℂ (KernelSpace K) where
  inner x y := form K x.coeff y.coeff
  conj_inner_symm x y := form_conj hK.out.1 x.coeff y.coeff
  re_inner_nonneg x := form_self_re_nonneg hK.out x.coeff
  add_left x y z := form_add_left x.coeff y.coeff z.coeff
  smul_left x y r := form_smul_left r x.coeff y.coeff

variable [hK : Fact (IsPSDKernel K)]

noncomputable instance : SeminormedAddCommGroup (KernelSpace K) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := core (K := K))

noncomputable instance : InnerProductSpace ℂ (KernelSpace K) :=
  InnerProductSpace.ofCore (core (K := K))

theorem inner_def (x y : KernelSpace K) : @inner ℂ _ _ x y = form K x.coeff y.coeff := rfl

/-- The basis vector of an index. -/
noncomputable def kvec (a : ι) : KernelSpace K := (Finsupp.single a 1 : ι →₀ ℂ)

/-- **The kernel is the Gram matrix of the basis vectors.** -/
theorem inner_kvec (a b : ι) : @inner ℂ _ _ (kvec (K := K) a) (kvec b) = K a b := by
  rw [inner_def]
  change form K (Finsupp.single a 1) (Finsupp.single b 1) = _
  simp [form, Finsupp.sum_single_index]

end KernelSpace

/-- The Hilbert space of a positive semidefinite kernel: quotient by the null vectors and
completion (`UniformSpace.Completion` of the seminormed kernel space). -/
abbrev KernelHilbert (K : ι → ι → ℝ) [Fact (IsPSDKernel K)] : Type _ := Completion (KernelSpace K)

example (K : ι → ι → ℝ) [Fact (IsPSDKernel K)] : CompleteSpace (KernelHilbert K) := inferInstance

/-- The vector of an index in the Hilbert space. -/
noncomputable def hvec {K : ι → ι → ℝ} [Fact (IsPSDKernel K)] (a : ι) : KernelHilbert K :=
  (KernelSpace.kvec a : KernelSpace K)

theorem inner_hvec {K : ι → ι → ℝ} [Fact (IsPSDKernel K)] (a b : ι) :
    @inner ℂ _ _ (hvec (K := K) a) (hvec b) = K a b := by
  rw [hvec, hvec, Completion.inner_coe, KernelSpace.inner_kvec]

end Kernel

/-! ## Reindexing the slots of a moment limit -/

variable {d : ℕ}

/-- **A moment limit does not depend on how its slots are numbered.** -/
theorem IsMomentLimit.reindex {φ : ℕ → ℕ}
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {k k' : ℕ} (e : Fin k ≃ Fin k') (A : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ)
    (hA : ∀ i, 1 ≤ A i) (hf : ∀ i, Continuous (f i)) :
    M k' (A ∘ e.symm) (f ∘ e.symm) = M k A f := by
  have h1 := hM k' (A ∘ e.symm) (f ∘ e.symm) (fun i => hf _) (fun i => hA _)
  have h0 := hM k A f hf hA
  have heq : (fun m => ∫ ω, ∏ i, latticeField d ((A ∘ e.symm) i) (φ m) ((f ∘ e.symm) i) ω
      ∂(critFree d)) = fun m => ∫ ω, ∏ i, latticeField d (A i) (φ m) (f i) ω ∂(critFree d) := by
    funext m
    congr 1; funext ω
    exact Fintype.prod_equiv e.symm _ _ fun i => rfl
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h0

lemma append_flip {α : Type*} {m n : ℕ} (x : Fin m → α) (y : Fin n → α) :
    Fin.append y x = Fin.append x y ∘ (finAddFlip : Fin (m + n) ≃ Fin (n + m)).symm := by
  funext j
  obtain ⟨i, rfl⟩ := (finAddFlip : Fin (m + n) ≃ Fin (n + m)).surjective j
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [finAddFlip_apply_castAdd, Fin.append_right, Fin.append_left]
  · rw [finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right]

/-! ## The reflection kernel of a moment limit -/

variable {R : SiteReflection d}

/-- A monomial `∏_i Φ^{A i}(f i)` with continuous tests supported in the closed positive half
`{L ≥ 0}` of the mirror `ρ` (box radii `A i ≥ 1`, as in the moment limits). -/
structure PosMono (ρ : RealReflection R) where
  /-- Number of field factors. -/
  k : ℕ
  /-- Box radii. -/
  A : Fin k → ℕ
  /-- Test functions. -/
  f : Fin k → (Fin d → ℝ) → ℝ
  one_le : ∀ i, 1 ≤ A i
  cont : ∀ i, Continuous (f i)
  supp : ∀ i z, f i z ≠ 0 → 0 ≤ ρ.L z

/-- **The reflection kernel** `M(Θ a · b)`: the moment of the reflected first monomial times the
second. -/
def osKernel (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ)
    (ρ : RealReflection R) (a b : PosMono ρ) : ℝ :=
  M (a.k + b.k) (Fin.append a.A b.A) (Fin.append (fun i => a.f i ∘ ρ.τ) b.f)

/-- **The reflection kernel of a reflection-invariant moment limit is positive semidefinite.**
Symmetry uses `M(Θ X) = M(X)` and `Θ² = 1`; positivity is rung T4. -/
theorem isPSDKernel_osKernel {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    (ρ : RealReflection R) (hinv : ∀ z, ρ.τ (ρ.τ z) = z)
    (hτ : ∀ (k : ℕ) (A : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ), (∀ i, 1 ≤ A i) →
      (∀ i, Continuous (f i)) → M k A (fun i => f i ∘ ρ.τ) = M k A f) :
    IsPSDKernel (osKernel M ρ) := by
  refine ⟨fun a b => ?_, fun m g c => ?_⟩
  · have hA := append_ge_one b.one_le a.one_le
    have hc : ∀ i, Continuous (Fin.append (fun i => b.f i ∘ ρ.τ) a.f i) :=
      continuous_append (fun i => (b.cont i).comp ρ.cont) a.cont
    have hflip : (fun i => Fin.append (fun i => b.f i ∘ ρ.τ) a.f i ∘ ρ.τ) =
        Fin.append b.f (fun i => a.f i ∘ ρ.τ) := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left, Fin.append_left]
        funext z; simp [hinv]
      · rw [Fin.append_right, Fin.append_right]
    unfold osKernel
    rw [← hτ _ _ _ hA hc, hflip, append_flip a.A b.A, append_flip (fun i => a.f i ∘ ρ.τ) b.f]
    exact (hM.reindex finAddFlip _ _ (append_ge_one a.one_le b.one_le)
      (continuous_append (fun i => (a.cont i).comp ρ.cont) b.cont)).symm
  · exact hM.reflection_pos hφ ρ c (fun j => (g j).k) (fun j => (g j).A) (fun j => (g j).f)
      (fun j => (g j).one_le) (fun j => (g j).cont) (fun j => (g j).supp)

/-! ## The coordinate and diagonal mirrors -/

lemma coordReal_tau_eq (i₀ : Fin d) :
    (coordReal i₀).τ = signedPermR (Equiv.refl _) (fun k => if k = i₀ then -1 else 1) := by
  funext z k
  simp only [coordReal, signedPermR, Equiv.refl_apply]
  split_ifs <;> simp

lemma diagReal_tau_eq {i₀ j₀ : Fin d} (hij : i₀ ≠ j₀) :
    (diagReal hij).τ = signedPermR (Equiv.swap i₀ j₀) (fun _ => 1) := by
  funext z k
  simp [diagReal, signedPermR]

lemma coordReal_tau_tau (i₀ : Fin d) (z : Fin d → ℝ) :
    (coordReal i₀).τ ((coordReal i₀).τ z) = z := by
  funext k
  simp only [coordReal]
  split_ifs <;> ring

lemma diagReal_tau_tau {i₀ j₀ : Fin d} (hij : i₀ ≠ j₀) (z : Fin d → ℝ) :
    (diagReal hij).τ ((diagReal hij).τ z) = z := by
  funext k
  simp [diagReal, Function.comp_def]

theorem isPSDKernel_osKernel_coord {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    (i₀ : Fin d) : IsPSDKernel (osKernel M (coordReal i₀)) :=
  isPSDKernel_osKernel hφ hM _ (coordReal_tau_tau i₀) fun k A f hA hf => by
    rw [coordReal_tau_eq]; exact hM.signedPerm_invariant A hA f hf _ _

theorem isPSDKernel_osKernel_diag {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {i₀ j₀ : Fin d} (hij : i₀ ≠ j₀) : IsPSDKernel (osKernel M (diagReal hij)) :=
  isPSDKernel_osKernel hφ hM _ (diagReal_tau_tau hij) fun k A f hA hf => by
    rw [diagReal_tau_eq]; exact hM.signedPerm_invariant A hA f hf _ _

/-! ## The OS space of the critical Ising continuum limit -/

/-- The limit moment functional of rungs T2–T5 is a moment limit along its subsequence. -/
theorem isMomentLimit_isingMoment [MomentScales d] (hd : 2 < d) :
    IsMomentLimit d (isingSubseq hd) (isingMoment hd) :=
  fun _ _ _ hf hA => tendsto_isingMoment hd hf hA

/-- The mirrors used by the angular charts: coordinate mirrors `x_i = 0` and diagonal mirrors
`x_i = x_j`. -/
inductive ChartMirror (d : ℕ) : Type
  | coord (i : Fin d)
  | diag (i j : Fin d) (hij : i ≠ j)

/-- The site reflection of a chart mirror. -/
noncomputable def ChartMirror.refl : ChartMirror d → SiteReflection d
  | .coord i => LatticeReflection.coordRefl i
  | .diag _ _ hij => LatticeReflection.diagRefl hij

/-- The real-space data of a chart mirror. -/
noncomputable def ChartMirror.real : (c : ChartMirror d) → RealReflection c.refl
  | .coord i => coordReal i
  | .diag _ _ hij => diagReal hij

theorem isPSDKernel_isingKernel [MomentScales d] (hd : 2 < d) (c : ChartMirror d) :
    IsPSDKernel (osKernel (isingMoment hd) c.real) := by
  cases c with
  | coord i =>
    exact isPSDKernel_osKernel_coord (tendsto_isingSubseq hd) (isMomentLimit_isingMoment hd) i
  | diag i j hij =>
    exact isPSDKernel_osKernel_diag (tendsto_isingSubseq hd) (isMomentLimit_isingMoment hd) hij

instance [MomentScales d] (c : ChartMirror d) [hd : Fact (2 < d)] :
    Fact (IsPSDKernel (osKernel (isingMoment hd.out) c.real)) :=
  ⟨isPSDKernel_isingKernel hd.out c⟩

/-- **The OS Hilbert space of the critical Ising continuum limit** for a chart mirror: quotient
and completion of the monomials supported in the positive half for `⟪a, b⟫ = M(Θ a · b)`. -/
abbrev isingOS (d : ℕ) [MomentScales d] [hd : Fact (2 < d)] (c : ChartMirror d) : Type :=
  KernelHilbert (osKernel (isingMoment hd.out) c.real)

/-- The vector `[a]` of a positive-half monomial. -/
noncomputable def isingVec [MomentScales d]
    [hd : Fact (2 < d)] (c : ChartMirror d) (a : PosMono c.real) :
    isingOS d c :=
  hvec a

/-- **The OS inner product**: `⟪[a], [b]⟫ = M(Θ a · b)` for the limit moment functional. -/
theorem inner_isingVec [MomentScales d]
    [hd : Fact (2 < d)] (c : ChartMirror d) (a b : PosMono c.real) :
    @inner ℂ _ _ (isingVec c a) (isingVec c b) =
      isingMoment hd.out (a.k + b.k) (Fin.append a.A b.A)
        (Fin.append (fun i => a.f i ∘ c.real.τ) b.f) :=
  inner_hvec a b

example [MomentScales d] [Fact (2 < d)] (c : ChartMirror d) :
    CompleteSpace (isingOS d c) := inferInstance

end StatMech.Ising.Scaling.Transfer
