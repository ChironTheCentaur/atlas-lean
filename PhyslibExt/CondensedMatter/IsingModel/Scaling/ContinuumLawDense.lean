/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumLawOS
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSCont

/-!
# A Dense Test Family Spans the Whole OS Space of the 3D Ising Limit

Piece D1 of the probability-law side of the 3D Ising limit (Z. Qiu, arXiv:2612.26587, Section
`sec:rp`). Rung L3 (`ContinuumLawOS`) embeds the family part of the moment OS space `isingOS`
(#1114) isometrically into the reflection space of the limit law `isingLaw`. Here, for a test family
that is dense on every box, that family part is all of `isingOS`, so `isingOS` *is* the reflection
space of the law.

* `cube A`, `cubeClamp A`: the cube `[-A, A]^d` read by the lattice field of box radius `A`, and
  the coordinatewise clamp onto it.
* `latticeField_congr_cube`, `IsMomentLimit.congr_cube`: the lattice field, hence every limit
  moment, only sees the tests on their cubes.
* `IsMomentLimit.sub_le_cube`: the uniform Lipschitz bound `latticeMoment_sub_le` with bounds and
  closeness asked only on the cubes (so for unbounded continuous tests).
* `TestFamily.IsBoxDense T ρ`: every continuous test supported in `{L ≥ 0}` is, on every cube, a
  uniform limit of family tests of that box radius supported in `{L ≥ 0}`.
* `cutTest c A m h`: the clamped, cut-off test `z ↦ h(clamp z) · min 1 (m · max (L z) 0)`;
  `isBoxDense_of_cutTests`: a family containing these for a dense set of `h ∈ C([-A, A]^d)` is
  box-dense (a continuous test supported in `{L ≥ 0}` vanishes on the mirror, and compactness gives
  the cutoff scale); `exists_isBoxDense`: such countable families exist (separability).
* `norm_isingVec_sub_sq_le`: `‖[p] - [q]‖² ≤ 2 K ε` in `isingOS` when the tests of `q` are
  `ε`-close to those of `p` on the cubes.
* `surjective_toIsingOSₗᵢ`, `toIsingOSₗᵢₑ`: for a box-dense family the family OS space is all of
  `isingOS d c`.
* `surjective_toLawOSₗᵢ`, `isingOSLawₗᵢₑ`: **`isingOS d c` is isometrically isomorphic to the
  reflection space of the limit law**, `[∏ Φ(f_i)] ↦ [∏ X(f_i)]` on family monomials
  (`isingOSLawₗᵢₑ_isingVec`), and every vector of `isingOS`, in particular every monomial
  `isingVec c p` with arbitrary continuous tests, has an image there with the same inner products
  (`inner_isingOSLawₗᵢₑ_isingVec`); `exists_surjective_toIsingOSₗᵢ`: the hypothesis is met.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law

open MeasureTheory Filter Topology Finset UniformSpace
open scoped ENNReal NNReal ComplexConjugate
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.ReflectionSemigroup

variable {d : ℕ}

/-! ## The cube read by a smeared field -/

/-- The cube `[-A, A]^d`: the points `x / n` of the sites of the box `Q_{A n}`. -/
def cube (d : ℕ) (A : ℕ) : Set (Fin d → ℝ) := {z | ∀ i, |z i| ≤ A}

theorem cube_eq_pi (A : ℕ) : cube d A = Set.univ.pi fun _ => Set.Icc (-(A : ℝ)) A := by
  ext z
  simp [cube, abs_le, Pi.le_def, forall_and]

theorem isCompact_cube (A : ℕ) : IsCompact (cube d A) := by
  rw [cube_eq_pi]
  exact isCompact_univ_pi fun _ => isCompact_Icc

/-- The coordinatewise clamp onto the cube `[-A, A]^d`. -/
noncomputable def cubeClamp (A : ℕ) (z : Fin d → ℝ) : Fin d → ℝ :=
  fun i => max (-(A : ℝ)) (min (A : ℝ) (z i))

theorem continuous_cubeClamp (A : ℕ) : Continuous (cubeClamp (d := d) A) :=
  continuous_pi fun i => continuous_const.max (continuous_const.min (continuous_apply i))

theorem cubeClamp_mem (A : ℕ) (z : Fin d → ℝ) : cubeClamp A z ∈ cube d A := fun i => by
  simp only [cubeClamp, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by have := (Nat.cast_nonneg A : (0 : ℝ) ≤ A); linarith) (min_le_left _ _)

theorem cubeClamp_of_mem {A : ℕ} {z : Fin d → ℝ} (hz : z ∈ cube d A) : cubeClamp A z = z := by
  funext i
  have h := abs_le.1 (hz i)
  simp only [cubeClamp, min_eq_right h.2, max_eq_right h.1]

theorem scalePt_mem_cube {A n : ℕ} (hn : 1 ≤ n) {x : Site d} (hx : x ∈ symBox d (A * n)) :
    scalePt n x ∈ cube d A := fun i => by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hxi : x i ∈ Finset.Icc (-((A * n : ℕ) : ℤ)) (A * n) := (Fintype.mem_piFinset.1 hx) i
  rw [Finset.mem_Icc] at hxi
  have h1 : |(x i : ℝ)| ≤ (A : ℝ) * n := by
    rw [abs_le]
    constructor
    · exact_mod_cast hxi.1
    · exact_mod_cast hxi.2
  simp only [scalePt, abs_div, abs_of_pos hnpos]
  rw [div_le_iff₀ hnpos]
  exact h1

/-- **The smeared field only reads the test on its cube.** -/
theorem latticeField_congr_cube {A n : ℕ} (hn : 1 ≤ n) {f g : (Fin d → ℝ) → ℝ}
    (h : ∀ z ∈ cube d A, f z = g z) (ω : ConfigSpace (Site d)) :
    latticeField d A n f ω = latticeField d A n g ω := by
  unfold latticeField rescaledSum latticeWeighted testWeights
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [h _ (scalePt_mem_cube hn hx)]

/-- **A limit moment only sees the tests on their cubes.** -/
theorem _root_.StatMech.Ising.Scaling.Transfer.IsMomentLimit.congr_cube
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {k : ℕ} (A : Fin k → ℕ) (hA : ∀ i, 1 ≤ A i) {f g : Fin k → (Fin d → ℝ) → ℝ}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (hfg : ∀ i, ∀ z ∈ cube d (A i), f i z = g i z) : M k A f = M k A g := by
  refine tendsto_nhds_unique (hM k A f hf hA) ((hM k A g hg hA).congr' ?_)
  filter_upwards [hφ.eventually_ge_atTop 1] with m hm
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  exact Finset.prod_congr rfl fun i _ => (latticeField_congr_cube hm (hfg i) ω).symm

/-- **The uniform Lipschitz bound of the limit moments, on the cubes**: bounds and closeness of the
tests are only asked on the cube of each slot. -/
theorem _root_.StatMech.Ising.Scaling.Transfer.IsMomentLimit.sub_le_cube
    (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {k : ℕ} (A : Fin k → ℕ) (hA : ∀ i, 1 ≤ A i) (f g : Fin k → (Fin d → ℝ) → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) {Mb ε : ℝ} (hε : 0 < ε)
    (hfM : ∀ i, ∀ z ∈ cube d (A i), |f i z| ≤ Mb) (hgM : ∀ i, ∀ z ∈ cube d (A i), |g i z| ≤ Mb)
    (hfg : ∀ i, ∀ z ∈ cube d (A i), |f i z - g i z| ≤ ε) :
    |M k A f - M k A g| ≤ momentLipConst d k A Mb * ε := by
  set f' : Fin k → (Fin d → ℝ) → ℝ := fun i => f i ∘ cubeClamp (A i)
  set g' : Fin k → (Fin d → ℝ) → ℝ := fun i => g i ∘ cubeClamp (A i)
  have hf' : ∀ i, Continuous (f' i) := fun i => (hf i).comp (continuous_cubeClamp _)
  have hg' : ∀ i, Continuous (g' i) := fun i => (hg i).comp (continuous_cubeClamp _)
  have e1 : M k A f = M k A f' := hM.congr_cube hφ A hA hf hf' fun i z hz => by
    simp only [f', Function.comp_apply, cubeClamp_of_mem hz]
  have e2 : M k A g = M k A g' := hM.congr_cube hφ A hA hg hg' fun i z hz => by
    simp only [g', Function.comp_apply, cubeClamp_of_mem hz]
  rw [e1, e2]
  exact hM.sub_le hd hφ A hA f' g' hf' hg' hε (fun i y => hfM i _ (cubeClamp_mem _ _))
    (fun i y => hgM i _ (cubeClamp_mem _ _)) (fun i y => hfg i _ (cubeClamp_mem _ _))

/-! ## Chart mirrors preserve the cubes -/

theorem _root_.StatMech.Ising.Scaling.Transfer.ChartMirror.tau_mem_cube
    (c : ChartMirror d) {A : ℕ} {z : Fin d → ℝ}
    (hz : z ∈ cube d A) : c.real.τ z ∈ cube d A := fun k => by
  cases c with
  | coord i =>
    change |(if k = i then -1 else 1) * z k| ≤ A
    rw [abs_mul]
    split_ifs <;> simpa using hz k
  | diag i j hij =>
    exact hz _

/-! ## Box-dense test families -/

variable {Rs : SiteReflection d}

/-- **A box-dense test family for a mirror**: every continuous test supported in the closed
positive half `{L ≥ 0}` is, on every cube `[-A, A]^d`, uniformly approximated by family tests of
box radius `A` that are also supported in `{L ≥ 0}`. -/
def TestFamily.IsBoxDense (T : TestFamily d) (ρ : RealReflection Rs) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∀ g : (Fin d → ℝ) → ℝ, Continuous g → (∀ z, g z ≠ 0 → 0 ≤ ρ.L z) →
    ∀ ε : ℝ, 0 < ε → ∃ j, T.A j = A ∧ (∀ z, T.f j z ≠ 0 → 0 ≤ ρ.L z) ∧
      ∀ z ∈ cube d A, |T.f j z - g z| ≤ ε

/-- The positive-half monomial with the box radii of `p` and new tests `g`. -/
def _root_.StatMech.Ising.Scaling.Transfer.PosMono.withTests
    {ρ : RealReflection Rs} (p : PosMono ρ) (g : Fin p.k → (Fin d → ℝ) → ℝ)
    (hg : ∀ i, Continuous (g i)) (hs : ∀ i z, g i z ≠ 0 → 0 ≤ ρ.L z) : PosMono ρ where
  k := p.k
  A := p.A
  f := g
  one_le := p.one_le
  cont := hg
  supp := hs

/-! ## Close tests give close OS vectors -/

section Norm

variable [hd : Fact (2 < d)] (c : ChartMirror d)

/-- **Close tests give close vectors of `isingOS`**: if the tests `g` are `ε`-close to the tests of
`p` on the cubes and both are bounded by `Mb` there, then `‖[p] - [p with g]‖² ≤ 2 K ε` with the
Lipschitz constant `K` of the doubled monomial. -/
theorem norm_isingVec_sub_sq_le [MomentScales d]
    (p : PosMono c.real) (g : Fin p.k → (Fin d → ℝ) → ℝ)
    (hg : ∀ i, Continuous (g i)) (hs : ∀ i z, g i z ≠ 0 → 0 ≤ c.real.L z) {Mb ε : ℝ} (hε : 0 < ε)
    (hpM : ∀ i, ∀ z ∈ cube d (p.A i), |p.f i z| ≤ Mb)
    (hgM : ∀ i, ∀ z ∈ cube d (p.A i), |g i z| ≤ Mb)
    (hpg : ∀ i, ∀ z ∈ cube d (p.A i), |p.f i z - g i z| ≤ ε) :
    ‖isingVec c p - isingVec c (p.withTests g hg hs)‖ ^ 2 ≤
      2 * (momentLipConst d (p.k + p.k) (Fin.append p.A p.A) Mb * ε) := by
  set q := p.withTests g hg hs
  set K := osKernel (isingMoment hd.out) c.real
  have hM := isMomentLimit_isingMoment (d := d) hd.out
  have hφ := tendsto_isingSubseq (d := d) hd.out
  have hsymm := (isPSDKernel_isingKernel hd.out c).1
  have hin : ∀ a b : PosMono c.real, @inner ℂ _ _ (isingVec c a) (isingVec c b) = (K a b : ℂ) :=
    fun a b => inner_hvec a b
  have hnorm : ‖isingVec c p - isingVec c q‖ ^ 2 = (K p p - K p q) + (K q q - K q p) := by
    rw [@norm_sub_sq ℂ, @norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, hin, hin, hin]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    have hqp : K q p = K p q := hsymm q p
    rw [hqp]
    ring
  have hA2 : ∀ i, 1 ≤ Fin.append p.A p.A i := append_ge_one p.one_le p.one_le
  have hcube : ∀ (h₁ h₂ : Fin p.k → (Fin d → ℝ) → ℝ),
      (∀ i, ∀ z ∈ cube d (p.A i), |h₁ i z| ≤ Mb) → (∀ i, ∀ z ∈ cube d (p.A i), |h₂ i z| ≤ Mb) →
      ∀ i, ∀ z ∈ cube d (Fin.append p.A p.A i),
        |Fin.append (fun i => h₁ i ∘ c.real.τ) h₂ i z| ≤ Mb := by
    intro h₁ h₂ h1 h2 i
    refine Fin.addCases (fun i z hz => ?_) (fun i z hz => ?_) i
    · rw [Fin.append_left] at hz ⊢
      exact h1 i _ (c.tau_mem_cube hz)
    · rw [Fin.append_right] at hz ⊢
      exact h2 i z hz
  have hcont : ∀ h₁ h₂ : Fin p.k → (Fin d → ℝ) → ℝ, (∀ i, Continuous (h₁ i)) →
      (∀ i, Continuous (h₂ i)) → ∀ i, Continuous (Fin.append (fun i => h₁ i ∘ c.real.τ) h₂ i) :=
    fun h₁ h₂ h1 h2 => continuous_append (fun i => (h1 i).comp c.real.cont) h2
  have hclose : ∀ h₁ h₂ h₃ : Fin p.k → (Fin d → ℝ) → ℝ,
      (∀ i, ∀ z ∈ cube d (p.A i), |h₂ i z - h₃ i z| ≤ ε) →
      ∀ i, ∀ z ∈ cube d (Fin.append p.A p.A i),
        |Fin.append (fun i => h₁ i ∘ c.real.τ) h₂ i z -
          Fin.append (fun i => h₁ i ∘ c.real.τ) h₃ i z| ≤ ε := by
    intro h₁ h₂ h₃ h23 i
    refine Fin.addCases (fun i z hz => ?_) (fun i z hz => ?_) i
    · simp only [Fin.append_left, sub_self, abs_zero]; exact hε.le
    · rw [Fin.append_right] at hz
      simp only [Fin.append_right]
      exact h23 i z hz
  have b1 : |K p p - K p q| ≤ momentLipConst d (p.k + p.k) (Fin.append p.A p.A) Mb * ε :=
    hM.sub_le_cube hd.out hφ _ hA2 _ _ (hcont _ _ p.cont p.cont) (hcont _ _ p.cont hg) hε
      (hcube _ _ hpM hpM) (hcube _ _ hpM hgM) (hclose _ _ _ hpg)
  have b2 : |K q q - K q p| ≤ momentLipConst d (p.k + p.k) (Fin.append p.A p.A) Mb * ε :=
    hM.sub_le_cube hd.out hφ _ hA2 _ _ (hcont _ _ hg hg) (hcont _ _ hg p.cont) hε
      (hcube _ _ hgM hgM) (hcube _ _ hgM hpM)
      (hclose _ _ _ fun i z hz => by rw [abs_sub_comm]; exact hpg i z hz)
  rw [hnorm]
  linarith [le_abs_self (K p p - K p q), le_abs_self (K q q - K q p)]

end Norm

/-! ## Clamped tests with a half-space cutoff are box-dense -/

section Cut

instance (A : ℕ) : CompactSpace (cube d A) := isCompact_iff_compactSpace.mp (isCompact_cube A)

/-- The clamp `ℝ^d → [-A, A]^d` as a continuous map into the cube. -/
noncomputable def cubeClampC (A : ℕ) : C(Fin d → ℝ, cube d A) :=
  ⟨fun z => ⟨cubeClamp A z, cubeClamp_mem A z⟩, (continuous_cubeClamp A).subtype_mk _⟩

theorem cubeClampC_of_mem {A : ℕ} {z : Fin d → ℝ} (hz : z ∈ cube d A) :
    cubeClampC A z = ⟨z, hz⟩ :=
  Subtype.ext (cubeClamp_of_mem hz)

/-- The half-space cutoff `t ↦ min 1 (m · max t 0)`. -/
noncomputable def halfCut (m : ℕ) (t : ℝ) : ℝ := min 1 (m * max t 0)

theorem continuous_halfCut (m : ℕ) : Continuous (halfCut m) :=
  continuous_const.min (continuous_const.mul (continuous_id.max continuous_const))

theorem halfCut_nonneg (m : ℕ) (t : ℝ) : 0 ≤ halfCut m t :=
  le_min zero_le_one (mul_nonneg (Nat.cast_nonneg m) (le_max_right _ _))

theorem halfCut_le_one (m : ℕ) (t : ℝ) : halfCut m t ≤ 1 := min_le_left _ _

theorem halfCut_of_nonpos (m : ℕ) {t : ℝ} (ht : t ≤ 0) : halfCut m t = 0 := by
  simp [halfCut, max_eq_right ht]

theorem halfCut_of_one_le {m : ℕ} {t : ℝ} (ht : 1 ≤ m * t) : halfCut m t = 1 := by
  have h0 : 0 ≤ t := by
    by_contra h
    have : (m : ℝ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (by linarith)
    linarith
  simp only [halfCut, max_eq_left h0]
  exact min_eq_left ht

theorem _root_.StatMech.Ising.Scaling.Transfer.ChartMirror.continuous_L (c : ChartMirror d) :
    Continuous c.real.L := by
  cases c with
  | coord i => exact continuous_apply i
  | diag i j hij => exact (continuous_apply i).sub (continuous_apply j)

/-- A normal direction of a chart mirror: `L (z - t v) = L z - t`. -/
def _root_.StatMech.Ising.Scaling.Transfer.ChartMirror.normal : ChartMirror d → Fin d → ℝ
  | .coord i => Pi.single i 1
  | .diag i _ _ => Pi.single i 1

theorem _root_.StatMech.Ising.Scaling.Transfer.ChartMirror.L_sub_normal (c : ChartMirror d)
    (z : Fin d → ℝ) (t : ℝ) : c.real.L (z - t • c.normal) = c.real.L z - t := by
  cases c with
  | coord i =>
    change (z - t • (Pi.single i (1 : ℝ) : Fin d → ℝ)) i = z i - t
    simp
  | diag i j hij =>
    change (z - t • (Pi.single i (1 : ℝ) : Fin d → ℝ)) i -
      (z - t • (Pi.single i (1 : ℝ) : Fin d → ℝ)) j = z i - z j - t
    simp [Ne.symm hij]
    ring

/-- A continuous test supported in `{L ≥ 0}` vanishes on the mirror and below it. -/
theorem eq_zero_of_L_nonpos (c : ChartMirror d) {g : (Fin d → ℝ) → ℝ} (hg : Continuous g)
    (hs : ∀ z, g z ≠ 0 → 0 ≤ c.real.L z) {z : Fin d → ℝ} (hz : c.real.L z ≤ 0) : g z = 0 := by
  have hbelow : ∀ t : ℝ, 0 < t → g (z - t • c.normal) = 0 := fun t ht => by
    by_contra hne
    have := hs _ hne
    rw [c.L_sub_normal] at this
    linarith
  have hc : Continuous fun t : ℝ => g (z - t • c.normal) :=
    hg.comp (continuous_const.sub (continuous_id.smul continuous_const))
  have hlim : Tendsto (fun t : ℝ => g (z - t • c.normal)) (𝓝[>] 0) (𝓝 (g z)) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have h0 : Tendsto (fun t : ℝ => g (z - t • c.normal)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hbelow t ht).symm)
  exact tendsto_nhds_unique hlim h0

/-- The clamped, cut-off test `z ↦ h(clamp z) · halfCut m (L z)` of a continuous `h` on the cube. -/
noncomputable def cutTest (c : ChartMirror d) (A m : ℕ) (h : C(cube d A, ℝ)) (z : Fin d → ℝ) : ℝ :=
  h (cubeClampC A z) * halfCut m (c.real.L z)

theorem continuous_cutTest (c : ChartMirror d) (A m : ℕ) (h : C(cube d A, ℝ)) :
    Continuous (cutTest c A m h) :=
  (h.continuous.comp (cubeClampC A).continuous).mul ((continuous_halfCut m).comp c.continuous_L)

theorem abs_cutTest_le (c : ChartMirror d) (A m : ℕ) (h : C(cube d A, ℝ)) (z : Fin d → ℝ) :
    |cutTest c A m h z| ≤ ‖h‖ := by
  rw [cutTest, abs_mul, abs_of_nonneg (halfCut_nonneg _ _)]
  calc |h (cubeClampC A z)| * halfCut m (c.real.L z) ≤ ‖h‖ * 1 :=
        mul_le_mul (by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm (cubeClampC A z))
          (halfCut_le_one _ _) (halfCut_nonneg _ _) (norm_nonneg _)
    _ = ‖h‖ := mul_one _

theorem cutTest_supp (c : ChartMirror d) (A m : ℕ) (h : C(cube d A, ℝ)) (z : Fin d → ℝ)
    (hz : cutTest c A m h z ≠ 0) : 0 ≤ c.real.L z := by
  by_contra hneg
  exact hz (by rw [cutTest, halfCut_of_nonpos m (le_of_lt (not_le.1 hneg)), mul_zero])

/-- **A cutoff scale for every target**: for a continuous `g` supported in `{L ≥ 0}` there is `m`
such that every `h` that is `ε/2`-close to `g` on the cube gives a cut-off test `ε`-close to `g`
there. -/
theorem exists_cut_scale (c : ChartMirror d) (A : ℕ) {g : (Fin d → ℝ) → ℝ} (hg : Continuous g)
    (hs : ∀ z, g z ≠ 0 → 0 ≤ c.real.L z) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ h : C(cube d A, ℝ), (∀ z : cube d A, |h z - g z| ≤ ε / 2) →
      ∀ z ∈ cube d A, |cutTest c A m h z - g z| ≤ ε := by
  set C : Set (Fin d → ℝ) := cube d A ∩ {z | ε / 2 ≤ |g z|} with hC
  have hCc : IsCompact C :=
    (isCompact_cube A).inter_right (isClosed_le continuous_const hg.abs)
  have hpos : ∀ z ∈ C, 0 < c.real.L z := fun z hz => by
    by_contra hle
    have := eq_zero_of_L_nonpos c hg hs (not_lt.1 hle)
    have h2 := hz.2
    simp only [Set.mem_ofPred_eq, this, abs_zero] at h2
    linarith
  obtain ⟨μ, hμ, hμC⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ C, μ ≤ c.real.L z := by
    rcases C.eq_empty_or_nonempty with hE | hne
    · exact ⟨1, one_pos, fun z hz => by rw [hE] at hz; exact hz.elim⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hCc.exists_isMinOn hne c.continuous_L.continuousOn
      exact ⟨c.real.L z₀, hpos z₀ hz₀, fun z hz => hmin hz⟩
  refine ⟨⌈1 / μ⌉₊, fun h hh z hz => ?_⟩
  set u := halfCut ⌈1 / μ⌉₊ (c.real.L z)
  have hu0 : 0 ≤ u := halfCut_nonneg _ _
  have hu1 : u ≤ 1 := halfCut_le_one _ _
  have hhz : |h ⟨z, hz⟩ - g z| ≤ ε / 2 := hh ⟨z, hz⟩
  rw [cutTest, cubeClampC_of_mem hz]
  have hsplit : h ⟨z, hz⟩ * u - g z = u * (h ⟨z, hz⟩ - g z) - (1 - u) * g z := by ring
  rw [hsplit]
  have hrest : (1 - u) * |g z| ≤ ε / 2 := by
    by_cases hzC : z ∈ C
    · have hL := hμC z hzC
      have h1 : 1 ≤ (⌈1 / μ⌉₊ : ℝ) * c.real.L z := by
        have hc1 : 1 / μ ≤ ⌈1 / μ⌉₊ := Nat.le_ceil _
        calc (1 : ℝ) = (1 / μ) * μ := by field_simp
          _ ≤ (⌈1 / μ⌉₊ : ℝ) * c.real.L z :=
            mul_le_mul hc1 hL hμ.le (le_trans (by positivity) hc1)
      have hu : u = 1 := halfCut_of_one_le h1
      rw [hu, sub_self, zero_mul]; linarith
    · have hg2 : |g z| < ε / 2 := by
        by_contra hge
        exact hzC ⟨hz, not_lt.1 hge⟩
      nlinarith [abs_nonneg (g z)]
  calc |u * (h ⟨z, hz⟩ - g z) - (1 - u) * g z|
      ≤ |u * (h ⟨z, hz⟩ - g z)| + |(1 - u) * g z| := abs_sub _ _
    _ = u * |h ⟨z, hz⟩ - g z| + (1 - u) * |g z| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - u)]
    _ ≤ 1 * (ε / 2) + ε / 2 := by
        have := mul_le_mul hu1 hhz (abs_nonneg _) zero_le_one
        linarith
    _ = ε := by ring

/-- **A family containing the cut-off tests of a dense set of cube functions is box-dense**: if for
every box radius `A ≥ 1`, every cutoff scale `m` and every `h` in a dense set `D A` of
`C([-A, A]^d)`
some family test of radius `A` is `z ↦ h(clamp z) · halfCut m (L z)`, then the family is box-dense
for the chart mirror. -/
theorem isBoxDense_of_cutTests {T : TestFamily d} (c : ChartMirror d)
    (D : (A : ℕ) → Set C(cube d A, ℝ)) (hD : ∀ A, Dense (D A))
    (hT : ∀ A, 1 ≤ A → ∀ m : ℕ, ∀ h ∈ D A, ∃ j, T.A j = A ∧ ∀ z, T.f j z = cutTest c A m h z) :
    T.IsBoxDense c.real := by
  intro A hA g hg hs ε hε
  obtain ⟨m, hm⟩ := exists_cut_scale c A hg hs hε
  set g' : C(cube d A, ℝ) := ⟨fun z => g z, hg.comp continuous_subtype_val⟩
  obtain ⟨h, hhD, hdist⟩ := (hD A).exists_dist_lt g' (half_pos hε)
  obtain ⟨j, hjA, hjf⟩ := hT A hA m h hhD
  refine ⟨j, hjA, fun z hz => ?_, fun z hz => ?_⟩
  · rw [hjf] at hz
    exact cutTest_supp c A m h z hz
  · rw [hjf]
    refine hm h (fun w => ?_) z hz
    have := ContinuousMap.dist_apply_le_dist (f := h) (g := g') w
    rw [Real.dist_eq] at this
    exact this.trans (by rw [dist_comm] at hdist; linarith)

/-- **Box-dense families exist** for every chart mirror (cut-off tests of a dense sequence in each
`C([-A, A]^d)`; the cube is compact, so these spaces are separable). -/
theorem exists_isBoxDense (c : ChartMirror d) : ∃ T : TestFamily d, T.IsBoxDense c.real := by
  have hu : ∀ A : ℕ, ∃ u : ℕ → C(cube d A, ℝ), DenseRange u :=
    fun A => TopologicalSpace.exists_dense_seq _
  choose u hu using hu
  let e : ℕ ≃ ℕ × ℕ × ℕ := (Denumerable.eqv (ℕ × ℕ × ℕ)).symm
  let T : TestFamily d :=
    { A := fun j => (e j).1 + 1
      f := fun j => cutTest c ((e j).1 + 1) (e j).2.1 (u ((e j).1 + 1) (e j).2.2)
      one_le := fun j => Nat.le_add_left 1 _
      cont := fun j => continuous_cutTest c _ _ _
      bdd := fun j => ⟨_, abs_cutTest_le c _ _ _⟩ }
  refine ⟨T, isBoxDense_of_cutTests c (fun A => Set.range (u A)) (fun A => hu A) ?_⟩
  rintro A hA m h ⟨n, rfl⟩
  obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
  refine ⟨e.symm (A', m, n), ?_, fun z => ?_⟩
  · change (e (e.symm (A', m, n))).1 + 1 = A' + 1
    rw [e.apply_symm_apply]
  · change cutTest c ((e (e.symm (A', m, n))).1 + 1) (e (e.symm (A', m, n))).2.1
      (u ((e (e.symm (A', m, n))).1 + 1) (e (e.symm (A', m, n))).2.2) z = _
    rw [e.apply_symm_apply]

end Cut

/-! ## Closed subspaces of a kernel Hilbert space -/

section KernelClosed

variable {ι : Type*} {K : ι → ι → ℝ} [Fact (IsPSDKernel K)]

/-- A finitely supported family as a vector of the kernel space. -/
def kernelOfFinsupp (u : ι →₀ ℂ) : KernelSpace K := u

/-- **A closed subspace of a kernel Hilbert space containing every basis vector is everything.** -/
theorem mem_of_hvec_mem (S : Submodule ℂ (KernelHilbert K))
    (hS : IsClosed (S : Set (KernelHilbert K)))
    (h : ∀ a, hvec (K := K) a ∈ S) (y : KernelHilbert K) : y ∈ S := by
  have key : ∀ u : ι →₀ ℂ,
      ((kernelOfFinsupp (K := K) u : KernelSpace K) : KernelHilbert K) ∈ S := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero =>
      have e : kernelOfFinsupp (K := K) 0 = 0 := rfl
      rw [e, Completion.coe_zero]
      exact S.zero_mem
    | add u v hu hv =>
      have e : kernelOfFinsupp (K := K) (u + v) = kernelOfFinsupp u + kernelOfFinsupp v := rfl
      rw [e, Completion.coe_add]
      exact S.add_mem hu hv
    | single a r =>
      have e : kernelOfFinsupp (K := K) (Finsupp.single a r) = r • KernelSpace.kvec a := by
        change Finsupp.single a r = r • Finsupp.single a (1 : ℂ)
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e, Completion.coe_smul]
      exact S.smul_mem r (h a)
  induction y using Completion.induction_on with
  | hp => exact hS
  | ih x => exact key x

end KernelClosed

/-! ## Density: the family part is all of `isingOS` -/

section Dense

variable {T : TestFamily d} [hd : Fact (2 < d)] {c : ChartMirror d}

omit hd in
/-- A family monomial with the box radii of `p` is `p` with the family tests. -/
theorem FamMono.toPos_eq (p : PosMono c.real) (j : Fin p.k → ℕ) (hA : ∀ i, T.A (j i) = p.A i)
    (hs : ∀ i z, T.f (j i) z ≠ 0 → 0 ≤ c.real.L z) :
    (⟨p.k, j, hs⟩ : FamMono T c.real).toPos =
      p.withTests (fun i => T.f (j i)) (fun _ => T.cont _) hs := by
  have h : (fun i => T.A (j i)) = p.A := funext hA
  unfold FamMono.toPos PosMono.withTests
  congr

/-- **Every monomial of `isingOS` is a limit of family monomials** (box-dense family). -/
theorem exists_famMono_near [MomentScales d]
    (hT : T.IsBoxDense c.real) (p : PosMono c.real) {η : ℝ} (hη : 0 < η) :
    ∃ a : FamMono T c.real, ‖isingVec c p - isingVec c a.toPos‖ < η := by
  -- a bound of the tests of `p` on their cubes
  have hB : ∀ i, ∃ B, ∀ z ∈ cube d (p.A i), |p.f i z| ≤ B := fun i => by
    obtain ⟨B, hB⟩ := (isCompact_cube (p.A i)).exists_bound_of_continuousOn
      (p.cont i).continuousOn
    exact ⟨B, fun z hz => by simpa [Real.norm_eq_abs] using hB z hz⟩
  choose B hB using hB
  set Bm : ℝ := ∑ i, |B i| with hBm
  have hBm' : ∀ i, ∀ z ∈ cube d (p.A i), |p.f i z| ≤ Bm := fun i z hz =>
    (hB i z hz).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  set Lc := momentLipConst d (p.k + p.k) (Fin.append p.A p.A) (Bm + 1)
  set ε : ℝ := min 1 (η ^ 2 / (2 * (2 * |Lc| + 1))) with hε
  have hden : 0 < 2 * |Lc| + 1 := by positivity
  have hεpos : 0 < ε := lt_min one_pos (div_pos (pow_pos hη 2) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ η ^ 2 / (2 * (2 * |Lc| + 1)) := min_le_right _ _
  have hj : ∀ i, ∃ j, T.A j = p.A i ∧ (∀ z, T.f j z ≠ 0 → 0 ≤ c.real.L z) ∧
      ∀ z ∈ cube d (p.A i), |T.f j z - p.f i z| ≤ ε / 2 := fun i =>
    hT (p.A i) (p.one_le i) (p.f i) (p.cont i) (p.supp i) (ε / 2) (half_pos hεpos)
  choose j hjA hjs hjc using hj
  refine ⟨⟨p.k, j, hjs⟩, ?_⟩
  rw [FamMono.toPos_eq p j hjA hjs]
  have hgM : ∀ i, ∀ z ∈ cube d (p.A i), |T.f (j i) z| ≤ Bm + 1 := fun i z hz => by
    have h1 := hjc i z hz
    have h2 := hBm' i z hz
    have : |T.f (j i) z| ≤ |T.f (j i) z - p.f i z| + |p.f i z| := by
      simpa using abs_add_le (T.f (j i) z - p.f i z) (p.f i z)
    linarith
  have hsq := norm_isingVec_sub_sq_le c p (fun i => T.f (j i)) (fun _ => T.cont _) hjs
    hεpos (Mb := Bm + 1) (fun i z hz => (hBm' i z hz).trans (by linarith))
    hgM (fun i z hz => by
      rw [abs_sub_comm]; exact (hjc i z hz).trans (by linarith))
  have hLe : 2 * (Lc * ε) ≤ (2 * |Lc| + 1) * ε := by
    nlinarith [le_abs_self Lc, abs_nonneg Lc]
  have hlt : (2 * |Lc| + 1) * ε < η ^ 2 := by
    have h1 : (2 * |Lc| + 1) * ε ≤ (2 * |Lc| + 1) * (η ^ 2 / (2 * (2 * |Lc| + 1))) :=
      mul_le_mul_of_nonneg_left hε2 hden.le
    have h2 : (2 * |Lc| + 1) * (η ^ 2 / (2 * (2 * |Lc| + 1))) = η ^ 2 / 2 := by
      field_simp
    have h3 : 0 < η ^ 2 := pow_pos hη 2
    linarith
  have hsq' : ‖isingVec c p - isingVec c (p.withTests (fun i => T.f (j i))
      (fun _ => T.cont _) hjs)‖ ^ 2 < η ^ 2 := lt_of_le_of_lt (hsq.trans hLe) hlt
  exact lt_of_pow_lt_pow_left₀ 2 hη.le hsq'

variable (T c)

theorem isClosed_range_toIsingOSₗᵢ [MomentScales d] :
    IsClosed (Set.range (toIsingOSₗᵢ T c)) :=
  (toIsingOSₗᵢ T c).isometry.isClosedEmbedding.isClosed_range

variable {T c}

theorem isingVec_mem_range [MomentScales d] (hT : T.IsBoxDense c.real) (p : PosMono c.real) :
    isingVec c p ∈ Set.range (toIsingOSₗᵢ T c) := by
  rw [← (isClosed_range_toIsingOSₗᵢ T c).closure_eq, Metric.mem_closure_iff]
  intro η hη
  obtain ⟨a, ha⟩ := exists_famMono_near hT p hη
  exact ⟨_, ⟨hvec a, toIsingOSₗᵢ_hvec a⟩, by rwa [dist_eq_norm]⟩

/-- **For a box-dense family, the family part is all of `isingOS`.** -/
theorem surjective_toIsingOSₗᵢ [MomentScales d] (hT : T.IsBoxDense c.real) :
    Function.Surjective (toIsingOSₗᵢ T c) := by
  set S : Submodule ℂ (isingOS d c) := LinearMap.range (toIsingOSₗᵢ T c).toLinearMap
  have hS : (S : Set (isingOS d c)) = Set.range (toIsingOSₗᵢ T c) := LinearMap.coe_range _
  have hcl : IsClosed (S : Set (isingOS d c)) := hS ▸ isClosed_range_toIsingOSₗᵢ T c
  intro y
  have h : y ∈ S := mem_of_hvec_mem S hcl (fun a => by
    have h := isingVec_mem_range hT a
    rw [← hS] at h
    exact h) y
  exact h

/-- **For a box-dense family, the family OS space is `isingOS d c`.** -/
noncomputable def toIsingOSₗᵢₑ [MomentScales d] (hT : T.IsBoxDense c.real) :
    KernelHilbert (famKernel T c.real hd.out) ≃ₗᵢ[ℂ] isingOS d c :=
  LinearIsometryEquiv.ofSurjective (toIsingOSₗᵢ T c) (surjective_toIsingOSₗᵢ hT)

/-! ## `isingOS` is the reflection space of the limit law -/

variable (F : FamilyReflection T c.real)

/-- The family OS space maps onto the reflection space of the law: the family monomials span the
pre-Hilbert space `OSVec`, and the range of an isometry from a complete space is closed. -/
theorem surjective_toLawOSₗᵢ [MomentScales d] : Function.Surjective (toLawOSₗᵢ F) := by
  set S : Submodule ℂ (Completion (OSVec (lawReflL2 hd.out F) (lawSpan (T := T) (c := c)))) :=
    LinearMap.range (toLawOSₗᵢ F).toLinearMap
  have hcl : IsClosed
      (S : Set (Completion (OSVec (lawReflL2 hd.out F) (lawSpan (T := T) (c := c))))) := by
    rw [LinearMap.coe_range]
    exact (toLawOSₗᵢ F).isometry.isClosedEmbedding.isClosed_range
  intro y
  have : y ∈ S := by
    induction y using Completion.induction_on with
    | hp => exact hcl
    | ih v =>
      obtain ⟨x, hx⟩ := v.vec_mem
      refine ⟨(x : KernelSpace _), ?_⟩
      change toLawOSₗᵢ F x = _
      rw [toLawOSₗᵢ, gramOSₗᵢ, completionₗᵢ_coe]
      congr 1
      exact OSVec.ext' hx
  exact this

/-- **`isingOS` is isometrically isomorphic to the reflection space of the limit law** (box-dense
family with a reflection `F`): `[∏ Φ(f_i)] ↦ [∏ X(f_i)]` on family monomials. -/
noncomputable def isingOSLawₗᵢₑ [MomentScales d] (hT : T.IsBoxDense c.real) :
    isingOS d c ≃ₗᵢ[ℂ] Completion (OSVec (lawReflL2 hd.out F) (lawSpan (T := T) (c := c))) :=
  (toIsingOSₗᵢₑ hT).symm.trans
    (LinearIsometryEquiv.ofSurjective (toLawOSₗᵢ F) (surjective_toLawOSₗᵢ F))

/-- On family monomials the isomorphism is `[a] ↦ [∏ X(f (j i))]`. -/
theorem isingOSLawₗᵢₑ_isingVec [MomentScales d] (hT : T.IsBoxDense c.real) (a : FamMono T c.real) :
    isingOSLawₗᵢₑ F hT (isingVec c a.toPos) =
      ((OSVec.mk (monoL2 hd.out a) ⟨KernelSpace.kvec a, gramMap_kvec _ a⟩ :
        OSVec (lawReflL2 hd.out F) (lawSpan (T := T) (c := c))) : Completion _) := by
  have h : (toIsingOSₗᵢₑ hT).symm (isingVec c a.toPos) = hvec a := by
    rw [LinearIsometryEquiv.symm_apply_eq]
    exact (toIsingOSₗᵢ_hvec a).symm
  change LinearIsometryEquiv.ofSurjective (toLawOSₗᵢ F) (surjective_toLawOSₗᵢ F)
    ((toIsingOSₗᵢₑ hT).symm (isingVec c a.toPos)) = _
  rw [h]
  exact toLawOSₗᵢ_hvec F a

/-- **Every monomial of `isingOS`, with arbitrary continuous tests, lives in the law's reflection
space** with the moment inner products: `⟪E[p], E[q]⟫ = M(Θ p · q)`. -/
theorem inner_isingOSLawₗᵢₑ_isingVec [MomentScales d]
    (hT : T.IsBoxDense c.real) (p q : PosMono c.real) :
    @inner ℂ _ _ (isingOSLawₗᵢₑ F hT (isingVec c p)) (isingOSLawₗᵢₑ F hT (isingVec c q)) =
      isingMoment hd.out (p.k + q.k) (Fin.append p.A q.A)
        (Fin.append (fun i => p.f i ∘ c.real.τ) q.f) := by
  rw [LinearIsometryEquiv.inner_map_map, inner_isingVec]

end Dense

/-- **The density statement is not vacuous**: for every chart mirror some test family makes the
family part all of `isingOS d c`. -/
theorem exists_surjective_toIsingOSₗᵢ [MomentScales d] [Fact (2 < d)] (c : ChartMirror d) :
    ∃ T : TestFamily d, Function.Surjective (toIsingOSₗᵢ T c) := by
  obtain ⟨T, hT⟩ := exists_isBoxDense c
  exact ⟨T, surjective_toIsingOSₗᵢ hT⟩

end StatMech.Ising.Scaling.Law
