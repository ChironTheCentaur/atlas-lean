/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSuppModel

/-!
# Box Independence of Supported OS Vectors, and the Chart Map on Family Monomials

Supplement to `LawSuppModel` (Z. Qiu, arXiv:2612.26587, `sec:rp`). A compactly supported monomial
(`CMono`) carries its canonical box `a.box`, while a family monomial carries the family's boxes
`T.A (j i)`. For supported tests the limit moments do not see the boxes
(`IsMomentLimit.box_indep`), so neither do the OS vectors:

* `supportedIn_comp_tau`: a chart mirror keeps a test supported in its cube;
* `isingMoment_box_eq`: the limit moment is the same for any two boxes in which every test is
  supported;
* `PosMono.withBoxes`, `isingVec_withBoxes`: **re-boxing a supported monomial does not change its
  vector in `isingOS`** (all four kernel values of `p` and its re-boxed copy agree);
* `FamMono.goodTests`, `FamMono.toCMono`: a supported family monomial as a compactly supported
  monomial; `cToIsingOSₗᵢ_toCMono`: its chart vector is its `isingOS` vector;
* `chartToLawEₗᵢ_toCMono`, `chartToLawEₗᵢ_hvec_famTests`: **the chart map on a chart monomial of
  family tests is `[∏ X(f (j i))]`**, the same right side as `toLawSuppₗᵢ_isingVec`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law

open MeasureTheory Filter Topology UniformSpace
open StatMech.Lattice StatMech.Ising StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.ReflectionSemigroup
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.LawSlab
open StatMech.Ising.Scaling.LawPairing

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

variable {d : ℕ}

/-! ## Boxes do not matter for supported tests -/

/-- A chart mirror keeps a test supported in the cube of radius `A`. -/
theorem supportedIn_comp_tau (c : ChartMirror d) {A : ℕ} {g : (Fin d → ℝ) → ℝ}
    (hg : SupportedIn (A : ℝ) g) : SupportedIn (A : ℝ) (g ∘ c.real.τ) := by
  intro y hy
  have h1 : c.real.τ y ∈ cube d A := hg _ hy
  have h2 := c.tau_mem_cube h1
  rw [c.tau_tau] at h2
  exact h2

/-- **The limit moment does not depend on the boxes** as long as every test is supported in both. -/
theorem isingMoment_box_eq [MomentScales d]
    (hd : 2 < d) {k : ℕ} {A A' : Fin k → ℕ} (h1 : ∀ i, 1 ≤ A i)
    (h1' : ∀ i, 1 ≤ A' i) {f : Fin k → (Fin d → ℝ) → ℝ} (hf : ∀ i, Continuous (f i))
    (hs : ∀ i, SupportedIn (A i : ℝ) (f i)) (hs' : ∀ i, SupportedIn (A' i : ℝ) (f i)) :
    isingMoment hd k A f = isingMoment hd k A' f := by
  have hM := isMomentLimit_isingMoment hd
  have hφ := tendsto_isingSubseq hd
  rw [hM.box_indep hφ (A' := fun i => max (A i) (A' i)) (fun i => le_max_left _ _) h1 hf hs,
    hM.box_indep hφ (A' := fun i => max (A i) (A' i)) (fun i => le_max_right _ _) h1' hf hs']

variable {Rs : SiteReflection d}

/-- The monomial `p` with new box radii. -/
def _root_.StatMech.Ising.Scaling.Transfer.PosMono.withBoxes {ρ : RealReflection Rs}
    (p : PosMono ρ) (A' : Fin p.k → ℕ) (h1 : ∀ i, 1 ≤ A' i) : PosMono ρ :=
  ⟨p.k, A', p.f, h1, p.cont, p.supp⟩

section Vec

variable [hd : Fact (2 < d)] (c : ChartMirror d)

/-- **Re-boxing a supported monomial does not change its `isingOS` vector.** -/
theorem isingVec_withBoxes [MomentScales d] (p : PosMono c.real) (hp : p.IsSupp) (A' : Fin p.k → ℕ)
    (h1' : ∀ i, 1 ≤ A' i) (hs' : ∀ i, SupportedIn (A' i : ℝ) (p.f i)) :
    isingVec c (p.withBoxes A' h1') = isingVec c p := by
  set q := p.withBoxes A' h1'
  set K := osKernel (isingMoment hd.out) c.real
  set G := Fin.append (fun i => p.f i ∘ c.real.τ) p.f
  have hG : ∀ i, Continuous (G i) :=
    continuous_append (fun i => (p.cont i).comp c.real.cont) p.cont
  -- every test of the doubled monomial is supported in any admissible pair of boxes
  have hsupp : ∀ X Y : Fin p.k → ℕ, (∀ i, SupportedIn (X i : ℝ) (p.f i)) →
      (∀ i, SupportedIn (Y i : ℝ) (p.f i)) →
        ∀ i, SupportedIn ((Fin.append X Y i : ℕ) : ℝ) (G i) := by
    intro X Y hX hY i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [G, Fin.append_left]
      exact supportedIn_comp_tau c (hX i)
    · simp only [G, Fin.append_right]
      exact hY i
  have hall : ∀ (X Y : Fin p.k → ℕ) (hX : ∀ i, 1 ≤ X i) (hY : ∀ i, 1 ≤ Y i),
      (∀ i, SupportedIn (X i : ℝ) (p.f i)) → (∀ i, SupportedIn (Y i : ℝ) (p.f i)) →
      K (p.withBoxes X hX) (p.withBoxes Y hY) = K p p := by
    intro X Y hX hY hXs hYs
    exact isingMoment_box_eq hd.out (append_ge_one hX hY) (append_ge_one p.one_le p.one_le) hG
      (hsupp X Y hXs hYs) (hsupp p.A p.A hp hp)
  have hqq : K q q = K p p := hall A' A' h1' h1' hs' hs'
  have hqp : K q p = K p p := hall A' p.A h1' p.one_le hs' hp
  have hpq : K p q = K p p := hall p.A A' p.one_le h1' hp hs'
  have hin : ∀ a b : PosMono c.real, ⟪isingVec c a, isingVec c b⟫ = (K a b : ℂ) :=
    fun a b => inner_hvec a b
  have hnorm : ‖isingVec c q - isingVec c p‖ ^ 2 = (K q q - K q p) + (K p p - K p q) := by
    rw [@norm_sub_sq ℂ, @norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, hin, hin, hin]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    rw [hpq, hqp]
    ring
  rw [hqq, hqp, hpq] at hnorm
  have h0 : ‖isingVec c q - isingVec c p‖ = 0 := by
    have : ‖isingVec c q - isingVec c p‖ ^ 2 = 0 := by rw [hnorm]; ring
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

end Vec

/-! ## Family monomials as compactly supported monomials -/

section Fam

variable {T : TestFamily d} [hd : Fact (2 < d)] {c : ChartMirror d}

omit hd in
/-- The tests of a supported family monomial are admissible. -/
theorem FamMono.goodTests (a : FamMono T c.real) (ha : a.toPos.IsSupp) :
    GoodTests c.real (fun i => T.f (a.j i)) where
  cont _ := T.cont _
  bdd := ⟨∑ i, T.A (a.j i), fun i => (ha i).mono (by
    exact_mod_cast Finset.single_le_sum (f := fun i => T.A (a.j i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))⟩
  supp := a.supp

omit hd in
/-- A supported family monomial as a compactly supported monomial (canonical box). -/
noncomputable def FamMono.toCMono (a : FamMono T c.real) (ha : a.toPos.IsSupp) : CMono c.real :=
  CMono.of (fun i => T.f (a.j i)) (a.goodTests ha)

/-- **The vector of a chart monomial of family tests is the family vector**, whatever the boxes. -/
theorem isingVec_of_famTests [MomentScales d] (a : FamMono T c.real) (ha : a.toPos.IsSupp)
    (h : GoodTests c.real (fun i => T.f (a.j i))) :
    isingVec c (CMono.of (fun i => T.f (a.j i)) h).toPos = isingVec c a.toPos :=
  isingVec_withBoxes c a.toPos ha (fun _ => (CMono.of _ h).box) (fun _ => (CMono.of _ h).one_le_box)
    (CMono.of _ h).supportedIn_box

theorem cToIsingOSₗᵢ_toCMono [MomentScales d] (a : FamMono T c.real) (ha : a.toPos.IsSupp) :
    cToIsingOSₗᵢ c (hvec (a.toCMono ha)) = isingVec c a.toPos := by
  rw [cToIsingOSₗᵢ_hvec]
  exact isingVec_of_famTests a ha _

variable (F : FamilyReflection T c.real)

/-- **The chart map on a chart monomial of family tests**: `[∏ X(f (j i))]` (canonical box of the
chart monomial, family boxes on the right). -/
theorem chartToLawEₗᵢ_hvec_famTests [MomentScales d]
    (hT : LawL4.IsSuppDense T c.real) (a : FamMono T c.real)
    (ha : a.toPos.IsSupp) (h : GoodTests c.real (fun i => T.f (a.j i))) :
    chartToLawEₗᵢ F hT (hvec (CMono.of (fun i => T.f (a.j i)) h)) =
      ((OSVec.mk (monoL2 hd.out a) (lawSpan_le_halfV ⟨KernelSpace.kvec a, gramMap_kvec _ a⟩) :
        OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd.out F))
          (halfV (T := T) (posIdx T c.real) hd.out)) : lawE F) := by
  rw [chartToLawEₗᵢ_hvec]
  have e : (⟨isingVec c (CMono.of (fun i => T.f (a.j i)) h).toPos,
      isingVec_mem_suppOS c _ ((CMono.of _ h).isSupp_toPos c)⟩ : suppOS d c) =
      ⟨isingVec c a.toPos, isingVec_mem_suppOS c _ ha⟩ :=
    Subtype.ext (isingVec_of_famTests a ha h)
  rw [e]
  exact toLawSuppₗᵢ_isingVec F hT a ha

theorem chartToLawEₗᵢ_toCMono [MomentScales d]
    (hT : LawL4.IsSuppDense T c.real) (a : FamMono T c.real)
    (ha : a.toPos.IsSupp) :
    chartToLawEₗᵢ F hT (hvec (a.toCMono ha)) =
      ((OSVec.mk (monoL2 hd.out a) (lawSpan_le_halfV ⟨KernelSpace.kvec a, gramMap_kvec _ a⟩) :
        OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd.out F))
          (halfV (T := T) (posIdx T c.real) hd.out)) : lawE F) :=
  chartToLawEₗᵢ_hvec_famTests F hT a ha _

end Fam

end StatMech.Ising.Scaling.Law
