/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawL4Rep
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawStationary

/-!
# Offset Coefficients Approximated by Family Monomials

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`: the outer coefficients `A_p`, `C_q` of the separated-block identity are the
offset Fourier coefficients, taken in `L⁴`, of products of smeared fields of the shifted outer
tests, and the form across the slab is computed on them by linearity of the smeared field and the
law moments. This file states that link in the shape the block identity consumes.

* `MonoApprox T hd ι f G R`: an `Lᵖ` variable `f` that is the `Lᵖ` limit of family monomials
  `∏ x_{j n i}`, whose tests `T.f (ι (j n i))` (read through an index map `ι`, the identity or a
  reflection index involution) converge uniformly to fixed tests `G`, with box radii `R`;
* `MonoApprox.toSlabApprox`: three of them (the outer factors in `L⁴` through `θ` and `σ`, the
  block in `L²`) are the `SlabApprox` of `LawStationary`, so
  `MonoApprox.triForm_eq_isingMoment` computes the form across the slab as a limit moment;
* `MonoApprox.reflect`: an approximation with `ι = id` and a family reflection give one through the
  index involution with the reflected tests `G ∘ τ`;
* `OffsetCoeffRep T hd χ a G R`: the coefficients `a p` are the offset coefficients `coeffE χ u p`
  (normalisation and phase of `OddOrder.offsetCoeff`) of a map `u` whose value at each offset `A`
  with `χ A ≠ 0` is `MonoApprox`-approximated with tests `G A`;
* `OffsetCoeffRep.triForm_coeff`: the form of two coefficients is the double offset integral of the
  forms of the pointwise variables (bounded trilinear `triForm` through the Bochner integrals).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.LawL4

open Filter Topology MeasureTheory Complex Set
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.LatticeReflection
open scoped ENNReal Real

variable {d : ℕ} (T : TestFamily d) (hd : 2 < d)

/-! ## One factor -/

/-- **An `Lᵖ` variable approximated by family monomials**: `f` is the `Lᵖ` limit of the classes of
`∏_i x_{j n i}`, and the tests `T.f (ι (j n i))` fit in their own boxes and in the boxes `R`, are
bounded by a common `Mb` and converge uniformly to `G`. With `ι = id` these are the tests of `f`
itself; with `ι = θ` a reflection involution they are the tests of `f ∘ Θ`. -/
structure MonoApprox [MomentScales d] (ι : ℕ → ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    (f : Lp ℂ p (isingLaw T hd : Measure (ℕ → ℝ))) (G : Fin k → (Fin d → ℝ) → ℝ)
    (R : Fin k → ℕ) where
  /-- The index lists. -/
  j : ℕ → Fin k → ℕ
  /-- The classes of the monomials. -/
  v : ℕ → Lp ℂ p (isingLaw T hd : Measure (ℕ → ℝ))
  hv : ∀ n, (v n : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))] monoFun (j n)
  lim : Tendsto v atTop (𝓝 f)
  supp_own : ∀ n i, SupportedIn (T.A (ι (j n i)) : ℝ) (T.f (ι (j n i)))
  supp_R : ∀ n i, SupportedIn (R i : ℝ) (T.f (ι (j n i)))
  /-- A common sup bound. -/
  Mb : ℝ
  bound : ∀ n i z, |T.f (ι (j n i)) z| ≤ Mb
  unif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i z, |T.f (ι (j n i)) z - G i z| ≤ ε

namespace MonoApprox

variable {T hd}

theorem Mb_nonneg [MomentScales d] {ι : ℕ → ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    {f : Lp ℂ p (isingLaw T hd : Measure (ℕ → ℝ))} {G : Fin k → (Fin d → ℝ) → ℝ}
    {R : Fin k → ℕ} (a : MonoApprox T hd ι f G R) (i : Fin k) : 0 ≤ a.Mb :=
  (abs_nonneg _).trans (a.bound 0 i 0)

/-- The limiting tests are bounded by the same `Mb`. -/
theorem abs_G_le [MomentScales d] {ι : ℕ → ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    {f : Lp ℂ p (isingLaw T hd : Measure (ℕ → ℝ))} {G : Fin k → (Fin d → ℝ) → ℝ}
    {R : Fin k → ℕ} (a : MonoApprox T hd ι f G R) (i : Fin k) (z : Fin d → ℝ) :
    |G i z| ≤ a.Mb := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := (a.unif (ε / 2) (half_pos hε)).exists
  have h1 := hn i z
  have h2 := a.bound n i z
  have := abs_sub_abs_le_abs_sub (G i z) (T.f (ι (a.j n i)) z)
  rw [abs_sub_comm] at this
  linarith

/-- The limiting tests vanish outside the boxes `R`. -/
theorem supportedIn_G [MomentScales d] {ι : ℕ → ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    {f : Lp ℂ p (isingLaw T hd : Measure (ℕ → ℝ))} {G : Fin k → (Fin d → ℝ) → ℝ}
    {R : Fin k → ℕ} (a : MonoApprox T hd ι f G R) (i : Fin k) : SupportedIn (R i : ℝ) (G i) := by
  intro y hy
  by_contra hc
  refine hy (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨n, hn⟩ := (a.unif ε hε).exists
  have h0 : T.f (ι (a.j n i)) y = 0 := by
    by_contra h0; exact hc (a.supp_R n i y h0)
  have := hn i y
  rw [h0, zero_sub, abs_neg] at this
  linarith

/-- A signed permutation keeps a test in its cube. -/
theorem supportedIn_comp_tau {Rs : SiteReflection d} {ρ : RealReflection Rs}
    (F : FamilyReflection T ρ) {A : ℝ} {g : (Fin d → ℝ) → ℝ} (hg : SupportedIn A g) :
    SupportedIn A (g ∘ ρ.τ) := by
  intro y hy i
  have h := hg _ hy (F.σ.symm i)
  rw [F.tau_eq] at h
  simp only [signedPermR, Equiv.apply_symm_apply, abs_mul] at h
  have hs : |((F.s (F.σ.symm i) : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (F.s (F.σ.symm i)) with h1 | h1 <;> simp [h1]
  rwa [hs, one_mul] at h

/-- **Reflecting a factor**: an approximation of `f` with its own tests and a family reflection give
an approximation through the index involution `θ`, with the reflected tests `G i ∘ τ`. -/
def reflect [MomentScales d]
    {Rs : SiteReflection d} {ρ : RealReflection Rs} (F : FamilyReflection T ρ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    {f : Lp ℂ p (isingLaw T hd : Measure (ℕ → ℝ))} {G : Fin k → (Fin d → ℝ) → ℝ}
    {R : Fin k → ℕ} (a : MonoApprox T hd id f G R) :
    MonoApprox T hd F.θ f (fun i => G i ∘ ρ.τ) R where
  j := a.j
  v := a.v
  hv := a.hv
  lim := a.lim
  supp_own n i := by
    rw [F.A_eq, F.f_eq]
    exact supportedIn_comp_tau F (a.supp_own n i)
  supp_R n i := by
    rw [F.f_eq]
    exact supportedIn_comp_tau F (a.supp_R n i)
  Mb := a.Mb
  bound n i z := by
    simp only [F.f_eq, Function.comp_apply]; exact a.bound n i _
  unif ε hε := (a.unif ε hε).mono fun n hn i z => by
    simp only [F.f_eq, Function.comp_apply]; exact hn i _

end MonoApprox

/-! ## Three factors across the slab -/

section Slab

variable [MomentScales d]

variable (θ σ : ℕ → ℕ)
  (hΘ : MeasurePreserving (lawRefl θ) (isingLaw T hd : Measure (ℕ → ℝ)) (isingLaw T hd))
  (hτ : MeasurePreserving (lawRefl σ) (isingLaw T hd : Measure (ℕ → ℝ)) (isingLaw T hd))

variable {T hd θ σ}

/-- **Three factor approximations are slab approximation data**: the outer factors in `L⁴` read
through `θ` and `σ`, the block in `L²`; tests and radii concatenated as in `slabIdx`. -/
def MonoApprox.toSlabApprox {k₁ k₂ k₃ : ℕ}
    {f h : Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ))}
    {g : Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ))}
    {Gm : Fin k₁ → (Fin d → ℝ) → ℝ} {Gb : Fin k₂ → (Fin d → ℝ) → ℝ}
    {Gp : Fin k₃ → (Fin d → ℝ) → ℝ} {Rm : Fin k₁ → ℕ} {Rb : Fin k₂ → ℕ} {Rp : Fin k₃ → ℕ}
    (am : MonoApprox T hd θ f Gm Rm) (ab : MonoApprox T hd id g Gb Rb)
    (ap : MonoApprox T hd σ h Gp Rp) :
    SlabApprox T hd θ σ f h g (Fin.append Gm (Fin.append Gb Gp))
      (Fin.append Rm (Fin.append Rb Rp)) where
  jm := am.j
  jb := ab.j
  jp := ap.j
  um := am.v
  wb := ab.v
  vp := ap.v
  hum := am.hv
  hwb := ab.hv
  hvp := ap.hv
  lim_m := am.lim
  lim_b := ab.lim
  lim_p := ap.lim
  supp_own n i := by
    refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
    · simp only [slabIdx, Fin.append_left]; exact am.supp_own n i
    · simp only [slabIdx, Fin.append_right, Fin.append_left]; exact ab.supp_own n i
    · simp only [slabIdx, Fin.append_right]; exact ap.supp_own n i
  supp_R n i := by
    refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
    · simp only [slabIdx, Fin.append_left]; exact am.supp_R n i
    · simp only [slabIdx, Fin.append_right, Fin.append_left]; exact ab.supp_R n i
    · simp only [slabIdx, Fin.append_right]; exact ap.supp_R n i
  Mb := max am.Mb (max ab.Mb ap.Mb)
  bound n i z := by
    refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
    · simp only [slabIdx, Fin.append_left]; exact (am.bound n i z).trans (le_max_left _ _)
    · simp only [slabIdx, Fin.append_right, Fin.append_left]
      exact (ab.bound n i z).trans ((le_max_left _ _).trans (le_max_right _ _))
    · simp only [slabIdx, Fin.append_right]
      exact (ap.bound n i z).trans ((le_max_right _ _).trans (le_max_right _ _))
  unif ε hε := by
    filter_upwards [am.unif ε hε, ab.unif ε hε, ap.unif ε hε] with n h1 h2 h3
    intro i z
    refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
    · simp only [slabIdx, Fin.append_left]; exact h1 i z
    · simp only [slabIdx, Fin.append_right, Fin.append_left]; exact h2 i z
    · simp only [slabIdx, Fin.append_right]; exact h3 i z

include hΘ hτ in
/-- **The form across the slab of three approximated factors is the limit moment of the limiting
tests** (`triForm_eq_isingMoment_of_approx` through `MonoApprox.toSlabApprox`). -/
theorem MonoApprox.triForm_eq_isingMoment {k₁ k₂ k₃ : ℕ}
    {f h : Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ))}
    {g : Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ))}
    {Gm : Fin k₁ → (Fin d → ℝ) → ℝ} {Gb : Fin k₂ → (Fin d → ℝ) → ℝ}
    {Gp : Fin k₃ → (Fin d → ℝ) → ℝ} {Rm : Fin k₁ → ℕ} {Rb : Fin k₂ → ℕ} {Rp : Fin k₃ → ℕ}
    (am : MonoApprox T hd θ f Gm Rm) (ab : MonoApprox T hd id g Gb Rb)
    (ap : MonoApprox T hd σ h Gp Rp)
    (hGm : ∀ i, Continuous (Gm i)) (hGb : ∀ i, Continuous (Gb i)) (hGp : ∀ i, Continuous (Gp i))
    (hRm : ∀ i, 1 ≤ Rm i) (hRb : ∀ i, 1 ≤ Rb i) (hRp : ∀ i, 1 ≤ Rp i) :
    triForm (lawRefl θ) (lawRefl σ) hΘ hτ f h g =
      (isingMoment hd _ (Fin.append Rm (Fin.append Rb Rp))
        (Fin.append Gm (Fin.append Gb Gp)) : ℂ) := by
  refine triForm_eq_isingMoment_of_approx T hd θ σ hΘ hτ (am.toSlabApprox ab ap) ?_ ?_ ?_
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
    · simpa only [Fin.append_left] using hGm i
    · simpa only [Fin.append_right, Fin.append_left] using hGb i
    · simpa only [Fin.append_right] using hGp i
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
    · simpa only [Fin.append_left] using hRm i
    · simpa only [Fin.append_right, Fin.append_left] using hRb i
    · simpa only [Fin.append_right] using hRp i
  · intro i z
    change _ ≤ max am.Mb (max ab.Mb ap.Mb)
    refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
    · simp only [Fin.append_left]; exact (am.abs_G_le i z).trans (le_max_left _ _)
    · simp only [Fin.append_right, Fin.append_left]
      exact (ab.abs_G_le i z).trans ((le_max_left _ _).trans (le_max_right _ _))
    · simp only [Fin.append_right]
      exact (ap.abs_G_le i z).trans ((le_max_right _ _).trans (le_max_right _ _))

end Slab

/-! ## Offset coefficients -/

/-- **Offset coefficients represented by approximated variables**: `a p = coeffE χ u p` (the offset
coefficient, normalisation and phase of `OddOrder.offsetCoeff`, taken in `L⁴`) for a map `u` with
`A ↦ χ A • u A` continuous, and at each offset `A` with `χ A ≠ 0` the variable `u A` is the `L⁴`
limit of family monomials with tests converging to `G A` (the outer tests shifted by the offset). -/
structure OffsetCoeffRep [MomentScales d]
    (χ : ℝ × ℝ → ℝ) (a : ℤ × ℤ → Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ)))
    {k : ℕ} (G : ℝ × ℝ → Fin k → (Fin d → ℝ) → ℝ) (R : Fin k → ℕ) where
  /-- The pointwise variables. -/
  u : ℝ × ℝ → Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ))
  cont : Continuous fun A => (χ A : ℂ) • u A
  coeff : ∀ p, a p = coeffE χ u p
  approx : ∀ A, χ A ≠ 0 → MonoApprox T hd id (u A) (G A) R
  Gcont : ∀ A i, Continuous (G A i)
  /-- A sup bound uniform in the offset. -/
  Mb : ℝ
  approx_Mb : ∀ A (hA : χ A ≠ 0), (approx A hA).Mb ≤ Mb

/-- **The offset tests are translates of fixed base tests**:
`G A i z = G0 i (z + h • ((2 + s A₁) • e) - h • (A₂ • u))`. The outer vectors
`OddOrderVectors.moveL` (`s = 1`) and `moveR` (`s = -1`) apply
`invSemi S ((2 + s A₁) h) = e^{(2 + s A₁) h H}`, the inverse of the time shift
(`ContinuumOSShift.timeShift t` translates tests by `+t e`), so their tests move by
`-(2 + s A₁) h e` (toward the mirror), and `U (h A₂)` (`tanShift`) moves them by `+A₂ h u`.
Here `e = F.n` is the unit normal and `u = F.m` the tangential direction of the frame. -/
def IsOffsetTranslate {k : ℕ} (G : ℝ × ℝ → Fin k → (Fin d → ℝ) → ℝ)
    (G0 : Fin k → (Fin d → ℝ) → ℝ) (h s : ℝ) (e u : Fin d → ℝ) : Prop :=
  ∀ A i z, G A i z = G0 i (z + h • ((2 + s * A.1) • e) - h • (A.2 • u))

section Coeff

variable {T hd}
variable [MomentScales d]

variable (θ σ : ℕ → ℕ)
  (hΘ : MeasurePreserving (lawRefl θ) (isingLaw T hd : Measure (ℕ → ℝ)) (isingLaw T hd))
  (hτ : MeasurePreserving (lawRefl σ) (isingLaw T hd : Measure (ℕ → ℝ)) (isingLaw T hd))

/-- The offset phase-weighted integrand of `coeffE` as a map into `L⁴`. -/
theorem integrableOn_coeff_integrand {χ : ℝ × ℝ → ℝ}
    {u : ℝ × ℝ → Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ))}
    (hcont : Continuous fun A => (χ A : ℂ) • u A) (p : ℤ × ℤ) :
    IntegrableOn (fun A : ℝ × ℝ =>
      Complex.exp (-(π * I / 2) * ((p.1 : ℂ) * A.1 + (p.2 : ℂ) * A.2)) • ((χ A : ℂ) • u A))
      (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) :=
  integrableOn_coeffE hcont p

/-- A continuous linear functional passes through `coeffE`. -/
theorem clm_coeffE {χ : ℝ × ℝ → ℝ}
    {u : ℝ × ℝ → Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ))}
    (hcont : Continuous fun A => (χ A : ℂ) • u A)
    (L : Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ)) →L[ℂ] ℂ)
    (p : ℤ × ℤ) :
    L (coeffE χ u p) = ((1 : ℂ) / 16) * ∫ A in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
      Complex.exp (-(π * I / 2) * ((p.1 : ℂ) * A.1 + (p.2 : ℂ) * A.2)) * ((χ A : ℂ) * L (u A)) := by
  have h := L.integral_comp_comm (integrableOn_coeffE hcont p)
  rw [coeffE, map_smul, smul_eq_mul]
  congr 1
  refine h.symm.trans ?_
  simp only [map_smul, smul_eq_mul]

/-- **The form of two represented coefficients is a double offset integral of pointwise forms**:
`triForm a_p c_q g = (1/16)² ∫∫ e_{-p}(A') χ(A') e_{-q}(A'') χ(A'') triForm (u A') (u' A'') g`. -/
theorem OffsetCoeffRep.triForm_coeff {χ : ℝ × ℝ → ℝ}
    {a c : ℤ × ℤ → Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ))} {k₁ k₃ : ℕ}
    {Gm : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ} {Gp : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ}
    {Rm : Fin k₁ → ℕ} {Rp : Fin k₃ → ℕ}
    (ra : OffsetCoeffRep T hd χ a Gm Rm) (rc : OffsetCoeffRep T hd χ c Gp Rp)
    (g : Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ))) (p q : ℤ × ℤ) :
    triForm (lawRefl θ) (lawRefl σ) hΘ hτ (a p) (c q) g =
      ((1 : ℂ) / 16) * ∫ A' in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
        Complex.exp (-(π * I / 2) * ((p.1 : ℂ) * A'.1 + (p.2 : ℂ) * A'.2)) * ((χ A' : ℂ) *
          (((1 : ℂ) / 16) * ∫ A'' in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
            Complex.exp (-(π * I / 2) * ((q.1 : ℂ) * A''.1 + (q.2 : ℂ) * A''.2)) *
              ((χ A'' : ℂ) * triForm (lawRefl θ) (lawRefl σ) hΘ hτ (ra.u A') (rc.u A'') g))) := by
  set Φ := triForm (lawRefl θ) (lawRefl σ) hΘ hτ
  have hL : ∀ h : Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ)),
      Φ (a p) h g = ((1 : ℂ) / 16) * ∫ A' in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
        Complex.exp (-(π * I / 2) * ((p.1 : ℂ) * A'.1 + (p.2 : ℂ) * A'.2)) *
          ((χ A' : ℂ) * Φ (ra.u A') h g) := by
    intro h
    have := clm_coeffE ra.cont (((Φ.flip h).flip g)) p
    simpa only [ContinuousLinearMap.flip_apply, ← ra.coeff p] using this
  rw [hL]
  congr 2; ext A'
  congr 2
  have := clm_coeffE rc.cont (Φ (ra.u A') |>.flip g) q
  simpa only [ContinuousLinearMap.flip_apply, ← rc.coeff q] using this

end Coeff

end StatMech.Ising.Scaling.LawL4
