/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepGeometry
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSmearedModel

/-!
# The outer inputs of `sepBlockIdentity_of_sep` for offset-translate strip tests

The strip vectors' tests are `IsOffsetTranslate` translates of base tests `G0L` (left, `s = 1`) and
`G0R` (right, `s = -1`) satisfying the `OffsetBox` hypothesis of `LawL4.offU`. This file:

* `L_ge_of_offsetBox`: the box forces `L ≥ 7h/2` on the support of the base tests
  (take `A = (3s/2, 0)`);
* `gap_left`, `gap_right`: hence the two **gap conditions** of `sepProdTest_offsetTests`, for the
  left profile `G0L ∘ τ` and the right profile `G0R`, whenever `h cχ + K δ ≤ 5h/2` (with `K = 2`,
  `cχ = 5/4` this is `δ ≤ 5h/8`; `cχ` needs no shrinking);
* **the sign check** `left_translate_eq`, `right_translate_eq`: the reflected left tests at `τ y`
  and the right tests at `y - 4h e` are the base profiles at `y - blockShift P h A`, the same shift
  on both sides (`τ e = -e`, `τ u = u`; the right block map `σB` translates by `realVec v = 4h e`);
* `MonoApprox.translate`: an approximation with its own tests gives one through the orbit index map
  of a rational translation, with the translated tests and boxes enlarged by `⌈‖v‖⌉`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.SepBlock

open MeasureTheory Filter Topology Set
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.LawL4
open StatMech.Ising.Scaling.Law.Polar StatMech.Ising.Scaling.LatticeReflection
open scoped ENNReal

variable {d : ℕ}

/-! ## The gap conditions from the offset box -/

section Gap

variable {Rs : SiteReflection d} {ρ : RealReflection Rs} (P : PlanarFrame d)
  (hPL : ∀ z, ρ.L z = P.L z) {k : ℕ} {R : Fin k → ℕ} {h s : ℝ}

include hPL in
/-- **The box forces `L ≥ 7h/2` on the base supports**: if every offset of `[-3/2, 3/2]²` keeps
the shifted support of `G0` in the half space, then `G0 i w ≠ 0` gives `L w ≥ 7h/2`. -/
theorem L_ge_of_offsetBox (hs : |s| = 1) {G0 : Fin k → (Fin d → ℝ) → ℝ}
    (hB : OffsetBox ρ G0 ((2 * h) • P.e) ((h * s) • P.e) (-(h • P.u)) R) {i : Fin k}
    {w : Fin d → ℝ} (hw : G0 i w ≠ 0) : 7 / 2 * h ≤ P.L w := by
  have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  set A : ℝ × ℝ := (3 / 2 * s, 0) with hA
  have hA1 : |A.1| ≤ 3 / 2 := by
    simp only [hA, abs_mul, hs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]; norm_num
  have hA2 : |A.2| ≤ 3 / 2 := by rw [hA]; norm_num
  have hmem : w - offsetPt ((2 * h) • P.e) ((h * s) • P.e) (-(h • P.u)) A +
      offsetPt ((2 * h) • P.e) ((h * s) • P.e) (-(h • P.u)) A ∈ tsupport (G0 i) := by
    rw [sub_add_cancel]; exact subset_tsupport _ hw
  have := (hB A hA1 hA2 i _ hmem).1
  rw [hPL] at this
  simp only [offsetPt, hA, map_sub, map_add, map_smul, P.L_e, smul_eq_mul, add_zero, zero_smul]
    at this
  have h3 : 3 / 2 * s * (h * s * 1) = 3 / 2 * h := by linear_combination (3 / 2 * h) * hss
  linarith

include hPL in
/-- **The right gap condition** (`hpL` of `sepProdTest_offsetTests`) for the base tests `G0R`. -/
theorem gap_right {G0R : Fin k → (Fin d → ℝ) → ℝ} {cχ K δ : ℝ}
    (hB : OffsetBox ρ G0R ((2 * h) • P.e) ((h * -1) • P.e) (-(h • P.u)) R)
    (hgap : h * cχ + K * δ ≤ 5 / 2 * h) :
    ∀ i y, G0R i y ≠ 0 → 3 * h + K * δ ≤ P.L y + h * (2 - cχ) := by
  intro i y hy
  have := L_ge_of_offsetBox P hPL (by norm_num) hB hy
  linarith

include hPL in
/-- **The left gap condition** (`hmL` of `sepProdTest_offsetTests`) for the reflected base tests
`G0L ∘ τ`, for any `τ` reversing `L`. -/
theorem gap_left {G0L : Fin k → (Fin d → ℝ) → ℝ} {cχ K δ : ℝ}
    (hB : OffsetBox ρ G0L ((2 * h) • P.e) ((h * 1) • P.e) (-(h • P.u)) R)
    {τ : (Fin d → ℝ) → Fin d → ℝ} (hLτ : ∀ y, P.L (τ y) = -P.L y)
    (hgap : h * cχ + K * δ ≤ 5 / 2 * h) :
    ∀ i y, G0L i (τ y) ≠ 0 → P.L y + h * (2 + cχ) + K * δ ≤ h := by
  intro i y hy
  have := L_ge_of_offsetBox P hPL (by norm_num) hB hy
  rw [hLτ] at this
  linarith

end Gap

/-- The concrete margin: `K = 2`, `cχ = 5/4`, `δ ≤ 5h/8`. -/
theorem gap_concrete {h δ : ℝ} (hδ : δ ≤ 5 / 8 * h) : h * (5 / 4) + 2 * δ ≤ 5 / 2 * h := by
  linarith

/-! ## The sign check: the same shift on both sides -/

section Sign

variable (P : PlanarFrame d) {k : ℕ} {h : ℝ}

/-- **Left**: the reflected left strip tests are the reflected base tests at the block shift,
`Gm0 A i (τ y) = G0L i (τ (y - blockShift P h A))`, for `τ` linear with `τ e = -e`, `τ u = u`. -/
theorem left_translate_eq {Gm0 : ℝ × ℝ → Fin k → (Fin d → ℝ) → ℝ} {G0L : Fin k → (Fin d → ℝ) → ℝ}
    (hT : IsOffsetTranslate Gm0 G0L h 1 P.e P.u) {τ : (Fin d → ℝ) → Fin d → ℝ}
    (hsub : ∀ z w, τ (z - w) = τ z - τ w) (hsmul : ∀ (t : ℝ) z, τ (t • z) = t • τ z)
    (he : τ P.e = -P.e) (hu : τ P.u = P.u) (A : ℝ × ℝ) (i : Fin k) (y : Fin d → ℝ) :
    Gm0 A i (τ y) = G0L i (τ (y - blockShift P h A)) := by
  rw [hT A i]
  congr 1
  have : y - blockShift P h A = (y - (h * (2 + A.1)) • P.e) - (h * A.2) • P.u := by
    unfold blockShift; ext j; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [this, hsub, hsub, hsmul, hsmul, he, hu]
  ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- **Right**: the right strip tests moved by `4h e` (the block map `σB`) are the base tests at the
block shift, `Gp0 A i (y - 4h e) = G0R i (y - blockShift P h A)`. -/
theorem right_translate_eq {Gp0 : ℝ × ℝ → Fin k → (Fin d → ℝ) → ℝ}
    {G0R : Fin k → (Fin d → ℝ) → ℝ} (hT : IsOffsetTranslate Gp0 G0R h (-1) P.e P.u)
    (A : ℝ × ℝ) (i : Fin k) (y : Fin d → ℝ) :
    Gp0 A i (y - (4 * h) • P.e) = G0R i (y - blockShift P h A) := by
  rw [hT A i]
  congr 1
  unfold blockShift
  ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `L ∘ τ = -L` for a chart mirror, in the frame form. -/
theorem L_tau_frame (c : ChartMirror d) (hPL : ∀ z, P.L z = c.real.L z) (y : Fin d → ℝ) :
    P.L (c.real.τ y) = -P.L y := by
  rw [hPL, hPL, c.L_tau]

end Sign

/-! ## Translating an approximation through the orbit index map -/

namespace MonoApproxT

variable [hd' : Fact (2 < d)] {B : Type*} [Countable B] (base : B → SuppBase d)

omit hd' in
theorem trG_perm_inv_apply (v : Fin d → ℚ) (z : Fin d → ℝ) :
    ((trG v : Equiv.Perm (Fin d → ℝ)))⁻¹ z = z - realVec v := by
  rw [← Subgroup.coe_inv]; exact trG_inv_apply v z

omit hd' in
theorem f_orbitσ_trG (v : Fin d → ℚ) (j : ℕ) (z : Fin d → ℝ) :
    (suppFamily base).f (orbitσ B (trG v) j) z = (suppFamily base).f j (z - realVec v) := by
  rw [suppFamily_f_σ_apply, trG_perm_inv_apply]

/-- **The translated approximation**: through `σ = orbitσ B (trG v)` the tests of the same
monomials are `T.f j (· - realVec v)`, so they converge to `G i (· - realVec v)`, in the boxes
`R i + N` for `‖realVec v‖ ≤ N`. -/
noncomputable def translate [MomentScales d] (v : Fin d → ℚ) {N : ℕ} (hN : ‖realVec v‖ ≤ N)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    {f : Lp ℂ p (isingLaw (suppFamily base) hd'.out : Measure (ℕ → ℝ))}
    {G : Fin k → (Fin d → ℝ) → ℝ} {R : Fin k → ℕ}
    (a : MonoApprox (suppFamily base) hd'.out id f G R) :
    MonoApprox (suppFamily base) hd'.out (orbitσ B (trG v)) f
      (fun i z => G i (z - realVec v)) (fun i => R i + N) where
  j := a.j
  v := a.v
  hv := a.hv
  lim := a.lim
  supp_own n i := suppFamily_supportedIn base _
  supp_R n i := by
    have := supportedIn_translate (a.supp_R n i) hN
    intro y hy
    rw [f_orbitσ_trG] at hy
    push_cast
    exact this y hy
  Mb := a.Mb
  bound n i z := by
    rw [f_orbitσ_trG]; exact a.bound n i _
  unif ε hε := (a.unif ε hε).mono fun n hn i z => by
    rw [f_orbitσ_trG]; exact hn i _

theorem translate_Mb [MomentScales d] (v : Fin d → ℚ) {N : ℕ} (hN : ‖realVec v‖ ≤ N)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    {f : Lp ℂ p (isingLaw (suppFamily base) hd'.out : Measure (ℕ → ℝ))}
    {G : Fin k → (Fin d → ℝ) → ℝ} {R : Fin k → ℕ}
    (a : MonoApprox (suppFamily base) hd'.out id f G R) : (translate base v hN a).Mb = a.Mb :=
  rfl

end MonoApproxT

/-- Change the limit tests of an approximation along an equality. -/
def _root_.StatMech.Ising.Scaling.LawL4.MonoApprox.congrG [MomentScales d]
    {T : TestFamily d} {hd : 2 < d} {ι : ℕ → ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {k : ℕ} {f : Lp ℂ p (isingLaw T hd : Measure (ℕ → ℝ))} {G G' : Fin k → (Fin d → ℝ) → ℝ}
    {R : Fin k → ℕ} (a : MonoApprox T hd ι f G R) (e : G = G') : MonoApprox T hd ι f G' R :=
  e ▸ a

end StatMech.Ising.Scaling.Law.SepBlock
