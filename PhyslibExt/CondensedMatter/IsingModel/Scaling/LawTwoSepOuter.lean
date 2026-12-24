/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepSide
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawOffsetDerivs
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSmearedModel

/-!
# The Edge Data of Qiu's Outer Vectors (rung TS4)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:two`: the outer vectors at offset `A` are the classes of the products of the
smeared outer tests, moved by `2h n` and by the planar offset; they have ordinary `L⁴`
representatives, smooth in the offset. This file builds the `EdgeData` of one side of the two-block
identity from smooth compactly supported outer tests, and proves the side conditions of the
two-block identity.

* `exists_cutoff1`: a smooth cutoff that is `1` on `[-r, r]` and `0` off `[-1, 1]`;
* `offsetBox_of_margin`: tests supported at normal height at least `4h` stay in the positive half
  space at every offset;
* `edgeDataOff`: **the `EdgeData` of the moved outer vectors** `offU`, box radius `1`;
* `summable_norm_coeffE_offU`: their offset coefficients are summable in norm;
* `exists_isQiuSide`: **the edge data together with edge tests that are Qiu's** (`IsQiuSide`).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.TwoSep

open MeasureTheory Filter Topology Set Function
open StatMech.Ising.Scaling.Transfer hiding coordFrame
open StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.LawSlab StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.LawL4 StatMech.Ising.Scaling.TruncatedEvenLaw
open StatMech.Ising.Scaling.Law.Polar StatMech.Ising.Scaling.RealAxisPairing
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.AngularInduction
open StatMech.Ising.Scaling.OffsetDerivsMove StatMech.Ising.Scaling.ReflectionSemigroup
open scoped ContDiff

variable {d : ℕ}

/-! ## Cutoffs -/

/-- **A smooth cutoff** equal to `1` on `[-r, r]` and to `0` off `[-1, 1]`, with its derivatives. -/
theorem exists_cutoff1 {r : ℝ} (hr0 : 0 < r) (hr : r < 1) :
    ∃ q : ℕ → ℝ → ℝ, Cutoff1 q ∧ ContDiff ℝ ∞ (q 0) ∧ (∀ x, |x| ≤ r → q 0 x = 1) ∧
      ∃ K, 0 ≤ K ∧ ∀ i ≤ 2, ∀ x, |q i x| ≤ K := by
  let f : ContDiffBump (0 : ℝ) := ⟨r, 1, hr0, hr⟩
  have hf : ContDiff ℝ ∞ f := f.contDiff
  have hd : ∀ i, Differentiable ℝ (iteratedDeriv i f) := fun i =>
    hf.differentiable_iteratedDeriv i (by exact_mod_cast WithTop.coe_lt_top _)
  have hcs : ∀ i, HasCompactSupport (iteratedDeriv i f) := fun i => by
    induction i with
    | zero => simpa using f.hasCompactSupport
    | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv
  choose K hK using fun i => (hcs i).exists_bound_of_continuous (hd i).continuous
  refine ⟨fun i => iteratedDeriv i f, ⟨fun i _ x => ?_, (hd 2).continuous, fun x hx => ?_⟩,
    by simpa using hf, fun x hx => ?_, |K 0| + |K 1| + |K 2|, by positivity, fun i hi x => ?_⟩
  · rw [iteratedDeriv_succ]; exact (hd i x).hasDerivAt
  · rw [iteratedDeriv_zero]
    exact f.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hx.le)
  · change iteratedDeriv 0 f x = 1
    rw [iteratedDeriv_zero]
    exact f.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hx)
  · have h := hK i x
    rw [Real.norm_eq_abs] at h
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      linarith [le_abs_self (K 0), le_abs_self (K 1), le_abs_self (K 2), abs_nonneg (K 0),
        abs_nonneg (K 1), abs_nonneg (K 2)]

/-- The product cutoff of the offsets. -/
noncomputable def cut2 (q : ℕ → ℝ → ℝ) (A : ℝ × ℝ) : ℝ := q 0 A.1 * q 0 A.2

theorem contDiff_cut2 {q : ℕ → ℝ → ℝ} (hq : ContDiff ℝ ∞ (q 0)) : ContDiff ℝ ∞ (cut2 q) :=
  (hq.comp contDiff_fst).mul (hq.comp contDiff_snd)

theorem continuous_cut2 {q : ℕ → ℝ → ℝ} (hq : Cutoff1 q) : Continuous (cut2 q) :=
  ((hq.continuous (by norm_num)).comp continuous_fst).mul
    ((hq.continuous (by norm_num)).comp continuous_snd)

theorem abs_le_of_cut2_ne {q : ℕ → ℝ → ℝ} (hq : Cutoff1 q) {A : ℝ × ℝ} (hA : cut2 q A ≠ 0) :
    |A.1| ≤ 1 ∧ |A.2| ≤ 1 := by
  constructor <;> by_contra h <;> push Not at h
  · exact hA (by rw [cut2, hq.supp _ h, zero_mul])
  · exact hA (by rw [cut2, hq.supp _ h, mul_zero])

theorem cut2_eq_one {q : ℕ → ℝ → ℝ} {r : ℝ} (hq : ∀ x, |x| ≤ r → q 0 x = 1) {A : ℝ × ℝ}
    (h1 : |A.1| ≤ r) (h2 : |A.2| ≤ r) : cut2 q A = 1 := by
  rw [cut2, hq _ h1, hq _ h2, one_mul]

/-! ## The box of the offsets -/

/-- **The box condition of the offset tests from a margin**: base tests at normal height at least
`4h`, in the cube of side `R i - 4 h₀ (‖n‖ + ‖m‖)`, are admissible at every offset. -/
theorem offsetBox_of_margin {c : ChartMirror d} {Pl : PlanarFrame d}
    (hL : ∀ z, Pl.L z = c.real.L z) {h h₀ : ℝ} (hh : 0 ≤ h) (hh₀ : 0 ≤ h₀) {n m : Fin d → ℝ}
    (hn : h • Pl.e = h₀ • n) (hm : h • Pl.u = h₀ • m) (s : ℤˣ) {k : ℕ}
    {G0 : Fin k → (Fin d → ℝ) → ℝ} {R : Fin k → ℕ}
    (hmar : ∀ i, ∀ w ∈ tsupport (G0 i), 4 * h ≤ c.real.L w)
    (hbox : ∀ i, ∀ w ∈ tsupport (G0 i), ∀ j, |w j| + 4 * h₀ * (‖n‖ + ‖m‖) ≤ R i) :
    OffsetBox c.real G0 ((2 * h₀) • n) ((h₀ * -((s : ℤ) : ℝ)) • n) (-(h₀ • m)) R := by
  intro A h1 h2 i z hz
  have hs : |((s : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  have hsA : |((s : ℤ) : ℝ) * A.1| ≤ 3 / 2 := by rw [abs_mul, hs, one_mul]; exact h1
  have e1 : offsetPt ((2 * h₀) • n) ((h₀ * -((s : ℤ) : ℝ)) • n) (-(h₀ • m)) A =
      (2 - ((s : ℤ) : ℝ) * A.1) • (h₀ • n) - A.2 • (h₀ • m) := by rw [offsetPt]; module
  constructor
  · have h3 := hmar i _ hz
    rw [e1, ← hn, ← hm, ← hL] at h3
    simp only [map_add, map_sub, map_smul, Pl.L_e, Pl.L_u, smul_eq_mul, mul_one, mul_zero,
      sub_zero] at h3
    rw [← hL]
    nlinarith [neg_abs_le (((s : ℤ) : ℝ) * A.1)]
  · intro j
    have h3 := hbox i _ hz j
    have h4 : ‖offsetPt ((2 * h₀) • n) ((h₀ * -((s : ℤ) : ℝ)) • n) (-(h₀ • m)) A‖ ≤
        4 * h₀ * (‖n‖ + ‖m‖) := by
      rw [e1]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hh₀, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have h5 : |2 - ((s : ℤ) : ℝ) * A.1| ≤ 4 :=
        (abs_sub _ _).trans (by rw [abs_two]; linarith)
      have h6 := mul_le_mul_of_nonneg_right h5 (mul_nonneg hh₀ (norm_nonneg n))
      have h7 := mul_le_mul_of_nonneg_right (h2.trans (by norm_num : (3 : ℝ) / 2 ≤ 4))
        (mul_nonneg hh₀ (norm_nonneg m))
      linarith
    have h5 := (norm_le_pi_norm (offsetPt ((2 * h₀) • n) ((h₀ * -((s : ℤ) : ℝ)) • n)
      (-(h₀ • m)) A) j).trans h4
    rw [Real.norm_eq_abs] at h5
    have h6 := abs_sub_abs_le_abs_sub (z j) (-(offsetPt ((2 * h₀) • n)
      ((h₀ * -((s : ℤ) : ℝ)) • n) (-(h₀ • m)) A j))
    rw [abs_neg, sub_neg_eq_add] at h6
    rw [Pi.add_apply] at h3
    linarith

/-! ## The edge data -/

section Edge

variable [MomentScales d]

variable [hd' : Fact (2 < d)] {B : Type*} [Countable B] {base : B → SuppBase d}
  {c : ChartMirror d} (D : SlabBlockData base c)
  (hT : IsSuppDense (suppFamily (sumBase base)) c.real) {k : ℕ} {R : Fin k → ℕ}
  (hR : ∀ i, 1 ≤ R i) {G0 : Fin k → (Fin d → ℝ) → ℝ} (hG : ∀ i, ContDiff ℝ ∞ (G0 i))
  (hGc : ∀ i, HasCompactSupport (G0 i)) {e₀ a b : Fin d → ℝ} (hB : OffsetBox c.real G0 e₀ a b R)
  {q : ℕ → ℝ → ℝ} (hq : Cutoff1 q) {x : ℝ}
  {Wf : ℝ × ℝ → ℂ → lawRS (suppRefl (sumBase base) c)}
  (hW : ∀ A, cut2 q A ≠ 0 → Wf A x = offW (suppRefl (sumBase base) c) hT hG hB A)

/-- **The `EdgeData` of the moved outer vectors**: the `L⁴` representative at offset `A` is
`offU A`, the product of the smeared outer tests; the cutoff is supported in `[-1, 1]²`. -/
noncomputable def edgeDataOff : EdgeData D.toTruncBlocks (cut2 q) Wf x where
  hV := Submodule.isClosed_topologicalClosure _
  b n := coordL4 _ (blkIdx D true n) + Complex.I • coordL4 _ (blkIdx D false n)
  hb n := by
    filter_upwards [Lp.coeFn_add (coordL4 (suppFamily (sumBase base)) (blkIdx D true n))
        (Complex.I • coordL4 _ (blkIdx D false n)),
      Lp.coeFn_smul Complex.I (coordL4 (suppFamily (sumBase base)) (blkIdx D false n)),
      coeFn_coordL4 (T := suppFamily (sumBase base)) (blkIdx D true n),
      coeFn_coordL4 (T := suppFamily (sumBase base)) (blkIdx D false n)] with y h2 h3 h4 h5
    rw [h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5]
    rfl
  u := offU hT hR hG hB
  hcont := (Complex.continuous_ofReal.comp (continuous_cut2 hq)).smul
    (continuous_offU hT hR hG hGc hB)
  hu A _ := mem_halfV_offU hT hR hG hB A
  hW A _ h := (hW A h).trans (offW_eq _ hT hR hG hB A)
  c := 1
  hc := by norm_num
  hχs A hA := by
    obtain ⟨h1, h2⟩ := abs_le_of_cut2_ne hq hA
    exact ⟨abs_le.1 h1, abs_le.1 h2⟩

include hGc in
/-- **The offset coefficients of the moved outer vectors are summable in norm.** -/
theorem summable_norm_coeffE_offU {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ i ≤ 2, ∀ x, |q i x| ≤ K)
    (hq : Cutoff1 q) :
    Summable fun p => ‖coeffE (cut2 q) (offU (hd := hd'.out) hT hR hG hB) p‖ := by
  choose C hC using fun (t : (Fin 3 × Fin 3) × Fin k) =>
    (hasCompactSupport_iterD (hGc t.2) a b t.1.1 t.1.2).exists_bound_of_continuous
      (contDiff_iterD (hG t.2) a b t.1.1 t.1.2).continuous
  obtain ⟨Δ, hΔ⟩ := offsetDerivs_offU (hd := hd'.out) hT hR hG hGc hB hq hq hK0 hK hK
    (B := ∑ t, |C t|) (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun p hp r hr i z => by
      refine (hC ((⟨p, by omega⟩, ⟨r, by omega⟩), i) z).trans ((le_abs_self _).trans ?_)
      exact Finset.single_le_sum (f := fun t => |C t|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ _)
  exact summable_norm_coeffE (norm_coeffE_le Δ hΔ)

include hGc in
/-- The moved outer vectors are limits of monomials of the positive half, with the offset tests. -/
theorem exists_monoApprox_offU (A : ℝ × ℝ) :
    ∃ a' : MonoApprox (suppFamily (sumBase base)) hd'.out id (offU hT hR hG hB A)
      (fun i => (offTest hG hB 0 0 i A).f) R,
      ∀ n i, a'.j n i ∈ posIdx (suppFamily (sumBase base)) c.real := by
  choose C hC using fun i => (hGc i).exists_bound_of_continuous (hG i).continuous
  obtain ⟨a', -, ha'⟩ := exists_monoApprox_smearedProd_pos (hd := hd'.out) hT hR
    (fun i => (offTest hG hB 0 0 i A).cont) (fun i => (offTest hG hB 0 0 i A).half)
    (fun i => (offTest hG hB 0 0 i A).supp) (M := ∑ i, |C i|) fun i z =>
      (hC i _).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  exact ⟨a', ha'⟩

end Edge

/-! ## One side of the two-block identity -/

section Main

variable [hd' : Fact (2 < d)] {B : Type*} [Countable B] {base : B → SuppBase d}
  {c : ChartMirror d}

/-- **The edge data of one side of Qiu's two-block identity, with edge tests that are Qiu's.** For
the blocks of scale `h` with the profile of `S`, smooth compactly supported outer tests `g` read
through `σ`, and any outer vectors `Wf` that at the real point `x` are the chart vectors of the
moved tests, there are an `EdgeData` with box radius `1` and summable offset coefficients, and edge
tests satisfying `IsQiuSide`, with planar density supported in `[-r, r]²`. -/
theorem exists_isQiuSide [MomentScales d] {D : SlabBlockData base c}
    (hT : IsSuppDense (suppFamily (sumBase base)) c.real)
    (S : SideData d) (E : QiuNormal c) {h : ℝ} (hh : 0 < h) (hh4 : h ≤ 1 / 4) (s : ℤˣ)
    (hD : ∀ b n, blkTest D b n = qiuShifted (S.profile hh hh4) E b (signIdx s n))
    (hv : realVec D.v = (4 * h) • E.e) (hL : ∀ z, S.Pl.L z = c.real.L z) (he : S.Pl.e = E.e)
    {n m : Fin d → ℝ} {h₀ : ℝ} (hn : h • S.Pl.e = h₀ • n) (hm : h • S.Pl.u = h₀ • m)
    {σ : (Fin d → ℝ) → Fin d → ℝ}
    (hσ : ∀ a b : ℝ, σ (h₀ • (a • n + b • m)) = h₀ • ((((s : ℤ) : ℝ) * a) • n + b • m))
    {k : ℕ} {R : Fin k → ℕ} (hR : ∀ i, 1 ≤ R i) {g : Fin k → (Fin d → ℝ) → ℝ}
    (hG : ∀ i, ContDiff ℝ ∞ (g i ∘ σ)) (hGc : ∀ i, HasCompactSupport (g i ∘ σ))
    (hB : OffsetBox c.real (fun i => g i ∘ σ) ((2 * h₀) • n) ((h₀ * -((s : ℤ) : ℝ)) • n)
      (-(h₀ • m)) R)
    {q : ℕ → ℝ → ℝ} (hq : Cutoff1 q) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ i ≤ 2, ∀ x, |q i x| ≤ K)
    {x : ℝ} {Wf : ℝ × ℝ → ℂ → lawRS (suppRefl (sumBase base) c)}
    (hW : ∀ A, cut2 q A ≠ 0 → Wf A x = offW (suppRefl (sumBase base) c) hT hG hB A) :
    ∃ (H : EdgeData D.toTruncBlocks (cut2 q) Wf x)
      (Es : EdgeTests (T := suppFamily (sumBase base)) (c := c) (cut2 q) H.g k),
      IsQiuSide Es S.P n m h₀ σ S.ρ S.f g ∧ H.c = 1 ∧
        (Summable fun p => ‖coeffE (cut2 q) H.u p‖) ∧ ∀ p, Es.amp p ≠ 0 → ∀ i, |p i| ≤ S.r := by
  have hu : ∀ A, cut2 q A ≠ 0 → ∃ a' : MonoApprox (suppFamily (sumBase base)) hd'.out id
      ((edgeDataOff D hT hR hG hGc hB hq hW).u A) (fun i => (offTest hG hB 0 0 i A).f) R,
      ∀ n i, a'.j n i ∈ posIdx (suppFamily (sumBase base)) c.real := fun A _ =>
    exists_monoApprox_offU hT hR hG hGc hB A
  refine ⟨edgeDataOff D hT hR hG hGc hB hq hW,
    qiuSide S E hh hh4 s hD hL he _ hR (G := fun A i => (offTest hG hB 0 0 i A).f) hu,
    isQiuSide_qiuSide S E hh hh4 s hD hL he _ hR hu hn hm hv hσ fun A hA i z => ?_, rfl,
    summable_norm_coeffE_offU hT hR hG hGc hB hK0 hK hq,
    fun p hp => abs_le_of_qiuSide_amp S E hh hh4 s hD hL he _ hR hu hp⟩
  obtain ⟨h1, h2⟩ := abs_le_of_cut2_ne hq hA
  rw [offTest_f, clampBox_of_le (h1.trans (by norm_num)) (h2.trans (by norm_num)),
    iterD_zero_zero, comp_apply]
  congr 2
  rw [offsetPt]
  module

end Main

end StatMech.Ising.Scaling.Law.TwoSep
