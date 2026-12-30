/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSmearedProdDeriv
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawOffsetRep

/-!
# The Clamped Offset Tests and the Moved Vector `u A`

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`: the moved outer vector at offset `A = (A₁, A₂)` is the product of smeared
fields of the shifted tests `z ↦ G0 i (z + φ A)`, `φ A = h ((2 + s A₁) e) - h (A₂ u)`
(`IsOffsetTranslate`). Its offset derivatives are products in which some factors carry
directional derivatives of `G0`.

A shifted test is half-space and cube supported only for offsets in a bounded box (a large `A₁`
pushes it across the mirror, a large `A₂` out of the cube), while the product cutoff of
`OffsetDerivsMove` (`Cutoff1`, support `[-1, 1]²`) sees only that box. So the offset is clamped
to `[-3/2, 3/2]²` before shifting:

* `offClamp`, `clampBox`: coordinatewise clamp, continuous, the identity on the box, and
  eventually the identity near every point of the open box;
* `offsetPt c a b A = c + A₁ • a + A₂ • b` (`offsetPt_translate`: the `IsOffsetTranslate` shift);
* `dirD v g = (z ↦ Dg(z) v)`, `iterD a b p q g = D_b^q D_a^p g`: smooth, compactly supported, with
  `tsupport` inside `tsupport g` (`tsupport_iterD_subset`);
* `OffsetBox G0 c a b R`: the hypothesis, on the closed box only, that every shifted support lies
  in the closed half space and in the cube `[-R i, R i]^d`;
* `offTest hB p q i A : BoxTest ρ (R i)`: the test `z ↦ iterD a b p q (G0 i) (z + φ (clamp A))`;
* `offU hB A`: **the moved vector** `[∏ᵢ X(offTest hB 0 0 i A)] ∈ L⁴(ℂ)`, continuous in `A`
  (`continuous_offU`), and on the closed box equal to the `smearedProdL4` of the unclamped shifted
  tests, whatever proofs are supplied (`offU_eq`).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.LawL4

open Filter Topology MeasureTheory Set
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing
open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open scoped ENNReal ContDiff

/-! ## The clamp -/

/-- Clamp to `[-c, c]`. -/
noncomputable def offClamp (c x : ℝ) : ℝ := max (-c) (min x c)

theorem continuous_offClamp (c : ℝ) : Continuous (offClamp c) := by
  unfold offClamp; fun_prop

theorem offClamp_of_abs_le {c x : ℝ} (hx : |x| ≤ c) : offClamp c x = x := by
  rw [abs_le] at hx
  rw [offClamp, min_eq_left hx.2, max_eq_right hx.1]

theorem abs_offClamp_le {c x : ℝ} (hc : 0 ≤ c) : |offClamp c x| ≤ c := by
  rw [abs_le, offClamp]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

/-- Coordinatewise clamp of an offset to `[-3/2, 3/2]²`. -/
noncomputable def clampBox (A : ℝ × ℝ) : ℝ × ℝ := (offClamp (3 / 2) A.1, offClamp (3 / 2) A.2)

theorem continuous_clampBox : Continuous clampBox :=
  ((continuous_offClamp _).comp continuous_fst).prodMk ((continuous_offClamp _).comp continuous_snd)

theorem clampBox_of_le {A : ℝ × ℝ} (h1 : |A.1| ≤ 3 / 2) (h2 : |A.2| ≤ 3 / 2) : clampBox A = A := by
  rw [clampBox, offClamp_of_abs_le h1, offClamp_of_abs_le h2]

theorem abs_clampBox_fst_le (A : ℝ × ℝ) : |(clampBox A).1| ≤ 3 / 2 :=
  abs_offClamp_le (by norm_num)

theorem abs_clampBox_snd_le (A : ℝ × ℝ) : |(clampBox A).2| ≤ 3 / 2 :=
  abs_offClamp_le (by norm_num)

/-- The open box `(-3/2, 3/2)²`. -/
def openBox : Set (ℝ × ℝ) := {A | |A.1| < 3 / 2 ∧ |A.2| < 3 / 2}

theorem isOpen_openBox : IsOpen openBox :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)

/-- Near a point of the open box, the clamp is the identity. -/
theorem eventually_clampBox_eq {A : ℝ × ℝ} (hA : A ∈ openBox) :
    ∀ᶠ B in 𝓝 A, clampBox B = B := by
  filter_upwards [isOpen_openBox.mem_nhds hA] with B hB
  exact clampBox_of_le hB.1.le hB.2.le

/-! ## Offset points -/

variable {d : ℕ}

/-- The affine offset shift `c + A₁ • a + A₂ • b`. -/
def offsetPt (c a b : Fin d → ℝ) (A : ℝ × ℝ) : Fin d → ℝ := c + A.1 • a + A.2 • b

theorem continuous_offsetPt (c a b : Fin d → ℝ) : Continuous (offsetPt c a b) := by
  unfold offsetPt; fun_prop

/-- The shift of `IsOffsetTranslate` is an offset point. -/
theorem offsetPt_translate (h s : ℝ) (e u : Fin d → ℝ) (A : ℝ × ℝ) (z : Fin d → ℝ) :
    z + h • ((2 + s * A.1) • e) - h • (A.2 • u) =
      z + offsetPt ((2 * h) • e) ((h * s) • e) (-(h • u)) A := by
  simp only [offsetPt]
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

theorem offsetPt_fst (c a b : Fin d → ℝ) (x y r : ℝ) :
    offsetPt c a b (x + r, y) = offsetPt c a b (x, y) + r • a := by
  simp only [offsetPt, add_smul]; abel

theorem offsetPt_snd (c a b : Fin d → ℝ) (x y r : ℝ) :
    offsetPt c a b (x, y + r) = offsetPt c a b (x, y) + r • b := by
  simp only [offsetPt, add_smul]; abel

/-! ## Directional derivatives of the tests -/

/-- The directional derivative `z ↦ Dg(z) v`. -/
noncomputable def dirD (v : Fin d → ℝ) (g : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  fun z => fderiv ℝ g z v

/-- `D_b^q D_a^p g`: first `p` derivatives along `a`, then `q` along `b`. -/
noncomputable def iterD (a b : Fin d → ℝ) (p q : ℕ) (g : (Fin d → ℝ) → ℝ) :
    (Fin d → ℝ) → ℝ :=
  (dirD b)^[q] ((dirD a)^[p] g)

theorem contDiff_dirD {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (v : Fin d → ℝ) :
    ContDiff ℝ ∞ (dirD v g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem hasCompactSupport_dirD {g : (Fin d → ℝ) → ℝ} (hg : HasCompactSupport g)
    (v : Fin d → ℝ) : HasCompactSupport (dirD v g) :=
  (hg.fderiv (𝕜 := ℝ)).comp_left (g := fun L : (Fin d → ℝ) →L[ℝ] ℝ => L v) (by simp)

theorem tsupport_dirD_subset (g : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ) :
    tsupport (dirD v g) ⊆ tsupport g := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport g)
  refine support_fderiv_subset ℝ (f := g) ?_
  intro h0
  exact hz (by simp [dirD, h0])

theorem contDiff_iterD_dirD {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (v : Fin d → ℝ) :
    ∀ n : ℕ, ContDiff ℝ ∞ ((dirD v)^[n] g)
  | 0 => hg
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact contDiff_dirD (contDiff_iterD_dirD hg v n) v

theorem hasCompactSupport_iter_dirD {g : (Fin d → ℝ) → ℝ} (hg : HasCompactSupport g)
    (v : Fin d → ℝ) : ∀ n : ℕ, HasCompactSupport ((dirD v)^[n] g)
  | 0 => hg
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact hasCompactSupport_dirD (hasCompactSupport_iter_dirD hg v n) v

theorem tsupport_iter_dirD_subset (g : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ) :
    ∀ n : ℕ, tsupport ((dirD v)^[n] g) ⊆ tsupport g
  | 0 => subset_rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (tsupport_dirD_subset _ v).trans (tsupport_iter_dirD_subset g v n)

theorem contDiff_iterD {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (a b : Fin d → ℝ)
    (p q : ℕ) : ContDiff ℝ ∞ (iterD a b p q g) :=
  contDiff_iterD_dirD (contDiff_iterD_dirD hg a p) b q

theorem hasCompactSupport_iterD {g : (Fin d → ℝ) → ℝ} (hg : HasCompactSupport g)
    (a b : Fin d → ℝ) (p q : ℕ) : HasCompactSupport (iterD a b p q g) :=
  hasCompactSupport_iter_dirD (hasCompactSupport_iter_dirD hg a p) b q

theorem tsupport_iterD_subset (g : (Fin d → ℝ) → ℝ) (a b : Fin d → ℝ) (p q : ℕ) :
    tsupport (iterD a b p q g) ⊆ tsupport g :=
  (tsupport_iter_dirD_subset _ b q).trans (tsupport_iter_dirD_subset g a p)

theorem iterD_zero_zero (g : (Fin d → ℝ) → ℝ) (a b : Fin d → ℝ) : iterD a b 0 0 g = g := rfl

/-- One more derivative along `b` (the outer direction). -/
theorem iterD_succ_right (g : (Fin d → ℝ) → ℝ) (a b : Fin d → ℝ) (p q : ℕ) :
    iterD a b p (q + 1) g = dirD b (iterD a b p q g) := by
  simp only [iterD, Function.iterate_succ_apply']

/-- One more derivative along `a`, before any along `b`. -/
theorem iterD_succ_left (g : (Fin d → ℝ) → ℝ) (a b : Fin d → ℝ) (p : ℕ) :
    iterD a b (p + 1) 0 g = dirD a (iterD a b p 0 g) := by
  simp only [iterD, Function.iterate_succ_apply', Function.iterate_zero, id]

/-! ## The clamped offset tests -/

variable {Rs : SiteReflection d} {ρ : RealReflection Rs}

/-- **The box hypothesis**: for every offset in the closed box `[-3/2, 3/2]²`, every point of the
shifted support of `G0 i` lies in the closed positive half space and in the cube `[-R i, R i]^d`. -/
def OffsetBox (ρ : RealReflection Rs) {k : ℕ} (G0 : Fin k → (Fin d → ℝ) → ℝ)
    (c a b : Fin d → ℝ) (R : Fin k → ℕ) : Prop :=
  ∀ A : ℝ × ℝ, |A.1| ≤ 3 / 2 → |A.2| ≤ 3 / 2 → ∀ i z, z + offsetPt c a b A ∈ tsupport (G0 i) →
    0 ≤ ρ.L z ∧ ∀ j, |z j| ≤ R i

variable {k : ℕ} {G0 : Fin k → (Fin d → ℝ) → ℝ} {c a b : Fin d → ℝ} {R : Fin k → ℕ}

theorem OffsetBox.mem {hB : OffsetBox ρ G0 c a b R} {p q : ℕ} {i : Fin k} {A : ℝ × ℝ}
    {z : Fin d → ℝ} (hz : iterD a b p q (G0 i) (z + offsetPt c a b (clampBox A)) ≠ 0) :
    0 ≤ ρ.L z ∧ ∀ j, |z j| ≤ R i :=
  hB (clampBox A) (abs_clampBox_fst_le A) (abs_clampBox_snd_le A) i z
    (tsupport_iterD_subset _ a b p q (subset_tsupport _ hz))

/-- **The clamped offset test** `z ↦ D_b^q D_a^p G0 i (z + φ(clamp A))`. -/
noncomputable def offTest (hG : ∀ i, ContDiff ℝ ∞ (G0 i)) (hB : OffsetBox ρ G0 c a b R)
    (p q : ℕ) (i : Fin k) (A : ℝ × ℝ) : BoxTest ρ (R i) where
  f z := iterD a b p q (G0 i) (z + offsetPt c a b (clampBox A))
  cont := (contDiff_iterD (hG i) a b p q).continuous.comp (continuous_id.add continuous_const)
  half _ hz := (OffsetBox.mem (hB := hB) hz).1
  supp _ hz := (OffsetBox.mem (hB := hB) hz).2

theorem offTest_f (hG : ∀ i, ContDiff ℝ ∞ (G0 i)) (hB : OffsetBox ρ G0 c a b R) (p q : ℕ)
    (i : Fin k) (A : ℝ × ℝ) (z : Fin d → ℝ) :
    (offTest hG hB p q i A).f z = iterD a b p q (G0 i) (z + offsetPt c a b (clampBox A)) := rfl

/-- Tests with equal derivative orders are equal (for rewriting the orders). -/
theorem offTest_congr (hG : ∀ i, ContDiff ℝ ∞ (G0 i)) (hB : OffsetBox ρ G0 c a b R)
    {p p' q q' : ℕ} (hp : p = p') (hq : q = q') (i : Fin k) (A : ℝ × ℝ) :
    offTest hG hB p q i A = offTest hG hB p' q' i A := by
  subst hp hq; rfl

/-- The clamped tests depend on the offset continuously in the sup norm. -/
theorem supCont_offTest (hG : ∀ i, ContDiff ℝ ∞ (G0 i)) (hGc : ∀ i, HasCompactSupport (G0 i))
    (hB : OffsetBox ρ G0 c a b R) (P Q : Fin k → ℕ) :
    SupCont (fun A i => (offTest hG hB (P i) (Q i) i A).f) R := by
  intro A i ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuous_iff.1
    ((hasCompactSupport_iterD (hGc i) a b (P i) (Q i)).uniformContinuous_of_continuous
      (contDiff_iterD (hG i) a b (P i) (Q i)).continuous) ε hε
  have hφ : Continuous fun A => offsetPt c a b (clampBox A) :=
    (continuous_offsetPt c a b).comp continuous_clampBox
  filter_upwards [Metric.tendsto_nhds.1 (hφ.tendsto A) δ hδ] with A' hA' z _
  have hd : dist (z + offsetPt c a b (clampBox A')) (z + offsetPt c a b (clampBox A)) < δ := by
    rwa [dist_add_left]
  have := hδε hd
  rw [Real.dist_eq] at this
  exact this.le

/-! ## The moved vector -/

variable {T : TestFamily d} {hd : 2 < d}

/-- **The moved vector** `u A = [∏ᵢ X(G0 i (· + φ(clamp A)))] ∈ L⁴(ℂ)`. -/
noncomputable def offU [MomentScales d] (hT : IsSuppDense T ρ) (hR : ∀ i, 1 ≤ R i)
    (hG : ∀ i, ContDiff ℝ ∞ (G0 i)) (hB : OffsetBox ρ G0 c a b R) (A : ℝ × ℝ) :
    Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ)) :=
  smearedProdL4 hT hR (fun i => (offTest hG hB 0 0 i A).cont)
    (fun i => (offTest hG hB 0 0 i A).half) (fun i => (offTest hG hB 0 0 i A).supp)

/-- `u` is continuous in the offset, on all of `ℝ²`. -/
theorem continuous_offU [MomentScales d] (hT : IsSuppDense T ρ) (hR : ∀ i, 1 ≤ R i)
    (hG : ∀ i, ContDiff ℝ ∞ (G0 i)) (hGc : ∀ i, HasCompactSupport (G0 i))
    (hB : OffsetBox ρ G0 c a b R) : Continuous (offU (hd := hd) hT hR hG hB) :=
  continuous_smearedProdL4 hT hR (fun A i => (offTest hG hB 0 0 i A).cont)
    (fun A i => (offTest hG hB 0 0 i A).half) (fun A i => (offTest hG hB 0 0 i A).supp)
    (supCont_offTest hG hGc hB (fun _ => 0) (fun _ => 0))

/-- `smearedProdL4` depends only on the tests. -/
theorem smearedProdL4_congr [MomentScales d] (hT : IsSuppDense T ρ) (hR : ∀ i, 1 ≤ R i)
    {g g' : Fin k → (Fin d → ℝ) → ℝ} (e : g = g') (hc : ∀ i, Continuous (g i))
    (hs : ∀ i z, g i z ≠ 0 → 0 ≤ ρ.L z) (hsupp : ∀ i, SupportedIn (R i : ℝ) (g i))
    (hc' : ∀ i, Continuous (g' i)) (hs' : ∀ i z, g' i z ≠ 0 → 0 ≤ ρ.L z)
    (hsupp' : ∀ i, SupportedIn (R i : ℝ) (g' i)) :
    smearedProdL4 (hd := hd) hT hR hc hs hsupp = smearedProdL4 hT hR hc' hs' hsupp' := by
  subst e; rfl

/-- **On the closed box `u A` is the product of the unclamped shifted tests**, with any proofs of
their admissibility. -/
theorem offU_eq [MomentScales d] (hT : IsSuppDense T ρ) (hR : ∀ i, 1 ≤ R i)
    (hG : ∀ i, ContDiff ℝ ∞ (G0 i)) (hB : OffsetBox ρ G0 c a b R) {A : ℝ × ℝ}
    (h1 : |A.1| ≤ 3 / 2) (h2 : |A.2| ≤ 3 / 2)
    (hc : ∀ i, Continuous fun z => G0 i (z + offsetPt c a b A))
    (hs : ∀ i z, G0 i (z + offsetPt c a b A) ≠ 0 → 0 ≤ ρ.L z)
    (hsupp : ∀ i, SupportedIn (R i : ℝ) fun z => G0 i (z + offsetPt c a b A)) :
    offU (hd := hd) hT hR hG hB A = smearedProdL4 hT hR hc hs hsupp := by
  refine smearedProdL4_congr hT hR ?_ _ _ _ _ _ _
  funext i z
  rw [offTest_f, clampBox_of_le h1 h2]
  rfl

/-- The same in the `IsOffsetTranslate` form `G A i z = G0 i (z + h((2 + s A₁)e) - h(A₂ u))`. -/
theorem offU_eq_translate [MomentScales d] (hT : IsSuppDense T ρ) (hR : ∀ i, 1 ≤ R i) {h s : ℝ}
    {e u : Fin d → ℝ} {G : ℝ × ℝ → Fin k → (Fin d → ℝ) → ℝ}
    (hGt : IsOffsetTranslate G G0 h s e u) (hG : ∀ i, ContDiff ℝ ∞ (G0 i))
    (hB : OffsetBox ρ G0 ((2 * h) • e) ((h * s) • e) (-(h • u)) R) {A : ℝ × ℝ}
    (h1 : |A.1| ≤ 3 / 2) (h2 : |A.2| ≤ 3 / 2)
    (hc : ∀ i, Continuous (G A i)) (hs : ∀ i z, G A i z ≠ 0 → 0 ≤ ρ.L z)
    (hsupp : ∀ i, SupportedIn (R i : ℝ) (G A i)) :
    offU (hd := hd) hT hR hG hB A = smearedProdL4 hT hR hc hs hsupp := by
  refine smearedProdL4_congr hT hR ?_ _ _ _ _ _ _
  funext i z
  rw [offTest_f, clampBox_of_le h1 h2, hGt A i z, offsetPt_translate]
  rfl

end StatMech.Ising.Scaling.LawL4
