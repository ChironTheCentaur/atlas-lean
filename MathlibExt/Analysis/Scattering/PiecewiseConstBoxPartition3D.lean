/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PiecewiseConstHiddenBlock3D

/-!
# Lipschitz Stability for Every Partition into Axis-Parallel Boxes (AH68S, rung R3d)

Let `Q_L` be covered (a.e.) by finitely many open axis-parallel boxes `B_i`, each carrying a label
`col i`, with the conductivity equal to `σ (col i)` on `B_i`, and every label used. Then the
piecewise-constant conductivities with values in `[a, b]` are Lipschitz-stably determined by
finitely many Dirichlet-to-Neumann measurements on `∂Q_L`. The boxes may sit anywhere, so pieces
hidden behind other pieces inside a layer are included.

The proof gives every label an extent (`HasExtent` from `PiecewiseConstHiddenBlock3D`):

1. **Extent.** Twice the largest sup-norm reach `max_q max(-lo_q, hi_q)` of the label's boxes. The
   box attaining it contains a patch of an open face of the cube of that size
   (`hasFacePatch_of_box`), and every box of the label lies in that cube.
2. **Chains by sweeping** (`reach_dir`, `reach_shell`). For each of the six directions `s xₖ`, add
   for every box the open convex set `{transverse section of B_i} × {s xₖ > max(lower end, r/2)}`,
   in decreasing order of the box's outer end `s xₖ = t_i`. Off what is already reached, a point of
   this set lies in `B_i` (below `t_i`), on a null plane (at `t_i`), or in a box with a larger outer
   end (above `t_i`), which is already reached. No adjacency graph of the boxes is needed.

**Attribution.** B. Harrach, *Uniqueness and Lipschitz stability in electrical impedance tomography
with finitely many electrodes*, Inverse Problems 35 (2019) 024005 (Theorem 2.3; definiteness
Lemma 2.11 there via localized potentials). Here: largest-extent selection, face-patch asymptotics
and Runge density through sweep chains.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.PiecewiseConstBoxPartition3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D (ae_coord_ne_μBox3)
open MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D
open MathlibExt.Analysis.Scattering.PiecewiseConstLipschitzStability3D
open MathlibExt.Analysis.Scattering.PiecewiseConstAnyFaceDefinite3D
open MathlibExt.Analysis.Scattering.PiecewiseConstChainRunge3D
open MathlibExt.Analysis.Scattering.PiecewiseConstHiddenBlock3D

/-! ## Section 1: Open boxes and their sections -/

section Boxes

/-- The open slab `{lo_q < x_q < hi_q}`. -/
def slab (lo hi : Fin 3 → ℝ) (q : Fin 3) : Set R3 := hsp (lo q) 1 q ∩ hsp (-hi q) (-1) q

theorem mem_slab {lo hi : Fin 3 → ℝ} {q : Fin 3} {x : R3} :
    x ∈ slab lo hi q ↔ lo q < x q ∧ x q < hi q := by
  simp only [slab, Set.mem_inter_iff, mem_hsp, one_mul, neg_one_mul, neg_lt_neg_iff]

theorem isOpen_slab (lo hi : Fin 3 → ℝ) (q : Fin 3) : IsOpen (slab lo hi q) :=
  (isOpen_hsp _ _ _).inter (isOpen_hsp _ _ _)

theorem convex_slab (lo hi : Fin 3 → ℝ) (q : Fin 3) : Convex ℝ (slab lo hi q) :=
  (convex_hsp _ _ _).inter (convex_hsp _ _ _)

/-- The open box `∏_q (lo_q, hi_q)`. -/
def obox (lo hi : Fin 3 → ℝ) : Set R3 := ⋂ q, slab lo hi q

theorem mem_obox {lo hi : Fin 3 → ℝ} {x : R3} :
    x ∈ obox lo hi ↔ ∀ q, lo q < x q ∧ x q < hi q := by
  simp only [obox, Set.mem_iInter, mem_slab]

theorem isOpen_obox (lo hi : Fin 3 → ℝ) : IsOpen (obox lo hi) :=
  isOpen_iInter_of_finite fun q => isOpen_slab lo hi q

/-- The open section of a box transverse to the direction `k`. -/
def tbox (lo hi : Fin 3 → ℝ) (k : Fin 3) : Set R3 := ⋂ q ∈ ({q | q ≠ k} : Set (Fin 3)), slab lo hi q

theorem mem_tbox {lo hi : Fin 3 → ℝ} {k : Fin 3} {x : R3} :
    x ∈ tbox lo hi k ↔ ∀ q, q ≠ k → lo q < x q ∧ x q < hi q := by
  simp only [tbox, Set.mem_iInter, Set.mem_ofPred_eq, mem_slab]

theorem isOpen_tbox (lo hi : Fin 3 → ℝ) (k : Fin 3) : IsOpen (tbox lo hi k) :=
  (Set.toFinite _).isOpen_biInter fun q _ => isOpen_slab lo hi q

theorem convex_tbox (lo hi : Fin 3 → ℝ) (k : Fin 3) : Convex ℝ (tbox lo hi k) :=
  convex_iInter₂ fun q _ => convex_slab lo hi q

/-- Lower end of `(lo, hi)` in the coordinate `s y`, `s = ±1`. -/
noncomputable def sLo (lo hi s : ℝ) : ℝ := if s = 1 then lo else -hi

/-- Upper end of `(lo, hi)` in the coordinate `s y`, `s = ±1`. -/
noncomputable def sHi (lo hi s : ℝ) : ℝ := if s = 1 then hi else -lo

theorem interval_iff_s {lo hi s y : ℝ} (hs : s = 1 ∨ s = -1) :
    (lo < y ∧ y < hi) ↔ (sLo lo hi s < s * y ∧ s * y < sHi lo hi s) := by
  rcases hs with rfl | rfl
  · simp only [sLo, sHi, ↓reduceIte, one_mul]
  · have h : ¬ (-1 : ℝ) = 1 := by norm_num
    simp only [sLo, sHi, h, ↓reduceIte, neg_one_mul, neg_lt_neg_iff]
    exact and_comm

/-- The sweep set of a box in the direction `s xₖ`, outside `Q_r`: its transverse section times
`{s xₖ > max(lower end, r/2)}`. -/
noncomputable def dset (lo hi : Fin 3 → ℝ) (r s : ℝ) (k : Fin 3) : Set R3 :=
  tbox lo hi k ∩ hsp (max (sLo (lo k) (hi k) s) (r / 2)) s k

theorem isOpen_dset (lo hi : Fin 3 → ℝ) (r s : ℝ) (k : Fin 3) : IsOpen (dset lo hi r s k) :=
  (isOpen_tbox lo hi k).inter (isOpen_hsp _ _ _)

theorem convex_dset (lo hi : Fin 3 → ℝ) (r s : ℝ) (k : Fin 3) : Convex ℝ (dset lo hi r s k) :=
  (convex_tbox lo hi k).inter (convex_hsp _ _ _)

/-- A box point beyond `r/2` in the direction `s xₖ` lies in the sweep set. -/
theorem mem_dset_of_obox {lo hi : Fin 3 → ℝ} {r s : ℝ} (hs : s = 1 ∨ s = -1) {k : Fin 3}
    {x : R3} (hx : x ∈ obox lo hi) (hk : r / 2 < s * x k) : x ∈ dset lo hi r s k := by
  have hb := mem_obox.1 hx
  refine ⟨mem_tbox.2 fun q _ => hb q, mem_hsp.2 (max_lt ((interval_iff_s hs).1 (hb k)).1 hk)⟩

end Boxes

/-! ## Section 2: Chains by sweeping -/

section Sweep

variable {n m : ℕ}

/-- **Sweep in one direction.** Every chain `Z₀` extends to a chain containing the sweep sets of all
boxes in the direction `s xₖ`. -/
theorem reach_dir {L r : ℝ} (hL : 0 < L) (hr : 0 < r) {lab : R3 → Fin n}
    {lo hi : Fin m → Fin 3 → ℝ} {col : Fin m → Fin n} (hlh : ∀ i q, lo i q < hi i q)
    (hcov : ∀ᵐ x ∂(μBox3 L), ∃ i, x ∈ obox (lo i) (hi i))
    (hcol : ∀ i, ∀ᵐ x ∂(μBox3 L), x ∈ obox (lo i) (hi i) → lab x = col i)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (k : Fin 3) {Z₀ : Set R3} (hZ₀ : PcChainReach L r lab Z₀) :
    ∃ Z, PcChainReach L r lab Z ∧ Z₀ ⊆ Z ∧ ∀ i, dset (lo i) (hi i) r s k ⊆ Z := by
  classical
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  set t : Fin m → ℝ := fun i => sHi (lo i k) (hi i k) s with ht
  have hcolall : ∀ᵐ x ∂(μBox3 L), ∀ i, x ∈ obox (lo i) (hi i) → lab x = col i :=
    ae_all_iff.2 hcol
  have hne : ∀ᵐ x ∂(μBox3 L), ∀ i, x k ≠ hi i k ∧ x k ≠ lo i k :=
    ae_all_iff.2 fun i => (ae_coord_ne_μBox3 k _).and (ae_coord_ne_μBox3 k _)
  suffices H : ∀ S : Finset (Fin m), (∀ x y, y ∈ S → t y < t x → x ∈ S) →
      ∃ Z, PcChainReach L r lab Z ∧ Z₀ ⊆ Z ∧ ∀ i ∈ S, dset (lo i) (hi i) r s k ⊆ Z by
    obtain ⟨Z, hZ, hZ0, hZS⟩ := H Finset.univ fun x _ _ _ => Finset.mem_univ x
    exact ⟨Z, hZ, hZ0, fun i => hZS i (Finset.mem_univ i)⟩
  intro S
  refine Finset.induction_on_max_value (fun i => -t i) S
    (fun _ => ⟨Z₀, hZ₀, le_rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩) ?_
  intro a S _ hmax ih hup
  have hupS : ∀ x y, y ∈ S → t y < t x → x ∈ S := fun x y hy hlt => by
    rcases Finset.mem_insert.1 (hup x y (Finset.mem_insert_of_mem hy) hlt) with rfl | h
    · have := hmax y hy; linarith
    · exact h
  obtain ⟨Z, hZ, hZ0, hZS⟩ := ih hupS
  -- the new chain step
  set M := max (sLo (lo a k) (hi a k) s) (r / 2) + L with hM
  have hMr : r / 2 + L ≤ M := by rw [hM]; linarith [le_max_right (sLo (lo a k) (hi a k) s) (r / 2)]
  let p : R3 := mkPt fun q => if q = k then s * M else (lo a q + hi a q) / 2
  have hp : p ∈ dset (lo a) (hi a) r s k := by
    refine ⟨mem_tbox.2 fun q hq => ?_, mem_hsp.2 ?_⟩
    · simp only [p, mkPt_apply, hq, ↓reduceIte]
      constructor <;> linarith [hlh a q]
    · simp only [p, mkPt_apply, ↓reduceIte, ← mul_assoc, hss, one_mul, hM]
      linarith
  have hpo : p ∈ outerSet L := by
    refine mem_outerSet_of k ?_
    simp only [p, mkPt_apply, ↓reduceIte, abs_mul]
    have h1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [h1, one_mul, abs_of_pos (by linarith)]
    linarith
  have hstep : PcChainReach L r lab (Z ∪ dset (lo a) (hi a) r s k) := by
    refine PcChainReach.step (col a) hZ (isOpen_dset _ _ _ _ _)
      (convex_dset _ _ _ _ _).isPreconnected
      (Set.disjoint_left.2 fun x hx => notMem_box_of_coord hs (le_max_right _ _) hx.2)
      ⟨p, hp, hZ.outer_subset hpo⟩ ?_
    filter_upwards [hne, hcov, hcolall] with x hnex hcx hcolx hxO hxZ
    obtain ⟨hxT, hxH⟩ := hxO
    rw [mem_hsp] at hxH
    rcases lt_trichotomy (s * x k) (t a) with hlt | heq | hgt
    · refine hcolx a (mem_obox.2 fun q => ?_)
      by_cases hq : q = k
      · subst hq
        exact (interval_iff_s hs).2 ⟨(le_max_left _ _).trans_lt hxH, hlt⟩
      · exact mem_tbox.1 hxT q hq
    · exfalso
      rcases hs with rfl | rfl
      · simp only [ht, sHi, ↓reduceIte, one_mul] at heq
        exact (hnex a).1 heq
      · have h : ¬ (-1 : ℝ) = 1 := by norm_num
        simp only [ht, sHi, h, ↓reduceIte, neg_one_mul, neg_inj] at heq
        exact (hnex a).2 heq
    · exfalso
      obtain ⟨D, hD⟩ := hcx
      have hDk := (interval_iff_s hs).1 ((mem_obox.1 hD) k)
      have htD : t a < t D := hgt.trans hDk.2
      have hDS : D ∈ S := by
        rcases Finset.mem_insert.1 (hup D a (Finset.mem_insert_self a S) htD) with rfl | h
        · exact absurd htD (lt_irrefl _)
        · exact h
      exact hxZ (hZS D hDS (mem_dset_of_obox hs hD
        ((le_max_right _ _).trans_lt hxH)))
  refine ⟨_, hstep, hZ0.trans Set.subset_union_left, fun i hi => ?_⟩
  rcases Finset.mem_insert.1 hi with rfl | hi
  · exact Set.subset_union_right
  · exact (hZS i hi).trans Set.subset_union_left

/-- **The shell `Q_L \ Q_r` of a box cover is covered by a chain.** -/
theorem reach_shell {L r : ℝ} (hL : 0 < L) (hr : 0 < r) {lab : R3 → Fin n}
    {lo hi : Fin m → Fin 3 → ℝ} {col : Fin m → Fin n} (hlh : ∀ i q, lo i q < hi i q)
    (hcov : ∀ᵐ x ∂(μBox3 L), ∃ i, x ∈ obox (lo i) (hi i))
    (hcol : ∀ i, ∀ᵐ x ∂(μBox3 L), x ∈ obox (lo i) (hi i) → lab x = col i) :
    ∃ Z, PcChainReach L r lab Z ∧ ∀ᵐ x ∂(μBox3 L), x ∉ boxSetND b3 r → x ∈ Z := by
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hm : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  obtain ⟨Z1, c1, s1, d1⟩ := reach_dir hL hr hlh hcov hcol h1 0 PcChainReach.base
  obtain ⟨Z2, c2, s2, d2⟩ := reach_dir hL hr hlh hcov hcol hm 0 c1
  obtain ⟨Z3, c3, s3, d3⟩ := reach_dir hL hr hlh hcov hcol h1 1 c2
  obtain ⟨Z4, c4, s4, d4⟩ := reach_dir hL hr hlh hcov hcol hm 1 c3
  obtain ⟨Z5, c5, s5, d5⟩ := reach_dir hL hr hlh hcov hcol h1 2 c4
  obtain ⟨Z6, c6, s6, d6⟩ := reach_dir hL hr hlh hcov hcol hm 2 c5
  refine ⟨Z6, c6, ?_⟩
  filter_upwards [ae_exists_coord_out L r, hcov] with x hx hcx hxn
  obtain ⟨k, hk⟩ := hx hxn
  obtain ⟨D, hD⟩ := hcx
  have hk' : r / 2 < 1 * x k ∨ r / 2 < -1 * x k := by
    rcases hk with h | h
    · left; linarith
    · right; linarith
  have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk3 with rfl | rfl | rfl <;> rcases hk' with h | h
  · exact s6 (s5 (s4 (s3 (s2 (d1 D (mem_dset_of_obox h1 hD h))))))
  · exact s6 (s5 (s4 (s3 (d2 D (mem_dset_of_obox hm hD h)))))
  · exact s6 (s5 (s4 (d3 D (mem_dset_of_obox h1 hD h))))
  · exact s6 (s5 (d4 D (mem_dset_of_obox hm hD h)))
  · exact s6 (d5 D (mem_dset_of_obox h1 hD h))
  · exact d6 D (mem_dset_of_obox hm hD h)

end Sweep

/-! ## Section 3: Extents of a box cover -/

section Extent

variable {n m : ℕ}

/-- Sup-norm reach `max_q max(-lo_q, hi_q)` of the closed box `∏ [lo_q, hi_q]`. -/
noncomputable def reach (lo hi : Fin 3 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun q => max (-lo q) (hi q)

theorem le_reach (lo hi : Fin 3 → ℝ) (q : Fin 3) : max (-lo q) (hi q) ≤ reach lo hi :=
  Finset.le_sup' (f := fun q => max (-lo q) (hi q)) (Finset.mem_univ q)

theorem reach_pos {lo hi : Fin 3 → ℝ} (h : ∀ q, lo q < hi q) : 0 < reach lo hi := by
  have := le_reach lo hi 0
  have h0 := h 0
  linarith [le_max_left (-lo 0) (hi 0), le_max_right (-lo 0) (hi 0)]

theorem reach_le {L : ℝ} {lo hi : Fin 3 → ℝ} (h : ∀ q, -(L / 2) ≤ lo q ∧ hi q ≤ L / 2) :
    reach lo hi ≤ L / 2 :=
  Finset.sup'_le _ _ fun q _ => max_le (by linarith [(h q).1]) (h q).2

theorem abs_lt_reach {lo hi : Fin 3 → ℝ} {x : R3} (hx : x ∈ obox lo hi) (q : Fin 3) :
    -reach lo hi < x q ∧ x q < reach lo hi := by
  have hb := (mem_obox.1 hx) q
  have := le_reach lo hi q
  constructor
  · linarith [le_max_left (-lo q) (hi q)]
  · linarith [le_max_right (-lo q) (hi q)]

/-- **Face patch of the outermost box.** A box of reach `R` with label `c` contains a patch of an
open face of `Q_{2R}`. -/
theorem hasFacePatch_of_box {L : ℝ} {lab : R3 → Fin n} {lo hi : Fin 3 → ℝ} {c : Fin n}
    (hlh : ∀ q, lo q < hi q) (hRL : 2 * reach lo hi ≤ L)
    (hcol : ∀ᵐ x ∂(μBox3 L), x ∈ obox lo hi → lab x = c) :
    HasFacePatch (2 * reach lo hi) lab c := by
  set R := reach lo hi with hRdef
  have hR : 0 < R := reach_pos hlh
  have hR2 : 2 * R / 2 = R := by ring
  obtain ⟨q₀, -, hq₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun q => max (-lo q) (hi q))
  have hq₀' : R = max (-lo q₀) (hi q₀) := hq₀
  set δ := Finset.univ.inf' Finset.univ_nonempty fun q => (hi q - lo q) / 2 with hδdef
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).2 fun q _ => by linarith [hlh q]
  have hδq : ∀ q, δ ≤ (hi q - lo q) / 2 := fun q =>
    Finset.inf'_le (f := fun q => (hi q - lo q) / 2) (Finset.mem_univ q)
  have hmid : ∀ q, |(lo q + hi q) / 2| < R := fun q => by
    have := le_reach lo hi q
    rw [abs_lt]
    constructor
    · linarith [le_max_left (-lo q) (hi q), hlh q]
    · linarith [le_max_right (-lo q) (hi q), hlh q]
  have hcol' : ∀ᵐ x ∂(μBox3 (2 * R)), x ∈ obox lo hi → lab x = c := ae_mono (μBox3_mono hRL) hcol
  -- coordinates of a point in the ball
  have hball : ∀ (p x : R3), ‖x - p‖ < δ → ∀ q, |x q - p q| < δ := fun p x hx q => by
    have := (PiLp.norm_apply_le (x - p) q).trans_lt hx
    simpa [Real.norm_eq_abs] using this
  rcases max_choice (-lo q₀) (hi q₀) with hc | hc
  · -- the face `x_{q₀} = lo_{q₀} = -R`
    rw [hc] at hq₀'
    let p : R3 := mkPt fun q => if q = q₀ then lo q₀ else (lo q + hi q) / 2
    refine ⟨p, ⟨q₀, ?_, fun i hi => ?_⟩, δ, hδ, ?_⟩
    · simp only [p, mkPt_apply, ↓reduceIte, hR2]
      rw [abs_of_neg (by linarith)]; linarith
    · simp only [p, mkPt_apply, hi, ↓reduceIte, hR2]; exact hmid i
    · filter_upwards [hcol', ae_restrict_mem (measurableSet_boxSetND b3 (2 * R))]
        with x hx hxb hxp
      have hxb' := mem_boxSetND_b3.1 hxb
      refine hx (mem_obox.2 fun q => ?_)
      have hq := abs_lt.1 (hball p x hxp q)
      by_cases hqq : q = q₀
      · subst hqq
        simp only [p, mkPt_apply, ↓reduceIte] at hq
        have := (hxb' q).1
        rw [show -(2 * R) / 2 = -R by ring] at this
        constructor <;> linarith [hδq q]
      · simp only [p, mkPt_apply, hqq, ↓reduceIte] at hq
        constructor <;> linarith [hδq q]
  · -- the face `x_{q₀} = hi_{q₀} = R`
    rw [hc] at hq₀'
    let p : R3 := mkPt fun q => if q = q₀ then hi q₀ else (lo q + hi q) / 2
    refine ⟨p, ⟨q₀, ?_, fun i hi => ?_⟩, δ, hδ, ?_⟩
    · simp only [p, mkPt_apply, ↓reduceIte, hR2]
      rw [abs_of_pos (by linarith)]; linarith
    · simp only [p, mkPt_apply, hi, ↓reduceIte, hR2]; exact hmid i
    · filter_upwards [hcol', ae_coord_ne_μBox3 q₀ (hi q₀),
        ae_restrict_mem (measurableSet_boxSetND b3 (2 * R))] with x hx hne hxb hxp
      have hxb' := mem_boxSetND_b3.1 hxb
      refine hx (mem_obox.2 fun q => ?_)
      have hq := abs_lt.1 (hball p x hxp q)
      by_cases hqq : q = q₀
      · subst hqq
        simp only [p, mkPt_apply, ↓reduceIte] at hq
        have h2 := (hxb' q).2
        rw [hR2] at h2
        have h3 : x q < hi q := lt_of_le_of_ne (by linarith) hne
        constructor <;> linarith [hδq q]
      · simp only [p, mkPt_apply, hqq, ↓reduceIte] at hq
        constructor <;> linarith [hδq q]

/-- Hypotheses of a cover of `Q_L` by finitely many open axis-parallel boxes with labels:
nondegenerate boxes inside `Q_L`, covering `Q_L` a.e., the field `lab` equal to the box's label a.e.
on the box, and every label used. -/
structure IsBoxCover (L : ℝ) (lab : R3 → Fin n) (lo hi : Fin m → Fin 3 → ℝ) (col : Fin m → Fin n) :
    Prop where
  lt : ∀ i q, lo i q < hi i q
  inside : ∀ i q, -(L / 2) ≤ lo i q ∧ hi i q ≤ L / 2
  cover : ∀ᵐ x ∂(μBox3 L), ∃ i, x ∈ obox (lo i) (hi i)
  label : ∀ i, ∀ᵐ x ∂(μBox3 L), x ∈ obox (lo i) (hi i) → lab x = col i
  surj : ∀ j, ∃ i, col i = j

/-- The box of largest reach among the boxes of label `j`. -/
theorem exists_outermost_box {lo hi : Fin m → Fin 3 → ℝ} {col : Fin m → Fin n}
    (hsurj : ∀ j, ∃ i, col i = j) (j : Fin n) :
    ∃ i, col i = j ∧ ∀ i', col i' = j → reach (lo i') (hi i') ≤ reach (lo i) (hi i) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hsurj j
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => col i = j)
    (fun i => reach (lo i) (hi i)) ⟨i₀, by simp [hi₀]⟩
  exact ⟨i, (Finset.mem_filter.1 hi).2, fun i' h' => hmax i' (by simp [h'])⟩

/-- **Every label of a box cover has an extent.** -/
theorem hasExtent_of_boxCover {L : ℝ} (hL : 0 < L) {lab : R3 → Fin n}
    {lo hi : Fin m → Fin 3 → ℝ} {col : Fin m → Fin n} (hP : IsBoxCover L lab lo hi col) {j : Fin n}
    {i : Fin m} (hij : col i = j)
    (hmax : ∀ i', col i' = j → reach (lo i') (hi i') ≤ reach (lo i) (hi i)) :
    HasExtent L lab j (2 * reach (lo i) (hi i)) := by
  have hR := reach_pos (hP.lt i)
  have hRL : 2 * reach (lo i) (hi i) ≤ L := by linarith [reach_le (hP.inside i)]
  refine ⟨by positivity, hRL, ?_, hij ▸ hasFacePatch_of_box (hP.lt i) hRL (hP.label i),
    reach_shell hL (by positivity) hP.lt hP.cover hP.label⟩
  filter_upwards [hP.cover, ae_all_iff.2 hP.label] with x ⟨D, hD⟩ hlx hxj
  have hcD : col D = j := (hlx D hD).symm.trans hxj
  have hDle := hmax D hcD
  refine mem_boxSetND_b3.2 fun q => ?_
  have := abs_lt_reach hD q
  constructor <;> linarith

end Extent

/-! ## Section 4: Main theorems -/

section Main

variable {n m : ℕ}

/-- **Harrach definiteness for every box cover.** -/
theorem harrachDefinite_of_boxCover {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b)
    {lab : R3 → Fin n} (hlab : Measurable lab) {lo hi : Fin m → Fin 3 → ℝ} {col : Fin m → Fin n}
    (hP : IsBoxCover L lab lo hi col) : HarrachDefinite hL ha hab hlab := by
  choose I hI hmax using exists_outermost_box (lo := lo) (hi := hi) hP.surj
  exact harrachDefinite_of_extents hL ha hab hlab (fun j => 2 * reach (lo (I j)) (hi (I j)))
    fun j => hasExtent_of_boxCover hL hP (hI j) (hmax j)

/-- **Lipschitz stability from finitely many measurements for every partition into axis-parallel
boxes.** Let `Q_L` be covered a.e. by finitely many open boxes `B_i` with labels `col i`, every
label used, and `lab = col i` a.e. on `B_i`. There are finitely many `C²` boundary potentials `G`
and `c > 0` with `c ‖σ - τ‖_∞ ≤ ∑_{g ∈ G} |⟨Λ_σ g, g⟩ - ⟨Λ_τ g, g⟩|` for all `σ, τ ∈ [a, b]ⁿ`. -/
theorem pc_lipschitz_stability_boxCover_3D_H1 {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b)
    {lab : R3 → Fin n} (hlab : Measurable lab) {lo hi : Fin m → Fin 3 → ℝ} {col : Fin m → Fin n}
    (hP : IsBoxCover L lab lo hi col) :
    ∃ G : Finset C2Fun, ∃ c : ℝ, 0 < c ∧ ∀ (σ τ : Fin n → ℝ)
      (hσ : ∀ j, a ≤ σ j ∧ σ j ≤ b) (hτ : ∀ j, a ≤ τ j ∧ τ j ≤ b),
      c * ‖σ - τ‖ ≤ ∑ g ∈ G,
        |weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L) hlab hσ)
            (c2H1 L hL g) (c2H1 L hL g) -
          weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L) hlab hτ)
            (c2H1 L hL g) (c2H1 L hL g)| :=
  pc_lipschitz_stability_of_definiteOn hL ha hab hlab
    fun κ hκ _ => harrachDefinite_of_boxCover hL ha hab hlab hP κ hκ

/-! ### Witness: the hypotheses are satisfiable (one box, the whole cube) -/

theorem isBoxCover_single {L : ℝ} (hL : 0 < L) :
    IsBoxCover L (fun _ => (0 : Fin 1)) (fun (_ : Fin 1) _ => -(L / 2)) (fun (_ : Fin 1) _ => L / 2)
      (fun _ => 0) where
  lt _ _ := by linarith
  inside _ _ := ⟨le_rfl, le_rfl⟩
  cover := by
    have hne : ∀ᵐ x ∂(μBox3 L), ∀ q : Fin 3, x q ≠ L / 2 :=
      ae_all_iff.2 fun q => ae_coord_ne_μBox3 q _
    filter_upwards [hne, ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx hxb
    refine ⟨0, mem_obox.2 fun q => ?_⟩
    have := (mem_boxSetND_b3.1 hxb) q
    exact ⟨by linarith [this.1], lt_of_le_of_ne this.2 (hx q)⟩
  label _ := Eventually.of_forall fun _ _ => rfl
  surj j := ⟨0, Subsingleton.elim _ _⟩

end Main

end MathlibExt.Analysis.Scattering.PiecewiseConstBoxPartition3D
