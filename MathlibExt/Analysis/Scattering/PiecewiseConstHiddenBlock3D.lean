/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PiecewiseConstChainRunge3D

/-!
# Lipschitz Stability for Blocks Hidden Inside a Layer (AH68S, rung R3c)

`PiecewiseConstChainRunge3D` peels shells `Q_L \ Q_{L₂}` covered by a chain whose pieces all touch
`∂Q_L`. A piece that lies inside one layer and is surrounded by other pieces of that layer touches
neither `∂Q_L` nor any concentric cube that the earlier peeling uses.

Here each piece `j` gets an **extent** `r_j ≤ L`: the piece lies in `Q_{r_j}`, contains a patch of
an open face of `Q_{r_j}`, and the shell `Q_L \ Q_{r_j}` is covered by a chain from the exterior.
For a direction `κ ≠ 0` take a piece `j` with `κ_j ≠ 0` of **largest extent**. Every other piece
with `κ_i ≠ 0` lies in `Q_{r_i} ⊆ Q_{r_j}`, so `κ` vanishes on the shell `Q_L \ Q_{r_j}`; on
`Q_{r_j}` the piece `j` reaches a face, so the face-patch asymptotics fix the sign of the sandwich
form for every background; Runge density through the chain carries the probe out to `∂Q_L`.

This "outermost by extent" selection replaces the localized potentials of Harrach 2019 Lemma 2.11
for partitions with this extent structure (for instance unions of axis-parallel boxes whose shells
can be chained). No energy estimates for localized potentials are needed.

1. `definite_dir_of_extent`: one direction, one piece of largest extent.
2. `HasExtent`, `harrachDefinite_of_extents`, `pc_lipschitz_stability_of_extents`.
3. Witness `hiddenBlock_lipschitz_stability_3D_H1`: the core `Q_{L/2}`, a block
   `[5L/16, 7L/16] × [-L/16, L/16]²` lying inside the shell `Q_L \ Q_{L/2}` and touching neither
   `∂Q_L` nor the core, and the rest of the shell. Three independent values, Lipschitz stable from
   finitely many DtN measurements.

**Attribution.** B. Harrach, *Uniqueness and Lipschitz stability in electrical impedance tomography
with finitely many electrodes*, Inverse Problems 35 (2019) 024005 (Theorem 2.3 and the definiteness
Lemma 2.11, there via localized potentials, B. Gebauer, Inverse Probl. Imaging 2 (2008) 251-269).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.PiecewiseConstHiddenBlock3D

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

/-! ## Section 1: Outermost selection by extent -/

section Extents

variable {n : ℕ}

/-- **One direction through a chained shell.** If piece `j` reaches a face of `Q_{L₂}`, the shell
`Q_L \ Q_{L₂}` is covered by a chain and `κ` vanishes on it with `κ_j ≠ 0`, the direction `κ` is
definite on `Q_L`. -/
theorem definite_dir_of_extent {L L₂ a b : ℝ} (hL : 0 < L) (hL₂ : 0 < L₂) (h : L₂ ≤ L)
    (ha : 0 < a) (hab : a ≤ b) {lab : R3 → Fin n} (hlab : Measurable lab) {j : Fin n}
    (hpatch : HasFacePatch L₂ lab j) {Z : Set R3} (hZ : PcChainReach L L₂ lab Z)
    (hcov : ∀ᵐ x ∂(μBox3 L), x ∉ boxSetND b3 L₂ → x ∈ Z) {κ : Fin n → ℝ} (hj : κ j ≠ 0)
    (hoff : ∀ᵐ x ∂(μBox3 L), x ∉ boxSetND b3 L₂ → κ (lab x) = 0) :
    (∀ σ ∈ valueBox a b, ∃ g, 0 < pcLinForm hL ha hab hlab σ κ g) ∨
      (∀ σ ∈ valueBox a b, ∃ g, pcLinForm hL ha hab hlab σ κ g < 0) := by
  rcases definite_dir_of_facePatch hL₂ ha hab hlab hpatch hj with hpos | hneg
  · left
    intro σ hσ
    obtain ⟨G, hG⟩ := hpos σ hσ
    exact exists_pos_pcLinForm_of_inner_chain hL hL₂ h ha hab hlab hZ hcov hoff hG
  · right
    intro σ hσ
    obtain ⟨G, hG⟩ := hneg σ hσ
    have hG' : 0 < pcLinForm hL₂ ha hab hlab σ (-κ) G := by
      rw [pcLinForm_neg]; linarith
    obtain ⟨g, hg⟩ := exists_pos_pcLinForm_of_inner_chain hL hL₂ h ha hab hlab hZ hcov
      (κ := -κ) (hoff.mono fun x hx hxn => by simp [hx hxn]) hG'
    refine ⟨g, ?_⟩
    rw [pcLinForm_neg] at hg; linarith

/-- Piece `j` has **extent** `r`: `0 < r ≤ L`, the piece lies (a.e.) in `Q_r`, it contains a patch
of an open face of `Q_r`, and the shell `Q_L \ Q_r` is covered (a.e.) by a chain. -/
def HasExtent (L : ℝ) (lab : R3 → Fin n) (j : Fin n) (r : ℝ) : Prop :=
  0 < r ∧ r ≤ L ∧ (∀ᵐ x ∂(μBox3 L), lab x = j → x ∈ boxSetND b3 r) ∧ HasFacePatch r lab j ∧
    ∃ Z, PcChainReach L r lab Z ∧ ∀ᵐ x ∂(μBox3 L), x ∉ boxSetND b3 r → x ∈ Z

/-- **Harrach definiteness from extents (outermost selection).** If every piece has an extent, every
nonzero direction is definite: pick a piece with `κ_j ≠ 0` of largest extent. -/
theorem harrachDefinite_of_extents {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b)
    {lab : R3 → Fin n} (hlab : Measurable lab) (r : Fin n → ℝ)
    (hext : ∀ j, HasExtent L lab j (r j)) : HarrachDefinite hL ha hab hlab := by
  intro κ hκ
  have hne : (Finset.univ.filter fun i => κ i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hκ
    exact ⟨i, by simpa using hi⟩
  obtain ⟨j, hjmem, hjmax⟩ := Finset.exists_max_image _ r hne
  have hj : κ j ≠ 0 := (Finset.mem_filter.1 hjmem).2
  obtain ⟨hpos, hle, -, hpatch, Z, hZ, hcov⟩ := hext j
  have hin : ∀ᵐ x ∂(μBox3 L), ∀ i, lab x = i → x ∈ boxSetND b3 (r i) :=
    ae_all_iff.2 fun i => (hext i).2.2.1
  refine definite_dir_of_extent hL hpos hle ha hab hlab hpatch hZ hcov hj ?_
  filter_upwards [hin] with x hx hxn
  by_contra hk
  exact hxn (boxSetND_mono (hjmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩)) (hx _ rfl))

/-- **Lipschitz stability from finitely many measurements, from extents.** -/
theorem pc_lipschitz_stability_of_extents {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b)
    {lab : R3 → Fin n} (hlab : Measurable lab) (r : Fin n → ℝ)
    (hext : ∀ j, HasExtent L lab j (r j)) :
    ∃ G : Finset C2Fun, ∃ c : ℝ, 0 < c ∧ ∀ (σ τ : Fin n → ℝ)
      (hσ : ∀ j, a ≤ σ j ∧ σ j ≤ b) (hτ : ∀ j, a ≤ τ j ∧ τ j ≤ b),
      c * ‖σ - τ‖ ≤ ∑ g ∈ G,
        |weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L) hlab hσ)
            (c2H1 L hL g) (c2H1 L hL g) -
          weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L) hlab hτ)
            (c2H1 L hL g) (c2H1 L hL g)| :=
  pc_lipschitz_stability_of_definiteOn hL ha hab hlab
    fun κ hκ _ => harrachDefinite_of_extents hL ha hab hlab r hext κ hκ

/-- A chain step by an open convex set that misses `Q_{L₂}` and meets the exterior of `Q_L`. -/
theorem PcChainReach.step_outer {L L₂ : ℝ} {lab : R3 → Fin n} {Z O : Set R3} (i : Fin n)
    (hZ : PcChainReach L L₂ lab Z) (hO : IsOpen O) (hOc : Convex ℝ O)
    (hOd : ∀ x ∈ O, x ∉ boxSetND b3 L₂) {p : R3} (hp : p ∈ O) (hpo : p ∈ outerSet L)
    (hlab : ∀ x ∈ O, x ∉ Z → lab x = i) : PcChainReach L L₂ lab (Z ∪ O) :=
  PcChainReach.step i hZ hO hOc.isPreconnected (Set.disjoint_left.2 fun x hx => hOd x hx)
    ⟨p, hp, hZ.outer_subset hpo⟩ (Eventually.of_forall fun x hx hxZ => hlab x hx hxZ)

/-- The whole cube is its own extent shell: the chain is the exterior alone. -/
theorem reach_self (L : ℝ) (lab : R3 → Fin n) :
    ∃ Z, PcChainReach L L lab Z ∧ ∀ᵐ x ∂(μBox3 L), x ∉ boxSetND b3 L → x ∈ Z :=
  ⟨_, PcChainReach.base, (ae_restrict_mem (measurableSet_boxSetND b3 L)).mono
    fun _ hx hxn => absurd hx hxn⟩

end Extents

/-! ## Section 2: Half-spaces -/

section HalfSpace

/-- The open half-space `{r < s xₖ}`. -/
def hsp (r s : ℝ) (k : Fin 3) : Set R3 := {x : R3 | r < s * x k}

theorem mem_hsp {r s : ℝ} {k : Fin 3} {x : R3} : x ∈ hsp r s k ↔ r < s * x k := Iff.rfl

theorem isOpen_hsp (r s : ℝ) (k : Fin 3) : IsOpen (hsp r s k) :=
  isOpen_lt continuous_const (continuous_const.mul (continuous_coord k))

theorem convex_hsp (r s : ℝ) (k : Fin 3) : Convex ℝ (hsp r s k) :=
  convex_halfSpace_gt (isLinearMap_smul_coord s k) _

theorem notMem_box_of_coord {r t s : ℝ} (hs : s = 1 ∨ s = -1) {k : Fin 3} {x : R3}
    (ht : r / 2 ≤ t) (hx : t < s * x k) : x ∉ boxSetND b3 r := by
  intro hb
  have := mem_boxSetND_b3.1 hb k
  rcases hs with rfl | rfl
  · linarith [this.2]
  · have : -r / 2 = -(r / 2) := by ring
    linarith [this, (mem_boxSetND_b3.1 hb k).1]

theorem mem_outerSet_of {L : ℝ} {x : R3} (k : Fin 3) (h : L / 2 < |x k|) : x ∈ outerSet L :=
  Set.mem_iUnion.2 ⟨k, h⟩

/-- Off `Q_r`, a.e. some coordinate is beyond `±r/2`, strictly. -/
theorem ae_exists_coord_out (L r : ℝ) :
    ∀ᵐ x ∂(μBox3 L), x ∉ boxSetND b3 r → ∃ k : Fin 3, r / 2 < x k ∨ x k < -(r / 2) := by
  have hne : ∀ᵐ x ∂(μBox3 L), ∀ k : Fin 3, x k ≠ -r / 2 :=
    ae_all_iff.2 fun k => ae_coord_ne_μBox3 k _
  filter_upwards [hne] with x hx hxn
  rw [mem_boxSetND_b3] at hxn
  push Not at hxn
  obtain ⟨k, hk⟩ := hxn
  refine ⟨k, ?_⟩
  by_cases hlo : -r / 2 < x k
  · exact Or.inl (hk hlo)
  · have hlt : x k < -r / 2 := lt_of_le_of_ne (not_lt.mp hlo) (hx k)
    right; linarith [show -r / 2 = -(r / 2) by ring]

end HalfSpace

/-! ## Section 3: Witness, a block hidden inside a layer -/

section Witness

/-- The hidden block `[5L/16, 7L/16] × [-L/16, L/16]²`, inside the shell `Q_L \ Q_{L/2}`. -/
def hidBlock (L : ℝ) : Set R3 :=
  {x : R3 | 5 * L / 16 ≤ x 0} ∩ {x : R3 | x 0 ≤ 7 * L / 16} ∩ {x : R3 | |x 1| ≤ L / 16} ∩
    {x : R3 | |x 2| ≤ L / 16}

theorem isClosed_hidBlock (L : ℝ) : IsClosed (hidBlock L) :=
  (((isClosed_le continuous_const (continuous_coord 0)).inter
    (isClosed_le (continuous_coord 0) continuous_const)).inter
    (isClosed_le (continuous_coord 1).abs continuous_const)).inter
    (isClosed_le (continuous_coord 2).abs continuous_const)

theorem mem_hidBlock {L : ℝ} {x : R3} :
    x ∈ hidBlock L ↔
      5 * L / 16 ≤ x 0 ∧ x 0 ≤ 7 * L / 16 ∧ |x 1| ≤ L / 16 ∧ |x 2| ≤ L / 16 := by
  simp only [hidBlock, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]

open Classical in
/-- Three pieces: the core `Q_{L/2}` (label `0`), the hidden block (label `1`) and the rest of the
shell (label `2`). -/
noncomputable def hiddenLabel (L : ℝ) (x : R3) : Fin 3 :=
  if x ∈ boxSetND b3 (L / 2) then 0 else if x ∈ hidBlock L then 1 else 2

theorem measurable_hiddenLabel (L : ℝ) : Measurable (hiddenLabel L) := by
  unfold hiddenLabel
  exact Measurable.ite (measurableSet_boxSetND b3 (L / 2)) measurable_const
    (Measurable.ite (isClosed_hidBlock L).measurableSet measurable_const measurable_const)

theorem hiddenLabel_two {L : ℝ} {x : R3} (h0 : x ∉ boxSetND b3 (L / 2)) (h1 : x ∉ hidBlock L) :
    hiddenLabel L x = 2 := by
  rw [hiddenLabel, ite_eq_right h0, ite_eq_right h1]

theorem hiddenLabel_one {L : ℝ} {x : R3} (h0 : x ∉ boxSetND b3 (L / 2)) (h1 : x ∈ hidBlock L) :
    hiddenLabel L x = 1 := by
  rw [hiddenLabel, ite_eq_right h0, ite_eq_left h1]

/-- Points beyond `±L/4` in some coordinate are off the core. -/
theorem notMem_core {L : ℝ} {x : R3} (k : Fin 3) (h : L / 4 < x k ∨ x k < -(L / 4)) :
    x ∉ boxSetND b3 (L / 2) := by
  rcases h with h | h
  · exact notMem_box_of_coord (s := 1) (k := k) (t := L / 4) (Or.inl rfl) (le_of_eq (by ring))
      (by linarith)
  · exact notMem_box_of_coord (s := -1) (k := k) (t := L / 4) (Or.inr rfl) (le_of_eq (by ring))
      (by linarith)

theorem hidBlock_bounds {L : ℝ} {x : R3} (h : x ∈ hidBlock L) :
    5 * L / 16 ≤ x 0 ∧ x 0 ≤ 7 * L / 16 ∧ -(L / 16) ≤ x 1 ∧ x 1 ≤ L / 16 ∧
      -(L / 16) ≤ x 2 ∧ x 2 ≤ L / 16 := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_hidBlock.1 h
  exact ⟨h1, h2, (abs_le.1 h3).1, (abs_le.1 h3).2, (abs_le.1 h4).1, (abs_le.1 h4).2⟩

/-- The point `(a, b, c)`. -/
def p3 (a b c : ℝ) : R3 := mkPt ![a, b, c]

@[simp] theorem p3_0 (a b c : ℝ) : p3 a b c 0 = a := rfl
@[simp] theorem p3_1 (a b c : ℝ) : p3 a b c 1 = b := rfl
@[simp] theorem p3_2 (a b c : ℝ) : p3 a b c 2 = c := rfl

/-- Off the block in some coordinate direction. -/
theorem notMem_hidBlock {L : ℝ} {x : R3} (h : x 0 < 5 * L / 16 ∨ 7 * L / 16 < x 0 ∨
    L / 16 < x 1 ∨ x 1 < -(L / 16) ∨ L / 16 < x 2 ∨ x 2 < -(L / 16)) : x ∉ hidBlock L :=
  fun hb => by
    have := hidBlock_bounds hb
    rcases h with h | h | h | h | h | h <;> linarith

/-- A chain step by an open convex set of label `2` (off the core and off the block). -/
theorem hidden_step2 {L L₂ : ℝ} {Z : Set R3} (hZ : PcChainReach L L₂ (hiddenLabel L) Z)
    {O : Set R3} (hO : IsOpen O) (hOc : Convex ℝ O) (hOd : ∀ x ∈ O, x ∉ boxSetND b3 L₂)
    (h2 : ∀ x ∈ O, x ∉ boxSetND b3 (L / 2) ∧ x ∉ hidBlock L) {p : R3} (hp : p ∈ O)
    (hpo : p ∈ outerSet L) : PcChainReach L L₂ (hiddenLabel L) (Z ∪ O) :=
  PcChainReach.step_outer 2 hZ hO hOc hOd hp hpo fun x hx _ =>
    hiddenLabel_two (h2 x hx).1 (h2 x hx).2

/-! ### Chain for the extent `L/2` of the core -/

theorem hidden_reach_core {L : ℝ} (hL : 0 < L) :
    ∃ Z, PcChainReach L (L / 2) (hiddenLabel L) Z ∧
      ∀ᵐ x ∂(μBox3 L), x ∉ boxSetND b3 (L / 2) → x ∈ Z := by
  have hq : L / 2 / 2 ≤ L / 4 := le_of_eq (by ring)
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hm : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have o0 : ∀ a b c : ℝ, L / 2 < |a| → p3 a b c ∈ outerSet L := fun a b c h =>
    mem_outerSet_of 0 (by simpa using h)
  have o1 : ∀ a b c : ℝ, L / 2 < |b| → p3 a b c ∈ outerSet L := fun a b c h =>
    mem_outerSet_of 1 (by simpa using h)
  have o2 : ∀ a b c : ℝ, L / 2 < |c| → p3 a b c ∈ outerSet L := fun a b c h =>
    mem_outerSet_of 2 (by simpa using h)
  have hLL : L / 2 < |L| := by rw [abs_of_pos hL]; linarith
  have hLm : L / 2 < |-L| := by rw [abs_neg, abs_of_pos hL]; linarith
  have d0 : ∀ x ∈ hsp (L / 4) 1 0, x ∉ boxSetND b3 (L / 2) := fun x hx =>
    notMem_box_of_coord h1 hq hx
  have dI : ∀ {O : Set R3}, O ⊆ hsp (L / 4) 1 0 → ∀ x ∈ O, x ∉ boxSetND b3 (L / 2) :=
    fun hO x hx => d0 x (hO hx)
  -- label-`2` steps
  have r1 := hidden_step2 (PcChainReach.base (L₁ := L) (L₂ := L / 2) (lab := hiddenLabel L))
    (isOpen_hsp (L / 4) (-1) 0) (convex_hsp _ _ _) (fun x hx => notMem_box_of_coord hm hq hx)
    (fun x hx => ⟨notMem_box_of_coord hm hq hx,
      notMem_hidBlock (Or.inl (by rw [mem_hsp] at hx; linarith))⟩)
    (p := p3 (-L) 0 0) (by rw [mem_hsp]; simp; linarith) (o0 _ _ _ hLm)
  have r2 := hidden_step2 r1 (isOpen_hsp (L / 4) 1 1) (convex_hsp _ _ _)
    (fun x hx => notMem_box_of_coord h1 hq hx)
    (fun x hx => ⟨notMem_box_of_coord h1 hq hx,
      notMem_hidBlock (Or.inr (Or.inr (Or.inl (by rw [mem_hsp] at hx; linarith))))⟩)
    (p := p3 0 L 0) (by rw [mem_hsp]; simp; linarith) (o1 _ _ _ hLL)
  have r3 := hidden_step2 r2 (isOpen_hsp (L / 4) (-1) 1) (convex_hsp _ _ _)
    (fun x hx => notMem_box_of_coord hm hq hx)
    (fun x hx => ⟨notMem_box_of_coord hm hq hx,
      notMem_hidBlock (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mem_hsp] at hx; linarith)))))⟩)
    (p := p3 0 (-L) 0) (by rw [mem_hsp]; simp; linarith) (o1 _ _ _ hLm)
  have r4 := hidden_step2 r3 (isOpen_hsp (L / 4) 1 2) (convex_hsp _ _ _)
    (fun x hx => notMem_box_of_coord h1 hq hx)
    (fun x hx => ⟨notMem_box_of_coord h1 hq hx, notMem_hidBlock
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mem_hsp] at hx; linarith))))))⟩)
    (p := p3 0 0 L) (by rw [mem_hsp]; simp; linarith) (o2 _ _ _ hLL)
  have r5 := hidden_step2 r4 (isOpen_hsp (L / 4) (-1) 2) (convex_hsp _ _ _)
    (fun x hx => notMem_box_of_coord hm hq hx)
    (fun x hx => ⟨notMem_box_of_coord hm hq hx, notMem_hidBlock
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [mem_hsp] at hx; linarith))))))⟩)
    (p := p3 0 0 (-L)) (by rw [mem_hsp]; simp; linarith) (o2 _ _ _ hLm)
  have r6 := hidden_step2 r5 (isOpen_hsp (7 * L / 16) 1 0) (convex_hsp _ _ _)
    (fun x hx => d0 x (by rw [mem_hsp] at hx ⊢; linarith))
    (fun x hx => ⟨d0 x (by rw [mem_hsp] at hx ⊢; linarith),
      notMem_hidBlock (Or.inr (Or.inl (by rw [mem_hsp] at hx; linarith)))⟩)
    (p := p3 L 0 0) (by rw [mem_hsp]; simp; linarith) (o0 _ _ _ hLL)
  have r7 := hidden_step2 r6 ((isOpen_hsp (L / 4) 1 0).inter (isOpen_hsp (L / 16) 1 1))
    ((convex_hsp _ _ _).inter (convex_hsp _ _ _)) (dI Set.inter_subset_left)
    (fun x hx => ⟨dI Set.inter_subset_left x hx, notMem_hidBlock
      (Or.inr (Or.inr (Or.inl (by have := mem_hsp.1 hx.2; linarith))))⟩)
    (p := p3 L L 0) (by
      simp only [Set.mem_inter_iff, mem_hsp]
      simp only [Fin.isValue, p3_0, one_mul, p3_1]
      and_intros <;> linarith)
    (o0 _ _ _ hLL)
  have r8 := hidden_step2 r7 ((isOpen_hsp (L / 4) 1 0).inter (isOpen_hsp (L / 16) (-1) 1))
    ((convex_hsp _ _ _).inter (convex_hsp _ _ _)) (dI Set.inter_subset_left)
    (fun x hx => ⟨dI Set.inter_subset_left x hx, notMem_hidBlock
      (Or.inr (Or.inr (Or.inr (Or.inl (by have := mem_hsp.1 hx.2; linarith)))))⟩)
    (p := p3 L (-L) 0) (by
      simp only [Set.mem_inter_iff, mem_hsp]
      simp only [Fin.isValue, p3_0, one_mul, p3_1, mul_neg, neg_mul, neg_neg]
      and_intros <;> linarith)
    (o0 _ _ _ hLL)
  have r9 := hidden_step2 r8 ((isOpen_hsp (L / 4) 1 0).inter (isOpen_hsp (L / 16) 1 2))
    ((convex_hsp _ _ _).inter (convex_hsp _ _ _)) (dI Set.inter_subset_left)
    (fun x hx => ⟨dI Set.inter_subset_left x hx, notMem_hidBlock
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by have := mem_hsp.1 hx.2; linarith))))))⟩)
    (p := p3 L 0 L) (by
      simp only [Set.mem_inter_iff, mem_hsp]
      simp only [Fin.isValue, p3_0, one_mul, p3_2]
      and_intros <;> linarith)
    (o0 _ _ _ hLL)
  have r10 := hidden_step2 r9 ((isOpen_hsp (L / 4) 1 0).inter (isOpen_hsp (L / 16) (-1) 2))
    ((convex_hsp _ _ _).inter (convex_hsp _ _ _)) (dI Set.inter_subset_left)
    (fun x hx => ⟨dI Set.inter_subset_left x hx, notMem_hidBlock
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by have := mem_hsp.1 hx.2; linarith))))))⟩)
    (p := p3 L 0 (-L)) (by
      simp only [Set.mem_inter_iff, mem_hsp]
      simp only [Fin.isValue, p3_0, one_mul, p3_2, mul_neg, neg_mul, neg_neg]
      and_intros <;> linarith)
    (o0 _ _ _ hLL)
  have r11 := hidden_step2 r10
    ((isOpen_hsp (L / 4) 1 0).inter (isOpen_hsp (-(5 * L / 16)) (-1) 0))
    ((convex_hsp _ _ _).inter (convex_hsp _ _ _)) (dI Set.inter_subset_left)
    (fun x hx => ⟨dI Set.inter_subset_left x hx,
      notMem_hidBlock (Or.inl (by have := mem_hsp.1 hx.2; linarith))⟩)
    (p := p3 (9 * L / 32) L 0)
    (by
      simp only [Set.mem_inter_iff, mem_hsp]
      simp only [Fin.isValue, p3_0, one_mul, neg_mul, neg_lt_neg_iff]
      and_intros <;> linarith) (o1 _ _ _ hLL)
  -- the block itself, through a box around it
  have r12 := PcChainReach.step_outer 1 r11
    (((((isOpen_hsp (L / 4) 1 0).inter (isOpen_hsp (-(L / 8)) 1 1)).inter
      (isOpen_hsp (-(L / 8)) (-1) 1)).inter (isOpen_hsp (-(L / 8)) 1 2)).inter
      (isOpen_hsp (-(L / 8)) (-1) 2))
    (((((convex_hsp _ _ _).inter (convex_hsp _ _ _)).inter (convex_hsp _ _ _)).inter
      (convex_hsp _ _ _)).inter (convex_hsp _ _ _))
    (fun x hx => d0 x hx.1.1.1.1) (p := p3 L 0 0)
    (by
      simp only [Set.mem_inter_iff, mem_hsp]
      simp only [Fin.isValue, p3_0, one_mul, p3_1, mul_zero, Left.neg_neg_iff, Nat.ofNat_pos,
        div_pos_iff_of_pos_right, and_self_right, p3_2]
      and_intros <;> linarith) (o0 _ _ _ hLL)
    (fun x hx hxZ => by
      simp only [Set.mem_union, not_or, Set.mem_inter_iff, mem_hsp, not_and, not_lt] at hx hxZ
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := hxZ
      obtain ⟨⟨⟨⟨hx0, -⟩, -⟩, -⟩, -⟩ := hx
      refine hiddenLabel_one (d0 x hx0) (mem_hidBlock.2 ⟨?_, ?_, abs_le.2 ⟨?_, ?_⟩,
        abs_le.2 ⟨?_, ?_⟩⟩)
      · have := h11 hx0; linarith
      · linarith
      · have := h8 hx0; linarith
      · have := h7 hx0; linarith
      · have := h10 hx0; linarith
      · have := h9 hx0; linarith)
  refine ⟨_, r12, ?_⟩
  filter_upwards [ae_exists_coord_out L (L / 2)] with x hx hxn
  obtain ⟨k, hk⟩ := hx hxn
  have hk' : L / 4 < x k ∨ x k < -(L / 4) := by
    rcases hk with h | h
    · left; linarith
    · right; linarith
  have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  simp only [Set.mem_union, Set.mem_inter_iff, mem_hsp]
  rcases hk3 with rfl | rfl | rfl <;> rcases hk' with h | h
  · by_cases a6 : 7 * L / 16 < x 0
    · simp [a6]
    by_cases a7 : L / 16 < x 1
    · simp [show L / 4 < x 0 from h, a7]
    by_cases a8 : x 1 < -(L / 16)
    · have : L / 16 < -x 1 := by linarith
      simp [show L / 4 < x 0 from h, this]
    by_cases a9 : L / 16 < x 2
    · simp [show L / 4 < x 0 from h, a9]
    by_cases a10 : x 2 < -(L / 16)
    · have : L / 16 < -x 2 := by linarith
      simp [show L / 4 < x 0 from h, this]
    by_cases a11 : x 0 < 5 * L / 16
    · have : -(5 * L / 16) < -x 0 := by linarith
      simp [show L / 4 < x 0 from h, this]
    · have b1 : -(L / 8) < x 1 := by linarith
      have b2 : -(L / 8) < -x 1 := by linarith
      have b3' : -(L / 8) < x 2 := by linarith
      have b4 : -(L / 8) < -x 2 := by linarith
      simp [show L / 4 < x 0 from h, b1, b2, b3', b4]
  · have : L / 4 < -x 0 := by linarith
    simp [this]
  · simp [h]
  · have : L / 4 < -x 1 := by linarith
    simp [this]
  · simp [h]
  · have : L / 4 < -x 2 := by linarith
    simp [this]

/-! ### Chain for the extent `7L/8` of the block -/

theorem hidden_reach_block {L : ℝ} (hL : 0 < L) :
    ∃ Z, PcChainReach L (7 * L / 8) (hiddenLabel L) Z ∧
      ∀ᵐ x ∂(μBox3 L), x ∉ boxSetND b3 (7 * L / 8) → x ∈ Z := by
  have hq : 7 * L / 8 / 2 ≤ 7 * L / 16 := le_of_eq (by ring)
  have hq' : L / 2 / 2 ≤ 7 * L / 16 := by linarith
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hm : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hLL : L / 2 < |L| := by rw [abs_of_pos hL]; linarith
  have hLm : L / 2 < |-L| := by rw [abs_neg, abs_of_pos hL]; linarith
  have r1 := hidden_step2 (PcChainReach.base (L₁ := L) (L₂ := 7 * L / 8) (lab := hiddenLabel L))
    (isOpen_hsp (7 * L / 16) 1 0) (convex_hsp _ _ _) (fun x hx => notMem_box_of_coord h1 hq hx)
    (fun x hx => ⟨notMem_box_of_coord h1 hq' hx,
      notMem_hidBlock (Or.inr (Or.inl (by rw [mem_hsp] at hx; linarith)))⟩)
    (p := p3 L 0 0) (by rw [mem_hsp]; simp; linarith) (mem_outerSet_of 0 (by simpa using hLL))
  have r2 := hidden_step2 r1
    (isOpen_hsp (7 * L / 16) (-1) 0) (convex_hsp _ _ _) (fun x hx => notMem_box_of_coord hm hq hx)
    (fun x hx => ⟨notMem_box_of_coord hm hq' hx,
      notMem_hidBlock (Or.inl (by rw [mem_hsp] at hx; linarith))⟩)
    (p := p3 (-L) 0 0) (by rw [mem_hsp]; simp; linarith) (mem_outerSet_of 0 (by simpa using hLm))
  have r3 := hidden_step2 r2
    (isOpen_hsp (7 * L / 16) 1 1) (convex_hsp _ _ _) (fun x hx => notMem_box_of_coord h1 hq hx)
    (fun x hx => ⟨notMem_box_of_coord h1 hq' hx,
      notMem_hidBlock (Or.inr (Or.inr (Or.inl (by rw [mem_hsp] at hx; linarith))))⟩)
    (p := p3 0 L 0) (by rw [mem_hsp]; simp; linarith) (mem_outerSet_of 1 (by simpa using hLL))
  have r4 := hidden_step2 r3
    (isOpen_hsp (7 * L / 16) (-1) 1) (convex_hsp _ _ _) (fun x hx => notMem_box_of_coord hm hq hx)
    (fun x hx => ⟨notMem_box_of_coord hm hq' hx,
      notMem_hidBlock (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mem_hsp] at hx; linarith)))))⟩)
    (p := p3 0 (-L) 0) (by rw [mem_hsp]; simp; linarith) (mem_outerSet_of 1 (by simpa using hLm))
  have r5 := hidden_step2 r4
    (isOpen_hsp (7 * L / 16) 1 2) (convex_hsp _ _ _) (fun x hx => notMem_box_of_coord h1 hq hx)
    (fun x hx => ⟨notMem_box_of_coord h1 hq' hx, notMem_hidBlock
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mem_hsp] at hx; linarith))))))⟩)
    (p := p3 0 0 L) (by rw [mem_hsp]; simp; linarith) (mem_outerSet_of 2 (by simpa using hLL))
  have r6 := hidden_step2 r5
    (isOpen_hsp (7 * L / 16) (-1) 2) (convex_hsp _ _ _) (fun x hx => notMem_box_of_coord hm hq hx)
    (fun x hx => ⟨notMem_box_of_coord hm hq' hx, notMem_hidBlock
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [mem_hsp] at hx; linarith))))))⟩)
    (p := p3 0 0 (-L)) (by rw [mem_hsp]; simp; linarith) (mem_outerSet_of 2 (by simpa using hLm))
  refine ⟨_, r6, ?_⟩
  filter_upwards [ae_exists_coord_out L (7 * L / 8)] with x hx hxn
  obtain ⟨k, hk⟩ := hx hxn
  have hk' : 7 * L / 16 < x k ∨ 7 * L / 16 < -x k := by
    rcases hk with h | h
    · left; linarith
    · right; linarith
  have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  simp only [Set.mem_union, mem_hsp]
  rcases hk3 with rfl | rfl | rfl <;> rcases hk' with h | h <;> simp [h]

/-! ### Face patches, extents and the witness theorem -/

theorem hasFacePatch_hidden_core {L : ℝ} (hL : 0 < L) :
    HasFacePatch (L / 2) (hiddenLabel L) 0 := by
  refine ⟨p3 (-(L / 2) / 2) 0 0, ⟨0, ?_, fun i hi => ?_⟩, 1, one_pos, ?_⟩
  · simp only [p3_0, neg_div, abs_neg, abs_of_pos (by positivity : 0 < L / 2 / 2)]
  · fin_cases i
    · exact absurd rfl hi
    · simp only [Fin.mk_one, Fin.isValue, p3_1, abs_zero, Nat.ofNat_pos, div_pos_iff_of_pos_right]
      positivity
    · simp only [Fin.reduceFinMk, Fin.isValue, p3_2, abs_zero, Nat.ofNat_pos,
        div_pos_iff_of_pos_right]
      positivity
  · rw [ae_restrict_iff' (measurableSet_boxSetND b3 (L / 2))]
    exact Eventually.of_forall fun x hx _ => by simp [hiddenLabel, hx]

theorem hasFacePatch_hidden_block {L : ℝ} (hL : 0 < L) :
    HasFacePatch (7 * L / 8) (hiddenLabel L) 1 := by
  refine ⟨p3 (7 * L / 16) 0 0, ⟨0, ?_, fun i hi => ?_⟩, L / 16, by positivity, ?_⟩
  · simp only [p3_0]; rw [abs_of_pos (by positivity)]; ring
  · fin_cases i
    · exact absurd rfl hi
    · simp only [Fin.mk_one, Fin.isValue, p3_1, abs_zero, Nat.ofNat_pos, div_pos_iff_of_pos_right,
        mul_pos_iff_of_pos_left]
      positivity
    · simp only [Fin.reduceFinMk, Fin.isValue, p3_2, abs_zero, Nat.ofNat_pos,
        div_pos_iff_of_pos_right, mul_pos_iff_of_pos_left]
      positivity
  · rw [ae_restrict_iff' (measurableSet_boxSetND b3 (7 * L / 8))]
    refine Eventually.of_forall fun x hxb hx => ?_
    have hc : ∀ k : Fin 3, |x k - p3 (7 * L / 16) 0 0 k| < L / 16 := fun k => by
      have := (PiLp.norm_apply_le (x - p3 (7 * L / 16) 0 0) k).trans_lt hx
      simpa [Real.norm_eq_abs] using this
    have c0 := abs_lt.1 (hc 0)
    have c1 := abs_lt.1 (hc 1)
    have c2 := abs_lt.1 (hc 2)
    simp only [p3_0, p3_1, p3_2, sub_zero] at c0 c1 c2
    have hb0 := (mem_boxSetND_b3.1 hxb 0).2
    refine hiddenLabel_one (notMem_core 0 (Or.inl (by linarith)))
      (mem_hidBlock.2 ⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩,
        abs_le.2 ⟨by linarith, by linarith⟩⟩)

theorem hasFacePatch_hidden_rest {L : ℝ} (hL : 0 < L) :
    HasFacePatch L (hiddenLabel L) 2 := by
  refine ⟨p3 (-(L / 2)) 0 0, ⟨0, ?_, fun i hi => ?_⟩, L / 4, by positivity,
    Eventually.of_forall fun x hx => ?_⟩
  · simp only [p3_0, abs_neg, abs_of_pos (half_pos hL)]
  · fin_cases i
    · exact absurd rfl hi
    · simp only [Fin.mk_one, Fin.isValue, p3_1, abs_zero, Nat.ofNat_pos, div_pos_iff_of_pos_right]
      positivity
    · simp only [Fin.reduceFinMk, Fin.isValue, p3_2, abs_zero, Nat.ofNat_pos,
        div_pos_iff_of_pos_right]
      positivity
  · have := (PiLp.norm_apply_le (x - p3 (-(L / 2)) 0 0) 0).trans_lt hx
    simp only [PiLp.sub_apply, p3_0, Real.norm_eq_abs] at this
    have c0 := abs_lt.1 this
    exact hiddenLabel_two (notMem_core 0 (Or.inr (by linarith)))
      (notMem_hidBlock (Or.inl (by linarith)))

/-- The extents `L/2`, `7L/8`, `L` of the core, the hidden block and the rest. -/
noncomputable def hiddenExtent (L : ℝ) : Fin 3 → ℝ := ![L / 2, 7 * L / 8, L]

theorem hasExtent_hidden_core {L : ℝ} (hL : 0 < L) :
    HasExtent L (hiddenLabel L) 0 (L / 2) := by
  refine ⟨by positivity, by linarith, Eventually.of_forall fun x hx => ?_,
    hasFacePatch_hidden_core hL, hidden_reach_core hL⟩
  by_contra hc
  unfold hiddenLabel at hx
  split_ifs at hx <;> simp_all

theorem hasExtent_hidden_block {L : ℝ} (hL : 0 < L) :
    HasExtent L (hiddenLabel L) 1 (7 * L / 8) := by
  refine ⟨by positivity, by linarith, Eventually.of_forall fun x hx => ?_,
    hasFacePatch_hidden_block hL, hidden_reach_block hL⟩
  have hb : x ∈ hidBlock L := by
    by_contra hc
    unfold hiddenLabel at hx
    split_ifs at hx <;> simp_all
  have := hidBlock_bounds hb
  refine mem_boxSetND_b3.2 fun k => ?_
  have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk3 with rfl | rfl | rfl <;> constructor <;> linarith

theorem hasExtent_hidden_rest {L : ℝ} (hL : 0 < L) :
    HasExtent L (hiddenLabel L) 2 L :=
  ⟨hL, le_rfl, (ae_restrict_mem (measurableSet_boxSetND b3 L)).mono fun _ hx _ => hx,
    hasFacePatch_hidden_rest hL, reach_self L _⟩

theorem hasExtent_hidden {L : ℝ} (hL : 0 < L) (j : Fin 3) :
    HasExtent L (hiddenLabel L) j (hiddenExtent L j) := by
  fin_cases j
  exacts [hasExtent_hidden_core hL, hasExtent_hidden_block hL, hasExtent_hidden_rest hL]

/-- **Witness: a block hidden inside a layer.** The core `Q_{L/2}`, the block
`[5L/16, 7L/16] × [-L/16, L/16]²` lying in the shell `Q_L \ Q_{L/2}` and touching neither `∂Q_L`
nor the core, and the rest of the shell. Conductivities with independent values in `[a, b]` on the
three pieces are Lipschitz-stably determined by finitely many DtN measurements on `∂Q_L`. -/
theorem hiddenBlock_lipschitz_stability_3D_H1 {L a b : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hab : a ≤ b) :
    ∃ G : Finset C2Fun, ∃ c : ℝ, 0 < c ∧ ∀ (σ τ : Fin 3 → ℝ)
      (hσ : ∀ j, a ≤ σ j ∧ σ j ≤ b) (hτ : ∀ j, a ≤ τ j ∧ τ j ≤ b),
      c * ‖σ - τ‖ ≤ ∑ g ∈ G,
        |weakAnisoDtNPairingMeas hL ha
            (isMeasurableAnisoElliptic_pcField (L := L) (measurable_hiddenLabel L) hσ)
            (c2H1 L hL g) (c2H1 L hL g) -
          weakAnisoDtNPairingMeas hL ha
            (isMeasurableAnisoElliptic_pcField (L := L) (measurable_hiddenLabel L) hτ)
            (c2H1 L hL g) (c2H1 L hL g)| :=
  pc_lipschitz_stability_of_extents hL ha hab (measurable_hiddenLabel L) (hiddenExtent L)
    (hasExtent_hidden hL)

end Witness

end MathlibExt.Analysis.Scattering.PiecewiseConstHiddenBlock3D
