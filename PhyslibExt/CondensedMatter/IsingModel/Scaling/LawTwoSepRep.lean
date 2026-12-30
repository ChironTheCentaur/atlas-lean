/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepStation
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepAct
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepSwap
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepEdge

/-!
# The Pairing Representation and Stationarity of `TwoSepIdentity` (rung TS3)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:two`. The two open inputs `hrep`, `hdiag` of
`blockFn_eq_integral_of_edgeData` (`LawTwoSepEdge`):

* `EdgeTests F χ g k`: the edge vectors `g n A` in terms of tests. Up to the cut-off `χ A`, the
  real and imaginary parts are limits of family monomials with tests `Gb n ++ G A`: one block test
  and `k` outer tests; the complex block test is `amp (pos z) φ z e^{iπ n · pos z / 2}`, with a
  planar position `pos` (`PosMap`);
* `sepConf`: the separated density integrated against the outer tests, the two block points being
  read at planar positions `y`;
* `pairing_eq_integral_sepConf` (**`hrep`**): if the operator between the edges acts on moments as
  the translation by `w x'` (`MomentAct`), the pairing of two edge vectors is
  `∫ y, ρ y e_{-(a, b)}(y) · S(x', y)`, `ρ y = amp₋(y₁) amp₊(y₂)`;
* `sepConf_diag` (**`hdiag`**): when the outer tests at offset `y` are the base tests moved by the
  same planar vector as the block, the value on the diagonal is that of the base configuration with
  the relative translation `w y + D₊ y₂ - τ (D₋ y₁)`. Only the translation invariance of the
  separated density is used (`IsSepDensity.translate`), no rotation invariance.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.TwoSep

open MeasureTheory Filter Topology
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.LawSlab StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.LawL4
open StatMech.Ising.Scaling.TruncatedEvenLaw StatMech.Ising.Scaling.SepDensity
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.TorusFourierDecay
open StatMech.Ising.Scaling.RealAxisPairing
open scoped ENNReal Real

variable {d : ℕ}

/-! ## Characters and halves -/

/-- The point of `ℝ⁴` with given halves. -/
def glue (a b : Fin 2 → ℝ) : Fin 4 → ℝ := (Fin.append a b : Fin (2 + 2) → ℝ)

@[simp] theorem fstHalf_glue (a b : Fin 2 → ℝ) : fstHalf (glue a b) = a :=
  funext fun i => Fin.append_left a b i

@[simp] theorem sndHalf_glue (a b : Fin 2 → ℝ) : sndHalf (glue a b) = b :=
  funext fun i => Fin.append_right a b i

theorem half_ext {y y' : Fin 4 → ℝ} (h1 : fstHalf y = fstHalf y') (h2 : sndHalf y = sndHalf y') :
    y = y' :=
  funext fun i => Fin.addCases (m := 2) (n := 2) (motive := fun i => y i = y' i)
    (fun i => congrFun h1 i) (fun i => congrFun h2 i) i

theorem torusChar_neg_eq_offsetChar (a : Fin 2 → ℤ) (p : Fin 2 → ℝ) :
    torusChar (-a) p = offsetChar (BlockInputs.toPair a) (RealAxisPairing.toPair p) := by
  unfold torusChar offsetChar BlockInputs.toPair RealAxisPairing.toPair
  congr 1
  simp only [Fin.sum_univ_two, Pi.neg_apply]
  push_cast; ring

theorem torusChar_neg_append (a b : Fin 2 → ℤ) (y : Fin 4 → ℝ) :
    torusChar (-(Fin.append a b)) y =
      offsetChar (BlockInputs.toPair a) (RealAxisPairing.toPair (fstHalf y)) *
        offsetChar (BlockInputs.toPair b) (RealAxisPairing.toPair (sndHalf y)) := by
  have h : -(Fin.append a b : Fin (2 + 2) → ℤ) = Fin.append (-a) (-b) := by
    funext i
    refine Fin.addCases (motive := fun i => (-(Fin.append a b : Fin (2 + 2) → ℤ)) i =
      Fin.append (-a) (-b) i) (fun i => ?_) (fun i => ?_) i
    · rw [Pi.neg_apply, Fin.append_left, Fin.append_left, Pi.neg_apply]
    · rw [Pi.neg_apply, Fin.append_right, Fin.append_right, Pi.neg_apply]
  rw [← torusChar_neg_eq_offsetChar, ← torusChar_neg_eq_offsetChar, torusChar_append]
  exact congrArg (fun n => torusChar n y) h

/-! ## The two block slots of a configuration -/

section Slots

variable (k₁ k₂ : ℕ)

/-- The slot of the left block point. -/
def blkL : Fin ((1 + k₁) + (1 + k₂)) := Fin.castAdd (1 + k₂) (Fin.castAdd k₁ 0)

/-- The slot of the right block point. -/
def blkR : Fin ((1 + k₁) + (1 + k₂)) := Fin.natAdd (1 + k₁) (Fin.castAdd k₂ 0)

variable {k₁ k₂}

/-- The slots of the left outer points. -/
def outL (i : Fin k₁) : Fin ((1 + k₁) + (1 + k₂)) := Fin.castAdd (1 + k₂) (Fin.natAdd 1 i)

/-- The slots of the right outer points. -/
def outR (i : Fin k₂) : Fin ((1 + k₁) + (1 + k₂)) := Fin.natAdd (1 + k₁) (Fin.natAdd 1 i)

/-- A configuration from its four groups. -/
def quad {E : Type*} (bl : E) (ol : Fin k₁ → E) (br : E) (or : Fin k₂ → E) :
    Fin ((1 + k₁) + (1 + k₂)) → E :=
  Fin.append (Fin.append (fun _ => bl) ol) (Fin.append (fun _ => br) or)

section QuadLemmas

variable {E : Type*} (bl : E) (ol : Fin k₁ → E) (br : E) (or : Fin k₂ → E)

@[simp] theorem quad_blkL : quad bl ol br or (blkL k₁ k₂) = bl := by simp [quad, blkL]
@[simp] theorem quad_blkR : quad bl ol br or (blkR k₁ k₂) = br := by simp [quad, blkR]
@[simp] theorem quad_outL (i : Fin k₁) : quad bl ol br or (outL i) = ol i := by simp [quad, outL]
@[simp] theorem quad_outR (i : Fin k₂) : quad bl ol br or (outR i) = or i := by simp [quad, outR]

theorem slot_cases {p : Fin ((1 + k₁) + (1 + k₂)) → Prop} (h1 : p (blkL k₁ k₂))
    (h2 : ∀ i, p (outL i)) (h3 : p (blkR k₁ k₂)) (h4 : ∀ i, p (outR i)) (i) : p i := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => h2 i) i
    rw [Subsingleton.elim i 0]; exact h1
  · refine Fin.addCases (fun i => ?_) (fun i => h4 i) i
    rw [Subsingleton.elim i 0]; exact h3

theorem slot_ext {x y : Fin ((1 + k₁) + (1 + k₂)) → E} (h1 : x (blkL k₁ k₂) = y (blkL k₁ k₂))
    (h2 : ∀ i, x (outL i) = y (outL i)) (h3 : x (blkR k₁ k₂) = y (blkR k₁ k₂))
    (h4 : ∀ i, x (outR i) = y (outR i)) : x = y :=
  funext (slot_cases (p := fun i => x i = y i) h1 h2 h3 h4)

theorem prod_quad {X : Type*} (bl : X → ℝ) (ol : Fin k₁ → X → ℝ) (br : X → ℝ)
    (or : Fin k₂ → X → ℝ) (x : Fin ((1 + k₁) + (1 + k₂)) → X) :
    ∏ i, quad bl ol br or i (x i) = bl (x (blkL k₁ k₂)) * br (x (blkR k₁ k₂)) *
      ((∏ i, ol i (x (outL i))) * ∏ i, or i (x (outR i))) := by
  rw [Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [quad, Fin.append_left, Fin.append_right, Fin.prod_univ_one]
  simp only [blkL, blkR, outL, outR]
  ring

end QuadLemmas

theorem fstHalf_add (y y' : Fin 4 → ℝ) : fstHalf (y + y') = fstHalf y + fstHalf y' := rfl

theorem sndHalf_add (y y' : Fin 4 → ℝ) : sndHalf (y + y') = sndHalf y + sndHalf y' := rfl

theorem fstHalf_smul (a : ℝ) (y : Fin 4 → ℝ) : fstHalf (a • y) = a • fstHalf y := rfl

theorem sndHalf_smul (a : ℝ) (y : Fin 4 → ℝ) : sndHalf (a • y) = a • sndHalf y := rfl

/-- The planar positions of the two block points, as a position map of the configuration. -/
noncomputable def pairPos (k₁ k₂ : ℕ) (Qm Qp : PosMap (Fin d → ℝ) (Fin 2 → ℝ)) :
    PosMap (Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) (Fin 4 → ℝ) where
  ℓ :=
    { toFun := fun x => glue (Qm.ℓ (x (blkL k₁ k₂))) (Qp.ℓ (x (blkR k₁ k₂)))
      map_add' := fun x y => half_ext
        (by simp only [Pi.add_apply, map_add, fstHalf_add, fstHalf_glue])
        (by simp only [Pi.add_apply, map_add, sndHalf_add, sndHalf_glue])
      map_smul' := fun a x => half_ext
        (by simp only [Pi.smul_apply, map_smul, fstHalf_smul, fstHalf_glue, RingHom.id_apply])
        (by simp only [Pi.smul_apply, map_smul, sndHalf_smul, sndHalf_glue, RingHom.id_apply]) }
  D :=
    { toFun := fun y => quad (Qm.D (fstHalf y)) (fun _ => 0) (Qp.D (sndHalf y)) (fun _ => 0)
      map_add' := fun x y => slot_ext (by simp [fstHalf_add]) (by simp) (by simp [sndHalf_add])
        (by simp)
      map_smul' := fun a x => slot_ext (by simp [fstHalf_smul]) (by simp)
        (by simp [sndHalf_smul]) (by simp) }
  c := glue Qm.c Qp.c
  ℓ_D p := half_ext (by simp [Qm.ℓ_D]) (by simp [Qp.ℓ_D])

variable (Qm Qp : PosMap (Fin d → ℝ) (Fin 2 → ℝ)) (x : Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ)

theorem fstHalf_pos : fstHalf ((pairPos k₁ k₂ Qm Qp).pos x) = Qm.pos (x (blkL k₁ k₂)) := by
  simp [fstHalf_add, PosMap.pos, pairPos]

theorem sndHalf_pos : sndHalf ((pairPos k₁ k₂ Qm Qp).pos x) = Qp.pos (x (blkR k₁ k₂)) := by
  simp [sndHalf_add, PosMap.pos, pairPos]

theorem fstHalf_sub (y y' : Fin 4 → ℝ) : fstHalf (y - y') = fstHalf y - fstHalf y' := rfl

theorem sndHalf_sub (y y' : Fin 4 → ℝ) : sndHalf (y - y') = sndHalf y - sndHalf y' := rfl

theorem pairPos_D (y : Fin 4 → ℝ) : (pairPos k₁ k₂ Qm Qp).D y =
    quad (Qm.D (fstHalf y)) (fun _ => 0) (Qp.D (sndHalf y)) (fun _ => 0) := rfl

@[simp] theorem move_blkL (y : Fin 4 → ℝ) : (pairPos k₁ k₂ Qm Qp).move x y (blkL k₁ k₂) =
    Qm.move (x (blkL k₁ k₂)) (fstHalf y) := by
  simp [PosMap.move, pairPos_D, fstHalf_sub, fstHalf_pos]

@[simp] theorem move_blkR (y : Fin 4 → ℝ) : (pairPos k₁ k₂ Qm Qp).move x y (blkR k₁ k₂) =
    Qp.move (x (blkR k₁ k₂)) (sndHalf y) := by
  simp [PosMap.move, pairPos_D, sndHalf_sub, sndHalf_pos]

@[simp] theorem move_outL (y : Fin 4 → ℝ) (i : Fin k₁) :
    (pairPos k₁ k₂ Qm Qp).move x y (outL i) = x (outL i) := by
  simp [PosMap.move, pairPos_D]

@[simp] theorem move_outR (y : Fin 4 → ℝ) (i : Fin k₂) :
    (pairPos k₁ k₂ Qm Qp).move x y (outR i) = x (outR i) := by
  simp [PosMap.move, pairPos_D]

end Slots

/-! ## The configuration kernel -/

section Conf

variable {k₁ k₂ : ℕ}

/-- The part of the integrand that does not see the planar density: the separated density at the
reflected left and translated right points, the transverse block profiles, the outer tests. -/
noncomputable def confFn (S : (Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) → ℝ)
    (τ : (Fin d → ℝ) → Fin d → ℝ) (φm φp : (Fin d → ℝ) → ℝ) (Gm : Fin k₁ → (Fin d → ℝ) → ℝ)
    (Gp : Fin k₂ → (Fin d → ℝ) → ℝ) (w : Fin d → ℝ)
    (x : Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) : ℝ :=
  S (pairMap τ w x) * (φm (x (blkL k₁ k₂)) * φp (x (blkR k₁ k₂)) *
    ((∏ i, Gm i (x (outL i))) * ∏ i, Gp i (x (outR i))))

/-- **The configuration kernel**: the two block points are read at the planar positions `y`; `m`
is any weight of total mass one in the positions of the integration variable. -/
noncomputable def sepConf (S : (Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) → ℝ)
    (τ : (Fin d → ℝ) → Fin d → ℝ) (Qm Qp : PosMap (Fin d → ℝ) (Fin 2 → ℝ))
    (m : (Fin 4 → ℝ) → ℝ) (φm φp : (Fin d → ℝ) → ℝ) (Gm : Fin k₁ → (Fin d → ℝ) → ℝ)
    (Gp : Fin k₂ → (Fin d → ℝ) → ℝ) (w : Fin d → ℝ) (y : Fin 4 → ℝ) : ℂ :=
  ∫ x, (m ((pairPos k₁ k₂ Qm Qp).pos x) : ℂ) *
    (confFn S τ φm φp Gm Gp w ((pairPos k₁ k₂ Qm Qp).move x y) : ℂ)

/-- **Stationarity of the configuration kernel** (`hdiag`): at a position `y` where the outer
tests are the base tests moved by the planar vectors `D₋ y₁`, `D₊ y₂` of the blocks and the
transverse profiles do not see the move, the value is that of the base configuration, with relative
translation `w + D₊ y₂ - τ (D₋ y₁)`. -/
theorem sepConf_diag [MomentScales d] {hd : 2 < d} {S : (Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd _ S) {τ : (Fin d → ℝ) → Fin d → ℝ}
    (hτ : ∀ z z', τ (z + z') = τ z + τ z') (Qm Qp : PosMap (Fin d → ℝ) (Fin 2 → ℝ))
    (m : (Fin 4 → ℝ) → ℝ) {φm φp : (Fin d → ℝ) → ℝ} {Gm G0m : Fin k₁ → (Fin d → ℝ) → ℝ}
    {Gp G0p : Fin k₂ → (Fin d → ℝ) → ℝ} {w : Fin d → ℝ} {y : Fin 4 → ℝ}
    (hGm : ∀ i z, Gm i z = G0m i (z - Qm.D (fstHalf y)))
    (hGp : ∀ i z, Gp i z = G0p i (z - Qp.D (sndHalf y)))
    (hφm : ∀ z, φm (Qm.move z (fstHalf y)) = φm (Qm.move z 0))
    (hφp : ∀ z, φp (Qp.move z (sndHalf y)) = φp (Qp.move z 0))
    (hsep : ∀ x, confFn (fun _ => 1) τ φm φp Gm Gp w ((pairPos k₁ k₂ Qm Qp).move x y) ≠ 0 →
      pairMap τ w ((pairPos k₁ k₂ Qm Qp).move x y) ∈ sepSet d ((1 + k₁) + (1 + k₂))) :
    sepConf S τ Qm Qp m φm φp Gm Gp w y =
      sepConf S τ Qm Qp m φm φp G0m G0p
        (w + Qp.D (sndHalf y) - τ (Qm.D (fstHalf y))) 0 := by
  set a := Qm.D (fstHalf y)
  set b := Qp.D (sndHalf y)
  set V : Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ := quad 0 (fun _ => a) 0 (fun _ => b) with hV
  unfold sepConf
  rw [← integral_add_right_eq_self _ V]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  have hVL : (x + V) (blkL k₁ k₂) = x (blkL k₁ k₂) := by simp [hV]
  have hVR : (x + V) (blkR k₁ k₂) = x (blkR k₁ k₂) := by simp [hV]
  have hpos : (pairPos k₁ k₂ Qm Qp).pos (x + V) = (pairPos k₁ k₂ Qm Qp).pos x :=
    half_ext (by rw [fstHalf_pos, fstHalf_pos, hVL]) (by rw [sndHalf_pos, sndHalf_pos, hVR])
  -- the moved configuration is the base one translated cluster by cluster
  have hmove : (pairPos k₁ k₂ Qm Qp).move (x + V) y = (pairPos k₁ k₂ Qm Qp).move x 0 +
      Fin.append (fun _ => a) (fun _ => b) := by
    have hq : (Fin.append (fun _ => a) (fun _ => b) : Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) =
        quad a (fun _ => a) b (fun _ => b) :=
      slot_ext (by rw [quad_blkL]; exact Fin.append_left _ _ _)
        (fun i => by rw [quad_outL]; exact Fin.append_left _ _ _)
        (by rw [quad_blkR]; exact Fin.append_right _ _ _)
        (fun i => by rw [quad_outR]; exact Fin.append_right _ _ _)
    rw [hq]
    refine slot_ext ?_ (fun i => ?_) ?_ (fun i => ?_)
    · rw [move_blkL, hVL, Pi.add_apply, move_blkL, quad_blkL, Qm.move_eq]; rfl
    · rw [move_outL, Pi.add_apply, Pi.add_apply, move_outL, quad_outL, hV, quad_outL]
    · rw [move_blkR, hVR, Pi.add_apply, move_blkR, quad_blkR, Qp.move_eq]; rfl
    · rw [move_outR, Pi.add_apply, Pi.add_apply, move_outR, quad_outR, hV, quad_outR]
  rw [hpos]
  congr 2
  have hrest : φm ((pairPos k₁ k₂ Qm Qp).move (x + V) y (blkL k₁ k₂)) *
      φp ((pairPos k₁ k₂ Qm Qp).move (x + V) y (blkR k₁ k₂)) *
        ((∏ i, Gm i ((pairPos k₁ k₂ Qm Qp).move (x + V) y (outL i))) *
          ∏ i, Gp i ((pairPos k₁ k₂ Qm Qp).move (x + V) y (outR i))) =
      φm ((pairPos k₁ k₂ Qm Qp).move x 0 (blkL k₁ k₂)) *
      φp ((pairPos k₁ k₂ Qm Qp).move x 0 (blkR k₁ k₂)) *
        ((∏ i, G0m i ((pairPos k₁ k₂ Qm Qp).move x 0 (outL i))) *
          ∏ i, G0p i ((pairPos k₁ k₂ Qm Qp).move x 0 (outR i))) := by
    have e1 : fstHalf (0 : Fin 4 → ℝ) = 0 := rfl
    have e2 : sndHalf (0 : Fin 4 → ℝ) = 0 := rfl
    simp only [move_blkL, move_blkR, move_outL, move_outR, hVL, hVR, hφm, hφp, hGm, hGp, e1, e2]
    congr 2
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [hV, a]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [hV, b]
  have hs := hsep (x + V)
  unfold confFn at hs ⊢
  rw [one_mul] at hs
  rw [hrest] at hs ⊢
  by_cases h0 : φm ((pairPos k₁ k₂ Qm Qp).move x 0 (blkL k₁ k₂)) *
      φp ((pairPos k₁ k₂ Qm Qp).move x 0 (blkR k₁ k₂)) *
        ((∏ i, G0m i ((pairPos k₁ k₂ Qm Qp).move x 0 (outL i))) *
          ∏ i, G0p i ((pairPos k₁ k₂ Qm Qp).move x 0 (outR i))) = 0
  · rw [h0, mul_zero, mul_zero]
  congr 1
  have hmem := hs h0
  rw [hmove, pairMap_add hτ] at hmem ⊢
  refine hS.translate (τ a) ?_
  simpa using mem_sepSet_add hmem (-τ a)

end Conf

/-- The integral of a product of two complex factors split into real and imaginary parts. -/
theorem integral_four {X : Type*} [MeasurableSpace X] {μ : Measure X} {I : Bool → Bool → X → ℂ}
    (h : ∀ s t, Integrable (I s t) μ) :
    Integrable (fun x => (I true true x + Complex.I * I true false x) +
      (Complex.I * I false true x + Complex.I * (Complex.I * I false false x))) μ ∧
    ∫ x, (I true true x + Complex.I * I true false x) +
      (Complex.I * I false true x + Complex.I * (Complex.I * I false false x)) ∂μ =
      (∫ x, I true true x ∂μ + Complex.I * ∫ x, I true false x ∂μ) +
        (Complex.I * ∫ x, I false true x ∂μ +
          Complex.I * (Complex.I * ∫ x, I false false x ∂μ)) := by
  have h1 : Integrable (fun x => I true true x + Complex.I * I true false x) μ :=
    (h _ _).add ((h _ _).const_mul _)
  have h2 : Integrable (fun x => Complex.I * I false true x +
      Complex.I * (Complex.I * I false false x)) μ :=
    ((h _ _).const_mul _).add (((h _ _).const_mul _).const_mul _)
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, integral_add (h _ _) ((h _ _).const_mul _),
    integral_add ((h _ _).const_mul _) (((h _ _).const_mul _).const_mul _)]
  simp only [integral_const_mul]

/-! ## The edge vectors in terms of tests -/

section Edge

variable {T : TestFamily d} [hd' : Fact (2 < d)] {c : ChartMirror d}
  (F : FamilyReflection T c.real)

/-- **The edge vectors in terms of tests**: `g n A = χ A (f_re + i f_im)`, where `f_re`, `f_im` are
limits of family monomials in the positive half with tests `Gb n ++ G A` (the real or imaginary
block test, then `k` outer tests), and the complex block test is
`amp (pos z) φ z e^{iπ n · pos z / 2}`. -/
structure EdgeTests [MomentScales d] (χ : ℝ × ℝ → ℝ)
    (g : ℤ × ℤ → ℝ × ℝ → halfV (T := T) (posIdx T c.real) hd'.out) (k : ℕ) where
  /-- The real (`true`) and imaginary (`false`) parts. -/
  f : Bool → ℤ × ℤ → ℝ × ℝ → halfV (T := T) (posIdx T c.real) hd'.out
  /-- The real and imaginary block tests. -/
  Gb : Bool → ℤ × ℤ → (Fin d → ℝ) → ℝ
  /-- The outer tests at offset `A`. -/
  G : ℝ × ℝ → Fin k → (Fin d → ℝ) → ℝ
  g_zero : ∀ n A, χ A = 0 → g n A = 0
  g_eq : ∀ n A, χ A ≠ 0 → g n A = (χ A : ℂ) • (f true n A + Complex.I • f false n A)
  approx : ∀ s n A, χ A ≠ 0 → PosApprox (f s n A) (Fin.append (fun _ : Fin 1 => Gb s n) (G A))
  /-- The planar position. -/
  Q : PosMap (Fin d → ℝ) (Fin 2 → ℝ)
  /-- The planar density. -/
  amp : (Fin 2 → ℝ) → ℝ
  /-- The transverse profile. -/
  φ : (Fin d → ℝ) → ℝ
  phase : ∀ n z, (Gb true n z : ℂ) + Complex.I * (Gb false n z : ℂ) =
    ((amp (Q.pos z) * φ z : ℝ) : ℂ) * offsetChar n (RealAxisPairing.toPair (Q.pos z))

variable [MomentScales d]

variable {F} {χm χp : ℝ × ℝ → ℝ}
  {gm gp : ℤ × ℤ → ℝ × ℝ → halfV (T := T) (posIdx T c.real) hd'.out} {k₁ k₂ : ℕ}

/-- The offsets of the two sides at a point of `ℝ⁴`. -/
noncomputable def offL (x' : Fin 4 → ℝ) : ℝ × ℝ := RealAxisPairing.toPair (fstHalf x')

/-- The right offset. -/
noncomputable def offR (x' : Fin 4 → ℝ) : ℝ × ℝ := RealAxisPairing.toPair (sndHalf x')

/-- The planar density of the two blocks. -/
noncomputable def pairAmp (Em : EdgeTests (T := T) (c := c) χm gm k₁)
    (Ep : EdgeTests (T := T) (c := c) χp gp k₂) (y : Fin 4 → ℝ) : ℝ :=
  Em.amp (fstHalf y) * Ep.amp (sndHalf y)

/-- The tests of the two clusters across the mirrors are uniformly separated at offset `x'`, for
all four combinations of real and imaginary block tests. -/
def ClusterSep (Em : EdgeTests (T := T) (c := c) χm gm k₁)
    (Ep : EdgeTests (T := T) (c := c) χp gp k₂) (w : Fin d → ℝ) (x' : Fin 4 → ℝ) : Prop :=
  ∀ s t n n', ∃ δ > 0, SepProdTest δ (pairTests c.real.τ
    (Fin.append (fun _ : Fin 1 => Em.Gb s n) (Em.G (offL x')))
    (Fin.append (fun _ : Fin 1 => Ep.Gb t n') (Ep.G (offR x'))) w)

/-- **The pairing kernel** `S(x', y)`: cut-offs, the scalar of the action and the configuration
kernel at the offsets `x'`, blocks at `y`. `ϑ` is a free cut-off in `y`, one where the planar
density lives. -/
noncomputable def pairKer (S : (Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) → ℝ)
    (Em : EdgeTests (T := T) (c := c) χm gm k₁) (Ep : EdgeTests (T := T) (c := c) χp gp k₂)
    (m ϑ : (Fin 4 → ℝ) → ℝ) (κ : (Fin 4 → ℝ) → ℂ) (w : (Fin 4 → ℝ) → Fin d → ℝ)
    (x' y : Fin 4 → ℝ) : ℂ :=
  ((χm (offL x') * χp (offR x') * ϑ y : ℝ) : ℂ) * κ x' *
    sepConf S c.real.τ Em.Q Ep.Q m Em.φ Ep.φ (Em.G (offL x')) (Ep.G (offR x')) (w x') y

/-- **The pairing representation** (`hrep`): for an operator acting on moments as the translation
by `w x'` with scalar `κ x'`, the pairing of the two edge vectors at block indices `a, b` is the
Fourier integral of the pairing kernel against the planar density of the blocks. -/
theorem pairing_eq_integral_pairKer {S : (Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd'.out _ S) (Em : EdgeTests (T := T) (c := c) χm gm k₁)
    (Ep : EdgeTests (T := T) (c := c) χp gp k₂) {m ϑ : (Fin 4 → ℝ) → ℝ} (hm : Integrable m)
    (hm1 : ∫ p, m p = 1) (hϑ : ∀ y, pairAmp Em Ep y ≠ 0 → ϑ y = 1) {κ : (Fin 4 → ℝ) → ℂ}
    {w : (Fin 4 → ℝ) → Fin d → ℝ} {x' : Fin 4 → ℝ} {W : lawRS F →L[ℂ] lawRS F}
    (hW : χm (offL x') ≠ 0 → χp (offR x') ≠ 0 → MomentAct F W (κ x') (w x'))
    (hsep : χm (offL x') ≠ 0 → χp (offR x') ≠ 0 → ClusterSep Em Ep (w x') x') (a b : Fin 2 → ℤ) :
    lawPairRS F (halfCls F (gm (BlockInputs.toPair a) (offL x')))
        (W (halfCls F (gp (BlockInputs.toPair b) (offR x')))) =
      ∫ y, ((pairAmp Em Ep y : ℂ) * torusChar (-(Fin.append a b)) y) •
        pairKer S Em Ep m ϑ κ w x' y := by
  by_cases hA : χm (offL x') = 0
  · have hz : ∀ y, pairKer S Em Ep m ϑ κ w x' y = 0 := fun y => by simp [pairKer, hA]
    simp only [Em.g_zero _ _ hA, hz, map_zero, smul_zero, integral_zero]; rfl
  by_cases hB : χp (offR x') = 0
  · have hz : ∀ y, pairKer S Em Ep m ϑ κ w x' y = 0 := fun y => by simp [pairKer, hB]
    simp only [Ep.g_zero _ _ hB, hz, map_zero, smul_zero, integral_zero]
  specialize hW hA hB
  specialize hsep hA hB
  set n := BlockInputs.toPair a
  set n' := BlockInputs.toPair b
  set A := offL x'
  set B := offR x'
  -- one of the four pairings
  set I : Bool → Bool → (Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) → ℂ := fun s t x =>
    ((S (pairMap c.real.τ (w x') x) *
      (Em.Gb s n (x (blkL k₁ k₂)) * Ep.Gb t n' (x (blkR k₁ k₂)) *
        ((∏ i, Em.G A i (x (outL i))) * ∏ i, Ep.G B i (x (outR i)))) : ℝ) : ℂ) with hI
  have hone : ∀ s t, Integrable (I s t) ∧
      lawPairRS F (halfCls F (Em.f s n A)) (W (halfCls F (Ep.f t n' B))) =
        κ x' * ∫ x, I s t x := by
    intro s t
    obtain ⟨δ, hδ, hsp⟩ := hsep s t n n'
    obtain ⟨h1, h2⟩ := hW.pairing_eq_integral (Em.approx s n A hA) (Ep.approx t n' B hB) hS hδ hsp
    have hp := fun x => prod_quad (Em.Gb s n) (Em.G A) (Ep.Gb t n') (Ep.G B) x
    simp only [quad] at hp
    simp only [hp] at h1 h2
    exact ⟨h1.ofReal, by rw [h2, integral_complex_ofReal]⟩
  -- the complex integrand
  set Φ : (Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) → ℂ := fun x =>
    (pairAmp Em Ep ((pairPos k₁ k₂ Em.Q Ep.Q).pos x) : ℂ) *
      torusChar (-(Fin.append a b)) ((pairPos k₁ k₂ Em.Q Ep.Q).pos x) *
      (confFn S c.real.τ Em.φ Ep.φ (Em.G A) (Ep.G B) (w x') x : ℂ) with hΦ
  have hΦI : Φ = fun x => (I true true x + Complex.I * I true false x) +
      (Complex.I * I false true x + Complex.I * (Complex.I * I false false x)) := by
    funext x
    have e1 := Em.phase n (x (blkL k₁ k₂))
    have e2 := Ep.phase n' (x (blkR k₁ k₂))
    have e3 : (I true true x + Complex.I * I true false x) +
        (Complex.I * I false true x + Complex.I * (Complex.I * I false false x)) =
        (S (pairMap c.real.τ (w x') x) : ℂ) *
          ((((Em.Gb true n (x (blkL k₁ k₂)) : ℂ) + Complex.I * (Em.Gb false n (x (blkL k₁ k₂)) : ℂ))
            * ((Ep.Gb true n' (x (blkR k₁ k₂)) : ℂ) +
              Complex.I * (Ep.Gb false n' (x (blkR k₁ k₂)) : ℂ))) *
          (((∏ i, Em.G A i (x (outL i))) * ∏ i, Ep.G B i (x (outR i)) : ℝ) : ℂ)) := by
      simp only [hI]; push_cast; ring
    rw [e3, e1, e2]
    simp only [hΦ, pairAmp, confFn, torusChar_neg_append, fstHalf_pos, sndHalf_pos]
    push_cast; ring
  have hIi : ∀ s t, Integrable (I s t) := fun s t => (hone s t).1
  obtain ⟨h41, h42⟩ := integral_four hIi
  have hΦi : Integrable Φ := by rw [hΦI]; exact h41
  have hΦint : ∫ x, Φ x = (∫ x, I true true x) + Complex.I * (∫ x, I true false x) +
      (Complex.I * (∫ x, I false true x) + Complex.I * (Complex.I * ∫ x, I false false x)) := by
    rw [hΦI]; exact h42
  -- the left side
  have hL : lawPairRS F (halfCls F (gm n A)) (W (halfCls F (gp n' B))) =
      ((χm A * χp B : ℝ) : ℂ) * (κ x' * ∫ x, Φ x) := by
    rw [Em.g_eq n A hA, Ep.g_eq n' B hB, hΦint]
    simp only [map_smul, map_add, add_apply, smul_apply,
      smul_eq_mul, (hone _ _).2]
    push_cast; ring
  rw [hL, (pairPos k₁ k₂ Em.Q Ep.Q).integral_eq_integral_move hΦi hm hm1, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  have hin : ∫ x, (m ((pairPos k₁ k₂ Em.Q Ep.Q).pos x) : ℂ) *
      Φ ((pairPos k₁ k₂ Em.Q Ep.Q).move x y) =
      ((pairAmp Em Ep y : ℂ) * torusChar (-(Fin.append a b)) y) *
        sepConf S c.real.τ Em.Q Ep.Q m Em.φ Ep.φ (Em.G A) (Ep.G B) (w x') y := by
    rw [sepConf, ← integral_const_mul]
    congr 1; funext x
    simp only [hΦ, PosMap.pos_move]; ring
  rw [hin, smul_eq_mul, pairKer]
  by_cases hy : pairAmp Em Ep y = 0
  · simp [hy]
  rw [hϑ y hy]
  push_cast; ring

/-- **Stationarity of the pairing kernel** (`hdiag`): on the diagonal, where the planar density
lives, `S(y, y)` is `K u` times the base configuration kernel at relative translation `w₀ u`, for
`u = u y`, as soon as the scalar factors and the relative translations of the two clusters depend on
`y` through `u y` only. -/
theorem pairKer_diag {S : (Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd'.out _ S) (Em : EdgeTests (T := T) (c := c) χm gm k₁)
    (Ep : EdgeTests (T := T) (c := c) χp gp k₂) {m ϑ : (Fin 4 → ℝ) → ℝ}
    (hϑ : ∀ y, pairAmp Em Ep y ≠ 0 → ϑ y = 1) {κ : (Fin 4 → ℝ) → ℂ}
    {w : (Fin 4 → ℝ) → Fin d → ℝ} {G0m : Fin k₁ → (Fin d → ℝ) → ℝ}
    {G0p : Fin k₂ → (Fin d → ℝ) → ℝ} {y : Fin 4 → ℝ} (hy : pairAmp Em Ep y ≠ 0)
    (hsep : ClusterSep Em Ep (w y) y)
    (hGm : ∀ i z, Em.G (offL y) i z = G0m i (z - Em.Q.D (fstHalf y)))
    (hGp : ∀ i z, Ep.G (offR y) i z = G0p i (z - Ep.Q.D (sndHalf y)))
    (hφm : ∀ z, Em.φ (Em.Q.move z (fstHalf y)) = Em.φ (Em.Q.move z 0))
    (hφp : ∀ z, Ep.φ (Ep.Q.move z (sndHalf y)) = Ep.φ (Ep.Q.move z 0))
    {u : ℝ} {K : ℝ → ℂ} {w₀ : ℝ → Fin d → ℝ}
    (hK : ((χm (offL y) * χp (offR y) : ℝ) : ℂ) * κ y = K u)
    (hw : w y + Ep.Q.D (sndHalf y) - c.real.τ (Em.Q.D (fstHalf y)) = w₀ u) :
    pairKer S Em Ep m ϑ κ w y y =
      K u * sepConf S c.real.τ Em.Q Ep.Q m Em.φ Ep.φ G0m G0p (w₀ u) 0 := by
  rw [pairKer, hϑ y hy, mul_one, hK, ← hw]
  congr 1
  refine sepConf_diag hS (tau_add c) Em.Q Ep.Q m hGm hGp hφm hφp fun x hx => ?_
  set X := (pairPos k₁ k₂ Em.Q Ep.Q).move x y with hX
  rw [confFn, one_mul] at hx
  obtain ⟨hφ, hG⟩ := mul_ne_zero_iff.1 hx
  obtain ⟨hφ1, hφ2⟩ := mul_ne_zero_iff.1 hφ
  obtain ⟨ha1, ha2⟩ := mul_ne_zero_iff.1 hy
  -- one of the real, imaginary block tests is nonzero on each side
  have hpick : ∀ {χ : ℝ × ℝ → ℝ}
      {g : ℤ × ℤ → ℝ × ℝ → halfV (T := T) (posIdx T c.real) hd'.out} {k : ℕ}
      (E : EdgeTests (T := T) (c := c) χ g k) (z : Fin d → ℝ), E.amp (E.Q.pos z) ≠ 0 →
      E.φ z ≠ 0 → ∃ s, E.Gb s 0 z ≠ 0 := by
    intro χ g k E z h1 h2
    by_contra hcon
    push Not at hcon
    have h := E.phase 0 z
    rw [hcon, hcon, Complex.ofReal_zero, mul_zero, add_zero] at h
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero h1 h2)) ?_ h.symm
    rw [← norm_ne_zero_iff, norm_offsetChar]; exact one_ne_zero
  obtain ⟨s, hs⟩ := hpick Em (X (blkL k₁ k₂))
    (by rw [hX, move_blkL, PosMap.pos_move]; exact ha1) hφ1
  obtain ⟨t, ht⟩ := hpick Ep (X (blkR k₁ k₂))
    (by rw [hX, move_blkR, PosMap.pos_move]; exact ha2) hφ2
  obtain ⟨δ, hδ, hsp⟩ := hsep s t 0 0
  have hprod : ∏ i, pairTests c.real.τ
      (Fin.append (fun _ : Fin 1 => Em.Gb s 0) (Em.G (offL y)))
      (Fin.append (fun _ : Fin 1 => Ep.Gb t 0) (Ep.G (offR y))) (w y) i
        (pairMap c.real.τ (w y) X i) ≠ 0 := by
    simp only [pairTests_pairMap c.tau_tau]
    have := prod_quad (Em.Gb s 0) (Em.G (offL y)) (Ep.Gb t 0) (Ep.G (offR y)) X
    simp only [quad] at this
    rw [this]
    exact mul_ne_zero (mul_ne_zero hs ht) hG
  rw [Finset.prod_ne_zero_iff] at hprod
  intro i j hij h
  have := hsp.2 i j hij _ _ (hprod i (Finset.mem_univ i)) (hprod j (Finset.mem_univ j))
  rw [h, dist_self] at this
  linarith

end Edge

end StatMech.Ising.Scaling.Law.TwoSep
