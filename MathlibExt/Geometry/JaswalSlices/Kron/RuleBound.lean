/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.JaswalSlices.Kron.BndSum
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RuleGeneric

/-!
# Bounds of the level-two kernel polynomials `𝓐₂K`

Jaswal writes `𝓐₂K` (`ruleA2_kG`) over any commutative `ℚ`-algebra. Each of his functions has a
twin here on bounds (`ruleMonoB`, ..., `ruleA2_3B`), written with the same formula, a difference
becoming a sum of bounds. Over a polynomial ring the twin bounds the original:
`good_ruleA2_kG` says that if the entries of the Gram matrix satisfy bounds, then `ruleA2_kG`
satisfies the bounds computed by `ruleA2_kB`. The twins are computable.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.JaswalSlices.Kron

open MvPolynomial D4Packing.Capture.Files D4Packing.SlicePolynomials D4Packing.SliceKernel

/-! ### The twins on bounds -/

/-- `ruleMonoG` on bounds. -/
def ruleMonoB (l1 l2 k1 k2 : ℕ) (σ ν : Fin 4 → Bnd) (m : Mono) : Bnd :=
  ((((((((Bnd.ofRat m.1).mul ((σ 0).pow m.2.1)).mul ((σ 1).pow m.2.2.1)).mul
    ((σ 2).pow m.2.2.2.1)).mul ((σ 3).pow m.2.2.2.2)).mul
    ((ν 0).pow ((l1 - k1 - m.2.1 - m.2.2.2.1) / 2))).mul
    ((ν 1).pow ((l2 + k1 - m.2.2.1 - m.2.2.2.2) / 2))).mul
    ((ν 2).pow ((l1 - k2 - m.2.1 - m.2.2.1) / 2))).mul
    ((ν 3).pow ((l2 + k2 - m.2.2.2.1 - m.2.2.2.2) / 2))

/-- `pFileG` on bounds. -/
def pFileB (l1 l2 k1 k2 : ℕ) (σ ν : Fin 4 → Bnd) : Bnd :=
  ((zonalOf l1 l2 k1 k2).map (ruleMonoB l1 l2 k1 k2 σ ν)).sum

/-- `sigUG` on bounds. -/
def sigUB (u : Fin 6 → Bnd) : Fin 4 → Bnd :=
  ![u 2 + u 3 + u 4 + u 5, u 2 + u 3 + u 4 + u 5, u 2 + u 3 + u 4 + u 5, u 2 + u 3 + u 4 + u 5]

/-- `piUG` on bounds. -/
def piUB (u : Fin 6 → Bnd) : Fin 4 → Bnd :=
  ![(Bnd.nat 2).mul (Bnd.nat 1 + u 0), (Bnd.nat 2).mul (Bnd.nat 1 + u 0),
    (Bnd.nat 2).mul (Bnd.nat 1 + u 1), (Bnd.nat 2).mul (Bnd.nat 1 + u 1)]

/-- `swapUG` on bounds. -/
def swapUB (u : Fin 6 → Bnd) : Fin 6 → Bnd := ![u 1, u 0, u 2, u 4, u 3, u 5]

/-- `zRuleG` on bounds. -/
def zRuleB (l1 l2 w1 w2 : ℕ) (u : Fin 6 → Bnd) : Bnd :=
  if w2 ≤ w1 then pFileB l1 l2 w1 w2 (sigUB u) (piUB u)
  else pFileB l1 l2 w2 w1 (sigUB (swapUB u)) (piUB (swapUB u))

/-- `uRuleG` on bounds. -/
def uRuleB {k : ℕ} (g : Fin k → Fin k → Bnd) : LS k → LS k → Fin 6 → Bnd
  | .empty, .empty => ![Bnd.nat 1, Bnd.nat 1, Bnd.nat 1, Bnd.nat 1, Bnd.nat 1, Bnd.nat 1]
  | .empty, .single i => ![Bnd.nat 1, g i i, Bnd.nat 1, Bnd.nat 1, Bnd.nat 1, Bnd.nat 1]
  | .empty, .pair i j => ![Bnd.nat 1, g i j, Bnd.nat 1, Bnd.nat 1, Bnd.nat 1, Bnd.nat 1]
  | .single i, .empty => ![g i i, Bnd.nat 1, Bnd.nat 1, Bnd.nat 1, Bnd.nat 1, Bnd.nat 1]
  | .pair i j, .empty => ![g i j, Bnd.nat 1, Bnd.nat 1, Bnd.nat 1, Bnd.nat 1, Bnd.nat 1]
  | .single i, .single i' => ![g i i, g i' i', g i i', g i i', g i i', g i i']
  | .single i, .pair i' j' => ![g i i, g i' j', g i i', g i j', g i i', g i j']
  | .pair i j, .single i' => ![g i j, g i' i', g i i', g i i', g j i', g j i']
  | .pair i j, .pair i' j' => ![g i j, g i' j', g i i', g i j', g j i', g j j']

/-- `ruleEntryG` on bounds. -/
def ruleEntryB {k : ℕ} (g : Fin k → Fin k → Bnd) (l1 l2 : ℕ) (t t' : Tup) (J1 J2 : LS k) :
    Bnd :=
  if t.i = J1.card ∧ t'.i = J2.card then
    (((uRuleB g J1 J2 0).pow t.j).mul ((uRuleB g J1 J2 1).pow t'.j)).mul
      (zRuleB l1 l2 t.k t'.k (uRuleB g J1 J2))
  else 0

/-- `ruleKG` on bounds. As in `ruleKG`, the sum over the trivial block is outside the sum over
`lamS`: a big operator ends at `+`. -/
def ruleKB (D : QBlocks) {k : ℕ} (g : Fin k → Fin k → Bnd) (J1 J2 : LS k) : Bnd :=
  ∑ l ∈ lamS, ∑ r, ∑ c,
    (Bnd.ofRat (D.blk l r c)).mul (ruleEntryB g l.1 l.2 (tupL l r) (tupL l c) J1 J2)
    + ∑ t, ∑ t', (Bnd.ofRat (replBlockQ 24 D.Dh D.b t t')).mul (ruleEntryB g 0 0 (tup0 t)
        (tup0 t') J1 J2)

/-- `ruleA2_1G` on bounds. -/
def ruleA2_1B (D : QBlocks) (g : Fin 1 → Fin 1 → Bnd) : Bnd :=
  (Bnd.nat 2).mul (ruleKB D g .empty (.single 0)) + ruleKB D g (.single 0) (.single 0)

/-- `ruleA2_2G` on bounds. -/
def ruleA2_2B (D : QBlocks) (g : Fin 2 → Fin 2 → Bnd) : Bnd :=
  (Bnd.nat 2).mul (ruleKB D g .empty (.pair 0 1)) +
    (Bnd.nat 2).mul (ruleKB D g (.single 0) (.single 1))
    + (Bnd.nat 2).mul (ruleKB D g (.single 0) (.pair 0 1)) +
    (Bnd.nat 2).mul (ruleKB D g (.single 1) (.pair 0 1))
    + ruleKB D g (.pair 0 1) (.pair 0 1)

/-- `ruleA2_3G` on bounds. -/
def ruleA2_3B (D : QBlocks) (g : Fin 3 → Fin 3 → Bnd) : Bnd :=
  (Bnd.nat 2).mul (ruleKB D g (.single 0) (.pair 1 2)) +
    (Bnd.nat 2).mul (ruleKB D g (.single 1) (.pair 0 2))
    + (Bnd.nat 2).mul (ruleKB D g (.single 2) (.pair 0 1)) +
    (Bnd.nat 2).mul (ruleKB D g (.pair 0 1) (.pair 0 2))
    + (Bnd.nat 2).mul (ruleKB D g (.pair 0 1) (.pair 1 2)) +
    (Bnd.nat 2).mul (ruleKB D g (.pair 0 2) (.pair 1 2))

/-- `gram1G` on bounds. -/
def gram1B : Fin 1 → Fin 1 → Bnd := fun _ _ => Bnd.nat 1
/-- `gram2G` on bounds. -/
def gram2B (x : Bnd) : Fin 2 → Fin 2 → Bnd := ![![Bnd.nat 1, x], ![x, Bnd.nat 1]]
/-- `gram3G` on bounds. -/
def gram3B (x1 x2 x3 : Bnd) : Fin 3 → Fin 3 → Bnd :=
  ![![Bnd.nat 1, x1, x2], ![x1, Bnd.nat 1, x3], ![x2, x3, Bnd.nat 1]]

/-! ### The twins bound the originals -/

variable {σ : Type}

local notation "P" => MvPolynomial σ ℚ

lemma good_ruleMonoG (l1 l2 k1 k2 : ℕ) {σb νb : Fin 4 → Bnd} {σp νp : Fin 4 → P}
    (hσ : ∀ i, Good (σb i) (σp i)) (hν : ∀ i, Good (νb i) (νp i)) (m : Mono) :
    Good (ruleMonoB l1 l2 k1 k2 σb νb m) (ruleMonoG l1 l2 k1 k2 σp νp m) :=
  ((((((((Good.algebraMap m.1).mul ((hσ 0).pow _)).mul ((hσ 1).pow _)).mul
    ((hσ 2).pow _)).mul ((hσ 3).pow _)).mul ((hν 0).pow _)).mul ((hν 1).pow _)).mul
    ((hν 2).pow _)).mul ((hν 3).pow _)

lemma good_pFileG (l1 l2 k1 k2 : ℕ) {σb νb : Fin 4 → Bnd} {σp νp : Fin 4 → P}
    (hσ : ∀ i, Good (σb i) (σp i)) (hν : ∀ i, Good (νb i) (νp i)) :
    Good (pFileB l1 l2 k1 k2 σb νb) (pFileG l1 l2 k1 k2 σp νp) :=
  Good.listMap _ _ _ fun m _ => good_ruleMonoG l1 l2 k1 k2 hσ hν m

lemma good_sigUG {ub : Fin 6 → Bnd} {u : Fin 6 → P} (hu : ∀ i, Good (ub i) (u i)) :
    ∀ i, Good (sigUB ub i) (sigUG u i) := by
  intro i; fin_cases i
  · exact (((hu 2).add (hu 3)).add (hu 4)).add (hu 5)
  · exact (((hu 2).add (hu 3)).sub (hu 4)).sub (hu 5)
  · exact (((hu 2).sub (hu 3)).add (hu 4)).sub (hu 5)
  · exact (((hu 2).sub (hu 3)).sub (hu 4)).add (hu 5)

lemma good_piUG {ub : Fin 6 → Bnd} {u : Fin 6 → P} (hu : ∀ i, Good (ub i) (u i)) :
    ∀ i, Good (piUB ub i) (piUG u i) := by
  intro i; fin_cases i
  · exact (Good.ofNat 2).mul (Good.one.add (hu 0))
  · exact (Good.ofNat 2).mul (Good.one.sub (hu 0))
  · exact (Good.ofNat 2).mul (Good.one.add (hu 1))
  · exact (Good.ofNat 2).mul (Good.one.sub (hu 1))

lemma good_swapUG {ub : Fin 6 → Bnd} {u : Fin 6 → P} (hu : ∀ i, Good (ub i) (u i)) :
    ∀ i, Good (swapUB ub i) (swapUG u i) := by
  intro i; fin_cases i
  exacts [hu 1, hu 0, hu 2, hu 4, hu 3, hu 5]

lemma good_zRuleG (l1 l2 w1 w2 : ℕ) {ub : Fin 6 → Bnd} {u : Fin 6 → P}
    (hu : ∀ i, Good (ub i) (u i)) : Good (zRuleB l1 l2 w1 w2 ub) (zRuleG l1 l2 w1 w2 u) := by
  unfold zRuleB zRuleG
  split_ifs
  · exact good_pFileG _ _ _ _ (good_sigUG hu) (good_piUG hu)
  · exact good_pFileG _ _ _ _ (good_sigUG (good_swapUG hu)) (good_piUG (good_swapUG hu))

lemma good_vec6 {b0 b1 b2 b3 b4 b5 : Bnd} {x0 x1 x2 x3 x4 x5 : P} (h0 : Good b0 x0)
    (h1 : Good b1 x1) (h2 : Good b2 x2) (h3 : Good b3 x3) (h4 : Good b4 x4) (h5 : Good b5 x5) :
    ∀ i, Good (![b0, b1, b2, b3, b4, b5] i) (![x0, x1, x2, x3, x4, x5] i) := by
  intro i; fin_cases i
  exacts [h0, h1, h2, h3, h4, h5]

lemma good_uRuleG {k : ℕ} {gb : Fin k → Fin k → Bnd} {g : Fin k → Fin k → P}
    (hg : ∀ i j, Good (gb i j) (g i j)) (J1 J2 : LS k) :
    ∀ i, Good (uRuleB gb J1 J2 i) (uRuleG g J1 J2 i) := by
  cases J1 <;> cases J2 <;> refine good_vec6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first | exact Good.one | exact hg _ _

lemma good_ruleEntryG {k : ℕ} {gb : Fin k → Fin k → Bnd} {g : Fin k → Fin k → P}
    (hg : ∀ i j, Good (gb i j) (g i j)) (l1 l2 : ℕ) (t t' : Tup) (J1 J2 : LS k) :
    Good (ruleEntryB gb l1 l2 t t' J1 J2) (ruleEntryG g l1 l2 t t' J1 J2) := by
  unfold ruleEntryB ruleEntryG
  split_ifs
  · exact (((good_uRuleG hg J1 J2 0).pow _).mul ((good_uRuleG hg J1 J2 1).pow _)).mul
      (good_zRuleG _ _ _ _ (good_uRuleG hg J1 J2))
  · exact Good.zero

lemma good_ruleKG (D : QBlocks) {k : ℕ} {gb : Fin k → Fin k → Bnd} {g : Fin k → Fin k → P}
    (hg : ∀ i j, Good (gb i j) (g i j)) (J1 J2 : LS k) :
    Good (ruleKB D gb J1 J2) (ruleKG D g J1 J2) := by
  unfold ruleKB ruleKG
  generalize lamS = s
  refine Good.add ?_ ?_
  · norm_sum; refine Good.sum s _ _ fun l _ => ?_
    norm_sum; refine Good.sum _ _ _ fun r _ => ?_
    norm_sum; refine Good.sum _ _ _ fun c _ => ?_
    exact (Good.algebraMap _).mul (good_ruleEntryG hg _ _ _ _ _ _)
  · norm_sum; refine Good.sum _ _ _ fun t _ => ?_
    norm_sum; refine Good.sum _ _ _ fun t' _ => ?_
    exact (Good.algebraMap _).mul (good_ruleEntryG hg _ _ _ _ _ _)

lemma good_ruleA2_1G (D : QBlocks) {gb : Fin 1 → Fin 1 → Bnd} {g : Fin 1 → Fin 1 → P}
    (hg : ∀ i j, Good (gb i j) (g i j)) : Good (ruleA2_1B D gb) (ruleA2_1G D g) :=
  ((Good.ofNat 2).mul (good_ruleKG D hg _ _)).add (good_ruleKG D hg _ _)

lemma good_ruleA2_2G (D : QBlocks) {gb : Fin 2 → Fin 2 → Bnd} {g : Fin 2 → Fin 2 → P}
    (hg : ∀ i j, Good (gb i j) (g i j)) : Good (ruleA2_2B D gb) (ruleA2_2G D g) :=
  (((((Good.ofNat 2).mul (good_ruleKG D hg _ _)).add
    ((Good.ofNat 2).mul (good_ruleKG D hg _ _))).add
    ((Good.ofNat 2).mul (good_ruleKG D hg _ _))).add
    ((Good.ofNat 2).mul (good_ruleKG D hg _ _))).add (good_ruleKG D hg _ _)

lemma good_ruleA2_3G (D : QBlocks) {gb : Fin 3 → Fin 3 → Bnd} {g : Fin 3 → Fin 3 → P}
    (hg : ∀ i j, Good (gb i j) (g i j)) : Good (ruleA2_3B D gb) (ruleA2_3G D g) :=
  (((((((Good.ofNat 2).mul (good_ruleKG D hg _ _)).add
    ((Good.ofNat 2).mul (good_ruleKG D hg _ _))).add
    ((Good.ofNat 2).mul (good_ruleKG D hg _ _))).add
    ((Good.ofNat 2).mul (good_ruleKG D hg _ _))).add
    ((Good.ofNat 2).mul (good_ruleKG D hg _ _))).add
    ((Good.ofNat 2).mul (good_ruleKG D hg _ _)))

lemma good_gram1G : ∀ i j, Good (gram1B i j) ((gram1G : Fin 1 → Fin 1 → P) i j) :=
  fun _ _ => Good.one

lemma good_gram2G {xb : Bnd} {x : P} (hx : Good xb x) :
    ∀ i j, Good (gram2B xb i j) (gram2G x i j) := by
  intro i j; fin_cases i <;> fin_cases j <;> first | exact Good.one | exact hx

lemma good_gram3G {b1 b2 b3 : Bnd} {x1 x2 x3 : P} (h1 : Good b1 x1) (h2 : Good b2 x2)
    (h3 : Good b3 x3) : ∀ i j, Good (gram3B b1 b2 b3 i j) (gram3G x1 x2 x3 i j) := by
  intro i j; fin_cases i <;> fin_cases j <;> first | exact Good.one | exact h1 | exact h2 | exact h3

end MathlibExt.Geometry.JaswalSlices.Kron
