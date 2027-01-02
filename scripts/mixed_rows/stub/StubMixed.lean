module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedRow
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedRowB
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedA25.Data
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedA26.Data
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedA27.Data
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedB28.Data
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedB29.Data
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedB30.Data
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedB31.Data
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedB32.Data

@[expose] public section

set_option autoImplicit false

namespace D4Packing.Reduction.MixedA25

open PackedBernstein D4Packing.Reduction D4Packing.PackingBounds

/-- The type of this row's kernel-checked `tests` theorem, cut verbatim from its Row.lean. -/
def TestsP : Prop :=
    MixedTests (radialOfInt q mats) (tripleOfInt q d ((Rn : ℝ) / Rd) U)
      (fun a => (hPoly hs q En Ed).eval a) (Sfun q P ((Rn : ℝ) / Rd))
      (Ffun q (fq.getD 0 0) (fq.getD 1 0)) (Ffun q (fq.getD 2 0) (fq.getD 3 0)) (fun _ => 1)
      (tauf ((Rn : ℝ) / Rd)) (xif ((Rn : ℝ) / Rd)) ((Rn : ℝ) / Rd) (25 : ℕ) (25 : ℕ)
      (Lf (25 : ℕ) ((Rn : ℝ) / Rd)) 0 (((beta.getD 0 0 : ℤ) : ℝ) / q)
      (((beta.getD 0 0 : ℤ) : ℝ) / q)

theorem c_bound :
    (radialOfInt q mats).c + ((25 : ℕ) : ℝ) * (((beta.getD 0 0 : ℤ) : ℝ) / q) < 24 := by
  simp only [radialOfInt]
  norm_num [mats, q, beta]

end D4Packing.Reduction.MixedA25

namespace D4Packing.Reduction.MixedA26

open PackedBernstein D4Packing.Reduction D4Packing.PackingBounds

/-- The type of this row's kernel-checked `tests` theorem, cut verbatim from its Row.lean. -/
def TestsP : Prop :=
    MixedTests (radialOfInt q mats) (tripleOfInt q d ((Rn : ℝ) / Rd) U)
      (fun a => (hPoly hs q En Ed).eval a) (Sfun q P ((Rn : ℝ) / Rd))
      (Ffun q (fq.getD 0 0) (fq.getD 1 0)) (Ffun q (fq.getD 2 0) (fq.getD 3 0)) (fun _ => 1)
      (tauf ((Rn : ℝ) / Rd)) (xif ((Rn : ℝ) / Rd)) ((Rn : ℝ) / Rd) (26 : ℕ) (26 : ℕ)
      (Lf (26 : ℕ) ((Rn : ℝ) / Rd)) 0 (((beta.getD 0 0 : ℤ) : ℝ) / q)
      (((beta.getD 0 0 : ℤ) : ℝ) / q)

theorem c_bound :
    (radialOfInt q mats).c + ((26 : ℕ) : ℝ) * (((beta.getD 0 0 : ℤ) : ℝ) / q) < 24 := by
  simp only [radialOfInt]
  norm_num [mats, q, beta]

end D4Packing.Reduction.MixedA26

namespace D4Packing.Reduction.MixedA27

open PackedBernstein D4Packing.Reduction D4Packing.PackingBounds

/-- The type of this row's kernel-checked `tests` theorem, cut verbatim from its Row.lean. -/
def TestsP : Prop :=
    MixedTests (radialOfInt q mats) (tripleOfInt q d ((Rn : ℝ) / Rd) U)
      (fun a => (hPoly hs q En Ed).eval a) (Sfun q P ((Rn : ℝ) / Rd))
      (Ffun q (fq.getD 0 0) (fq.getD 1 0)) (Ffun q (fq.getD 2 0) (fq.getD 3 0)) (fun _ => 1)
      (tauf ((Rn : ℝ) / Rd)) (xif ((Rn : ℝ) / Rd)) ((Rn : ℝ) / Rd) (27 : ℕ) (27 : ℕ)
      (Lf (27 : ℕ) ((Rn : ℝ) / Rd)) 0 (((beta.getD 0 0 : ℤ) : ℝ) / q)
      (((beta.getD 0 0 : ℤ) : ℝ) / q)

theorem c_bound :
    (radialOfInt q mats).c + ((27 : ℕ) : ℝ) * (((beta.getD 0 0 : ℤ) : ℝ) / q) < 24 := by
  simp only [radialOfInt]
  norm_num [mats, q, beta]

end D4Packing.Reduction.MixedA27

namespace D4Packing.Reduction.MixedB28

open PackedBernstein D4Packing.Reduction D4Packing.PackingBounds

/-- The type of this row's kernel-checked `tests` theorem, cut verbatim from its Row.lean. -/
def TestsP : Prop :=
    MixedTests (radialOfInt q mats) (tripleOfInt q d ((Rn : ℝ) / Rd) U)
      (fun a => (hPoly hs q En Ed).eval a) (Sfun q P ((Rn : ℝ) / Rd))
      (Ffun q (fq.getD 0 0) (fq.getD 1 0)) (Ffun q (fq.getD 2 0) (fq.getD 3 0)) g
      (tauf ((Rn : ℝ) / Rd)) (xif ((Rn : ℝ) / Rd)) ((Rn : ℝ) / Rd) (28 : ℕ) 24
      (Lf (28 : ℕ) ((Rn : ℝ) / Rd)) (1 / 10 ^ 6) (((beta.getD 0 0 : ℤ) : ℝ) / q)
      (((beta.getD 1 0 : ℤ) : ℝ) / q)

theorem c_bound :
    (radialOfInt q mats).c + ((19 : ℕ) : ℝ) * (((beta.getD 0 0 : ℤ) : ℝ) / q) +
        (((28 : ℕ) : ℝ) - ((19 : ℕ) : ℝ)) * (((beta.getD 1 0 : ℤ) : ℝ) / q) +
        1 / 10 ^ 6 * (((28 : ℕ) : ℝ) * (((28 : ℕ) : ℝ) - 1)) < 24 := by
  simp only [radialOfInt]
  norm_num [mats, q, beta]

theorem beta_le : (((beta.getD 1 0 : ℤ) : ℝ) / q) ≤ (((beta.getD 0 0 : ℤ) : ℝ) / q) := by
  norm_num [beta, q]

end D4Packing.Reduction.MixedB28

namespace D4Packing.Reduction.MixedB29

open PackedBernstein D4Packing.Reduction D4Packing.PackingBounds

/-- The type of this row's kernel-checked `tests` theorem, cut verbatim from its Row.lean. -/
def TestsP : Prop :=
    MixedTests (radialOfInt q mats) (tripleOfInt q d ((Rn : ℝ) / Rd) U)
      (fun a => (hPoly hs q En Ed).eval a) (Sfun q P ((Rn : ℝ) / Rd))
      (Ffun q (fq.getD 0 0) (fq.getD 1 0)) (Ffun q (fq.getD 2 0) (fq.getD 3 0)) g
      (tauf ((Rn : ℝ) / Rd)) (xif ((Rn : ℝ) / Rd)) ((Rn : ℝ) / Rd) (29 : ℕ) 24
      (Lf (29 : ℕ) ((Rn : ℝ) / Rd)) (1 / 10 ^ 6) (((beta.getD 0 0 : ℤ) : ℝ) / q)
      (((beta.getD 1 0 : ℤ) : ℝ) / q)

theorem c_bound :
    (radialOfInt q mats).c + ((19 : ℕ) : ℝ) * (((beta.getD 0 0 : ℤ) : ℝ) / q) +
        (((29 : ℕ) : ℝ) - ((19 : ℕ) : ℝ)) * (((beta.getD 1 0 : ℤ) : ℝ) / q) +
        1 / 10 ^ 6 * (((29 : ℕ) : ℝ) * (((29 : ℕ) : ℝ) - 1)) < 24 := by
  simp only [radialOfInt]
  norm_num [mats, q, beta]

theorem beta_le : (((beta.getD 1 0 : ℤ) : ℝ) / q) ≤ (((beta.getD 0 0 : ℤ) : ℝ) / q) := by
  norm_num [beta, q]

end D4Packing.Reduction.MixedB29

namespace D4Packing.Reduction.MixedB30

open PackedBernstein D4Packing.Reduction D4Packing.PackingBounds

/-- The type of this row's kernel-checked `tests` theorem, cut verbatim from its Row.lean. -/
def TestsP : Prop :=
    MixedTests (radialOfInt q mats) (tripleOfInt q d ((Rn : ℝ) / Rd) U)
      (fun a => (hPoly hs q En Ed).eval a) (Sfun q P ((Rn : ℝ) / Rd))
      (Ffun q (fq.getD 0 0) (fq.getD 1 0)) (Ffun q (fq.getD 2 0) (fq.getD 3 0)) g
      (tauf ((Rn : ℝ) / Rd)) (xif ((Rn : ℝ) / Rd)) ((Rn : ℝ) / Rd) (30 : ℕ) 24
      (Lf (30 : ℕ) ((Rn : ℝ) / Rd)) (1 / 10 ^ 6) (((beta.getD 0 0 : ℤ) : ℝ) / q)
      (((beta.getD 1 0 : ℤ) : ℝ) / q)

theorem c_bound :
    (radialOfInt q mats).c + ((20 : ℕ) : ℝ) * (((beta.getD 0 0 : ℤ) : ℝ) / q) +
        (((30 : ℕ) : ℝ) - ((20 : ℕ) : ℝ)) * (((beta.getD 1 0 : ℤ) : ℝ) / q) +
        1 / 10 ^ 6 * (((30 : ℕ) : ℝ) * (((30 : ℕ) : ℝ) - 1)) < 24 := by
  simp only [radialOfInt]
  norm_num [mats, q, beta]

theorem beta_le : (((beta.getD 1 0 : ℤ) : ℝ) / q) ≤ (((beta.getD 0 0 : ℤ) : ℝ) / q) := by
  norm_num [beta, q]

end D4Packing.Reduction.MixedB30

namespace D4Packing.Reduction.MixedB31

open PackedBernstein D4Packing.Reduction D4Packing.PackingBounds

/-- The type of this row's kernel-checked `tests` theorem, cut verbatim from its Row.lean. -/
def TestsP : Prop :=
    MixedTests (radialOfInt q mats) (tripleOfInt q d ((Rn : ℝ) / Rd) U)
      (fun a => (hPoly hs q En Ed).eval a) (Sfun q P ((Rn : ℝ) / Rd))
      (Ffun q (fq.getD 0 0) (fq.getD 1 0)) (Ffun q (fq.getD 2 0) (fq.getD 3 0)) g
      (tauf ((Rn : ℝ) / Rd)) (xif ((Rn : ℝ) / Rd)) ((Rn : ℝ) / Rd) (31 : ℕ) 24
      (Lf (31 : ℕ) ((Rn : ℝ) / Rd)) (1 / 10 ^ 6) (((beta.getD 0 0 : ℤ) : ℝ) / q)
      (((beta.getD 1 0 : ℤ) : ℝ) / q)

theorem c_bound :
    (radialOfInt q mats).c + ((20 : ℕ) : ℝ) * (((beta.getD 0 0 : ℤ) : ℝ) / q) +
        (((31 : ℕ) : ℝ) - ((20 : ℕ) : ℝ)) * (((beta.getD 1 0 : ℤ) : ℝ) / q) +
        1 / 10 ^ 6 * (((31 : ℕ) : ℝ) * (((31 : ℕ) : ℝ) - 1)) < 24 := by
  simp only [radialOfInt]
  norm_num [mats, q, beta]

theorem beta_le : (((beta.getD 1 0 : ℤ) : ℝ) / q) ≤ (((beta.getD 0 0 : ℤ) : ℝ) / q) := by
  norm_num [beta, q]

end D4Packing.Reduction.MixedB31

namespace D4Packing.Reduction.MixedB32

open PackedBernstein D4Packing.Reduction D4Packing.PackingBounds

/-- The type of this row's kernel-checked `tests` theorem, cut verbatim from its Row.lean. -/
def TestsP : Prop :=
    MixedTests (radialOfInt q mats) (tripleOfInt q d ((Rn : ℝ) / Rd) U)
      (fun a => (hPoly hs q En Ed).eval a) (Sfun q P ((Rn : ℝ) / Rd))
      (Ffun q (fq.getD 0 0) (fq.getD 1 0)) (Ffun q (fq.getD 2 0) (fq.getD 3 0)) g
      (tauf ((Rn : ℝ) / Rd)) (xif ((Rn : ℝ) / Rd)) ((Rn : ℝ) / Rd) (32 : ℕ) 24
      (Lf (32 : ℕ) ((Rn : ℝ) / Rd)) (1 / 10 ^ 6) (((beta.getD 0 0 : ℤ) : ℝ) / q)
      (((beta.getD 1 0 : ℤ) : ℝ) / q)

theorem c_bound :
    (radialOfInt q mats).c + ((21 : ℕ) : ℝ) * (((beta.getD 0 0 : ℤ) : ℝ) / q) +
        (((32 : ℕ) : ℝ) - ((21 : ℕ) : ℝ)) * (((beta.getD 1 0 : ℤ) : ℝ) / q) +
        1 / 10 ^ 6 * (((32 : ℕ) : ℝ) * (((32 : ℕ) : ℝ) - 1)) < 24 := by
  simp only [radialOfInt]
  norm_num [mats, q, beta]

theorem beta_le : (((beta.getD 1 0 : ℤ) : ℝ) / q) ≤ (((beta.getD 0 0 : ℤ) : ℝ) / q) := by
  norm_num [beta, q]

end D4Packing.Reduction.MixedB32

namespace D4Packing.Reduction.StubA

open D4Packing.PackingBounds

/-- One row of `MixedACheck` from its tests at a radius written as a fraction. -/
theorem rowA_of {q : ℕ} {mats : List (List (List ℤ))} {U : List (List (List ℤ))}
    {P fq hs : List ℤ} {d N : ℕ} {En Ed β : ℤ} {R R' : ℝ} (hR : R = R')
    (h : MixedTests (radialOfInt q mats) (tripleOfInt q d R' U)
      (fun a => (hPoly hs q En Ed).eval a) (Sfun q P R') (Ffun q (fq.getD 0 0) (fq.getD 1 0))
      (Ffun q (fq.getD 2 0) (fq.getD 3 0)) (fun _ => 1) (tauf R') (xif R') R' N N (Lf N R') 0
      ((β : ℝ) / q) ((β : ℝ) / q))
    (hc : (radialOfInt q mats).c + (N : ℝ) * ((β : ℝ) / q) < 24) :
    ∃ (X : RadialData) (H : Polynomial ℝ) (S F Q : ℝ → ℝ) (b : ℝ) (d : ℕ)
      (Jstar : Matrix (Fin 2) (Fin 2) ℝ) (Jstar0 : Matrix (Fin 2) (Fin (sizeB d 0)) ℝ)
      (Jb : (m : ℕ) → Matrix (Fin (sizeB d m)) (Fin (sizeB d m)) ℝ),
      MixedTests X (tripleB d R Jstar Jstar0 Jb) (fun a => H.eval a) S F Q (fun _ => 1)
        (tauf R) (xif R) R N N (Lf N R) 0 b b ∧ X.c + N * b < 24 := by
  subst hR
  exact ⟨_, _, _, _, _, _, _, _, _, _, h, hc⟩

/-- **Proposition 3.7 (a)'s check.** -/
theorem mixedACheck_of_rows (h25 : MixedA25.TestsP) (h26 : MixedA26.TestsP) (h27 : MixedA27.TestsP) :
    MixedACheck := by
  intro k R hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact rowA_of (by norm_num [MixedA25.Rn, MixedA25.Rd]) h25 MixedA25.c_bound
  · exact rowA_of (by norm_num [MixedA26.Rn, MixedA26.Rd]) h26 MixedA26.c_bound
  · exact rowA_of (by norm_num [MixedA27.Rn, MixedA27.Rd]) h27 MixedA27.c_bound

end D4Packing.Reduction.StubA

namespace D4Packing.Reduction.StubB

open D4Packing.PackingBounds

/-- One row of `MixedBCheck` from its tests at a radius written as a fraction. -/
theorem rowB_of {q : ℕ} {mats : List (List (List ℤ))} {U : List (List (List ℤ))}
    {P fq hs : List ℤ} {d N n0 : ℕ} {En Ed b0 b1 : ℤ} {R R' : ℝ} (hR : R = R')
    (h : MixedTests (radialOfInt q mats) (tripleOfInt q d R' U)
      (fun a => (hPoly hs q En Ed).eval a) (Sfun q P R') (Ffun q (fq.getD 0 0) (fq.getD 1 0))
      (Ffun q (fq.getD 2 0) (fq.getD 3 0)) g (tauf R') (xif R') R' N 24 (Lf N R') (1 / 10 ^ 6)
      ((b0 : ℝ) / q) ((b1 : ℝ) / q))
    (hb : (b1 : ℝ) / q ≤ (b0 : ℝ) / q)
    (hc : (radialOfInt q mats).c + (n0 : ℝ) * ((b0 : ℝ) / q) + ((N : ℝ) - n0) * ((b1 : ℝ) / q) +
      1 / 10 ^ 6 * ((N : ℝ) * ((N : ℝ) - 1)) < 24) :
    ∃ (X : RadialData) (H : Polynomial ℝ) (S F Q : ℝ → ℝ) (β0 β1 : ℝ) (d : ℕ)
      (Jstar : Matrix (Fin 2) (Fin 2) ℝ) (Jstar0 : Matrix (Fin 2) (Fin (sizeB d 0)) ℝ)
      (Jb : (m : ℕ) → Matrix (Fin (sizeB d m)) (Fin (sizeB d m)) ℝ),
      MixedTests X (tripleB d R Jstar Jstar0 Jb) (fun a => H.eval a) S F Q g (tauf R) (xif R)
        R N 24 (Lf N R) (1 / 10 ^ 6) β0 β1 ∧
      β1 ≤ β0 ∧
      X.c + n0 * β0 + ((N : ℝ) - n0) * β1 + 1 / 10 ^ 6 * ((N : ℝ) * ((N : ℝ) - 1)) < 24 := by
  subst hR
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, h, hb, hc⟩

/-- **Proposition 3.7 (b)'s check.** -/
theorem mixedBCheck_of_rows (h28 : MixedB28.TestsP) (h29 : MixedB29.TestsP) (h30 : MixedB30.TestsP) (h31 : MixedB31.TestsP) (h32 : MixedB32.TestsP) :
    MixedBCheck := by
  intro k a R hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
  rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · exact rowB_of (by norm_num [MixedB28.Rn, MixedB28.Rd]) h28 MixedB28.beta_le
      MixedB28.c_bound
  · exact rowB_of (by norm_num [MixedB29.Rn, MixedB29.Rd]) h29 MixedB29.beta_le
      MixedB29.c_bound
  · exact rowB_of (by norm_num [MixedB30.Rn, MixedB30.Rd]) h30 MixedB30.beta_le
      MixedB30.c_bound
  · exact rowB_of (by norm_num [MixedB31.Rn, MixedB31.Rd]) h31 MixedB31.beta_le
      MixedB31.c_bound
  · exact rowB_of (by norm_num [MixedB32.Rn, MixedB32.Rd]) h32 MixedB32.beta_le
      MixedB32.c_bound

end D4Packing.Reduction.StubB

