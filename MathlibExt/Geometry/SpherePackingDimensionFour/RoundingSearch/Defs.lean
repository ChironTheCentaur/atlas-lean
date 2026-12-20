/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license; see the NOTICE section of the module docstring.
Authors: Manvir Jaswal
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.GroupTheory.Perm.Basic

/-!
# The rounding-search certificate of Lemma D.6 (Jaswal 2026): definitions

Source: M. Jaswal, *The sphere packing problem in dimension 4* (2026),
doi:10.5281/zenodo.25255648, Section D.6 (Lemma D.6); Lean package
doi:10.5281/zenodo.25255650, files `D4Packing/Bridge/CoverDefs.lean`,
`D4Packing/Bridge/CoverBlock.lean` (the definitions only), `D4Packing/Bridge/Eig.lean` (`eigN`),
`D4Packing/Bridge/EigMat.lean` (`eigM`), `D4Packing/Bridge/Classes.lean`,
`D4Packing/Bridge/Classes18.lean` and `D4Packing/Bridge/FromChecks.lean` (the two `Prop`s).
Release `v1` of the deposit, `Downloads.zip` sha256 `48ee4eb0…9580`.

The proof of Lemma D.6 is a computer search over roundings of the Gram matrix of 12 unit
vectors of `ℝ⁴` (letters `−1, 0, 1` for `−½, 0, ½`, diagonal `2`). `CoverCheck Ls E0` says that a
certificate of that search exists in the form the deposit's program `c26_levels.py` tests:
level lists `R 1, …, R 12`; for every matrix of level `k` and every row that may be added, an
eigenvalue enclosure (`RawPhiGt`) discards a prefix, or a signed permutation carries the extension
into level `k + 1` or to a Lagrangian discard (`LagGt`); every level-12 matrix is a signed
permutation of a pattern `Ls c`. The package's hypotheses `cover26` and `cover18` are
`C26CoverCheck` (28 patterns `class2`, `E0 = 13/50`) and `C18CoverCheck` (4 patterns `class18`,
`E0 = 18/100`). They are stated here, not proved: discharging them is the work of the rungs
after this one (about 6.2 million eigenvalue facts).

The definitional closure is restated exactly; it mentions no vectors. `EigEncl` uses the
sorted eigenvalues `eigM` of Mathlib's spectral theorem; `eigM_eq_sortedEigenvalues` (in
`RoundingSearch.EnclosureCheck`) identifies them with `sortedEigenvalues` of
`SymmetricEliminationInertia`.

NOTICE: the definitions and the two pattern tables are M. Jaswal's, from the package above,
under the Apache License 2.0. Changes: the declarations are put in this file's namespace, the
pattern tables are reflowed to one row per line (entries unchanged; the change is checked token
for token by the PR's gate), and this module docstring is ours.
-/

@[expose] public section

set_option autoImplicit false

open Finset Module

noncomputable section

namespace MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

section Eigenvalues

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} {T : E →ₗ[ℝ] E}

/-- The sorted eigenvalues as a sequence, `0` from the index `n` on. -/
def eigN (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (i : ℕ) : ℝ :=
  if h : i < n then hT.eigenvalues hn ⟨i, h⟩ else 0


end Eigenvalues

variable {n : ℕ}

/-- The sorted eigenvalues `μ_0 ≥ μ_1 ≥ …` (with multiplicity) of a real symmetric matrix, as a
sequence (`0` from the index `n` on): Mathlib's `LinearMap.IsSymmetric.eigenvalues` of the operator
of `A`. -/
def eigM (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (l : ℕ) : ℝ :=
  eigN (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) finrank_euclideanSpace_fin l

/-- An integer matrix as a real matrix. -/
def castZ {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => (T i j : ℝ)

/-- An eigenvalue enclosure: the integer matrix `T` is symmetric and its `l`-th largest eigenvalue
(with multiplicity, `l = 0, …, n − 1`) lies in `[lo_l, hi_l]`, as the deposit's function
`rawphi_lower` derives from enclosures of the roots of the exact characteristic polynomial. -/
def EigEncl {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (lo hi : Fin n → ℚ) : Prop :=
  ∃ hT : (castZ T).IsHermitian, ∀ l : Fin n,
    (lo l : ℝ) ≤ eigM (castZ T) hT l.val ∧ eigM (castZ T) hT l.val ≤ (hi l : ℝ)

/-- The term of `rawphi_lower` for the `l`-th largest eigenvalue with enclosure `[lo, hi]`: for
`l ≥ 4`, `lo²` if `lo > 0`, else `hi²` if `hi < 0`, else `0`; for `l < 4`, `hi²` if `hi < 0`, else
`0`. -/
def rawTerm (l : ℕ) (lo hi : ℚ) : ℚ :=
  if 4 ≤ l then (if 0 < lo then lo ^ 2 else if hi < 0 then hi ^ 2
      else 0) else (if hi < 0 then hi ^ 2 else 0)

/-- The value of `rawphi_lower`: a lower bound for `2𝒟(T) = Σ_{l<4} min{μ_l, 0}² + Σ_{l≥4} μ_l²`
from the enclosures of the eigenvalues `μ_l`. -/
def rawLow {n : ℕ} (lo hi : Fin n → ℚ) : ℚ := ∑ l : Fin n, rawTerm l.val (lo l) (hi l)

/-- An eigenvalue enclosure of `T` whose bound `rawLow` exceeds `b`, so that `2𝒟(T) > b`. -/
def RawPhiGt {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (b : ℚ) : Prop :=
  ∃ lo hi : Fin n → ℚ, EigEncl T lo hi ∧ b < rawLow lo hi

/-- The cap `a = 891/1024 = 3564/4096` of Lemma D.6. -/
def a26 : ℚ := 891 / 1024

/-- The end `B_ij` of the cell of the letter `l ∈ {−1, 0, 1}` chosen by the sign of `y ≠ 0`, as in
the deposit's function `check_lagr`: for `y > 0` the upper end (`a`, `¼`, `−¼` for `l = 1, 0, −1`),
for `y < 0` the lower end (`¼`, `−¼`, `−a`). -/
def endB (l y : ℤ) : ℚ :=
  if 0 < y then (if l = 1 then a26 else if l = 0 then 1 / 4 else -(1 / 4))
  else (if l = 1 then 1 / 4 else if l = 0 then -(1 / 4) else -a26)

/-- A Lagrangian discard, as the deposit's function `check_lagr` tests it: a symmetric integer
matrix `y` (`Y = y/2^q`) with an eigenvalue enclosure of `T = 2^q U − y = 2^{q+1}(L − Y/2)`
(`L = U/2`) such that `b < rawLow(T)/(2·4^{q+1}) + lin/(2·2^q) − sq/(8·4^q)`, where
`lin = Σ_{i≠j, y_ij≠0} y_ij (U_ij/2 − B_ij)` and `sq = Σ_{i,j} y_ij²`; the right side is at most
`𝒟(L − Y/2) + ½⟨Y, L − B⟩ − ⅛‖Y‖_F²`, the right side of (D.5) with `M = Y`. -/
def LagGt {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (b : ℚ) : Prop :=
  ∃ (q : ℕ) (y : Matrix (Fin n) (Fin n) ℤ) (lo hi : Fin n → ℚ),
    (∀ i j, y i j = y j i)
    ∧ EigEncl (Matrix.of fun i j => 2 ^ q * U i j - y i j) lo hi
    ∧ b < rawLow lo hi / (2 * 4 ^ (q + 1))
        + (∑ i, ∑ j, if i = j ∨ y i j = 0 then 0
            else (y i j : ℚ) * ((U i j : ℚ) / 2 - endB (U i j) (y i j))) / (2 * 2 ^ q)
        - (∑ i, ∑ j, (y i j : ℚ) ^ 2) / (8 * 4 ^ q)

/-- A `12 × 12` integer matrix of letters: twice a rounding (`−1, 0, 1` for `−½, 0, ½`, diagonal
`2`). -/
abbrev M12 := Matrix (Fin 12) (Fin 12) ℤ

/-- The `n × n` block of `C` on the indices `e 0, …, e (n−1)`. -/
def blockZ {n : ℕ} (C : M12) (e : Fin n → Fin 12) : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun a b => C (e a) (e b)

/-- The indices `0, …, n − 1` (for `n ≤ 12`). -/
def lev (n : ℕ) : Fin n → Fin 12 := fun a => ⟨a.val % 12, Nat.mod_lt _ (by norm_num)⟩

/-- The indices `0, …, m, kk` (for `m < kk`): the first `m + 1` vectors and the added one. -/
def pre (m : ℕ) (kk : Fin 12) : Fin (m + 2) → Fin 12 :=
  fun a => if a.val ≤ m then ⟨a.val % 12, Nat.mod_lt _ (by norm_num)⟩ else kk

/-- The extension of the matrix `P` of level `kk` by the row `r`: `P` on the indices `< kk`, `r` in
row and column `kk`, and `2` at `(kk, kk)`. -/
def extZ (P : M12) (kk : Fin 12) (r : Fin 12 → ℤ) : M12 := Matrix.of fun i j =>
  if i.val < kk.val ∧ j.val < kk.val then P i j
  else if i.val < kk.val ∧ j = kk then r i
  else if i = kk ∧ j.val < kk.val then r j
  else if i = j then 2 else 0

/-- The test `valid_letters` of the deposit's program, applied to every matrix of every level: on
the indices `< k` the matrix is symmetric, has diagonal `2` and off-diagonal entries in
`{−1, 0, 1}`. -/
def Valid (k : ℕ) (P : M12) : Prop :=
  (∀ i j : Fin 12, i.val < k → j.val < k → P i j = P j i) ∧ (∀ i : Fin 12, i.val < k → P i i = 2)
    ∧ ∀ i j : Fin 12, i.val < k → j.val < k → i ≠ j → P i j = -1 ∨ P i j = 0 ∨ P i j = 1

/-- The rows the program adds to a matrix of level `k`: entries in `{−1, 0, 1}`, an entry `−1` only
after a nonzero entry (so the first nonzero entry is `+1`), and entries with index `≥ k` equal to
`0` (unused). -/
def RowOK (k : ℕ) (r : Fin 12 → ℤ) : Prop :=
  (∀ i, r i = -1 ∨ r i = 0 ∨ r i = 1) ∧ (∀ i : Fin 12, k ≤ i.val → r i = 0)
    ∧ ∀ i, r i = -1 → ∃ j, j < i ∧ r j ≠ 0

/-- A permutation and sign changes carrying the matrix `C` of level `k` to `U`: a permutation `p` of
the indices `< k` and signs `d` with `U_ij = d_i d_j C_{p(i) p(j)}`. -/
def SignedPerm (k : ℕ) (C U : M12) : Prop :=
  ∃ (p : Equiv.Perm (Fin 12)) (d : Fin 12 → ℤ), (∀ i : Fin 12, k ≤ i.val → p i = i) ∧
    (∀ i, d i = 1 ∨ d i = -1)
    ∧ ∀ i j : Fin 12, i.val < k → j.val < k → U i j = d i * d j * C (p i) (p j)

/-- `β_k = E₀ k (k − 1)/132`, the bound on the line energy of the first `k` vectors in the proof of
Lemma D.6. -/
def beta (E0 : ℚ) (k : ℕ) : ℚ := E0 * k * (k - 1) / 132

/-- The steps of the search. For every matrix `P` of level `k = 1, …, 11` and every row `r` that may
be added: either the first entries `r_0 … r_m` (`m < k`) are discarded, the block on the indices
`0, …, m` and the added one having `2𝒟 > 8 β_{k+1}` by an eigenvalue enclosure; or a permutation and
sign changes carry the extension to a matrix `U` with valid letters which is in level `k + 1` or is
discarded by a Lagrangian bound `> β_{k+1}` at the cap `891/1024`. -/
def StepOK (E0 : ℚ) (R : ℕ → List M12) : Prop :=
  ∀ k, 1 ≤ k → ∀ hk : k < 12, ∀ P ∈ R k, ∀ r : Fin 12 → ℤ, RowOK k r →
    (∃ m, m < k ∧ RawPhiGt (blockZ (extZ P ⟨k, hk⟩ r) (pre m ⟨k, hk⟩)) (8 * beta E0 (k + 1)))
    ∨ ∃ U : M12, SignedPerm (k + 1) (extZ P ⟨k, hk⟩ r) U ∧ Valid (k + 1) U
        ∧ (U ∈ R (k + 1) ∨ LagGt (blockZ U (lev (k + 1))) (beta E0 (k + 1)))

/-- The certificate of the search for Lemma D.6 at the bound `E0` and the cap `891/1024`, as
`c26_levels.py` tests it: lists `R 1, …, R 12` with `R 1` containing the matrix `[2]`, the steps
`StepOK`, and every matrix of level 12 carried by a permutation and sign changes to one of the
matrices `Ls c` of the patterns (`Ls_c[i][j] d_i d_j = P[p_i][p_j]`). -/
def CoverCheck {ι : Type} (Ls : ι → Fin 12 → Fin 12 → ℤ) (E0 : ℚ) : Prop :=
  ∃ R : ℕ → List M12, (∃ P, P ∈ R 1 ∧ Valid 1 P) ∧ StepOK E0 R
    ∧ ∀ P ∈ R 12, ∃ (c : ι) (p : Equiv.Perm (Fin 12)) (d : Fin 12 → ℤ), (∀ i, d i = 1 ∨ d i = -1)
        ∧ ∀ i j, Ls c i j * d i * d j = P (p i) (p j)

def class2 : Fin 28 → Fin 12 → Fin 12 → ℤ := ![
  ![![2, -1, -1, 0, 0, -1, 1, -1, -1, 0, 1, -1],
    ![-1, 2, -1, -1, 1, 0, -1, 0, 1, -1, 0, 1],
    ![-1, -1, 2, 1, -1, 1, 0, 1, 0, 1, -1, 0],
    ![0, -1, 1, 2, 0, 1, -1, -1, -1, 0, -1, -1],
    ![0, 1, -1, 0, 2, 1, -1, -1, -1, 0, 1, 1],
    ![-1, 0, 1, 1, 1, 2, -1, 0, -1, 1, 0, 1],
    ![1, -1, 0, -1, -1, -1, 2, 1, 0, 1, 1, 0],
    ![-1, 0, 1, -1, -1, 0, 1, 2, 1, 1, 1, 1],
    ![-1, 1, 0, -1, -1, -1, 0, 1, 2, -1, -1, -1],
    ![0, -1, 1, 0, 0, 1, 1, 1, -1, 2, 1, 1],
    ![1, 0, -1, -1, 1, 0, 1, 1, -1, 1, 2, 1],
    ![-1, 1, 0, -1, 1, 1, 0, 1, -1, 1, 1, 2]],
  ![![2, -1, -1, 0, 0, 1, 1, 1, 0, 0, 1, 1],
    ![-1, 2, 0, 1, 1, -1, 1, 0, 1, 1, 0, -1],
    ![-1, 0, 2, 1, 1, 1, -1, 0, -1, -1, 0, -1],
    ![0, 1, 1, 2, 1, 1, 1, 1, 0, 0, 1, -1],
    ![0, 1, 1, 1, 2, 0, 0, -1, 1, -1, 1, 1],
    ![1, -1, 1, 1, 0, 2, 0, 1, -1, -1, 1, 0],
    ![1, 1, -1, 1, 0, 0, 2, 1, 1, 1, 1, 0],
    ![1, 0, 0, 1, -1, 1, 1, 2, -1, 1, 0, -1],
    ![0, 1, -1, 0, 1, -1, 1, -1, 2, 0, 1, 1],
    ![0, 1, -1, 0, -1, -1, 1, 1, 0, 2, -1, -1],
    ![1, 0, 0, 1, 1, 1, 1, 0, 1, -1, 2, 1],
    ![1, -1, -1, -1, 1, 0, 0, -1, 1, -1, 1, 2]],
  ![![2, -1, -1, 1, 1, 0, 0, 0, 0, 1, 1, 1],
    ![-1, 2, 0, 0, 1, 1, -1, -1, 1, 0, -1, -1],
    ![-1, 0, 2, 0, -1, 1, 1, 1, 1, 0, -1, 1],
    ![1, 0, 0, 2, 1, 1, 1, -1, -1, 0, -1, 1],
    ![1, 1, -1, 1, 2, 1, -1, -1, 0, 1, 0, 0],
    ![0, 1, 1, 1, 1, 2, 0, 0, 1, 1, -1, 1],
    ![0, -1, 1, 1, -1, 0, 2, 0, -1, -1, -1, 1],
    ![0, -1, 1, -1, -1, 0, 0, 2, 1, 1, 1, 1],
    ![0, 1, 1, -1, 0, 1, -1, 1, 2, 1, 1, 1],
    ![1, 0, 0, 0, 1, 1, -1, 1, 1, 2, 1, 1],
    ![1, -1, -1, -1, 0, -1, -1, 1, 1, 1, 2, 0],
    ![1, -1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 2]],
  ![![2, -1, 0, 0, -1, 1, 0, 1, 1, 0, 1, -1],
    ![-1, 2, 0, 1, 0, 1, -1, 0, -1, 1, 0, 1],
    ![0, 0, 2, -1, -1, 0, 1, 1, 0, 1, -1, 1],
    ![0, 1, -1, 2, 1, 1, 0, 1, 1, 0, 1, 1],
    ![-1, 0, -1, 1, 2, -1, 1, 0, 1, -1, 0, 1],
    ![1, 1, 0, 1, -1, 2, -1, 1, 0, 1, 1, 0],
    ![0, -1, 1, 0, 1, -1, 2, 1, 1, 0, -1, 1],
    ![1, 0, 1, 1, 0, 1, 1, 2, 1, 1, 0, 1],
    ![1, -1, 0, 1, 1, 0, 1, 1, 2, -1, 1, 0],
    ![0, 1, 1, 0, -1, 1, 0, 1, -1, 2, -1, 1],
    ![1, 0, -1, 1, 0, 1, -1, 0, 1, -1, 2, -1],
    ![-1, 1, 1, 1, 1, 0, 1, 1, 0, 1, -1, 2]],
  ![![2, -1, 0, 0, -1, 1, 1, 0, 0, 1, -1, 1],
    ![-1, 2, 1, -1, 0, 0, 1, 0, 1, 0, 1, -1],
    ![0, 1, 2, 0, 1, 1, 1, -1, 0, 1, 1, 1],
    ![0, -1, 0, 2, 1, 1, -1, 1, 0, -1, 1, 1],
    ![-1, 0, 1, 1, 2, 0, -1, -1, -1, 0, 1, 1],
    ![1, 0, 1, 1, 0, 2, 1, 1, 1, 0, 1, 1],
    ![1, 1, 1, -1, -1, 1, 2, 0, 1, 1, 0, 0],
    ![0, 0, -1, 1, -1, 1, 0, 2, 1, -1, 1, -1],
    ![0, 1, 0, 0, -1, 1, 1, 1, 2, -1, 1, -1],
    ![1, 0, 1, -1, 0, 0, 1, -1, -1, 2, -1, 1],
    ![-1, 1, 1, 1, 1, 1, 0, 1, 1, -1, 2, 0],
    ![1, -1, 1, 1, 1, 1, 0, -1, -1, 1, 0, 2]],
  ![![2, -1, 0, 1, 0, 0, -1, 1, 0, 1, -1, 1],
    ![-1, 2, 1, 0, -1, 1, 0, 0, 0, 1, 1, -1],
    ![0, 1, 2, 0, 0, 0, -1, 1, 1, 1, 1, -1],
    ![1, 0, 0, 2, -1, 1, 0, 0, -1, 1, -1, 1],
    ![0, -1, 0, -1, 2, 0, 1, 1, 1, -1, 1, 1],
    ![0, 1, 0, 1, 0, 2, 1, 1, -1, 1, 1, 1],
    ![-1, 0, -1, 0, 1, 1, 2, 0, -1, -1, 1, 1],
    ![1, 0, 1, 0, 1, 1, 0, 2, 1, 1, 1, 1],
    ![0, 0, 1, -1, 1, -1, -1, 1, 2, 0, 1, -1],
    ![1, 1, 1, 1, -1, 1, -1, 1, 0, 2, 0, 0],
    ![-1, 1, 1, -1, 1, 1, 1, 1, 1, 0, 2, 0],
    ![1, -1, -1, 1, 1, 1, 1, 1, -1, 0, 0, 2]],
  ![![2, -1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1],
    ![-1, 2, 1, 1, -1, 0, 0, -1, 0, -1, -1, -1],
    ![1, 1, 2, 1, -1, 1, 1, -1, 1, 0, 0, 0],
    ![0, 1, 1, 2, 0, -1, 1, 0, 1, -1, 1, -1],
    ![0, -1, -1, 0, 2, -1, 1, 0, -1, -1, 1, 1],
    ![1, 0, 1, -1, -1, 2, 0, -1, 0, 1, -1, 1],
    ![1, 0, 1, 1, 1, 0, 2, -1, 0, -1, 1, 1],
    ![0, -1, -1, 0, 0, -1, -1, 2, 1, 1, 1, -1],
    ![1, 0, 1, 1, -1, 0, 0, 1, 2, 1, 1, -1],
    ![1, -1, 0, -1, -1, 1, -1, 1, 1, 2, 0, -1],
    ![1, -1, 0, 1, 1, -1, 1, 1, 1, 0, 2, -1],
    ![1, -1, 0, -1, 1, 1, 1, -1, -1, -1, -1, 2]],
  ![![2, 0, -1, 0, 0, -1, 1, -1, 0, -1, 1, 1],
    ![0, 2, -1, -1, 1, 0, 0, 1, 1, 0, 1, 1],
    ![-1, -1, 2, 1, -1, 1, -1, 0, 1, -1, 0, 0],
    ![0, -1, 1, 2, 0, 1, 1, -1, 0, -1, -1, 1],
    ![0, 1, -1, 0, 2, 1, 1, 1, 0, 1, -1, 1],
    ![-1, 0, 1, 1, 1, 2, 0, 1, 1, 0, -1, 1],
    ![1, 0, -1, 1, 1, 0, 2, -1, -1, 0, -1, 1],
    ![-1, 1, 0, -1, 1, 1, -1, 2, 1, 1, 0, 0],
    ![0, 1, 1, 0, 0, 1, -1, 1, 2, -1, 1, 1],
    ![-1, 0, -1, -1, 1, 0, 0, 1, -1, 2, -1, -1],
    ![1, 1, 0, -1, -1, -1, -1, 0, 1, -1, 2, 1],
    ![1, 1, 0, 1, 1, 1, 1, 0, 1, -1, 1, 2]],
  ![![2, 0, -1, 1, -1, 0, 0, 0, 1, 1, 1, 1],
    ![0, 2, 1, -1, 1, 1, 1, -1, 0, 0, 0, 1],
    ![-1, 1, 2, 0, 0, 1, 1, 1, -1, -1, 1, 0],
    ![1, -1, 0, 2, 0, -1, 1, 1, 1, -1, 1, 0],
    ![-1, 1, 0, 0, 2, -1, 1, -1, 1, -1, -1, 0],
    ![0, 1, 1, -1, -1, 2, 0, 0, -1, 1, 1, 1],
    ![0, 1, 1, 1, 1, 0, 2, 0, 1, -1, 1, 1],
    ![0, -1, 1, 1, -1, 0, 0, 2, -1, -1, 1, -1],
    ![1, 0, -1, 1, 1, -1, 1, -1, 2, 0, 0, 1],
    ![1, 0, -1, -1, -1, 1, -1, -1, 0, 2, 0, 1],
    ![1, 0, 1, 1, -1, 1, 1, 1, 0, 0, 2, 1],
    ![1, 1, 0, 0, 0, 1, 1, -1, 1, 1, 1, 2]],
  ![![2, 0, -1, 1, 0, 1, 0, 1, 1, 0, 1, 1],
    ![0, 2, 1, -1, 0, 1, 0, 1, 1, 0, -1, -1],
    ![-1, 1, 2, 0, 0, 1, -1, 0, 0, -1, -1, -1],
    ![1, -1, 0, 2, 0, 1, -1, 0, 0, -1, 1, 1],
    ![0, 0, 0, 0, 2, 0, 1, -1, 1, -1, -1, 1],
    ![1, 1, 1, 1, 0, 2, -1, 1, 1, -1, 0, 0],
    ![0, 0, -1, -1, 1, -1, 2, -1, 1, 0, -1, 1],
    ![1, 1, 0, 0, -1, 1, -1, 2, 0, 1, 1, -1],
    ![1, 1, 0, 0, 1, 1, 1, 0, 2, -1, -1, 1],
    ![0, 0, -1, -1, -1, -1, 0, 1, -1, 2, 1, -1],
    ![1, -1, -1, 1, -1, 0, -1, 1, -1, 1, 2, 0],
    ![1, -1, -1, 1, 1, 0, 1, -1, 1, -1, 0, 2]],
  ![![2, 0, -1, 1, 0, 1, 1, 0, 0, 0, 1, 1],
    ![0, 2, 0, 1, 1, -1, 0, 0, 1, -1, 1, -1],
    ![-1, 0, 2, -1, -1, 0, 1, 0, 1, -1, 0, -1],
    ![1, 1, -1, 2, 0, -1, 0, -1, 0, -1, 0, 1],
    ![0, 1, -1, 0, 2, 0, -1, 1, 0, 1, 1, -1],
    ![1, -1, 0, -1, 0, 2, 1, 1, 0, 1, 1, 0],
    ![1, 0, 1, 0, -1, 1, 2, 0, 1, -1, 1, 0],
    ![0, 0, 0, -1, 1, 1, 0, 2, 0, 1, 1, -1],
    ![0, 1, 1, 0, 0, 0, 1, 0, 2, -1, 1, -1],
    ![0, -1, -1, -1, 1, 1, -1, 1, -1, 2, 0, 0],
    ![1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 2, -1],
    ![1, -1, -1, 1, -1, 0, 0, -1, -1, 0, -1, 2]],
  ![![2, 0, -1, 1, 0, 1, 1, 0, 0, 1, -1, -1],
    ![0, 2, -1, 1, 1, 0, 0, 1, -1, 0, -1, 1],
    ![-1, -1, 2, 0, -1, 1, -1, 1, 1, -1, 0, 0],
    ![1, 1, 0, 2, 1, 1, -1, 1, 1, 1, 0, 0],
    ![0, 1, -1, 1, 2, -1, -1, 0, 0, 1, 1, 1],
    ![1, 0, 1, 1, -1, 2, 0, 1, 1, 0, -1, -1],
    ![1, 0, -1, -1, -1, 0, 2, -1, -1, 0, -1, -1],
    ![0, 1, 1, 1, 0, 1, -1, 2, 0, -1, -1, 1],
    ![0, -1, 1, 1, 0, 1, -1, 0, 2, 1, 1, -1],
    ![1, 0, -1, 1, 1, 0, 0, -1, 1, 2, 1, -1],
    ![-1, -1, 0, 0, 1, -1, -1, -1, 1, 1, 2, -1],
    ![-1, 1, 0, 0, 1, -1, -1, 1, -1, -1, -1, 2]],
  ![![2, 0, -1, 1, 1, 1, 0, 0, 1, 1, 1, 1],
    ![0, 2, 1, -1, 1, 1, 0, 0, 1, -1, -1, 1],
    ![-1, 1, 2, 0, 0, 0, -1, -1, 1, -1, -1, -1],
    ![1, -1, 0, 2, 0, 0, -1, -1, 1, 1, 1, -1],
    ![1, 1, 0, 0, 2, 0, -1, 1, 1, 1, -1, 1],
    ![1, 1, 0, 0, 0, 2, 1, -1, 1, -1, 1, 1],
    ![0, 0, -1, -1, -1, 1, 2, 0, -1, -1, 1, 1],
    ![0, 0, -1, -1, 1, -1, 0, 2, -1, 1, -1, 1],
    ![1, 1, 1, 1, 1, 1, -1, -1, 2, 0, 0, -1],
    ![1, -1, -1, 1, 1, -1, -1, 1, 0, 2, -1, 0],
    ![1, -1, -1, 1, -1, 1, 1, -1, 0, -1, 2, 0],
    ![1, 1, -1, -1, 1, 1, 1, 1, -1, 0, 0, 2]],
  ![![2, 0, 0, -1, 0, 1, 1, -1, 1, 1, 0, 0],
    ![0, 2, 1, 0, 1, 0, 1, 1, 1, -1, 0, 0],
    ![0, 1, 2, -1, -1, -1, 1, 0, 0, -1, 0, 1],
    ![-1, 0, -1, 2, 1, 1, 0, 0, -1, -1, 1, 0],
    ![0, 1, -1, 1, 2, 1, 0, 1, 1, 0, 0, -1],
    ![1, 0, -1, 1, 1, 2, 1, -1, 0, 0, 1, 0],
    ![1, 1, 1, 0, 0, 1, 2, -1, 0, -1, 1, 1],
    ![-1, 1, 0, 0, 1, -1, -1, 2, 1, 0, -1, -1],
    ![1, 1, 0, -1, 1, 0, 0, 1, 2, 1, -1, -1],
    ![1, -1, -1, -1, 0, 0, -1, 0, 1, 2, -1, -1],
    ![0, 0, 0, 1, 0, 1, 1, -1, -1, -1, 2, 1],
    ![0, 0, 1, 0, -1, 0, 1, -1, -1, -1, 1, 2]],
  ![![2, 0, 0, 0, -1, -1, -1, 1, -1, -1, 1, 1],
    ![0, 2, 0, 0, 1, 1, -1, 1, -1, 1, -1, 1],
    ![0, 0, 2, 0, 1, -1, 1, 1, 1, -1, -1, 1],
    ![0, 0, 0, 2, 1, -1, -1, 1, 1, 1, 1, -1],
    ![-1, 1, 1, 1, 2, 0, 0, 1, 1, 1, -1, 0],
    ![-1, 1, -1, -1, 0, 2, 0, -1, -1, 1, -1, 0],
    ![-1, -1, 1, -1, 0, 0, 2, -1, 1, -1, -1, 0],
    ![1, 1, 1, 1, 1, -1, -1, 2, 0, 0, 0, 1],
    ![-1, -1, 1, 1, 1, -1, 1, 0, 2, 0, 0, -1],
    ![-1, 1, -1, 1, 1, 1, -1, 0, 0, 2, 0, -1],
    ![1, -1, -1, 1, -1, -1, -1, 0, 0, 0, 2, -1],
    ![1, 1, 1, -1, 0, 0, 0, 1, -1, -1, -1, 2]],
  ![![2, 0, 0, 0, -1, 0, 0, 1, 1, 1, 1, 1],
    ![0, 2, 0, -1, -1, 1, -1, 0, -1, 1, 0, -1],
    ![0, 0, 2, 1, 1, 1, -1, 0, -1, 1, 0, 1],
    ![0, -1, 1, 2, 0, 1, 1, -1, 0, 0, 1, 1],
    ![-1, -1, 1, 0, 2, -1, -1, 1, 0, 0, -1, 1],
    ![0, 1, 1, 1, -1, 2, 0, -1, -1, 1, 1, 0],
    ![0, -1, -1, 1, -1, 0, 2, -1, 1, -1, 1, 0],
    ![1, 0, 0, -1, 1, -1, -1, 2, 1, 1, 0, 1],
    ![1, -1, -1, 0, 0, -1, 1, 1, 2, 0, 1, 1],
    ![1, 1, 1, 0, 0, 1, -1, 1, 0, 2, 1, 1],
    ![1, 0, 0, 1, -1, 1, 1, 0, 1, 1, 2, 1],
    ![1, -1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 2]],
  ![![2, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, -1],
    ![0, 2, 0, -1, 1, 1, 1, 0, 0, 1, 1, 1],
    ![0, 0, 2, 1, -1, 1, 1, 0, 0, 1, 1, -1],
    ![0, -1, 1, 2, 0, 1, -1, -1, -1, 0, 0, -1],
    ![0, 1, -1, 0, 2, 1, -1, -1, -1, 0, 0, 1],
    ![0, 1, 1, 1, 1, 2, 0, -1, -1, 1, 1, 0],
    ![0, 1, 1, -1, -1, 0, 2, 1, 1, 1, 1, 0],
    ![1, 0, 0, -1, -1, -1, 1, 2, 0, -1, 1, -1],
    ![-1, 0, 0, -1, -1, -1, 1, 0, 2, 1, -1, 1],
    ![-1, 1, 1, 0, 0, 1, 1, -1, 1, 2, 0, 1],
    ![1, 1, 1, 0, 0, 1, 1, 1, -1, 0, 2, -1],
    ![-1, 1, -1, -1, 1, 0, 0, -1, 1, 1, -1, 2]],
  ![![2, 0, 0, 0, 0, 1, 1, 0, 0, -1, 1, -1],
    ![0, 2, 0, 1, -1, -1, 1, -1, -1, 0, 0, -1],
    ![0, 0, 2, 1, -1, 1, -1, 1, 1, 0, 0, -1],
    ![0, 1, 1, 2, 0, 0, 0, 1, -1, 1, 1, -1],
    ![0, -1, -1, 0, 2, 0, 0, 1, -1, 1, 1, 1],
    ![1, -1, 1, 0, 0, 2, 0, 1, 1, -1, 1, -1],
    ![1, 1, -1, 0, 0, 0, 2, -1, -1, -1, 1, -1],
    ![0, -1, 1, 1, 1, 1, -1, 2, 0, 1, 1, 0],
    ![0, -1, 1, -1, -1, 1, -1, 0, 2, -1, -1, 0],
    ![-1, 0, 0, 1, 1, -1, -1, 1, -1, 2, 1, 1],
    ![1, 0, 0, 1, 1, 1, 1, 1, -1, 1, 2, -1],
    ![-1, -1, -1, -1, 1, -1, -1, 0, 0, 1, -1, 2]],
  ![![2, 0, 0, 1, -1, -1, 0, 0, 1, 1, 1, 1],
    ![0, 2, 1, 0, 1, -1, 0, 0, -1, 1, -1, 1],
    ![0, 1, 2, 0, 1, 1, 1, -1, 0, 0, -1, 1],
    ![1, 0, 0, 2, 1, -1, 1, 1, 0, 0, 1, 1],
    ![-1, 1, 1, 1, 2, 0, 1, 1, -1, -1, 0, 0],
    ![-1, -1, 1, -1, 0, 2, 1, -1, 1, -1, 0, 0],
    ![0, 0, 1, 1, 1, 1, 2, 0, 1, -1, 1, 1],
    ![0, 0, -1, 1, 1, -1, 0, 2, -1, -1, 1, -1],
    ![1, -1, 0, 0, -1, 1, 1, -1, 2, 0, 1, 1],
    ![1, 1, 0, 0, -1, -1, -1, -1, 0, 2, -1, 1],
    ![1, -1, -1, 1, 0, 0, 1, 1, 1, -1, 2, 0],
    ![1, 1, 1, 1, 0, 0, 1, -1, 1, 1, 0, 2]],
  ![![2, 0, 0, 1, -1, 0, 0, -1, -1, -1, 1, 0],
    ![0, 2, -1, 0, 0, 1, 0, 0, -1, 1, 0, 1],
    ![0, -1, 2, 0, 0, 0, -1, 1, 0, 0, 1, -1],
    ![1, 0, 0, 2, 1, 1, 1, 0, 0, -1, 1, -1],
    ![-1, 0, 0, 1, 2, 1, 1, 1, 1, 0, 0, -1],
    ![0, 1, 0, 1, 1, 2, 0, 1, -1, 1, 1, 0],
    ![0, 0, -1, 1, 1, 0, 2, -1, 1, -1, -1, 0],
    ![-1, 0, 1, 0, 1, 1, -1, 2, 0, 1, 1, -1],
    ![-1, -1, 0, 0, 1, -1, 1, 0, 2, -1, -1, -1],
    ![-1, 1, 0, -1, 0, 1, -1, 1, -1, 2, 0, 1],
    ![1, 0, 1, 1, 0, 1, -1, 1, -1, 0, 2, -1],
    ![0, 1, -1, -1, -1, 0, 0, -1, -1, 1, -1, 2]],
  ![![2, 0, 0, 1, 1, -1, -1, 0, 0, 0, -1, 1],
    ![0, 2, -1, 0, 1, -1, 0, 1, 1, 1, 1, 0],
    ![0, -1, 2, -1, 0, 0, 1, 1, -1, -1, 0, 1],
    ![1, 0, -1, 2, 1, 1, 0, -1, -1, 1, -1, 0],
    ![1, 1, 0, 1, 2, 0, 1, 1, -1, 1, 0, 1],
    ![-1, -1, 0, 1, 0, 2, 1, -1, -1, 1, 0, -1],
    ![-1, 0, 1, 0, 1, 1, 2, 1, -1, 1, 1, 0],
    ![0, 1, 1, -1, 1, -1, 1, 2, 0, 0, 1, 1],
    ![0, 1, -1, -1, -1, -1, -1, 0, 2, 0, 1, -1],
    ![0, 1, -1, 1, 1, 1, 1, 0, 0, 2, 1, -1],
    ![-1, 1, 0, -1, 0, 0, 1, 1, 1, 1, 2, -1],
    ![1, 0, 1, 0, 1, -1, 0, 1, -1, -1, -1, 2]],
  ![![2, 0, 1, 0, -1, 1, -1, -1, 0, 0, 1, -1],
    ![0, 2, -1, 1, 0, 1, 1, 1, 1, -1, 0, 0],
    ![1, -1, 2, 1, 1, 0, 0, 0, -1, 1, 1, -1],
    ![0, 1, 1, 2, 1, 1, 1, 1, 0, 0, 1, -1],
    ![-1, 0, 1, 1, 2, -1, 1, 1, -1, 1, 0, 0],
    ![1, 1, 0, 1, -1, 2, 0, 0, 1, -1, 1, -1],
    ![-1, 1, 0, 1, 1, 0, 2, 0, -1, -1, 1, 1],
    ![-1, 1, 0, 1, 1, 0, 0, 2, 1, 1, -1, -1],
    ![0, 1, -1, 0, -1, 1, -1, 1, 2, 0, -1, -1],
    ![0, -1, 1, 0, 1, -1, -1, 1, 0, 2, -1, -1],
    ![1, 0, 1, 1, 0, 1, 1, -1, -1, -1, 2, 1],
    ![-1, 0, -1, -1, 0, -1, 1, -1, -1, -1, 1, 2]],
  ![![2, 0, 1, 1, -1, 1, 0, 0, 1, 1, -1, -1],
    ![0, 2, -1, -1, -1, 1, 0, 0, 1, 1, 1, 1],
    ![1, -1, 2, 0, 1, 1, 1, 1, 0, 0, -1, -1],
    ![1, -1, 0, 2, -1, -1, -1, -1, 0, 0, -1, -1],
    ![-1, -1, 1, -1, 2, 0, 1, 1, -1, -1, 0, 0],
    ![1, 1, 1, -1, 0, 2, 1, 1, 1, 1, 0, 0],
    ![0, 0, 1, -1, 1, 1, 2, 0, -1, 1, -1, 1],
    ![0, 0, 1, -1, 1, 1, 0, 2, 1, -1, 1, -1],
    ![1, 1, 0, 0, -1, 1, -1, 1, 2, 0, 1, -1],
    ![1, 1, 0, 0, -1, 1, 1, -1, 0, 2, -1, 1],
    ![-1, 1, -1, -1, 0, 0, -1, 1, 1, -1, 2, -1],
    ![-1, 1, -1, -1, 0, 0, 1, -1, -1, 1, -1, 2]],
  ![![2, 0, 1, 1, 1, -1, 1, 1, -1, -1, 0, 0],
    ![0, 2, -1, -1, 1, -1, -1, -1, -1, -1, 0, 0],
    ![1, -1, 2, 0, 0, 0, 1, 1, -1, 1, -1, 1],
    ![1, -1, 0, 2, 0, 0, 1, 1, 1, -1, 1, -1],
    ![1, 1, 0, 0, 2, 0, -1, 1, -1, -1, 1, 1],
    ![-1, -1, 0, 0, 0, 2, -1, 1, 1, 1, 1, 1],
    ![1, -1, 1, 1, -1, -1, 2, 0, 0, 0, -1, -1],
    ![1, -1, 1, 1, 1, 1, 0, 2, 0, 0, 1, 1],
    ![-1, -1, -1, 1, -1, 1, 0, 0, 2, -1, 1, -1],
    ![-1, -1, 1, -1, -1, 1, 0, 0, -1, 2, -1, 1],
    ![0, 0, -1, 1, 1, 1, -1, 1, 1, -1, 2, 1],
    ![0, 0, 1, -1, 1, 1, -1, 1, -1, 1, 1, 2]],
  ![![2, 1, -1, 1, 0, 0, 0, 0, -1, 1, 1, -1],
    ![1, 2, 0, 1, 1, 1, -1, 0, -1, -1, 1, 0],
    ![-1, 0, 2, -1, -1, 1, -1, 0, -1, -1, -1, 0],
    ![1, 1, -1, 2, 1, 1, 1, 1, 0, 0, 0, 1],
    ![0, 1, -1, 1, 2, 0, 0, -1, 1, -1, 1, 1],
    ![0, 1, 1, 1, 0, 2, 0, 1, -1, -1, -1, 1],
    ![0, -1, -1, 1, 0, 0, 2, 1, 1, 1, -1, 1],
    ![0, 0, 0, 1, -1, 1, 1, 2, -1, 1, -1, 1],
    ![-1, -1, -1, 0, 1, -1, 1, -1, 2, -1, 0, 1],
    ![1, -1, -1, 0, -1, -1, 1, 1, -1, 2, 0, -1],
    ![1, 1, -1, 0, 1, -1, -1, -1, 0, 0, 2, -1],
    ![-1, 0, 0, 1, 1, 1, 1, 1, 1, -1, -1, 2]],
  ![![2, 1, 0, -1, 0, 0, 1, 1, 1, -1, -1, 0],
    ![1, 2, 0, 0, -1, 1, 1, 1, -1, 0, 0, 1],
    ![0, 0, 2, 1, 1, -1, 1, 1, 1, 0, 0, 1],
    ![-1, 0, 1, 2, 1, -1, 0, 0, 0, 1, 1, 1],
    ![0, -1, 1, 1, 2, 0, -1, 1, 1, 1, -1, 0],
    ![0, 1, -1, -1, 0, 2, -1, 1, -1, 1, -1, 0],
    ![1, 1, 1, 0, -1, -1, 2, 0, 0, -1, 1, 1],
    ![1, 1, 1, 0, 1, 1, 0, 2, 0, 1, -1, 1],
    ![1, -1, 1, 0, 1, -1, 0, 0, 2, -1, -1, -1],
    ![-1, 0, 0, 1, 1, 1, -1, 1, -1, 2, 0, 1],
    ![-1, 0, 0, 1, -1, -1, 1, -1, -1, 0, 2, 1],
    ![0, 1, 1, 1, 0, 0, 1, 1, -1, 1, 1, 2]],
  ![![2, 1, 0, -1, 1, 1, 0, -1, 0, 1, 0, 1],
    ![1, 2, 1, 0, 1, -1, 1, 0, -1, 0, -1, 0],
    ![0, 1, 2, -1, -1, -1, 0, 1, -1, 1, 0, -1],
    ![-1, 0, -1, 2, 1, -1, 1, 0, 1, -1, -1, 0],
    ![1, 1, -1, 1, 2, 0, 1, -1, 0, 0, -1, 1],
    ![1, -1, -1, -1, 0, 2, -1, -1, 0, 0, 1, 1],
    ![0, 1, 0, 1, 1, -1, 2, 1, 1, 1, 0, 1],
    ![-1, 0, 1, 0, -1, -1, 1, 2, 1, 1, 1, 0],
    ![0, -1, -1, 1, 0, 0, 1, 1, 2, 1, 1, 1],
    ![1, 0, 1, -1, 0, 0, 1, 1, 1, 2, 1, 1],
    ![0, -1, 0, -1, -1, 1, 0, 1, 1, 1, 2, 1],
    ![1, 0, -1, 0, 1, 1, 1, 0, 1, 1, 1, 2]],
  ![![2, 1, 1, 0, 0, 1, -1, 1, 1, 0, 1, 1],
    ![1, 2, -1, -1, 1, 0, -1, 0, 1, -1, 0, 1],
    ![1, -1, 2, 1, -1, 1, 0, 1, 0, 1, 1, 0],
    ![0, -1, 1, 2, 0, -1, 1, 1, 1, 0, 1, -1],
    ![0, 1, -1, 0, 2, -1, 1, 1, 1, 0, -1, 1],
    ![1, 0, 1, -1, -1, 2, 0, 0, -1, 1, -1, 1],
    ![-1, -1, 0, 1, 1, 0, 2, 1, 0, 1, -1, 1],
    ![1, 0, 1, 1, 1, 0, 1, 2, 1, 1, 0, 1],
    ![1, 1, 0, 1, 1, -1, 0, 1, 2, -1, 1, 0],
    ![0, -1, 1, 0, 0, 1, 1, 1, -1, 2, -1, 1],
    ![1, 0, 1, 1, -1, -1, -1, 0, 1, -1, 2, -1],
    ![1, 1, 0, -1, 1, 1, 1, 1, 0, 1, -1, 2]]]

def class18 : Fin 4 → Fin 12 → Fin 12 → ℤ := ![
  ![![2, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1],
    ![0, 2, 0, 1, -1, -1, -1, 0, -1, 0, -1, -1],
    ![0, 0, 2, 1, -1, 1, 1, 0, 1, 0, 1, -1],
    ![0, 1, 1, 2, 0, 1, -1, 1, 0, -1, 0, -1],
    ![0, -1, -1, 0, 2, 1, -1, 1, 0, -1, 0, 1],
    ![0, -1, 1, 1, 1, 2, 0, 1, 1, -1, 1, 0],
    ![0, -1, 1, -1, -1, 0, 2, -1, 1, 1, 1, 0],
    ![1, 0, 0, 1, 1, 1, -1, 2, -1, 0, 1, 1],
    ![-1, -1, 1, 0, 0, 1, 1, -1, 2, -1, 0, -1],
    ![1, 0, 0, -1, -1, -1, 1, 0, -1, 2, 1, 1],
    ![1, -1, 1, 0, 0, 1, 1, 1, 0, 1, 2, 1],
    ![1, -1, -1, -1, 1, 0, 0, 1, -1, 1, 1, 2]],
  ![![2, 0, 0, 0, 1, -1, -1, 1, -1, -1, -1, 1],
    ![0, 2, 0, 0, 1, -1, 1, -1, -1, 1, 1, 1],
    ![0, 0, 2, 0, 1, 1, -1, -1, 1, -1, 1, 1],
    ![0, 0, 0, 2, -1, -1, -1, -1, 1, 1, -1, 1],
    ![1, 1, 1, -1, 2, 0, 0, 0, -1, -1, 1, 1],
    ![-1, -1, 1, -1, 0, 2, 0, 0, 1, -1, 1, -1],
    ![-1, 1, -1, -1, 0, 0, 2, 0, -1, 1, 1, -1],
    ![1, -1, -1, -1, 0, 0, 0, 2, -1, -1, -1, -1],
    ![-1, -1, 1, 1, -1, 1, -1, -1, 2, 0, 0, 0],
    ![-1, 1, -1, 1, -1, -1, 1, -1, 0, 2, 0, 0],
    ![-1, 1, 1, -1, 1, 1, 1, -1, 0, 0, 2, 0],
    ![1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 2]],
  ![![2, 0, 1, -1, -1, 1, 0, 0, 1, 1, -1, -1],
    ![0, 2, -1, 1, -1, 1, 0, 0, 1, 1, 1, 1],
    ![1, -1, 2, 0, 1, 1, 1, 1, 0, 0, -1, -1],
    ![-1, 1, 0, 2, 1, 1, 1, 1, 0, 0, 1, 1],
    ![-1, -1, 1, 1, 2, 0, 1, 1, -1, -1, 0, 0],
    ![1, 1, 1, 1, 0, 2, 1, 1, 1, 1, 0, 0],
    ![0, 0, 1, 1, 1, 1, 2, 0, -1, 1, -1, 1],
    ![0, 0, 1, 1, 1, 1, 0, 2, 1, -1, 1, -1],
    ![1, 1, 0, 0, -1, 1, -1, 1, 2, 0, 1, -1],
    ![1, 1, 0, 0, -1, 1, 1, -1, 0, 2, -1, 1],
    ![-1, 1, -1, 1, 0, 0, -1, 1, 1, -1, 2, -1],
    ![-1, 1, -1, 1, 0, 0, 1, -1, -1, 1, -1, 2]],
  ![![2, 0, 1, 1, 1, 0, 0, 1, 1, 0, -1, 1],
    ![0, 2, 1, 1, 1, 1, 1, 0, 0, 1, 0, -1],
    ![1, 1, 2, 0, 0, 1, -1, -1, 1, 1, -1, 0],
    ![1, 1, 0, 2, 0, 1, 1, 1, -1, -1, -1, 0],
    ![1, 1, 0, 0, 2, -1, 1, 1, 1, 1, 1, 0],
    ![0, 1, 1, 1, -1, 2, 0, -1, -1, 0, -1, -1],
    ![0, 1, -1, 1, 1, 0, 2, 1, -1, 0, 1, -1],
    ![1, 0, -1, 1, 1, -1, 1, 2, 0, -1, 0, 1],
    ![1, 0, 1, -1, 1, -1, -1, 0, 2, 1, 0, 1],
    ![0, 1, 1, -1, 1, 0, 0, -1, 1, 2, 1, -1],
    ![-1, 0, -1, -1, 1, -1, 1, 0, 0, 1, 2, -1],
    ![1, -1, 0, 0, 0, -1, -1, 1, 1, -1, -1, 2]]]

/-- The search of Lemma D.6 at `13/50`: the certificate of the search for the 28 patterns (`class2`,
the entries doubled) at the bound `13/50` and the cap `891/1024 = 3564/4096` exists, with its level
lists, eigenvalue enclosures, Lagrangian discards and signed permutations as `CoverCheck` states
them (the test of the deposit's `c26_levels.py`). -/
def C26CoverCheck : Prop := CoverCheck class2 (13 / 50)

/-- The search of Lemma D.6 at `18/100`: the same for the 4 patterns `class18` at the bound `18/100`
and the cap `891/1024`. -/
def C18CoverCheck : Prop := CoverCheck class18 (18 / 100)

end MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch
