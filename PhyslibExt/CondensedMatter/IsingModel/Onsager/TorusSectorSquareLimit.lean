/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.McCoyWuToeplitzLimit
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.KWSpinFourier
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.RiemannPeriodic2D

/-!

# The torus sector determinant ratios converge (P42-C2b)

PR #74 (`McCoyWuToeplitzLimit`) reduces the torus Pfaffian ratio, signs and spin sectors included,
to two named `Prop`s. This file proves the first of them, `TorusSectorSquareLimit β N q`, for every
`0 < β ≠ β_c` and every `N`, with an explicit common limit `q = tssSquareLimitValue β N`:

`q_N(s) = det (s · 1 - (s - x) R_∞|_{defect})`, `x = tanh β`,

where `R_∞|_{defect}` is the `2N × 2N` restriction of the infinite-volume Kac–Ward resolvent to the
darts of the row path, `R_∞(p, q) = (2π)⁻² ∫∫ e^{-i k·(p - q)} M(k)⁻¹_{p.2, q.2} dk`
(`tssDefectResolvent`, `tssKernel`), and `M(k)` is the `4 × 4` Kac–Ward symbol (`tssSymbol`).

## i. Overview

Fix a sector `(a, b)`, put `Λ = Λ_{ab}(x)`, `A = 1 - Λ`, `R = A⁻¹`, and
`Δ_s = Λ_{ab}(w_s) - Λ`, with `w_s = s` on the row path `γ_N` and `x` elsewhere.

* **Defect darts.** For `N < L` the darts whose edge lies on `γ_N` are the east dart at `(k, 0)`
  and the west dart at `(k + 1, 0)`, `k < N`; they are indexed by `Fin N × Fin 2`
  (`tssDefectEquiv`).
* **Defect identity.** `Δ_s` vanishes off the defect columns and equals `((s - x)/x) Λ` on them,
  and `R Λ = R - 1`, so `x (1 - R Δ_s)|_{defect} = s · 1 - (s - x) R|_{defect}`. With PR #68's
  column-support lemma, `x^{2N} det (1 - Λ_{ab}(w_s)) / det A = det (s - (s - x) R|_{defect})`
  (`tss_detRatio_eq`).
* **Block-circulant inverse.** `A` is block circulant with symbols `M(j)` at the twisted momenta;
  `R(p, q) = L⁻² ∑_j χ_j(q - p) M(j)⁻¹` (`tss_mul_resolvent`), by character orthogonality. On the
  defect darts this is a phase `e^{iπ a n / L}` times a Riemann sum of
  `e^{-i n θ₁} M(θ₁, θ₂)⁻¹` over the grid shifted by `(a/2, b/2)` (`tss_resolvent_defect_entry`).
* **Riemann sums.** `det M(θ) = (1 + x²)² - 2x(1 - x²)(cos θ₁ + cos θ₂) > 0` off `β_c`
  (`ons_symbolDispersion_pos`), so the integrand is continuous and `2π`-periodic, and the Riemann
  sums converge in every sector to the same integral (`tss_tendsto_finiteEntry`, from
  `ons_riemann_periodic_two_shift` on real and imaginary parts). The phase tends to `1`.
* **Determinant.** `det` is continuous on `2N × 2N` matrices, which gives
  `torusSectorSquareLimit_tss`.

As corollaries, `McCoyWuToeplitzIdentity β` and the lattice magnetization above `β_c` now rest
only on `TorusRowThermodynamicLimit β` (P42-C2d) and `McCoyWuSquareRootValue β N q_N` for the
explicit `q_N` (P42-C2c) (`mcCoyWuToeplitzIdentity_of_tss`,
`ising2D_magnetization_eq_yang_of_tss`).

## ii. Conventions

The defect darts, the site `k + e` and direction `0` / `2` of `(k, e)`, and the kernel convention
`R_∞(p, q) = (2π)⁻² ∫∫ e^{-ik·(p-q)} M(k)⁻¹` agree with the P42-C2c file
(`McCoyWuSquareRootValue`), which writes the same kernel as a Fourier coefficient in `θ₁` of a row
symbol. The two definitions are meant to be matched by unfolding in the P42-D wiring.

## iii. Table of contents

- A. The defect darts
- B. The defect identity
- C. The resolvent of a twisted Kac–Ward matrix
- D. Riemann sums of the inverse symbol
- E. The infinite-volume defect resolvent
- F. The defect resolvent converges, and the sector square limit

## iv. References

- E. W. Montroll, R. B. Potts and J. C. Ward, *Correlations and spontaneous magnetization of the
  two-dimensional Ising model*, J. Math. Phys. 4 (1963) 308-322
- B. M. McCoy and T. T. Wu, *The Two-Dimensional Ising Model*, Harvard (1973), Ch. V, X-XI

-/

@[expose] public section

namespace StatMech.Onsager

open Finset Filter Topology StatMech.Ising

/-! ## A. The defect darts -/

section DefectDarts

variable (L : ℕ)

/-- The site of the `i`-th defect dart: `k` for the east dart of the edge `{(k,0),(k+1,0)}` and
`k + 1` for its west dart. -/
def tssDefectPos {N : ℕ} (i : Fin N × Fin 2) : ℕ := i.1.val + i.2.val

/-- The direction of the `i`-th defect dart: east (`0`) or west (`2`). -/
def tssDefectDir {N : ℕ} (i : Fin N × Fin 2) : Fin 4 := if i.2 = 0 then 0 else 2

/-- The `i`-th defect dart: the east dart at `(k, 0)` or the west dart at `(k + 1, 0)`. -/
def tssDefectDart {N : ℕ} (i : Fin N × Fin 2) : ons_Dart L :=
  ((((tssDefectPos i : ℕ) : ZMod L), 0), tssDefectDir i)

variable [Fact (2 < L)]

/-- For `N ≤ L` the row path is exactly the set of its `N` edges. -/
lemma tss_torusRowPath_eq_image {N : ℕ} (hN : N ≤ L) :
    torusRowPath L N = (range N).image (torusRowEdge L) := by
  refine (eq_of_subset_of_card_le (torusRowPath_subset_image L N) ?_)
  rw [card_torusRowPath L hN, card_image_of_injOn, card_range]
  intro j hj k hk hjk
  simp only [coe_range, Set.mem_Iio] at hj hk
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact torusRowEdge_ne_of_lt L h (by omega) hjk
  · exact torusRowEdge_ne_of_lt L h (by omega) hjk.symm

lemma tss_mem_torusRowPath {N k : ℕ} (hN : N ≤ L) (hk : k < N) :
    torusRowEdge L k ∈ torusRowPath L N := by
  rw [tss_torusRowPath_eq_image L hN]
  exact mem_image_of_mem _ (mem_range.mpr hk)

lemma tss_defectDart_mem {N : ℕ} (hN : N ≤ L) (i : Fin N × Fin 2) :
    torusDefectDart L N (tssDefectDart L i) := by
  unfold torusDefectDart
  have hmem := tss_mem_torusRowPath L hN i.1.isLt
  convert hmem using 1
  obtain ⟨k, c⟩ := i
  fin_cases c
  · simp [tssDefectDart, tssDefectPos, tssDefectDir, ons_portEdge, ons_dirStep, torusRowEdge]
  · simp only [tssDefectDart, tssDefectPos, tssDefectDir, ons_portEdge, torusRowEdge]
    simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, ]
    rw [Sym2.eq_swap]
    simp [ons_dirStep]

omit [Fact (2 < L)] in
lemma tss_natCast_inj {m n : ℕ} (hm : m < L) (hn : n < L) (h : (m : ZMod L) = (n : ZMod L)) :
    m = n := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at h

omit [Fact (2 < L)] in
lemma tss_defectDart_injective {N : ℕ} (hN : N < L) :
    Function.Injective (tssDefectDart (N := N) L) := by
  rintro ⟨k, c⟩ ⟨k', c'⟩ h
  simp only [tssDefectDart, Prod.mk.injEq] at h
  obtain ⟨⟨hpos, -⟩, hdir⟩ := h
  have hc : c = c' := by
    fin_cases c <;> fin_cases c' <;> simp_all [tssDefectDir]
  subst hc
  have hk := tss_natCast_inj L (by simp [tssDefectPos]; omega) (by simp [tssDefectPos]; omega) hpos
  simp only [tssDefectPos] at hk
  ext
  · simp only; omega
  · rfl

lemma tss_two_ne_zero : (2 : ZMod L) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod L) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd two_pos h2
  have : 2 < L := Fact.out
  omega

lemma tss_one_ne_zero : (1 : ZMod L) ≠ 0 := by
  have : Fact (1 < L) := ⟨by have : 2 < L := Fact.out; omega⟩
  exact one_ne_zero

lemma tss_defectDart_surj {N : ℕ} (hN : N ≤ L) (d : ons_Dart L) (hd : torusDefectDart L N d) :
    ∃ i : Fin N × Fin 2, tssDefectDart L i = d := by
  unfold torusDefectDart at hd
  rw [tss_torusRowPath_eq_image L hN] at hd
  obtain ⟨k, hk, hke⟩ := mem_image.mp hd
  rw [mem_range] at hk
  have h2 := tss_two_ne_zero L
  have h1 := tss_one_ne_zero L
  obtain ⟨⟨p1, p2⟩, μ⟩ := d
  simp only [torusRowEdge, ons_portEdge] at hke
  fin_cases μ <;> simp only [ons_dirStep] at hke <;>
    rcases Sym2.eq_iff.mp hke with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    simp only [Prod.mk.injEq] at ha hb <;> obtain ⟨ha1, ha2⟩ := ha <;> obtain ⟨hb1, hb2⟩ := hb
  all_goals first
    | (refine ⟨(⟨k, hk⟩, 0), ?_⟩; subst ha1 ha2; simp [tssDefectDart, tssDefectPos, tssDefectDir]
       done)
    | (refine ⟨(⟨k, hk⟩, 1), ?_⟩; subst hb1 hb2; simp [tssDefectDart, tssDefectPos, tssDefectDir]
       done)
    | (exfalso; push_cast at ha1 ha2 hb1 hb2
       first
        | exact h1 (by linear_combination hb2 - ha2)
        | exact h1 (by linear_combination ha2 - hb2)
        | exact h2 (by linear_combination hb1 - ha1))

/-- For `N < L` the defect darts of `γ_N` are indexed by `Fin N × Fin 2`. -/
noncomputable def tssDefectEquiv {N : ℕ} (hN : N < L) :
    Fin N × Fin 2 ≃ {d : ons_Dart L // torusDefectDart L N d} :=
  Equiv.ofBijective (fun i => ⟨tssDefectDart L i, tss_defectDart_mem L hN.le i⟩)
    ⟨fun i j h => tss_defectDart_injective L hN (congrArg Subtype.val h),
      fun d => by
        obtain ⟨i, hi⟩ := tss_defectDart_surj L hN.le d.1 d.2
        exact ⟨i, Subtype.ext hi⟩⟩

lemma tssDefectEquiv_apply {N : ℕ} (hN : N < L) (i : Fin N × Fin 2) :
    ((tssDefectEquiv L hN i : {d : ons_Dart L // torusDefectDart L N d}) : ons_Dart L) =
      tssDefectDart L i := rfl

end DefectDarts

/-! ## B. The defect identity `x (1 - R Δ_s)|_{defect} = s - (s - x) R|_{defect}` -/

section DefectIdentity

variable (L : ℕ) [Fact (2 < L)]

omit [Fact (2 < L)] in
/-- `Δ_s = Λ(w_s) - Λ(x)` is supported on the defect columns, where it is `(s - x) / x` times the
uniform Kac–Ward matrix. -/
lemma tss_torusKW_pathWeight_sub (x s : ℝ) (hx : x ≠ 0) (N : ℕ) (a b : Fin 2)
    (i j : ons_Dart L) :
    (torusKW L (fun e => (torusPathWeight L x s N e : ℂ)) a b -
        torusKW L (fun _ => (x : ℂ)) a b) i j =
      if torusDefectDart L N j then
        ((s - x) / x : ℂ) * torusKW L (fun _ => (x : ℂ)) a b i j else 0 := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  unfold torusDefectDart
  simp only [Matrix.sub_apply, torusKW, ons_KWmatWeightedPhase, ons_KWmatWeighted,
    torusPathWeight]
  split_ifs <;> first | simp | field_simp

/-- **The sector determinant ratio is a defect determinant of fixed size.** For `N < L`,
`x^{2N} det (1 - Λ_{ab}(w_s)) / det (1 - Λ_{ab}(x)) = det (s - (s - x) R_{ab}|_{defect})` with
`R_{ab} = (1 - Λ_{ab}(x))⁻¹`, the defect darts indexed by `Fin N × Fin 2`. -/
theorem tss_detRatio_eq (β s : ℝ) (hβ : 0 < β) (hc : β ≠ ons_betaC) (N : ℕ) (hN : N < L)
    (a b : Fin 2) :
    torusSectorDetRatio β N a b s L =
      ((s : ℂ) • (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) -
        ((s - Real.tanh β : ℝ) : ℂ) • Matrix.of (fun i j =>
          (1 - torusKW L (fun _ => (Real.tanh β : ℂ)) a b)⁻¹
            (tssDefectDart L i) (tssDefectDart L j))).det := by
  have hL : 2 < L := Fact.out
  set x := Real.tanh β with hxdef
  have hx : x ≠ 0 := (tanh_pos_of_pos hβ).ne'
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  set Λx := torusKW L (fun _ => (x : ℂ)) a b with hΛx
  set Λs := torusKW L (fun e => (torusPathWeight L x s N e : ℂ)) a b with hΛs
  set A := 1 - Λx with hAdef
  have hA : A.det ≠ 0 := det_one_sub_torusKW_const_ne_zero L hβ.le hc a b
  have hU : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hΔ : ∀ p q, torusDefectDart L N q → (Λs - Λx) p q = ((s - x) / x : ℂ) * Λx p q := by
    intro p q hq
    rw [hΛs, hΛx, tss_torusKW_pathWeight_sub L x s hx N a b]; simp [hq]
  have hcol : ∀ p q, ¬ torusDefectDart L N q → (Λs - Λx) p q = 0 := by
    intro p q hq
    rw [hΛs, hΛx, tss_torusKW_pathWeight_sub L x s hx N a b]; simp [hq]
  have hdet := det_sub_of_colSupported A (Λs - Λx) (torusDefectDart L N) hA hcol
  have hAΔ : A - (Λs - Λx) = 1 - Λs := by rw [hAdef]; abel
  rw [hAΔ] at hdet
  have hAΛ : A⁻¹ * Λx = A⁻¹ - 1 := by
    have : Λx = 1 - A := by rw [hAdef]; abel
    rw [this, Matrix.mul_sub, Matrix.mul_one, Matrix.nonsing_inv_mul _ hU]
  have hentry : ∀ p q, torusDefectDart L N q →
      (A⁻¹ * (Λs - Λx)) p q = ((s - x) / x : ℂ) * (A⁻¹ p q - (1 : Matrix _ _ ℂ) p q) := by
    intro p q hq
    rw [Matrix.mul_apply]
    simp_rw [hΔ _ q hq]
    have : (∑ k, A⁻¹ p k * (((s - x) / x : ℂ) * Λx k q)) =
        ((s - x) / x : ℂ) * (A⁻¹ * Λx) p q := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, hAΛ, Matrix.sub_apply]
  set B := Matrix.toSquareBlockProp (1 - A⁻¹ * (Λs - Λx)) (torusDefectDart L N) with hB
  have hmat : ((s : ℂ) • (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) -
      ((s - x : ℝ) : ℂ) • Matrix.of (fun i j => A⁻¹ (tssDefectDart L i) (tssDefectDart L j))) =
      (x : ℂ) • B.submatrix (tssDefectEquiv L hN) (tssDefectEquiv L hN) := by
    ext i j
    have hj : torusDefectDart L N (tssDefectDart L j) := tss_defectDart_mem L hN.le j
    have hone : (1 : Matrix (ons_Dart L) (ons_Dart L) ℂ) (tssDefectDart L i) (tssDefectDart L j)
        = (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) i j := by
      by_cases hij : i = j
      · subst hij; simp
      · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne
          (fun h => hij (tss_defectDart_injective L hN h))]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.submatrix_apply,
      smul_eq_mul, hB, Matrix.toSquareBlockProp, Matrix.toBlock_apply]
    rw [tssDefectEquiv_apply, tssDefectEquiv_apply, hentry _ _ hj, hone]
    push_cast
    field_simp
    ring
  have hcard : Fintype.card (Fin N × Fin 2) = 2 * N := by simp [mul_comm]
  simp only [torusSectorDetRatio, hL, dite_true]
  rw [← hxdef, hdet, hmat, Matrix.det_smul, Matrix.det_submatrix_equiv_self, hcard,
    mul_div_assoc, mul_div_cancel_left₀ _ hA]

end DefectIdentity

/-! ## C. The resolvent of a twisted Kac–Ward matrix -/

section Resolvent

variable (L : ℕ) [NeZero L]

/-- The exponent `g₁ j₁ + g₂ j₂` of the character `j` at the lattice vector `g`. -/
def tssChiExp (j g : ZMod L × ZMod L) : ℕ := g.1.val * j.1.val + g.2.val * j.2.val

variable {L}

omit [NeZero L] in
lemma tss_pow_mod {root : ℂ} (hroot : root ^ L = 1) (n : ℕ) : root ^ n = root ^ (n % L) := by
  conv_lhs => rw [← Nat.mod_add_div n L]
  rw [pow_add, pow_mul, hroot, one_pow, mul_one]

lemma tss_pow_val_add_mul {root : ℂ} (hroot : root ^ L = 1) (g h : ZMod L) (m : ℕ) :
    root ^ ((g + h).val * m) = root ^ (g.val * m) * root ^ (h.val * m) := by
  rw [← pow_add, ← add_mul, tss_pow_mod hroot ((g + h).val * m),
    tss_pow_mod hroot ((g.val + h.val) * m), ZMod.val_add, Nat.mod_mul_mod]

lemma tss_chi_add {root : ℂ} (hroot : root ^ L = 1) (j g h : ZMod L × ZMod L) :
    root ^ tssChiExp L j (g + h) = root ^ tssChiExp L j g * root ^ tssChiExp L j h := by
  unfold tssChiExp
  simp only [Prod.fst_add, Prod.snd_add, pow_add, tss_pow_val_add_mul hroot]
  ring

lemma tss_sum_pow_val {root : ℂ} (hroot : IsPrimitiveRoot root L) (g : ZMod L) :
    (∑ j : ZMod L, root ^ (g.val * j.val)) = if g = 0 then (L : ℂ) else 0 := by
  have hL1 : root ^ L = 1 := hroot.pow_eq_one
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  change (∑ j : Fin (q + 1), root ^ (g.val * j.val)) = _
  rw [Fin.sum_univ_eq_sum_range (fun m => root ^ (g.val * m))]
  simp_rw [pow_mul]
  split_ifs with hg
  · subst hg; simp
  · have hpos : 0 < g.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero g).mpr hg)
    have hne : root ^ g.val ≠ 1 := hroot.pow_ne_one_of_pos_of_lt hpos.ne' (ZMod.val_lt g)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hL1, one_pow, sub_self, zero_div]

lemma tss_sum_chi {root : ℂ} (hroot : IsPrimitiveRoot root L) (g : ZMod L × ZMod L) :
    (∑ j : ZMod L × ZMod L, root ^ tssChiExp L j g) = if g = 0 then (L : ℂ) ^ 2 else 0 := by
  unfold tssChiExp
  rw [Fintype.sum_prod_type]
  simp_rw [pow_add, ← Finset.mul_sum, ← Finset.sum_mul, tss_sum_pow_val hroot]
  rcases g with ⟨g1, g2⟩
  by_cases h1 : g1 = 0 <;> by_cases h2 : g2 = 0 <;> simp [h1, h2, sq]

omit [NeZero L] in
/-- `1 - Λ(x, u, v)` as a block-circulant matrix. -/
lemma tss_one_sub_KWmatPhase_eq_blockCirc (x omega u v : ℂ) :
    (1 - ons_KWmatPhase L x omega u v) =
      ons_blockCirculant2D L 4
        (fun g => (if g = 0 then (1 : Matrix (Fin 4) (Fin 4) ℂ) else 0) -
          ons_KWblockPhase L x omega u v g) := by
  rw [ons_KWmatPhase_eq_blockCirc]
  ext p q
  simp only [Matrix.sub_apply]
  show (1 : Matrix (ons_Dart L) (ons_Dart L) ℂ) p q -
      ons_blockCirculant2D L 4 (ons_KWblockPhase L x omega u v) p q =
    ons_blockCirculant2D L 4
      (fun g => (if g = 0 then (1 : Matrix (Fin 4) (Fin 4) ℂ) else 0) -
        ons_KWblockPhase L x omega u v g) p q
  unfold ons_blockCirculant2D
  simp only [Matrix.sub_apply]
  congr 1
  rw [Matrix.one_apply]
  by_cases hpq : p = q
  · subst p
    simp
  · rw [ite_eq_right hpq]
    by_cases hg : (p.1.1 - q.1.1, p.1.2 - q.1.2) = 0
    · rw [ite_eq_left hg, Matrix.one_apply]
      have hdir : p.2 ≠ q.2 := by
        intro hdir
        apply hpq
        apply Prod.ext
        · apply Prod.ext
          · exact sub_eq_zero.mp (congrArg Prod.fst hg)
          · exact sub_eq_zero.mp (congrArg Prod.snd hg)
        · exact hdir
      rw [ite_eq_right hdir]
    · rw [ite_eq_right hg]
      simp

variable (L)

/-- The candidate resolvent: `R(p, q) = L⁻² ∑_j χ_j(q - p) M(j)⁻¹_{p.2, q.2}`, with `M(j)` the
`4 × 4` symbol at the twisted momenta `(u ω^{j₁}, v ω^{j₂})`. -/
noncomputable def tssResolvent (x omega u v root : ℂ) : Matrix (ons_Dart L) (ons_Dart L) ℂ :=
  fun p q => ((L : ℂ) ^ 2)⁻¹ * ∑ j : ZMod L × ZMod L,
    root ^ tssChiExp L j (q.1 - p.1) *
      (ons_KWsymbolMat x omega (u * root ^ j.1.val) (v * root ^ j.2.val))⁻¹ p.2 q.2

variable {L}

/-- **The block-circulant inverse.** If every symbol `M(j)` is invertible, `tssResolvent` is a
right inverse of `1 - Λ(x, u, v)`. -/
theorem tss_mul_resolvent [Fact (1 < L)] (x omega u v root : ℂ) (homega : omega ^ 2 = Complex.I)
    (hroot : IsPrimitiveRoot root L) (hu : u ≠ 0) (hv : v ≠ 0)
    (hdet : ∀ j : ZMod L × ZMod L,
      (ons_KWsymbolMat x omega (u * root ^ j.1.val) (v * root ^ j.2.val)).det ≠ 0) :
    (1 - ons_KWmatPhase L x omega u v) * tssResolvent L x omega u v root = 1 := by
  have hL1 : root ^ L = 1 := hroot.pow_eq_one
  set B : ZMod L × ZMod L → Matrix (Fin 4) (Fin 4) ℂ :=
    fun g => (if g = 0 then (1 : Matrix (Fin 4) (Fin 4) ℂ) else 0) -
      ons_KWblockPhase L x omega u v g with hB
  set M : ZMod L × ZMod L → Matrix (Fin 4) (Fin 4) ℂ :=
    fun j => ons_KWsymbolMat x omega (u * root ^ j.1.val) (v * root ^ j.2.val) with hM
  have hsym : ∀ j, ons_blockSymbol2D L 4 root B j = M j := fun j =>
    ons_KWblockPhaseSymbol_eq L x omega u v root homega hroot hu hv j
  have hMM : ∀ j, M j * (M j)⁻¹ = 1 := fun j =>
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet j))
  rw [tss_one_sub_KWmatPhase_eq_blockCirc]
  ext p r
  rw [Matrix.mul_apply]
  have hstep : ∀ j : ZMod L × ZMod L,
      (∑ q : ons_Dart L, ons_blockCirculant2D L 4 B p q *
        (root ^ tssChiExp L j (r.1 - q.1) * (M j)⁻¹ q.2 r.2)) =
        root ^ tssChiExp L j (r.1 - p.1) * (M j * (M j)⁻¹) p.2 r.2 := by
    intro j
    rw [Matrix.mul_apply, ← hsym j, Fintype.sum_prod_type,
      ← (Equiv.subLeft p.1).sum_comp]
    simp only [ons_blockSymbol2D, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, Equiv.subLeft_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
    have hk : (p.1.1 - (p.1 - k).1, p.1.2 - (p.1 - k).2) = k := by
      ext <;> simp
    have hchi : root ^ tssChiExp L j (r.1 - (p.1 - k)) =
        root ^ tssChiExp L j (r.1 - p.1) * root ^ tssChiExp L j k := by
      rw [← tss_chi_add hL1]
      congr 2
      abel
    have hbc : ons_blockCirculant2D L 4 B p (p.1 - k, c) = B k p.2 c := by
      change B (p.1.1 - (p.1 - k).1, p.1.2 - (p.1 - k).2) p.2 c = _
      rw [hk]
    rw [hbc, hchi]
    unfold tssChiExp
    ring
  have hexp : ∀ q : ons_Dart L,
      ons_blockCirculant2D L 4 B p q * tssResolvent L x omega u v root q r =
        ((L : ℂ) ^ 2)⁻¹ * ∑ j : ZMod L × ZMod L, ons_blockCirculant2D L 4 B p q *
          (root ^ tssChiExp L j (r.1 - q.1) * (M j)⁻¹ q.2 r.2) := by
    intro q
    rw [tssResolvent, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun q _ => hexp q, ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_congr rfl fun j _ => hstep j]
  simp only [hMM]
  rw [← Finset.sum_mul, tss_sum_chi hroot]
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  by_cases hpr : p = r
  · subst hpr
    simp [hL0]
  · rw [Matrix.one_apply_ne hpr]
    by_cases hpos : r.1 - p.1 = 0
    · have hdir : p.2 ≠ r.2 := fun h => hpr (Prod.ext (sub_eq_zero.mp hpos).symm h)
      rw [Matrix.one_apply_ne hdir]
      simp
    · simp [hpos]

end Resolvent

/-! ## D. Riemann sums of the inverse symbol -/

section Riemann

open MeasureTheory

/-- A continuous complex function integrates as its real and imaginary parts. -/
lemma tss_integral_eq_re_im {f : ℝ → ℂ} (hf : Continuous f) (a b : ℝ) :
    (∫ t in a..b, f t) =
      ((∫ t in a..b, (f t).re : ℝ) : ℂ) + ((∫ t in a..b, (f t).im : ℝ) : ℂ) * Complex.I := by
  have hre : Continuous fun t => ((f t).re : ℂ) :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp hf)
  have him : Continuous fun t => ((f t).im : ℂ) :=
    Complex.continuous_ofReal.comp (Complex.continuous_im.comp hf)
  have hfun : (fun t => f t) = fun t => ((f t).re : ℂ) + ((f t).im : ℂ) * Complex.I :=
    funext fun t => (Complex.re_add_im _).symm
  rw [hfun, intervalIntegral.integral_add (f := fun t => ((f t).re : ℂ))
    (g := fun t => ((f t).im : ℂ) * Complex.I) (hre.intervalIntegrable _ _)
    ((him.mul continuous_const).intervalIntegrable _ _), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]

/-- The same for an iterated integral of a jointly continuous function. -/
lemma tss_integral₂_eq_re_im {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F))
    (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, F x y) =
      ((∫ x in a..b, ∫ y in c..d, (F x y).re : ℝ) : ℂ) +
        ((∫ x in a..b, ∫ y in c..d, (F x y).im : ℝ) : ℂ) * Complex.I := by
  have hFy : ∀ x, Continuous (F x) := fun x => hF.comp (Continuous.prodMk_right x)
  have hre : Continuous (Function.uncurry fun x y => (F x y).re) :=
    Complex.continuous_re.comp hF
  have him : Continuous (Function.uncurry fun x y => (F x y).im) :=
    Complex.continuous_im.comp hF
  have g1 : Continuous fun x => ∫ y in c..d, (F x y).re :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hre c d
  have g2 : Continuous fun x => ∫ y in c..d, (F x y).im :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' him c d
  have hinner : ∀ x, (∫ y in c..d, F x y) =
      ((∫ y in c..d, (F x y).re : ℝ) : ℂ) + ((∫ y in c..d, (F x y).im : ℝ) : ℂ) * Complex.I :=
    fun x => tss_integral_eq_re_im (hFy x) c d
  simp_rw [hinner]
  have hG : Continuous fun x => ((∫ y in c..d, (F x y).re : ℝ) : ℂ) +
      ((∫ y in c..d, (F x y).im : ℝ) : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp g1).add
      ((Complex.continuous_ofReal.comp g2).mul continuous_const)
  rw [tss_integral_eq_re_im hG]
  simp

/-- **Complex Riemann sums on shifted grids.** -/
lemma tss_riemann_complex (F : ℝ → ℝ → ℂ) (hF : Continuous (Function.uncurry F))
    (hper : ∀ y, Function.Periodic (fun x => F x y) (2 * Real.pi))
    (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => ((n : ℂ) ^ 2)⁻¹ *
        ∑ i ∈ range n, ∑ j ∈ range n,
          F (2 * Real.pi * (i + s) / n) (2 * Real.pi * (j + t) / n))
      atTop (𝓝 (((2 * Real.pi : ℂ) ^ 2)⁻¹ *
        ∫ x in (0)..(2 * Real.pi), ∫ y in (0)..(2 * Real.pi), F x y)) := by
  have hre := ons_riemann_periodic_two_shift (fun x y => (F x y).re)
    (Complex.continuous_re.comp hF)
    (fun y x => by have h := hper y x; simp only at h ⊢; rw [h]) s t hs ht
  have him := ons_riemann_periodic_two_shift (fun x y => (F x y).im)
    (Complex.continuous_im.comp hF)
    (fun y x => by have h := hper y x; simp only at h ⊢; rw [h]) s t hs ht
  have hlim := ((Complex.continuous_ofReal.tendsto _).comp hre).add
    (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)
  have hlim2 := hlim.const_mul (((2 * Real.pi : ℂ) ^ 2)⁻¹)
  rw [tss_integral₂_eq_re_im hF]
  refine hlim2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [Function.comp_apply]
  have hsum : (∑ i ∈ range n, ∑ j ∈ range n,
      F (2 * Real.pi * (i + s) / n) (2 * Real.pi * (j + t) / n)) =
      ((∑ i ∈ range n, ∑ j ∈ range n,
        (F (2 * Real.pi * (i + s) / n) (2 * Real.pi * (j + t) / n)).re : ℝ) : ℂ) +
      ((∑ i ∈ range n, ∑ j ∈ range n,
        (F (2 * Real.pi * (i + s) / n) (2 * Real.pi * (j + t) / n)).im : ℝ) : ℂ) *
          Complex.I := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (Complex.re_add_im _).symm
  rw [hsum]
  push_cast
  field_simp

end Riemann

/-! ## E. The infinite-volume defect resolvent -/

section Kernel

variable (β : ℝ)

/-- The `4 × 4` Kac–Ward symbol `M(θ₁, θ₂)` at `x = tanh β`. -/
noncomputable def tssSymbol (θ₁ θ₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ons_KWsymbolMat (Real.tanh β : ℂ) ons_turnRoot (Complex.exp (θ₁ * Complex.I))
    (Complex.exp (θ₂ * Complex.I))

/-- **The infinite-volume resolvent kernel** between darts of directions `μ, ν` at horizontal
separation `n`: `(2π)⁻¹ ∫ e^{-i n θ₁} [(2π)⁻¹ ∫ M(θ₁, θ₂)⁻¹_{μν} dθ₂] dθ₁`. -/
noncomputable def tssKernel (n : ℤ) (μ ν : Fin 4) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ θ₁ in (0)..(2 * Real.pi),
    Complex.exp (-(n * θ₁ * Complex.I)) *
      ((2 * Real.pi : ℂ)⁻¹ * ∫ θ₂ in (0)..(2 * Real.pi), (tssSymbol β θ₁ θ₂)⁻¹ μ ν)

/-- The infinite-volume resolvent restricted to the `2N` defect darts of `γ_N`. -/
noncomputable def tssDefectResolvent (N : ℕ) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  Matrix.of fun i j =>
    tssKernel β ((tssDefectPos i : ℤ) - tssDefectPos j) (tssDefectDir i) (tssDefectDir j)

/-- **The common limit** `q_N(s) = det (s - (s - x) R_∞|_{defect})`. -/
noncomputable def tssSquareLimitValue (N : ℕ) (s : ℝ) : ℂ :=
  ((s : ℂ) • (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) -
    ((s - Real.tanh β : ℝ) : ℂ) • tssDefectResolvent β N).det

lemma tss_exp_add_inv (θ : ℝ) :
    Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹ =
      2 * (Real.cos θ : ℂ) := by
  rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.two_cos]
  congr 2
  ring

lemma tss_det_symbol (θ₁ θ₂ : ℝ) :
    (tssSymbol β θ₁ θ₂).det = (ons_symbolDispersion β θ₁ θ₂ : ℂ) := by
  rw [tssSymbol, ons_symbol_det_z _ _ _ _ ons_turnRoot_sq (Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _)]
  have h := tss_exp_add_inv θ₁
  have h' := tss_exp_add_inv θ₂
  unfold ons_symbolDispersion
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  linear_combination (-(Real.tanh β : ℂ) * (1 - (Real.tanh β : ℂ) ^ 2)) * (h + h')

variable {β}

lemma tss_det_symbol_ne_zero (hβ : 0 ≤ β) (hc : β ≠ ons_betaC) (θ₁ θ₂ : ℝ) :
    (tssSymbol β θ₁ θ₂).det ≠ 0 := by
  rw [tss_det_symbol]
  exact_mod_cast (ons_symbolDispersion_pos β hβ hc θ₁ θ₂).ne'

variable (β)

lemma tss_continuous_symbol :
    Continuous fun p : ℝ × ℝ => tssSymbol β p.1 p.2 := by
  refine continuous_pi fun μ => continuous_pi fun ν => ?_
  have he : ∀ t : ℝ, (Complex.exp (t * Complex.I))⁻¹ = Complex.exp (-(t * Complex.I)) :=
    fun t => (Complex.exp_neg _).symm
  fin_cases μ <;> fin_cases ν <;>
    simp only [tssSymbol, ons_KWsymbolMat, he, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.empty_val', Matrix.cons_val_fin_one] <;> fun_prop

variable {β}

lemma tss_continuous_symbol_inv (hβ : 0 ≤ β) (hc : β ≠ ons_betaC) (μ ν : Fin 4) :
    Continuous fun p : ℝ × ℝ => (tssSymbol β p.1 p.2)⁻¹ μ ν := by
  have hS := tss_continuous_symbol β
  have hfun : (fun p : ℝ × ℝ => (tssSymbol β p.1 p.2)⁻¹ μ ν) =
      fun p => ((tssSymbol β p.1 p.2).det)⁻¹ * (tssSymbol β p.1 p.2).adjugate μ ν := by
    funext p
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [hfun]
  exact (hS.matrix_det.inv₀ fun p => tss_det_symbol_ne_zero hβ hc p.1 p.2).mul
    (hS.matrix_adjugate.matrix_elem μ ν)

/-- The integrand `e^{-i n θ₁} M(θ₁, θ₂)⁻¹_{μν}`. -/
noncomputable def tssIntegrand (β : ℝ) (n : ℤ) (μ ν : Fin 4) (θ₁ θ₂ : ℝ) : ℂ :=
  Complex.exp (-(n * θ₁ * Complex.I)) * (tssSymbol β θ₁ θ₂)⁻¹ μ ν

lemma tss_continuous_integrand (hβ : 0 ≤ β) (hc : β ≠ ons_betaC) (n : ℤ) (μ ν : Fin 4) :
    Continuous (Function.uncurry (tssIntegrand β n μ ν)) := by
  have h := tss_continuous_symbol_inv hβ hc μ ν
  unfold tssIntegrand
  exact (by fun_prop : Continuous fun p : ℝ × ℝ => Complex.exp (-(n * p.1 * Complex.I))).mul h

lemma tss_periodic_integrand (n : ℤ) (μ ν : Fin 4) (θ₂ : ℝ) :
    Function.Periodic (fun θ₁ => tssIntegrand β n μ ν θ₁ θ₂) (2 * Real.pi) := by
  intro θ₁
  have h1 : Complex.exp (((θ₁ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ₁ : ℂ) * Complex.I) := by
    rw [show (((θ₁ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      (θ₁ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring]
    exact Complex.exp_periodic _
  have h2 : Complex.exp (-(n * ((θ₁ + 2 * Real.pi : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(n * (θ₁ : ℂ) * Complex.I)) := by
    rw [show -(n * ((θ₁ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      -(n * (θ₁ : ℂ) * Complex.I) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [tssIntegrand, tssSymbol, h1, h2]

lemma tss_kernel_eq (n : ℤ) (μ ν : Fin 4) :
    tssKernel β n μ ν = ((2 * Real.pi : ℂ) ^ 2)⁻¹ *
      ∫ θ₁ in (0)..(2 * Real.pi), ∫ θ₂ in (0)..(2 * Real.pi), tssIntegrand β n μ ν θ₁ θ₂ := by
  unfold tssKernel tssIntegrand
  simp_rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm _ ((2 * Real.pi : ℂ)⁻¹),
    mul_assoc, intervalIntegral.integral_const_mul]
  ring

end Kernel


/-! ## F. The defect resolvent converges, and the sector square limit -/

section Limit

variable {β : ℝ}

lemma tss_sum_zmod_prod (L : ℕ) [NeZero L] (F : ℕ → ℕ → ℂ) :
    (∑ j : ZMod L × ZMod L, F j.1.val j.2.val) =
      ∑ i ∈ range L, ∑ j ∈ range L, F i j := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  change (∑ j : Fin (q + 1) × Fin (q + 1), F j.1.val j.2.val) = _
  rw [Fintype.sum_prod_type, Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (q + 1), F i j.val)]
  exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (F i) _

lemma tss_spaceRoot_pow_intCast (L : ℕ) [NeZero L] (m : ℤ) (t : ℕ) :
    ons_spaceRoot L ^ (((m : ZMod L)).val * t) =
      Complex.exp (((2 * Real.pi * m * t / L : ℝ) : ℂ) * Complex.I) := by
  rw [ons_spaceRoot_pow, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(m / (L : ℤ)) * t, ?_⟩
  have hv : ((((m : ZMod L)).val : ℕ) : ℤ) = m - L * (m / L) := by
    rw [ZMod.val_intCast, Int.emod_def]
  have hv' : ((((m : ZMod L)).val : ℕ) : ℂ) = (m : ℂ) - L * ((m / L : ℤ) : ℂ) := by
    exact_mod_cast hv
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  push_cast
  rw [hv']
  field_simp
  ring

/-- The twisted symbol at the shifted momenta is the Kac–Ward symbol `M(θ₁, θ₂)`. -/
lemma tss_symbol_shift (L : ℕ) (a b : Fin 2) (m₁ m₂ : ℕ) :
    ons_KWsymbolMat (Real.tanh β : ℂ) ons_turnRoot
        (ons_spinPhase L a * ons_spaceRoot L ^ m₁) (ons_spinPhase L b * ons_spaceRoot L ^ m₂) =
      tssSymbol β (2 * Real.pi * (m₁ + (a.val : ℝ) / 2) / L)
        (2 * Real.pi * (m₂ + (b.val : ℝ) / 2) / L) := by
  rw [ons_spinPhase_mul_spaceRoot_pow, ons_spinPhase_mul_spaceRoot_pow, tssSymbol, mul_comm,
    mul_comm Complex.I]

/-- The finite-`L` defect resolvent entry, as a phase times a Riemann sum of the integrand. -/
noncomputable def tssFiniteEntry (β : ℝ) (N : ℕ) (a b : Fin 2) (L : ℕ)
    (i j : Fin N × Fin 2) : ℂ :=
  Complex.exp (((Real.pi * a.val * (((tssDefectPos i : ℤ) - tssDefectPos j : ℤ) : ℝ) / L : ℝ) :
      ℂ) * Complex.I) *
    (((L : ℂ) ^ 2)⁻¹ * ∑ m₁ ∈ range L, ∑ m₂ ∈ range L,
      tssIntegrand β ((tssDefectPos i : ℤ) - tssDefectPos j) (tssDefectDir i) (tssDefectDir j)
        (2 * Real.pi * (m₁ + (a.val : ℝ) / 2) / L) (2 * Real.pi * (m₂ + (b.val : ℝ) / 2) / L))

/-- **The resolvent on the defect darts, exactly.** -/
theorem tss_resolvent_defect_entry (L : ℕ) [Fact (2 < L)] (hβ : 0 ≤ β) (hc : β ≠ ons_betaC)
    (N : ℕ) (a b : Fin 2) (i j : Fin N × Fin 2) :
    (1 - torusKW L (fun _ => (Real.tanh β : ℂ)) a b)⁻¹ (tssDefectDart L i) (tssDefectDart L j) =
      tssFiniteEntry β N a b L i j := by
  have hL : 2 < L := Fact.out
  have : NeZero L := ⟨by omega⟩
  have : Fact (1 < L) := ⟨by omega⟩
  have hroot := ons_spaceRoot_primitive L (NeZero.ne L)
  have hdet : ∀ k : ZMod L × ZMod L,
      (ons_KWsymbolMat (Real.tanh β : ℂ) ons_turnRoot
        (ons_spinPhase L a * ons_spaceRoot L ^ k.1.val)
        (ons_spinPhase L b * ons_spaceRoot L ^ k.2.val)).det ≠ 0 := by
    intro k
    rw [tss_symbol_shift]
    exact tss_det_symbol_ne_zero hβ hc _ _
  have hinv := Matrix.inv_eq_right_inv (tss_mul_resolvent (Real.tanh β : ℂ) ons_turnRoot
    (ons_spinPhase L a) (ons_spinPhase L b) (ons_spaceRoot L) ons_turnRoot_sq hroot
    (ons_spinPhase_ne_zero L a) (ons_spinPhase_ne_zero L b) hdet)
  rw [torusKW, ons_KWmatWeightedPhase_const, hinv]
  set n : ℤ := (tssDefectPos i : ℤ) - tssDefectPos j with hn
  have hdiff : (tssDefectDart L j).1 - (tssDefectDart L i).1 = (((-n : ℤ) : ZMod L), 0) := by
    simp only [tssDefectDart, Prod.mk_sub_mk, sub_self, hn]
    push_cast
    ring_nf
  simp only [tssResolvent, hdiff, tssChiExp, ZMod.val_zero, zero_mul, add_zero]
  have hterm : ∀ m₁ m₂ : ℕ, ons_spaceRoot L ^ (((-n : ℤ) : ZMod L).val * m₁) *
      (ons_KWsymbolMat (Real.tanh β : ℂ) ons_turnRoot
        (ons_spinPhase L a * ons_spaceRoot L ^ m₁)
        (ons_spinPhase L b * ons_spaceRoot L ^ m₂))⁻¹
        (tssDefectDart L i).2 (tssDefectDart L j).2 =
      Complex.exp (((Real.pi * a.val * (n : ℝ) / L : ℝ) : ℂ) * Complex.I) *
        tssIntegrand β n (tssDefectDir i) (tssDefectDir j)
          (2 * Real.pi * (m₁ + (a.val : ℝ) / 2) / L)
          (2 * Real.pi * (m₂ + (b.val : ℝ) / 2) / L) := by
    intro m₁ m₂
    have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
    have harg : ((2 * Real.pi * ((-n : ℤ) : ℝ) * (m₁ : ℝ) / L : ℝ) : ℂ) * Complex.I =
        ((Real.pi * a.val * (n : ℝ) / L : ℝ) : ℂ) * Complex.I +
          -((n : ℂ) * ((2 * Real.pi * (m₁ + (a.val : ℝ) / 2) / L : ℝ) : ℂ) * Complex.I) := by
      push_cast
      field_simp
      ring
    rw [tss_spaceRoot_pow_intCast, tss_symbol_shift, tssIntegrand, harg, Complex.exp_add,
      mul_assoc]
    rfl
  rw [tss_sum_zmod_prod L (fun m₁ m₂ => ons_spaceRoot L ^ (((-n : ℤ) : ZMod L).val * m₁) *
      (ons_KWsymbolMat (Real.tanh β : ℂ) ons_turnRoot
        (ons_spinPhase L a * ons_spaceRoot L ^ m₁)
        (ons_spinPhase L b * ons_spaceRoot L ^ m₂))⁻¹
        (tssDefectDart L i).2 (tssDefectDart L j).2)]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [tssFiniteEntry, ← hn]
  ring

/-- **Each defect resolvent entry converges** to the infinite-volume kernel, in every sector. -/
theorem tss_tendsto_finiteEntry (hβ : 0 ≤ β) (hc : β ≠ ons_betaC) (N : ℕ) (a b : Fin 2)
    (i j : Fin N × Fin 2) :
    Tendsto (fun L => tssFiniteEntry β N a b L i j) atTop (𝓝 (tssDefectResolvent β N i j)) := by
  set n : ℤ := (tssDefectPos i : ℤ) - tssDefectPos j with hn
  have hct : Continuous fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) := by fun_prop
  have hphase : Tendsto ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ∘
      fun L : ℕ => (Real.pi * a.val * (n : ℝ) / L : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun L : ℕ => (Real.pi * a.val * (n : ℝ) / L : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h1 := (hct.tendsto 0).comp h0
    rwa [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h1
  have ha : (a.val : ℝ) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    have ha1 : a.val ≤ 1 := Nat.lt_succ_iff.mp a.isLt
    have ha2 : (a.val : ℝ) ≤ 1 := by exact_mod_cast ha1
    exact ⟨by positivity, by linarith⟩
  have hb : (b.val : ℝ) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    have hb1 : b.val ≤ 1 := Nat.lt_succ_iff.mp b.isLt
    have hb2 : (b.val : ℝ) ≤ 1 := by exact_mod_cast hb1
    exact ⟨by positivity, by linarith⟩
  have hR := tss_riemann_complex (tssIntegrand β n (tssDefectDir i) (tssDefectDir j))
    (tss_continuous_integrand hβ hc n _ _) (tss_periodic_integrand n _ _) _ _ ha hb
  have hlim := hphase.mul hR
  rw [one_mul, ← tss_kernel_eq] at hlim
  exact hlim

/-- The finite-`L` defect resolvent matrix. -/
noncomputable def tssFiniteResolvent (β : ℝ) (N : ℕ) (a b : Fin 2) (L : ℕ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  Matrix.of fun i j => tssFiniteEntry β N a b L i j

/-- **P42-C2b: the torus sector square limit holds**, with the explicit common limit
`q_N(s) = det (s - (s - x) R_∞|_{defect})`, for every `0 < β ≠ β_c` and every `N`. -/
theorem torusSectorSquareLimit_tss (hβ : 0 < β) (hc : β ≠ ons_betaC) (N : ℕ) :
    TorusSectorSquareLimit β N (tssSquareLimitValue β N) := by
  intro a b s
  have hE : Tendsto (tssFiniteResolvent β N a b) atTop (𝓝 (tssDefectResolvent β N)) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      tss_tendsto_finiteEntry hβ.le hc N a b i j
  have hcont : Continuous fun R : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ =>
      ((s : ℂ) • (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) -
        ((s - Real.tanh β : ℝ) : ℂ) • R).det := by
    have h' : Continuous fun R : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ =>
        (s : ℂ) • (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) -
          ((s - Real.tanh β : ℝ) : ℂ) • R :=
      continuous_const.sub (continuous_const_smul _)
    exact h'.matrix_det
  refine ((hcont.tendsto _).comp hE).congr' ?_
  filter_upwards [eventually_gt_atTop (N + 2)] with L hL
  have : Fact (2 < L) := ⟨by omega⟩
  rw [tss_detRatio_eq L β s hβ hc N (by omega) a b]
  simp only [Function.comp_apply]
  congr 3
  ext i j
  rw [tssFiniteResolvent, Matrix.of_apply, Matrix.of_apply,
    tss_resolvent_defect_entry L hβ.le hc N a b i j]

/-- With the sector square limit discharged, the McCoy–Wu identity needs only the torus
thermodynamic limit and the MPW value of the explicit `q_N`. -/
theorem mcCoyWuToeplitzIdentity_of_tss (hβ : 0 < β) (hc : β ≠ ons_betaC)
    (h1 : TorusRowThermodynamicLimit β)
    (h2 : ∀ N, McCoyWuSquareRootValue β N (tssSquareLimitValue β N)) :
    McCoyWuToeplitzIdentity β :=
  mcCoyWuToeplitzIdentity_of_sectorSquare hβ hc h1
    fun N => ⟨_, torusSectorSquareLimit_tss hβ hc N, h2 N⟩

/-- **The lattice magnetization** above `β_c`, now resting on `TorusRowThermodynamicLimit β`
(P42-C2d) and the MPW value of `q_N` (P42-C2c) only. -/
theorem ising2D_magnetization_eq_yang_of_tss (hβ : ons_betaC < β)
    (h1 : TorusRowThermodynamicLimit β)
    (h2 : ∀ N, McCoyWuSquareRootValue β N (tssSquareLimitValue β N)) :
    Ising.magnetization 2 β = yangMagnetization β :=
  ising2D_magnetization_eq_yang_of_sectorSquare hβ h1
    fun N => ⟨_, torusSectorSquareLimit_tss (ons_betaC_pos.trans hβ) hβ.ne' N, h2 N⟩

/-- The sector polynomials converge to a normalised polynomial square root of the explicit `q_N`:
`q_N` has such a root, for every `N`. -/
theorem exists_sqrt_tssSquareLimitValue (hβ : 0 < β) (hc : β ≠ ons_betaC) (N : ℕ) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ N ∧ p.eval (Real.tanh β : ℂ) = (Real.tanh β : ℂ) ^ N ∧
      ∀ s : ℝ, p.eval (s : ℂ) ^ 2 = tssSquareLimitValue β N s := by
  obtain ⟨p, hpd, hp0, hps, -⟩ := exists_sqrt_of_torusSectorSquareLimit hβ hc
    (torusSectorSquareLimit_tss hβ hc N)
  exact ⟨p, hpd, hp0, hps⟩

end Limit

end StatMech.Onsager
