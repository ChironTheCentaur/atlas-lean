/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedTriple
import Mathlib.Tactic.IntervalCases

/-!
# The one-point and pair tests of Proposition 3.7 of Jaswal (2026), and `J₀ ⪰ 0`

* `mixRC`: the one-point test's right side as an integer polynomial in `h` (`ev_mixRC`), and
  `mixed_one_of`, the one-point test of `MixedTests` from a kernel-checked `oneOK`;
* `pair_of_accepts`: a pair piece without cap credits (with or without the separation side
  condition), and `pair_credit_of_accepts`, the piece `[-1, -0.607]` with both cap credits;
* `J0_tripleOfInt`: `J₀` of integer data is a submatrix of the integer matrix `U₀` (for `LDLᵀ`).
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.Reduction

open Real Finset PackedBernstein D4Packing.PackingBounds

/-! ### The one-point test -/

/-- `q Gn² ξ_hᵗ J_* ξ_h · μ` as an integer polynomial in `h`, with `μ` given by `muL`. -/
def jstarL (U : List (List (List ℤ))) (G Rd : ℤ) (muL : List ℤ) : List ℤ :=
  IPoly.mul muL (IPoly.add [entU U 0 0 0 * G ^ 2]
    (IPoly.add (IPoly.smul ((entU U 0 0 1 + entU U 0 1 0) * G) (tauL Rd))
      (IPoly.smul (entU U 0 1 1) (IPoly.mul (tauL Rd) (tauL Rd)))))

/-- The scale `κ · 64 q En^n Gn³` of a one-point test. -/
def mixS (q : ℕ) (hs : List ℤ) (En Rn Rd κ : ℤ) : ℤ :=
  κ * 64 * q * En ^ (hs.length - 1) * Gn Rn Rd ^ 3

/-- `mixS · (β/q - H(a) - g(h) - μ_h ξ_hᵗJ_*ξ_h + (N - 1)F(δ_h) + (L - δ_h)Q(δ_h))` as an integer
polynomial in `h`, `μ_h = (muL)(h) / κ`. -/
def mixRC (q : ℕ) (U : List (List (List ℤ))) (fq hs : List ℤ) (En Ed Rn Rd : ℤ) (N : ℕ)
    (κ : ℤ) (muL : List ℤ) (β : ℤ) : List ℤ :=
  IPoly.add [κ * 64 * En ^ (hs.length - 1) * Gn Rn Rd ^ 3 * β]
    (IPoly.add (IPoly.smul (-κ * 64 * Gn Rn Rd ^ 3) (haList hs En Ed))
    (IPoly.add (IPoly.smul (-κ * q * En ^ (hs.length - 1) * Gn Rn Rd ^ 3) gL)
    (IPoly.add (IPoly.smul (-64 * En ^ (hs.length - 1) * Gn Rn Rd) (jstarL U (Gn Rn Rd) Rd muL))
    (IPoly.add (IPoly.smul (κ * 64 * En ^ (hs.length - 1) * Gn Rn Rd * ((N : ℤ) - 1))
      (FL (fq.getD 0 0) (fq.getD 1 0) (Gn Rn Rd) Rd))
    (IPoly.smul (κ * 64 * En ^ (hs.length - 1))
      (IPoly.mul (IPoly.add [64 * Rd ^ 2 * ((N : ℤ) - 24)] (IPoly.smul (-1) (tauL Rd)))
        (FL (fq.getD 2 0) (fq.getD 3 0) (Gn Rn Rd) Rd)))))))

theorem one_sub_g {Rn Rd : ℤ} (hRd : 0 < Rd) {R : ℝ} (hR : R = Rn / Rd) (hR2 : R ≤ 1.32) :
    1 - g R = (Gn Rn Rd : ℝ) / (64 * Rd ^ 2) := by
  have hRd' : (Rd : ℝ) ≠ 0 := by exact_mod_cast hRd.ne'
  rw [g_eq' hR2, hR, Gn]; push_cast; field_simp; ring

theorem ev_mixRC {q : ℕ} (hq : 0 < q) (U : List (List (List ℤ))) (fq hs : List ℤ) {En : ℤ}
    (hEn : 0 < En) (Ed : ℤ) {Rn Rd : ℤ} (hRd : 0 < Rd) {R : ℝ} (hR : R = Rn / Rd)
    (hG : 0 < Gn Rn Rd) (hR2 : R ≤ 1.32) (N : ℕ) {κ : ℤ} (hκ : 0 < κ) {muL : List ℤ}
    (β : ℤ) {h : ℝ} (h2 : h ≤ 1.32) {μ : ℝ} (hmu : IPoly.ev muL h = κ * μ) :
    IPoly.ev (mixRC q U fq hs En Ed Rn Rd N κ muL β) h / mixS q hs En Rn Rd κ =
      β / q - (hPoly hs q En Ed).eval (h ^ 2 - 1) - g h -
        μ * bil (JstarOf q U) (xif R h) (xif R h) +
        (N - 1) * Ffun q (fq.getD 0 0) (fq.getD 1 0) (tauf R h) +
        (Lf N R - tauf R h) * Ffun q (fq.getD 2 0) (fq.getD 3 0) (tauf R h) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hEn' : (En : ℝ) ≠ 0 := by exact_mod_cast hEn.ne'
  have hRd' : (Rd : ℝ) ≠ 0 := by exact_mod_cast hRd.ne'
  have hG' : (Gn Rn Rd : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  have hκ' : (κ : ℝ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hS : (mixS q hs En Rn Rd κ : ℝ) =
      κ * 64 * q * (En : ℝ) ^ (hs.length - 1) * (Gn Rn Rd : ℝ) ^ 3 := by
    simp [mixS]
  have hL : Lf N R = 64 * Rd ^ 2 * ((N : ℝ) - 24) / Gn Rn Rd := by
    rw [Lf, one_sub_g hRd hR hR2]; field_simp
  have hb : bil (JstarOf q U) (xif R h) (xif R h) = (entU U 0 0 0 + entU U 0 0 1 * tauf R h +
      entU U 0 1 0 * tauf R h + entU U 0 1 1 * tauf R h ^ 2) / q := by
    simp only [bil, Fin.sum_univ_two, JstarOf, Matrix.of_apply, xif, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
    field_simp
    ring
  rw [hS, hL, hb, mixRC]
  simp only [IPoly.ev_add, IPoly.ev_smul, IPoly.ev_mul, jstarL, ev_haList hs q hq hEn,
    ev_gL h2, ev_tauL hRd hR hG hR2 h2, ev_FL hq _ _ hRd hR hG hR2 h2, hmu, IPoly.ev_cons,
    IPoly.ev_nil]
  push_cast
  field_simp
  ring

/-- **A one-point test of Proposition 3.7, read back.** -/
theorem mixed_one_of {q : ℕ} (hq : 0 < q) {mats : List (List (List ℤ))} (hp : mats.length ≤ 11)
    (hl : 1 ≤ (mats.getD 0 []).length) (U : List (List (List ℤ))) (fq : List ℤ) {hs : List ℤ}
    {En : ℤ} (hEn : 0 < En) {Ed Rn Rd : ℤ} (hRd : 0 < Rd) {R : ℝ} (hR : R = Rn / Rd)
    (hG : 0 < Gn Rn Rd) (hR2 : R ≤ 1.32) (N d : ℕ) {κ : ℤ} (hκ : 0 < κ) {muL : List ℤ}
    {β : ℤ} {ax : Axis}
    (hT : oneOK (onePoly q mats (mixS q hs En Rn Rd κ) (mixS q hs En Rn Rd κ)
      (mixRC q U fq hs En Ed Rn Rd N κ muL β)) ax = true) {Mw : ℝ → ℝ} {h : ℝ}
    (hmu : IPoly.ev muL h = κ * Mw h) (hh : h ∈ Set.Icc ax.lo ax.hi) (h1 : 1 ≤ h)
    (h2 : h ≤ 1.32) (Jb : (m : ℕ) → Matrix (Fin (sizeB d m)) (Fin (sizeB d m)) ℝ)
    (J0 : Matrix (Fin 2) (Fin (sizeB d 0)) ℝ) :
    mixedOne (radialOfInt q mats) (tripleB d R (JstarOf q U) J0 Jb)
      (fun a => (hPoly hs q En Ed).eval a) (Ffun q (fq.getD 0 0) (fq.getD 1 0))
      (Ffun q (fq.getD 2 0) (fq.getD 3 0)) Mw (tauf R) (xif R) N (Lf N R) h ≤ (β : ℝ) / q := by
  have hS : (0 : ℤ) < mixS q hs En Rn Rd κ := by
    unfold mixS; have : (0 : ℤ) < q := by exact_mod_cast hq
    positivity
  have A := one_point_of hq hp hl hS (by linarith) (oneOK_spec hT hh)
  have hSR : (mixS q hs En Rn Rd κ : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  rw [div_self hSR, mul_one, ev_mixRC hq U fq hs hEn Ed hRd hR hG hR2 N hκ β h2 hmu] at A
  have e : mixedOne (radialOfInt q mats) (tripleB d R (JstarOf q U) J0 Jb)
      (fun a => (hPoly hs q En Ed).eval a) (Ffun q (fq.getD 0 0) (fq.getD 1 0))
      (Ffun q (fq.getD 2 0) (fq.getD 3 0)) Mw (tauf R) (xif R) N (Lf N R) h =
      Mw h * bil (JstarOf q U) (xif R h) (xif R h) +
        (2 * (radialOfInt q mats).bv (h ^ 2 - 1) +
          (radialOfInt q mats).K (h ^ 2 - 1) (h ^ 2 - 1) 1 + (hPoly hs q En Ed).eval (h ^ 2 - 1)) +
        g h - (N - 1) * Ffun q (fq.getD 0 0) (fq.getD 1 0) (tauf R h) -
        (Lf N R - tauf R h) * Ffun q (fq.getD 2 0) (fq.getD 3 0) (tauf R h) := rfl
  rw [e]
  linarith

/-! ### The pair test -/

/-- **A pair piece without cap credits**: `𝒦 + X ≤ 0` on the piece, from `Terms.accepts` (checked
by the kernel as `acceptsD` or `acceptsF`) of `mixPair` with side condition `G` (`[]` or
`nearSep`). -/
theorem pair_of_accepts {q : ℕ} (hq : 0 < q) {mats : List (List (List ℤ))}
    (hp : mats.length ≤ 11) (hl : 1 ≤ (mats.getD 0 []).length) {Θ : ℤ} (hΘ : 0 < Θ)
    {D G : List Term} {c : Cfg} {tr : Tree} {x y kp kg FP FG : ℕ} {axH axT : Axis}
    (acc : Terms.accepts c tr x y kp kg FP FG axH axH axT (mixPair q mats Θ D) G = true)
    {h k t X : ℝ} (hh : h ∈ Set.Icc axH.lo axH.hi) (hk : k ∈ Set.Icc axH.lo axH.hi)
    (ht : t ∈ Set.Icc axT.lo axT.hi) (h0 : 0 < h) (k0 : 0 < k)
    (hD : Terms.ev D ![h, k, t] = Θ * X) (hG : 0 ≤ Terms.ev G ![h, k, t]) :
    (radialOfInt q mats).K (h ^ 2 - 1) (k ^ 2 - 1) t + X ≤ 0 := by
  have key := Terms.sound_box acc ![h, k, t] hh hk ht hG
  rw [ev_mixPair hq hp hl Θ D h0 k0 hD] at key
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hΘ' : (0 : ℝ) < Θ := by exact_mod_cast hΘ
  have hc : 0 < 27720 * q * (Θ : ℝ) * (h ^ 4 * k ^ 4) := by positivity
  by_contra hcon
  have := mul_pos hc (not_le.1 hcon)
  linarith

/-- The pair terms of the piece `[-1, -0.607]` with both cap credits. -/
def pairCr (q : ℕ) (mats : List (List (List ℤ))) (hs : List ℤ) (En Ed Θ : ℤ) (Dt : List Term) :
    List Term :=
  Terms.smul (En ^ (hs.length - 1) * (10 ^ 9 * 500 * 122)) (mixPair q mats Θ Dt) ++
    Terms.smul (Θ * 277200) (capTerms (haList hs En Ed))

theorem ev_pairCr {q : ℕ} (hq : 0 < q) {mats : List (List (List ℤ))} (hp : mats.length ≤ 11)
    (hl : 1 ≤ (mats.getD 0 []).length) (hs : List ℤ) {En : ℤ} (hEn : 0 < En) (Ed Θ : ℤ)
    (Dt : List Term) {h k t X : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hD : Terms.ev Dt ![h, k, t] = Θ * X) :
    Terms.ev (pairCr q mats hs En Ed Θ Dt) ![h, k, t] = Θ * ((q * (En : ℝ) ^ (hs.length - 1) *
      (10 ^ 9 * 500 * 3381840)) * (h ^ 4 * k ^ 4) * (-((radialOfInt q mats).K (h ^ 2 - 1)
        (k ^ 2 - 1) t + X) + ((hPoly hs q En Ed).eval (h ^ 2 - 1) * fM (t + D (k - 1)) +
          (hPoly hs q En Ed).eval (k ^ 2 - 1) * fM (t + D (h - 1))) / 12.2)) := by
  have e := ev_pairTerms hq hp hl hs hEn Ed hh hk t
  rw [pairTerms, Terms.ev_append, Terms.ev_smul, Terms.ev_smul, ev_kTermsG,
    ev_kTerms hq hp hl hh hk] at e
  rw [pairCr, Terms.ev_append, Terms.ev_smul, Terms.ev_smul, ev_mixPair hq hp hl Θ Dt hh hk hD]
  push_cast at e ⊢
  linear_combination (Θ : ℝ) * e

/-- **The pair piece `[-1, -0.607]`**: `𝒦 + X ≤` the cap credits, for `1 ≤ h, k ≤ 1.265`. -/
theorem pair_credit_of_accepts {q : ℕ} (hq : 0 < q) {mats : List (List (List ℤ))}
    (hp : mats.length ≤ 11) (hl : 1 ≤ (mats.getD 0 []).length) {hs : List ℤ} {En Ed : ℤ}
    (hEn : 0 < En) {Θ : ℤ} (hΘ : 0 < Θ) {Dt : List Term} {c : Cfg} {tr : Tree}
    {x y kp kg FP FG : ℕ} {axH axT : Axis}
    (acc : Terms.accepts c tr x y kp kg FP FG axH axH axT (pairCr q mats hs En Ed Θ Dt) [] =
      true)
    {h k t X : ℝ} (hh : h ∈ Set.Icc axH.lo axH.hi) (hk : k ∈ Set.Icc axH.lo axH.hi)
    (ht : t ∈ Set.Icc axT.lo axT.hi) (h1 : 1 ≤ h) (h2 : h ≤ 1.265) (k1 : 1 ≤ k)
    (k2 : k ≤ 1.265) (t2 : t ≤ -607 / 1000) (Ha : 0 ≤ (hPoly hs q En Ed).eval (h ^ 2 - 1))
    (Hd : 0 ≤ (hPoly hs q En Ed).eval (k ^ 2 - 1))
    (hD : Terms.ev Dt ![h, k, t] = Θ * X) :
    (radialOfInt q mats).K (h ^ 2 - 1) (k ^ 2 - 1) t + X ≤
      capCredit (fun a => (hPoly hs q En Ed).eval a) h k t := by
  have key := Terms.sound_box acc ![h, k, t] hh hk ht
    (by simp [Terms.ev])
  rw [ev_pairCr hq hp hl hs hEn Ed Θ Dt (by linarith) (by linarith) hD] at key
  have hEn' : (0 : ℝ) < En := by exact_mod_cast hEn
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hΘ' : (0 : ℝ) < Θ := by exact_mod_cast hΘ
  have hc : 0 < (Θ : ℝ) * ((q * (En : ℝ) ^ (hs.length - 1) * (10 ^ 9 * 500 * 3381840)) *
      (h ^ 4 * k ^ 4)) := by
    have : 0 < h := by linarith
    have : 0 < k := by linarith
    positivity
  rw [← mul_assoc] at key
  have key' := (mul_nonneg_iff_of_pos_left hc).1 key
  have dy := D_le (x := k - 1) (by linarith) (by linarith)
  have dx := D_le (x := h - 1) (by linarith) (by linarith)
  have gy := fM_le_Gc (x := k - 1) (t := t) (by linarith)
  have gx := fM_le_Gc (x := h - 1) (t := t) (by linarith)
  have my := mul_le_mul_of_nonneg_left gy Ha
  have mx := mul_le_mul_of_nonneg_left gx Hd
  have e1 : (6.1 : ℝ) = 61 / 10 := by norm_num
  have e2 : (12.2 : ℝ) = 122 / 10 := by norm_num
  rw [e1] at my mx
  rw [e2] at key'
  simp only [capCredit]
  linarith

/-! ### `J₀` of integer data -/

/-- `U₀` is symmetric in its first two coordinates against the rest. -/
def sym0OK (U : List (List (List ℤ))) (d : ℕ) : Bool :=
  (List.range 2).all fun i => (List.range (d + 3)).all fun j =>
    decide (entU U 0 (j + 2) i = entU U 0 i (j + 2))

/-- The coordinates of `J₀ = [[J_*, J_{*0}], [J_{*0}ᵗ, J̄₀]]` inside `U₀`. -/
def J0idx (d : ℕ) : Fin 2 ⊕ Fin (sizeB d 0) → Fin (d + 5) :=
  Sum.elim (fun i => ⟨i, by omega⟩) (fun j => ⟨j + 2, by have := j.2; simp [sizeB] at this; omega⟩)

theorem J0_tripleOfInt {U : List (List (List ℤ))} {d : ℕ} (h : sym0OK U d = true) (q : ℕ)
    (R : ℝ) : (tripleOfInt q d R U).J0 =
      (Matrix.of fun i j : Fin (d + 5) => (entU U 0 i j : ℝ) / q).submatrix (J0idx d)
        (J0idx d) := by
  simp only [sym0OK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  ext (i | i) (j | j)
  · rfl
  · rfl
  · have hi : (i : ℕ) < d + 3 := i.2
    change (entU U 0 j (i + 2) : ℝ) / q = (entU U 0 (i + 2) j : ℝ) / q
    rw [h j j.2 i hi]
  · rfl

/-! ### Case (a): pieces of the pair test, and the tests assembled -/

theorem thetaA_pos {q : ℕ} (hq : 0 < q) (d : ℕ) (P : List ℤ) {Rn Rd : ℤ} (hRd : 0 < Rd)
    (hG : 0 < Gn Rn Rd) : 0 < thetaA q d P Rn Rd := by
  have : (0 : ℤ) < q := by exact_mod_cast hq
  unfold thetaA sig sigS
  positivity

theorem sok_ofR {fl : List Bool} {Rn Rd : ℤ} {lo hi : ℚ}
    (h : sokQ fl ((Rn : ℚ) / Rd) lo hi = true) {x : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) :
    SOK fl ((Rn : ℝ) / Rd) x := by
  have := sok_of h h1 h2
  have eR : (((Rn : ℚ) / Rd : ℚ) : ℝ) = (Rn : ℝ) / Rd := by push_cast; ring
  rwa [eR] at this

theorem capCredit_nonneg {Hf : ℝ → ℝ} {h k t : ℝ} (Ha : 0 ≤ Hf (h ^ 2 - 1))
    (Hd : 0 ≤ Hf (k ^ 2 - 1)) : 0 ≤ capCredit Hf h k t := by
  unfold capCredit
  have := Gc_nonneg' (k - 1) t
  have := Gc_nonneg' (h - 1) t
  positivity

/-- **A pair piece of case (a) without cap credits**: `𝒦 + Δ ≤ 0` for `t ∈ [lo, hi]`. -/
theorem pairA_piece {q : ℕ} (hq : 0 < q) {mats : List (List (List ℤ))} (hp : mats.length ≤ 11)
    (hl : 1 ≤ (mats.getD 0 []).length) (U : List (List (List ℤ))) (P fq : List ℤ) (d N : ℕ)
    {Rn Rd : ℤ} (hRd : 0 < Rd) (hG : 0 < Gn Rn Rd) (hR2 : (Rn : ℝ) / Rd ≤ 1.32)
    {fl : List Bool} {lo hi : ℚ} (hsk : sokQ fl ((Rn : ℚ) / Rd) lo hi = true)
    {G : List Term} {c : Cfg} {tr : Tree} {x y kp kg FP FG : ℕ} {axH axT : Axis}
    (acc : Terms.accepts c tr x y kp kg FP FG axH axH axT
      (mixPair q mats (thetaA q d P Rn Rd) (deltaA U P fq d N Rn Rd fl)) G = true)
    (cT : axCovers axT lo hi = true) {h k t : ℝ} (hh : h ∈ Set.Icc axH.lo axH.hi)
    (hk : k ∈ Set.Icc axH.lo axH.hi) (h1 : 1 ≤ h) (h2 : h ≤ 1.32) (k1 : 1 ≤ k) (k2 : k ≤ 1.32)
    (t1 : (lo : ℝ) ≤ t) (t2 : t ≤ hi) (hGv : 0 ≤ Terms.ev G ![h, k, t]) :
    (radialOfInt q mats).K (h ^ 2 - 1) (k ^ 2 - 1) t +
      mixedExtra (tripleOfInt q d ((Rn : ℝ) / Rd) U) (Sfun q P ((Rn : ℝ) / Rd))
        (Ffun q (fq.getD 0 0) (fq.getD 1 0)) (Ffun q (fq.getD 2 0) (fq.getD 3 0)) (fun _ => 1)
        (tauf ((Rn : ℝ) / Rd)) (xif ((Rn : ℝ) / Rd)) N h k t ≤ 0 :=
  pair_of_accepts hq hp hl (thetaA_pos hq d P hRd hG) acc hh hk (mem_of_axCovers cT t1 t2)
    (by linarith) (by linarith)
    (ev_deltaA hq U P fq d N hRd rfl hG hR2 h2 k2 (sok_ofR hsk t1 t2)) hGv

/-- **The pair piece of case (a) with both cap credits** (`t ≤ -0.607`). -/
theorem pairA_credit {q : ℕ} (hq : 0 < q) {mats : List (List (List ℤ))} (hp : mats.length ≤ 11)
    (hl : 1 ≤ (mats.getD 0 []).length) (U : List (List (List ℤ))) (P fq : List ℤ) (d N : ℕ)
    {hs : List ℤ} {En Ed : ℤ} (hEn : 0 < En) {Rn Rd : ℤ} (hRd : 0 < Rd) (hG : 0 < Gn Rn Rd)
    (hR2 : (Rn : ℝ) / Rd ≤ 1.32) {fl : List Bool} {lo hi : ℚ}
    (hsk : sokQ fl ((Rn : ℚ) / Rd) lo hi = true) {c : Cfg} {tr : Tree}
    {x y kp kg FP FG : ℕ} {axH axT : Axis}
    (acc : Terms.accepts c tr x y kp kg FP FG axH axH axT
      (pairCr q mats hs En Ed (thetaA q d P Rn Rd) (deltaA U P fq d N Rn Rd fl)) [] = true)
    (cT : axCovers axT lo hi = true) {h k t : ℝ} (hh : h ∈ Set.Icc axH.lo axH.hi)
    (hk : k ∈ Set.Icc axH.lo axH.hi) (h1 : 1 ≤ h) (h2 : h ≤ 1.265) (k1 : 1 ≤ k)
    (k2 : k ≤ 1.265) (t1 : (lo : ℝ) ≤ t) (t2 : t ≤ hi) (thi : (hi : ℝ) ≤ -607 / 1000)
    (Ha : 0 ≤ (hPoly hs q En Ed).eval (h ^ 2 - 1)) (Hd : 0 ≤ (hPoly hs q En Ed).eval (k ^ 2 - 1)) :
    (radialOfInt q mats).K (h ^ 2 - 1) (k ^ 2 - 1) t +
      mixedExtra (tripleOfInt q d ((Rn : ℝ) / Rd) U) (Sfun q P ((Rn : ℝ) / Rd))
        (Ffun q (fq.getD 0 0) (fq.getD 1 0)) (Ffun q (fq.getD 2 0) (fq.getD 3 0)) (fun _ => 1)
        (tauf ((Rn : ℝ) / Rd)) (xif ((Rn : ℝ) / Rd)) N h k t ≤
      capCredit (fun a => (hPoly hs q En Ed).eval a) h k t :=
  pair_credit_of_accepts hq hp hl hEn (thetaA_pos hq d P hRd hG) acc hh hk
    (mem_of_axCovers cT t1 t2) h1 h2 k1 k2 (by linarith) Ha Hd
    (ev_deltaA hq U P fq d N hRd rfl hG hR2 (by linarith) (by linarith) (sok_ofR hsk t1 t2))

/-- **The tests of case (a), assembled** from semidefiniteness, `hs ≥ 0`, the kernel-checked
one-point test on an axis containing `[1, R]`, the pair test (given `H(a), H(d) ≥ 0`) and the
triple test, `R = Rn / Rd`. -/
theorem mixedA_tests_of {q : ℕ} (hq : 0 < q) {mats : List (List (List ℤ))}
    (hp : mats.length ≤ 11) (hl : 1 ≤ (mats.getD 0 []).length)
    (hpsd : (radialOfInt q mats).PSD) {U : List (List (List ℤ))} {P fq hs : List ℤ} {d N : ℕ}
    {Rn Rd En Ed : ℤ} (hRd : 0 < Rd) (hG : 0 < Gn Rn Rd) (hR1 : 1 ≤ (Rn : ℝ) / Rd)
    (hR2 : (Rn : ℝ) / Rd ≤ 1.32) (hEn : 0 < En) (hEd : 0 < Ed)
    (hE : (Ed : ℝ) * (((Rn : ℝ) / Rd) ^ 2 - 1) = En)
    (hhs : hs.all (fun v => decide (0 ≤ v)) = true)
    (hpsdT : (tripleOfInt q d ((Rn : ℝ) / Rd) U).PSD) {β : ℤ} {ax : Axis}
    (hone : oneOK (onePoly q mats (mixS q hs En Rn Rd 1) (mixS q hs En Rn Rd 1)
      (mixRC q U fq hs En Ed Rn Rd N 1 [1] β)) ax = true)
    (hax : ∀ h : ℝ, 1 ≤ h → h ≤ (Rn : ℝ) / Rd → h ∈ Set.Icc ax.lo ax.hi)
    (hpair : ∀ h k t : ℝ, 1 ≤ h → h ≤ (Rn : ℝ) / Rd → 1 ≤ k → k ≤ (Rn : ℝ) / Rd → -1 ≤ t →
      t ≤ (1 + (h ^ 2 - 1) + (k ^ 2 - 1)) / (2 * h * k) →
      0 ≤ (hPoly hs q En Ed).eval (h ^ 2 - 1) → 0 ≤ (hPoly hs q En Ed).eval (k ^ 2 - 1) →
      (radialOfInt q mats).K (h ^ 2 - 1) (k ^ 2 - 1) t +
        mixedExtra (tripleOfInt q d ((Rn : ℝ) / Rd) U) (Sfun q P ((Rn : ℝ) / Rd))
          (Ffun q (fq.getD 0 0) (fq.getD 1 0)) (Ffun q (fq.getD 2 0) (fq.getD 3 0)) (fun _ => 1)
          (tauf ((Rn : ℝ) / Rd)) (xif ((Rn : ℝ) / Rd)) N h k t ≤
        capCredit (fun a => (hPoly hs q En Ed).eval a) h k t)
    (htriple : ∀ x y z, -1 ≤ x → x ≤ 1 - 1 / (2 * ((Rn : ℝ) / Rd) ^ 2) → -1 ≤ y →
      y ≤ 1 - 1 / (2 * ((Rn : ℝ) / Rd) ^ 2) → -1 ≤ z → z ≤ 1 - 1 / (2 * ((Rn : ℝ) / Rd) ^ 2) →
      0 ≤ 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2 →
      (tripleOfInt q d ((Rn : ℝ) / Rd) U).C x y z + (tripleOfInt q d ((Rn : ℝ) / Rd) U).C x z y +
        (tripleOfInt q d ((Rn : ℝ) / Rd) U).C y z x ≤
        Sfun q P ((Rn : ℝ) / Rd) x + Sfun q P ((Rn : ℝ) / Rd) y + Sfun q P ((Rn : ℝ) / Rd) z) :
    MixedTests (radialOfInt q mats) (tripleOfInt q d ((Rn : ℝ) / Rd) U)
      (fun a => (hPoly hs q En Ed).eval a) (Sfun q P ((Rn : ℝ) / Rd))
      (Ffun q (fq.getD 0 0) (fq.getD 1 0)) (Ffun q (fq.getD 2 0) (fq.getD 3 0)) (fun _ => 1)
      (tauf ((Rn : ℝ) / Rd)) (xif ((Rn : ℝ) / Rd)) ((Rn : ℝ) / Rd) N N (Lf N ((Rn : ℝ) / Rd)) 0
      ((β : ℝ) / q) ((β : ℝ) / q) := by
  have hEd' : (0 : ℝ) < Ed := by exact_mod_cast hEd
  have Hnn : ∀ a : ℝ, 0 ≤ a → a ≤ ((Rn : ℝ) / Rd) ^ 2 - 1 → 0 ≤ (hPoly hs q En Ed).eval a := by
    intro a ha0 ha
    refine hPoly_nonneg hhs q hEn hEd ha0 ?_
    rw [← hE]; exact mul_le_mul_of_nonneg_left ha hEd'.le
  have one : ∀ h : ℝ, 1 ≤ h → h ≤ (Rn : ℝ) / Rd →
      mixedOne (radialOfInt q mats) (tripleOfInt q d ((Rn : ℝ) / Rd) U)
        (fun a => (hPoly hs q En Ed).eval a) (Ffun q (fq.getD 0 0) (fq.getD 1 0))
        (Ffun q (fq.getD 2 0) (fq.getD 3 0)) (fun _ => 1) (tauf ((Rn : ℝ) / Rd))
        (xif ((Rn : ℝ) / Rd)) N (Lf N ((Rn : ℝ) / Rd)) h ≤ (β : ℝ) / q := fun h h1 h2 =>
    mixed_one_of hq hp hl U fq hEn hRd rfl hG hR2 N d one_pos hone
      (by simp [IPoly.ev]) (hax h h1 h2) h1 (by linarith) _ _
  refine ⟨hpsd, hpsdT, Hnn, fun h h1 h2 => ⟨fun _ => one h h1 h2, fun _ => one h h1 h2⟩,
    fun h k t h1 h2 k1 k2 t1 t2 => ?_, htriple⟩
  rw [add_zero]
  exact hpair h k t h1 h2 k1 k2 t1 t2 (Hnn _ (by nlinarith) (by nlinarith))
    (Hnn _ (by nlinarith) (by nlinarith))

end D4Packing.Reduction
