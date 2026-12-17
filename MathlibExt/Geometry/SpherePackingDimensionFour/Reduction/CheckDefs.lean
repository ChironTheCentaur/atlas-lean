/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# The reduction checks of Section 3: the certificate definitions (Jaswal 2026)

Source: M. Jaswal, *The sphere packing problem in dimension 4* (2026), doi:10.5281/zenodo.25255648,
Section 3 and Appendix B; Lean package doi:10.5281/zenodo.25255650, files
`D4Packing/Basic/Weight.lean`, `D4Packing/Counts/Defs.lean`, `D4Packing/Reduction/Defs.lean` and
`D4Packing/Reduction/Checks.lean`.

This module restates, token for token, the definitions behind four of the package's 34 certificate
hypotheses (`Hypotheses.ReductionChecks.near`, `.mixedA`, `.mixedB` and `.thirtyThree`,
`HYPOTHESES.md` rows `reduction.near`, `reduction.mixedA`, `reduction.mixedB` and
`reduction.thirtyThree`): the checks `NearCheck`, `MixedACheck`, `MixedBCheck` and
`ThirtyThreeCheck`, and every definition they unfold to (the weights `G`, `K₁`, `g`, the radius
`r_w`, the rows of Proposition 3.5, Musin's polynomial, `𝒢_c`, the polynomials `U_k`, `Z_k`, `H_k`,
`T_k`, the kernel `𝒦`, the certificate data `RadialData` and `TripleData`, and the one-point, pair
and triple tests). Only definitions are taken; none of these checks is proved here, and the
package's theorems (Lemma 2.1, Propositions 3.5 to 3.8 from the checks) are not ported.

Changes from the package: the file imports the Mathlib modules it needs instead of `Mathlib`, and
the definitions of the four package files are cut into one file, in their order, each under its
package namespace with that file's `open` line. Nothing else changes: `tools/fidelity.py` of the
BB1-R2 job compares every definition with the package token by token.

NOTICE: Copyright (c) 2026 Manvir Jaswal, Apache License 2.0. Docstrings are the package's.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.PackingBounds

open Real Set

/-- Washburn's weight `G(s) = ((2.64 - s)₊/0.64)²`. -/
noncomputable def G (s : ℝ) : ℝ := (max (2.64 - s) 0 / 0.64) ^ 2

/-- The weight `K₁` of (1.1), with `δ = s - 2`; the decimals are exact. -/
noncomputable def K1 (s : ℝ) : ℝ :=
  max 0 (G s * (1 - 0.53 * (s - 2) - 0.157 * (s - 2) ^ 2)
    - (s - 2) * (0.0054 + 0.013 * G s ^ 3 + 0.13 * ((s - 2) - 0.34) ^ 2))

end D4Packing.PackingBounds

namespace D4Packing.PackingBounds

open Real Finset

/-- The Euclidean space `ℝ⁴`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The weight in half-norms, `g(h) = G(2h)`, which is `((33 − 25h)/8)²` for `1 ≤ h ≤ 1.32` (Section
3). -/
noncomputable def g (h : ℝ) : ℝ := G (2 * h)

/-- `r_w = ρ/2 = √(500/447)`: a point is inner if its half-norm is at most `r_w`. -/
noncomputable def r_w : ℝ := √(500 / 447)

/-- The rows `(m, R)` of Proposition 3.5. -/
noncomputable def nearRows : List (ℕ × ℝ) :=
  [(28, 1.110), (29, 1.160), (30, 1.200), (31, 1.235), (32, 1.265)]

end D4Packing.PackingBounds

namespace D4Packing.Reduction

open Real Finset D4Packing.PackingBounds

/-- Musin's polynomial `f_M`:
`500 f_M(t) = 26880t⁹ − 53760t⁷ + 35280t⁵ + 8192t⁴ − 4916t³ − 2064t² − 217t − 8`. -/
noncomputable def fM (t : ℝ) : ℝ :=
  (26880 * t ^ 9 - 53760 * t ^ 7 + 35280 * t ^ 5 + 8192 * t ^ 4 - 4916 * t ^ 3 - 2064 * t ^ 2
      - 217 * t - 8) / 500

/-- `D(x) = 11x/10 + 19x²/5`. -/
noncomputable def D (x : ℝ) : ℝ := 11 * x / 10 + 19 * x ^ 2 / 5

/-- `r₀ = 607/1000`. -/
noncomputable def r0 : ℝ := 607 / 1000

/-- `𝒢_c(x, t) = f_M(t + D(x))₊ / 6.1` if `−t − D(x) ≥ r₀`, and `0` otherwise (Section 3.2). -/
noncomputable def Gc (x t : ℝ) : ℝ := if r0 ≤ -t - D x then max (fM (t + D x)) 0 / 6.1 else 0

/-- The Chebyshev polynomials of the second kind: `U_0 = 1`, `U_1 = 2x`,
`U_(k+2) = 2x U_(k+1) − U_k`. -/
def Uk : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | k + 2, x => 2 * x * Uk (k + 1) x - Uk k x

/-- `Z_k = U_k/(k + 1)`, the zonal harmonics of `S³` normalized by `Z_k(1) = 1` (Section 4.1). -/
noncomputable def Zk (k : ℕ) (t : ℝ) : ℝ := Uk k t / (k + 1)

/-- The polynomials `H_k` of Section 4.1, by their recurrence: `H_0 = 1`, `H_1 = z − xy`,
`(k+1) H_(k+1) = (2k+1)(z − xy) H_k − k(1 − x²)(1 − y²) H_(k−1)`. -/
noncomputable def Hk : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, x, y, z => z - x * y
  | k + 2, x, y, z =>
    ((2 * k + 3) * (z - x * y) * Hk (k + 1) x y z
        - (k + 1) * ((1 - x ^ 2) * (1 - y ^ 2)) * Hk k x y z) / (k + 2)

/-- The bilinear form `uᵗ Q v = Σ_{a,b} u_a Q_{ab} v_b`. -/
def bil {α β : Type*} [Fintype α] [Fintype β] (Q : Matrix α β ℝ) (u : α → ℝ) (v : β → ℝ) : ℝ :=
  ∑ a, ∑ b, u a * Q a b * v b

/-- `v(a) = (1, a, …, a^(ℓ−1))ᵗ / (1 + a)²`. -/
noncomputable def vvec (ℓ : ℕ) (a : ℝ) : Fin ℓ → ℝ := fun i => a ^ (i : ℕ) / (1 + a) ^ 2

/-- `𝒦(a, d, t) = Σ_{n=0}^{p} ((1+a)(1+d))^(n/2) v(a)ᵗ A_n v(d) Z_n(t)` (Section 3.3), with the
power written `(√((1+a)(1+d)))^n`. -/
noncomputable def Kker {ℓ : ℕ} (p : ℕ) (A : ℕ → Matrix (Fin ℓ) (Fin ℓ) ℝ) (a d t : ℝ) : ℝ :=
  ∑ n ∈ range (p + 1), √((1 + a) * (1 + d)) ^ n * bil (A n) (vvec ℓ a) (vvec ℓ d) * Zk n t

/-- The block matrix `M₀ = [[c, bᵗ], [b, A₀]]` of Lemma 3.4. -/
def M0 {ℓ : ℕ} (c : ℝ) (b : Fin ℓ → ℝ) (A0 : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => c) (Matrix.of fun _ j => b j) (Matrix.of
      fun i _ => b i) A0

/-- The matrices of a certificate of Lemma 3.4: `M₀ = [[c, bᵗ], [b, A 0]]` and `A 1, …, A p`, all
of order `ℓ` except `M₀`. -/
structure RadialData where
  /-- The order `ℓ` of the matrices `A_n`. -/
  ℓ : ℕ
  /-- The largest degree `p` in `𝒦`. -/
  p : ℕ
  /-- The corner entry `c` of `M₀`. -/
  c : ℝ
  /-- The vector `b` of `M₀`. -/
  b : Fin ℓ → ℝ
  /-- The matrices `A_0, …, A_p` (only these are used). -/
  A : ℕ → Matrix (Fin ℓ) (Fin ℓ) ℝ

/-- `M₀` and `A_1, …, A_p` are positive semidefinite. -/
def RadialData.PSD (X : RadialData) : Prop :=
  (M0 X.c X.b (X.A 0)).PosSemidef ∧ ∀ n, 1 ≤ n → n ≤ X.p → (X.A n).PosSemidef

/-- The kernel `𝒦` of a certificate. -/
noncomputable def RadialData.K (X : RadialData) (a d t : ℝ) : ℝ := Kker X.p X.A a d t

/-- `bᵗ v(a)`. -/
noncomputable def RadialData.bv (X : RadialData) (a : ℝ) : ℝ := ∑ i, X.b i * vvec X.ℓ a i

/-- The Chebyshev polynomials of the first kind: `T_0 = 1`, `T_1 = x`,
`T_(k+2) = 2x T_(k+1) − T_k`. -/
def Tk : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | k + 2, x => 2 * x * Tk (k + 1) x - Tk k x

/-- `V_j(t) = T_j((8t + 1)/7)`. -/
noncomputable def Vj (j : ℕ) (t : ℝ) : ℝ := Tk j ((8 * t + 1) / 7)

/-- The matrices of a three-point certificate, in blocks:
`J₀ = [[J_*, J_{*0}], [J_{*0}ᵗ, J̄₀]]` with `e` extra first coordinates, and `J̄_m = J_m` for
`1 ≤ m ≤ d`, with the vectors `V^(m)` they act on. -/
structure TripleData where
  /-- The largest index `d` of the matrices `J_m`. -/
  d : ℕ
  /-- The number of extra first coordinates of `J₀` (the order of `J_*`). -/
  e : ℕ
  /-- `s m` is the length of the vector `V^(m)`. -/
  s : ℕ → ℕ
  /-- The block `J_*` of `J₀`. -/
  Jstar : Matrix (Fin e) (Fin e) ℝ
  /-- The block `J_{*0}` of `J₀`. -/
  Jstar0 : Matrix (Fin e) (Fin (s 0)) ℝ
  /-- The matrices `J̄_m`: the block `J̄₀` of `J₀`, and `J_m` for `m ≥ 1`. -/
  Jb : (m : ℕ) → Matrix (Fin (s m)) (Fin (s m)) ℝ
  /-- The vectors `V^(m)(t)`. -/
  V : (m : ℕ) → ℝ → Fin (s m) → ℝ

/-- The matrix `J₀ = [[J_*, J_{*0}], [J_{*0}ᵗ, J̄₀]]`. -/
def TripleData.J0 (T : TripleData) : Matrix (Fin T.e ⊕ Fin (T.s 0)) (Fin T.e ⊕ Fin (T.s 0)) ℝ :=
  Matrix.fromBlocks T.Jstar T.Jstar0 T.Jstar0.transpose (T.Jb 0)

/-- `J_0, …, J_d` are positive semidefinite. -/
def TripleData.PSD (T : TripleData) : Prop :=
  T.J0.PosSemidef ∧ ∀ m, 1 ≤ m → m ≤ T.d → (T.Jb m).PosSemidef

/-- `C(x, y, z) = Σ_{m=0}^{d} H_m(x, y, z) V^(m)(x)ᵗ J̄_m V^(m)(y)`. -/
noncomputable def TripleData.C (T : TripleData) (x y z : ℝ) : ℝ :=
  ∑ m ∈ range (T.d + 1), Hk m x y z * bil (T.Jb m) (T.V m x) (T.V m y)

end D4Packing.Reduction

namespace D4Packing.Reduction

open Real Finset D4Packing.PackingBounds

/-- The left side of the first hypothesis of Lemma 3.4 without `g(h)`:
`2bᵗv(a) + 𝒦(a, a, 1) + H(a)`, `a = h² − 1`. -/
noncomputable def onePt (X : RadialData) (Hf : ℝ → ℝ) (h : ℝ) : ℝ :=
  2 * X.bv (h ^ 2 - 1) + X.K (h ^ 2 - 1) (h ^ 2 - 1) 1 + Hf (h ^ 2 - 1)

/-- The right side `½(H(a)𝒢_c(k − 1, t) + H(d)𝒢_c(h − 1, t))` of the second hypothesis of
Lemma 3.4, `a = h² − 1`, `d = k² − 1`. -/
noncomputable def capCredit (Hf : ℝ → ℝ) (h k t : ℝ) : ℝ :=
  (Hf (h ^ 2 - 1) * Gc (k - 1) t + Hf (k ^ 2 - 1) * Gc (h - 1) t) / 2

/-- The hypotheses of Lemma 3.4 for data `X`, a function `H`, a radius `R` and numbers `β₀, β₁`:
`M₀` and `A_1, …, A_p` are positive semidefinite, `H ≥ 0` on `[0, R² − 1]`, and for
`1 ≤ h, k ≤ R`, `2bᵗv(a) + 𝒦(a, a, 1) + H(a) + g(h) ≤ β_l`, with `l = 0` for `h ≤ r_w` and `l = 1`
for `h ≥ r_w`, and `𝒦(a, d, t) ≤ ½(H(a)𝒢_c(k − 1, t) + H(d)𝒢_c(h − 1, t))` for
`−1 ≤ t ≤ (1 + a + d)/(2hk)`. -/
def RadialCapTests (X : RadialData) (Hf : ℝ → ℝ) (R β0 β1 : ℝ) : Prop :=
  X.PSD ∧ (∀ a, 0 ≤ a → a ≤ R ^ 2 - 1 → 0 ≤ Hf a) ∧
  (∀ h, 1 ≤ h → h ≤ R → (h ≤ r_w → onePt X Hf h + g h ≤ β0) ∧
      (r_w ≤ h → onePt X Hf h + g h ≤ β1)) ∧
  (∀ h k t, 1 ≤ h → h ≤ R → 1 ≤ k → k ≤ R → -1 ≤ t →
      t ≤ (1 + (h ^ 2 - 1) + (k ^ 2 - 1)) / (2 * h * k) →
    X.K (h ^ 2 - 1) (k ^ 2 - 1) t ≤ capCredit Hf h k t)

/-- The certificates of Proposition 3.5: for each row `(m, R)`, the hypotheses of Lemma 3.4 hold for
some data, a polynomial `H` and numbers `β₀, β₁` with `c + m·max{β₀, β₁} < 24`. -/
def NearCheck : Prop :=
  ∀ r ∈ nearRows, ∃ (X : RadialData) (H : Polynomial ℝ) (β0 β1 : ℝ),
    RadialCapTests X (fun a => H.eval a) r.2 β0 β1 ∧ X.c + r.1 * max β0 β1 < 24

/-- The left side `Ω₁(h) + H(a) + g(h)` of the one-point test in the proof of Proposition 3.7, where
`Ω₁(h) = 2bᵗv(a) + 𝒦(a, a, 1) + μ_h ξ_hᵗJ_*ξ_h − (n − 1)F(δ_h) − (L − δ_h)Q(δ_h)` as after (B.5),
with the weight `μ_h`, the number `δ_h` and the vector `ξ_h` written `Mw h`, `τ h` and `ξ h`. -/
noncomputable def mixedOne (X : RadialData) (T : TripleData) (Hf F Q Mw τ : ℝ → ℝ)
    (ξ : ℝ → Fin T.e → ℝ) (n L h : ℝ) : ℝ :=
  Mw h * bil T.Jstar (ξ h) (ξ h) + onePt X Hf h + g h - (n - 1) * F (τ h) - (L - τ h) * Q (τ h)

/-- `Ω₂(h, k, t) − 𝒦(a, d, t)`, with `Ω₂` as after (B.5) in the proof of Proposition 3.7:
`μ_hμ_k[½(μ_h + μ_k)C(t, t, 1) + (ξ_h + ξ_k)ᵗJ_{*0}V^(0)(t)] + μ_hμ_k(W − μ_h − μ_k)S(t)
+ ½[F(δ_h) + F(δ_k) + δ_hQ(δ_k) + δ_kQ(δ_h)]`, with `μ_h`, `δ_h`, `ξ_h` written `Mw h`, `τ h`,
`ξ h` and the constant `W = Σ_i μ_i` written `Mtot`. -/
noncomputable def mixedExtra (T : TripleData) (S F Q Mw τ : ℝ → ℝ) (ξ : ℝ → Fin T.e → ℝ)
    (Mtot h k t : ℝ) : ℝ :=
  Mw h * Mw k * ((Mw h + Mw k) / 2 * T.C t t 1 + bil T.Jstar0 (ξ h + ξ k) (T.V 0 t)
      + (Mtot - Mw h - Mw k) * S t)
    + (F (τ h) + F (τ k) + τ h * Q (τ k) + τ k * Q (τ h)) / 2

/-- The one-point, pair and triple tests of the proof of Proposition 3.7 for given data, with
`n = |𝒵|` and the constant `W` written `Mtot`. -/
structure MixedTests (X : RadialData) (T : TripleData) (Hf S F Q Mw τ : ℝ → ℝ)
    (ξ : ℝ → Fin T.e → ℝ) (R n Mtot L ε β0 β1 : ℝ) : Prop where
  /-- `M₀` and `A_1, …, A_p` are positive semidefinite. -/
  psdX : X.PSD
  /-- `J_0, …, J_d` are positive semidefinite. -/
  psdT : T.PSD
  /-- `H ≥ 0` on `[0, R² − 1]`. -/
  Hnonneg : ∀ a, 0 ≤ a → a ≤ R ^ 2 - 1 → 0 ≤ Hf a
  /-- The one-point test `Ω₁(h) + H(a) + g(h) ≤ β` for `1 ≤ h ≤ R`, with `β₀` for `h ≤ r_w` and
  `β₁` for `h ≥ r_w` (the paper tests `β₀` on `[1, 1.057624]` and `β₁` on `[1.057623, R]`, which
  contain these). -/
  one : ∀ h, 1 ≤ h → h ≤ R →
    (h ≤ r_w → mixedOne X T Hf F Q Mw τ ξ n L h ≤ β0) ∧ (r_w ≤ h →
        mixedOne X T Hf F Q Mw τ ξ n L h ≤ β1)
  /-- The pair test `Ω₂(h, k, t) ≤ ½(H(a)𝒢_c(k − 1, t) + H(d)𝒢_c(h − 1, t)) + ε` for
  `1 ≤ h, k ≤ R` and `−1 ≤ t ≤ (1 + a + d)/(2hk)`. -/
  pair : ∀ h k t, 1 ≤ h → h ≤ R → 1 ≤ k → k ≤ R → -1 ≤ t →
    t ≤ (1 + (h ^ 2 - 1) + (k ^ 2 - 1)) / (2 * h * k) →
    X.K (h ^ 2 - 1) (k ^ 2 - 1) t + mixedExtra T S F Q Mw τ ξ Mtot h k t ≤ capCredit Hf h k t + ε
  /-- The triple test `Ω₃(x, y, z) = C(x, y, z) + C(x, z, y) + C(y, z, x) − S(x) − S(y) − S(z) ≤ 0`
  for `x, y, z ∈ [−1, 1 − 1/(2R²)]` with nonnegative Gram determinant `1 + 2xyz − x² − y² − z²`. -/
  triple : ∀ x y z, -1 ≤ x → x ≤ 1 - 1 / (2 * R ^ 2) → -1 ≤ y → y ≤ 1 - 1 / (2 * R ^ 2) → -1 ≤ z →
    z ≤ 1 - 1 / (2 * R ^ 2) → 0 ≤ 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2 →
    T.C x y z + T.C x z y + T.C y z x ≤ S x + S y + S z

/-- The length of `V^(m) = (V_0, …, V_(d−m))`, where `V^(0)` has two more entries. -/
def sizeB (d m : ℕ) : ℕ := if m = 0 then d + 3 else d + 1 - m

/-- `V^(m)(t) = (V_0(t), …, V_(d−m)(t))ᵗ` with `V_j(t) = T_j((8t + 1)/7)`, for `m = 0` followed by
`25(t − 1/2)₊` and `25(t − R/2)₊`. -/
noncomputable def VB (d : ℕ) (R : ℝ) (m : ℕ) (t : ℝ) : Fin (sizeB d m) → ℝ :=
  fun j => if (j : ℕ) ≤ d then Vj j t
    else if (j : ℕ) = d + 1 then 25 * max (t - 1 / 2) 0 else 25 * max (t - R / 2) 0

/-- The three-point data of the proof of Proposition 3.7: the matrices `J_0, …, J_d`, with `J_*` of
order 2, and the vectors `V^(m)`. -/
noncomputable def tripleB (d : ℕ) (R : ℝ) (Jstar : Matrix (Fin 2) (Fin 2) ℝ)
    (Jstar0 : Matrix (Fin 2) (Fin (sizeB d 0)) ℝ)
    (Jb : (m : ℕ) → Matrix (Fin (sizeB d m)) (Fin (sizeB d m)) ℝ) : TripleData :=
  ⟨d, 2, sizeB d, Jstar, Jstar0, Jb, VB d R⟩

/-- `δ_h = (1 − g(h))/(1 − g(R))`, as chosen in part (a) of the proof of Proposition 3.7. -/
noncomputable def tauf (R h : ℝ) : ℝ := (1 - g h) / (1 - g R)

/-- `ξ_h = (1, δ_h)ᵗ`, as chosen in part (a) of the proof of Proposition 3.7. -/
noncomputable def xif (R h : ℝ) : Fin 2 → ℝ := ![1, tauf R h]

/-- `L = (n − 24)/(1 − g(R))`, the value of `Σ_i δ_i` when `Σ g = 24`. -/
noncomputable def Lf (n R : ℝ) : ℝ := (n - 24) / (1 - g R)

/-- The certificates of Proposition 3.7 (a): for each row `(|𝒵|, R)` of `(25, 1.021)`,
`(26, 1.070)`, `(27, 1.100)`, some data pass the one-point, pair and triple tests with the choices
of part (a) of the proof (`μ_h = 1`, `W = n`, `δ_h`, `ξ_h` and `L` as above, `ε = 0` and
`β₀ = β₁ = β`) and have `c + nβ < 24` (the paper's `F` and `Q` are quadratic polynomials without
constant term, here any functions; the two extra entries of `V^(0)` come last). -/
def MixedACheck : Prop :=
  ∀ (k : ℕ) (R : ℝ), (k, R) ∈ ([(25, 1.021), (26, 1.070), (27, 1.100)] : List (ℕ × ℝ)) →
    ∃ (X : RadialData) (H : Polynomial ℝ) (S F Q : ℝ → ℝ) (β : ℝ) (d : ℕ) (Jstar :
        Matrix (Fin 2) (Fin 2) ℝ)
      (Jstar0 : Matrix (Fin 2) (Fin (sizeB d 0)) ℝ)
      (Jb : (m : ℕ) → Matrix (Fin (sizeB d m)) (Fin (sizeB d m)) ℝ),
      MixedTests X (tripleB d R Jstar Jstar0 Jb) (fun a =>
          H.eval a) S F Q (fun _ => 1) (tauf R) (xif R)
        R k k (Lf k R) 0 β β ∧
      X.c + k * β < 24

/-- The certificates of Proposition 3.7 (b): for each row `(|𝒵|, n₀, R)` of `(28, 19, 1.32)`,
`(29, 19, 1.32)`, `(30, 20, 1.32)`, `(31, 20, 1.32)`, `(32, 21, 1.32)`, some data as in (a) pass the
one-point, pair and triple tests with the choices of part (b) of the proof (`μ_h = g(h)`, `W = 24`,
`δ_h`, `ξ_h` and `L` as in (a), `ε = 10⁻⁶`) and have `β₁ ≤ β₀` and
`c + n₀β₀ + (n − n₀)β₁ + εn(n − 1) < 24` (the paper has `β₀ > β₁`). -/
def MixedBCheck : Prop :=
  ∀ (k a : ℕ) (R : ℝ),
    (k, a, R) ∈ ([(28, 19, 1.32), (29, 19, 1.32), (30, 20, 1.32),
        (31, 20, 1.32), (32, 21, 1.32)] :
      List (ℕ × ℕ × ℝ)) →
    ∃ (X : RadialData) (H : Polynomial ℝ) (S F Q : ℝ → ℝ) (β0 β1 : ℝ) (d : ℕ)
      (Jstar : Matrix (Fin 2) (Fin 2) ℝ) (Jstar0 : Matrix (Fin 2) (Fin (sizeB d 0)) ℝ)
      (Jb : (m : ℕ) → Matrix (Fin (sizeB d m)) (Fin (sizeB d m)) ℝ),
      MixedTests X (tripleB d R Jstar Jstar0 Jb) (fun a => H.eval a) S F Q g (tauf R) (xif R)
        R k 24 (Lf k R) (1 / 10 ^ 6) β0 β1 ∧
      β1 ≤ β0 ∧ X.c + a * β0 + ((k : ℝ) - a) * β1 + 1 / 10 ^ 6 * ((k : ℝ) * ((k : ℝ) - 1)) < 24

/-- The certificate of Proposition 3.8: `M₀` and `A_1, …, A_p` positive semidefinite with
`c < 37.09697`; `𝒦(a, d, t) ≤ 0` for `1 ≤ h, k ≤ 1.3` and `−1 ≤ t ≤ (1 + a + d)/(2hk)`; and, for
`(μ, α, λ, β) = (1, −0.387246, 0, −0.423031)` and `(41/40, −0.456650, 0.75, −0.443919)`, with
`B_μ(τ) = K₁(2h) + 2μbᵗv(a) + 𝒦(a, a, 1)` and `τ = h − 1 ∈ [0, 0.286365]`, `B_μ(τ) ≤ α − λτ` for
inner and `B_μ(τ) ≤ β` for outer points (the paper's certificate has `p = 10` and positive definite
matrices of orders 4 and 3; here `p` and the orders are any). -/
def ThirtyThreeCheck : Prop :=
  ∃ X : RadialData, X.PSD ∧ X.c < 37.09697 ∧
    (∀ h k t, 1 ≤ h → h ≤ 1.3 → 1 ≤ k → k ≤ 1.3 → -1 ≤ t →
      t ≤ (1 + (h ^ 2 - 1) + (k ^ 2 - 1)) / (2 * h * k) → X.K (h ^ 2 - 1) (k ^ 2 - 1) t ≤ 0) ∧
    (∀ p ∈ ([(1, -0.387246, 0, -0.423031),
        (41 / 40, -0.456650, 0.75, -0.443919)] : List (ℝ × ℝ × ℝ × ℝ)),
      ∀ h, 1 ≤ h → h ≤ 1.286365 →
        (h ≤ r_w → K1 (2 * h) + 2 * p.1 * X.bv (h ^ 2 - 1) + X.K (h ^ 2 - 1) (h ^ 2 - 1) 1
            ≤ p.2.1 - p.2.2.1 * (h - 1)) ∧
        (r_w < h → K1 (2 * h) + 2 * p.1 * X.bv (h ^ 2 - 1) + X.K (h ^ 2 - 1) (h ^ 2 - 1) 1
            ≤ p.2.2.2))

end D4Packing.Reduction
