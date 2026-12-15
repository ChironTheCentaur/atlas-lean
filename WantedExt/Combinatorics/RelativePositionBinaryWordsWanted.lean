/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Stream.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Instances.EReal.Lemmas
public import MathlibExt.Combinatorics.InfiniteWord.FibonacciWord
public import MathlibExt.Combinatorics.InfiniteWord.ThueMorse
public import MathlibExt.Combinatorics.Words.AntitoneRelativePosition
public import MathlibExt.Combinatorics.Words.BalancedPrefixPositions
public import MathlibExt.Combinatorics.Words.BoundedRunPositions
public import MathlibExt.Combinatorics.Words.ClonedWordPositions
public import MathlibExt.Combinatorics.Words.EquilibriousWord
public import MathlibExt.Combinatorics.Words.FibonacciIccanobiF
public import MathlibExt.Combinatorics.Words.GoldenEigenvector
public import MathlibExt.Combinatorics.Words.LetterPositionReconstruction
public import MathlibExt.Combinatorics.Words.MetallicEigenvector
public import MathlibExt.Combinatorics.Words.MonotoneRelativePosition
public import MathlibExt.Combinatorics.Words.PeriodicRelativePosition
public import MathlibExt.Combinatorics.Words.PisaEigenvector
public import MathlibExt.Combinatorics.Words.PisaRelativePosition
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
public import MathlibExt.Combinatorics.Words.RelativePositionFrequency
public import MathlibExt.Combinatorics.Words.RelativePositionIncrements
public import MathlibExt.Combinatorics.Words.RelativePositionInjective
public import MathlibExt.Combinatorics.Words.RelativePositionRuns

/-!
# Relative position in binary words (Coons–Ramsey–Strungaru)

Statements from Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position
in Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5
(arXiv:2410.12173, TeX source read for the definitions).

Conventions. An infinite binary word `w = ℓ₀ ℓ₁ ℓ₂ ⋯` is a function `ℕ → Bool`, with the
letter `a` encoded as `true` and `b` as `false`. The paper's `𝒲` (both letters occur
infinitely often) is `BothLettersInfinite`, and `a𝒲` adds `w 0 = true`. The paper's
functions on `ℕ = {1, 2, …}` are functions `ℕ → _` used only at `n ≥ 1`; the difference
sequence is `Δs(n) = s(n+1) - s(n)`. "Increasing" in the paper means non-decreasing.
The reflection `w̄` is `fun i => !w i`, the prefix operator `Pre_u(w) = u w` is Mathlib's
`u ++ₛ w`, the cloning substitution `φ_k(w)` is `fun i => w (i / k)`, and the counting function
`#_α(m)` counts the letters `α` among the first `m` letters `ℓ₀ ⋯ ℓ_{m-1}`.
The Fibonacci word `f = abaab⋯` is `fun i => !fibInf i` (`fibInf` encodes `a` as `false`), so
`f̄ = fibInf`, and `ϱ_F^n(a)` is `(fibWord n).map (!·)`. The Thue–Morse word `t = abba⋯` is
`fun i => !thueMorse i`. A one-sided fixed point of a substitution `ϱ` is a word `w` with
`IsSubstitutionImage ϱ w w`, and the substitution matrix of `ϱ` has entries
`M₁₁ = |ϱ(a)|_a`, `M₁₂ = |ϱ(b)|_a`, `M₂₁ = |ϱ(a)|_b`, `M₂₂ = |ϱ(b)|_b`.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Topology in
/-- **Letter frequencies and mean positions of primitive fixed points.** Let $\varrho$ be a
substitution on the letters $a, b$ with substitution matrix $M$, where $M_{11} = |\varrho(a)|_a$,
$M_{12} = |\varrho(b)|_a$, $M_{21} = |\varrho(a)|_b$ and $M_{22} = |\varrho(b)|_b$ ($|v|_x$ is
the number of letters $x$ in $v$). Suppose $\varrho$ is primitive (some power of $M$ has all
entries positive), and let $u > 0$ and $\lambda$ be real numbers with
$M (u, 1)^T = \lambda (u, 1)^T$. Let $w$ be a one-sided fixed point of $\varrho$ (so
$\varrho(w) = w$) in which both letters occur infinitely often. Let $N_a(n)$ and $N_b(n)$ be the
numbers of letters $a$ and $b$ among the first $n$ letters of $w$, let $p_a(n)$ and $p_b(n)$ be
the positions of the $n$-th $a$ and the $n$-th $b$ in $w$, and let $r(n) = p_b(n) - p_a(n)$.
Then, as $n \to \infty$, $N_a(n)/n \to u/(u + 1)$, $N_b(n)/n \to 1/(u + 1)$,
$p_a(n)/n \to 1 + 1/u$, $p_b(n)/n \to u + 1$ and $r(n)/n \to u - 1/u$, and each of these five
limits lies in the subfield $\mathbb{Q}(\lambda)$ of $\mathbb{R}$.

A positive eigenvector of a primitive matrix belongs to its Perron–Frobenius eigenvalue, so
$(u, 1)^T$ is a right Perron–Frobenius eigenvector of $M$ and $\lambda$ is its eigenvalue.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Lemma 32
(`jis-2025-25.1.5-lem-32`). -/
public theorem_wanted primitive_fixed_point_mean_values (ϱ : Bool → List Bool) (hprim : ∃ p, ∀ i j,
    0 < ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
    (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j)
    {u c : ℝ} (hu : 0 < u)
        (heig : ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
        (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec ![u, 1] =
        c • ![u, 1])
    {w : ℕ → Bool} (hw : BothLettersInfinite w) (hfix : IsSubstitutionImage ϱ w w) :
    Tendsto (fun n : ℕ => (letterCount w true n : ℝ) / n) atTop (𝓝 (u / (u + 1))) ∧
      Tendsto (fun n : ℕ => (letterCount w false n : ℝ) / n) atTop (𝓝 (1 / (u + 1))) ∧
      Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 (1 + 1 / u)) ∧
      Tendsto (fun n : ℕ => (letterPosition w false n : ℝ) / n) atTop (𝓝 (u + 1)) ∧
      Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 (u - 1 / u)) ∧
      ∀ x ∈ ({u / (u + 1), 1 / (u + 1), 1 + 1 / u, u + 1, u - 1 / u} : Set ℝ),
        x ∈ IntermediateField.adjoin ℚ {c}

open Filter Topology in
/-- **Relative position asymptotic to $n$ and the golden ratio.** Let $\varrho$ be a substitution
on the letters $a, b$ with substitution matrix $M$, where $M_{11} = |\varrho(a)|_a$,
$M_{12} = |\varrho(b)|_a$, $M_{21} = |\varrho(a)|_b$ and $M_{22} = |\varrho(b)|_b$ ($|v|_x$ is
the number of letters $x$ in $v$), and suppose $\varrho$ is primitive (some power of $M$ has all
entries positive). Let $w$ be a one-sided fixed point of $\varrho$ (so $\varrho(w) = w$) in which
both letters occur infinitely often, let $p_a(n)$ and $p_b(n)$ be the positions of the $n$-th $a$
and the $n$-th $b$ in $w$, and let $r(n) = p_b(n) - p_a(n)$. Then $r(n)/n \to 1$ as
$n \to \infty$ if and only if $(\varphi, 1)^T$ is an eigenvector of $M$, where
$\varphi = (1 + \sqrt 5)/2$ is the golden ratio.

Since $(\varphi, 1)^T$ is positive, this is the same as being a right Perron–Frobenius
eigenvector of $M$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Lemma 41
(`jis-2025-25.1.5-lem-41`). -/
public theorem_wanted primitive_relativePosition_div_tendsto_one_iff (ϱ : Bool → List Bool)
    (hprim : ∃ p, ∀ i j, 0 < ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
        (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j)
    {w : ℕ → Bool} (hw : BothLettersInfinite w) (hfix : IsSubstitutionImage ϱ w w) :
    Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 1) ↔
      ∃ c : ℝ, ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
          (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec
          ![Real.goldenRatio, 1] = c • ![Real.goldenRatio, 1]

open Filter Topology in
/-- **Frequency and position criteria for an eigenvector of a primitive substitution.** Let
$j \ge 1$ and $m \ge 1$ be natural numbers with $m \ne j + 1$, and let
$\tau = (j + \sqrt{j^2 + 4m})/2$. Let
$\varrho$ be a substitution on the letters $a, b$ with substitution matrix $M$, where
$M_{11} = |\varrho(a)|_a$, $M_{12} = |\varrho(b)|_a$, $M_{21} = |\varrho(a)|_b$ and
$M_{22} = |\varrho(b)|_b$ ($|v|_x$ is the number of letters $x$ in $v$). Suppose $\varrho$ is
primitive (some power of $M$ has all entries positive), and let $w$ be a one-sided fixed point
of $\varrho$ (so $\varrho(w) = w$). Let $N_a(n)$ and $N_b(n)$ be the numbers of letters $a$ and
$b$ among the first $n$ letters of $w$, let $p_a(n)$ and $p_b(n)$ be the positions (counted from
$0$) of the $n$-th $a$ and the $n$-th $b$ in $w$, and let $r(n) = p_b(n) - p_a(n)$. Then the
following are equivalent, all limits taken as $n \to \infty$:
(i) $N_a(n)/n \to (\tau - m)/(j + 1 - m)$;
(ii) $N_b(n)/n \to (j + 1 - \tau)/(j + 1 - m)$;
(iii) $p_a(n)/n \to 1 + (\tau - j)/m$;
(iv) $p_b(n)/n \to \tau + 1$;
(v) $r(n)/n \to ((m - 1)\tau + j)/m$;
(vi) $p_a(n)/n$ converges to some real number $q$ and $r(n)/n \to (m - 1)q + j + 1 - m$;
(vii) $(\tau, 1)^T$ is an eigenvector of $M$.

The hypothesis $m \ne j + 1$ is added to the paper's statement: for $m = j + 1$ one has
$\tau = j + 1 = m$, so (i) and (ii) read $0/0$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Proposition 62
(`jis-2025-25.1.5-prop-62`). -/
public theorem_wanted pisa_frequency_tfae (j m : ℕ) (hj : 1 ≤ j) (hm : 1 ≤ m) (hjm : m ≠ j + 1)
    (ϱ : Bool → List Bool) (hprim : ∃ p, ∀ i j, 0 <
        ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
        (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j)
    {w : ℕ → Bool} (hfix : IsSubstitutionImage ϱ w w) :
    let τ : ℝ := (j + Real.sqrt (j ^ 2 + 4 * m)) / 2
    [Tendsto (fun n : ℕ => (letterCount w true n : ℝ) / n) atTop (𝓝 ((τ - m) / (j + 1 - m))),
      Tendsto (fun n : ℕ => (letterCount w false n : ℝ) / n) atTop (𝓝 ((j + 1 - τ) / (j + 1 - m))),
      Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 (1 + (τ - j) / m)),
      Tendsto (fun n : ℕ => (letterPosition w false n : ℝ) / n) atTop (𝓝 (τ + 1)),
      Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 (((m - 1) * τ + j) / m)),
      ∃ q : ℝ, Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 q) ∧
        Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 ((m - 1) * q + (j + 1 - m))),
      ∃ c : ℝ, ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
          (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec ![τ,
          1] = c • ![τ, 1]].TFAE

open Filter Topology in
/-- **Primitive substitutions with asymptotically linear relative position.** Let $\varrho$ be a
substitution on the letters $a, b$ with substitution matrix $M$, where $M_{11} = |\varrho(a)|_a$,
$M_{12} = |\varrho(b)|_a$, $M_{21} = |\varrho(a)|_b$ and $M_{22} = |\varrho(b)|_b$ ($|v|_x$ is
the number of letters $x$ in $v$). Suppose $\varrho$ is primitive (some power of $M$ has all
entries positive), and let $w$ be a one-sided fixed point of $\varrho$ (so $\varrho(w) = w$) in
which both letters occur infinitely often. Let $p_a(n)$ and $p_b(n)$ be the positions of the
$n$-th $a$ and the $n$-th $b$ in $w$, let $r(n) = p_b(n) - p_a(n)$, let $k \ge 1$ be a natural
number and let $\tau = (k + \sqrt{k^2 + 4})/2$. With all limits taken as $n \to \infty$:
(a) the following are equivalent: $r(n)/n \to k$; $(\tau, 1)^T$ is an eigenvector of $M$;
$M$ has rows $(km + t, m)$ and $(m, t)$ for some natural numbers $m \ge 1$ and $t \ge 0$.
(b) the following are equivalent: $r(n)/n \to -k$; $(1, \tau)^T$ is an eigenvector of $M$;
$M$ has rows $(t, m)$ and $(m, km + t)$ for some natural numbers $m \ge 1$ and $t \ge 0$.
(c) the following are equivalent: $r(n)/n \to 0$; $(1, 1)^T$ is an eigenvector of $M$;
$M_{11} + M_{12} = M_{21} + M_{22}$.

These vectors are positive, so being an eigenvector of the primitive matrix $M$ is the same as
being its right Perron–Frobenius eigenvector.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 67
(`jis-2025-25.1.5-thm-67`). -/
public theorem_wanted primitive_asymptotically_linear_classification (ϱ : Bool → List Bool)
    (hprim : ∃ p, ∀ i j, 0 < ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
        (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j)
    {w : ℕ → Bool} (hw : BothLettersInfinite w) (hfix : IsSubstitutionImage ϱ w w)
    (k : ℕ) (hk : 1 ≤ k) :
    let τ : ℝ := (k + Real.sqrt (k ^ 2 + 4)) / 2
    [Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 (k : ℝ)),
        ∃ c : ℝ, ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
            (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec ![τ,
            1] = c • ![τ, 1],
        ∃ m n : ℕ, 1 ≤ m ∧ (!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
            (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) = !![k * m + n, m; m, n]].TFAE ∧
      [Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 (-(k : ℝ))),
        ∃ c : ℝ, ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
            (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec ![1,
            τ] = c • ![1, τ],
        ∃ m n : ℕ, 1 ≤ m ∧ (!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
            (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) = !![n, m; m, k * m + n]].TFAE ∧
      [Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 0),
        ∃ c : ℝ, ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
            (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec ![1,
            1] = c • ![1, 1],
        (!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
            (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) 0 0 +
            (!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
            (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) 0 1 =
            (!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
            (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) 1 0 +
            (!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
            (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) 1 1].TFAE

end

end MetaMathlibExt
