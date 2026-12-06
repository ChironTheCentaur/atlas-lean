/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Complex-balanced stochastic mass-action systems are non-explosive

A continuous-time Markov chain on a countable state space `σ` with jump rates `q(x, y) ≥ 0`
(`x ≠ y`) and total rates `q(x) = ∑_{y ≠ x} q(x, y) < ∞` is realized by its jump chain and
holding times: the jump chain `(Y_n)` is a Markov chain with transition probabilities
`q(x, y)/q(x)` (and stays put at absorbing states, `q(x) = 0`), and, given it, independent
exponential clocks `E_n` of rate `1` give the holding times `E_n / q(Y_n)` and the jump times
`T_n = ∑_{k < n} E_k / q(Y_k)`. The process is non-explosive if `T_n → ∞` almost surely.

**Theorem 2** (Anderson–Cappelletti–Koyama–Kurtz 2018). Suppose the rates satisfy Condition 1
(`0 ≤ q(x, y) < ∞`, `q(y) < ∞` for each `y`, `sup_y q(y, x) < ∞` for each `x`), and that a
probability distribution `π` is a constant solution of the forward equation,
`∑_{y ≠ x} π(y) q(y, x) = π(x) q(x)` for every `x` (equation (3)), with
`∑_x π(x) q(x) < ∞` (condition (13)). Then the process is non-explosive whenever the support of
the initial distribution is contained in the support of `π`.

**Theorem 3** (Anderson–Cappelletti–Koyama–Kurtz 2018). For any initial distribution,
complex-balanced stochastic mass-action systems are non-explosive.

Sources: D. F. Anderson, D. Cappelletti, M. Koyama, T. G. Kurtz, "Non-explosivity of
stochastically modeled reaction networks that are complex balanced", Bull. Math. Biol. 80 (2018)
2561–2579, Sections 3–4, Condition 1, equations (3) and (13), Definitions 1, 3 and 4, Theorems 2
and 3 (arXiv:1708.09356).
-/
module

public import Domains.Biology.Biophysics.ComplexBalancedNonExplosion

@[expose] public section

namespace WantedExt.Biology.Biophysics.ComplexBalancedNonExplosionWanted

open MeasureTheory ProbabilityTheory Filter
open MathlibExt.Biology.Dynamics MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

variable {σ : Type*} [DecidableEq σ]

/-- The total jump rate `q(x) = ∑_{y ≠ x} q(x, y)`. -/
noncomputable abbrev totalRate :=
  @Domains.Biology.Biophysics.ComplexBalancedNonExplosion.totalRate

/-- The holding rate: the total rate, or `1` when the total rate is `0`. -/
noncomputable abbrev holdRate :=
  @Domains.Biology.Biophysics.ComplexBalancedNonExplosion.holdRate

/-- The jump quotients of the rates: `q(x, y)/q(x)` for `y ≠ x`, and staying put (`1` at `y = x`,
`0` elsewhere) when the total rate `q(x)` is `0`. -/
noncomputable abbrev jumpProb :=
  @Domains.Biology.Biophysics.ComplexBalancedNonExplosion.jumpProb

/-- **A stationary weight with integrable rates prevents explosion** (Anderson–Cappelletti–
Koyama–Kurtz 2018, Theorem 2).

Source: D. F. Anderson, D. Cappelletti, M. Koyama, T. G. Kurtz, "Non-explosivity of
stochastically modeled reaction networks that are complex balanced", Bull. Math. Biol. 80 (2018)
2561–2579, Theorem 2. -/
theorem ae_tendsto_jumpTime_of_stationary [Countable σ] [MeasurableSpace σ]
    [MeasurableSingletonClass σ] {q : σ → σ → ℝ} (hq : ∀ x y, 0 ≤ q x y)
    (hsum : ∀ x, Summable fun y => if y = x then 0 else q x y)
    (hbdd : ∀ x, BddAbove (Set.range fun y => q y x)) {π : σ → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (hπ1 : HasSum π 1)
    (hfwd : ∀ x, HasSum (fun y => if y = x then 0 else π y * q y x) (π x * totalRate q x))
    (h13 : Summable fun x => π x * totalRate q x) (P : σ → PMF σ)
    (hP : ∀ x y, (P x y).toReal = jumpProb q x y) (x₀ : σ) (hx₀ : π x₀ ≠ 0) :
    ∀ᵐ ω ∂(JumpHold.inputMeasure P),
      Tendsto (JumpHold.jumpTime (holdRate q) x₀ ω) atTop atTop :=
  Domains.Biology.Biophysics.ComplexBalancedNonExplosion.ae_tendsto_jumpTime_of_stationary
    hq hsum hbdd hπ hπ1 hfwd h13 P hP x₀ hx₀

open ComplexBalanced StochasticCRNRegeneration

variable {S ρ : Type*} [Fintype S] [Fintype ρ]

/-- **Complex-balanced stochastic mass-action systems are non-explosive** (Anderson–Cappelletti–
Koyama–Kurtz 2018, Theorem 3).

Source: D. F. Anderson, D. Cappelletti, M. Koyama, T. G. Kurtz, "Non-explosivity of
stochastically modeled reaction networks that are complex balanced", Bull. Math. Biol. 80 (2018)
2561–2579, Theorem 3. -/
theorem ae_tendsto_jumpTime_of_isComplexBalanced (N : ReactionNetwork S ρ)
    {κ : ρ → ℝ} (hκ : ∀ r, 0 < κ r) {c : S → ℝ} (hc : ∀ s, 0 < c s)
    (hcb : N.IsComplexBalanced κ c) (x₀ : S → ℕ) :
    ∀ᵐ ω ∂(massAction N κ fun r => (hκ r).le).inputMeasure,
      Tendsto ((massAction N κ fun r => (hκ r).le).jumpTime x₀ ω) atTop atTop :=
  Domains.Biology.Biophysics.ComplexBalancedNonExplosion.ae_tendsto_jumpTime_of_isComplexBalanced
    N hκ hc hcb x₀

end WantedExt.Biology.Biophysics.ComplexBalancedNonExplosionWanted
