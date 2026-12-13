/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The fluctuation theorem for currents along Schnakenberg cycles

Andrieux and Gaspard (2007): let a Markov jump process on a finite state space have transition
rates `W(ω → ω')`, with `W(ω → ω') > 0` iff `W(ω' → ω) > 0`, and an irreducible graph of allowed
transitions. Choose a spanning tree `T` of that graph; every remaining edge `l` (a chord, with a
chosen orientation `a_l → b_l`) closes a fundamental cycle `C_l` with the tree path from `b_l`
back to `a_l` (Schnakenberg 1976). The affinity of the cycle is
`𝒜_l = ln ∏_{e ∈ C_l} W(e) / W(-e)`. Let `G_l(t)` be the integrated current along chord `l` (the
number of jumps `a_l → b_l` minus the number of jumps `b_l → a_l` up to time `t`). Then the
generating function `Q(λ) = lim_{t → ∞} -(1/t) ln E[exp(-∑_l λ_l G_l(t))]` exists for every real
`λ`, does not depend on the initial state, and satisfies `Q(λ) = Q(𝒜 - λ)` (equation (39) of
arXiv:cond-mat/0512254).

Applying the Legendre transform of equation (72), `H(α) = sup_λ [Q(λ) - λ·α]`, to this symmetry
gives `H(-α) - H(α) = 𝒜·α`, the chord-current analogue of equation (73), which the source states
for grouped currents. This is an identity for the transform of `Q`, not a statement about
probabilities. Since it follows from `Q_symm` by the transform alone, it is not stated here as a
separate wanted declaration.

The expectation is written through the tilted generator, as in the source's proof: with
`L_λ(ω', ω) = W(ω → ω') exp(-∑_l λ_l s_l(ω, ω'))` for `ω' ≠ ω`, where `s_l(ω, ω')` is `+1` for the
jump `a_l → b_l`, `-1` for `b_l → a_l` and `0` otherwise, and `L_λ(ω, ω) = -∑_{ω' ≠ ω} W(ω → ω')`,
the expectation from the initial state `ω₀` is `∑_{ω'} (exp(t L_λ))(ω', ω₀)` (the Feynman–Kac
representation), which is taken as the definition. `H` is the extended-real Legendre transform
`legendreTransform` of `-Q` at `-α`, with the chords numbered by `Fin (Fintype.card ι)`;
`SchnakenbergNetwork.H_eq_iSup` gives it as the supremum above, in `[-∞, ∞]`. Not recorded here:
the version for macroscopic currents with several mechanisms (equation (69)) and the large-deviation
statement about probabilities (equations (71) and (74)), which needs the Gärtner–Ellis theorem.

Sources: D. Andrieux and P. Gaspard, "Fluctuation theorem for currents and Schnakenberg network
theory", Journal of Statistical Physics 127 (2007) 107–131, arXiv:cond-mat/0512254; equation numbers
are those of the arXiv version (v3): equations (39), (72) and (73); J. Schnakenberg, "Network
theory of microscopic and macroscopic behavior of master equation systems", Reviews of Modern
Physics 48 (1976) 571–585.
-/
module

public import Domains.Biology.Biophysics.CurrentFluctuationTheorem
