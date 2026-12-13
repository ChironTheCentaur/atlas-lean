/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# At most `2n - 1` steady states in the `n`-site futile cycle

The `n`-site sequential distributive phosphorylation–dephosphorylation cycle (`n ≥ 1`) has the
`3n + 3` species `S_0, …, S_n`, `ES_0, …, ES_{n-1}`, `FS_1, …, FS_n`, `E` and `F`, and the `6n`
reactions, for `j = 0, …, n - 1`,
`S_j + E → ES_j` (`kon_j`), `ES_j → S_j + E` (`koff_j`), `ES_j → S_{j+1} + E` (`kcat_j`),
`S_{j+1} + F → FS_{j+1}` (`lon_j`), `FS_{j+1} → S_{j+1} + F` (`loff_j`),
`FS_{j+1} → S_j + F` (`lcat_j`),
with full mass-action kinetics and all `6n` rate constants positive. Writing `s_i`, `c_j`,
`d_{j+1}`, `e`, `f` for the concentrations, the conserved totals are
`E_tot = e + ∑_j c_j`, `F_tot = f + ∑_j d_{j+1}` and `S_tot = ∑_i s_i + ∑_j c_j + ∑_j d_{j+1}`.

**Theorem 3** (Wang–Sontag 2008). For every choice of positive rate constants `κ` and positive
totals `C = (E_tot, F_tot, S_tot)`, the system has at most `2n - 1` positive steady states: the
set of states with every concentration positive, the mass-action field zero, and the totals
equal to `C` has at most `2n - 1` points.

The bound counts distinct states (`Set.encard`), so it also asserts finiteness. The journal
version is followed; its arXiv preprint has index typos in the reaction list. The concentration
of `FS_{j+1}` is stored at index `j`.

Sources: L. Wang, E. D. Sontag, "On the number of steady states in a multiple futile cycle",
J. Math. Biol. 57 (2008) 29–52, Section 3, Eqs. (1)–(2), and Section 4.2, Theorem 3
(arXiv:0704.0036).
-/
module

public import Domains.Biology.Biophysics.FutileCycleSteadyStates

@[expose] public section

namespace WantedExt.Biology.Biophysics.FutileCycleSteadyStatesWanted

/-- A state of the `n`-site futile cycle. -/
abbrev State := Domains.Biology.Biophysics.FutileCycleSteadyStates.State

/-- The `6n` rate constants of the `n`-site futile cycle. -/
abbrev Rates := Domains.Biology.Biophysics.FutileCycleSteadyStates.Rates

/-- The positive steady states with totals `(Etot, Ftot, Stot)`. -/
abbrev positiveSteadyStates :=
  @Domains.Biology.Biophysics.FutileCycleSteadyStates.positiveSteadyStates

/-- **At most `2n - 1` positive steady states** (Wang–Sontag 2008, Theorem 3). For every `n ≥ 1`,
every choice of the `6n` rate constants with all of them positive, and all positive totals
`Etot`, `Ftot`, `Stot`, the set of states of the `n`-site futile cycle whose concentrations are
all positive, at which the mass-action vector field vanishes, and whose conserved totals are
`(Etot, Ftot, Stot)` has at most `2n - 1` elements (in particular it is finite).

Source: L. Wang, E. D. Sontag, J. Math. Biol. 57 (2008) 29–52, Theorem 3. -/
theorem encard_positiveSteadyStates_le {n : ℕ} (hn : 1 ≤ n) (κ : Rates n)
    (hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j) (hkcat : ∀ j, 0 < κ.kcat j)
    (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j) (hlcat : ∀ j, 0 < κ.lcat j)
    {Etot Ftot Stot : ℝ} (hE : 0 < Etot) (hF : 0 < Ftot) (hS : 0 < Stot) :
    (positiveSteadyStates κ Etot Ftot Stot).encard ≤ (2 * n - 1 : ℕ) :=
  Domains.Biology.Biophysics.FutileCycleSteadyStates.encard_positiveSteadyStates_le
    hn κ hkon hkoff hkcat hlon hloff hlcat hE hF hS

end WantedExt.Biology.Biophysics.FutileCycleSteadyStatesWanted
