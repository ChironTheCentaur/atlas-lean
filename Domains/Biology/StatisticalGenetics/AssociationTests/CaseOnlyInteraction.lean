/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Case-only odds ratios and multiplicative interaction

For binary genotype $G$, exposure $E$ and disease $D$, the positive case and non-case cell
masses are $(a,b)$, $(c,d)$, $(e,f)$ and $(g,h)$ in strata $(G,E) = (0,0), (1,0), (0,1), (1,1)$,
respectively. If $G$ and $E$ are independent among non-cases, equivalently $bh = df$, the
multiplicative odds-ratio interaction equals the case-only odds ratio $ag/(ce)$. The identity
uses neither population independence nor a rare-disease approximation. Counts and normalized
masses give the same ratios, so no normalization hypothesis is needed.

A second result gives a positive table with dependence among non-cases and in the population,
with both multiplicative interactions equal to $1$ but the case-only odds ratio different from $1$.

## References

* Tyler J. VanderWeele, Sonia Hernández-Díaz and Miguel A. Hernán,
  *Case-only gene-environment interaction studies: when does association imply mechanistic
  interaction?*, Genetic Epidemiology 34 (2010), 327–334, Table 1 and Appendix A
  (Independence Assumption of the Case-Only Study).
  <https://pmc.ncbi.nlm.nih.gov/articles/PMC3112477/>
* Walter W. Piegorsch, Clarice R. Weinberg and Jack A. Taylor,
  *Non-hierarchical logistic models and case-only designs for assessing susceptibility in
  population-based case-control studies*, Statistics in Medicine 13 (1994), 153–162,
  the odds-ratio derivation credited in Appendix A of the preceding paper.
  <https://pubmed.ncbi.nlm.nih.gov/8122051/>
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.CaseOnlyInteractionWanted

/-- The risk-ratio interaction `SRR = RR_ge / (RR_g RR_e)` for cell masses `a, …, h` (cases and
non-cases at `(G, E) = (0, 0), (1, 0), (0, 1), (1, 1)`), where each relative risk compares the risk
in a cell with the risk `a / (a + b)` in the doubly unexposed cell. It is meaningful for positive
cell masses; if any denominator is `0`, Lean's convention `x / 0 = 0` applies. -/
noncomputable def riskRatioInteraction (a b c d e f g h : ℝ) : ℝ :=
  (g / (g + h) / (a / (a + b))) /
    ((c / (c + d) / (a / (a + b))) * (e / (e + f) / (a / (a + b))))

/-- The odds-ratio interaction `SOR = OR_ge / (OR_g OR_e)`, with `OR_g = b c / (a d)`,
`OR_e = b e / (a f)` and `OR_ge = b g / (a h)`. It is meaningful for positive cell masses; if any
denominator is `0`, Lean's convention `x / 0 = 0` applies. -/
noncomputable def oddsRatioInteraction (a b c d e f g h : ℝ) : ℝ :=
  (b * g / (a * h)) / ((b * c / (a * d)) * (b * e / (a * f)))

/-- The case-only odds ratio `a g / (c e)` between genotype and exposure among the cases. It is
meaningful when `c e ≠ 0`; if `c e = 0`, Lean's convention `x / 0 = 0` makes the value `0`. -/
noncomputable def caseOnlyOddsRatio (a c e g : ℝ) : ℝ :=
  a * g / (c * e)

/-- **Case-only odds ratio under non-case independence** (Piegorsch, Weinberg and Taylor 1994;
VanderWeele et al. 2010, Appendix A). Let the eight cell masses `a, b, c, d, e, f, g, h` be
positive. If `G` and `E` are independent among the non-cases, `b h = d f`, then
`SOR = a g / (c e)`.

Source: VanderWeele et al. (2010), Appendix A, crediting Piegorsch et al. (1994). -/
theorem oddsRatioInteraction_eq_caseOnly {a b c d e f g h : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hind : b * h = d * f) :
    oddsRatioInteraction a b c d e f g h = caseOnlyOddsRatio a c e g := by
  unfold oddsRatioInteraction caseOnlyOddsRatio
  calc
    _ = a * g / (c * e) * (d * f / (b * h)) := by field_simp
    _ = _ := by rw [← hind, div_self (mul_ne_zero hb.ne' hh.ne'), mul_one]

/-- **Under dependence, the case-only odds ratio can differ from `1` without interaction.** There
are positive cell masses `a, b, c, d, e, f, g, h` with no multiplicative interaction on either
scale, `SRR = 1` and `SOR = 1`, whose case-only odds ratio `a g / (c e)` is not `1`; in such a law
`G` and `E` are dependent (VanderWeele et al. 2010). This is a counterexample: it exhibits one
such law, not a failure in every law where `G` and `E` are dependent.

Source: VanderWeele et al. (2010), on the sensitivity of the design to the independence
assumption; the example is derived. -/
theorem exists_caseOnly_ne_one :
    ∃ a b c d e f g h : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧ 0 < g ∧ 0 < h ∧
      riskRatioInteraction a b c d e f g h = 1 ∧ oddsRatioInteraction a b c d e f g h = 1 ∧
      caseOnlyOddsRatio a c e g ≠ 1 := by
  -- In each stratum the case and non-case masses are equal, so its risk is `1/2` and odds are `1`.
  refine ⟨1 / 6, 1 / 6, 1 / 12, 1 / 12, 1 / 12, 1 / 12, 1 / 6, 1 / 6, ?_⟩
  norm_num [riskRatioInteraction, oddsRatioInteraction, caseOnlyOddsRatio]

open Filter Topology in
/-- **Case-only odds ratio under population independence** (VanderWeele et al. 2010,
Background). Let the eight cell masses `a, b, c, d, e, f, g, h` be positive. If `G` and `E` are
independent in the population, `(g + h)(a + b) = (c + d)(e + f)`, then `SRR = a g / (c e)`.

Source: VanderWeele et al. (2010), Background, crediting Yang et al. (1999) and Schmidt and
Schaid (1999). -/
public theorem riskRatioInteraction_eq_caseOnly {a b c d e f g h : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hind : (g + h) * (a + b) = (c + d) * (e + f)) :
    riskRatioInteraction a b c d e f g h = caseOnlyOddsRatio a c e g := by
  have hab : 0 < a + b := add_pos ha hb
  have hcd : 0 < c + d := add_pos hc hd
  have hef : 0 < e + f := add_pos he hf
  have hgh : 0 < g + h := add_pos hg hh
  unfold riskRatioInteraction caseOnlyOddsRatio
  calc
    _ = a * g / (c * e) * ((c + d) * (e + f) / ((g + h) * (a + b))) := by
        field_simp [ha.ne', hc.ne', he.ne', hg.ne', hab.ne', hcd.ne', hef.ne', hgh.ne']
    _ = _ := by rw [← hind, div_self (mul_ne_zero hgh.ne' hab.ne'), mul_one]

open Filter Topology in
/-- **Rare-disease limit** (VanderWeele et al. 2010). Let `G` and `E` be independent in the
population with `P(G = 1) = π_G ∈ (0, 1)` and `P(E = 1) = π_E ∈ (0, 1)`, and let the disease risk
in cell `(G, E) = (i, j)` be `ε ρ_{ij}` with `ρ_{00} = 1` and positive relative risks
`ρ_{10}, ρ_{01}, ρ_{11}`. Write the cell masses as risk times population frequency for cases and
`(1 - risk)` times frequency for non-cases. Then the odds-ratio interaction tends to
`ρ_{11} / (ρ_{10} ρ_{01})`, the risk-ratio interaction, as `ε → 0⁺`.

Source: VanderWeele et al. (2010), Background and Appendix A (the rare-disease approximation),
derived as a limit. -/
public theorem tendsto_oddsRatioInteraction_rare {πG πE ρ10 ρ01 ρ11 : ℝ}
    (hG0 : 0 < πG) (hG1 : πG < 1) (hE0 : 0 < πE) (hE1 : πE < 1) (h10 : 0 < ρ10) (h01 : 0 < ρ01)
    (h11 : 0 < ρ11) :
    Tendsto (fun ε : ℝ => oddsRatioInteraction
        (ε * ((1 - πG) * (1 - πE))) ((1 - ε) * ((1 - πG) * (1 - πE)))
        (ε * ρ10 * (πG * (1 - πE))) ((1 - ε * ρ10) * (πG * (1 - πE)))
        (ε * ρ01 * ((1 - πG) * πE)) ((1 - ε * ρ01) * ((1 - πG) * πE))
        (ε * ρ11 * (πG * πE)) ((1 - ε * ρ11) * (πG * πE)))
      (𝓝[>] 0) (𝓝 (ρ11 / (ρ10 * ρ01))) := by
  have h1G : 0 < 1 - πG := sub_pos.mpr hG1
  have h1E : 0 < 1 - πE := sub_pos.mpr hE1
  let f : ℝ → ℝ := fun ε =>
    (ρ11 / (ρ10 * ρ01)) * ((1 - ε * ρ10) * (1 - ε * ρ01) / ((1 - ε) * (1 - ε * ρ11)))
  have hcont : ContinuousAt f 0 := by
    refine ContinuousAt.mul continuousAt_const (ContinuousAt.div ?_ ?_ (by norm_num))
    · exact ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).mul
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)))
    · exact ((continuousAt_const.sub continuousAt_id).mul
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)))
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (ρ11 / (ρ10 * ρ01))) := by
    have h0 : f 0 = ρ11 / (ρ10 * ρ01) := by simp [f]
    rw [← h0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  let δ : ℝ := min 1 (min (1 / ρ10) (min (1 / ρ01) (1 / ρ11)))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (one_div_pos.mpr h10)
    (lt_min (one_div_pos.mpr h01) (one_div_pos.mpr h11)))
  have hev : f =ᶠ[𝓝[>] 0] fun ε : ℝ => oddsRatioInteraction
      (ε * ((1 - πG) * (1 - πE))) ((1 - ε) * ((1 - πG) * (1 - πE)))
      (ε * ρ10 * (πG * (1 - πE))) ((1 - ε * ρ10) * (πG * (1 - πE)))
      (ε * ρ01 * ((1 - πG) * πE)) ((1 - ε * ρ01) * ((1 - πG) * πE))
      (ε * ρ11 * (πG * πE)) ((1 - ε * ρ11) * (πG * πE)) := by
    refine eventually_of_mem (Ioo_mem_nhdsGT hδ) fun ε hε => ?_
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε10 : ε * ρ10 < 1 := by
      have hlt : ε < 1 / ρ10 :=
        lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (min_le_left _ _))
      exact (lt_div_iff₀ h10).mp hlt
    have hε01 : ε * ρ01 < 1 := by
      have hlt : ε < 1 / ρ01 := lt_of_lt_of_le hε.2
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      exact (lt_div_iff₀ h01).mp hlt
    have hε11 : ε * ρ11 < 1 := by
      have hlt : ε < 1 / ρ11 := lt_of_lt_of_le hε.2
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      exact (lt_div_iff₀ h11).mp hlt
    have h1e : 0 < 1 - ε := sub_pos.mpr hε1
    have h1e10 : 0 < 1 - ε * ρ10 := sub_pos.mpr hε10
    have h1e01 : 0 < 1 - ε * ρ01 := sub_pos.mpr hε01
    have h1e11 : 0 < 1 - ε * ρ11 := sub_pos.mpr hε11
    dsimp only [f]
    unfold oddsRatioInteraction
    field_simp [hG0.ne', h1G.ne', hE0.ne', h1E.ne', h10.ne', h01.ne', h11.ne',
      hε0.ne', h1e.ne', h1e10.ne', h1e01.ne', h1e11.ne']
  exact hlim.congr' hev

end WantedExt.Biology.StatisticalGenetics.CaseOnlyInteractionWanted
