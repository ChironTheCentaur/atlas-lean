/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCT2ShellOneSidedClose
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCT2SingleCurrentMixing

/-!
# The 4D master on Core 2 alone (P35-C24e)

Plumbing only; no new mathematics. Here `G = freePhysTwoPoint 4 β_c(4)`. Reference:
Aizenman-Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising and φ⁴₄
models* (Ann. Math. 2021), §5-§6 and Appendix A.

#171's master `adc_4d_master_of_k3Hyp_oneSided_singleMix` takes, besides Core 2, two tower-2
inputs on the infinite-bubble branch. Both are now theorems with no named Props:

* `exists_infVol4T2ShellOneSided5` (#175): `InfVol4T2ShellOneSided5 θ` for some `θ ≥ 0`, `θ → 0`;
* `exists_infVol4SingleCurrentBoxMixingGood_t2` (#176): good-source single-current box mixing
  `InfVol4SingleCurrentBoxMixingGood t2T t2Rhi t2Out t2Good1 ε` for some `ε ≥ 0`, `ε → 0`.

Plugging them in leaves Core 2 as the only hypothesis.

## Main results

* `adc_4d_master_of_k3Hyp`: `(3 m₂² - m₄)/m₂² → 0` and `m₂ → ∞` from `K3Perm6BoundHyp C₃`,
  any `C₃ ≥ 0`.
* `adc_4d_master_of_k3Perm6`: the same from #155's `K3Perm6Bound C₃`, any `C₃ ≥ 0`.
* `adc_4d_master_of_fourCurrDom`: the same from #171's `FourCurrClusterDom2`.
* `adc_4d_master_of_derivZero`: the same from #166's `K2SlackDerivZeroNonneg`.

## Planner claims checked

* The two headlines are stated exactly as #171's `hOS` and `hSM` need them (same `t2T`, `t2Rhi`,
  `t2Out`, `t2Good1`); they are used here verbatim, as constant functions of the non-summability
  hypothesis.
* #175's `adc_4d_master_of_derivZero_singleMix` still takes `hSM`; the name used here,
  `adc_4d_master_of_derivZero`, does not clash with it.
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Triviality

open Filter Topology

/-- **The 4D master on Core 2 alone, `K3Perm6BoundHyp` form (P35-C24e).**
`(3 m₂² - m₄)/m₂² → 0` and `m₂ → ∞` from `K3Perm6BoundHyp C₃` for any `C₃ ≥ 0`. -/
theorem adc_4d_master_of_k3Hyp {C₃ : ℝ} (hC₃ : 0 ≤ C₃) (hk3 : K3Perm6BoundHyp C₃) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨θ, hθ, hθt, hOS⟩ := exists_infVol4T2ShellOneSided5
  obtain ⟨ε, hε, hεt, hSM⟩ := exists_infVol4SingleCurrentBoxMixingGood_t2
  exact adc_4d_master_of_k3Hyp_oneSided_singleMix hC₃ hk3 hθ hθt hε hεt (fun _ => hOS)
    (fun _ => hSM)

/-- **The 4D master on Core 2 alone (P35-C24e).** `(3 m₂² - m₄)/m₂² → 0` and `m₂ → ∞` from
#155's `K3Perm6Bound C₃` for any `C₃ ≥ 0`. -/
theorem adc_4d_master_of_k3Perm6 {C₃ : ℝ} (hC₃ : 0 ≤ C₃) (hk3 : K3Perm6Bound C₃) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨θ, hθ, hθt, hOS⟩ := exists_infVol4T2ShellOneSided5
  obtain ⟨ε, hε, hεt, hSM⟩ := exists_infVol4SingleCurrentBoxMixingGood_t2
  exact adc_4d_master_of_k3Perm6_oneSided_singleMix hC₃ hk3 hθ hθt hε hεt (fun _ => hOS)
    (fun _ => hSM)

/-- **The 4D master on four-current domination alone.** From #171's `FourCurrClusterDom2`,
through `K3Perm6Bound 1`. -/
theorem adc_4d_master_of_fourCurrDom (hD : FourCurrClusterDom2) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  exact adc_4d_master_of_k3Perm6 zero_le_one (k3Perm6Bound_one_of_fourCurrDom hD)

/-- **The 4D master on `K2SlackDerivZeroNonneg` alone.** #175's
`adc_4d_master_of_derivZero_singleMix` with `hSM` discharged by #176. -/
theorem adc_4d_master_of_derivZero (hD : K2SlackDerivZeroNonneg) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨ε, hε, hεt, hSM⟩ := exists_infVol4SingleCurrentBoxMixingGood_t2
  exact adc_4d_master_of_derivZero_singleMix hD hε hεt (fun _ => hSM)

end Triviality
end Ising
end StatMech
