/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.Smolensky

/-!
# Parity is not in AC0

The parity language is not in `AC0`: every mod-free circuit family is in particular an
`AC0[mod 3]` circuit family, so `parityDec ∉ AC0` follows immediately from Smolensky's
theorem `parityDec ∉ AC0Mod 3`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ParityNotInAC0

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

private theorem ac0_subset_ac0Mod (m : ℕ) : AC0 ⊆ AC0Mod m := by
  rintro L ⟨d, p, C, hC⟩
  refine ⟨d, p, C, fun n => ?_⟩
  obtain ⟨hwf, hmf, hlen, hdep, hev⟩ := hC n
  refine ⟨hwf, fun g hg => ?_, hlen, hdep, hev⟩
  have h := hmf g hg
  cases g <;> simp_all

/-- **Parity is not in AC0.** The parity language, which accepts a bitstring exactly when an odd
number of its entries are true, is not in the class $\mathsf{AC}^0$.

Source: M. Furst, J. Saxe, and M. Sipser, "Parity, circuits, and the polynomial-time hierarchy",
Mathematical Systems Theory 17 (1984), 13-27; M. Ajtai, "Σ₁¹-formulae on finite structures",
Annals of Pure and Applied Logic 24 (1983), 1-48; J. Håstad, "Almost optimal lower bounds for
small depth circuits", Proceedings of the Eighteenth Annual ACM Symposium on Theory of
Computing (STOC 1986), 6-20. -/
public theorem parity_not_in_ac0 :
    parityDec ∉ AC0 :=
  fun h => MetaMathlibExt.Complexity.KeyTheorems.Smolensky.smolensky (ac0_subset_ac0Mod 3 h)

end MetaMathlibExt.Complexity.KeyTheorems.ParityNotInAC0
