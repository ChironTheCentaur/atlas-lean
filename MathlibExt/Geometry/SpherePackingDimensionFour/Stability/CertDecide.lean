/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Defs

/-!
# Deciding two-index statements about matrices

`Matrix m n α` is a plain (not reducible) definition of `m → n → α`. Instance search unifies the
binders of `DecidableEq α` with `A i j` at instance transparency, where `Matrix` does not unfold,
so `decide` does not find an instance for `∀ i j, A i j = B i j` when `A` is a constant of type
`Matrix`. `forall₂_eq_of_decide` states the decision for plain functions, where the instance is
found, and the caller's matrices unify with those functions at default transparency.
-/

@[expose] public section

namespace D4Packing.Bridge

/-- `∀ a b, f a b = g a b` from its decision over finite index types. -/
theorem forall₂_eq_of_decide {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    {f g : α → β → γ} (h : decide (∀ a b, f a b = g a b) = true) : ∀ a b, f a b = g a b :=
  of_decide_eq_true h

end D4Packing.Bridge
