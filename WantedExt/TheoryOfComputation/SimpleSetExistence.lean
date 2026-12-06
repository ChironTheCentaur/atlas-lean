/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.SpecialSetsExistence

@[expose] public section

set_option autoImplicit false

namespace Cslib.SimpleSetExistenceWanted

/-- **A simple set exists**: there is an RE set whose complement is immune,
by Post's construction. Source: Soare, *Recursively Enumerable Sets and
Degrees*, Ch. III, Theorem 3.1 (Post's construction); Rogers, *Theory of
Recursive Functions and Effective Computability*, §8.5. -/
theorem simple_exists : ∃ P : ℕ → Prop, Cslib.Decidability.Simple P :=
  Cslib.Decidability.simple_exists

end Cslib.SimpleSetExistenceWanted
