/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Leonardo `p`-numbers and Lucas-Leonardo `p`-numbers: tilings, incomplete and hyper analogs

Statements from Amine Belkhir and Elif Tan, *Combinatorial Insights into Leonardo
`p`-Numbers and Lucas-Leonardo `p`-Numbers*, INTEGERS 25 (2025), Article A57
(<https://math.colgate.edu/~integers/z57/z57.pdf>).

All wanted theorems previously declared here are proved in
`MathlibExt.NumberTheory.LeonardoPTilingsClosed` and re-exported here under their original names.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.NumberTheory.HyperLeonardoPRec
public import MathlibExt.NumberTheory.IncompleteLeonardoP
public import MathlibExt.NumberTheory.IncompleteLeonardoPBinomialSum
public import MathlibExt.NumberTheory.IncompleteLeonardoPPartialSum
public import MathlibExt.NumberTheory.LeonardoPTilings
public import MathlibExt.NumberTheory.LeonardoPTilingsCardLeonardoPTilings
public import MathlibExt.NumberTheory.LeonardoPTilingsClosed
public import MathlibExt.NumberTheory.LucasLeonardoPFromLucas
public import MathlibExt.NumberTheory.LucasLeonardoPIdentity
public import MathlibExt.NumberTheory.LucasLeonardoPPrefixSum
public import MathlibExt.NumberTheory.LucasLeonardoPStrideSum
public import WantedExt.NumberTheory.LeonardoPWanted
