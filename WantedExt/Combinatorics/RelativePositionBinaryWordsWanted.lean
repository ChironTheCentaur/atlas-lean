/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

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
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWordsClosed

/-!
# Relative position in binary words (Coons–Ramsey–Strungaru)

All statements listed here from Michael Coons, Christopher Ramsey and Nicolae Strungaru,
*Relative Position in Binary Substitutions*, Journal of Integer Sequences 28 (2025),
Article 25.1.5 (arXiv:2410.12173), are now proved and re-exported under their original names
from `MathlibExt.Combinatorics.Words.RelativePositionBinaryWordsClosed`, together with the
modules this file has always imported.
-/
