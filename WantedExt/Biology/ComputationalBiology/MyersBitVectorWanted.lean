/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Myers' bit-vector algorithm for approximate string matching

Re-exports the approximate-matching DP matrix, bit-vector update, and proved Lemma 1 (`delta_mem`)
from `Domains.Biology.ComputationalBiology.MyersBitVector`.

Sources: G. Myers, "A fast bit-vector algorithm for approximate string matching based on
dynamic programming", J. ACM 46(3):395-415, 1999, doi:10.1145/316542.316550, Lemma 1.
-/
module

public import Domains.Biology.ComputationalBiology.MyersBitVector
