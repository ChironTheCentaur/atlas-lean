/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r01Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r02Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r03Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r04Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r05Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r06Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r07Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r08Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r09Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r10Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r11Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r12Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r13Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r14Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r15Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r16Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r17Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r18Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r19Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r20Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r21Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r22Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r23Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r24Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r25Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r26Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r27Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r28Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r29Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r30Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r31Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r32Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r33Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r34Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r35Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r36Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r37Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r38Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r39Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r40Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r41Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r42Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r43Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r44Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r45Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r46Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r47Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r48Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r49Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r50Check
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r51Check

/-! # `captureA` from the 51 class A rows, kernel-checked by the fast engine

Each row module `rNNCheck` proves `CheckAC` for the rational parameters of its row file
(found by file name); `capADataCheck_of_rat` assembles them. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

lemma cells_ok : ∀ k : Fin 48, ∃ d, CheckAC (cellPQ k) d
  | ⟨0, _⟩ => ⟨_, r01check⟩
  | ⟨1, _⟩ => ⟨_, r02check⟩
  | ⟨2, _⟩ => ⟨_, r03check⟩
  | ⟨3, _⟩ => ⟨_, r04check⟩
  | ⟨4, _⟩ => ⟨_, r05check⟩
  | ⟨5, _⟩ => ⟨_, r06check⟩
  | ⟨6, _⟩ => ⟨_, r07check⟩
  | ⟨7, _⟩ => ⟨_, r08check⟩
  | ⟨8, _⟩ => ⟨_, r09check⟩
  | ⟨9, _⟩ => ⟨_, r10check⟩
  | ⟨10, _⟩ => ⟨_, r11check⟩
  | ⟨11, _⟩ => ⟨_, r12check⟩
  | ⟨12, _⟩ => ⟨_, r13check⟩
  | ⟨13, _⟩ => ⟨_, r14check⟩
  | ⟨14, _⟩ => ⟨_, r15check⟩
  | ⟨15, _⟩ => ⟨_, r16check⟩
  | ⟨16, _⟩ => ⟨_, r17check⟩
  | ⟨17, _⟩ => ⟨_, r18check⟩
  | ⟨18, _⟩ => ⟨_, r19check⟩
  | ⟨19, _⟩ => ⟨_, r20check⟩
  | ⟨20, _⟩ => ⟨_, r21check⟩
  | ⟨21, _⟩ => ⟨_, r22check⟩
  | ⟨22, _⟩ => ⟨_, r23check⟩
  | ⟨23, _⟩ => ⟨_, r24check⟩
  | ⟨24, _⟩ => ⟨_, r25check⟩
  | ⟨25, _⟩ => ⟨_, r26check⟩
  | ⟨26, _⟩ => ⟨_, r27check⟩
  | ⟨27, _⟩ => ⟨_, r28check⟩
  | ⟨28, _⟩ => ⟨_, r29check⟩
  | ⟨29, _⟩ => ⟨_, r30check⟩
  | ⟨30, _⟩ => ⟨_, r31check⟩
  | ⟨31, _⟩ => ⟨_, r32check⟩
  | ⟨32, _⟩ => ⟨_, r33check⟩
  | ⟨33, _⟩ => ⟨_, r34check⟩
  | ⟨34, _⟩ => ⟨_, r35check⟩
  | ⟨35, _⟩ => ⟨_, r36check⟩
  | ⟨36, _⟩ => ⟨_, r37check⟩
  | ⟨37, _⟩ => ⟨_, r38check⟩
  | ⟨38, _⟩ => ⟨_, r39check⟩
  | ⟨39, _⟩ => ⟨_, r40check⟩
  | ⟨40, _⟩ => ⟨_, r41check⟩
  | ⟨41, _⟩ => ⟨_, r42check⟩
  | ⟨42, _⟩ => ⟨_, r43check⟩
  | ⟨43, _⟩ => ⟨_, r44check⟩
  | ⟨44, _⟩ => ⟨_, r45check⟩
  | ⟨45, _⟩ => ⟨_, r46check⟩
  | ⟨46, _⟩ => ⟨_, r47check⟩
  | ⟨47, _⟩ => ⟨_, r48check⟩
  | ⟨n + 48, h⟩ => absurd h (by omega)

/-- **`captureA`** (Proposition 5.3): the 51 class A row checks hold. -/
theorem capADataCheck_fast : CapADataCheck :=
  capADataCheck_of_rat cells_ok ⟨_, r49check⟩ ⟨_, r50check⟩ ⟨_, r51check⟩

end SpherePackingDimensionFour.Capture.RowsA
