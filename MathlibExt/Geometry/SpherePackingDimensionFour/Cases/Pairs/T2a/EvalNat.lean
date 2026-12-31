/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Elab.Eval
public meta import Lean.Meta.Eval

/-!
# `evalNat%`: a numeral computed while elaborating

`evalNat% t` runs the closed term `t : ℕ` with Lean's evaluator and elaborates to the resulting
numeral, as if the numeral stood in the source. The evaluator is not trusted: nothing records that
the numeral equals `t`, so everything claimed about it still has to pass a kernel check of its own.
A cell or chart uses it for its coefficient nets, which would otherwise be stored in the source.
-/

public meta section

open Lean Elab Term Meta

/-- Run the closed term `t : ℕ` and elaborate to the resulting numeral. -/
elab "evalNat% " t:term : term => do
  let e ← elabTermEnsuringType t (mkConst ``Nat)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasSorry || e.hasMVar then throwError "evalNat%: the term has an error"
  let n ← unsafe evalExpr Nat (mkConst ``Nat) e (checkMeta := false)
  return mkRawNatLit n
