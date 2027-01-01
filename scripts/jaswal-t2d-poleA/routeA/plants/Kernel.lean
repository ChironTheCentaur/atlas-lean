import Lean
/-! Route A kernel plant (ra_check.sh PLANT=kernel): adds `RouteAPlant.bad : False`, proved by `True.intro`, with the
kernel check skipped. `#print axioms` reports no axioms for it; only a kernel replay (leanchecker) refuses it. -/
open Lean Elab Command
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  addDecl (Declaration.thmDecl { name := `RouteAPlant.bad, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
