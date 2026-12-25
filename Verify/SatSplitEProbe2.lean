import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

set_option maxErrors 200

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let pats := ["SheetSat", "SheetSplitting", "RadcomC06Faithful.near",
    "RadcomC06Faithful.Fix", "RadcomC06Faithful.Pin", ".Label", "IsProd",
    "IsCocycle", "Label.Splits", ".Ret", "Keeps", "returns_all",
    "eventually_keeps", "eventually_fixed", "Positive", "near_pin",
    "near_g_ob", "near_c_ob", "Sheet.returns", "LowerSweetSpotV1.Sheet"]
  for pat in pats do
    let mut hits : Array Name := #[]
    for (n, _) in env.constants.toList do
      if (toString n).contains pat then
        hits := hits.push n
    logInfo m!"PATTERN {pat} count={hits.size}"
    for n in hits[:60] do
      logInfo m!"  {n}"

#print Conjectures.Bsd.LowerSweetSpotV1.SheetSat
#print Conjectures.Bsd.LowerSweetSpotV1.SheetSplitting
#print Conjectures.Bsd.RadcomMegaC07C08.RepSplitting
