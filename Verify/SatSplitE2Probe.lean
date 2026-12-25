import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

set_option maxErrors 200
set_option pp.universes true

#print Conjectures.Bsd.LowerSweetSpotV1.SheetSat
#print Conjectures.Bsd.LowerSweetSpotV1.SheetRet
#print Conjectures.Bsd.RadcomMegaC07C08.Label
#print Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd
#print Conjectures.Bsd.RadcomMegaC07C08.Label.IsCocycle
#print Conjectures.Bsd.RadcomMegaC07C08.Label.Splits
#print Conjectures.Bsd.RadcomC06Faithful.near
#print Conjectures.Bsd.RadcomC06Faithful.Fix
#print Conjectures.Bsd.RadcomC06Faithful.Pin
#print Conjectures.Bsd.SeedC03.Coh

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let pats := ["RadcomMegaC07C08.Label.", "LowerSweetSpotV1.SheetRet",
    "LowerSweetSpotV1.SheetSat", "SeedC03.Coh.", "RadcomC06Faithful.Return",
    "near_n", ".n_arr", "Coh.n", "MonsterAt"]
  for pat in pats do
    let mut hits : Array Name := #[]
    for (n, _) in env.constants.toList do
      if (toString n).contains pat then
        hits := hits.push n
    logInfo m!"PATTERN {pat} count={hits.size}"
    for n in hits[:120] do
      logInfo m!"  {n}"
