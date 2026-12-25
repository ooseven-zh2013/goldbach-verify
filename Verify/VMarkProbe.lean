import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

set_option maxErrors 200

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let pats := ["Pen.Laws", "WallDet", "Shortening", "wallPencil", "WallPencil",
    "MarkLaws", "MarkCover", "toWallRep", "wallPD", "Promotion", "Optimize",
    "TransferExit", "Supplier", "CouplingInput", "Transport", "Pricing",
    "TensorTheory", "UsePress", "MachineTheory", "PenExt", "BasicLaws",
    "markLex", "markSteps", "markClosed", "WallDom", "Pen.Detect", "Detect",
    "toPD", "WallRep", "MarkMap", "vmark", "VMark"]
  for pat in pats do
    let mut hits : Array Name := #[]
    for (n, _) in env.constants.toList do
      if (toString n).contains pat then
        hits := hits.push n
    logInfo m!"PATTERN {pat} count={hits.size}"
    for n in hits[:120] do
      logInfo m!"  {n}"

#print Conjectures.Bsd.RadcomMegaC07C08.VMark.Valid
#print Conjectures.Bsd.RadcomMegaC07C08.VMark.Actions
#print Conjectures.Bsd.RadcomMegaC07C08.VMark.Compat
#print Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.Full
#print Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.MarkedOn
#print Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull
#print Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn
#print Conjectures.Bsd.TowerUnified.Pen
#print Conjectures.Bsd.TowerUnified.MarkMap
#print Conjectures.Bsd.TowerUnified.MarkLaws
#print Conjectures.Bsd.TowerUnified.MarkCover
