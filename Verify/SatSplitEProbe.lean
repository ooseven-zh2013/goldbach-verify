import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

set_option maxErrors 200

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let pats := ["SplitTheoryAndNSat", "NSat", "Splitting", "RepSplitting",
    "GenTheory", "ReturnTheory", "DiagTheory", "ret_of_iso", "near_forall",
    "near_n_arr", "exists_limit", "nConstIso", "nRoundtrip", "roundtrip",
    "SatTheory", "MonsterAt", "ComparisonTheory", "HullTheory", "TrimTheory",
    "AliasTheory", "PageCompactness", "PositiveLemma", "provideSaturation",
    "neutralSheet", "cohN", "upSheet", "FreeUl", "FullScale"]
  for pat in pats do
    let mut hits : Array Name := #[]
    for (n, _) in env.constants.toList do
      if (toString n).contains pat then
        hits := hits.push n
    logInfo m!"PATTERN {pat} count={hits.size}"
    for n in hits[:80] do
      logInfo m!"  {n}"

#print Conjectures.Bsd.LowerSweetSpotV1.SplitTheoryAndNSat
