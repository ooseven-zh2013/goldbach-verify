import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

set_option maxErrors 200
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let pats := ["HMat.Step", "diagonal", "QMat.sq", "unitRow", "adj_apply",
    "mat_sq", "star_apply", "EntriesIn", "QMat.Ray", "On.cols", "Cols.mul"]
  for pat in pats do
    let mut hits : Array Name := #[]
    for (n, _) in env.constants.toList do
      let s := toString n
      if s.contains pat && s.contains "SeedC0" then
        hits := hits.push n
    logInfo m!"PATTERN {pat} count={hits.size}"
    for n in hits[:80] do
      logInfo m!"  {n}"
#print Conjectures.Bsd.SeedC03.QMat.Ray
#print Conjectures.Bsd.SeedC03.QMat.adj
