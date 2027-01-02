import Mathlib
import Conjectures.Goldbach.TmGoldbach16BlankSearchNectar
import Conjectures.Goldbach.TmGoldbach16BlankSearchFinsetCard
import Conjectures.Goldbach.TmGoldbach17BlankSearch

-- Probe (t3-tm16, pin bumped on this branch only): signatures of the two
-- verified modules named after the open 16-state task, vs the frozen
-- statement (exists M : Fin 16 -> Row, halts iff Goldbach counterexample,
-- with the 2*t+4 bound). The 17-state theorem is checked for contrast.
#check @Conjectures.Goldbach.TmGoldbach16BlankSearchNectar
#check @Conjectures.Goldbach.TmGoldbach16BlankSearchFinsetCard
#check @Conjectures.Goldbach.TmGoldbach17BlankSearch
