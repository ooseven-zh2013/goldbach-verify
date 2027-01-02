import Mathlib
import Conjectures.LanglandsBridges.V4ChevalleyCentralQuotientReduction
import Conjectures.LanglandsBridges.V4SimpleSimplyConnectedChevalley

/-- Combined consumption: the central-quotient reduction applied to the
simply-connected simple realization gives the split matrix model with finite
integral equations for an arbitrary reduced root datum over an algebraic
closure of a prime field. This checks that the two verified signatures compose
definitionally, with no reproof of the reduction. -/
theorem langlandsDownCombined :=
  Conjectures.LanglandsBridges.V4ChevalleyCentralQuotientReduction
    Conjectures.LanglandsBridges.V4SimpleSimplyConnectedChevalley

#check @langlandsDownCombined
#print axioms langlandsDownCombined
