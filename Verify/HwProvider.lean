import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.BridgeUpperHwTestsProvider

-- Probe only: BridgeUpperHwTestsProvider proves the conditional stitching
-- proposition StitchToFrozenHwTestsProvider (15 hypotheses plus a PlaceAPI
-- instance imply Frozen.HwTestsProvider), not the provider statement itself.
#check @Conjectures.Bsd.BridgeUpperHwTestsProvider
#print Conjectures.Bsd.BridgeUpperMega.Adapters.StitchToFrozenHwTestsProvider
#print Conjectures.Bsd.BridgeUpperMega.Frozen.HwTestsProvider
