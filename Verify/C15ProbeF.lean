import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1
open Conjectures.Bsd.LowerWaveFV1
#print Conjectures.Bsd.LowerWaveFV1.ProfileEdges.block
#print Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge
#print Conjectures.Bsd.LowerWaveFV1.ProfileEdges.erase
#check @Sky.Basic.block
#check @Sky.Basic.zero
#check @Sky.Basic.bound
#check @Sky.Basic.secant
#check @Sky.Basic.convex
#check @Sky.Basic.energy_est
#check @Sky.Basic.nonneg
#check @Sky.Basic.pos
#check @Sky.Basic.layer_law
example {G : Conjectures.Bsd.SeedC07.QGroup} {ι κ : Type}
    (E' : ProfileEdges ι G) (F' : ProfileEdges κ G)
    (hE : E'.Lsc) (hF : F'.Lsc) : (E'.block F').Lsc := by
  intro x y
  cases x <;> cases y <;> simp [ProfileEdges.block, hE, hF]
example {G : Conjectures.Bsd.SeedC07.QGroup} {ι : Type} :
    (ProfileEdges.zeroEdge : ProfileEdges ι G).Lsc := by
  intro x y
  simp [ProfileEdges.zeroEdge]
