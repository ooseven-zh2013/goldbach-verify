import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

#print Conjectures.Bsd.MegaC14C15.Mix.Frame
#print Conjectures.Bsd.MegaC14C15.Mix.Frame.Valid
#print Conjectures.Bsd.LowerWaveEV1.TransferStepData
example {a : ℕ} (b c : Conjectures.Bsd.MegaC14C15.Mix.Frame a) : True := by
  have h1 : (b ⊓ c).mark = b.mark ∩ c.mark := rfl
  have h2 : (b ⊓ c).slots = b.slots ∩ c.slots := rfl
  have h3 : (b ⊔ c).mark = b.mark ∪ c.mark := rfl
  have h4 : (b ⊔ c).slots = b.slots ∪ c.slots := rfl
  trivial
example {a : ℕ} (b : Conjectures.Bsd.MegaC14C15.Mix.Frame a) :
    b = ⟨b.mark, b.slots⟩ := rfl
#check @Finset.biUnion_range_succ
#check @Filter.Tendsto.atTop_of_const
#check @Filter.tendsto_atTop_mono
#check @Filter.tendsto_atTop_atTop
#check @Set.mem_iUnion
#check @Set.mem_iInter
