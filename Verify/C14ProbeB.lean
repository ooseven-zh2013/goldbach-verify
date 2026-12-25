import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1
#print Conjectures.Bsd.MegaC14C15.Mix.Frame
#print Conjectures.Bsd.MegaC14C15.Mix.Frame.Valid
#print Conjectures.Bsd.MegaC14C15.Mix.Frame.Apart
#print Conjectures.Bsd.MegaC14C15.Mix.mu
#print Conjectures.Bsd.MegaC14C15.Mix.xi
#check @Conjectures.Bsd.MegaC14C15.Mix.Frame.aux
example {a : ℕ} (b c : Conjectures.Bsd.MegaC14C15.Mix.Frame a) : True := by
  have h1 : (b ⊓ c).mark = b.mark ∩ c.mark := rfl
  have h2 : (b ⊓ c).slots = b.slots ∩ c.slots := rfl
  trivial
