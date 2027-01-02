import Mathlib
import Conjectures.LanglandsBridges.V4ChevalleyCentralQuotientReduction

/-- Consumption probe v2. NOTE: importing both
V4ChevalleyCentralQuotientReduction and V4SimpleSimplyConnectedChevalley in
one file fails (run 53269021079): both define the same
IntegralChevalley91.* auxiliary names, so the second import is rejected with
"environment already contains 'IntegralChevalley91.spanLines'".
Hence a downstream file must import only the reduction module and discharge
its simply-connected-simple premise from the same verified integral-curves
realization the reduction itself uses (finitePacket / realization /
IntegralChevalley91.equations), as below. The resulting theorem is the
arbitrary-datum split model with finite integral equations over an algebraic
closure of a prime field, obtained by applying the verified reduction. -/
open MinWeights MinWeights.Data FL ResearchSupport.Defs.Ramanujan.C3
set_option maxHeartbeats 8200000 in
theorem langlandsDownCombined :=
  Conjectures.LanglandsBridges.V4ChevalleyCentralQuotientReduction (by
    classical
    intro r K _ _ hint
    dsimp only
    intro D hp hi hr hd _ _ _
    let d : MinWeights.Data D := ⟨hp, hi, by
      intro a ha b hb
      unfold reflWeight
      rw [pairing_comm b.2 a.1]
      exact hr a ha b hb, fun a ha b hb => (hd a ha b hb).1⟩
    obtain ⟨n, p, hn, hs, hv⟩ := finitePacket d d.base
    have hm := realization (K := K) p hv hs
    have st : ∀ g : K ≃+* K, ∀ x ∈ group K p,
        BorelModel.mov g.toRingHom x ∈ group K p := by
      refine IntegralChevalley91.hullStable (lines K p) (fun a ha => ha.1.2) ?_
      intro x
      constructor
      · intro hx f hf
        exact hx f (fun y hy => hf y ((generates p y).mp hy))
      · intro hx f hf
        exact hx f (fun y hy => hf y ((generates p y).mpr hy))
    obtain ⟨S, hS⟩ := IntegralChevalley91.equations (H := group K p) hint hm.2.1 st
    exact ⟨n, p.w, group K p, S, hn, hm, hS⟩)

#check @langlandsDownCombined
#print axioms langlandsDownCombined
