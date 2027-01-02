import Mathlib

open Finset

namespace T2Scan1

/-- Lower-bound half of L-sample-compression-ten-point-vc-two:
the class of rows with at most two positives has VC dimension at most two
and admits no labeled compression scheme of size one.
Definitions mirror the frozen statement. -/
theorem ten_point_lower :
    ∃ H : Set (Fin 10 → Bool),
      (∀ D : Finset (Fin 10),
        (∀ f : Fin 10 → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ 2) ∧
      ¬ ∃ (enc : Finset (Fin 10 × Bool) → Finset (Fin 10 × Bool))
          (dec : Finset (Fin 10 × Bool) → Fin 10 → Bool),
        ∀ S : Finset (Fin 10 × Bool),
          (∃ h ∈ H, ∀ x b, (x, b) ∈ S → h x = b) →
          enc S ⊆ S ∧ (enc S).card ≤ 1 ∧
          ∀ x b, (x, b) ∈ S → dec (enc S) x = b := by
  classical
  refine ⟨{h | (univ.filter fun x => h x = true).card ≤ 2}, ?_, ?_⟩
  · intro D hD
    by_contra hcard
    push_neg at hcard
    obtain ⟨h, hh, hagree⟩ := hD (fun _ => true)
    have hsub : D ⊆ univ.filter (fun x => h x = true) := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and]
      exact hagree x hx
    have := card_le_card hsub
    omega
  · rintro ⟨enc, dec, hcomp⟩
    -- Rows with at most two positives: 1 + 10 + 45 = 56 of them.
    set Hfin : Finset (Fin 10 → Bool) :=
      univ.filter (fun h => (univ.filter fun x => h x = true).card ≤ 2) with hHfin
    have hcardH : Hfin.card = 56 := by decide
    -- Messages of size at most one: empty or a singleton, at most 21.
    set Mfin : Finset (Finset (Fin 10 × Bool)) :=
      insert ∅ (univ.image fun p : Fin 10 × Bool => {p}) with hMfin
    have hcardM : Mfin.card ≤ 21 := by
      calc Mfin.card ≤ (univ.image fun p : Fin 10 × Bool => {p}).card + 1 :=
            card_insert_le _ _
        _ ≤ Fintype.card (Fin 10 × Bool) + 1 := by
            have := card_image_le (s := (univ : Finset (Fin 10 × Bool)))
              (f := fun p : Fin 10 × Bool => {p})
            simpa using Nat.add_le_add_right this 1
        _ = 21 := by decide
    -- The full sample of a row h.
    set sample : (Fin 10 → Bool) → Finset (Fin 10 × Bool) :=
      fun h => univ.image (fun x => (x, h x)) with hsample
    have hdec_eq : ∀ h ∈ Hfin, dec (enc (sample h)) = h := by
      intro h hh
      have hmem : h ∈ {h | (univ.filter fun x => h x = true).card ≤ 2} := by
        simpa [hHfin] using hh
      obtain ⟨-, -, hfit⟩ := hcomp (sample h) ⟨h, hmem, by
        intro x b hxb
        simp only [hsample, mem_image, mem_univ, true_and] at hxb
        obtain ⟨y, rfl⟩ := hxb
        rfl⟩
      funext x
      exact hfit x (h x) (by simp [hsample])
    have hinj : Set.InjOn (fun h => enc (sample h)) Hfin := by
      intro h hh h' hh' heq
      have e1 := hdec_eq h hh
      have e2 := hdec_eq h' hh'
      rw [heq] at e1
      rw [← e1, e2]
    have himage_sub : Hfin.image (fun h => enc (sample h)) ⊆ Mfin := by
      intro T hT
      simp only [mem_image] at hT
      obtain ⟨h, hh, rfl⟩ := hT
      have hmem : h ∈ {h | (univ.filter fun x => h x = true).card ≤ 2} := by
        simpa [hHfin] using hh
      obtain ⟨-, hcard, -⟩ := hcomp (sample h) ⟨h, hmem, by
        intro x b hxb
        simp only [hsample, mem_image, mem_univ, true_and] at hxb
        obtain ⟨y, rfl⟩ := hxb
        rfl⟩
      rcases card_le_one.mp hcard with hempty | ⟨p, hp⟩
      · simp [hMfin, hempty]
      · simp [hMfin, hp]
    have h1 : (Hfin.image (fun h => enc (sample h))).card = 56 := by
      rw [card_image_of_injOn hinj, hcardH]
    have h2 := card_le_card himage_sub
    omega

end T2Scan1
