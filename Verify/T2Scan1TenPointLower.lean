import Mathlib

open Finset

namespace T2Scan1

def Hfin : Finset (Fin 10 → Bool) :=
  univ.filter (fun h => (univ.filter fun x => h x = true).card ≤ 2)

def sampleOf (h : Fin 10 → Bool) : Finset (Fin 10 × Bool) :=
  univ.image (fun x => (x, h x))

/-- Lower-bound half of L-sample-compression-ten-point-vc-two:
the class of rows with at most two positives has VC dimension at most two
and has no labeled compression scheme of size one.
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
    have hh2 : (univ.filter fun x => h x = true).card ≤ 2 := hh
    have := card_le_card hsub
    omega
  · rintro ⟨enc, dec, hcomp⟩
    -- Rows with exactly two positives: 45 of them, more than 21 messages.
    have hcardH : 45 ≤ Hfin.card := by
      have hinj2 : Set.InjOn (fun s : Finset (Fin 10) => fun x => decide (x ∈ s))
          (((univ : Finset (Fin 10)).powersetCard 2 : Finset (Finset (Fin 10))) :
            Set (Finset (Fin 10))) := by
        intro s _ t _ heq
        ext x
        have hx := congrFun heq x
        simp only [decide_eq_decide] at hx
        exact hx
      have hsub2 : ((univ : Finset (Fin 10)).powersetCard 2).image
            (fun s : Finset (Fin 10) => fun x => decide (x ∈ s)) ⊆ Hfin := by
        intro h hh
        simp only [mem_image, mem_powersetCard, subset_univ, true_and] at hh
        obtain ⟨s, hs, rfl⟩ := hh
        simp only [Hfin, mem_filter, mem_univ, true_and]
        have hsupp : (univ.filter fun x => decide (x ∈ s) = true) = s := by
          ext x
          simp
        rw [hsupp, hs]
      have h45 : ((univ : Finset (Fin 10)).powersetCard 2).card = 45 := by
        rw [card_powersetCard]
        rfl
      calc 45 = (((univ : Finset (Fin 10)).powersetCard 2).image
              (fun s : Finset (Fin 10) => fun x => decide (x ∈ s))).card := by
            rw [card_image_of_injOn hinj2, h45]
        _ ≤ Hfin.card := card_le_card hsub2
    -- Messages of size at most one: empty or a singleton, at most 21.
    have hcardM : (insert (∅ : Finset (Fin 10 × Bool))
          (univ.image fun p : Fin 10 × Bool => ({p} : Finset (Fin 10 × Bool)))).card ≤ 21 := by
      calc (insert (∅ : Finset (Fin 10 × Bool))
            (univ.image fun p : Fin 10 × Bool => ({p} : Finset (Fin 10 × Bool)))).card ≤ (univ.image fun p : Fin 10 × Bool => ({p} : Finset (Fin 10 × Bool))).card + 1 :=
            card_insert_le (∅ : Finset (Fin 10 × Bool))
              (univ.image fun p : Fin 10 × Bool => ({p} : Finset (Fin 10 × Bool)))
        _ ≤ (univ : Finset (Fin 10 × Bool)).card + 1 :=
            Nat.add_le_add_right
              (card_image_le (s := (univ : Finset (Fin 10 × Bool)))
                (f := fun p : Fin 10 × Bool => ({p} : Finset (Fin 10 × Bool)))) 1
        _ = 21 := by
            simp only [card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_bool]
    have hdec_eq : ∀ h ∈ Hfin, dec (enc (sampleOf h)) = h := by
      intro h hh
      have hmem : h ∈ {h | (univ.filter fun x => h x = true).card ≤ 2} := by
        have hh' := hh
        simp only [Hfin, mem_filter, mem_univ, true_and] at hh'
        exact hh'
      obtain ⟨-, -, hfit⟩ := hcomp (sampleOf h) ⟨h, hmem, by
        intro x b hxb
        simp only [sampleOf, mem_image, mem_univ, true_and] at hxb
        obtain ⟨y, hy⟩ := hxb
        injection hy with h1 h2
        subst h1
        exact h2⟩
      funext x
      exact hfit x (h x) (mem_image.mpr ⟨x, mem_univ x, rfl⟩)
    have hinj : Set.InjOn (fun h => enc (sampleOf h)) (Hfin : Set (Fin 10 → Bool)) := by
      intro h hh h' hh' heq
      have e1 := hdec_eq h hh
      have e2 := hdec_eq h' hh'
      have heq' : enc (sampleOf h) = enc (sampleOf h') := heq
      rw [heq'] at e1
      rw [← e1, e2]
    have himage_sub : Hfin.image (fun h => enc (sampleOf h)) ⊆
          insert (∅ : Finset (Fin 10 × Bool))
            (univ.image fun p : Fin 10 × Bool => ({p} : Finset (Fin 10 × Bool))) := by
      intro T hT
      simp only [mem_image] at hT
      obtain ⟨h, hh, rfl⟩ := hT
      have hmem : h ∈ {h | (univ.filter fun x => h x = true).card ≤ 2} := by
        have hh' := hh
        simp only [Hfin, mem_filter, mem_univ, true_and] at hh'
        exact hh'
      obtain ⟨-, hcard, -⟩ := hcomp (sampleOf h) ⟨h, hmem, by
        intro x b hxb
        simp only [sampleOf, mem_image, mem_univ, true_and] at hxb
        obtain ⟨y, hy⟩ := hxb
        injection hy with h1 h2
        subst h1
        exact h2⟩
      rcases eq_empty_or_nonempty (enc (sampleOf h)) with hempty | ⟨p, hp⟩
      · simp only [mem_insert, mem_image, mem_univ, true_and]
        exact Or.inl hempty
      · simp only [mem_insert, mem_image, mem_univ, true_and]
        refine Or.inr ⟨p, ?_⟩
        ext q
        simp only [mem_singleton]
        constructor
        · intro hqp
          rw [hqp]
          exact hp
        · intro hq
          exact card_le_one.mp hcard q hq p hp
    have h1 : 45 ≤ (Hfin.image (fun h => enc (sampleOf h))).card := by
      rw [card_image_of_injOn hinj]
      exact hcardH
    have h2 := card_le_card himage_sub
    omega

end T2Scan1
