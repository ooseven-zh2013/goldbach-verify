import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1
theorem C14_eventual :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → ((∃ N : ℕ, ∀ n : ℕ, N ≤ n → s n = s N) ↔ (∃ B : ℕ, ∀ n : ℕ, (s n).card ≤ B)) ∧ ((∃ B : ℕ, ∀ n : ℕ, (s n).card ≤ B) → ∃ N : ℕ, (∀ n : ℕ, N ≤ n → s n = s N) ∧ (∀ n : ℕ, s n ⊆ s N) ∧ ∀ x : ℕ, (∃ n : ℕ, x ∈ s n) ↔ x ∈ s N)) := by
  intro s B' N _ Y h
  have hmono : ∀ m n : ℕ, m ≤ n → s m ⊆ s n := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m + (k + 1) = (m + k) + 1 from by omega]
      exact ih.trans (h.mono (m + k))
  have key : ∀ k m : ℕ, (∀ n : ℕ, (s n).card ≤ (s m).card + k) →
      ∃ N0 : ℕ, m ≤ N0 ∧ ∀ n : ℕ, N0 ≤ n → s n = s N0 := by
    intro k
    induction k with
    | zero =>
      intro m hk
      refine ⟨m, le_rfl, fun n hn => ?_⟩
      have hle : (s n).card ≤ (s m).card := by
        have := hk n
        omega
      exact (Finset.eq_of_subset_of_card_le (hmono m n hn) hle).symm
    | succ k ih =>
      intro m hk
      by_cases hex : ∃ n : ℕ, m ≤ n ∧ s n ≠ s m
      · obtain ⟨n, hmn, hne⟩ := hex
        have hlt : (s m).card < (s n).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hmono m n hmn, fun heq => hne heq.symm⟩)
        obtain ⟨N0, hN0, hconst⟩ := ih n (fun n' => by
          have := hk n'
          omega)
        exact ⟨N0, hmn.trans hN0, hconst⟩
      · push_neg at hex
        exact ⟨m, le_rfl, fun n hn => hex n hn⟩
  have hbounded : (∃ B : ℕ, ∀ n : ℕ, (s n).card ≤ B) →
      ∃ N0 : ℕ, (∀ n : ℕ, N0 ≤ n → s n = s N0) ∧
        (∀ n : ℕ, s n ⊆ s N0) ∧
        ∀ x : ℕ, (∃ n : ℕ, x ∈ s n) ↔ x ∈ s N0 := by
    rintro ⟨B, hB⟩
    obtain ⟨N0, -, hconst⟩ := key B 0 (fun n => by
      have := hB n
      omega)
    refine ⟨N0, hconst, fun n => ?_, fun x => ?_⟩
    · rcases le_total n N0 with hn | hn
      · exact hmono n N0 hn
      · rw [hconst n hn]
    · constructor
      · rintro ⟨n, hx⟩
        rcases le_total n N0 with hn | hn
        · exact hmono n N0 hn hx
        · rwa [hconst n hn] at hx
      · intro hx
        exact ⟨N0, hx⟩
  refine ⟨⟨fun hEv => ?_, fun hBd => ?_⟩, hbounded⟩
  · obtain ⟨N0, hconst⟩ := hEv
    refine ⟨(s N0).card, fun n => ?_⟩
    rcases le_total n N0 with hn | hn
    · exact Finset.card_le_card (hmono n N0 hn)
    · rw [hconst n hn]
  · obtain ⟨N0, hconst, -, -⟩ := hbounded hBd
    exact ⟨N0, hconst⟩

theorem C14_birthpart :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → (∀ m N : ℕ, s (m + N) \ s m = Finset.biUnion (Finset.range N) (fun i => s (m + i + 1) \ s (m + i)) ∧ (s (m + N) \ s m).card = ∑ i ∈ Finset.range N, (s (m + i + 1) \ s (m + i)).card ∧ ∀ x : ℕ, x ∈ s (m + N) \ s m → ∃! i : ℕ, i < N ∧ x ∈ s (m + i + 1) \ s (m + i)) ∧ (∀ φ : ℕ → ℕ, StrictMono φ → ∀ n : ℕ, s (φ (n + 1)) \ s (φ n) = Finset.biUnion (Finset.range (φ (n + 1) - φ n)) (fun i => s (φ n + i + 1) \ s (φ n + i)))) := by
  classical
  intro s B' N _ Y h
  have hmono : ∀ m n : ℕ, m ≤ n → s m ⊆ s n := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m + (k + 1) = (m + k) + 1 from by omega]
      exact ih.trans (h.mono (m + k))
  have hpair : ∀ m i j : ℕ, i < j →
      Disjoint (s (m + i + 1) \ s (m + i)) (s (m + j + 1) \ s (m + j)) := by
    intro m i j hij
    rw [Finset.disjoint_left]
    intro x hx hxj
    have hx1 : x ∈ s (m + i + 1) := (Finset.mem_sdiff.mp hx).1
    have hxj' : x ∈ s (m + j) := hmono (m + i + 1) (m + j) (by omega) hx1
    exact (Finset.mem_sdiff.mp hxj).2 hxj'
  have hpart : ∀ m Nn : ℕ, s (m + Nn) \ s m =
      Finset.biUnion (Finset.range Nn)
        (fun i => s (m + i + 1) \ s (m + i)) := by
    intro m Nn
    induction Nn with
    | zero => simp
    | succ Nn ih =>
      ext x
      constructor
      · intro hx
        obtain ⟨hx1, hx0⟩ := Finset.mem_sdiff.mp hx
        by_cases hxN : x ∈ s (m + Nn)
        · have hmem : x ∈ s (m + Nn) \ s m := Finset.mem_sdiff.mpr ⟨hxN, hx0⟩
          rw [ih] at hmem
          obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hmem
          exact Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_range.mpr (by
              have := Finset.mem_range.mp hi
              omega), hxi⟩
        · refine Finset.mem_biUnion.mpr ⟨Nn, Finset.mem_range.mpr (by omega), ?_⟩
          refine Finset.mem_sdiff.mpr ⟨?_, hxN⟩
          have heq : m + (Nn + 1) = m + Nn + 1 := by omega
          rwa [heq] at hx1
      · intro hx
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
        have hiN : i < Nn + 1 := Finset.mem_range.mp hi
        obtain ⟨hx1, hx0⟩ := Finset.mem_sdiff.mp hxi
        refine Finset.mem_sdiff.mpr ⟨hmono (m + i + 1) (m + (Nn + 1))
          (by omega) hx1, fun hxm => hx0 ?_⟩
        exact hmono m (m + i) (by omega) hxm
  refine ⟨fun m Nn => ⟨hpart m Nn, ?_, ?_⟩, fun φ hφ n => ?_⟩
  · rw [hpart m Nn]
    apply Finset.card_biUnion
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hpair m i j hlt
    · exact (hpair m j i hgt).symm
  · intro x hx
    rw [hpart m Nn] at hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    refine ⟨i, ⟨Finset.mem_range.mp hi, hxi⟩, ?_⟩
    intro j hj
    obtain ⟨hjN, hxj⟩ := hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.disjoint_left.mp (hpair m j i hlt) hxj hxi
    · exact Finset.disjoint_left.mp (hpair m i j hgt) hxi hxj
  · have hlt : φ n < φ (n + 1) := hφ (by omega)
    have heq : φ n + (φ (n + 1) - φ n) = φ (n + 1) := by omega
    nth_rewrite 1 [← heq]
    exact hpart (φ n) (φ (n + 1) - φ n)
