import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1
theorem C15_unioninter :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → (∀ N : ℕ, (Finset.range N).biUnion s = if N = 0 then ∅ else s (N - 1)) ∧ (∀ N : ℕ, (Finset.Icc 0 N).biUnion s = s N) ∧ (∀ x : ℕ, x ∈ ⋃ n : ℕ, (s n : Set ℕ) ↔ ∃ n : ℕ, x ∈ s n) ∧ (∀ x : ℕ, x ∈ ⋂ n : ℕ, (s n : Set ℕ) ↔ x ∈ s 0) ∧ (∀ m : ℕ, (⋃ n : ℕ, (s (m + n) : Set ℕ)) = ⋃ n : ℕ, (s n : Set ℕ))) := by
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
  refine ⟨fun Nn => ?_, fun Nn => ?_, fun x => ?_, fun x => ?_,
    fun m => ?_⟩
  · cases Nn with
    | zero => simp
    | succ Nn =>
      rw [if_neg (by omega : ¬ (Nn + 1 = 0)), Nat.add_sub_cancel]
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
        exact hmono i Nn (by
          have := Finset.mem_range.mp hi
          omega) hxi
      · intro hx
        exact Finset.mem_biUnion.mpr
          ⟨Nn, Finset.mem_range.mpr (by omega), hx⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
      exact hmono i Nn (Finset.mem_Icc.mp hi).2 hxi
    · intro hx
      exact Finset.mem_biUnion.mpr
        ⟨Nn, Finset.mem_Icc.mpr ⟨Nat.zero_le Nn, le_rfl⟩, hx⟩
  · simp only [Set.mem_iUnion, Finset.mem_coe]
  · simp only [Set.mem_iInter, Finset.mem_coe]
    constructor
    · intro hx
      exact hx 0
    · intro hx n
      exact hmono 0 n (Nat.zero_le n) hx
  · ext x
    simp only [Set.mem_iUnion, Finset.mem_coe]
    constructor
    · rintro ⟨n, hx⟩
      exact ⟨m + n, hx⟩
    · rintro ⟨n, hx⟩
      rcases le_total m n with hmn | hmn
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
        exact ⟨k, hx⟩
      · exact ⟨0, by
          simp only [Nat.add_zero]
          exact hmono n m hmn hx⟩

theorem C15_cardtendsto :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → (Filter.Tendsto (fun n : ℕ => (s n).card) Filter.atTop Filter.atTop ↔ ∀ B : ℕ, ∃ n : ℕ, B < (s n).card) ∧ ((¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → s n = s N) → Filter.Tendsto (fun n : ℕ => (s n).card) Filter.atTop Filter.atTop) ∧ ((∃ B : ℕ, ∀ n : ℕ, (s n).card ≤ B) → ¬ Filter.Tendsto (fun n : ℕ => (s n).card) Filter.atTop Filter.atTop)) := by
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
  have hcardmono : ∀ m n : ℕ, m ≤ n → (s m).card ≤ (s n).card :=
    fun m n hmn => Finset.card_le_card (hmono m n hmn)
  have htend : Filter.Tendsto (fun n : ℕ => (s n).card)
        Filter.atTop Filter.atTop ↔
      ∀ B : ℕ, ∃ n : ℕ, B < (s n).card := by
    constructor
    · intro ht B
      rw [Filter.tendsto_atTop_atTop] at ht
      obtain ⟨i, hi⟩ := ht (B + 1)
      exact ⟨i, by
        have := hi i le_rfl
        omega⟩
    · intro hB
      rw [Filter.tendsto_atTop_atTop]
      intro B
      obtain ⟨n, hn⟩ := hB B
      exact ⟨n, fun m hm => le_trans (le_of_lt hn) (hcardmono n m hm)⟩
  have key : ∀ k m : ℕ, (∀ n : ℕ, (s n).card ≤ (s m).card + k) →
      ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → s n = s N0 := by
    intro k
    induction k with
    | zero =>
      intro m hk
      refine ⟨m, fun n hn => ?_⟩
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
        exact ih n (fun n' => by
          have := hk n'
          omega)
      · push_neg at hex
        exact ⟨m, fun n hn => hex n hn⟩
  refine ⟨htend, fun hnot => htend.mpr fun B => ?_,
    fun hBd ht => ?_⟩
  · by_contra hcon
    push_neg at hcon
    obtain ⟨N0, hconst⟩ := key B 0 (fun n => by
      have := hcon n
      omega)
    exact hnot ⟨N0, hconst⟩
  · obtain ⟨B, hB⟩ := hBd
    obtain ⟨n, hn⟩ := htend.mp ht B
    have := hB n
    omega
