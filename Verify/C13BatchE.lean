import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1
theorem C13_birth :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → ∀ x n : ℕ, x ∈ s n → x ∉ s 0 → ∃! i : ℕ, i < n ∧ x ∈ s (i + 1) \ s i ∧ (∀ m : ℕ, m ≤ i → x ∉ s m) ∧ (∀ m : ℕ, i < m → x ∈ s m)) := by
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
  intro x n hx hx0
  have hex : ∀ n : ℕ, x ∈ s n → ∃ i : ℕ, i < n ∧ x ∈ s (i + 1) \ s i ∧
      ∀ m : ℕ, m ≤ i → x ∉ s m := by
    intro n
    induction n with
    | zero => intro hx; exact absurd hx hx0
    | succ n ih =>
      intro hx
      by_cases hxn : x ∈ s n
      · obtain ⟨i, hi, hmem, hmin⟩ := ih hxn
        exact ⟨i, by omega, hmem, hmin⟩
      · exact ⟨n, by omega, Finset.mem_sdiff.mpr ⟨hx, hxn⟩,
          fun m hm hxm => hxn (hmono m n hm hxm)⟩
  obtain ⟨i, hi, hmem, hmin⟩ := hex n hx
  refine ⟨i, ⟨hi, hmem, hmin, fun m hm =>
    hmono (i + 1) m hm (Finset.mem_sdiff.mp hmem).1⟩, ?_⟩
  intro j hj
  obtain ⟨_, hjmem, hjmin, _⟩ := hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hmin (j + 1) hlt (Finset.mem_sdiff.mp hjmem).1
  · exact hjmin (i + 1) hlt (Finset.mem_sdiff.mp hmem).1

theorem C13_active :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → ∀ m Nn : ℕ, ((Finset.range Nn).filter (fun i => (s (m + i + 1) \ s (m + i)).Nonempty)).card ≤ (s (m + Nn)).card - (s m).card ∧ ((s (m + Nn)).card = (s m).card ↔ ∀ i : ℕ, i < Nn → s (m + i + 1) = s (m + i))) := by
  classical
  intro s B' N _ Y h m Nn
  have hsum : (s (m + Nn)).card = (s m).card +
      ∑ i ∈ Finset.range Nn, (s (m + i + 1) \ s (m + i)).card := by
    induction Nn with
    | zero => simp
    | succ Nn ih =>
      rw [show m + (Nn + 1) = m + Nn + 1 from by omega,
        Finset.sum_range_succ]
      have hc := Finset.card_sdiff_add_card (s (m + Nn + 1)) (s (m + Nn))
      rw [Finset.union_eq_left.mpr (h.mono (m + Nn))] at hc
      omega
  constructor
  · have hle : ((Finset.range Nn).filter
        (fun i => (s (m + i + 1) \ s (m + i)).Nonempty)).card ≤
        ∑ i ∈ Finset.range Nn, (s (m + i + 1) \ s (m + i)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : (s (m + i + 1) \ s (m + i)).Nonempty
      · rw [if_pos hi]
        exact Finset.card_pos.mpr hi
      · rw [if_neg hi]
        exact Nat.zero_le _
    omega
  · constructor
    · intro heq i hi
      have hsum0 : (∑ i ∈ Finset.range Nn,
          (s (m + i + 1) \ s (m + i)).card) = 0 := by omega
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Nat.zero_le _)).mp hsum0 i (Finset.mem_range.mpr hi)
      have hempty : s (m + i + 1) \ s (m + i) = ∅ :=
        Finset.card_eq_zero.mp hterm
      apply Finset.Subset.antisymm _ (h.mono (m + i))
      intro x hx
      by_contra hxnot
      have hmem : x ∈ s (m + i + 1) \ s (m + i) :=
        Finset.mem_sdiff.mpr ⟨hx, hxnot⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty x hmem
    · intro hall
      have hsum0 : (∑ i ∈ Finset.range Nn,
          (s (m + i + 1) \ s (m + i)).card) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [hall i (Finset.mem_range.mp hi)]
        simp
      omega
