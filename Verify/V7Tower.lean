import Mathlib

theorem towerPrescribedDown (A : ℕ → Type) [∀ n, AddCommGroup (A n)]
    (f : ∀ n, A (n + 1) →+ A n) (b : ∀ n, A n) :
    ∀ (k : ℕ) (a : A k), ∃ x : ∀ n, A n,
      x k = a ∧ ∀ n, n < k → x n - f n (x (n + 1)) = b n := by
  intro k
  induction k with
  | zero =>
      intro a
      refine ⟨fun n => if h : n = 0 then h.symm ▸ a else 0, ?_, ?_⟩
      · simp
      · intro n hn
        exact absurd hn (Nat.not_lt_zero n)
  | succ k ih =>
      intro a
      obtain ⟨x, hx, hEq⟩ := ih (f k a + b k)
      refine ⟨fun n => if h : n = k + 1 then h.symm ▸ a else x n, ?_, ?_⟩
      · simp
      · intro n hn
        by_cases hnk : n = k
        · rw [hnk]
          have e1 : (fun n => if h : n = k + 1 then h.symm ▸ a else x n) k
              = f k a + b k := by
            simp [hx, show ¬ k = k + 1 by omega]
          have e2 : (fun n => if h : n = k + 1 then h.symm ▸ a else x n) (k + 1)
              = a := by simp
          rw [e1, e2]
          abel
        · have hn' : n < k := by omega
          have e1 : (fun n => if h : n = k + 1 then h.symm ▸ a else x n) n
              = x n := dif_neg (by omega)
          have e2 : (fun n => if h : n = k + 1 then h.symm ▸ a else x n) (n + 1)
              = x (n + 1) := dif_neg (by omega)
          rw [e1, e2]
          exact hEq n hn'

theorem towerPrescribedUp (A : ℕ → Type) [∀ n, AddCommGroup (A n)]
    (f : ∀ n, A (n + 1) →+ A n) (hf : ∀ n, Function.Surjective (f n))
    (b : ∀ n, A n) (k : ℕ) (a : A k) :
    ∃ x : ∀ n, A n,
      x k = a ∧ ∀ n, k ≤ n → x n - f n (x (n + 1)) = b n := by
  have step : ∀ n (v : A (k + n)),
      ∃ w : A (k + (n + 1)), f (k + n) w = v - b (k + n) :=
    fun n v => hf (k + n) (v - b (k + n))
  choose s hs using step
  let y : ∀ n, A (k + n) := fun n =>
    Nat.rec (motive := fun n => A (k + n)) a (fun n yn => s n yn) n
  have hy0 : y 0 = a := rfl
  have hys : ∀ n, y (n + 1) = s n (y n) := fun n => rfl
  have hx : ∀ m, (fun n => if h : k ≤ n then
        cast (congrArg A (by omega : k + (n - k) = n)) (y (n - k)) else 0)
        (k + m) = y m := by
    intro m
    have e : k + m - k = m := by omega
    have key : ∀ h : A (k + m) = A (k + m), cast h (y m) = y m := by
      intro h
      cases h
      rfl
    simp only [dif_pos (show k ≤ k + m by omega), e]
    exact key _
  refine ⟨fun n => if h : k ≤ n then
    cast (congrArg A (by omega : k + (n - k) = n)) (y (n - k)) else 0, ?_, ?_⟩
  · simpa [hy0] using hx 0
  · intro n hn
    obtain ⟨m, hm⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    subst hm
    show (fun n => if h : k ≤ n then
        cast (congrArg A (by omega : k + (n - k) = n)) (y (n - k)) else 0)
        (k + m) - f (k + m) ((fun n => if h : k ≤ n then
        cast (congrArg A (by omega : k + (n - k) = n)) (y (n - k)) else 0)
        (k + (m + 1))) = b (k + m)
    rw [hx m, hx (m + 1), hys m, hs m (y m)]
    abel

theorem towerPrescribedSolve (A : ℕ → Type) [∀ n, AddCommGroup (A n)]
    (f : ∀ n, A (n + 1) →+ A n) (hf : ∀ n, Function.Surjective (f n))
    (b : ∀ n, A n) (k : ℕ) (a : A k) :
    ∃ x : ∀ n, A n, x k = a ∧ ∀ n, x n - f n (x (n + 1)) = b n := by
  obtain ⟨xd, hkd, hed⟩ := towerPrescribedDown A f b k a
  obtain ⟨xu, hku, heu⟩ := towerPrescribedUp A f hf b k a
  refine ⟨fun n => if n ≤ k then xd n else xu n, ?_, ?_⟩
  · simp [hkd]
  · intro n
    by_cases hnk : n < k
    · have e1 : (fun n => if n ≤ k then xd n else xu n) n = xd n :=
        if_pos (le_of_lt hnk)
      have e2 : (fun n => if n ≤ k then xd n else xu n) (n + 1) = xd (n + 1) :=
        if_pos hnk
      rw [e1, e2]
      exact hed n hnk
    · by_cases hnk2 : n = k
      · subst hnk2
        have e1 : (fun n => if n ≤ k then xd n else xu n) k = a := by
          simp [hkd]
        have e2 : (fun n => if n ≤ k then xd n else xu n) (k + 1)
            = xu (k + 1) := if_neg (by omega)
        rw [e1, e2]
        have h := heu k le_rfl
        rw [hku] at h
        exact h
      · have hn : k ≤ n := by omega
        have e1 : (fun n => if n ≤ k then xd n else xu n) n = xu n :=
          if_neg (by omega)
        have e2 : (fun n => if n ≤ k then xd n else xu n) (n + 1)
            = xu (n + 1) := if_neg (by omega)
        rw [e1, e2]
        exact heu n hn

theorem Conjectures.Liuxiv.TowerPrescribedLift : (∀ (A : ℕ → Type) [∀ n, AddCommGroup (A n)]
  (f : ∀ n, A (n+1) →+ A n), (∀ n, Function.Surjective (f n)) →
  (∀ (b : ∀ n, A n) (k : ℕ) (a : A k),
    ∃ x : ∀ n, A n, x k = a ∧ ∀ n, x n - f n (x (n+1)) = b n) ∧
  ∀ (B C : ℕ → Type) [∀ n, AddCommGroup (B n)] [∀ n, AddCommGroup (C n)]
    (g : ∀ n, B (n+1) →+ B n) (h : ∀ n, C (n+1) →+ C n)
    (i : ∀ n, A n →+ B n) (p : ∀ n, B n →+ C n),
    (∀ n, Function.Exact (i n) (p n)) → (∀ n, Function.Surjective (p n)) →
    (∀ n a, g n (i (n+1) a) = i n (f n a)) →
    (∀ n b, h n (p (n+1) b) = p n (g n b)) →
    ∀ c : ∀ n, C n, (∀ n, h n (c (n+1)) = c n) →
      ∃ b : ∀ n, B n, (∀ n, p n (b n) = c n) ∧ ∀ n, g n (b (n+1)) = b n) := by
  intro A instA f hf
  constructor
  · intro b k a
    exact towerPrescribedSolve A f hf b k a
  · intro B C instB instC g h i p hexact hp hgi hhp c hc
    have step0 : ∀ n, ∃ v : B n, p n v = c n := fun n => hp n (c n)
    choose b0 hb0 using step0
    have herr : ∀ n, ∃ d : A n, i n d = g n (b0 (n + 1)) - b0 n := by
      intro n
      apply (hexact n (g n (b0 (n + 1)) - b0 n)).mp
      rw [map_sub, ← hhp n (b0 (n + 1)), hb0 (n + 1), hb0 n, hc n, sub_self]
    choose d hd using herr
    obtain ⟨x, -, hx⟩ := towerPrescribedSolve A f hf d 0 0
    refine ⟨fun n => b0 n + i n (x n), ?_, ?_⟩
    · intro n
      have hpi : p n (i n (x n)) = 0 := (hexact n _).mpr ⟨x n, rfl⟩
      simp [hb0 n, hpi]
    · intro n
      have h1 : g n (b0 (n + 1) + i (n + 1) (x (n + 1)))
          = g n (b0 (n + 1)) + i n (f n (x (n + 1))) := by
        simp [hgi n (x (n + 1))]
      have h4 : i n (x n) - i n (f n (x (n + 1)))
          = g n (b0 (n + 1)) - b0 n := by
        rw [← map_sub, hx n, hd n]
      have h5 : g n (b0 (n + 1)) + i n (f n (x (n + 1)))
          - (b0 n + i n (x n)) = 0 := by
        have h6 : (i n (x n) - i n (f n (x (n + 1))))
            - (g n (b0 (n + 1)) - b0 n) = 0 := sub_eq_zero.mpr h4
        have h7 : g n (b0 (n + 1)) + i n (f n (x (n + 1)))
            - (b0 n + i n (x n))
            = -((i n (x n) - i n (f n (x (n + 1))))
              - (g n (b0 (n + 1)) - b0 n)) := by abel
        rw [h7, h6]
        simp
      rw [h1]
      exact eq_of_sub_eq_zero h5
