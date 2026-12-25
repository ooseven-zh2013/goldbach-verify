import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

#print Conjectures.Bsd.RadcomMegaC04C06.PacketRFLaws
#print Conjectures.Bsd.RadcomMegaC04C06.pktPriceBound
#print Conjectures.Bsd.RadcomMegaC04C06.GridTest
#print Conjectures.Bsd.RadcomMegaC04C06.DBTest
#print Conjectures.Bsd.SeedC03.HMat.PosDefOn
#print Conjectures.Bsd.RadcomMegaC04C06.hmatSpan
#print Conjectures.Bsd.RadcomMegaC04C06.pktPrice
#print Conjectures.Bsd.RadcomMegaC04C06.PRTestTarget
#print Conjectures.Bsd.RadcomMegaC04C06.PRTestValid
#print Conjectures.Bsd.RadcomC06Faithful.PacketRF.shift
#print Conjectures.Bsd.SeedC04.WallRep.shift

theorem A16ClosureVmarkTransferShiftLaws : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {s t : Finset ℕ} {B : Conjectures.Bsd.SeedC03.HMat ℕ}, s ⊆ t → (Conjectures.Bsd.SeedC04.WallDom.rat (t \ s)).Valid B → Conjectures.Bsd.RadcomMegaC04C06.hmatDiagonal B → Conjectures.Bsd.RadcomMegaC04C06.PacketRFLaws q t 1 → (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.PosDefOn s → (B + A).PosDefOn t) → (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ} {v : Conjectures.Bsd.SeedC03.QRow ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.PosDefOn s → Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v → Conjectures.Bsd.RadcomMegaC04C06.hmatSpan (B + A) t v = Conjectures.Bsd.RadcomMegaC04C06.hmatSpan A s v) → (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → ((B + A).restr t).detP = (B.restr (t \ s)).detP * (A.restr s).detP) → Conjectures.Bsd.RadcomMegaC04C06.PacketRFLaws (q.shift B) s ((B.restr (t \ s)).detP)) := by
  intro W _ P _ E q s t B hst hB hBdiag h hpd hspan hdet
  letI : (Conjectures.Bsd.RadcomC06Faithful.R W P).Length := (Conjectures.Bsd.RadcomC06Faithful.rpack W P).length
  have addvalid : ∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A →
      (Conjectures.Bsd.SeedC04.WallDom.rat t).Valid (B + A) := by
    intro A hA
    refine ⟨⟨fun i j nz => ?_, fun i j nz => ?_⟩,
      fun i j => add_mem (hB.2 i j) (hA.2 i j)⟩
    · by_cases e : B i j = 0
      · have : A i j ≠ 0 := by
          intro e'; apply nz; simp [e, e']
        exact hst (hA.1.1 this)
      · exact (Finset.mem_sdiff.mp (hB.1.1 e)).1
    · by_cases e : B i j = 0
      · have : A i j ≠ 0 := by
          intro e'; apply nz; simp [e, e']
        exact hst (hA.1.2 this)
      · exact (Finset.mem_sdiff.mp (hB.1.2 e)).1
  have rowmono : ∀ {v : Conjectures.Bsd.SeedC03.QRow ℕ}, Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v →
      Conjectures.Bsd.RadcomMegaC04C06.PacketRow t v := by
    intro v hv
    cases hv with
    | axis hi => exact .axis (hst hi)
    | pair hi hj hne hz => exact .pair (hst hi) (hst hj) hne hz
  have stepmono : ∀ {p : Conjectures.Bsd.SeedC04.Wall ℤ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Step p →
      (Conjectures.Bsd.SeedC04.WallDom.rat t).Step p := by
    intro p hp
    exact ⟨⟨fun i j nz => hst (hp.ray.1 nz), hp.ray.2.1, hp.ray.2.2⟩,
      hp.scalar, hp.nonneg⟩
  have diagadd : ∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, Conjectures.Bsd.RadcomMegaC04C06.hmatDiagonal A →
      Conjectures.Bsd.RadcomMegaC04C06.hmatDiagonal (B + A) := by
    intro A hdiag i j hij
    show B i j + A i j = 0
    rw [hBdiag hij, hdiag hij, add_zero]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro A p hA hp
      simp only [Conjectures.Bsd.RadcomC06Faithful.PacketRF.shift, Conjectures.Bsd.SeedC04.WallRep.shift]
      simpa only [add_assoc] using h.wall.laws.on (addvalid hA) (stepmono hp)
    · intro A p hA hp ht
      simp only [Conjectures.Bsd.RadcomC06Faithful.PacketRF.shift, Conjectures.Bsd.SeedC04.WallRep.shift]
      exact h.wall.laws.zero (addvalid hA) (stepmono hp) ht
    · intro A p q' hA hp hq hsame
      simp only [Conjectures.Bsd.RadcomC06Faithful.PacketRF.shift, Conjectures.Bsd.SeedC04.WallRep.shift]
      simpa only [add_assoc] using
        h.wall.laws.add (addvalid hA) (stepmono hp) (stepmono hq) hsame
    · intro A p q' hA hp hq
      simp only [Conjectures.Bsd.RadcomC06Faithful.PacketRF.shift, Conjectures.Bsd.SeedC04.WallRep.shift]
      simpa only [add_assoc] using
        h.wall.laws.comm (addvalid hA) (stepmono hp) (stepmono hq)
    · intro A p q' hA hp hq halt hfull
      simp only [Conjectures.Bsd.RadcomC06Faithful.PacketRF.shift, Conjectures.Bsd.SeedC04.WallRep.shift]
      simpa only [add_assoc] using
        h.wall.cover (addvalid hA) (stepmono hp) (stepmono hq) halt hfull
    · intro A hA
      simp only [Conjectures.Bsd.RadcomC06Faithful.PacketRF.shift, Conjectures.Bsd.SeedC04.WallRep.shift]
      show (q.X (B + A)).rk = (B.restr (t \ s)).detP * (A.restr s).detP
      rw [h.wall.rk (addvalid hA), hdet hA, one_mul]
  · intro A v hA hv Bx w g b
    exact h.le (addvalid hA) (rowmono hv) Bx w g b
  · intro A v hA hpdA hv
    rw [← hspan hA hpdA hv]
    exact h.packet (addvalid hA) (hpd hA hpdA) (rowmono hv)
  · intro A v p hA hp hv Bx w g b
    simp only [Conjectures.Bsd.RadcomC06Faithful.PacketRF.shift, Conjectures.Bsd.SeedC04.WallRep.shift]
    simpa only [add_assoc] using
      h.map_wall (addvalid hA) (stepmono hp) (rowmono hv) Bx w g b
  · intro A v τ hA hpdA hv hτ hτ0 hle Bx w g
    rw [← hspan hA hpdA hv] at hle ⊢
    simp only [Conjectures.Bsd.RadcomC06Faithful.PacketRF.shift, Conjectures.Bsd.SeedC04.WallRep.shift,
      Conjectures.Bsd.SeedC04.WallRep.into]
    simpa only [add_sub_assoc, Conjectures.Bsd.SeedC04.WallRep.into] using
      h.inf (addvalid hA) (hpd hA hpdA) (rowmono hv) hτ hτ0 hle Bx w g
  · intro A v τ hA hpdA hv hτ hτ0 hle p d hp hd Bx w g
    rw [← hspan hA hpdA hv] at hle ⊢
    simp only [Conjectures.Bsd.RadcomC06Faithful.PacketRF.shift, Conjectures.Bsd.SeedC04.WallRep.shift,
      Conjectures.Bsd.SeedC04.WallRep.into]
    simpa only [add_sub_assoc, Conjectures.Bsd.SeedC04.WallRep.into] using
      h.inf_spec (addvalid hA) (hpd hA hpdA) (rowmono hv) hτ hτ0 hle hp hd
        Bx w g
  · intro A hA hpdA hdiag Bx w
    have hf := h.fam (addvalid hA) (hpd hA hpdA) (diagadd hdiag) Bx w
    refine ⟨hf.le, fun hi => ?_, fun hi hj hne => ?_⟩
    · rw [← hspan hA hpdA (.axis (Finset.mem_coe.mp hi))]
      exact hf.fan (Finset.mem_coe.mpr (hst (Finset.mem_coe.mp hi)))
    · rw [← hspan hA hpdA (.axis (Finset.mem_coe.mp hi))]
      exact hf.stable (Finset.mem_coe.mpr (hst (Finset.mem_coe.mp hi)))
        (Finset.mem_coe.mpr (hst (Finset.mem_coe.mp hj))) hne
  · intro A i j z hA hpdA hdiag hi hj hne hz Bx w g g' b b' hb hb'
    exact h.pair (addvalid hA) (hpd hA hpdA) (diagadd hdiag) (hst hi)
      (hst hj) hne hz Bx w g g' hb hb'

theorem A16ClosureVmarkTransferRestrictLaws : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {s t : Finset ℕ}, s ⊆ t → Conjectures.Bsd.RadcomMegaC04C06.PacketRFLaws q t 1 → (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.PosDefOn s → A.PosDefOn t) → (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ} {v : Conjectures.Bsd.SeedC03.QRow ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.PosDefOn s → Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v → Conjectures.Bsd.RadcomMegaC04C06.hmatSpan A t v = Conjectures.Bsd.RadcomMegaC04C06.hmatSpan A s v) → (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → (A.restr t).detP = (A.restr s).detP) → Conjectures.Bsd.RadcomMegaC04C06.PacketRFLaws q s 1) := by
  intro W _ P _ E q s t hst h hpd hspan hdet
  letI : (Conjectures.Bsd.RadcomC06Faithful.R W P).Length := (Conjectures.Bsd.RadcomC06Faithful.rpack W P).length
  have validmono : ∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A →
      (Conjectures.Bsd.SeedC04.WallDom.rat t).Valid A := by
    intro A hA
    exact ⟨⟨fun i j nz => hst (hA.1.1 nz), fun i j nz => hst (hA.1.2 nz)⟩,
      hA.2⟩
  have rowmono : ∀ {v : Conjectures.Bsd.SeedC03.QRow ℕ}, Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v →
      Conjectures.Bsd.RadcomMegaC04C06.PacketRow t v := by
    intro v hv
    cases hv with
    | axis hi => exact .axis (hst hi)
    | pair hi hj hne hz => exact .pair (hst hi) (hst hj) hne hz
  have stepmono : ∀ {p : Conjectures.Bsd.SeedC04.Wall ℤ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Step p →
      (Conjectures.Bsd.SeedC04.WallDom.rat t).Step p := by
    intro p hp
    exact ⟨⟨fun i j nz => hst (hp.ray.1 nz), hp.ray.2.1, hp.ray.2.2⟩,
      hp.scalar, hp.nonneg⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro A p hA hp
      exact h.wall.laws.on (validmono hA) (stepmono hp)
    · intro A p hA hp ht
      exact h.wall.laws.zero (validmono hA) (stepmono hp) ht
    · intro A p q' hA hp hq hsame
      exact h.wall.laws.add (validmono hA) (stepmono hp) (stepmono hq) hsame
    · intro A p q' hA hp hq
      exact h.wall.laws.comm (validmono hA) (stepmono hp) (stepmono hq)
    · intro A p q' hA hp hq halt hfull
      exact h.wall.cover (validmono hA) (stepmono hp) (stepmono hq) halt hfull
    · intro A hA
      simpa only [hdet hA] using h.wall.rk (validmono hA)
  · intro A v hA hv Bx w g b
    exact h.le (validmono hA) (rowmono hv) Bx w g b
  · intro A v hA hpdA hv
    rw [← hspan hA hpdA hv]
    exact h.packet (validmono hA) (hpd hA hpdA) (rowmono hv)
  · intro A v p hA hp hv Bx w g b
    exact h.map_wall (validmono hA) (stepmono hp) (rowmono hv) Bx w g b
  · intro A v τ hA hpdA hv hτ hτ0 hle Bx w g
    rw [← hspan hA hpdA hv] at hle ⊢
    exact h.inf (validmono hA) (hpd hA hpdA) (rowmono hv) hτ hτ0 hle Bx w g
  · intro A v τ hA hpdA hv hτ hτ0 hle p d hp hd Bx w g
    rw [← hspan hA hpdA hv] at hle ⊢
    exact h.inf_spec (validmono hA) (hpd hA hpdA) (rowmono hv) hτ hτ0 hle
      hp hd Bx w g
  · intro A hA hpdA hdiag Bx w
    have hf := h.fam (validmono hA) (hpd hA hpdA) hdiag Bx w
    refine ⟨hf.le, fun hi => ?_, fun hi hj hne => ?_⟩
    · rw [← hspan hA hpdA (.axis (Finset.mem_coe.mp hi))]
      exact hf.fan (Finset.mem_coe.mpr (hst (Finset.mem_coe.mp hi)))
    · rw [← hspan hA hpdA (.axis (Finset.mem_coe.mp hi))]
      exact hf.stable (Finset.mem_coe.mpr (hst (Finset.mem_coe.mp hi)))
        (Finset.mem_coe.mpr (hst (Finset.mem_coe.mp hj))) hne
  · intro A i j z hA hpdA hdiag hi hj hne hz Bx w g g' b b' hb hb'
    exact h.pair (validmono hA) (hpd hA hpdA) hdiag (hst hi) (hst hj)
      hne hz Bx w g g' hb hb'

theorem A16ClosureVmarkTransferFullPadAssembly : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {s t : Finset ℕ} {K : ℝ} {B : Conjectures.Bsd.SeedC03.HMat ℕ}, s ⊆ t → (Conjectures.Bsd.SeedC04.WallDom.rat (t \ s)).Valid B → Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q t 1 K → Conjectures.Bsd.RadcomMegaC04C06.PacketRFLaws (q.shift B) s ((B.restr (t \ s)).detP) → Conjectures.Bsd.RadcomMegaC04C06.pktPriceBound (q.shift B) s ((B.restr (t \ s)).detP) K → Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull (q.shift B) s ((B.restr (t \ s)).detP) K) := by
  intro W _ P _ E q s t K B hst hB h hlaws hpb
  have addvalid : ∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A →
      (Conjectures.Bsd.SeedC04.WallDom.rat t).Valid (B + A) := by
    intro A hA
    refine ⟨⟨fun i j nz => ?_, fun i j nz => ?_⟩,
      fun i j => add_mem (hB.2 i j) (hA.2 i j)⟩
    · by_cases e : B i j = 0
      · have : A i j ≠ 0 := by
          intro e'; apply nz; simp [e, e']
        exact hst (hA.1.1 this)
      · exact (Finset.mem_sdiff.mp (hB.1.1 e)).1
    · by_cases e : B i j = 0
      · have : A i j ≠ 0 := by
          intro e'; apply nz; simp [e, e']
        exact hst (hA.1.2 this)
      · exact (Finset.mem_sdiff.mp (hB.1.2 e)).1
  have rowmono : ∀ {v : Conjectures.Bsd.SeedC03.QRow ℕ}, Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v →
      Conjectures.Bsd.RadcomMegaC04C06.PacketRow t v := by
    intro v hv
    cases hv with
    | axis hi => exact .axis (hst hi)
    | pair hi hj hne hz => exact .pair (hst hi) (hst hj) hne hz
  exact ⟨⟨hlaws, fun hA hv => h.reg (addvalid hA) (rowmono hv)⟩,
    h.K_nonneg, hpb⟩

theorem A16ClosureVmarkTransferPosdefAdd : (∀ {s : Finset ℕ} {A B : Conjectures.Bsd.SeedC03.HMat ℕ}, A.PosDefOn s → (∀ x : Conjectures.Bsd.SeedC03.QCol ℕ, Conjectures.Bsd.SeedC03.QMat.Rows x s → 0 ≤ B.quad x) → (A + B).PosDefOn s) := by
  intro s A B hA hB x hx hx0
  show 0 < (A + B).quad x
  rw [Conjectures.Bsd.SeedC03.HMat.add_quad]
  exact add_pos_of_pos_of_nonneg (hA hx hx0) (hB x hx)

theorem A16ClosureVmarkTransferPosdefMono : (∀ {s t : Finset ℕ} {A : Conjectures.Bsd.SeedC03.HMat ℕ}, s ⊆ t → A.PosDefOn t → A.PosDefOn s) := by
  intro s t A hst h x hx hx0
  exact h (hx.mono hst) hx0

theorem A16ClosureVmarkTransferPriceBoundShift : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {s t : Finset ℕ} {K : ℝ} {B : Conjectures.Bsd.SeedC03.HMat ℕ}, Conjectures.Bsd.RadcomMegaC04C06.pktPriceBound q t 1 K → (∀ g : Conjectures.Bsd.RadcomMegaC04C06.GridTest E, Conjectures.Bsd.RadcomMegaC04C06.GridTestValid g s → Conjectures.Bsd.RadcomMegaC04C06.pktGridPrice (q.shift B) s g = Conjectures.Bsd.RadcomMegaC04C06.pktGridPrice q t {g with A := B + g.A} ∧ Conjectures.Bsd.RadcomMegaC04C06.GridTestTarget {g with A := B + g.A} t K = (B.restr (t \ s)).detP * Conjectures.Bsd.RadcomMegaC04C06.GridTestTarget g s K ∧ Conjectures.Bsd.RadcomMegaC04C06.GridTestValid {g with A := B + g.A} t) → (∀ d : Conjectures.Bsd.RadcomMegaC04C06.DBTest E, Conjectures.Bsd.RadcomMegaC04C06.DBTestValid d s → Conjectures.Bsd.RadcomMegaC04C06.pktDbPrice (q.shift B) d = Conjectures.Bsd.RadcomMegaC04C06.pktDbPrice q {d with A := B + d.A} ∧ Conjectures.Bsd.RadcomMegaC04C06.DBTestTarget {d with A := B + d.A} t = (B.restr (t \ s)).detP * Conjectures.Bsd.RadcomMegaC04C06.DBTestTarget d s ∧ Conjectures.Bsd.RadcomMegaC04C06.DBTestValid {d with A := B + d.A} t) → Conjectures.Bsd.RadcomMegaC04C06.pktPriceBound (q.shift B) s ((B.restr (t \ s)).detP) K) := by
  intro W _ P _ E q s t K B h hgrid hdb r hr
  cases r with
  | grid g =>
    obtain ⟨hprice, htarget, hvalid⟩ := hgrid g hr
    show Conjectures.Bsd.RadcomMegaC04C06.pktGridPrice (q.shift B) s g ≤
      (B.restr (t \ s)).detP * Conjectures.Bsd.RadcomMegaC04C06.GridTestTarget g s K
    rw [hprice, ← htarget]
    simpa [Conjectures.Bsd.RadcomMegaC04C06.pktPrice, Conjectures.Bsd.RadcomMegaC04C06.PRTestTarget] using h (r := Conjectures.Bsd.RadcomMegaC04C06.PRTest.grid {g with A := B + g.A}) hvalid
  | db d =>
    obtain ⟨hprice, htarget, hvalid⟩ := hdb d hr
    show Conjectures.Bsd.RadcomMegaC04C06.pktDbPrice (q.shift B) d ≤
      (B.restr (t \ s)).detP * Conjectures.Bsd.RadcomMegaC04C06.DBTestTarget d s
    rw [hprice, ← htarget]
    simpa [Conjectures.Bsd.RadcomMegaC04C06.pktPrice, Conjectures.Bsd.RadcomMegaC04C06.PRTestTarget] using h (r := Conjectures.Bsd.RadcomMegaC04C06.PRTest.db {d with A := B + d.A}) hvalid
