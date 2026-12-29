import Mathlib

theorem Conjectures.Liuxiv.SeriesLeastDenominator : (∀ (K I : Type) [Field K] [Fintype I] [DecidableEq I]
  (M : Matrix I I (Polynomial K)) (v : I → PowerSeries K) (w : I → Polynomial K),
  M.det ≠ 0 →
  (M.map Polynomial.toPowerSeries).mulVec v = (fun i => (w i).toPowerSeries) →
  ∃! d : Polynomial K, d.Monic ∧ d ∣ M.det ∧ d.eval 0 ≠ 0 ∧
    ∀ p : Polynomial K, d ∣ p ↔
      ∀ i, ∃ u : Polynomial K, p.toPowerSeries * v i = u.toPowerSeries) := by
  intro K I _ _ _ M v w hdet hMv
  classical
  let S : Ideal (Polynomial K) :=
    { carrier := {p | ∀ i, ∃ u : Polynomial K,
        p.toPowerSeries * v i = u.toPowerSeries},
      zero_mem' := by
        intro i
        exact ⟨0, by simp⟩,
      add_mem' := by
        intro a b ha hb i
        obtain ⟨u, hu⟩ := ha i
        obtain ⟨t, ht⟩ := hb i
        refine ⟨u + t, ?_⟩
        rw [Polynomial.coe_add, Polynomial.coe_add]
        linear_combination hu + ht,
      smul_mem' := by
        intro a b hb i
        obtain ⟨u, hu⟩ := hb i
        refine ⟨a * u, ?_⟩
        show (a • b).toPowerSeries * v i = (a * u).toPowerSeries
        rw [smul_eq_mul, Polynomial.coe_mul, Polynomial.coe_mul, mul_assoc, hu] }
  have hmem : ∀ p : Polynomial K, p ∈ S ↔
      ∀ i, ∃ u : Polynomial K, p.toPowerSeries * v i = u.toPowerSeries :=
    fun p => Iff.rfl
  have hdet_mem : M.det ∈ S := by
    intro i
    refine ⟨(Matrix.adjugate M).mulVec w i, ?_⟩
    have key : ((Matrix.adjugate M).map Polynomial.toPowerSeries).mulVec
          ((M.map Polynomial.toPowerSeries).mulVec v) =
        ((Matrix.adjugate M).map Polynomial.toPowerSeries).mulVec
          (fun i => (w i).toPowerSeries) := by
      rw [hMv]
    rw [Matrix.mulVec_mulVec] at key
    have hadj : (Matrix.adjugate M).map Polynomial.toPowerSeries *
          M.map Polynomial.toPowerSeries =
        Matrix.diagonal (fun _ => M.det.toPowerSeries) := by
      have hψ : ∀ N : Matrix I I (Polynomial K),
          N.map Polynomial.toPowerSeries =
            N.map Polynomial.coeToPowerSeries.ringHom := fun N => rfl
      calc (Matrix.adjugate M).map Polynomial.toPowerSeries *
              M.map Polynomial.toPowerSeries
          = ((Matrix.adjugate M * M).map
              Polynomial.coeToPowerSeries.ringHom) := by
            rw [hψ, hψ, Matrix.map_mul]
        _ = Matrix.diagonal (fun _ => M.det.toPowerSeries) := by
            rw [Matrix.adjugate_mul]
            ext i j
            by_cases hij : i = j
            · subst hij
              simp [Matrix.diagonal]
            · simp [Matrix.diagonal, hij]
    rw [hadj] at key
    have hi := congrFun key i
    rw [Matrix.mulVec_diagonal] at hi
    rw [hi]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [show ((∑ x, M.adjugate i x * w x : Polynomial K).toPowerSeries) =
        ∑ x, (M.adjugate i x * w x).toPowerSeries from
        map_sum Polynomial.coeToPowerSeries.ringHom _ _]
    simp only [Polynomial.coe_mul]
  obtain ⟨d0, hd0⟩ : ∃ d0 : Polynomial K, Ideal.span {d0} = S :=
    ⟨Submodule.IsPrincipal.generator S, Ideal.span_singleton_generator S⟩
  have hd0ne : d0 ≠ 0 := by
    intro h
    subst h
    rw [← hd0] at hdet_mem
    simp at hdet_mem
    exact hdet hdet_mem
  let d := normalize d0
  have hdmonic : d.Monic := Polynomial.monic_normalize hd0ne
  have hassoc : Associated d d0 := normalize_associated d0
  have hdvd_iff : ∀ p : Polynomial K, d ∣ p ↔ p ∈ S := by
    intro p
    rw [← hd0, Ideal.mem_span_singleton]
    exact ⟨fun h => dvd_trans hassoc.symm.dvd h,
      fun h => dvd_trans hassoc.dvd h⟩
  have hd_mem : d ∈ S := (hdvd_iff d).mp dvd_rfl
  have hd_det : d ∣ M.det := (hdvd_iff M.det).mpr hdet_mem
  have hd_eval : d.eval 0 ≠ 0 := by
    intro hev
    obtain ⟨e, he⟩ : Polynomial.X ∣ d := by
      have h := (Polynomial.dvd_iff_isRoot (p := d) (a := 0)).mpr hev
      simpa using h
    have he_mem : e ∈ S := by
      intro i
      obtain ⟨u, hu⟩ := (hmem d).mp hd_mem i
      have hu0 : u.eval 0 = 0 := by
        have hc := congrArg PowerSeries.constantCoeff hu
        simp only [map_mul, Polynomial.constantCoeff_coe,
          Polynomial.coeff_zero_eq_eval_zero, hev, zero_mul] at hc
        exact hc.symm
      obtain ⟨u', hu'⟩ : Polynomial.X ∣ u := by
        have h := (Polynomial.dvd_iff_isRoot (p := u) (a := 0)).mpr hu0
        simpa using h
      refine ⟨u', ?_⟩
      have hXne : (Polynomial.X : Polynomial K).toPowerSeries ≠ 0 := by
        simp
      apply mul_left_cancel₀ hXne
      calc (Polynomial.X : Polynomial K).toPowerSeries * (e.toPowerSeries * v i)
          = d.toPowerSeries * v i := by
            rw [he]
            simp only [Polynomial.coe_mul, mul_assoc]
        _ = u.toPowerSeries := hu
        _ = (Polynomial.X : Polynomial K).toPowerSeries * u'.toPowerSeries := by
            rw [hu']
            simp only [Polynomial.coe_mul]
    obtain ⟨a, ha⟩ := (hdvd_iff e).mpr he_mem
    have hdne : d ≠ 0 := hdmonic.ne_zero
    have h1 : (1 : Polynomial K) = Polynomial.X * a := by
      apply mul_left_cancel₀ hdne
      calc d * 1 = d := mul_one d
        _ = Polynomial.X * e := he
        _ = d * (Polynomial.X * a) := by
            rw [ha]
            ring
    have h2 := congrArg (Polynomial.eval 0) h1
    simp at h2
  refine ⟨d, ⟨hdmonic, hd_det, hd_eval,
    fun p => (hdvd_iff p).trans (hmem p)⟩, ?_⟩
  intro d' hd'
  obtain ⟨hd'monic, -, -, hd'prop⟩ := hd'
  have h1 : d ∣ d' := (hdvd_iff d').mpr ((hd'prop d').mp dvd_rfl)
  have h2 : d' ∣ d := (hd'prop d).mpr ((hmem d).mp hd_mem)
  calc d' = normalize d' :=
        (Polynomial.Monic.normalize_eq_self hd'monic).symm
    _ = normalize d := normalize_eq_normalize_iff_associated.mpr (associated_of_dvd_dvd h2 h1)
    _ = d := Polynomial.Monic.normalize_eq_self hdmonic
