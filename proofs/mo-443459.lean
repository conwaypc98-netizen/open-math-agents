import OMAStatements.S_mo_443459

open CategoryTheory Function Polynomial OMA.S_mo_443459

private lemma surjection_empty_of_lt {m n : ℕ} (h : m < n) (a : Surjection m n) : False := by
  have hle : Fintype.card (Ordinal n) ≤ Fintype.card (Ordinal m) :=
    Fintype.card_le_of_surjective a.val a.prop
  simp only [Ordinal, Fintype.card_fin] at hle
  omega

theorem OMA.solution : type_of% @OMA.S_mo_443459.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n v
    funext a
    have h : a.val.comp OrderHom.id = a.val := by
      ext x
      rfl
    have hs : Surjective (a.val.comp OrderHom.id) := h ▸ a.prop
    simp only [coface, dif_pos hs]
    congr 1
  · intro m l r n f g v
    funext a
    have hcomp : (a.val.comp g).comp f = a.val.comp (g.comp f) := by
      ext x
      rfl
    by_cases hg : Surjective (a.val.comp g)
    · by_cases hgf : Surjective (a.val.comp (g.comp f))
      · have hgf' : Surjective ((a.val.comp g).comp f) := hcomp ▸ hgf
        simp only [coface, dif_pos hg, dif_pos hgf', dif_pos hgf]
        congr 1
      · have hgf' : ¬ Surjective ((a.val.comp g).comp f) := hcomp ▸ hgf
        simp only [coface, dif_pos hg, dif_neg hgf', dif_neg hgf]
    · have hgf : ¬ Surjective (a.val.comp (g.comp f)) := by
        intro h
        apply hg
        intro y
        rcases h y with ⟨x, hx⟩
        exact ⟨f x, hx⟩
      simp only [coface, dif_neg hg, dif_neg hgf]
  · intro m v
    rw [← LocalizedModule.zero_mk (1 : Submonoid.powers (X : R)), LocalizedModule.mk_eq]
    refine ⟨⟨X ^ (m + 1), m + 1, rfl⟩, ?_⟩
    simp only [one_smul, smul_zero]
    funext n a
    change (X : R) ^ (m + 1) • v n a = 0
    rcases le_or_gt n m with hn | hn
    · obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (v n a)
      rw [← hp]
      change Ideal.Quotient.mk (truncationIdeal n) ((X : R) ^ (m + 1) * p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, truncationIdeal, Ideal.mem_span_singleton]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (X : R) (by omega)) p
    · exact (surjection_empty_of_lt hn a).elim
  · intro d hd v
    funext q
    apply Subtype.ext
    funext a
    change (v q).val a = 0
    have hne : q.val.1 ≠ q.val.2 := by
      have hq := q.prop
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (surjection_empty_of_lt hlt a).elim
    · have h0 : coface a.val (v q).val = 0 := (v q).prop q.val.2 hgt a
      have hev := congrFun h0 (identity q.val.2)
      have hid : (identity q.val.2).val.comp a.val = a.val := by
        ext x
        rfl
      have hs : Surjective ((identity q.val.2).val.comp a.val) := hid ▸ a.prop
      simp only [coface, dif_pos hs, Pi.zero_apply] at hev
      have ha : (⟨(identity q.val.2).val.comp a.val, hs⟩ : Surjection q.val.1 q.val.2) = a :=
        Subtype.ext hid
      rw [ha] at hev
      exact hev
  · let v : productTotal 0 := fun q =>
      ⟨fun _ => Ideal.Quotient.mk (truncationIdeal q.val.2) 1, by
        intro l hl u
        funext a
        have hq : q.val.1 = q.val.2 := by
          have := q.prop
          omega
        exact (surjection_empty_of_lt (by omega : l < q.val.2) a).elim⟩
    refine ⟨v, ?_⟩
    intro h
    rw [← LocalizedModule.zero_mk (1 : Submonoid.powers (X : R)), LocalizedModule.mk_eq] at h
    rcases h with ⟨⟨s, k, rfl⟩, hs⟩
    simp only [one_smul, smul_zero] at hs
    let q : Bidegree 0 := ⟨(k, k), by omega⟩
    have hq := congrFun hs q
    have hval := congrArg Subtype.val hq
    have hev := congrFun hval (identity k)
    change (X : R) ^ k • Ideal.Quotient.mk (truncationIdeal k) 1 = 0 at hev
    change Ideal.Quotient.mk (truncationIdeal k) ((X : R) ^ k * 1) = 0 at hev
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, truncationIdeal, Ideal.mem_span_singleton] at hev
    have hdeg := Polynomial.natDegree_le_of_dvd hev (pow_ne_zero k (Polynomial.X_ne_zero (R := ℂ)))
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at hdeg
    omega
