import OMAStatements.S_mo_206692

theorem OMA.solution : type_of% @OMA.S_mo_206692.main := by
  intro A F _ _ _ _ _ s hsne hs
  let S : Set A := {b : A | ∀ m ∈ s, b ∉ m}
  have hS_one : (1 : A) ∈ S := fun m hm h1 =>
    (hs m hm).ne_top (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
  have hS_mul : ∀ {a b : A}, a ∈ S → b ∈ S → a * b ∈ S := fun ha hb m hm hab =>
    ((hs m hm).isPrime.mem_or_mem hab).elim (ha m hm) (hb m hm)
  have hS_ne_zero : ∀ {b : A}, b ∈ S → b ≠ 0 := by
    obtain ⟨m₀, hm₀⟩ := hsne
    intro b hb h0
    exact hb m₀ hm₀ (h0 ▸ m₀.zero_mem)
  have hS_map_ne_zero : ∀ {b : A}, b ∈ S → algebraMap A F b ≠ 0 := fun hb h0 =>
    hS_ne_zero hb (IsFractionRing.injective A F (by simpa using h0))
  let R : Subalgebra A F :=
    { carrier := {x : F | ∃ a b : A, b ∈ S ∧ x = algebraMap A F a / algebraMap A F b}
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * a₂, b₁ * b₂, hS_mul hb₁ hb₂, by
          rw [map_mul, map_mul, div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, hS_one, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * b₂ + b₁ * a₂, b₁ * b₂, hS_mul hb₁ hb₂, ?_⟩
        rw [div_add_div _ _ (hS_map_ne_zero hb₁) (hS_map_ne_zero hb₂),
          map_add, map_mul, map_mul, map_mul]
      zero_mem' := ⟨0, 1, hS_one, by simp⟩
      algebraMap_mem' := fun a => ⟨a, 1, hS_one, by simp⟩ }
  have h_inj : Function.Injective (algebraMap A R) := by
    intro a b hab
    exact IsFractionRing.injective A F (congr_arg Subtype.val hab)
  let invR : ∀ (b : A), b ∈ S → R := fun b hb =>
    ⟨(algebraMap A F b)⁻¹, 1, b, hb, by simp⟩
  have h_mul_invR : ∀ (b : A) (hb : b ∈ S), algebraMap A R b * invR b hb = 1 := by
    intro b hb
    exact Subtype.ext (mul_inv_cancel₀ (hS_map_ne_zero hb))
  have h_frac : ∀ x : R, ∃ a b : A, b ∈ S ∧ x * algebraMap A R b = algebraMap A R a := by
    intro x
    obtain ⟨a, b, hb, hx⟩ := x.2
    refine ⟨a, b, hb, Subtype.ext ?_⟩
    change x.val * algebraMap A F b = algebraMap A F a
    rw [hx, div_mul_cancel₀ _ (hS_map_ne_zero hb)]
  let e : s → Ideal R := fun i => Ideal.map (algebraMap A R) i.val
  have h_comap : ∀ i : s, Ideal.comap (algebraMap A R) (e i) = i.val := by
    intro i
    apply le_antisymm _ Ideal.le_comap_map
    let K : Ideal R :=
      { carrier := {x : R | ∃ a ∈ i.val, ∃ b ∈ S, x * algebraMap A R b = algebraMap A R a}
        zero_mem' := ⟨0, i.val.zero_mem, 1, hS_one, by simp⟩
        add_mem' := by
          rintro x y ⟨a₁, ha₁, b₁, hb₁, hx⟩ ⟨a₂, ha₂, b₂, hb₂, hy⟩
          refine ⟨a₁ * b₂ + a₂ * b₁,
            add_mem (i.val.mul_mem_right _ ha₁) (i.val.mul_mem_right _ ha₂),
            b₁ * b₂, hS_mul hb₁ hb₂, ?_⟩
          have h1 : (x + y) * algebraMap A R (b₁ * b₂) =
              x * algebraMap A R b₁ * algebraMap A R b₂ +
              y * algebraMap A R b₂ * algebraMap A R b₁ := by
            rw [map_mul]
            ring
          rw [h1, hx, hy, map_add, map_mul, map_mul]
        smul_mem' := by
          rintro r x ⟨a₁, ha₁, b₁, hb₁, hx⟩
          obtain ⟨a₀, b₀, hb₀, hr⟩ := h_frac r
          refine ⟨a₀ * a₁, i.val.mul_mem_left _ ha₁, b₀ * b₁, hS_mul hb₀ hb₁, ?_⟩
          have h1 : (r • x) * algebraMap A R (b₀ * b₁) =
              (r * algebraMap A R b₀) * (x * algebraMap A R b₁) := by
            rw [smul_eq_mul, map_mul]
            ring
          rw [h1, hr, hx, map_mul] }
    have hle : e i ≤ K :=
      Ideal.map_le_iff_le_comap.mpr fun a ha => ⟨a, ha, 1, hS_one, by simp⟩
    intro a ha
    obtain ⟨c, hc, b, hb, hEq⟩ := hle ha
    have hab : a * b = c := h_inj (by rw [map_mul, hEq])
    have hab_mem : a * b ∈ i.val := hab ▸ hc
    exact ((hs i.val i.2).isPrime.mem_or_mem hab_mem).resolve_right (hb i.val i.2)
  have h_inj_e : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    rw [← h_comap i, ← h_comap j, hij]
  have h_max_e : ∀ i : s, (e i).IsMaximal := by
    intro i
    rw [Ideal.isMaximal_iff]
    refine ⟨?_, ?_⟩
    · intro h1
      have h1' : (1 : A) ∈ Ideal.comap (algebraMap A R) (e i) := by
        simpa using h1
      rw [h_comap] at h1'
      exact (hs i.val i.2).ne_top (Ideal.eq_top_of_isUnit_mem _ h1' isUnit_one)
    · intro J x hle hx hxJ
      obtain ⟨a, b, hb, hxa⟩ := h_frac x
      have haJ : algebraMap A R a ∈ J := by
        rw [← hxa]
        exact J.mul_mem_right _ hxJ
      have ha_not : a ∉ i.val := by
        intro ha
        have hx_eq : x = algebraMap A R a * invR b hb := by
          rw [← hxa, mul_assoc, h_mul_invR b hb, mul_one]
        rw [hx_eq] at hx
        exact hx ((e i).mul_mem_right _ (Ideal.mem_map_of_mem _ ha))
      have h1_sup : (1 : A) ∈ i.val ⊔ Ideal.span {a} :=
        (Ideal.isMaximal_iff.mp (hs i.val i.2)).2 (i.val ⊔ Ideal.span {a}) a
          le_sup_left ha_not (Ideal.mem_sup_right (Ideal.subset_span rfl))
      rw [Submodule.mem_sup] at h1_sup
      obtain ⟨u, hu, v, hv, huv⟩ := h1_sup
      rw [Ideal.mem_span_singleton] at hv
      obtain ⟨r, rfl⟩ := hv
      have h1_eq : (1 : R) = algebraMap A R u + algebraMap A R a * algebraMap A R r := by
        have := congr_arg (algebraMap A R) huv
        simpa [map_add, map_mul] using this.symm
      rw [h1_eq]
      exact J.add_mem (hle (Ideal.mem_map_of_mem _ hu)) (J.mul_mem_right _ haJ)
  refine ⟨R, e, fun x => Iff.rfl, h_inj_e, ?_, h_comap⟩
  intro M
  constructor
  · intro hM
    let P : Ideal A := Ideal.comap (algebraMap A R) M
    have hP_sub : (P : Set A) ⊆ ⋃ m ∈ s, (m : Set A) := by
      intro b hb
      by_contra hnot
      simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop, not_exists, not_and] at hnot
      have hbS : b ∈ S := hnot
      have h1M : (1 : R) ∈ M := by
        rw [← h_mul_invR b hbS]
        exact M.mul_mem_right _ hb
      exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)
    obtain ⟨m, hm, hPm⟩ :=
      (Ideal.subset_union_prime (f := id) (⊥ : Ideal A) (⊥ : Ideal A)
        (fun m hm _ _ => (hs m hm).isPrime)).mp hP_sub
    refine ⟨⟨m, hm⟩, ?_⟩
    have hle : M ≤ e ⟨m, hm⟩ := by
      intro x hxM
      obtain ⟨a, b, hb, hxa⟩ := h_frac x
      have haP : a ∈ P := by
        show algebraMap A R a ∈ M
        rw [← hxa]
        exact M.mul_mem_right _ hxM
      have ha_e : algebraMap A R a ∈ e ⟨m, hm⟩ :=
        Ideal.mem_map_of_mem _ (hPm haP)
      have hx_eq : x = algebraMap A R a * invR b hb := by
        rw [← hxa, mul_assoc, h_mul_invR b hb, mul_one]
      rw [hx_eq]
      exact (e ⟨m, hm⟩).mul_mem_right _ ha_e
    exact (hM.eq_of_le (h_max_e ⟨m, hm⟩).ne_top hle).symm
  · rintro ⟨i, rfl⟩
    exact h_max_e i
