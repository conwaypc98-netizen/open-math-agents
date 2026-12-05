import OMAStatements.S_mo_241766

open OMA.S_mo_241766

theorem OMA.solution : type_of% @OMA.S_mo_241766.main := by
  intro α M k hBase I _hI
  have h1 : (∀ B, M.IsBase B → ∃ b, Represents I B b) ↔ RankTest M I := by
    constructor
    · intro h J A hA hAsub
      obtain ⟨B, hB, hAB⟩ := hA.exists_isBase_superset
      obtain ⟨b, _hbinj, hbrange, hbmem⟩ := h B hB
      have hsub : A ⊆ b '' ((Jᶜ : Finset (Fin k)) : Set (Fin k)) := by
        intro a ha
        obtain ⟨i, rfl⟩ : a ∈ Set.range b := hbrange ▸ hAB ha
        refine ⟨i, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_compl]
        intro hi
        exact (hAsub ha).2 (Set.mem_biUnion hi (hbmem i))
      calc
        A.ncard ≤ (b '' ((Jᶜ : Finset (Fin k)) : Set (Fin k))).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ ((Jᶜ : Finset (Fin k)) : Set (Fin k)).ncard :=
          Set.ncard_image_le (Set.toFinite _)
        _ = (Jᶜ : Finset (Fin k)).card := Set.ncard_coe_finset _
        _ = k - J.card := by simp [Finset.card_compl]
    · intro hRank B hB
      classical
      obtain ⟨hBfin, hBcard⟩ := hBase B hB
      let Bfin : Finset α := hBfin.toFinset
      have hBfin_card : Bfin.card = k := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hBcard]
      let t : Fin k → Finset α := fun i => Bfin.filter (fun x => x ∈ I i)
      have hHall : ∀ J : Finset (Fin k), J.card ≤ (J.biUnion t).card := by
        intro J
        let Afin : Finset α := Bfin \ J.biUnion t
        have hsub_Bfin : J.biUnion t ⊆ Bfin := by
          intro x hx
          rw [Finset.mem_biUnion] at hx
          obtain ⟨i, -, hxi⟩ := hx
          exact (Finset.mem_filter.mp hxi).1
        have hcard_sum : Afin.card + (J.biUnion t).card = k :=
          (Finset.card_sdiff_add_card_eq_card hsub_Bfin).trans hBfin_card
        have hAfin_sub_B : (Afin : Set α) ⊆ B := by
          intro x hx
          exact hBfin.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1
        have hAfin_indep : M.Indep (Afin : Set α) := hB.indep.subset hAfin_sub_B
        have hAfin_disj : (Afin : Set α) ⊆ M.E \ (⋃ i ∈ J, I i) := by
          intro x hx
          refine ⟨hB.subset_ground (hAfin_sub_B hx), ?_⟩
          rw [Set.mem_iUnion₂]
          rintro ⟨i, hi, hxi⟩
          have hx' := Finset.mem_sdiff.mp hx
          exact hx'.2 (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hx'.1, hxi⟩⟩)
        have hbound := hRank J (Afin : Set α) hAfin_indep hAfin_disj
        rw [Set.ncard_coe_finset] at hbound
        have hJ_le : J.card ≤ k := by simpa using J.card_le_univ
        omega
      obtain ⟨b, hbinj, hbmem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
      refine ⟨b, hbinj, ?_, fun i => (Finset.mem_filter.mp (hbmem i)).2⟩
      have himg_sub : Finset.univ.image b ⊆ Bfin := by
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp (hbmem i)).1
      have himg_eq : Finset.univ.image b = Bfin := by
        apply Finset.eq_of_subset_of_card_le himg_sub
        rw [Finset.card_image_of_injective _ hbinj, Finset.card_univ, Fintype.card_fin, hBfin_card]
      ext x
      rw [← hBfin.mem_toFinset]
      change x ∈ Set.range b ↔ x ∈ Bfin
      rw [← himg_eq]
      simp
  have huniq : ∀ B b, Represents I B b →
      ((∀ b', Represents I B b' → b' = b) ↔ Rigid I b) := by
    intro B b ⟨hbinj, hbrange, _hbmem⟩
    constructor
    · intro hu p hp
      have hbp : Represents I B (b ∘ p) := by
        refine ⟨hbinj.comp p.injective, ?_, hp⟩
        rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hbrange]
      have heq := hu (b ∘ p) hbp
      exact Equiv.ext fun i => hbinj (congr_fun heq i)
    · intro hrig b' ⟨hb'inj, hb'range, hb'mem⟩
      let eb : Fin k ≃ B := Equiv.ofBijective
        (fun i => ⟨b i, hbrange ▸ Set.mem_range_self i⟩)
        ⟨fun i j h => hbinj (Subtype.ext_iff.mp h),
         fun ⟨x, hx⟩ => by obtain ⟨i, rfl⟩ := hbrange.symm ▸ hx; exact ⟨i, rfl⟩⟩
      let eb' : Fin k ≃ B := Equiv.ofBijective
        (fun i => ⟨b' i, hb'range ▸ Set.mem_range_self i⟩)
        ⟨fun i j h => hb'inj (Subtype.ext_iff.mp h),
         fun ⟨x, hx⟩ => by obtain ⟨i, rfl⟩ := hb'range.symm ▸ hx; exact ⟨i, rfl⟩⟩
      let p : Equiv.Perm (Fin k) := eb'.trans eb.symm
      have hbp : ∀ i, b (p i) = b' i := fun i =>
        congr_arg Subtype.val (eb.apply_symm_apply (eb' i))
      have hp1 : p = 1 := hrig p (fun i => by rw [hbp i]; exact hb'mem i)
      ext i
      rw [← hbp i, hp1]
      rfl
  refine ⟨h1, ?_⟩
  constructor
  · intro hu
    have hex : ∀ B, M.IsBase B → ∃ b, Represents I B b := fun B hB =>
      let ⟨b, hb, _⟩ := hu B hB; ⟨b, hb⟩
    refine ⟨h1.mp hex, fun B hB b hb => ?_⟩
    obtain ⟨b0, hb0, hb0u⟩ := hu B hB
    have hbb0 : b = b0 := hb0u b hb
    subst hbb0
    exact (huniq B b hb0).mp hb0u
  · rintro ⟨hRank, hRig⟩ B hB
    obtain ⟨b, hb⟩ := h1.mpr hRank B hB
    exact ⟨b, hb, (huniq B b hb).mpr (hRig B hB b hb)⟩
