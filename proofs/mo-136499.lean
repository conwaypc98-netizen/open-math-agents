import OMAStatements.S_mo_136499

-- Problem: Partial sums of partitions
-- Upstream: formal-conjectures statements/mo-136499.lean:0 (declaration OMA.S_mo_136499.main)
-- Credit: @conwaypc98-netizen (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_136499.Sol

open scoped BigOperators

/-- The integer partition of `n` given by all cycle lengths of `σ`, including fixed points. -/
def fullCycleType {n : ℕ} (σ : Equiv.Perm (Fin n)) : Nat.Partition n where
  parts := σ.cycleType + Multiset.replicate (n - σ.cycleType.sum) 1
  parts_pos := by
    intro i hi
    simp only [Multiset.mem_add, Multiset.mem_replicate] at hi
    rcases hi with hi | ⟨_, rfl⟩
    · exact lt_of_lt_of_le (by norm_num) (Equiv.Perm.two_le_of_mem_cycleType hi)
    · norm_num
  parts_sum := by
    have hle : σ.cycleType.sum ≤ n := by
      simpa using Equiv.Perm.sum_cycleType_le σ
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega

lemma exists_submultiset_map_eq {α β : Type*} (f : α → β) :
    ∀ {s : Multiset α} {m : Multiset β}, m ≤ s.map f → ∃ t : Multiset α, t ≤ s ∧ t.map f = m := by
  intro s m
  induction m using Multiset.induction_on generalizing s with
  | empty =>
    intro _
    exact ⟨0, Multiset.zero_le _, rfl⟩
  | cons b m' ih =>
    intro h
    have hb : b ∈ s.map f := Multiset.mem_of_le h (Multiset.mem_cons_self b m')
    rcases Multiset.mem_map.mp hb with ⟨a, has, rfl⟩
    rcases Multiset.exists_cons_of_mem has with ⟨s', rfl⟩
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at h
    rcases ih h with ⟨t', ht', hmap⟩
    exact ⟨a ::ₘ t', Multiset.cons_le_cons a ht', by rw [Multiset.map_cons, hmap]⟩

lemma pow_mem_of_image_eq {n : ℕ} {σ : Equiv.Perm (Fin n)} {a : Finset (Fin n)}
    (ha : a.image σ = a) {x : Fin n} (hx : x ∈ a) (m : ℕ) : (σ ^ m) x ∈ a := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← ha]
    exact Finset.mem_image_of_mem σ ih

lemma cycle_pow_mem_support_and_eq {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (hτ : τ ∈ σ.cycleFactorsFinset) {x : Fin n} (hx : x ∈ τ.support) (m : ℕ) :
    (τ ^ m) x ∈ τ.support ∧ (τ ^ m) x = (σ ^ m) x := by
  have hagree : ∀ z ∈ τ.support, τ z = σ z := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ).2
  induction m with
  | zero => exact ⟨hx, rfl⟩
  | succ m ih =>
    rcases ih with ⟨hmem, heq⟩
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
    refine ⟨?_, ?_⟩
    · rw [Equiv.Perm.mem_support] at hmem ⊢
      intro hfix
      exact hmem (τ.injective hfix)
    · rw [hagree _ hmem, heq]

lemma cycle_support_subset_of_invariant {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    {a : Finset (Fin n)} (ha : a.image σ = a) (hτ : τ ∈ σ.cycleFactorsFinset)
    {x : Fin n} (hxτ : x ∈ τ.support) (hxa : x ∈ a) : τ.support ⊆ a := by
  have hcyc : τ.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ).1
  intro y hy
  have hsc : τ.SameCycle x y :=
    hcyc.sameCycle (Equiv.Perm.mem_support.mp hxτ) (Equiv.Perm.mem_support.mp hy)
  rcases hsc.exists_pow_eq with ⟨m, _, _, rfl⟩
  rw [(cycle_pow_mem_support_and_eq hτ hxτ m).2]
  exact pow_mem_of_image_eq ha hxa m

lemma cycleFactors_pairwise_disjoint_support {n : ℕ} (σ : Equiv.Perm (Fin n))
    {S : Finset (Equiv.Perm (Fin n))} (hS : S ⊆ σ.cycleFactorsFinset) :
    (S : Set (Equiv.Perm (Fin n))).PairwiseDisjoint Equiv.Perm.support := by
  intro τ₁ h₁ τ₂ h₂ hne
  have hd : Equiv.Perm.Disjoint τ₁ τ₂ :=
    σ.cycleFactorsFinset_pairwise_disjoint (hS h₁) (hS h₂) hne
  exact Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
    rcases hd x with h | h
    · exact Equiv.Perm.mem_support.mp hx₁ h
    · exact Equiv.Perm.mem_support.mp hx₂ h

lemma filter_ge_two_fullCycleType {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (fullCycleType σ).parts.filter (2 ≤ ·) = σ.cycleType := by
  simp only [fullCycleType, Multiset.filter_add]
  have h1 : σ.cycleType.filter (2 ≤ ·) = σ.cycleType :=
    Multiset.filter_eq_self.mpr fun a ha => Equiv.Perm.two_le_of_mem_cycleType ha
  have h2 : (Multiset.replicate (n - σ.cycleType.sum) 1).filter (2 ≤ ·) = 0 :=
    Multiset.filter_eq_nil.mpr fun a ha => by
      rcases Multiset.mem_replicate.mp ha with ⟨_, rfl⟩
      omega
  rw [h1, h2, add_zero]

lemma filter_not_ge_two_fullCycleType {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (fullCycleType σ).parts.filter (fun x => ¬ 2 ≤ x) =
      Multiset.replicate (n - σ.cycleType.sum) 1 := by
  simp only [fullCycleType, Multiset.filter_add]
  have h1 : σ.cycleType.filter (fun x => ¬ 2 ≤ x) = 0 :=
    Multiset.filter_eq_nil.mpr fun a ha => not_not.mpr (Equiv.Perm.two_le_of_mem_cycleType ha)
  have h2 : (Multiset.replicate (n - σ.cycleType.sum) 1).filter (fun x => ¬ 2 ≤ x) =
      Multiset.replicate (n - σ.cycleType.sum) 1 :=
    Multiset.filter_eq_self.mpr fun a ha => by
      rcases Multiset.mem_replicate.mp ha with ⟨_, rfl⟩
      omega
  rw [h1, h2, zero_add]

lemma exists_invariant_card_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    (∃ a : Finset (Fin n), a.image σ = a ∧ a.card = k) ↔
    (∃ c : Multiset ℕ, c ≤ (fullCycleType σ).parts ∧ c.sum = k) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    let S : Finset (Equiv.Perm (Fin n)) := σ.cycleFactorsFinset.filter (fun τ => τ.support ⊆ a)
    let T : Finset (Fin n) := a \ σ.support
    have hS : S ⊆ σ.cycleFactorsFinset := Finset.filter_subset _ _
    have ha_eq : a = S.biUnion Equiv.Perm.support ∪ T := by
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_sdiff, S, T]
      constructor
      · intro hxa
        by_cases hxs : x ∈ σ.support
        · left
          rcases Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hxs with
            ⟨τ, hτ, hxτ⟩
          exact ⟨τ, ⟨hτ, cycle_support_subset_of_invariant ha hτ hxτ hxa⟩, hxτ⟩
        · right
          exact ⟨hxa, hxs⟩
      · rintro (⟨τ, ⟨_, hsub⟩, hxτ⟩ | ⟨hxa, _⟩)
        · exact hsub hxτ
        · exact hxa
    have hdisj : Disjoint (S.biUnion Equiv.Perm.support) T := by
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
      rcases Finset.mem_biUnion.mp hx₁ with ⟨τ, hτ, hxτ⟩
      have hxs : x ∈ σ.support := Equiv.Perm.mem_cycleFactorsFinset_support_le (hS hτ) hxτ
      exact (Finset.mem_sdiff.mp hx₂).2 hxs
    have hcard : a.card = (∑ τ ∈ S, τ.support.card) + T.card := by
      rw [ha_eq, Finset.card_union_of_disjoint hdisj,
        Finset.card_biUnion (cycleFactors_pairwise_disjoint_support σ hS)]
    refine ⟨S.val.map (Finset.card ∘ Equiv.Perm.support) + Multiset.replicate T.card 1, ?_, ?_⟩
    · refine add_le_add ?_ ?_
      · rw [Equiv.Perm.cycleType_def]
        exact Multiset.map_le_map (Finset.val_le_iff.mpr hS)
      · have hTle : T.card ≤ n - σ.cycleType.sum := by
          have hTsub : T ⊆ Finset.univ \ σ.support :=
            Finset.sdiff_subset_sdiff (Finset.subset_univ a) subset_rfl
          have hcard_univ : (Finset.univ \ σ.support : Finset (Fin n)).card = n - σ.cycleType.sum := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
              Equiv.Perm.sum_cycleType]
          exact (Finset.card_le_card hTsub).trans_eq hcard_univ
        exact Multiset.le_iff_count.mpr fun x => by
          by_cases hx : x = 1
          · subst hx
            simpa using hTle
          · simp [Multiset.count_replicate, Ne.symm hx]
    · rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, hcard]
      congr 1
  · rintro ⟨c, hc, rfl⟩
    let c₂ : Multiset ℕ := c.filter (2 ≤ ·)
    let c₁ : Multiset ℕ := c.filter (fun x => ¬ 2 ≤ x)
    have hc_split : c₂ + c₁ = c := Multiset.filter_add_not (2 ≤ ·) c
    have hc₂ : c₂ ≤ σ.cycleType := by
      simpa [filter_ge_two_fullCycleType] using Multiset.filter_le_filter (2 ≤ ·) hc
    have hc₁ : c₁ ≤ Multiset.replicate (n - σ.cycleType.sum) 1 := by
      rw [← filter_not_ge_two_fullCycleType]
      exact Multiset.filter_le_filter (fun x => ¬ 2 ≤ x) hc
    rw [Equiv.Perm.cycleType_def] at hc₂
    rcases exists_submultiset_map_eq (Finset.card ∘ Equiv.Perm.support) hc₂ with ⟨t, ht, hmap⟩
    let S : Finset (Equiv.Perm (Fin n)) := ⟨t, Multiset.nodup_of_le ht σ.cycleFactorsFinset.nodup⟩
    have hS : S ⊆ σ.cycleFactorsFinset := Finset.val_le_iff.mp ht
    have hc₁_eq_one : ∀ x ∈ c₁, x = 1 := fun x hx =>
      (Multiset.mem_replicate.mp (Multiset.mem_of_le hc₁ hx)).2
    have hc₁_sum : c₁.sum = c₁.card := by
      have : c₁ = Multiset.replicate c₁.card 1 :=
        Multiset.eq_replicate.mpr ⟨rfl, hc₁_eq_one⟩
      conv_lhs => rw [this]
      simp
    have hc₁_card : c₁.card ≤ (Finset.univ \ σ.support : Finset (Fin n)).card := by
      have h1 : c₁.card ≤ (Multiset.replicate (n - σ.cycleType.sum) 1).card :=
        Multiset.card_le_card hc₁
      rw [Multiset.card_replicate] at h1
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        ← Equiv.Perm.sum_cycleType]
      exact h1
    rcases Finset.exists_subset_card_eq hc₁_card with ⟨T, hTsub, hTcard⟩
    let a : Finset (Fin n) := S.biUnion Equiv.Perm.support ∪ T
    have hdisj : Disjoint (S.biUnion Equiv.Perm.support) T := by
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
      rcases Finset.mem_biUnion.mp hx₁ with ⟨τ, hτ, hxτ⟩
      have hxs : x ∈ σ.support := Equiv.Perm.mem_cycleFactorsFinset_support_le (hS hτ) hxτ
      exact (Finset.mem_sdiff.mp (hTsub hx₂)).2 hxs
    refine ⟨a, ?_, ?_⟩
    · apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hxa, rfl⟩
        simp only [Finset.mem_union, Finset.mem_biUnion, a] at hxa ⊢
        rcases hxa with ⟨τ, hτ, hxτ⟩ | hxT
        · left
          refine ⟨τ, hτ, ?_⟩
          have hagree : τ x = σ x := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (hS hτ)).2 x hxτ
          rw [← hagree, Equiv.Perm.mem_support]
          intro hfix
          exact Equiv.Perm.mem_support.mp hxτ (τ.injective hfix)
        · right
          have hfix : σ x = x :=
            Equiv.Perm.notMem_support.mp (Finset.mem_sdiff.mp (hTsub hxT)).2
          rwa [hfix]
      · rw [Finset.card_image_of_injective a σ.injective]
    · rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_biUnion (cycleFactors_pairwise_disjoint_support σ hS), hTcard, ← hc₁_sum]
      have hSsum : (∑ τ ∈ S, τ.support.card) = c₂.sum := by
        change (S.val.map (Finset.card ∘ Equiv.Perm.support)).sum = c₂.sum
        rw [show S.val = t from rfl, hmap]
      rw [hSsum, ← Multiset.sum_add, hc_split]

lemma shareFixedSize_iff_shareSubsum {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    OMA.S_mo_136499.ShareFixedSize σ τ ↔
    OMA.S_mo_136499.ShareSubsum (fullCycleType σ) (fullCycleType τ) := by
  constructor
  · rintro ⟨a, b, ha, hb, hpos, hlt, heq⟩
    rcases (exists_invariant_card_iff σ a.card).mp ⟨a, ha, rfl⟩ with ⟨c, hc, hcsum⟩
    rcases (exists_invariant_card_iff τ a.card).mp ⟨b, hb, heq.symm⟩ with ⟨d, hd, hdsum⟩
    exact ⟨c, d, hc, hd, hcsum.symm ▸ hpos, hcsum.symm ▸ hlt, hcsum.trans hdsum.symm⟩
  · rintro ⟨c, d, hc, hd, hpos, hlt, heq⟩
    rcases (exists_invariant_card_iff σ c.sum).mpr ⟨c, hc, rfl⟩ with ⟨a, ha, hacard⟩
    rcases (exists_invariant_card_iff τ c.sum).mpr ⟨d, hd, heq.symm⟩ with ⟨b, hb, hbcard⟩
    exact ⟨a, b, ha, hb, hacard.symm ▸ hpos, hacard.symm ▸ hlt, hacard.trans hbcard.symm⟩

lemma partition_parts_eq_filter_add_replicate {n : ℕ} (p : Nat.Partition n) :
    p.parts = p.parts.filter (2 ≤ ·) +
      Multiset.replicate (n - (p.parts.filter (2 ≤ ·)).sum) 1 := by
  let m := p.parts.filter (2 ≤ ·)
  let r := p.parts.filter (fun x => ¬ 2 ≤ x)
  have hsplit : p.parts = m + r := (Multiset.filter_add_not (2 ≤ ·) p.parts).symm
  have hr_one : ∀ x ∈ r, x = 1 := by
    intro x hx
    rcases Multiset.mem_filter.mp hx with ⟨hxp, hnot⟩
    have hpos : 0 < x := p.parts_pos hxp
    omega
  have hr_rep : r = Multiset.replicate r.card 1 := Multiset.eq_replicate.mpr ⟨rfl, hr_one⟩
  have hr_card : r.card = n - m.sum := by
    have hsum : n = m.sum + r.card := by
      have := p.parts_sum
      rw [hsplit, Multiset.sum_add, hr_rep, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
      exact this.symm
    omega
  exact hsplit.trans (by rw [hr_rep, hr_card])

lemma fullCycleType_eq_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Nat.Partition n) :
    fullCycleType σ = p ↔ σ.cycleType = p.parts.filter (2 ≤ ·) := by
  constructor
  · rintro rfl
    exact (filter_ge_two_fullCycleType σ).symm
  · intro h
    apply Nat.Partition.ext
    dsimp only [fullCycleType]
    rw [h]
    exact (partition_parts_eq_filter_add_replicate p).symm

lemma multiset_prod_eq_prod_pow_count (m : Multiset ℕ) :
    ∏ k ∈ m.toFinset, k ^ m.count k = m.prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, ← ih]
    by_cases ha : a ∈ s
    · have hto : (a ::ₘ s).toFinset = s.toFinset := by
        ext k
        simp only [Multiset.mem_toFinset, Multiset.mem_cons]
        exact ⟨fun h => h.elim (fun h => h ▸ ha) id, Or.inr⟩
      rw [hto]
      have ha' : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
      rw [← Finset.mul_prod_erase s.toFinset _ ha', ← Finset.mul_prod_erase s.toFinset _ ha']
      rw [Multiset.count_cons_self, pow_succ', mul_assoc]
      congr 1
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ a := (Finset.mem_erase.mp hk).1
      rw [Multiset.count_cons_of_ne hne]
    · have ha' : a ∉ s.toFinset := by simpa using ha
      have hto : (a ::ₘ s).toFinset = insert a s.toFinset := by
        ext k
        simp [Multiset.mem_toFinset]
      rw [hto, Finset.prod_insert ha', Multiset.count_cons_self,
        Multiset.count_eq_zero_of_notMem ha, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ a := fun h => ha' (h ▸ hk)
      rw [Multiset.count_cons_of_ne hne]

lemma cycleTypeWeight_denom_eq {n : ℕ} (p : Nat.Partition n) :
    let m := p.parts.filter (2 ≤ ·)
    (∏ k ∈ p.parts.toFinset, k ^ p.parts.count k * (p.parts.count k).factorial) =
      (n - m.sum).factorial * m.prod * (∏ k ∈ m.toFinset, (m.count k).factorial) := by
  intro m
  have hp : p.parts = m + Multiset.replicate (n - m.sum) 1 :=
    partition_parts_eq_filter_add_replicate p
  have h1_not_m : 1 ∉ m := fun h => by
    have := (Multiset.mem_filter.mp h).2
    omega
  have hcount1 : p.parts.count 1 = n - m.sum := by
    rw [hp, Multiset.count_add, Multiset.count_eq_zero_of_notMem h1_not_m,
      Multiset.count_replicate_self, zero_add]
  have hcount_ne1 : ∀ k, k ≠ 1 → p.parts.count k = m.count k := by
    intro k hk
    rw [hp, Multiset.count_add, Multiset.count_replicate, if_neg hk.symm, add_zero]
  have herase : p.parts.toFinset.erase 1 = m.toFinset := by
    ext k
    simp only [Finset.mem_erase, Multiset.mem_toFinset, Multiset.mem_filter, m]
    constructor
    · rintro ⟨hk1, hkp⟩
      have hpos : 0 < k := p.parts_pos hkp
      exact ⟨hkp, by omega⟩
    · rintro ⟨hkp, hk2⟩
      exact ⟨by omega, hkp⟩
  have hsplit : (∏ k ∈ p.parts.toFinset, k ^ p.parts.count k * (p.parts.count k).factorial) =
      (n - m.sum).factorial *
        ∏ k ∈ m.toFinset, (k ^ m.count k * (m.count k).factorial) := by
    have hrest : ∏ k ∈ p.parts.toFinset.erase 1, (k ^ p.parts.count k * (p.parts.count k).factorial) =
        ∏ k ∈ m.toFinset, (k ^ m.count k * (m.count k).factorial) := by
      rw [← herase]
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [hcount_ne1 k (Finset.mem_erase.mp hk).1]
    by_cases h1 : 1 ∈ p.parts.toFinset
    · rw [← Finset.mul_prod_erase p.parts.toFinset _ h1, hcount1, one_pow, one_mul, hrest]
    · have hzero : n - m.sum = 0 := by
        rw [← hcount1]
        exact Multiset.count_eq_zero_of_notMem (by simpa using h1)
      have heq_set : p.parts.toFinset = p.parts.toFinset.erase 1 :=
        (Finset.erase_eq_of_notMem h1).symm
      rw [hzero, Nat.factorial_zero, one_mul, heq_set, hrest]
  rw [hsplit, Finset.prod_mul_distrib, multiset_prod_eq_prod_pow_count, mul_assoc]

lemma card_fullCycleType_div_factorial {n : ℕ} (p : Nat.Partition n) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => fullCycleType σ = p)).card : ℚ) /
      (n.factorial : ℚ) = OMA.S_mo_136499.cycleTypeWeight p := by
  let m := p.parts.filter (2 ≤ ·)
  have hfilter : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => fullCycleType σ = p) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = m) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fullCycleType_eq_iff σ p
  have hm_cond : m.sum ≤ Fintype.card (Fin n) ∧ ∀ a ∈ m, 2 ≤ a := by
    refine ⟨?_, fun a ha => (Multiset.mem_filter.mp ha).2⟩
    rw [Fintype.card_fin, ← p.parts_sum]
    rcases Multiset.le_iff_exists_add.mp (Multiset.filter_le (2 ≤ ·) p.parts) with ⟨k, hk⟩
    rw [hk, Multiset.sum_add]
    exact Nat.le_add_right _ _
  have hmul_nat : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = m)).card *
      ((n - m.sum).factorial * m.prod * (∏ k ∈ m.toFinset, (m.count k).factorial)) =
      n.factorial := by
    have h := Equiv.Perm.card_of_cycleType_mul_eq (Fin n) m
    rw [if_pos hm_cond, Fintype.card_fin] at h
    exact h
  let z : ℕ := ∏ k ∈ p.parts.toFinset, k ^ p.parts.count k * (p.parts.count k).factorial
  have hz_eq : z = (n - m.sum).factorial * m.prod * (∏ k ∈ m.toFinset, (m.count k).factorial) :=
    cycleTypeWeight_denom_eq p
  have hz_pos : 0 < z := by
    refine Finset.prod_pos fun k hk => ?_
    have hk_pos : 0 < k := p.parts_pos (Multiset.mem_toFinset.mp hk)
    exact mul_pos (pow_pos hk_pos _) (Nat.factorial_pos _)
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hz_ne : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hz_pos)
  have hmul_q : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => fullCycleType σ = p)).card : ℚ) *
      (z : ℚ) = (n.factorial : ℚ) := by
    rw [hfilter, hz_eq]
    exact_mod_cast hmul_nat
  unfold OMA.S_mo_136499.cycleTypeWeight
  dsimp only
  change ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => fullCycleType σ = p)).card : ℚ) /
    (n.factorial : ℚ) = 1 / (z : ℚ)
  rw [div_eq_div_iff hfac_ne hz_ne, one_mul]
  exact hmul_q

end OMA.S_mo_136499.Sol

theorem OMA.solution : type_of% @OMA.S_mo_136499.main := by
  intro n _
  classical
  open OMA.S_mo_136499 OMA.S_mo_136499.Sol in
  have hcard_eq : (Nat.card { pair : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
      ¬ ShareFixedSize pair.1 pair.2 } : ℚ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        if ShareSubsum (fullCycleType σ) (fullCycleType τ) then (0 : ℚ) else 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [shareFixedSize_iff_shareSubsum σ τ]
    split_ifs <;> simp
  have hfiber : (∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        if ShareSubsum (fullCycleType σ) (fullCycleType τ) then (0 : ℚ) else 1) =
      ∑ p : Nat.Partition n, ∑ q : Nat.Partition n,
        if ShareSubsum p q then (0 : ℚ) else
          ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => fullCycleType σ = p)).card : ℚ) *
            ((Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => fullCycleType τ = q)).card : ℚ) := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin n))) fullCycleType]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hinner : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => fullCycleType σ = p),
        (∑ τ : Equiv.Perm (Fin n),
          if ShareSubsum (fullCycleType σ) (fullCycleType τ) then (0 : ℚ) else 1) =
        ∑ q : Nat.Partition n,
          if ShareSubsum p q then (0 : ℚ) else
            ((Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => fullCycleType τ = q)).card : ℚ) := by
      intro σ hσ
      have hσp : fullCycleType σ = p := (Finset.mem_filter.mp hσ).2
      rw [hσp, ← Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin n))) fullCycleType]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hconst : ∀ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => fullCycleType τ = q),
          (if ShareSubsum p (fullCycleType τ) then (0 : ℚ) else 1) =
            (if ShareSubsum p q then (0 : ℚ) else 1) := by
        intro τ hτ
        rw [(Finset.mem_filter.mp hτ).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  rw [hcard_eq, hfiber, OMA.S_mo_136499.partitionProbability]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with h
  · simp
  · rw [sq, mul_div_mul_comm, card_fullCycleType_div_factorial p,
      card_fullCycleType_div_factorial q]
