import OMAStatements.S_mo_140631

private lemma vonNeumann_atPrime_injective {R : Type} [CommRing R]
    (hvn : ∀ a : R, ∃ b : R, a * a * b = a)
    (p : Ideal R) [p.IsPrime]
    (N : Type) [AddCommGroup N] [Module (Localization.AtPrime p) N] :
    Module.Injective (Localization.AtPrime p) N := by
  have hfield : ∀ z : Localization.AtPrime p, z = 0 ∨ ∃ w : Localization.AtPrime p, z * w = 1 := by
    intro z
    induction z using Localization.induction_on with
    | H x =>
      rcases x with ⟨r, s⟩
      by_cases hr : r ∈ p
      · left
        obtain ⟨b, hb⟩ := hvn r
        have hmem : 1 - r * b ∈ p.primeCompl := by
          intro h1
          have htop : (1 : R) ∈ p := by
            have h2 := p.add_mem h1 (p.mul_mem_right b hr)
            simpa using h2
          exact Ideal.IsPrime.ne_top ‹p.IsPrime› (Ideal.eq_top_of_isUnit_mem p htop isUnit_one)
        let u : Localization.AtPrime p := Localization.mk (1 - r * b) 1
        let uinv : Localization.AtPrime p := Localization.mk 1 ⟨1 - r * b, hmem⟩
        have hu : uinv * u = 1 := by
          rw [Localization.mk_mul]
          have h1 : (1 : R) * (1 - r * b) = (⟨1 - r * b, hmem⟩ * 1 : p.primeCompl).1 := by simp
          rw [h1]
          exact Localization.mk_self _
        have huz : u * Localization.mk r s = 0 := by
          have h01 : Localization.mk (0 : R) (1 : p.primeCompl) = 0 := Localization.mk_zero _
          calc
            u * Localization.mk r s = Localization.mk ((1 - r * b) * r) (1 * s) :=
              Localization.mk_mul _ _ _ _
            _ = Localization.mk ((0 : R) * 1) (1 * s) := by
              congr 1
              calc
                (1 - r * b) * r = r - r * r * b := by ring
                _ = r - r := by rw [hb]
                _ = 0 * 1 := by ring
            _ = Localization.mk (0 : R) (1 : p.primeCompl) * Localization.mk 1 s :=
              (Localization.mk_mul _ _ _ _).symm
            _ = 0 * Localization.mk 1 s := by rw [h01]
            _ = 0 := zero_mul _
        calc
          Localization.mk r s = 1 * Localization.mk r s := (one_mul _).symm
          _ = (uinv * u) * Localization.mk r s := by rw [hu]
          _ = uinv * (u * Localization.mk r s) := mul_assoc _ _ _
          _ = uinv * 0 := by rw [huz]
          _ = 0 := mul_zero _
      · right
        refine ⟨Localization.mk s.1 ⟨r, hr⟩, ?_⟩
        rw [Localization.mk_mul]
        have hnum : r * s.1 = (s * ⟨r, hr⟩ : p.primeCompl).1 := mul_comm r s.1
        rw [hnum]
        exact Localization.mk_self _
  apply Module.Baer.injective
  intro I g
  by_cases hI : ∃ x ∈ I, x ≠ 0
  · obtain ⟨x, hxI, hx0⟩ := hI
    obtain rfl | ⟨w, hw⟩ := hfield x
    · exact absurd rfl hx0
    · have h1 : (1 : Localization.AtPrime p) ∈ I := by
        rw [← hw, mul_comm]
        exact I.mul_mem_left w hxI
      refine ⟨LinearMap.smulRight LinearMap.id (g ⟨1, h1⟩), fun y hy => ?_⟩
      simp only [LinearMap.smulRight_apply, LinearMap.id_apply]
      rw [← map_smul]
      congr 1
      ext
      simp
  · refine ⟨0, fun y hy => ?_⟩
    have hy0 : y = 0 := by
      by_contra hne
      exact hI ⟨y, hy, hne⟩
    subst hy0
    change (0 : N) = g 0
    exact (map_zero g).symm

theorem OMA.solution : type_of% @OMA.S_mo_140631.main := by
  refine ⟨?_, ?_⟩
  · intro R _ hvn M _ _ _ p _
    exact vonNeumann_atPrime_injective hvn p _
  · intro K _ hRefl
    have hvn : ∀ a : ℕ → K, ∃ b : ℕ → K, a * a * b = a := by
      intro a
      refine ⟨fun n => (a n)⁻¹, ?_⟩
      funext n
      simp only [Pi.mul_apply]
      by_cases h : a n = 0
      · simp [h]
      · simp [mul_assoc, mul_inv_cancel₀ h]
    let I : Ideal (ℕ → K) :=
      { carrier := { f | ∃ N : ℕ, ∀ n, N ≤ n → f n = 0 }
        add_mem' := by
          rintro f g ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
          refine ⟨max N₁ N₂, fun n hn => ?_⟩
          simp [h₁ n (le_of_max_le_left hn), h₂ n (le_of_max_le_right hn)]
        zero_mem' := ⟨0, fun _ _ => rfl⟩
        smul_mem' := by
          rintro c f ⟨N, hN⟩
          refine ⟨N, fun n hn => ?_⟩
          simp [hN n hn] }
    have hInj : Module.Injective (ℕ → K) I :=
      hRefl I (fun p _ => vonNeumann_atPrime_injective hvn p _)
    obtain ⟨π, hπ⟩ := hInj.out I.subtype Subtype.val_injective LinearMap.id
    obtain ⟨N, hN⟩ := (π 1).2
    let e : ℕ → K := fun n => if n = N then 1 else 0
    have he : e ∈ I := ⟨N + 1, fun n hn => if_neg (by omega)⟩
    have hπe : π e = ⟨e, he⟩ := hπ ⟨e, he⟩
    have hsmul : π e = e • π 1 := by
      calc
        π e = π (e • (1 : ℕ → K)) := by simp
        _ = e • π 1 := map_smul π e 1
    have heq : (⟨e, he⟩ : I).1 N = (e • π 1).1 N := by
      rw [← hπe, hsmul]
    simp [e, hN N le_rfl] at heq
