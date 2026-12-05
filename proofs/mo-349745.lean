import OMAStatements.S_mo_349745

open CategoryTheory OMA.S_mo_349745

theorem OMA.solution : type_of% @OMA.S_mo_349745.main := by
  intro V _ r
  refine ⟨?_, ?_⟩
  · refine ⟨CategoryTheory.Quotient r, inferInstance,
      Paths.of V ⋙q (CategoryTheory.Quotient.functor r).toPrefunctor, ?_, ?_⟩
    · have hlift :
          CategoryTheory.Quotient.functor r =
            Paths.lift (Paths.of V ⋙q (CategoryTheory.Quotient.functor r).toPrefunctor) :=
        Paths.lift_unique _ (CategoryTheory.Quotient.functor r) rfl
      intro x y a b hab
      rw [← hlift]
      exact CategoryTheory.Quotient.sound r hab
    · intro D _ p hp
      have hp' :
          ∀ (x y : Paths V) (f₁ f₂ : x ⟶ y), r f₁ f₂ → (Paths.lift p).map f₁ = (Paths.lift p).map f₂ :=
        hp
      refine ⟨CategoryTheory.Quotient.lift r (Paths.lift p) hp', ?_, ?_⟩
      · dsimp only
        calc
          (Paths.of V ⋙q (CategoryTheory.Quotient.functor r).toPrefunctor) ⋙q
              (CategoryTheory.Quotient.lift r (Paths.lift p) hp').toPrefunctor =
            Paths.of V ⋙q
              (CategoryTheory.Quotient.functor r ⋙
                CategoryTheory.Quotient.lift r (Paths.lift p) hp').toPrefunctor := rfl
          _ = Paths.of V ⋙q (Paths.lift p).toPrefunctor := by
            rw [CategoryTheory.Quotient.lift_spec]
          _ = p := Paths.lift_spec p
      · intro F' hF'
        have hcomp :
            Paths.of V ⋙q (CategoryTheory.Quotient.functor r ⋙ F').toPrefunctor = p := hF'
        have h1 : CategoryTheory.Quotient.functor r ⋙ F' = Paths.lift p :=
          Paths.lift_unique p (CategoryTheory.Quotient.functor r ⋙ F') hcomp
        exact CategoryTheory.Quotient.lift_unique r (Paths.lift p) hp' F' h1
  · intro C D _ _ i j hi hj
    obtain ⟨F, hF, _⟩ := hi.2 D j hj.1
    obtain ⟨G, hG, _⟩ := hj.2 C i hi.1
    refine ⟨F, G, hF, hG, ?_, ?_⟩
    · obtain ⟨H, _, hHuniq⟩ := hi.2 C i hi.1
      have hFG : i ⋙q (F ⋙ G).toPrefunctor = i := by
        calc
          i ⋙q (F ⋙ G).toPrefunctor = (i ⋙q F.toPrefunctor) ⋙q G.toPrefunctor := rfl
          _ = j ⋙q G.toPrefunctor := by rw [hF]
          _ = i := hG
      have hid : i ⋙q (𝟭 C).toPrefunctor = i := rfl
      exact (hHuniq (F ⋙ G) hFG).trans (hHuniq (𝟭 C) hid).symm
    · obtain ⟨H, _, hHuniq⟩ := hj.2 D j hj.1
      have hGF : j ⋙q (G ⋙ F).toPrefunctor = j := by
        calc
          j ⋙q (G ⋙ F).toPrefunctor = (j ⋙q G.toPrefunctor) ⋙q F.toPrefunctor := rfl
          _ = i ⋙q F.toPrefunctor := by rw [hG]
          _ = j := hF
      have hid : j ⋙q (𝟭 D).toPrefunctor = j := rfl
      exact (hHuniq (G ⋙ F) hGF).trans (hHuniq (𝟭 D) hid).symm
