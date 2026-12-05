import OMAStatements.S_mo_294535

-- Problem: Pullback of a constant sheaf over arbitrary sites
-- Upstream: formal-conjectures statements/mo-294535.lean:0 (declaration OMA.S_mo_294535.main)
-- Credit: @conwaypc98-netizen (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_294535.main := by
  intro C D _ _ J K F _ _ X
  have hconstJ : IsTerminal ((Functor.const Cᵒᵖ).obj (PUnit : Type _)) :=
    IsTerminal.ofUniqueHom (fun _ => { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit })
      fun _ _ => by ext; rfl
  have hconstK : IsTerminal ((Functor.const Dᵒᵖ).obj (PUnit : Type _)) :=
    IsTerminal.ofUniqueHom (fun _ => { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit })
      fun _ _ => by ext; rfl
  have htermJ : IsTerminal ((constantSheaf J (Type _)).obj PUnit) :=
    hconstJ.isTerminalObj (presheafToSheaf J (Type _)) _
  have htermK : IsTerminal ((constantSheaf K (Type _)).obj PUnit) :=
    hconstK.isTerminalObj (presheafToSheaf K (Type _)) _
  have htermFK : IsTerminal (F.obj ((constantSheaf K (Type _)).obj PUnit)) :=
    htermK.isTerminalObj F _
  let eTerm : F.obj ((constantSheaf K (Type _)).obj PUnit) ≅
      (constantSheaf J (Type _)).obj PUnit :=
    htermFK.uniqueUpToIso htermJ
  let adjF := Adjunction.ofIsLeftAdjoint F
  let eHom : F.rightAdjoint ⋙ coyoneda.obj (op ((constantSheaf K (Type _)).obj PUnit)) ≅
      coyoneda.obj (op (F.obj ((constantSheaf K (Type _)).obj PUnit))) :=
    NatIso.ofComponents (fun G => (adjF.homEquiv _ G).symm.toIso) fun f => by
      ext g
      exact adjF.homEquiv_naturality_right_symm g f
  let eR : F.rightAdjoint ⋙ Sheaf.Γ K (Type _) ≅ Sheaf.Γ J (Type _) :=
    Functor.isoWhiskerLeft F.rightAdjoint (Sheaf.ΓNatIsoCoyoneda K PUnit) ≪≫
      eHom ≪≫ coyoneda.mapIso eTerm.symm.op ≪≫ (Sheaf.ΓNatIsoCoyoneda J PUnit).symm
  let adj1 := (constantSheafΓAdj K (Type _)).comp adjF
  exact ⟨((adj1.ofNatIsoRight eR).leftAdjointUniq (constantSheafΓAdj J (Type _))).app X⟩
