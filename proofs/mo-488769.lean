import OMAStatements.S_mo_488769

open CategoryTheory CategoryTheory.Limits OMA.S_mo_488769

namespace OMA.P_mo_488769

universe u v

private lemma hom_ext {A B : Loop.{u}} {f g : Hom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk f1 f2 f3 =>
    cases g with
    | mk g1 g2 g3 =>
      have hf : f1 = g1 := funext h
      subst hf
      rfl

section Limits

variable {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u})

private def limCarrier : Type u :=
  { x : ∀ j : J, (F.obj j).carrier // ∀ ⦃i j : J⦄ (f : i ⟶ j), (F.map f).toFun (x i) = x j }

private def limLoop : Loop.{u} where
  carrier := limCarrier F
  unit := ⟨fun j => (F.obj j).unit, fun _ _ f => (F.map f).map_unit⟩
  op o x y := ⟨fun j => (F.obj j).op o (x.1 j) (y.1 j), fun _ _ f => by
    rw [(F.map f).map_op, x.2 f, y.2 f]⟩
  one_mul x := Subtype.ext (funext fun j => (F.obj j).one_mul (x.1 j))
  mul_one x := Subtype.ext (funext fun j => (F.obj j).mul_one (x.1 j))
  mul_ldiv x y := Subtype.ext (funext fun j => (F.obj j).mul_ldiv (x.1 j) (y.1 j))
  ldiv_mul x y := Subtype.ext (funext fun j => (F.obj j).ldiv_mul (x.1 j) (y.1 j))
  rdiv_mul x y := Subtype.ext (funext fun j => (F.obj j).rdiv_mul (x.1 j) (y.1 j))
  mul_rdiv x y := Subtype.ext (funext fun j => (F.obj j).mul_rdiv (x.1 j) (y.1 j))

def limCone : Cone F where
  pt := limLoop F
  π :=
    { app := fun j => ⟨fun x => x.1 j, rfl, fun _ _ _ => rfl⟩
      naturality := fun _ _ f => hom_ext fun x => (x.2 f).symm }

def limIsLimit : IsLimit (limCone F) where
  lift s :=
    { toFun := fun a =>
        ⟨fun j => (s.π.app j).toFun a, fun _ _ f => congrFun (congrArg Hom.toFun (s.w f)) a⟩
      map_unit := Subtype.ext (funext fun j => (s.π.app j).map_unit)
      map_op := fun o x y => Subtype.ext (funext fun j => (s.π.app j).map_op o x y) }
  fac _ _ := hom_ext fun _ => rfl
  uniq _ _ hm := hom_ext fun a => Subtype.ext (funext fun j =>
    congrFun (congrArg Hom.toFun (hm j)) a)

end Limits

section Colimits

variable {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u})

private inductive Term : Type u where
  | gen (j : J) (x : (F.obj j).carrier)
  | unit
  | op (o : Op) (x y : Term)

private inductive Rel : Term F → Term F → Prop where
  | op_left (o : Op) {x₁ x₂ : Term F} (y : Term F) : Rel x₁ x₂ → Rel (.op o x₁ y) (.op o x₂ y)
  | op_right (o : Op) (x : Term F) {y₁ y₂ : Term F} : Rel y₁ y₂ → Rel (.op o x y₁) (.op o x y₂)
  | one_mul (x : Term F) : Rel (.op .mul .unit x) x
  | mul_one (x : Term F) : Rel (.op .mul x .unit) x
  | mul_ldiv (x y : Term F) : Rel (.op .mul x (.op .ldiv x y)) y
  | ldiv_mul (x y : Term F) : Rel (.op .ldiv x (.op .mul x y)) y
  | rdiv_mul (x y : Term F) : Rel (.op .mul (.op .rdiv x y) y) x
  | mul_rdiv (x y : Term F) : Rel (.op .rdiv (.op .mul x y) y) x
  | gen_unit (j : J) : Rel (.gen j (F.obj j).unit) .unit
  | gen_op (j : J) (o : Op) (x y : (F.obj j).carrier) :
      Rel (.gen j ((F.obj j).op o x y)) (.op o (.gen j x) (.gen j y))
  | map_gen {i j : J} (f : i ⟶ j) (x : (F.obj i).carrier) :
      Rel (.gen j ((F.map f).toFun x)) (.gen i x)

private def colimLoop : Loop.{u} where
  carrier := Quot (Rel F)
  unit := Quot.mk _ .unit
  op o := Quot.lift₂ (fun x y => Quot.mk (Rel F) (.op o x y))
    (fun x _ _ h => Quot.sound (.op_right o x h))
    (fun _ _ y h => Quot.sound (.op_left o y h))
  one_mul := Quot.ind fun x => Quot.sound (.one_mul x)
  mul_one := Quot.ind fun x => Quot.sound (.mul_one x)
  mul_ldiv := Quot.ind fun x => Quot.ind fun y => Quot.sound (.mul_ldiv x y)
  ldiv_mul := Quot.ind fun x => Quot.ind fun y => Quot.sound (.ldiv_mul x y)
  rdiv_mul := Quot.ind fun x => Quot.ind fun y => Quot.sound (.rdiv_mul x y)
  mul_rdiv := Quot.ind fun x => Quot.ind fun y => Quot.sound (.mul_rdiv x y)

def colimCocone : Cocone F where
  pt := colimLoop F
  ι :=
    { app := fun j =>
        ⟨fun x => Quot.mk (Rel F) (.gen j x),
         Quot.sound (.gen_unit j),
         fun o x y => Quot.sound (.gen_op j o x y)⟩
      naturality := fun _ _ f => hom_ext fun x => Quot.sound (.map_gen f x) }

private def eval (s : Cocone F) : Term F → s.pt.carrier
  | .gen j x => (s.ι.app j).toFun x
  | .unit => s.pt.unit
  | .op o x y => s.pt.op o (eval s x) (eval s y)

private lemma eval_rel (s : Cocone F) {a b : Term F} (h : Rel F a b) :
    eval F s a = eval F s b := by
  induction h with
  | op_left o y _ ih => exact congrArg (fun t => s.pt.op o t (eval F s y)) ih
  | op_right o x _ ih => exact congrArg (fun t => s.pt.op o (eval F s x) t) ih
  | one_mul x => exact s.pt.one_mul (eval F s x)
  | mul_one x => exact s.pt.mul_one (eval F s x)
  | mul_ldiv x y => exact s.pt.mul_ldiv (eval F s x) (eval F s y)
  | ldiv_mul x y => exact s.pt.ldiv_mul (eval F s x) (eval F s y)
  | rdiv_mul x y => exact s.pt.rdiv_mul (eval F s x) (eval F s y)
  | mul_rdiv x y => exact s.pt.mul_rdiv (eval F s x) (eval F s y)
  | gen_unit j => exact (s.ι.app j).map_unit
  | gen_op j o x y => exact (s.ι.app j).map_op o x y
  | map_gen f x => exact congrFun (congrArg Hom.toFun (s.w f)) x

def colimIsColimit : IsColimit (colimCocone F) where
  desc s :=
    { toFun := Quot.lift (eval F s) (fun _ _ h => eval_rel F s h)
      map_unit := rfl
      map_op := fun _ => Quot.ind fun _ => Quot.ind fun _ => rfl }
  fac _ _ := hom_ext fun _ => rfl
  uniq s m hm := hom_ext (Quot.ind fun t => by
    induction t with
    | gen j x => exact congrFun (congrArg Hom.toFun (hm j)) x
    | unit => exact m.map_unit
    | op o x y ihx ihy =>
      have h1 := m.map_op o (Quot.mk (Rel F) x : (colimCocone F).pt.carrier)
        (Quot.mk (Rel F) y : (colimCocone F).pt.carrier)
      have h2 : s.pt.op o (m.toFun (Quot.mk (Rel F) x)) (m.toFun (Quot.mk (Rel F) y)) =
          s.pt.op o (eval F s x) (eval F s y) := by
        rw [ihx, ihy]
      exact h1.trans h2)

end Colimits

end OMA.P_mo_488769

theorem OMA.solution : type_of% @OMA.S_mo_488769.main := by
  refine ⟨⟨fun _ _ => ⟨fun F => ⟨⟨⟨OMA.P_mo_488769.limCone F, OMA.P_mo_488769.limIsLimit F⟩⟩⟩⟩⟩,
          ⟨fun _ _ => ⟨fun F => ⟨⟨⟨OMA.P_mo_488769.colimCocone F, OMA.P_mo_488769.colimIsColimit F⟩⟩⟩⟩⟩⟩
