import OMAStatements.S_mo_239976

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_239976.main := by
  intro n p lo hi x hx
  have hx_int : ∀ i, IsIntegral ℚ (x i) := fun i =>
    isAlgebraic_iff_isIntegral.mp ⟨p i, (hx i).1.ne_zero, (hx i).2.2.2.1⟩
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range x)
  have : FiniteDimensional ℚ K := by
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ ⟨i, rfl⟩
    exact hx_int i
  let pb : PowerBasis ℚ K := Field.powerBasisOfFiniteOfSeparable ℚ K
  let θ : ℝ := pb.gen.val
  let d : ℕ := pb.dim
  let xK : Fin n → K := fun i => ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  let C : Matrix (Fin n) (Fin d) ℚ := Matrix.of fun i j => pb.basis.repr (xK i) j
  refine ⟨θ, d, C, ?_, ?_, ?_, ?_⟩
  · exact (Algebra.IsIntegral.isIntegral pb.gen).map K.val
  · have hmin : minpoly ℚ θ = minpoly ℚ pb.gen :=
      minpoly.algHom_eq K.val Subtype.val_injective pb.gen
    rw [hmin]
    exact pb.natDegree_minpoly
  · intro i
    have hsum : ∑ j : Fin d, (C i j) • pb.basis j = xK i := pb.basis.sum_repr (xK i)
    have hval := congrArg K.val hsum
    simp only [map_sum, pb.basis_eq_pow, Rat.smul_def] at hval
    exact hval.symm
  · have hli1 : LinearIndependent ℚ x ↔ LinearIndependent ℚ xK := by
      have hcomp : (K.val.toLinearMap ∘ xK) = x := rfl
      rw [← hcomp]
      exact LinearMap.linearIndependent_iff K.val.toLinearMap
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hli2 : LinearIndependent ℚ xK ↔ LinearIndependent ℚ (fun i => C i) := by
      have hcomp : (pb.basis.equivFun.toLinearMap ∘ xK) = fun i => C i := by
        ext i j; rfl
      rw [← hcomp]
      exact (LinearMap.linearIndependent_iff pb.basis.equivFun.toLinearMap
        (LinearMap.ker_eq_bot.mpr pb.basis.equivFun.injective)).symm
    rw [hli1, hli2]
    have hmul : ∀ v : Fin n → ℚ, C.transpose.mulVecLin v = ∑ i, v i • C i := by
      intro v; ext j
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    have hker : LinearIndependent ℚ (fun i => C i) ↔ LinearMap.ker C.transpose.mulVecLin = ⊥ := by
      rw [Fintype.linearIndependent_iff, LinearMap.ker_eq_bot']
      constructor
      · intro h v hv
        ext i
        exact h v (by rw [← hmul]; exact hv) i
      · intro h v hv i
        exact congrFun (h v (by rw [hmul]; exact hv)) i
    rw [hker, ← Submodule.finrank_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker C.transpose.mulVecLin
    rw [Module.finrank_fin_fun ℚ] at hrn
    have hrank : Module.finrank ℚ (LinearMap.range C.transpose.mulVecLin) = C.rank := by
      rw [← Matrix.rank_transpose C]
      rfl
    omega
