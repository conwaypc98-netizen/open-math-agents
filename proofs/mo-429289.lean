import OMAStatements.S_mo_429289

open scoped Matrix
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_429289.main := by
  intro n hn p q hp
  dsimp only
  set b := AdjoinRoot.powerBasisAux' (cyclotomic.monic n ℤ)
  set P := Algebra.leftMulMatrix b p
  set Q := Algebra.leftMulMatrix b q
  have hirr : Irreducible (cyclotomic n ℤ) := cyclotomic.irreducible hn
  have : (Ideal.span ({cyclotomic n ℤ} : Set ℤ[X])).IsPrime :=
    (Ideal.span_singleton_prime hirr.ne_zero).mpr hirr.prime
  have : IsDomain (OMA.S_mo_429289.CycloInt n) :=
    Ideal.Quotient.isDomain (Ideal.span ({cyclotomic n ℤ} : Set ℤ[X]))
  have hPdet : P.det ≠ 0 := by
    intro h0
    set Pq : Matrix _ _ ℚ := P.map (Int.castRingHom ℚ)
    have hPqdet : Pq.det = 0 := by
      rw [show Pq = (Int.castRingHom ℚ).mapMatrix P from rfl, ← RingHom.map_det, h0, map_zero]
    obtain ⟨v, hv0, hPv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hPqdet
    let d : ℕ := ∏ i, (v i).den
    have hd_pos : 0 < d := Finset.prod_pos fun i _ => (v i).pos
    let w : Fin (cyclotomic n ℤ).natDegree → ℤ := fun i =>
      (v i).num * ∏ j ∈ Finset.univ.erase i, ((v j).den : ℤ)
    have hw_cast : ∀ i, (w i : ℚ) = (d : ℚ) * v i := by
      intro i
      have hd_eq : d = (v i).den * ∏ j ∈ Finset.univ.erase i, (v j).den := by
        simpa [d] using (Finset.mul_prod_erase Finset.univ (fun j => (v j).den) (Finset.mem_univ i)).symm
      rw [hd_eq]
      push_cast [w]
      have hv_mul : ((v i).den : ℚ) * v i = ((v i).num : ℚ) := by
        rw [mul_comm, Rat.mul_den_eq_num]
      calc
        ((v i).num : ℚ) * ∏ j ∈ Finset.univ.erase i, ((v j).den : ℚ)
            = (((v i).den : ℚ) * v i) * ∏ j ∈ Finset.univ.erase i, ((v j).den : ℚ) := by
              rw [hv_mul]
        _ = ((v i).den : ℚ) * (∏ j ∈ Finset.univ.erase i, ((v j).den : ℚ)) * v i := by ring
    have hw0 : w ≠ 0 := by
      intro hwz
      apply hv0
      funext i
      have hi : (d : ℚ) * v i = 0 := by
        rw [← hw_cast i, hwz]
        simp
      exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr hd_pos.ne')
    have hPw : P *ᵥ w = 0 := by
      funext i
      apply Int.cast_injective (α := ℚ)
      rw [Pi.zero_apply, Int.cast_zero]
      have hcast : ((P *ᵥ w) i : ℚ) = (Pq *ᵥ fun j => (w j : ℚ)) i := by
        simp [Pq, Matrix.mulVec, dotProduct]
      rw [hcast]
      have hvec : (fun j => (w j : ℚ)) = (d : ℚ) • v := by
        funext j
        exact hw_cast j
      rw [hvec, Matrix.mulVec_smul, hPv, smul_zero, Pi.zero_apply]
    let x : OMA.S_mo_429289.CycloInt n := b.equivFun.symm w
    have hx_repr : ⇑(b.repr x) = w := by
      funext i
      simpa [x] using congrFun (b.equivFun.apply_symm_apply w) i
    have hx0 : x ≠ 0 := by
      intro hxz
      apply hw0
      rw [← hx_repr, hxz, map_zero]
      rfl
    have hpx_repr : ⇑(b.repr (p * x)) = 0 := by
      rw [← Algebra.leftMulMatrix_mulVec_repr b p x, hx_repr]
      exact hPw
    have hpx0 : p * x = 0 := by
      apply b.repr.injective
      ext i
      rw [map_zero, Finsupp.zero_apply]
      exact congrFun hpx_repr i
    exact mul_ne_zero hp hx0 hpx0
  constructor
  · rintro ⟨u, rfl⟩
    constructor
    · intro i
      refine ⟨b.repr (u : OMA.S_mo_429289.CycloInt n) i, ?_⟩
      have hmul : P.adjugate *ᵥ ⇑(b.repr (p * (u : OMA.S_mo_429289.CycloInt n))) =
          P.det • ⇑(b.repr (u : OMA.S_mo_429289.CycloInt n)) := by
        rw [← Algebra.leftMulMatrix_mulVec_repr b p (u : OMA.S_mo_429289.CycloInt n),
          Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact congrFun hmul i
    · have hQ : Q = P * Algebra.leftMulMatrix b (u : OMA.S_mo_429289.CycloInt n) := by
        simp [Q, P, map_mul]
      have hU_inv : Algebra.leftMulMatrix b (u : OMA.S_mo_429289.CycloInt n) *
          Algebra.leftMulMatrix b ((u⁻¹ : (OMA.S_mo_429289.CycloInt n)ˣ) : OMA.S_mo_429289.CycloInt n) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have hU_unit : IsUnit (Algebra.leftMulMatrix b (u : OMA.S_mo_429289.CycloInt n)).det :=
        isUnit_iff_exists_inv.mpr
          ⟨(Algebra.leftMulMatrix b ((u⁻¹ : (OMA.S_mo_429289.CycloInt n)ˣ) : OMA.S_mo_429289.CycloInt n)).det,
            by rw [← Matrix.det_mul, hU_inv, Matrix.det_one]⟩
      have hU_abs : (Algebra.leftMulMatrix b (u : OMA.S_mo_429289.CycloInt n)).det.natAbs = 1 :=
        Int.isUnit_iff_natAbs_eq.mp hU_unit
      rw [hQ, Matrix.det_mul, Int.natAbs_mul, hU_abs, mul_one]
  · rintro ⟨hdiv, hdet⟩
    choose c hc using hdiv
    have hPc : P.adjugate *ᵥ ⇑(b.repr q) = P.det • c := by
      funext i
      exact hc i
    let u : OMA.S_mo_429289.CycloInt n := b.equivFun.symm c
    have hu_repr : ⇑(b.repr u) = c := by
      funext i
      simpa [u] using congrFun (b.equivFun.apply_symm_apply c) i
    have hsmul : P.det • ⇑(b.repr q) = P.det • ⇑(b.repr (p * u)) := by
      calc
        P.det • ⇑(b.repr q)
            = (P.det • (1 : Matrix _ _ ℤ)) *ᵥ ⇑(b.repr q) := by
              rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = (P * P.adjugate) *ᵥ ⇑(b.repr q) := by rw [Matrix.mul_adjugate]
        _ = P *ᵥ (P.adjugate *ᵥ ⇑(b.repr q)) := by rw [Matrix.mulVec_mulVec]
        _ = P *ᵥ (P.det • ⇑(b.repr u)) := by rw [hPc, hu_repr]
        _ = P.det • (P *ᵥ ⇑(b.repr u)) := by rw [Matrix.mulVec_smul]
        _ = P.det • ⇑(b.repr (p * u)) := by rw [Algebra.leftMulMatrix_mulVec_repr]
    have hq : q = p * u := by
      apply b.repr.injective
      ext i
      have hi : P.det * b.repr q i = P.det * b.repr (p * u) i := congrFun hsmul i
      exact mul_left_cancel₀ hPdet hi
    set U := Algebra.leftMulMatrix b u
    have hQ : Q = P * U := by
      simp [Q, P, U, hq, map_mul]
    have hU_abs : U.det.natAbs = 1 := by
      have hmul : P.det.natAbs * U.det.natAbs = P.det.natAbs * 1 := by
        rw [← Int.natAbs_mul, ← Matrix.det_mul, ← hQ, hdet, mul_one]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hPdet)) hmul
    have hU_unit : IsUnit U.det := Int.isUnit_iff_natAbs_eq.mpr hU_abs
    obtain ⟨d, hd⟩ := hU_unit
    let v : OMA.S_mo_429289.CycloInt n :=
      b.equivFun.symm (((d⁻¹ : ℤˣ) : ℤ) • (U.adjugate *ᵥ ⇑(b.repr 1)))
    have hv_repr : ⇑(b.repr v) = ((d⁻¹ : ℤˣ) : ℤ) • (U.adjugate *ᵥ ⇑(b.repr 1)) := by
      funext i
      change b.equivFun v i = _
      exact congrFun (b.equivFun.apply_symm_apply _) i
    have huv_repr : ⇑(b.repr (u * v)) = ⇑(b.repr 1) := by
      calc
        ⇑(b.repr (u * v))
            = U *ᵥ ⇑(b.repr v) := (Algebra.leftMulMatrix_mulVec_repr b u v).symm
        _ = U *ᵥ (((d⁻¹ : ℤˣ) : ℤ) • (U.adjugate *ᵥ ⇑(b.repr 1))) := by rw [hv_repr]
        _ = ((d⁻¹ : ℤˣ) : ℤ) • ((U * U.adjugate) *ᵥ ⇑(b.repr 1)) := by
              rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        _ = ((d⁻¹ : ℤˣ) : ℤ) • (U.det • ⇑(b.repr 1)) := by
              rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = (((d⁻¹ : ℤˣ) : ℤ) * (d : ℤ)) • ⇑(b.repr 1) := by rw [smul_smul, hd]
        _ = ⇑(b.repr 1) := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    have huv : u * v = 1 := by
      apply b.repr.injective
      ext i
      exact congrFun huv_repr i
    obtain ⟨u', hu'⟩ := isUnit_iff_exists_inv.mpr ⟨v, huv⟩
    exact ⟨u', by rw [hu', hq]⟩
