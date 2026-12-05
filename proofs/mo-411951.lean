import OMAStatements.S_mo_411951
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.EuclideanDomain.Int

namespace OMA.Disproof_mo_411951

/-- The subring `ℤ + X · ℚ[X]` of `ℚ[X]`: polynomials over `ℚ` with integer constant term. -/
noncomputable def Asub : Subring (Polynomial ℚ) :=
  (Int.castRingHom ℚ).range.comap Polynomial.constantCoeff

abbrev A : Type := Asub

/-- Evaluation at `0` as a ring homomorphism `A →+* ℤ`. -/
noncomputable def eval0Fun (a : A) : ℤ :=
  a.2.choose

lemma eval0Fun_cast (a : A) : (eval0Fun a : ℚ) = a.1.coeff 0 :=
  a.2.choose_spec

noncomputable def eval0 : A →+* ℤ where
  toFun := eval0Fun
  map_one' := by
    apply Int.cast_injective (α := ℚ)
    rw [eval0Fun_cast]
    simp
  map_mul' x y := by
    apply Int.cast_injective (α := ℚ)
    rw [eval0Fun_cast, Int.cast_mul, eval0Fun_cast, eval0Fun_cast]
    exact Polynomial.constantCoeff.map_mul x.1 y.1
  map_zero' := by
    apply Int.cast_injective (α := ℚ)
    rw [eval0Fun_cast]
    simp
  map_add' x y := by
    apply Int.cast_injective (α := ℚ)
    rw [eval0Fun_cast, Int.cast_add, eval0Fun_cast, eval0Fun_cast]
    exact Polynomial.constantCoeff.map_add x.1 y.1

lemma eval0_cast (a : A) : (eval0 a : ℚ) = a.1.coeff 0 :=
  eval0Fun_cast a

lemma intCast_comp_eval0 :
    (Int.castRingHom ℚ).comp eval0 =
      Polynomial.constantCoeff.comp (algebraMap A (Polynomial ℚ)) := by
  ext a
  exact eval0_cast a

lemma isIntegrallyClosedIn_A : IsIntegrallyClosedIn A (Polynomial ℚ) := by
  refine isIntegrallyClosedIn_iff.mpr ⟨Subtype.val_injective, ?_⟩
  intro q hq
  obtain ⟨P, hP_monic, hP_eval⟩ := hq
  have h0 : Polynomial.aeval (q.coeff 0) (P.map eval0) = 0 := by
    have h1 : Polynomial.constantCoeff (Polynomial.eval₂ (algebraMap A (Polynomial ℚ)) q P) = 0 := by
      rw [hP_eval, map_zero]
    rw [Polynomial.hom_eval₂] at h1
    rw [← intCast_comp_eval0] at h1
    simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using h1
  have hint : IsIntegral ℤ (q.coeff 0) := ⟨P.map eval0, hP_monic.map eval0, h0⟩
  have hZ : IsIntegrallyClosed ℤ := UniqueFactorizationMonoid.instIsIntegrallyClosed
  obtain ⟨z, hz⟩ := (isIntegrallyClosed_iff ℚ).mp hZ hint
  exact ⟨⟨q, z, hz⟩, rfl⟩

instance instIsIntegrallyClosedA : IsIntegrallyClosed A :=
  have : FaithfulSMul A (Polynomial ℚ) :=
    (faithfulSMul_iff_algebraMap_injective A (Polynomial ℚ)).mpr Subtype.val_injective
  have : IsIntegrallyClosedIn A (Polynomial ℚ) := isIntegrallyClosedIn_A
  IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn A (Polynomial ℚ)

lemma eval0_two : eval0 (2 : A) = 2 :=
  map_ofNat eval0 2

lemma span_two_ne_top : Ideal.span {(2 : A)} ≠ ⊤ := by
  intro h
  have h1 : (1 : A) ∈ Ideal.span {(2 : A)} := h.symm ▸ Submodule.mem_top
  rw [Ideal.mem_span_singleton] at h1
  obtain ⟨u, hu⟩ := h1
  have h2 := congrArg eval0 hu
  rw [map_one, map_mul, eval0_two] at h2
  omega

lemma two_le_height_span_two : 2 ≤ (Ideal.span {(2 : A)}).height := by
  let P₁ : Ideal A := RingHom.ker eval0
  have : P₁.IsPrime := RingHom.ker_isPrime eval0
  have hbot_lt : (⊥ : Ideal A) < P₁ := by
    refine bot_le.lt_of_ne ?_
    intro heq
    let xA : A := ⟨Polynomial.X, 0, by simp⟩
    have hxP : xA ∈ P₁ := by
      change eval0 xA = 0
      apply Int.cast_injective (α := ℚ)
      rw [eval0_cast]
      simp [xA]
    rw [← heq, Ideal.mem_bot] at hxP
    have hX : (Polynomial.X : Polynomial ℚ) = 0 := congrArg Subtype.val hxP
    exact Polynomial.X_ne_zero hX
  rw [Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun Q hQ => ?_
  have : Q.IsPrime := hQ.1.1
  have h2Q : (2 : A) ∈ Q := hQ.1.2 (Ideal.subset_span rfl)
  have hP₁Q : P₁ ≤ Q := by
    intro a ha
    have ha0 : a.1.coeff 0 = 0 := by
      rw [← eval0_cast a, RingHom.mem_ker.mp ha]
      simp
    let b : A := ⟨Polynomial.C (1 / 2 : ℚ) * a.1, 0, by simp [ha0]⟩
    have hab : (2 : A) * b = a := by
      apply Subtype.ext
      change (2 : Polynomial ℚ) * (Polynomial.C (1 / 2 : ℚ) * a.1) = a.1
      rw [← mul_assoc, ← map_ofNat Polynomial.C 2, ← Polynomial.C_mul]
      norm_num
    rw [← hab]
    exact Q.mul_mem_right b h2Q
  have hP₁_lt : P₁ < Q := by
    refine hP₁Q.lt_of_ne ?_
    intro heq
    have h2P : (2 : A) ∈ P₁ := heq ▸ h2Q
    have h20 : eval0 (2 : A) = 0 := RingHom.mem_ker.mp h2P
    rw [eval0_two] at h20
    omega
  have h1 : (⊥ : Ideal A).height + 1 ≤ P₁.height :=
    Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt
  have h2 : P₁.height + 1 ≤ Q.height :=
    Ideal.height_add_one_le_of_lt_of_isPrime hP₁_lt
  have h1' : (1 : ℕ∞) ≤ P₁.height := le_trans (by simp) h1
  calc
    (2 : ℕ∞) = 1 + 1 := rfl
    _ ≤ P₁.height + 1 := add_le_add h1' le_rfl
    _ ≤ Q.height := h2

end OMA.Disproof_mo_411951

open OMA.Disproof_mo_411951 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_411951.main) := by
  intro H
  let A₀ : Subalgebra ℤ A := ⊥
  let I₀ : Ideal A₀ := Ideal.span {(2 : A₀)}
  have hmapA : I₀.map A₀.val.toRingHom = Ideal.span {(2 : A)} := by
    change (Ideal.span {(2 : A₀)}).map A₀.val.toRingHom = Ideal.span {(2 : A)}
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
  obtain ⟨S, hle, hSFG, hheight⟩ :=
    H A A₀ Subalgebra.fg_bot I₀ (Submodule.fg_span_singleton _)
      (hmapA ▸ span_two_ne_top) (hmapA ▸ two_le_height_span_two)
  have hmapS : I₀.map (Subalgebra.inclusion hle).toRingHom = Ideal.span {(2 : S)} := by
    change (Ideal.span {(2 : A₀)}).map (Subalgebra.inclusion hle).toRingHom = Ideal.span {(2 : S)}
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
  rw [hmapS] at hheight
  have : IsNoetherianRing S := isNoetherianRing_of_fg hSFG
  have hnotunit : ¬ IsUnit (2 : S) := by
    intro hu
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hu
    have h2 := congrArg (eval0.comp S.val.toRingHom) hu
    rw [map_mul, map_one, map_ofNat] at h2
    omega
  have hle1 : (Ideal.span {(2 : S)}).height ≤ 1 :=
    Ideal.height_span_singleton_le_one hnotunit
  have h21 : (2 : ℕ∞) ≤ 1 := le_trans hheight hle1
  norm_num at h21
