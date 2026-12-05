import OMAStatements.S_mo_250398
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Defs

/-!
Disproof of mo-250398 using a 2D regular local ring R = (ℚ[X][Y])_(X, Y)
and the DVR A = F ∩ ℚ⟦t⟧ obtained from the Liouville transcendental power series
f(t) = ∑_{n=0}^∞ t^{(n+2)!}.
-/

namespace OMA.Disproof_mo_250398

open Polynomial Ideal IsLocalRing
open scoped Classical

abbrev P : Type := Polynomial (Polynomial ℚ)

noncomputable def xP : P := Polynomial.C Polynomial.X
noncomputable def yP : P := Polynomial.X

/-- Evaluation at (0, 0) : ℚ[X][Y] →+* ℚ. -/
noncomputable def ev0 : P →+* ℚ :=
  (Polynomial.evalRingHom (0 : ℚ)).comp (Polynomial.evalRingHom (0 : Polynomial ℚ))

lemma ev0_C (p : Polynomial ℚ) : ev0 (Polynomial.C p) = p.eval 0 := by
  simp [ev0]

lemma ev0_xP : ev0 xP = 0 := by
  simp [ev0, xP]

lemma ev0_yP : ev0 yP = 0 := by
  simp [ev0, yP]

lemma ev0_surjective : Function.Surjective ev0 := by
  intro q
  refine ⟨Polynomial.C (Polynomial.C q), ?_⟩
  simp [ev0]

noncomputable def m0 : Ideal P := RingHom.ker ev0

instance m0_isMaximal : m0.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective ev0 ev0_surjective

instance m0_isPrime : m0.IsPrime := m0_isMaximal.isPrime

lemma mem_m0_iff {g : P} : g ∈ m0 ↔ ev0 g = 0 := Iff.rfl

lemma m0_eq_span : m0 = Ideal.span ({xP, yP} : Set P) := by
  apply le_antisymm
  · intro g hg
    have hg0 : (g.eval 0).eval 0 = 0 := hg
    have hX_dvd_ev : Polynomial.X ∣ g.eval 0 := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      exact hg0
    obtain ⟨q, hq⟩ := hX_dvd_ev
    have hY_dvd : yP ∣ g - Polynomial.C (g.eval 0) := by
      rw [yP, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      simp
    obtain ⟨h, hh⟩ := hY_dvd
    have hg_eq : g = xP * Polynomial.C q + yP * h := by
      have h1 : Polynomial.C (g.eval 0) = xP * Polynomial.C q := by
        rw [hq, map_mul, xP]
      rw [← h1]
      linear_combination hh
    rw [hg_eq]
    refine Ideal.add_mem _ ?_ ?_
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · rw [Ideal.span_le]
    intro g hg
    rcases hg with rfl | rfl
    · exact ev0_xP
    · exact ev0_yP

/-- Wrap Localization.AtPrime m0 as an opaque def so its CommRing instance is unique. -/
def R : Type := Localization.AtPrime m0

noncomputable instance : CommRing R :=
  inferInstanceAs (CommRing (Localization.AtPrime m0))

instance : IsDomain R :=
  inferInstanceAs (IsDomain (Localization.AtPrime m0))

instance : IsLocalRing R :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime m0))

instance : IsNoetherianRing R :=
  inferInstanceAs (IsNoetherianRing (Localization.AtPrime m0))

noncomputable instance : Algebra P R :=
  inferInstanceAs (Algebra P (Localization.AtPrime m0))

instance : IsLocalization.AtPrime R m0 :=
  inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime m0) m0)

noncomputable instance : IsRegularLocalRing R :=
  IsRegularRing.isRegularLocalRing_localization m0

/-- Prime ideal (Y) in P. -/
noncomputable def pY : Ideal P := RingHom.ker (Polynomial.evalRingHom (0 : Polynomial ℚ))

instance pY_isPrime : pY.IsPrime :=
  RingHom.ker_isPrime (Polynomial.evalRingHom (0 : Polynomial ℚ))

lemma pY_le_m0 : pY ≤ m0 := by
  intro g hg
  change (Polynomial.evalRingHom (0 : ℚ)) (Polynomial.evalRingHom (0 : Polynomial ℚ) g) = 0
  have : Polynomial.evalRingHom (0 : Polynomial ℚ) g = 0 := hg
  rw [this, map_zero]

lemma bot_lt_pY : (⊥ : Ideal P) < pY := by
  rw [lt_iff_le_and_ne]
  refine ⟨bot_le, ?_⟩
  intro h
  have hy : yP ∈ pY := by simp [pY, yP]
  rw [← h] at hy
  exact Polynomial.X_ne_zero hy

lemma pY_lt_m0 : pY < m0 := by
  rw [lt_iff_le_and_ne]
  refine ⟨pY_le_m0, ?_⟩
  intro h
  have hx : xP ∈ m0 := ev0_xP
  rw [← h] at hx
  have hx0 : (Polynomial.X : Polynomial ℚ) = 0 := by
    simp [pY, xP] at hx
  exact Polynomial.X_ne_zero hx0

lemma ringKrullDim_R : ringKrullDim R = 2 := by
  apply le_antisymm
  · have hle := ringKrullDim_le_spanFinrank_maximalIdeal R
    have hmax : IsLocalRing.maximalIdeal R =
        Ideal.span (algebraMap P R '' ({xP, yP} : Set P)) := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m0 R]
      exact (congrArg (Ideal.map (algebraMap P R)) m0_eq_span).trans (Ideal.map_span _ _)
    have hfin : ({xP, yP} : Set P).Finite := by simp
    have hspan : (IsLocalRing.maximalIdeal R).spanFinrank ≤ 2 := by
      rw [hmax]
      calc Submodule.spanFinrank (Ideal.span (algebraMap P R '' ({xP, yP} : Set P)))
          ≤ (algebraMap P R '' ({xP, yP} : Set P)).ncard :=
            Submodule.spanFinrank_span_le_ncard_of_finite (hfin.image _)
        _ ≤ ({xP, yP} : Set P).ncard := Set.ncard_image_le hfin
        _ ≤ 2 := by
            calc ({xP, yP} : Set P).ncard
                ≤ ({yP} : Set P).ncard + 1 := Set.ncard_insert_le _ _
              _ = 2 := by simp
    exact hle.trans (by exact_mod_cast hspan)
  · have hdisj : Disjoint (m0.primeCompl : Set P) (pY : Set P) := by
      rw [Set.disjoint_left]
      intro a ha hap
      exact ha (pY_le_m0 hap)
    let p1 : Ideal R := pY.map (algebraMap P R)
    have hp1_prime : p1.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint m0.primeCompl R pY pY_isPrime hdisj
    have hp1_comap : p1.comap (algebraMap P R) = pY :=
      IsLocalization.under_map_of_isPrime_disjoint m0.primeCompl R pY_isPrime hdisj
    have hmR_comap : (IsLocalRing.maximalIdeal R).comap (algebraMap P R) = m0 :=
      IsLocalization.AtPrime.under_maximalIdeal R m0
    have h01 : (⊥ : Ideal R) < p1 := by
      rw [lt_iff_le_and_ne]
      refine ⟨bot_le, ?_⟩
      intro h
      have : (⊥ : Ideal P) = pY := by
        rw [← hp1_comap, ← h]
        ext a
        simp only [Ideal.mem_comap, Ideal.mem_bot]
        exact ⟨fun ha => by simp [ha], fun ha =>
          IsLocalization.injective R m0.primeCompl_le_nonZeroDivisors (by rwa [map_zero])⟩
      exact bot_lt_pY.ne this
    have h12 : p1 < IsLocalRing.maximalIdeal R := by
      rw [lt_iff_le_and_ne]
      refine ⟨?_, ?_⟩
      · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m0 R]
        exact Ideal.map_mono pY_le_m0
      · intro h
        have : pY = m0 := by rw [← hp1_comap, h, hmR_comap]
        exact pY_lt_m0.ne this
    let q0 : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
    let q1 : PrimeSpectrum R := ⟨p1, hp1_prime⟩
    let q2 : PrimeSpectrum R :=
      ⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩
    let l : LTSeries (PrimeSpectrum R) :=
      { length := 2
        toFun := ![q0, q1, q2]
        step := fun i => by
          fin_cases i
          · exact h01
          · exact h12 }
    have hl := Order.LTSeries.length_le_krullDim l
    simpa [ringKrullDim, l] using hl

/-! ### Liouville power series and transcendence -/

lemma factorial_strictMono_shift : StrictMono (fun n : ℕ => (n + 2).factorial) := by
  intro a b hab
  have hle : a + 2 < b + 2 := Nat.add_lt_add_right hab 2
  exact (Nat.factorial_lt (by omega)).mpr hle

lemma factorial_shift_injective : Function.Injective (fun n : ℕ => (n + 2).factorial) :=
  factorial_strictMono_shift.injective

lemma le_factorial_shift (n : ℕ) : n ≤ (n + 2).factorial := by
  have h1 : n + 2 ≤ (n + 2).factorial := Nat.self_le_factorial (n + 2)
  omega

/-- The Liouville power series f(t) = ∑_{n=0}^∞ t^{(n+2)!}. -/
noncomputable def f : PowerSeries ℚ :=
  PowerSeries.mk fun k =>
    if ∃ n : ℕ, k = (n + 2).factorial then (1 : ℚ) else 0

lemma coeff_f (k : ℕ) :
    PowerSeries.coeff k f = if ∃ n : ℕ, k = (n + 2).factorial then (1 : ℚ) else 0 := by
  simp [f]

lemma constantCoeff_f : PowerSeries.constantCoeff f = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_f, if_neg]
  rintro ⟨n, hn⟩
  have := Nat.factorial_pos (n + 2)
  omega

/-- Partial sum fPoly N = ∑_{k < N} X^{(k+2)!} ∈ ℚ[X]. -/
noncomputable def fPoly (N : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range N, (Polynomial.X : Polynomial ℚ) ^ (k + 2).factorial

lemma coeff_fPoly (N m : ℕ) :
    (fPoly N).coeff m = if ∃ k < N, m = (k + 2).factorial then (1 : ℚ) else 0 := by
  rw [fPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  by_cases h : ∃ k < N, m = (k + 2).factorial
  · rw [if_pos h]
    obtain ⟨k0, hk0N, rfl⟩ := h
    rw [Finset.sum_eq_single k0]
    · simp
    · intro k _ hne
      rw [if_neg]
      intro heq
      exact hne (factorial_shift_injective heq.symm)
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk0N) hnot
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k hk
    rw [if_neg]
    intro heq
    exact h ⟨k, Finset.mem_range.mp hk, heq⟩

lemma natDegree_fPoly_succ (N : ℕ) : (fPoly (N + 1)).natDegree = (N + 2).factorial := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_fPoly, if_neg]
    rintro ⟨k, hk, rfl⟩
    have hle : k ≤ N := Nat.lt_succ_iff.mp hk
    have : (k + 2).factorial ≤ (N + 2).factorial :=
      factorial_strictMono_shift.monotone hle
    omega
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_fPoly, if_pos ⟨N, Nat.lt_succ_self N, rfl⟩]
    exact one_ne_zero

lemma fPoly_succ_injective : Function.Injective (fun N : ℕ => fPoly (N + 1)) := by
  intro a b hab
  have hdeg : (fPoly (a + 1)).natDegree = (fPoly (b + 1)).natDegree := congrArg _ hab
  rw [natDegree_fPoly_succ, natDegree_fPoly_succ] at hdeg
  exact factorial_shift_injective hdeg

lemma coeff_f_sub_fPoly_of_lt {N m : ℕ} (hm : m < (N + 2).factorial) :
    PowerSeries.coeff m (f - Polynomial.coeToPowerSeries.ringHom (fPoly N)) = 0 := by
  rw [map_sub, coeff_f, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
    coeff_fPoly]
  by_cases h : ∃ n : ℕ, m = (n + 2).factorial
  · obtain ⟨n, rfl⟩ := h
    have hnN : n < N := factorial_strictMono_shift.lt_iff_lt.mp hm
    rw [if_pos ⟨n, rfl⟩, if_pos ⟨n, hnN, rfl⟩, sub_self]
  · have h2 : ¬ ∃ k < N, m = (k + 2).factorial := by
      rintro ⟨k, _, rfl⟩
      exact h ⟨k, rfl⟩
    rw [if_neg h, if_neg h2, sub_self]

lemma order_f_sub_fPoly (N : ℕ) :
    ((N + 2).factorial : ℕ∞) ≤
      (f - Polynomial.coeToPowerSeries.ringHom (fPoly N)).order := by
  exact PowerSeries.nat_le_order _ _ (fun m hm => coeff_f_sub_fPoly_of_lt hm)

/-- The ring homomorphism ψ : ℚ[X][Y] →+* ℚ⟦t⟧ sending X ↦ t and Y ↦ f. -/
noncomputable def ψ : P →+* PowerSeries ℚ :=
  Polynomial.eval₂RingHom (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) f

lemma ψ_C (p : Polynomial ℚ) : ψ (Polynomial.C p) = Polynomial.coeToPowerSeries.ringHom p := by
  simp [ψ]

lemma ψ_xP : ψ xP = PowerSeries.X := by
  simp [ψ, xP]

lemma ψ_yP : ψ yP = f := by
  simp [ψ, yP]

lemma constantCoeff_ψ (g : P) : PowerSeries.constantCoeff (ψ g) = ev0 g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial n p =>
    simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow, ev0,
      RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    cases n with
    | zero =>
      simp only [pow_zero, mul_one, Polynomial.coeToPowerSeries.ringHom_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
        Polynomial.coeff_zero_eq_eval_zero]
    | succ k =>
      simp [constantCoeff_f, zero_pow (Nat.succ_ne_zero k)]

lemma sub_dvd_eval₂_sub {A B : Type*} [CommRing A] [CommRing B]
    (h : A →+* B) (Q : Polynomial A) (a b : B) :
    a - b ∣ Q.eval₂ h a - Q.eval₂ h b := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add]
    have : p.eval₂ h a + q.eval₂ h a - (p.eval₂ h b + q.eval₂ h b) =
        (p.eval₂ h a - p.eval₂ h b) + (q.eval₂ h a - q.eval₂ h b) := by ring
    rw [this]
    exact dvd_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval₂_monomial, ← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow a b n) _

lemma ψ_injective : Function.Injective ψ := by
  rw [injective_iff_map_eq_zero]
  intro Q hQ0
  by_contra hQne
  let d := Q.natDegree
  let D := (Finset.range (d + 1)).sup (fun i => (Q.coeff i).natDegree)
  let M := d + D + 1
  have hexN : ∃ N ∈ Finset.Icc M (M + d), Q.eval (fPoly (N + 1)) ≠ 0 := by
    by_contra hall
    push Not at hall
    let Z : Finset (Polynomial ℚ) := (Finset.Icc M (M + d)).image (fun N => fPoly (N + 1))
    have hZcard : Z.card = d + 1 := by
      rw [Finset.card_image_of_injective _ fPoly_succ_injective, Nat.card_Icc]
      omega
    have hZsub : Z.val ⊆ Q.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨N, hN, rfl⟩ := hx
      rw [Polynomial.mem_roots hQne, Polynomial.IsRoot]
      exact hall N hN
    have hle := Polynomial.card_le_degree_of_subset_roots hZsub
    omega
  obtain ⟨N, hNM, hrne⟩ := hexN
  have hNM_le : M ≤ N := (Finset.mem_Icc.mp hNM).1
  let r : Polynomial ℚ := Q.eval (fPoly (N + 1))
  have hdeg_lt : r.natDegree < (N + 3).factorial := by
    have hr_eq : r = ∑ i ∈ Finset.range (d + 1), Q.coeff i * (fPoly (N + 1)) ^ i := by
      simp only [r, Polynomial.eval_eq_sum_range, d]
    have hdeg_le : r.natDegree ≤ D + d * (N + 2).factorial := by
      rw [hr_eq]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i hi
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hci : (Q.coeff i).natDegree ≤ D :=
        Finset.le_sup (f := fun j => (Q.coeff j).natDegree) hi
      calc (Q.coeff i * (fPoly (N + 1)) ^ i).natDegree
          ≤ (Q.coeff i).natDegree + ((fPoly (N + 1)) ^ i).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (Q.coeff i).natDegree + i * (fPoly (N + 1)).natDegree :=
            Nat.add_le_add_left Polynomial.natDegree_pow_le _
        _ = (Q.coeff i).natDegree + i * (N + 2).factorial := by rw [natDegree_fPoly_succ]
        _ ≤ D + d * (N + 2).factorial :=
            Nat.add_le_add hci (Nat.mul_le_mul_right _ hi_le)
    have hfac_ge : 2 ≤ (N + 2).factorial := by
      have : 2 ≤ N + 2 := by omega
      exact this.trans (Nat.self_le_factorial (N + 2))
    have hfac_succ : (N + 3).factorial = (N + 3) * (N + 2).factorial :=
      Nat.factorial_succ (N + 2)
    have hstrict : D + d * (N + 2).factorial < (N + 3).factorial := by
      rw [hfac_succ]
      have hN3 : d + D + 4 ≤ N + 3 := by omega
      have h1 : (d + D + 4) * (N + 2).factorial ≤ (N + 3) * (N + 2).factorial :=
        Nat.mul_le_mul_right _ hN3
      nlinarith
    exact lt_of_le_of_lt hdeg_le hstrict
  have hdvd : f - Polynomial.coeToPowerSeries.ringHom (fPoly (N + 1)) ∣
      Polynomial.coeToPowerSeries.ringHom r := by
    have hr_ps : Polynomial.coeToPowerSeries.ringHom r =
        Q.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := ℚ))
          (Polynomial.coeToPowerSeries.ringHom (fPoly (N + 1))) := by
      simp only [r, Polynomial.eval_eq_sum_range, map_sum, map_mul, map_pow,
        Polynomial.eval₂_eq_sum_range]
    have hsub : Polynomial.coeToPowerSeries.ringHom r =
        -(Q.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) f -
          Q.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := ℚ))
            (Polynomial.coeToPowerSeries.ringHom (fPoly (N + 1)))) := by
      have hψQ : Q.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) f = 0 := hQ0
      rw [hψQ, zero_sub, neg_neg, hr_ps]
    rw [hsub]
    exact dvd_neg.mpr (sub_dvd_eval₂_sub _ Q f _)
  obtain ⟨h, hh⟩ := hdvd
  have hcoeff0 : r.coeff r.natDegree = 0 := by
    have h1 : PowerSeries.coeff r.natDegree (Polynomial.coeToPowerSeries.ringHom r) = 0 := by
      rw [hh, mul_comm]
      apply PowerSeries.coeff_mul_of_lt_order
      have hlt : (r.natDegree : ℕ∞) < ((N + 3).factorial : ℕ∞) := by
        exact_mod_cast hdeg_lt
      exact lt_of_lt_of_le hlt (order_f_sub_fPoly (N + 1))
    simpa [Polynomial.coeToPowerSeries.ringHom_apply] using h1
  exact Polynomial.leadingCoeff_ne_zero.mpr hrne hcoeff0

/-! ### Lift ψ to R and F, and construct the DVR A -/

lemma ψ_isUnit_of_mem_primeCompl (s : m0.primeCompl) : IsUnit (ψ s.val) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_ψ]
  exact isUnit_iff_ne_zero.mpr s.property

noncomputable def ψR : R →+* PowerSeries ℚ :=
  IsLocalization.lift (M := m0.primeCompl) (g := ψ) ψ_isUnit_of_mem_primeCompl

lemma ψR_algebraMap (g : P) : ψR (algebraMap P R g) = ψ g :=
  IsLocalization.lift_eq ψ_isUnit_of_mem_primeCompl g

lemma ψR_injective : Function.Injective ψR := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨⟨a, s⟩, hr_def⟩ := IsLocalization.mk'_surjective m0.primeCompl r
  dsimp only at hr_def
  subst hr_def
  have hmul : ψ a = 0 := by
    have h1 : ψ s.val * ψR (IsLocalization.mk' R a s) = ψ a := by
      rw [← ψR_algebraMap, ← map_mul, IsLocalization.mk'_spec', ψR_algebraMap]
    rw [hr, mul_zero] at h1
    exact h1.symm
  have ha : a = 0 := ψ_injective (by simpa using hmul)
  simp [ha]

abbrev F : Type := FractionRing R
abbrev K : Type := FractionRing (PowerSeries ℚ)

noncomputable def Ψ : F →+* K :=
  IsFractionRing.lift (g := (algebraMap (PowerSeries ℚ) K).comp ψR)
    ((IsFractionRing.injective (PowerSeries ℚ) K).comp ψR_injective)

lemma Ψ_algebraMap (r : R) :
    Ψ (algebraMap R F r) = algebraMap (PowerSeries ℚ) K (ψR r) :=
  IsFractionRing.lift_algebraMap
    (g := (algebraMap (PowerSeries ℚ) K).comp ψR)
    ((IsFractionRing.injective (PowerSeries ℚ) K).comp ψR_injective) r

lemma Ψ_injective : Function.Injective Ψ := RingHom.injective Ψ

noncomputable def ASubring : Subring F :=
  (RingHom.range (algebraMap (PowerSeries ℚ) K)).comap Ψ

abbrev A : Type := ASubring

lemma algebraMap_R_F_mem_A (r : R) : algebraMap R F r ∈ ASubring :=
  ⟨ψR r, (Ψ_algebraMap r).symm⟩

noncomputable def iRA : R →+* A :=
  (algebraMap R F).codRestrict ASubring algebraMap_R_F_mem_A

noncomputable instance : Algebra R A := iRA.toAlgebra

lemma algebraMap_R_A_val (r : R) : (algebraMap R A r : F) = algebraMap R F r := rfl

instance : IsScalarTower R A F :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : IsFractionRing A F := by
  refine
    { map_units := fun s => isUnit_iff_ne_zero.mpr (by
        intro h
        have h0 : (s : A) = 0 := Subtype.ext h
        exact mem_nonZeroDivisors_iff_ne_zero.mp s.property h0)
      surj := fun z => by
        obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors R) z
        refine ⟨⟨algebraMap R A r, ⟨algebraMap R A s, ?_⟩⟩, ?_⟩
        · rw [mem_nonZeroDivisors_iff_ne_zero]
          intro h
          have hF : algebraMap R F s.val = 0 := by
            simpa [algebraMap_R_A_val] using congrArg Subtype.val h
          have hs0 : s.val = 0 := IsFractionRing.injective R F (by rwa [map_zero])
          exact mem_nonZeroDivisors_iff_ne_zero.mp s.property hs0
        · simpa only [← IsScalarTower.algebraMap_apply R A F] using hs
      exists_of_eq := fun {a b} hab => by
        refine ⟨1, ?_⟩
        simpa using Subtype.ext hab }

/-- The canonical embedding ψA : A →+* ℚ⟦t⟧. -/
noncomputable def ψA_fun (a : A) : PowerSeries ℚ :=
  Classical.choose a.property

lemma algebraMap_ψA_fun (a : A) :
    algebraMap (PowerSeries ℚ) K (ψA_fun a) = Ψ a.val :=
  Classical.choose_spec a.property

lemma ψA_fun_unique {a : A} {u : PowerSeries ℚ}
    (hu : algebraMap (PowerSeries ℚ) K u = Ψ a.val) : ψA_fun a = u := by
  apply IsFractionRing.injective (PowerSeries ℚ) K
  rw [algebraMap_ψA_fun, hu]

noncomputable def ψA : A →+* PowerSeries ℚ where
  toFun := ψA_fun
  map_one' := ψA_fun_unique (by simp)
  map_mul' a b := ψA_fun_unique (by simp [algebraMap_ψA_fun])
  map_zero' := ψA_fun_unique (by simp)
  map_add' a b := ψA_fun_unique (by simp [algebraMap_ψA_fun])

lemma algebraMap_ψA (a : A) :
    algebraMap (PowerSeries ℚ) K (ψA a) = Ψ a.val :=
  algebraMap_ψA_fun a

lemma ψA_algebraMap (r : R) : ψA (algebraMap R A r) = ψR r := by
  apply ψA_fun_unique
  exact (Ψ_algebraMap r).symm

lemma ψA_injective : Function.Injective ψA := by
  intro a b hab
  apply Subtype.ext
  apply Ψ_injective
  rw [← algebraMap_ψA, ← algebraMap_ψA, hab]

lemma isUnit_of_isUnit_ψA {a : A} (hu : IsUnit (ψA a)) : IsUnit a := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have ha0 : a.val ≠ 0 := by
    intro h
    have : ψA a = 0 := by
      have : a = 0 := Subtype.ext h
      simp [this]
    rw [this, zero_mul] at hv
    exact zero_ne_one hv
  have hinv_mem : a.val⁻¹ ∈ ASubring := by
    refine ⟨v, ?_⟩
    have hK : algebraMap (PowerSeries ℚ) K (ψA a) * algebraMap (PowerSeries ℚ) K v = 1 := by
      rw [← map_mul, hv, map_one]
    rw [algebraMap_ψA] at hK
    have hΨ0 : Ψ a.val ≠ 0 := by
      intro h0
      exact ha0 (Ψ_injective (by simpa using h0))
    rw [map_inv₀]
    exact mul_left_cancel₀ hΨ0 (by rw [hK, mul_inv_cancel₀ hΨ0])
  refine isUnit_iff_exists_inv.mpr ⟨⟨a.val⁻¹, hinv_mem⟩, ?_⟩
  apply Subtype.ext
  exact mul_inv_cancel₀ ha0

noncomputable def tA : A := algebraMap R A (algebraMap P R xP)

lemma ψA_tA : ψA tA = PowerSeries.X := by
  rw [tA, ψA_algebraMap, ψR_algebraMap, ψ_xP]

lemma tA_ne_zero : tA ≠ 0 := by
  intro h
  have : (PowerSeries.X : PowerSeries ℚ) = 0 := by
    rw [← ψA_tA, h, map_zero]
  exact PowerSeries.X_ne_zero this

lemma tA_irreducible : Irreducible tA := by
  refine ⟨?_, ?_⟩
  · intro hu
    have hX : IsUnit (PowerSeries.X : PowerSeries ℚ) := by
      rw [← ψA_tA]
      exact hu.map ψA
    rw [PowerSeries.isUnit_iff_constantCoeff] at hX
    simp at hX
  · intro a b hab
    have hX : (PowerSeries.X : PowerSeries ℚ) = ψA a * ψA b := by
      rw [← ψA_tA, hab, map_mul]
    have hord : (PowerSeries.X : PowerSeries ℚ).order = (ψA a).order + (ψA b).order := by
      rw [hX, PowerSeries.order_mul]
    rw [PowerSeries.order_X] at hord
    have hcases : (ψA a).order = 0 ∨ (ψA b).order = 0 := by
      rcases eq_or_ne (ψA a).order 0 with ha | ha
      · exact Or.inl ha
      · right
        have h1 : (1 : ℕ∞) ≤ (ψA a).order := Order.one_le_iff_ne_zero.mpr ha
        rcases eq_or_ne (ψA b).order 0 with hb | hb
        · exact hb
        · have h2 : (1 : ℕ∞) ≤ (ψA b).order := Order.one_le_iff_ne_zero.mpr hb
          have hsum : (2 : ℕ∞) ≤ (ψA a).order + (ψA b).order := by
            calc (2 : ℕ∞) = 1 + 1 := by norm_num
              _ ≤ (ψA a).order + (ψA b).order := add_le_add h1 h2
          rw [← hord] at hsum
          exact absurd hsum (by decide)
    rcases hcases with ha | hb
    · left
      apply isUnit_of_isUnit_ψA
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      exact PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.not.mp (not_not.mpr ha)
    · right
      apply isUnit_of_isUnit_ψA
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      exact PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.not.mp (not_not.mpr hb)

lemma dvd_of_pow_X_dvd_ψA {a : A} {n : ℕ}
    (hdvd : (PowerSeries.X : PowerSeries ℚ) ^ n ∣ ψA a) : tA ^ n ∣ a := by
  obtain ⟨g, hg⟩ := hdvd
  have ht0 : (tA.val : F) ^ n ≠ 0 := pow_ne_zero n (by
    intro h
    exact tA_ne_zero (Subtype.ext h))
  have hw_mem : a.val * (tA.val ^ n)⁻¹ ∈ ASubring := by
    refine ⟨g, ?_⟩
    rw [map_mul, map_inv₀, map_pow, ← algebraMap_ψA, ← algebraMap_ψA, ψA_tA, hg, map_mul,
      map_pow]
    have hX0 : algebraMap (PowerSeries ℚ) K (PowerSeries.X : PowerSeries ℚ) ^ n ≠ 0 := by
      rw [← map_pow]
      intro h0
      have h1 : (PowerSeries.X : PowerSeries ℚ) ^ n = 0 :=
        IsFractionRing.injective (PowerSeries ℚ) K (by rwa [map_zero])
      exact pow_ne_zero n PowerSeries.X_ne_zero h1
    field_simp [hX0]
  refine ⟨⟨a.val * (tA.val ^ n)⁻¹, hw_mem⟩, ?_⟩
  apply Subtype.ext
  change a.val = tA.val ^ n * (a.val * (tA.val ^ n)⁻¹)
  field_simp [ht0]

noncomputable instance : IsDiscreteValuationRing A := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨tA, tA_irreducible, ?_⟩
  intro z hz
  have hψz : ψA z ≠ 0 := fun h => hz (ψA_injective (by simpa using h))
  let k := (ψA z).order.toNat
  have hfac : (PowerSeries.X : PowerSeries ℚ) ^ k * PowerSeries.divXPowOrder (ψA z) = ψA z :=
    PowerSeries.X_pow_order_mul_divXPowOrder
  obtain ⟨w, hw⟩ := dvd_of_pow_X_dvd_ψA ⟨PowerSeries.divXPowOrder (ψA z), hfac.symm⟩
  have hψw : ψA w = PowerSeries.divXPowOrder (ψA z) := by
    have hmul : (PowerSeries.X : PowerSeries ℚ) ^ k * ψA w =
        (PowerSeries.X : PowerSeries ℚ) ^ k * PowerSeries.divXPowOrder (ψA z) := by
      nth_rw 1 [← ψA_tA]
      rw [← map_pow, ← map_mul, ← hw, hfac]
    exact mul_left_cancel₀ (pow_ne_zero k PowerSeries.X_ne_zero) hmul
  have hw_unit : IsUnit w := by
    apply isUnit_of_isUnit_ψA
    rw [hψw]
    exact PowerSeries.isUnit_divided_by_X_pow_order hψz
  obtain ⟨u, rfl⟩ := hw_unit
  exact ⟨k, u, hw.symm⟩

lemma maximalIdeal_A_eq : IsLocalRing.maximalIdeal A = Ideal.span {tA} :=
  tA_irreducible.maximalIdeal_eq

instance : IsLocalHom (algebraMap R A) := by
  constructor
  intro r hr
  have hψr : IsUnit (ψR r) := by
    rw [← ψA_algebraMap]
    exact hr.map ψA
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero] at hψr
  obtain ⟨⟨a, s⟩, hr_def⟩ := IsLocalization.mk'_surjective m0.primeCompl r
  dsimp only at hr_def
  subst hr_def
  have hmul : ψ s.val * ψR (IsLocalization.mk' R a s) = ψ a := by
    rw [← ψR_algebraMap, ← map_mul, IsLocalization.mk'_spec', ψR_algebraMap]
  have ha0 : ev0 a ≠ 0 := by
    rw [← constantCoeff_ψ, ← hmul, map_mul]
    exact mul_ne_zero (by rw [constantCoeff_ψ]; exact s.property) hψr
  have ha_unit : IsUnit (algebraMap P R a) :=
    IsLocalization.map_units R (⟨a, ha0⟩ : m0.primeCompl)
  have hs_unit : IsUnit (algebraMap P R s.val) :=
    IsLocalization.map_units R s
  have hspec : algebraMap P R s.val * IsLocalization.mk' R a s = algebraMap P R a :=
    IsLocalization.mk'_spec' R a s
  obtain ⟨u, hu⟩ := hs_unit
  have hr_eq : IsLocalization.mk' R a s = (↑u⁻¹ : R) * algebraMap P R a := by
    calc IsLocalization.mk' R a s
        = (↑u⁻¹ * ↑u) * IsLocalization.mk' R a s := by simp
      _ = ↑u⁻¹ * (algebraMap P R s.val * IsLocalization.mk' R a s) := by rw [hu, mul_assoc]
      _ = ↑u⁻¹ * algebraMap P R a := by rw [hspec]
  rw [hr_eq]
  exact u⁻¹.isUnit.mul ha_unit

/-! ### Completion map φ and nonzero element in ker φ -/

lemma maximalIdeal_R_map_le :
    (IsLocalRing.maximalIdeal R).map (algebraMap R A) ≤ IsLocalRing.maximalIdeal A := by
  rw [Ideal.map_le_iff_le_comap]
  intro r hr
  exact (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
    (IsLocalRing.mem_maximalIdeal _).mp hr (isUnit_of_map_unit (algebraMap R A) r hu)

lemma maximalIdeal_R_pow_le_comap (n : ℕ) :
    (IsLocalRing.maximalIdeal R) ^ n ≤
      ((IsLocalRing.maximalIdeal A) ^ n).comap (algebraMap R A) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono maximalIdeal_R_map_le n

noncomputable def quotMap (n : ℕ) :
    R ⧸ (IsLocalRing.maximalIdeal R) ^ n →+* A ⧸ (IsLocalRing.maximalIdeal A) ^ n :=
  Ideal.Quotient.lift ((IsLocalRing.maximalIdeal R) ^ n)
    ((Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A) ^ n)).comp (algebraMap R A))
    (fun _ hr => Ideal.Quotient.eq_zero_iff_mem.mpr (maximalIdeal_R_pow_le_comap n hr))

noncomputable def compLevel (n : ℕ) :
    AdicCompletion (IsLocalRing.maximalIdeal R) R →+* A ⧸ (IsLocalRing.maximalIdeal A) ^ n :=
  (quotMap n).comp (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) n).toRingHom

lemma compLevel_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal A) hle).comp (compLevel n) =
      compLevel m := by
  ext x
  induction x using AdicCompletion.induction_on with
  | _ c =>
    simp only [RingHom.comp_apply, compLevel, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AdicCompletion.evalₐ_mk, quotMap, Ideal.Quotient.lift_mk]
    have hcm : Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ m) (c.val n) =
        Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ m) (c.val m) :=
      AdicCompletion.Ideal.mk_eq_mk (IsLocalRing.maximalIdeal R) hle c
    have hq : quotMap m (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ m) (c.val n)) =
        quotMap m (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ m) (c.val m)) :=
      congrArg (quotMap m) hcm
    simpa only [quotMap, Ideal.Quotient.lift_mk, RingHom.comp_apply,
      Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk] using hq

noncomputable def phi :
    AdicCompletion (IsLocalRing.maximalIdeal R) R →+*
      AdicCompletion (IsLocalRing.maximalIdeal A) A :=
  AdicCompletion.liftRingHom (IsLocalRing.maximalIdeal A) compLevel compLevel_compat

lemma phi_compat (n : ℕ) (x : AdicCompletion (IsLocalRing.maximalIdeal R) R) (r : R)
    (hx : AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) n x = Ideal.Quotient.mk _ r) :
    AdicCompletion.evalₐ (IsLocalRing.maximalIdeal A) n (phi x) =
      Ideal.Quotient.mk _ (algebraMap R A r) := by
  rw [phi, AdicCompletion.evalₐ_liftRingHom]
  simp only [compLevel, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hx,
    quotMap, Ideal.Quotient.lift_mk]

/-- The Cauchy sequence c n = Y - fPoly n in R. -/
noncomputable def cSeqFun (n : ℕ) : R :=
  algebraMap P R (yP - Polynomial.C (fPoly n))

lemma xP_mem_mR : algebraMap P R xP ∈ IsLocalRing.maximalIdeal R := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m0 R]
  exact Ideal.mem_map_of_mem _ ev0_xP

lemma cSeq_isCauchy :
    ∀ {m n : ℕ}, m ≤ n →
      cSeqFun m ≡ cSeqFun n [SMOD ((IsLocalRing.maximalIdeal R) ^ m • ⊤ : Ideal R)] := by
  intro m n hmn
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
  have hdiff : cSeqFun m - cSeqFun n =
      ∑ k ∈ Finset.Ico m n, (algebraMap P R xP) ^ (k + 2).factorial := by
    simp only [cSeqFun, ← map_sub]
    have hpoly : (yP - Polynomial.C (fPoly m)) - (yP - Polynomial.C (fPoly n)) =
        Polynomial.C (fPoly n - fPoly m) := by
      rw [map_sub]; ring
    rw [hpoly]
    have hsum : fPoly n - fPoly m =
        ∑ k ∈ Finset.Ico m n, (Polynomial.X : Polynomial ℚ) ^ (k + 2).factorial := by
      rw [fPoly, fPoly, ← Finset.sum_Ico_eq_sub _ hmn]
    rw [hsum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_pow, map_pow, xP]
  rw [hdiff]
  apply Ideal.sum_mem
  intro k hk
  have hmk : m ≤ (k + 2).factorial :=
    (Finset.mem_Ico.mp hk).1.trans (le_factorial_shift k)
  exact Ideal.pow_le_pow_right hmk (Ideal.pow_mem_pow xP_mem_mR _)

noncomputable def cSeq : AdicCompletion.AdicCauchySequence (IsLocalRing.maximalIdeal R) R :=
  ⟨cSeqFun, fun hmn => cSeq_isCauchy hmn⟩

noncomputable def xBad : AdicCompletion (IsLocalRing.maximalIdeal R) R :=
  AdicCompletion.mkₐ (IsLocalRing.maximalIdeal R) cSeq

lemma evalₐ_xBad (n : ℕ) :
    AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) n xBad =
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ n) (cSeqFun n) :=
  AdicCompletion.evalₐ_mkₐ (IsLocalRing.maximalIdeal R) n cSeq

/-- Linear Y-coefficient at X = 0 vanishes on m0 ^ 2. -/
lemma linY_eq_zero_of_mem_m0_sq {g : P} (hg : g ∈ m0 ^ 2) :
    (g.coeff 1).eval 0 = 0 := by
  rw [sq] at hg
  refine Submodule.mul_induction_on hg ?_ ?_
  · intro a ha b hb
    have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [Polynomial.coeff_mul, hanti, Finset.sum_pair (by decide),
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
    have ha0 : (a.coeff 0).eval 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact ha
    have hb0 : (b.coeff 0).eval 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact hb
    simp [ha0, hb0]
  · intro a b ha hb
    rw [Polynomial.coeff_add, Polynomial.eval_add, ha, hb, add_zero]

lemma yP_notMem_mR_sq : algebraMap P R yP ∉ (IsLocalRing.maximalIdeal R) ^ 2 := by
  intro hy
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m0 R, ← Ideal.map_pow] at hy
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff m0.primeCompl] at hy
  obtain ⟨s, hs_mem, hs⟩ := hy
  have hlin := linY_eq_zero_of_mem_m0_sq hs
  have hsy : (s * yP).coeff 1 = s.coeff 0 := by
    simp [yP]
  rw [hsy, Polynomial.coeff_zero_eq_eval_zero] at hlin
  exact hs_mem hlin

lemma xBad_ne_zero : xBad ≠ 0 := by
  intro h0
  have hev : AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) 2 xBad = 0 := by
    rw [h0, map_zero]
  rw [evalₐ_xBad, Ideal.Quotient.eq_zero_iff_mem] at hev
  have hf2 : algebraMap P R (Polynomial.C (fPoly 2)) ∈ (IsLocalRing.maximalIdeal R) ^ 2 := by
    have hpoly : Polynomial.C (fPoly 2) = xP ^ 2 + xP ^ 6 := by
      simp [fPoly, Finset.sum_range_succ, xP, Nat.factorial]
    rw [hpoly, map_add, map_pow, map_pow]
    refine Ideal.add_mem _ (Ideal.pow_mem_pow xP_mem_mR 2) ?_
    exact Ideal.pow_le_pow_right (by norm_num) (Ideal.pow_mem_pow xP_mem_mR 6)
  have hy_eq : algebraMap P R yP = cSeqFun 2 + algebraMap P R (Polynomial.C (fPoly 2)) := by
    simp [cSeqFun]
  have hmem : algebraMap P R yP ∈ (IsLocalRing.maximalIdeal R) ^ 2 := by
    rw [hy_eq]
    exact Ideal.add_mem _ hev hf2
  exact yP_notMem_mR_sq hmem

lemma phi_xBad_eq_zero : phi xBad = 0 := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [map_zero, phi_compat n xBad (cSeqFun n) (evalₐ_xBad n), Ideal.Quotient.eq_zero_iff_mem,
    maximalIdeal_A_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  apply dvd_of_pow_X_dvd_ψA
  have hψa : ψA (algebraMap R A (cSeqFun n)) =
      f - Polynomial.coeToPowerSeries.ringHom (fPoly n) := by
    rw [ψA_algebraMap, cSeqFun, ψR_algebraMap, map_sub, ψ_yP, ψ_C]
  rw [hψa, PowerSeries.X_pow_dvd_iff]
  intro m hm
  exact coeff_f_sub_fPoly_of_lt (lt_of_lt_of_le hm (le_factorial_shift n))

end OMA.Disproof_mo_250398

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250398.main) := by
  intro hmain
  have hinj := hmain
    OMA.Disproof_mo_250398.R
    OMA.Disproof_mo_250398.A
    OMA.Disproof_mo_250398.F
    OMA.Disproof_mo_250398.ringKrullDim_R
    OMA.Disproof_mo_250398.phi
    OMA.Disproof_mo_250398.phi_compat
  have h0 : OMA.Disproof_mo_250398.xBad = 0 :=
    hinj (by rw [OMA.Disproof_mo_250398.phi_xBad_eq_zero, map_zero])
  exact OMA.Disproof_mo_250398.xBad_ne_zero h0
