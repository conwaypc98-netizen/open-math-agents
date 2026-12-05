import OMAStatements.S_mo_76525

open scoped Matrix

-- Problem: Radical of group algebra (MO 76525)
-- Credit: @conwaypc98-netizen

private noncomputable def regMat {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G]
    [DecidableEq G] (a : MonoidAlgebra (ZMod p) G) : Matrix G G (ZMod p) :=
  Matrix.of fun g h => a.coeff (g * h⁻¹)

private lemma regMat_mulVec {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G]
    [DecidableEq G] (a z : MonoidAlgebra (ZMod p) G) (g : G) :
    (regMat a *ᵥ (fun h => z.coeff h)) g = (a * z).coeff g := by
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype _ _ (by intro; simp)]
  simp [regMat, Matrix.mulVec, dotProduct]

private lemma regMat_one {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G]
    [DecidableEq G] : regMat (1 : MonoidAlgebra (ZMod p) G) = 1 := by
  ext g h
  simp only [regMat, Matrix.of_apply, Matrix.one_apply, MonoidAlgebra.one_def]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hgh : g = h
  · subst hgh; simp
  · have hne : (1 : G) ≠ g * h⁻¹ := by
      intro heq
      apply hgh
      exact mul_inv_eq_one.mp heq.symm
    simp [hgh, hne]

private lemma regMat_mul {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G]
    [DecidableEq G] (a b : MonoidAlgebra (ZMod p) G) :
    regMat (a * b) = regMat a * regMat b := by
  ext g h
  simp only [regMat, Matrix.of_apply, Matrix.mul_apply]
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype _ _ (by intro; simp)]
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun y => ?_
  simp [Equiv.mulRight, mul_assoc]

private lemma regMat_injective {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G]
    [DecidableEq G] {a b : MonoidAlgebra (ZMod p) G} (h : regMat a = regMat b) : a = b := by
  ext g
  have h1 := congrFun (congrFun h g) 1
  simpa [regMat] using h1

private lemma isUnit_iff_regMat_det_ne_zero {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    [Fintype G] [DecidableEq G] (a : MonoidAlgebra (ZMod p) G) :
    IsUnit a ↔ (regMat a).det ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : regMat (u : MonoidAlgebra (ZMod p) G) *
        regMat ((u⁻¹ : (MonoidAlgebra (ZMod p) G)ˣ) : MonoidAlgebra (ZMod p) G) = 1 := by
      rw [← regMat_mul, Units.mul_inv, regMat_one]
    have hdet : (regMat (u : MonoidAlgebra (ZMod p) G)).det *
        (regMat ((u⁻¹ : (MonoidAlgebra (ZMod p) G)ˣ) : MonoidAlgebra (ZMod p) G)).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    intro h0
    rw [h0, zero_mul] at hdet
    exact zero_ne_one hdet
  · intro hdet
    have huM : IsUnit (regMat a) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    obtain ⟨U, hU⟩ := huM
    let N : Matrix G G (ZMod p) := (U⁻¹ : (Matrix G G (ZMod p))ˣ)
    have hMN : regMat a * N = 1 := by
      change regMat a * ((U⁻¹ : (Matrix G G (ZMod p))ˣ) : Matrix G G (ZMod p)) = 1
      rw [← hU]; exact Units.mul_inv U
    have hNM : N * regMat a = 1 := by
      change ((U⁻¹ : (Matrix G G (ZMod p))ˣ) : Matrix G G (ZMod p)) * regMat a = 1
      rw [← hU]; exact Units.inv_mul U
    let b : MonoidAlgebra (ZMod p) G :=
      MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun h => N h 1))
    have hb_coeff : ∀ h : G, b.coeff h = N h 1 := fun h => by
      simp [b]
    have hab : a * b = 1 := by
      ext g
      rw [← regMat_mulVec]
      simp_rw [hb_coeff]
      have hmulg : (regMat a *ᵥ fun h => N h 1) g = (regMat a * N) g 1 := by
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [hmulg, hMN, Matrix.one_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      by_cases hg : g = 1
      · subst hg; simp
      · simp [hg, Ne.symm hg]
    have hMb : regMat b = N := by
      calc regMat b = 1 * regMat b := (Matrix.one_mul _).symm
        _ = (N * regMat a) * regMat b := by rw [hNM]
        _ = N * (regMat a * regMat b) := Matrix.mul_assoc _ _ _
        _ = N * regMat (a * b) := by rw [regMat_mul]
        _ = N * 1 := by rw [hab, regMat_one]
        _ = N := Matrix.mul_one _
    have hba : b * a = 1 := by
      apply regMat_injective
      rw [regMat_mul, hMb, hNM, regMat_one]
    exact ⟨⟨a, b, hab, hba⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_76525.main := by
  intro p hp G _ _ _ x
  have hjac : x ∈ Ring.jacobson (MonoidAlgebra (ZMod p) G) ↔
      ∀ y : MonoidAlgebra (ZMod p) G, IsUnit (y * x + 1) := by
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
    constructor
    · intro hx y
      by_contra hnu
      have hne_top : Ideal.span ({y * x + 1} : Set (MonoidAlgebra (ZMod p) G)) ≠ ⊤ := by
        intro htop
        rw [Ideal.eq_top_iff_one, Submodule.mem_span_singleton] at htop
        obtain ⟨z, hz⟩ := htop
        rw [smul_eq_mul] at hz
        -- Wait: z * (y * x + 1) = 1 (left inverse) -> regMat z * regMat (y*x+1) = 1 -> det ≠ 0 -> IsUnit!
        have hmul : regMat z * regMat (y * x + 1) = 1 := by
          rw [← regMat_mul, hz, regMat_one]
        have hdet : (regMat (y * x + 1)).det ≠ 0 := by
          intro h0
          have h1 : (regMat z).det * (regMat (y * x + 1)).det = 1 := by
            rw [← Matrix.det_mul, hmul, Matrix.det_one]
          rw [h0, mul_zero] at h1
          exact zero_ne_one h1
        exact hnu ((isUnit_iff_regMat_det_ne_zero _).mpr hdet)
      obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hne_top
      have hxM : x ∈ M := hx M hMmax
      have hyxM : y * x ∈ M := M.mul_mem_left y hxM
      have hyx1M : y * x + 1 ∈ M := hle (Ideal.subset_span (Set.mem_singleton _))
      have h1M : (1 : MonoidAlgebra (ZMod p) G) ∈ M := by
        have := M.sub_mem hyx1M hyxM
        simpa using this
      exact hMmax.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)
    · intro hu M hMmax
      by_contra hxM
      have hlt : M < M ⊔ Ideal.span ({x} : Set (MonoidAlgebra (ZMod p) G)) := by
        refine lt_of_le_of_ne le_sup_left ?_
        intro heq
        apply hxM
        have : x ∈ M ⊔ Ideal.span ({x} : Set (MonoidAlgebra (ZMod p) G)) :=
          Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
        rwa [← heq] at this
      have htop : M ⊔ Ideal.span ({x} : Set (MonoidAlgebra (ZMod p) G)) = ⊤ := by
        by_contra hne
        exact ne_of_lt hlt (hMmax.eq_of_le hne le_sup_left)
      have h1 : (1 : MonoidAlgebra (ZMod p) G) ∈ M ⊔ Ideal.span ({x} : Set (MonoidAlgebra (ZMod p) G)) := by
        rw [htop]; exact Submodule.mem_top
      rw [Submodule.mem_sup] at h1
      obtain ⟨m, hmM, r, hr, hmr⟩ := h1
      rw [Submodule.mem_span_singleton] at hr
      obtain ⟨y, rfl⟩ := hr
      rw [smul_eq_mul] at hmr
      have hm_eq : m = (-y) * x + 1 := by
        have : m + y * x = 1 := hmr
        calc m = (m + y * x) - y * x := by abel
          _ = 1 - y * x := by rw [this]
          _ = (-y) * x + 1 := by simp [sub_eq_add_neg, add_comm]
      have hunit : IsUnit m := by rw [hm_eq]; exact hu (-y)
      exact hMmax.ne_top (Ideal.eq_top_of_isUnit_mem M hmM hunit)
  rw [hjac]
  refine forall_congr' fun y => ?_
  exact isUnit_iff_regMat_det_ne_zero (y * x + 1)
