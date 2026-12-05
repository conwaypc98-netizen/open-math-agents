import OMAStatements.S_mo_242028

namespace OMA.S_mo_242028.Disproof

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

noncomputable section

private def bump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def bf : ℝ → ℝ := bump

private def dbf : ℝ → ℝ := deriv bf

private lemma bf_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) bf :=
  bump.contDiff

private lemma dbf_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) dbf := by
  have h1 : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ bf) :=
    bf_contDiff.fderiv_right (m := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have h2 : dbf = fun x => (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ bf x) := rfl
  rw [h2]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp h1

private lemma bf_eq_zero_eventually {x : ℝ} (hx : x ∉ Icc (-1 : ℝ) 1) :
    bf =ᶠ[𝓝 x] 0 := by
  have hts : tsupport bf = Icc (-1 : ℝ) 1 := by
    change tsupport (bump : ℝ → ℝ) = Icc (-1 : ℝ) 1
    rw [bump.tsupport_eq, Real.closedBall_eq_Icc]
    simp [bump]
  have hopen : IsOpen (tsupport bf)ᶜ := (isClosed_tsupport bf).isOpen_compl
  have hx' : x ∈ (tsupport bf)ᶜ := by simpa [hts] using hx
  filter_upwards [hopen.mem_nhds hx'] with y hy
  exact image_eq_zero_of_notMem_tsupport hy

private lemma bf_and_dbf_eq_zero {x : ℝ} (hx : x ∉ Icc (-1 : ℝ) 1) :
    bf x = 0 ∧ dbf x = 0 := by
  have hev := bf_eq_zero_eventually hx
  refine ⟨hev.eq_of_nhds, ?_⟩
  simpa [dbf] using hev.deriv_eq

private lemma exists_dbf_ne_zero : ∃ y₀ : ℝ, dbf y₀ ≠ 0 := by
  have hdiff : DifferentiableOn ℝ bf (Ioo (1 / 2 : ℝ) 1) :=
    (bf_contDiff.differentiable (by simp)).differentiableOn
  have hcont : ContinuousOn bf (Icc (1 / 2 : ℝ) 1) :=
    bump.continuous.continuousOn
  obtain ⟨y₀, _, hy₀⟩ := exists_deriv_eq_slope bf (by norm_num : (1 / 2 : ℝ) < 1) hcont hdiff
  refine ⟨y₀, ?_⟩
  have hb12 : bf (1 / 2 : ℝ) = 1 := by
    apply bump.one_of_mem_closedBall
    simp [bump, Metric.mem_closedBall]
  have hb1 : bf (1 : ℝ) = 0 := by
    apply bump.zero_of_le_dist
    simp [bump]
  change deriv bf y₀ ≠ 0
  rw [hy₀, hb1, hb12]
  norm_num

private def proj (i : Fin 2) : E 2 →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private def e0 : E 2 := EuclideanSpace.single 0 1
private def e1 : E 2 := EuclideanSpace.single 1 1

private def phi (p : E 2) : E 2 :=
  (-(bf (p 0) * dbf (p 1))) • e0 + (dbf (p 0) * bf (p 1)) • e1

private lemma phi_apply_zero (p : E 2) : (phi p) 0 = -(bf (p 0) * dbf (p 1)) := by
  simp [phi, e0, e1]

private lemma phi_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) phi := by
  have h0 : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : E 2 => bf (p 0)) :=
    bf_contDiff.comp (proj 0).contDiff
  have h1 : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : E 2 => bf (p 1)) :=
    bf_contDiff.comp (proj 1).contDiff
  have hd0 : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : E 2 => dbf (p 0)) :=
    dbf_contDiff.comp (proj 0).contDiff
  have hd1 : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : E 2 => dbf (p 1)) :=
    dbf_contDiff.comp (proj 1).contDiff
  exact ((h0.mul hd1).neg.smul contDiff_const).add ((hd0.mul h1).smul contDiff_const)

private lemma hasFDerivAt_phi (p : E 2) :
    HasFDerivAt phi
      ((-(bf (p 0) • (deriv dbf (p 1) • proj 1) +
          dbf (p 1) • (dbf (p 0) • proj 0))).smulRight e0 +
       (dbf (p 0) • (dbf (p 1) • proj 1) +
          bf (p 1) • (deriv dbf (p 0) • proj 0)).smulRight e1) p := by
  have hb_diff : Differentiable ℝ bf := bf_contDiff.differentiable (by simp)
  have hdb_diff : Differentiable ℝ dbf := dbf_contDiff.differentiable (by simp)
  have h0 : HasFDerivAt (fun q : E 2 => bf (q 0)) (dbf (p 0) • proj 0) p :=
    (hb_diff (p 0)).hasDerivAt.comp_hasFDerivAt p (proj 0).hasFDerivAt
  have h1 : HasFDerivAt (fun q : E 2 => bf (q 1)) (dbf (p 1) • proj 1) p :=
    (hb_diff (p 1)).hasDerivAt.comp_hasFDerivAt p (proj 1).hasFDerivAt
  have hd0 : HasFDerivAt (fun q : E 2 => dbf (q 0)) (deriv dbf (p 0) • proj 0) p :=
    (hdb_diff (p 0)).hasDerivAt.comp_hasFDerivAt p (proj 0).hasFDerivAt
  have hd1 : HasFDerivAt (fun q : E 2 => dbf (q 1)) (deriv dbf (p 1) • proj 1) p :=
    (hdb_diff (p 1)).hasDerivAt.comp_hasFDerivAt p (proj 1).hasFDerivAt
  have hm0 := (h0.mul hd1).neg
  have hm1 := hd0.mul h1
  have hs0 := hm0.smul_const e0
  have hs1 := hm1.smul_const e1
  exact hs0.add hs1

private lemma trace_fderiv_phi (p : E 2) :
    LinearMap.trace ℝ (E 2) (fderiv ℝ phi p).toLinearMap = 0 := by
  rw [(hasFDerivAt_phi p).fderiv]
  let B := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ B.toBasis, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    Fin.sum_univ_two]
  have hB0 : B.toBasis 0 = e0 := by
    ext i
    simp [B, e0, EuclideanSpace.basisFun_apply]
  have hB1 : B.toBasis 1 = e1 := by
    ext i
    simp [B, e1, EuclideanSpace.basisFun_apply]
  have hrepr : ∀ (x : E 2) (i : Fin 2), B.toBasis.repr x i = x i := fun x i => by
    simp [B, EuclideanSpace.basisFun_repr]
  rw [hrepr, hrepr, hB0, hB1]
  simp [proj, e0, e1]
  ring

private lemma exists_phi_ne_zero : ∃ p₀ : E 2, phi p₀ ≠ 0 := by
  obtain ⟨y₀, hy₀⟩ := exists_dbf_ne_zero
  refine ⟨y₀ • e1, ?_⟩
  intro h
  have h0 : (phi (y₀ • e1)) 0 = 0 := by rw [h]; rfl
  rw [phi_apply_zero] at h0
  have hp0 : (y₀ • e1) 0 = 0 := by simp [e1]
  have hp1 : (y₀ • e1) 1 = y₀ := by simp [e1]
  have hb0 : bf 0 = 1 := by
    apply bump.one_of_mem_closedBall
    simp [bump, Metric.mem_closedBall]
  rw [hp0, hp1, hb0, one_mul, neg_eq_zero] at h0
  exact hy₀ h0

private def shiftVec (m : ℕ) : E 2 := (3 * (m : ℝ)) • e0

private def phiM (m : ℕ) (p : E 2) : E 2 := phi (p - shiftVec m)

private def box (m : ℕ) : Set (E 2) :=
  {p : E 2 | p 0 ∈ Icc (3 * (m : ℝ) - 1) (3 * (m : ℝ) + 1) ∧ p 1 ∈ Icc (-1 : ℝ) 1}

private lemma isClosed_box (m : ℕ) : IsClosed (box m) := by
  have h0 : IsClosed {p : E 2 | p 0 ∈ Icc (3 * (m : ℝ) - 1) (3 * (m : ℝ) + 1)} :=
    isClosed_Icc.preimage (proj 0).continuous
  have h1 : IsClosed {p : E 2 | p 1 ∈ Icc (-1 : ℝ) 1} :=
    isClosed_Icc.preimage (proj 1).continuous
  exact h0.inter h1

private lemma isCompact_box (m : ℕ) : IsCompact (box m) := by
  refine (isCompact_closedBall (shiftVec m) 2).of_isClosed_subset (isClosed_box m) ?_
  intro p hp
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖p - shiftVec m‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : |(p - shiftVec m) 0| ≤ 1 := by
      have : (p - shiftVec m) 0 = p 0 - 3 * (m : ℝ) := by
        simp [shiftVec, e0]
      rw [this, abs_le]
      constructor <;> linarith [hp.1.1, hp.1.2]
    have h1 : |(p - shiftVec m) 1| ≤ 1 := by
      have : (p - shiftVec m) 1 = p 1 := by
        simp [shiftVec, e0]
      rw [this, abs_le]
      exact ⟨hp.2.1, hp.2.2⟩
    have hs0 : ‖(p - shiftVec m) 0‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg ((p - shiftVec m) 0)]
    have hs1 : ‖(p - shiftVec m) 1‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg ((p - shiftVec m) 1)]
    linarith
  nlinarith [norm_nonneg (p - shiftVec m)]

private lemma pairwise_disjoint_box : Pairwise fun m m' => Disjoint (box m) (box m') := by
  intro m m' hne
  rw [Set.disjoint_left]
  intro p hm hm'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (m : ℝ) + 1 ≤ (m' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hm.1.2, hm'.1.1]
  · have hle : (m' : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [hm'.1.2, hm.1.1]

private lemma phiM_eq_zero_of_notMem_box (m : ℕ) {p : E 2} (hp : p ∉ box m) :
    phiM m p = 0 := by
  have h0 : (p - shiftVec m) 0 = p 0 - 3 * (m : ℝ) := by
    simp [shiftVec, e0]
  have h1 : (p - shiftVec m) 1 = p 1 := by
    simp [shiftVec, e0]
  have hnot : (p - shiftVec m) 0 ∉ Icc (-1 : ℝ) 1 ∨ (p - shiftVec m) 1 ∉ Icc (-1 : ℝ) 1 := by
    by_contra h
    push Not at h
    apply hp
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · linarith [h.1.1, h0]
    · linarith [h.1.2, h0]
    · simpa [h1] using h.2
  rcases hnot with hx | hy
  · obtain ⟨hb, hdb⟩ := bf_and_dbf_eq_zero hx
    unfold phiM phi
    simp only [hb, hdb, zero_mul, neg_zero, zero_smul, add_zero]
  · obtain ⟨hb, hdb⟩ := bf_and_dbf_eq_zero hy
    unfold phiM phi
    simp only [hb, hdb, mul_zero, neg_zero, zero_smul, add_zero]

private lemma fderiv_phiM_eq_zero_of_notMem_box (m : ℕ) {p : E 2} (hp : p ∉ box m) :
    fderiv ℝ (phiM m) p = 0 := by
  have hopen : IsOpen (box m)ᶜ := (isClosed_box m).isOpen_compl
  have hev : phiM m =ᶠ[𝓝 p] 0 := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact phiM_eq_zero_of_notMem_box m hq
  simpa using hev.fderiv_eq

private lemma fderiv_phiM_eq (m : ℕ) (p : E 2) :
    fderiv ℝ (phiM m) p = fderiv ℝ phi (p - shiftVec m) := by
  have hdiff : DifferentiableAt ℝ phi (p - shiftVec m) :=
    (phi_contDiff.differentiable (by simp)).differentiableAt
  have hsub : HasFDerivAt (fun q : E 2 => q - shiftVec m)
      (ContinuousLinearMap.id ℝ (E 2)) p :=
    (hasFDerivAt_id p).sub_const (shiftVec m)
  have hfun : phiM m = phi ∘ fun q : E 2 => q - shiftVec m := rfl
  rw [hfun]
  simpa using (hdiff.hasFDerivAt.comp p hsub).fderiv

private lemma phiM_contDiff (m : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (phiM m) :=
  phi_contDiff.comp (contDiff_id.sub contDiff_const)

private lemma isTestField_phiM (m : ℕ) : IsTestField (Set.univ : Set (E 2)) (phiM m) := by
  refine ⟨phiM_contDiff m, ?_, subset_univ _, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_box m) ?_
    intro p hp
    by_contra hnot
    exact hp (phiM_eq_zero_of_notMem_box m hnot)
  · intro p
    rw [fderiv_phiM_eq]
    exact trace_fderiv_phi (p - shiftVec m)

private lemma memLp_phiM (m : ℕ) :
    MemLp (phiM m) 2 (volume.restrict (Set.univ : Set (E 2))) := by
  rw [Measure.restrict_univ]
  have hcont : Continuous (phiM m) := (phiM_contDiff m).continuous
  have hsupp : HasCompactSupport (phiM m) := (isTestField_phiM m).2.1
  exact hcont.memLp_of_hasCompactSupport hsupp

private lemma memLp_fderiv_phiM (m : ℕ) :
    MemLp (fderiv ℝ (phiM m)) 2 (volume.restrict (Set.univ : Set (E 2))) := by
  rw [Measure.restrict_univ]
  have hcont : Continuous (fderiv ℝ (phiM m)) :=
    ((phiM_contDiff m).fderiv_right (m := 0) (by simp)).continuous
  have hsupp : HasCompactSupport (fderiv ℝ (phiM m)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_box m) ?_
    intro p hp
    by_contra hnot
    exact hp (fderiv_phiM_eq_zero_of_notMem_box m hnot)
  exact hcont.memLp_of_hasCompactSupport hsupp

private def fL2 (m : ℕ) : FieldL2 (Set.univ : Set (E 2)) :=
  (memLp_phiM m).toLp (phiM m)

private def dfL2 (m : ℕ) : DerivativeL2 (Set.univ : Set (E 2)) :=
  (memLp_fderiv_phiM m).toLp (fderiv ℝ (phiM m))

private lemma mem_testGraphs (m : ℕ) :
    (fL2 m, dfL2 m) ∈ testGraphs (Set.univ : Set (E 2)) :=
  ⟨phiM m, isTestField_phiM m, (memLp_phiM m).coeFn_toLp, (memLp_fderiv_phiM m).coeFn_toLp⟩

private def fH (m : ℕ) : H (Set.univ : Set (E 2)) :=
  ⟨fL2 m, Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨(fL2 m, dfL2 m), mem_testGraphs m, rfl⟩)⟩

private def uSeq (m : ℕ) : V (Set.univ : Set (E 2)) :=
  ⟨(fH m, dfL2 m), Submodule.le_topologicalClosure _
    (Submodule.subset_span (mem_testGraphs m))⟩

private lemma norm_fL2_eq (m : ℕ) : ‖fL2 m‖ = ‖fL2 0‖ := by
  simp only [fL2, Lp.norm_toLp, Measure.restrict_univ]
  have hmp : MeasurePreserving (fun p : E 2 => p - shiftVec m) volume volume :=
    measurePreserving_sub_right volume (shiftVec m)
  have hm : phiM m = phi ∘ fun p : E 2 => p - shiftVec m := rfl
  have h0 : phiM 0 = phi := by
    funext p
    simp [phiM, shiftVec]
  rw [hm, h0]
  have h := eLpNorm_comp_measurePreserving (p := 2) phi_contDiff.continuous.aestronglyMeasurable hmp
  exact congrArg ENNReal.toReal h

private lemma norm_dfL2_eq (m : ℕ) : ‖dfL2 m‖ = ‖dfL2 0‖ := by
  simp only [dfL2, Lp.norm_toLp, Measure.restrict_univ]
  have hmp : MeasurePreserving (fun p : E 2 => p - shiftVec m) volume volume :=
    measurePreserving_sub_right volume (shiftVec m)
  have hcont : Continuous (fderiv ℝ phi) :=
    (phi_contDiff.fderiv_right (m := 0) (by simp)).continuous
  have hm : fderiv ℝ (phiM m) = (fderiv ℝ phi) ∘ (fun p : E 2 => p - shiftVec m) := by
    funext p
    exact fderiv_phiM_eq m p
  have h0 : fderiv ℝ (phiM 0) = fderiv ℝ phi := by
    funext p
    simp [fderiv_phiM_eq, shiftVec]
  rw [hm, h0]
  have h := eLpNorm_comp_measurePreserving (p := 2) hcont.aestronglyMeasurable hmp
  exact congrArg ENNReal.toReal h

private lemma norm_fL2_zero_pos : 0 < ‖fL2 0‖ := by
  by_contra hle
  push Not at hle
  have hzero : ‖fL2 0‖ = 0 := le_antisymm hle (norm_nonneg _)
  have hf0 : fL2 0 = 0 := norm_eq_zero.mp hzero
  have hae : phiM 0 =ᵐ[volume] 0 := by
    have h1 : (⇑(fL2 0) : E 2 → E 2) =ᵐ[volume] phiM 0 := by
      simpa [fL2, Measure.restrict_univ] using (memLp_phiM 0).coeFn_toLp
    have h2 : (⇑(fL2 0) : E 2 → E 2) =ᵐ[volume] 0 := by
      rw [hf0]
      simpa [Measure.restrict_univ] using (Lp.coeFn_zero (E 2) 2 (volume.restrict (Set.univ : Set (E 2))))
    exact h1.symm.trans h2
  have hphi0 : phi =ᵐ[volume] 0 := by
    have h : phiM 0 = phi := by funext p; simp [phiM, shiftVec]
    simpa [h] using hae
  have hmeas0 : volume {p : E 2 | phi p ≠ 0} = 0 := by
    simpa [Filter.EventuallyEq, ae_iff] using hphi0
  have hopen : IsOpen {p : E 2 | phi p ≠ 0} :=
    (isClosed_singleton.preimage phi_contDiff.continuous).isOpen_compl
  have hne : {p : E 2 | phi p ≠ 0}.Nonempty := exists_phi_ne_zero
  have hpos : 0 < volume {p : E 2 | phi p ≠ 0} := hopen.measure_pos volume hne
  exact (ne_of_gt hpos) hmeas0

private lemma norm_sum_toLp_sq_of_disjoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℕ → E 2 → F)
    (hcont : ∀ i, Continuous (g i))
    (hmem : ∀ i, MemLp (g i) 2 (volume.restrict (Set.univ : Set (E 2))))
    (hsupp : ∀ i p, p ∉ box i → g i p = 0)
    (σ : ℕ → ℝ) (hσ : ∀ i, |σ i| = 1)
    (idx : ℕ → ℕ) (hidx : Function.Injective idx) (N : ℕ) :
    ‖∑ i ∈ Finset.range N, σ i • (hmem (idx i)).toLp (g (idx i))‖ ^ 2 =
      ∑ i ∈ Finset.range N, ‖(hmem (idx i)).toLp (g (idx i))‖ ^ 2 := by
  let μ : Measure (E 2) := volume.restrict (Set.univ : Set (E 2))
  let S_lp : Lp F 2 μ := ∑ i ∈ Finset.range N, σ i • (hmem (idx i)).toLp (g (idx i))
  have hcoe_gen : ∀ s : Finset ℕ,
      (⇑(∑ i ∈ s, σ i • (hmem (idx i)).toLp (g (idx i))) : E 2 → F) =ᵐ[μ]
        fun p => ∑ i ∈ s, σ i • g (idx i) p := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero F 2 μ
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      have hadd := Lp.coeFn_add (σ a • (hmem (idx a)).toLp (g (idx a)))
        (∑ i ∈ s, σ i • (hmem (idx i)).toLp (g (idx i)))
      have hsmul : (⇑(σ a • (hmem (idx a)).toLp (g (idx a))) : E 2 → F) =ᵐ[μ]
          fun p => σ a • g (idx a) p :=
        (Lp.coeFn_smul (σ a) ((hmem (idx a)).toLp (g (idx a)))).trans
          (((hmem (idx a)).coeFn_toLp).mono fun p hp => by
            change σ a • (⇑((hmem (idx a)).toLp (g (idx a)))) p = σ a • g (idx a) p
            rw [hp])
      filter_upwards [hadd, hsmul, ih] with p hp1 hp2 hp3
      change (⇑(σ a • (hmem (idx a)).toLp (g (idx a)) +
          ∑ i ∈ s, σ i • (hmem (idx i)).toLp (g (idx i)))) p =
        ∑ i ∈ Finset.cons a s ha, σ i • g (idx i) p
      rw [hp1, Pi.add_apply, hp2, hp3, Finset.sum_cons]
  have hcoe : (⇑S_lp : E 2 → F) =ᵐ[μ] fun p => ∑ i ∈ Finset.range N, σ i • g (idx i) p :=
    hcoe_gen (Finset.range N)
  have hpt : ∀ p : E 2,
      ‖∑ i ∈ Finset.range N, σ i • g (idx i) p‖ₑ ^ (2 : ℝ) =
        ∑ i ∈ Finset.range N, ‖g (idx i) p‖ₑ ^ (2 : ℝ) := by
    intro p
    by_cases hex : ∃ j ∈ Finset.range N, p ∈ box (idx j)
    · rcases hex with ⟨j, hj, hpj⟩
      have hother : ∀ i ∈ Finset.range N, i ≠ j → g (idx i) p = 0 := by
        intro i _ hij
        apply hsupp (idx i) p
        intro hpi
        exact Set.disjoint_left.mp (pairwise_disjoint_box (hidx.ne hij)) hpi hpj
      rw [Finset.sum_eq_single j (fun i hi hij => by simp [hother i hi hij]) (fun h => absurd hj h)]
      rw [Finset.sum_eq_single j (fun i hi hij => by simp [hother i hi hij]) (fun h => absurd hj h)]
      rw [enorm_smul, Real.enorm_eq_ofReal_abs, hσ j, ENNReal.ofReal_one, one_mul]
    · push Not at hex
      have hall : ∀ i ∈ Finset.range N, g (idx i) p = 0 :=
        fun i hi => hsupp (idx i) p (hex i hi)
      rw [Finset.sum_eq_zero (fun i hi => by simp [hall i hi])]
      rw [Finset.sum_eq_zero (fun i hi => by simp [hall i hi])]
      simp
  have hlint : ∫⁻ p, ‖S_lp p‖ₑ ^ (2 : ℝ) ∂μ =
      ∑ i ∈ Finset.range N, ∫⁻ p, ‖g (idx i) p‖ₑ ^ (2 : ℝ) ∂μ := by
    calc ∫⁻ p, ‖S_lp p‖ₑ ^ (2 : ℝ) ∂μ
        = ∫⁻ p, ‖∑ i ∈ Finset.range N, σ i • g (idx i) p‖ₑ ^ (2 : ℝ) ∂μ :=
          lintegral_congr_ae (hcoe.mono fun p hp => by dsimp only; rw [hp])
      _ = ∫⁻ p, ∑ i ∈ Finset.range N, ‖g (idx i) p‖ₑ ^ (2 : ℝ) ∂μ :=
          lintegral_congr hpt
      _ = ∑ i ∈ Finset.range N, ∫⁻ p, ‖g (idx i) p‖ₑ ^ (2 : ℝ) ∂μ :=
          lintegral_finsetSum (Finset.range N) fun i _ =>
            (hcont (idx i)).enorm.measurable.pow_const (2 : ℝ)
  have h_eLp_sq : ∀ (f : Lp F 2 μ),
      (‖f‖ : ℝ) ^ 2 = (∫⁻ p, ‖f p‖ₑ ^ (2 : ℝ) ∂μ).toReal := by
    intro f
    have hnorm : ‖f‖ = (eLpNorm f 2 μ).toReal := Lp.norm_def f
    have heq : eLpNorm f 2 μ = (∫⁻ p, ‖f p‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
      simpa using eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (f := (⇑f : E 2 → F)) (μ := μ)
    rw [hnorm, heq, ← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  have hfin : ∀ i ∈ Finset.range N, ∫⁻ p, ‖g (idx i) p‖ₑ ^ (2 : ℝ) ∂μ ≠ ⊤ := by
    intro i _
    have hlt := (hmem (idx i)).eLpNorm_lt_top
    have heq : eLpNorm (g (idx i)) 2 μ = (∫⁻ p, ‖g (idx i) p‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
      simpa using eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (f := g (idx i)) (μ := μ)
    rw [heq] at hlt
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hlt
    exact lt_irrefl _ hlt
  have hterm : ∀ i ∈ Finset.range N,
      ‖(hmem (idx i)).toLp (g (idx i))‖ ^ 2 = (∫⁻ p, ‖g (idx i) p‖ₑ ^ (2 : ℝ) ∂μ).toReal := by
    intro i _
    rw [h_eLp_sq]
    congr 1
    exact lintegral_congr_ae (((hmem (idx i)).coeFn_toLp).mono fun p hp => by dsimp only; rw [hp])
  change ‖S_lp‖ ^ 2 = _
  rw [h_eLp_sq S_lp, hlint, ENNReal.toReal_sum hfin]
  exact Finset.sum_congr rfl fun i hi => (hterm i hi).symm

private lemma tendsto_const_div_sqrt (a : ℝ) :
    Tendsto (fun N : ℕ => a / Real.sqrt ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun N : ℕ => Real.sqrt ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp h1
  exact tendsto_const_nhds.div_atTop h2

private lemma tendsto_avg_uSeq_zero
    (idx : ℕ → ℕ) (hidx : Function.Injective idx)
    (σ : ℕ → ℝ) (hσ : ∀ i, |σ i| = 1) :
    Tendsto (fun N : ℕ =>
        (((N + 1 : ℕ) : ℝ)⁻¹) • ∑ i ∈ Finset.range (N + 1), σ i • uSeq (idx i))
      atTop (𝓝 0) := by
  let z : ℕ → V (Set.univ : Set (E 2)) :=
    fun N => (((N + 1 : ℕ) : ℝ)⁻¹) • ∑ i ∈ Finset.range (N + 1), σ i • uSeq (idx i)
  have hz1 : Tendsto (fun N => (z N).1.1.1) atTop (𝓝 (0 : FieldL2 (Set.univ : Set (E 2)))) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : (fun N => ‖(z N).1.1.1‖) =
        fun N => ‖fL2 0‖ / Real.sqrt ((N + 1 : ℕ) : ℝ) := by
      funext N
      have hval : (z N).1.1.1 =
          (((N + 1 : ℕ) : ℝ)⁻¹) • ∑ i ∈ Finset.range (N + 1), σ i • fL2 (idx i) := by
        simp only [z, Submodule.coe_smul_of_tower, Prod.smul_fst,
          AddSubmonoidClass.coe_finsetSum, Prod.fst_sum, uSeq, fH]
      rw [hval, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have hsq : ‖∑ i ∈ Finset.range (N + 1), σ i • fL2 (idx i)‖ ^ 2 =
          (Real.sqrt ((N + 1 : ℕ) : ℝ) * ‖fL2 0‖) ^ 2 := by
        have h := norm_sum_toLp_sq_of_disjoint phiM (fun m => (phiM_contDiff m).continuous)
          memLp_phiM (fun m _ hp => phiM_eq_zero_of_notMem_box m hp) σ hσ idx hidx (N + 1)
        change ‖∑ i ∈ Finset.range (N + 1), σ i • (memLp_phiM (idx i)).toLp (phiM (idx i))‖ ^ 2 = _
        rw [h]
        have hnorm : ∀ i, ‖(memLp_phiM i).toLp (phiM i)‖ = ‖fL2 0‖ := norm_fL2_eq
        calc ∑ i ∈ Finset.range (N + 1), ‖(memLp_phiM (idx i)).toLp (phiM (idx i))‖ ^ 2
            = ∑ _i ∈ Finset.range (N + 1), ‖fL2 0‖ ^ 2 :=
              Finset.sum_congr rfl fun i _ => by rw [hnorm (idx i)]
          _ = ((N + 1 : ℕ) : ℝ) * ‖fL2 0‖ ^ 2 := by simp
          _ = (Real.sqrt ((N + 1 : ℕ) : ℝ) * ‖fL2 0‖) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hsum_norm : ‖∑ i ∈ Finset.range (N + 1), σ i • fL2 (idx i)‖ =
          Real.sqrt ((N + 1 : ℕ) : ℝ) * ‖fL2 0‖ := by
        nlinarith [norm_nonneg (∑ i ∈ Finset.range (N + 1), σ i • fL2 (idx i)),
          mul_nonneg (Real.sqrt_nonneg ((N + 1 : ℕ) : ℝ)) (norm_nonneg (fL2 0))]
      rw [hsum_norm]
      have hpos : (0 : ℝ) < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      field_simp [hpos.ne']
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hnorm_eq]
    exact tendsto_const_div_sqrt ‖fL2 0‖
  have hz2 : Tendsto (fun N => (z N).1.2) atTop (𝓝 (0 : DerivativeL2 (Set.univ : Set (E 2)))) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : (fun N => ‖(z N).1.2‖) =
        fun N => ‖dfL2 0‖ / Real.sqrt ((N + 1 : ℕ) : ℝ) := by
      funext N
      have hval : (z N).1.2 =
          (((N + 1 : ℕ) : ℝ)⁻¹) • ∑ i ∈ Finset.range (N + 1), σ i • dfL2 (idx i) := by
        simp only [z, Submodule.coe_smul_of_tower, Prod.smul_snd,
          AddSubmonoidClass.coe_finsetSum, Prod.snd_sum, uSeq]
      rw [hval, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have hsq : ‖∑ i ∈ Finset.range (N + 1), σ i • dfL2 (idx i)‖ ^ 2 =
          (Real.sqrt ((N + 1 : ℕ) : ℝ) * ‖dfL2 0‖) ^ 2 := by
        have h := norm_sum_toLp_sq_of_disjoint (fun m => fderiv ℝ (phiM m))
          (fun m => ((phiM_contDiff m).fderiv_right (m := 0) (by simp)).continuous)
          memLp_fderiv_phiM (fun m _ hp => fderiv_phiM_eq_zero_of_notMem_box m hp)
          σ hσ idx hidx (N + 1)
        change ‖∑ i ∈ Finset.range (N + 1),
          σ i • (memLp_fderiv_phiM (idx i)).toLp (fderiv ℝ (phiM (idx i)))‖ ^ 2 = _
        rw [h]
        have hnorm : ∀ i, ‖(memLp_fderiv_phiM i).toLp (fderiv ℝ (phiM i))‖ = ‖dfL2 0‖ := norm_dfL2_eq
        calc ∑ i ∈ Finset.range (N + 1),
              ‖(memLp_fderiv_phiM (idx i)).toLp (fderiv ℝ (phiM (idx i)))‖ ^ 2
            = ∑ _i ∈ Finset.range (N + 1), ‖dfL2 0‖ ^ 2 :=
              Finset.sum_congr rfl fun i _ => by rw [hnorm (idx i)]
          _ = ((N + 1 : ℕ) : ℝ) * ‖dfL2 0‖ ^ 2 := by simp
          _ = (Real.sqrt ((N + 1 : ℕ) : ℝ) * ‖dfL2 0‖) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hsum_norm : ‖∑ i ∈ Finset.range (N + 1), σ i • dfL2 (idx i)‖ =
          Real.sqrt ((N + 1 : ℕ) : ℝ) * ‖dfL2 0‖ := by
        nlinarith [norm_nonneg (∑ i ∈ Finset.range (N + 1), σ i • dfL2 (idx i)),
          mul_nonneg (Real.sqrt_nonneg ((N + 1 : ℕ) : ℝ)) (norm_nonneg (dfL2 0))]
      rw [hsum_norm]
      have hpos : (0 : ℝ) < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      field_simp [hpos.ne']
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hnorm_eq]
    exact tendsto_const_div_sqrt ‖dfL2 0‖
  have hz1' : Tendsto (fun N => (z N).1.1) atTop (𝓝 (0 : H (Set.univ : Set (E 2)))) :=
    tendsto_subtype_rng.mpr hz1
  have hz_prod : Tendsto (fun N => (z N).1) atTop
      (𝓝 ((0 : H (Set.univ : Set (E 2))), (0 : DerivativeL2 (Set.univ : Set (E 2))))) :=
    hz1'.prodMk_nhds hz2
  exact tendsto_subtype_rng.mpr hz_prod

private lemma tendsto_weak_zero_of_avg_tendsto
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (u : ℕ → X)
    (havg : ∀ (idx : ℕ → ℕ), Function.Injective idx →
      ∀ (σ : ℕ → ℝ), (∀ i, |σ i| = 1) →
      Tendsto (fun N : ℕ =>
          (((N + 1 : ℕ) : ℝ)⁻¹) • ∑ i ∈ Finset.range (N + 1), σ i • u (idx i))
        atTop (𝓝 0))
    (ℓ : X →L[ℝ] ℝ) :
    Tendsto (fun m => ℓ (u m)) atTop (𝓝 (ℓ 0)) := by
  rw [map_zero]
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  have hstep : ∀ k : ℕ, ∃ m ≥ k, ε ≤ |ℓ (u m)| := by
    intro k
    obtain ⟨m, hm, hdist⟩ := hfreq k
    exact ⟨m, hm, by simpa [Real.dist_eq] using hdist⟩
  let idx : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0))
    (fun _ prev => Classical.choose (hstep (prev + 1)))
  have hidx_mono : StrictMono idx := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    have h := (Classical.choose_spec (hstep (idx i + 1))).1
    exact Nat.lt_of_succ_le h
  have hidx_ge : ∀ i : ℕ, ε ≤ |ℓ (u (idx i))| := by
    intro i
    cases i with
    | zero => exact (Classical.choose_spec (hstep 0)).2
    | succ i => exact (Classical.choose_spec (hstep (idx i + 1))).2
  let σ : ℕ → ℝ := fun i => if 0 ≤ ℓ (u (idx i)) then 1 else -1
  have hσ_abs : ∀ i, |σ i| = 1 := by
    intro i; dsimp [σ]; split_ifs <;> norm_num
  have hσ_mul : ∀ i, σ i * ℓ (u (idx i)) = |ℓ (u (idx i))| := by
    intro i; dsimp [σ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [neg_one_mul, abs_of_neg h]
  have hz := havg idx hidx_mono.injective σ hσ_abs
  have hℓz : Tendsto (fun N : ℕ =>
      ℓ ((((N + 1 : ℕ) : ℝ)⁻¹) • ∑ i ∈ Finset.range (N + 1), σ i • u (idx i)))
      atTop (𝓝 0) := by
    have h := (ℓ.continuous.tendsto 0).comp hz
    rw [map_zero] at h
    exact h
  have hge : ∀ N : ℕ, ε ≤
      ℓ ((((N + 1 : ℕ) : ℝ)⁻¹) • ∑ i ∈ Finset.range (N + 1), σ i • u (idx i)) := by
    intro N
    rw [map_smul, map_sum]
    have hsum : ∑ i ∈ Finset.range (N + 1), ℓ (σ i • u (idx i)) =
        ∑ i ∈ Finset.range (N + 1), |ℓ (u (idx i))| :=
      Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, hσ_mul]
    rw [hsum, smul_eq_mul]
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hsum_ge : ((N + 1 : ℕ) : ℝ) * ε ≤ ∑ i ∈ Finset.range (N + 1), |ℓ (u (idx i))| := by
      calc ((N + 1 : ℕ) : ℝ) * ε = ∑ _i ∈ Finset.range (N + 1), ε := by simp
        _ ≤ ∑ i ∈ Finset.range (N + 1), |ℓ (u (idx i))| :=
            Finset.sum_le_sum fun i _ => hidx_ge i
    calc ε = (((N + 1 : ℕ) : ℝ)⁻¹) * (((N + 1 : ℕ) : ℝ) * ε) := by
            field_simp [hpos.ne']
      _ ≤ (((N + 1 : ℕ) : ℝ)⁻¹) * ∑ i ∈ Finset.range (N + 1), |ℓ (u (idx i))| :=
            mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hpos.le)
  have hle0 : ε ≤ 0 := ge_of_tendsto' hℓz hge
  linarith

private lemma tendsto_weak_zero (ℓ : V (Set.univ : Set (E 2)) →L[ℝ] ℝ) :
    Tendsto (fun m => ℓ (uSeq m)) atTop (𝓝 (ℓ 0)) :=
  tendsto_weak_zero_of_avg_tendsto uSeq tendsto_avg_uSeq_zero ℓ

end

end OMA.S_mo_242028.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242028.main) := by
  intro hmain
  have hfront : OMA.S_mo_242028.HasContDiffFrontier (Set.univ : Set (OMA.S_mo_242028.E 2)) 2 := by
    intro x hx
    simp [frontier_univ] at hx
  obtain ⟨s, _, hconv⟩ :=
    hmain 2 Set.univ 2 isOpen_univ le_rfl hfront
      OMA.S_mo_242028.Disproof.uSeq 0 OMA.S_mo_242028.Disproof.tendsto_weak_zero
  have hconv' : Filter.Tendsto (fun m => (OMA.S_mo_242028.Disproof.uSeq (s m)).1.1.1)
      Filter.atTop (nhds (0 : OMA.S_mo_242028.FieldL2 (Set.univ : Set (OMA.S_mo_242028.E 2)))) :=
    tendsto_subtype_rng.mp hconv
  have hnorm := hconv'.norm
  have hconst : (fun m => ‖(OMA.S_mo_242028.Disproof.uSeq (s m)).1.1.1‖) =
      fun _ => ‖OMA.S_mo_242028.Disproof.fL2 0‖ := by
    funext m
    exact OMA.S_mo_242028.Disproof.norm_fL2_eq (s m)
  rw [hconst] at hnorm
  have heq : ‖OMA.S_mo_242028.Disproof.fL2 0‖ = 0 := by
    have h := tendsto_nhds_unique hnorm tendsto_const_nhds
    exact (norm_zero.symm.trans h).symm
  exact (ne_of_gt OMA.S_mo_242028.Disproof.norm_fL2_zero_pos) heq
