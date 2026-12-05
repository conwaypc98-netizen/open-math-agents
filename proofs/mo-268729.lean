import OMAStatements.S_mo_268729
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm

-- Problem: Order of independent random variables
-- Upstream: formal-conjectures statements/mo-268729.lean:0 (declaration OMA.S_mo_268729.main)
-- Credit: @conwaypc98-netizen (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory
open scoped ENNReal BigOperators

namespace OMA.MO268729

open OMA.S_mo_268729

private lemma measurableSet_orderEvent (pi : Ranking) :
    MeasurableSet (orderEvent pi) := by
  have h1 : MeasurableSet {x : Fin 3 → ℝ | x (pi 0) < x (pi 1)} :=
    measurableSet_lt (measurable_pi_apply (pi 0)) (measurable_pi_apply (pi 1))
  have h2 : MeasurableSet {x : Fin 3 → ℝ | x (pi 1) < x (pi 2)} :=
    measurableSet_lt (measurable_pi_apply (pi 1)) (measurable_pi_apply (pi 2))
  exact h1.inter h2

private lemma isProbabilityMeasure_sum_dirac {ι : Type*} [Fintype ι]
    (s : ι → ℝ) (w : ι → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) :
    IsProbabilityMeasure (∑ j : ι, ENNReal.ofReal (w j) • Measure.dirac (s j)) := by
  refine ⟨?_⟩
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw0 j), hw1, ENNReal.ofReal_one]

private lemma pi_indicator_one {n : ℕ} (t : Fin n → Set ℝ) (x : Fin n → ℝ) :
    (Set.univ.pi t).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) x =
      ∏ i : Fin n, (t i).indicator (1 : ℝ → ℝ≥0∞) (x i) := by
  classical
  by_cases hx : x ∈ Set.univ.pi t
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    symm
    apply Finset.prod_eq_one
    intro i _
    rw [Set.indicator_of_mem (hx i (Set.mem_univ i)), Pi.one_apply]
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_univ_pi, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Set.indicator_of_notMem hi]

private lemma pi_sum_dirac_eq {ι : Type*} [Fintype ι]
    (s : Fin 3 → ι → ℝ) (w : Fin 3 → ι → ℝ)
    (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i, ∑ j, w i j = 1) :
    Measure.pi (fun i => ∑ j : ι, ENNReal.ofReal (w i j) • Measure.dirac (s i j)) =
      ∑ a : Fin 3 → ι, (∏ i : Fin 3, ENNReal.ofReal (w i (a i))) •
        Measure.dirac (fun i => s i (a i)) := by
  have : ∀ i, IsProbabilityMeasure (∑ j : ι, ENNReal.ofReal (w i j) • Measure.dirac (s i j)) :=
    fun i => isProbabilityMeasure_sum_dirac (s i) (w i) (hw0 i) (hw1 i)
  refine Measure.pi_eq (fun t ht => ?_)
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.univ_pi ht)]
  trans ∑ a : Fin 3 → ι, ∏ i : Fin 3,
      (ENNReal.ofReal (w i (a i)) * (t i).indicator (1 : ℝ → ℝ≥0∞) (s i (a i)))
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [pi_indicator_one t (fun i => s i (a i)), ← Finset.prod_mul_distrib]
  · rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.prod_congr rfl (fun i _ => ?_))
    rw [Measure.dirac_apply' _ (ht i)]

private lemma pi_sum_dirac_orderEvent {ι : Type*} [Fintype ι]
    (s : Fin 3 → ι → ℝ) (w : Fin 3 → ι → ℝ)
    (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i, ∑ j, w i j = 1)
    (pi : Ranking) :
    Measure.pi (fun i => ∑ j : ι, ENNReal.ofReal (w i j) • Measure.dirac (s i j))
      (orderEvent pi) =
      ENNReal.ofReal (∑ a : Fin 3 → ι,
        if s (pi 0) (a (pi 0)) < s (pi 1) (a (pi 1)) ∧
           s (pi 1) (a (pi 1)) < s (pi 2) (a (pi 2))
        then ∏ i : Fin 3, w i (a i) else 0) := by
  classical
  rw [pi_sum_dirac_eq s w hw0 hw1]
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_orderEvent pi)]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : s (pi 0) (a (pi 0)) < s (pi 1) (a (pi 1)) ∧
                 s (pi 1) (a (pi 1)) < s (pi 2) (a (pi 2))
    · have hmem : (fun i => s i (a i)) ∈ orderEvent pi := h
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, if_pos h,
        ENNReal.ofReal_prod_of_nonneg (fun i _ => hw0 i (a i))]
    · have hnot : (fun i => s i (a i)) ∉ orderEvent pi := h
      rw [Set.indicator_of_notMem hnot, mul_zero, if_neg h, ENNReal.ofReal_zero]
  · intro a _
    split_ifs
    · exact Finset.prod_nonneg (fun i _ => hw0 i (a i))
    · exact le_rfl

private lemma integral_mem_convexHull_aux :
    ∀ (d : ℕ) {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
      {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (_ : Module.finrank ℝ V ≤ d)
      {F : α → V} (_ : Integrable F ν),
      ∫ t, F t ∂ν ∈ convexHull ℝ (Set.range F)
  | 0, α, _, ν, hν, V, _, _, _, hd, F, _ => by
    have h0 : Module.finrank ℝ V = 0 := Nat.le_zero.mp hd
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp h0
    have hne : Nonempty α := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h1 : ν Set.univ = 1 := IsProbabilityMeasure.measure_univ
      rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
      exact zero_ne_one h1
    obtain ⟨t₀⟩ := hne
    have heq : ∫ t, F t ∂ν = F t₀ := Subsingleton.elim _ _
    rw [heq]
    exact subset_convexHull ℝ (Set.range F) ⟨t₀, rfl⟩
  | d + 1, α, _, ν, hν, V, _, _, _, hd, F, hF => by
    have : CompleteSpace V := FiniteDimensional.complete ℝ V
    have hne : Nonempty α := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h1 : ν Set.univ = 1 := IsProbabilityMeasure.measure_univ
      rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
      exact zero_ne_one h1
    have reduce : ∀ (W : Submodule ℝ V) (_ : W ≠ ⊤) (p₀ : V) (F' : α → V)
        (_ : Integrable F' ν) (_ : ∀ t, F' t - p₀ ∈ W),
        ∫ t, F' t ∂ν ∈ convexHull ℝ (Set.range F') := by
      intro W hW p₀ F' hF' hmem
      have hfin : Module.finrank ℝ W ≤ d :=
        Nat.lt_succ_iff.mp (lt_of_lt_of_le (Submodule.finrank_lt hW) hd)
      let G : α → W := fun t => ⟨F' t - p₀, hmem t⟩
      have hsub_int : Integrable (fun t => F' t - p₀) ν := hF'.sub (integrable_const p₀)
      have hG_int : Integrable G ν := by
        refine ⟨(Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff).mp hsub_int.1, ?_⟩
        rw [hasFiniteIntegral_iff_norm]
        exact (hasFiniteIntegral_iff_norm _).mp hsub_int.2
      have hG_mem : ∫ t, G t ∂ν ∈ convexHull ℝ (Set.range G) :=
        integral_mem_convexHull_aux d ν hfin hG_int
      let φ : W →ᵃ[ℝ] V :=
        { toFun := fun w => (w : V) + p₀
          linear := W.subtype
          map_vadd' := fun p v => by
            change ((v + p : W) : V) + p₀ = (v : V) + ((p : V) + p₀)
            simp [add_assoc] }
      have himg : φ (∫ t, G t ∂ν) ∈ convexHull ℝ (φ '' Set.range G) := by
        rw [← AffineMap.image_convexHull]
        exact Set.mem_image_of_mem φ hG_mem
      have hrange_eq : φ '' Set.range G = Set.range F' := by
        ext x
        simp only [Set.mem_image, Set.mem_range, φ, G]
        constructor
        · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
          exact ⟨t, (sub_add_cancel (F' t) p₀).symm⟩
        · rintro ⟨t, rfl⟩
          exact ⟨⟨F' t - p₀, hmem t⟩, ⟨t, rfl⟩, sub_add_cancel (F' t) p₀⟩
      have hval : φ (∫ t, G t ∂ν) = ∫ t, F' t ∂ν := by
        change ((∫ t, G t ∂ν : W) : V) + p₀ = ∫ t, F' t ∂ν
        have hcomp : ((∫ t, G t ∂ν : W) : V) = ∫ t, (G t : V) ∂ν :=
          (W.subtypeₗᵢ.integral_comp_comm G).symm
        rw [hcomp]
        have hsub : ∫ t, (G t : V) ∂ν = (∫ t, F' t ∂ν) - p₀ := by
          change ∫ t, (F' t - p₀) ∂ν = (∫ t, F' t ∂ν) - p₀
          rw [integral_sub hF' (integrable_const p₀), integral_const]
          simp [Measure.real, IsProbabilityMeasure.measure_univ]
        rw [hsub, sub_add_cancel]
      rwa [hrange_eq, hval] at himg
    by_cases hspan : affineSpan ℝ (convexHull ℝ (Set.range F)) = ⊤
    · by_contra hv
      set C := convexHull ℝ (Set.range F)
      set v := ∫ t, F t ∂ν
      have hC_conv : Convex ℝ C := convex_convexHull ℝ (Set.range F)
      have hint : (interior C).Nonempty :=
        hC_conv.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
      have hdisj : Disjoint (interior C) {v} := by
        rw [Set.disjoint_singleton_right]
        intro hmem
        exact hv (interior_subset hmem)
      obtain ⟨f, u, hf0, hle, hge⟩ :=
        geometric_hahn_banach_of_nonempty_interior hC_conv (convex_singleton v) hdisj hint
          (Set.singleton_nonempty v)
      have hle_v : ∀ t, f (F t) ≤ f v := fun t =>
        le_trans (hle (F t) (subset_convexHull ℝ (Set.range F) ⟨t, rfl⟩))
          (hge v (Set.mem_singleton v))
      have hg_int : Integrable (fun t => f v - f (F t)) ν :=
        (integrable_const (f v)).sub (f.integrable_comp hF)
      have hg_zero : ∫ t, (f v - f (F t)) ∂ν = 0 := by
        rw [integral_sub (integrable_const (f v)) (f.integrable_comp hF),
          integral_const, f.integral_comp_comm hF]
        simp [Measure.real, IsProbabilityMeasure.measure_univ, v]
      have hae : (fun t => f v - f (F t)) =ᵐ[ν] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun t => sub_nonneg.mpr (hle_v t)) hg_int).mp hg_zero
      have hae_eq : ∀ᵐ t ∂ν, f (F t) = f v := by
        filter_upwards [hae] with t ht
        linarith [show f v - f (F t) = 0 from ht]
      obtain ⟨t₀, ht₀⟩ := hae_eq.exists
      classical
      let F' : α → V := fun t => if f (F t) = f v then F t else F t₀
      have hF'_ae : F' =ᵐ[ν] F := by
        filter_upwards [hae_eq] with t ht
        simp [F', ht]
      have hF'_int : Integrable F' ν := hF.congr hF'_ae.symm
      have hF'_val : ∫ t, F' t ∂ν = v := integral_congr_ae hF'_ae
      have hW_ne : LinearMap.ker f.toLinearMap ≠ ⊤ := by
        intro htop
        apply hf0
        ext x
        have hx : x ∈ LinearMap.ker f.toLinearMap := by rw [htop]; trivial
        simpa using hx
      have hF'_mem : ∀ t, F' t - F t₀ ∈ LinearMap.ker f.toLinearMap := by
        intro t
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
        dsimp only [F']
        split_ifs with h
        · rw [h, ht₀, sub_self]
        · rw [sub_self]
      have hv_mem : ∫ t, F' t ∂ν ∈ convexHull ℝ (Set.range F') :=
        reduce (LinearMap.ker f.toLinearMap) hW_ne (F t₀) F' hF'_int hF'_mem
      have hsub_range : Set.range F' ⊆ Set.range F := by
        rintro _ ⟨t, rfl⟩
        dsimp only [F']
        split_ifs
        · exact ⟨t, rfl⟩
        · exact ⟨t₀, rfl⟩
      rw [hF'_val] at hv_mem
      exact hv (convexHull_mono hsub_range hv_mem)
    · obtain ⟨t₀⟩ := hne
      let A := affineSpan ℝ (convexHull ℝ (Set.range F))
      have ht₀_mem : F t₀ ∈ A :=
        subset_affineSpan ℝ _ (subset_convexHull ℝ (Set.range F) ⟨t₀, rfl⟩)
      have hW_ne : A.direction ≠ ⊤ := by
        intro htop
        apply hspan
        ext x
        simp only [AffineSubspace.mem_top, iff_true]
        have hx : x -ᵥ F t₀ ∈ A.direction := by rw [htop]; trivial
        have hmem_x := AffineSubspace.vadd_mem_of_mem_direction hx ht₀_mem
        rw [vsub_vadd] at hmem_x
        exact hmem_x
      have hmem : ∀ t, F t - F t₀ ∈ A.direction := fun t =>
        AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ _ (subset_convexHull ℝ (Set.range F) ⟨t, rfl⟩)) ht₀_mem
      exact reduce A.direction hW_ne (F t₀) F hF hmem

private lemma integral_mem_convexHull {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : α → V} (hF : Integrable F ν) :
    ∫ t, F t ∂ν ∈ convexHull ℝ (Set.range F) :=
  integral_mem_convexHull_aux (Module.finrank ℝ V) ν le_rfl hF

private lemma measure_pi_orderEvent_eq_lintegral (μ : Fin 3 → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i₀ : Fin 3) (pi : Ranking) :
    Measure.pi μ (orderEvent pi) =
      ∫⁻ t, Measure.pi (fun j : Fin 2 => μ (i₀.succAbove j))
        {y : Fin 2 → ℝ | i₀.insertNth t y ∈ orderEvent pi} ∂(μ i₀) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i₀
  have hmp := measurePreserving_piFinSuccAbove μ i₀
  have hS : MeasurableSet (e.symm ⁻¹' orderEvent pi) :=
    e.symm.measurable (measurableSet_orderEvent pi)
  have hpre : e ⁻¹' (e.symm ⁻¹' orderEvent pi) = orderEvent pi := by
    ext x
    simp
  conv_lhs => rw [← hpre, hmp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply hS]
  rfl

private lemma replace_one_marginal (μ : Fin 3 → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i₀ : Fin 3) :
    ∃ (s : Fin 7 → ℝ) (w : Fin 7 → ℝ),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      ∀ pi : Ranking,
        Measure.pi (Function.update μ i₀
          (∑ k : Fin 7, ENNReal.ofReal (w k) • Measure.dirac (s k))) (orderEvent pi) =
        Measure.pi μ (orderEvent pi) := by
  classical
  let μ_rest : Measure (Fin 2 → ℝ) := Measure.pi (fun j : Fin 2 => μ (i₀.succAbove j))
  let g : Ranking → ℝ → ℝ≥0∞ := fun pi t =>
    μ_rest {y : Fin 2 → ℝ | i₀.insertNth t y ∈ orderEvent pi}
  have hg_meas : ∀ pi, Measurable (g pi) := by
    intro pi
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i₀
    have hS : MeasurableSet (e.symm ⁻¹' orderEvent pi) :=
      e.symm.measurable (measurableSet_orderEvent pi)
    exact measurable_measure_prodMk_left (ν := μ_rest) hS
  have hg_le_one : ∀ pi t, g pi t ≤ 1 := by
    intro pi t
    calc g pi t ≤ μ_rest Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := IsProbabilityMeasure.measure_univ
  have hg_lt_top : ∀ pi t, g pi t < ⊤ := fun pi t =>
    lt_of_le_of_lt (hg_le_one pi t) ENNReal.one_lt_top
  let F : ℝ → (Ranking → ℝ) := fun t pi => (g pi t).toReal
  have hF_meas : Measurable F := by
    refine measurable_pi_lambda _ (fun pi => (hg_meas pi).ennreal_toReal)
  have hF_bound : ∀ t, ‖F t‖ ≤ 1 := by
    intro t
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro pi
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hg_le_one pi t)
  have hF_int : Integrable F (μ i₀) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hF_bound)
  have hv_mem : ∫ t, F t ∂(μ i₀) ∈ convexHull ℝ (Set.range F) :=
    integral_mem_convexHull (μ i₀) hF_int
  rw [convexHull_eq_union] at hv_mem
  simp only [Set.mem_iUnion, exists_prop] at hv_mem
  obtain ⟨T, hT_sub, hT_indep, hT_mem⟩ := hv_mem
  have hcard : T.card ≤ 7 := by
    have h1 := hT_indep.card_le_finrank_succ
    rw [Fintype.card_coe] at h1
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : T → Ranking → ℝ))) ≤
        Module.finrank ℝ (Ranking → ℝ) := Submodule.finrank_le _
    have h3 : Module.finrank ℝ (Ranking → ℝ) = 6 := by
      rw [Module.finrank_pi, Fintype.card_perm, Fintype.card_fin]
      decide
    omega
  rw [T.convexHull_eq, Set.mem_ofPred_eq] at hT_mem
  obtain ⟨w₀, hw₀_nonneg, hw₀_sum, hw₀_comb⟩ := hT_mem
  let eT : Fin T.card ≃ T := T.equivFin.symm
  let choose_s : T → ℝ := fun x => (hT_sub x.2).choose
  have hchoose_s : ∀ x : T, F (choose_s x) = (x : Ranking → ℝ) :=
    fun x => (hT_sub x.2).choose_spec
  let s : Fin 7 → ℝ := fun k =>
    if hk : k.val < T.card then choose_s (eT ⟨k.val, hk⟩) else 0
  let w : Fin 7 → ℝ := fun k =>
    if hk : k.val < T.card then w₀ (eT ⟨k.val, hk⟩ : Ranking → ℝ) else 0
  have hw_nonneg : ∀ k, 0 ≤ w k := by
    intro k
    dsimp only [w]
    split_ifs with hk
    · exact hw₀_nonneg _ (eT ⟨k.val, hk⟩).2
    · exact le_rfl
  have hsum_cast : ∀ {E : Type} [AddCommMonoid E] (f : (Ranking → ℝ) → E),
      ∑ k : Fin 7, (if hk : k.val < T.card then f (eT ⟨k.val, hk⟩ : Ranking → ℝ) else 0) =
        ∑ x ∈ T, f x := by
    intro E _ f
    let I : Finset (Fin 7) := Finset.univ.filter (fun k : Fin 7 => k.val < T.card)
    have hsub : ∑ k : Fin 7, (if hk : k.val < T.card then f (eT ⟨k.val, hk⟩ : Ranking → ℝ) else 0) =
        ∑ k ∈ I, (if hk : k.val < T.card then f (eT ⟨k.val, hk⟩ : Ranking → ℝ) else 0) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun k _ hkI => ?_)
      have hk : ¬ k.val < T.card := by
        simpa [I] using hkI
      simp [dif_neg hk]
    rw [hsub]
    refine Finset.sum_bij (fun k hk => (eT ⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Ranking → ℝ))
      (fun k hk => (eT ⟨k.val, (Finset.mem_filter.mp hk).2⟩).2)
      (fun k₁ hk₁ k₂ hk₂ heq => ?_)
      (fun x hx => ?_)
      (fun k hk => ?_)
    · have h1 : eT ⟨k₁.val, (Finset.mem_filter.mp hk₁).2⟩ =
          eT ⟨k₂.val, (Finset.mem_filter.mp hk₂).2⟩ := Subtype.ext heq
      have h2 := eT.injective h1
      exact Fin.ext (congrArg (fun j : Fin T.card => j.val) h2)
    · let j : Fin T.card := eT.symm ⟨x, hx⟩
      refine ⟨Fin.castLE hcard j, ?_, ?_⟩
      · simp [I, j.isLt]
      · simp [j]
    · simp [dif_pos (Finset.mem_filter.mp hk).2]
  have hw_sum : ∑ k : Fin 7, w k = 1 := by
    simpa [w] using (hsum_cast w₀).trans hw₀_sum
  have hcomb : ∑ k : Fin 7, w k • F (s k) = ∫ t, F t ∂(μ i₀) := by
    have h1 : ∑ k : Fin 7, w k • F (s k) =
        ∑ k : Fin 7, (if hk : k.val < T.card then
          w₀ (eT ⟨k.val, hk⟩ : Ranking → ℝ) • (eT ⟨k.val, hk⟩ : Ranking → ℝ) else 0) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      dsimp only [w, s]
      split_ifs with hk
      · rw [hchoose_s]
      · simp
    have hcm : ∑ x ∈ T, w₀ x • x = T.centerMass w₀ id :=
      (Finset.centerMass_eq_of_sum_1 T id hw₀_sum).symm
    rw [h1, hsum_cast (fun x => w₀ x • x), hcm, hw₀_comb]
  refine ⟨s, w, hw_nonneg, hw_sum, fun pi => ?_⟩
  let ν : Measure ℝ := ∑ k : Fin 7, ENNReal.ofReal (w k) • Measure.dirac (s k)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_sum_dirac s w hw_nonneg hw_sum
  have : ∀ i, IsProbabilityMeasure (Function.update μ i₀ ν i) := by
    intro i
    by_cases hi : i = i₀
    · subst hi; simpa using ‹IsProbabilityMeasure ν›
    · simp [Function.update_of_ne hi]; infer_instance
  rw [measure_pi_orderEvent_eq_lintegral (Function.update μ i₀ ν) i₀ pi,
      measure_pi_orderEvent_eq_lintegral μ i₀ pi]
  have hupd_rest : (fun j : Fin 2 => Function.update μ i₀ ν (i₀.succAbove j)) =
      (fun j : Fin 2 => μ (i₀.succAbove j)) := by
    funext j
    exact Function.update_of_ne (Fin.succAbove_ne i₀ j) ν μ
  rw [hupd_rest, Function.update_self]
  change ∫⁻ t, g pi t ∂ν = ∫⁻ t, g pi t ∂(μ i₀)
  have h_lhs : ∫⁻ t, g pi t ∂ν =
      ENNReal.ofReal (∑ k : Fin 7, w k * F (s k) pi) := by
    dsimp only [ν]
    rw [lintegral_finsetSum_measure]
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hw_nonneg k) ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [lintegral_smul_measure, lintegral_dirac' _ (hg_meas pi), smul_eq_mul]
    rw [ENNReal.ofReal_mul (hw_nonneg k), ENNReal.ofReal_toReal (hg_lt_top pi (s k)).ne]
  have h_rhs : ∫⁻ t, g pi t ∂(μ i₀) = ENNReal.ofReal ((∫ t, F t ∂(μ i₀)) pi) := by
    have hproj : (∫ t, F t ∂(μ i₀)) pi = ∫ t, F t pi ∂(μ i₀) := by
      have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ranking => ℝ) pi).integral_comp_comm hF_int
      exact this.symm
    rw [hproj]
    have htoReal : ∫ t, F t pi ∂(μ i₀) = (∫⁻ t, g pi t ∂(μ i₀)).toReal :=
      integral_toReal (hg_meas pi).aemeasurable (Filter.Eventually.of_forall (hg_lt_top pi))
    rw [htoReal, ENNReal.ofReal_toReal]
    have hfin : ∫⁻ t, g pi t ∂(μ i₀) ≤ 1 := by
      calc ∫⁻ t, g pi t ∂(μ i₀) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(μ i₀) := lintegral_mono (hg_le_one pi)
        _ = 1 := by simp [IsProbabilityMeasure.measure_univ]
    exact (lt_of_le_of_lt hfin ENNReal.one_lt_top).ne
  rw [h_lhs, h_rhs]
  congr 1
  have hcomb_pi := congrFun hcomb pi
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcomb_pi

private lemma collapse_to_fin21 (s : Fin 3 → Fin 7 → ℝ) (w' : Fin 3 → Fin 7 → ℝ)
    (hw0 : ∀ i k, 0 ≤ w' i k) (hw1 : ∀ i, ∑ k, w' i k = 1) :
    ∃ w : Fin 3 → Fin 21 → ℝ,
      (∀ i j, 0 ≤ w i j) ∧
      (∀ i, ∑ j, w i j = 1) ∧
      ∀ pi : Ranking,
        orderingPolynomial w pi =
          ∑ a : Fin 3 → Fin 7,
            if s (pi 0) (a (pi 0)) < s (pi 1) (a (pi 1)) ∧
               s (pi 1) (a (pi 1)) < s (pi 2) (a (pi 2))
            then ∏ i : Fin 3, w' i (a i) else 0 := by
  classical
  let S : Finset ℝ := Finset.univ.biUnion (fun i : Fin 3 => Finset.univ.image (s i))
  have hS_mem : ∀ i k, s i k ∈ S := by
    intro i k
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
  have hS_card : S.card ≤ 21 := by
    calc S.card ≤ ∑ i : Fin 3, (Finset.univ.image (s i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin 3, (Finset.univ : Finset (Fin 7)).card :=
        Finset.sum_le_sum (fun i _ => Finset.card_image_le)
      _ = 21 := by decide
  let iso : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let r : Fin 3 → Fin 7 → Fin 21 := fun i k =>
    Fin.castLE hS_card (iso.symm ⟨s i k, hS_mem i k⟩)
  have hr_lt : ∀ i₁ k₁ i₂ k₂, r i₁ k₁ < r i₂ k₂ ↔ s i₁ k₁ < s i₂ k₂ := by
    intro i₁ k₁ i₂ k₂
    change (iso.symm ⟨s i₁ k₁, hS_mem i₁ k₁⟩).val < (iso.symm ⟨s i₂ k₂, hS_mem i₂ k₂⟩).val ↔ _
    rw [← Fin.lt_def, iso.symm.lt_iff_lt]
    rfl
  let w : Fin 3 → Fin 21 → ℝ := fun i j =>
    ∑ k : Fin 7, if r i k = j then w' i k else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i j
    exact Finset.sum_nonneg (fun k _ => by split_ifs; exact hw0 i k; exact le_rfl)
  · intro i
    dsimp only [w]
    rw [Finset.sum_comm]
    trans ∑ k : Fin 7, w' i k
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      simp
    · exact hw1 i
  · intro pi
    dsimp only [orderingPolynomial]
    have hprod : ∀ b : Fin 3 → Fin 21,
        (∏ i : Fin 3, w i (b i)) =
          ∑ a : Fin 3 → Fin 7, if (fun i => r i (a i)) = b then ∏ i : Fin 3, w' i (a i) else 0 := by
      intro b
      dsimp only [w]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases h : (fun i => r i (a i)) = b
      · rw [if_pos h]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [if_pos (congrFun h i)]
      · rw [if_neg h]
        have hex : ∃ i : Fin 3, r i (a i) ≠ b i := by
          by_contra hall
          push Not at hall
          exact h (funext hall)
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    trans ∑ b : Fin 3 → Fin 21, ∑ a : Fin 3 → Fin 7,
        if (fun i => r i (a i)) = b then
          (if b (pi 0) < b (pi 1) ∧ b (pi 1) < b (pi 2) then ∏ i : Fin 3, w' i (a i) else 0)
        else 0
    · refine Finset.sum_congr rfl (fun b _ => ?_)
      split_ifs with hb
      · rw [hprod b]
      · simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_ite_eq Finset.univ (fun i => r i (a i))]
      simp only [Finset.mem_univ, ite_true, hr_lt]

end OMA.MO268729

theorem OMA.solution : type_of% @OMA.S_mo_268729.main := by
  intro p hp0 _hp1
  open OMA.S_mo_268729 OMA.MO268729 in
  constructor
  · rintro ⟨μ, hprob, hpi⟩
    have : ∀ i, IsProbabilityMeasure (μ i) := hprob
    obtain ⟨s0, w0, hw0_0, hw0_1, h0⟩ := replace_one_marginal μ 0
    let ν0 : Measure ℝ := ∑ k : Fin 7, ENNReal.ofReal (w0 k) • Measure.dirac (s0 k)
    let μ1 : Fin 3 → Measure ℝ := Function.update μ 0 ν0
    have : IsProbabilityMeasure ν0 := isProbabilityMeasure_sum_dirac s0 w0 hw0_0 hw0_1
    have : ∀ i, IsProbabilityMeasure (μ1 i) := fun i => by
      by_cases hi : i = 0
      · subst hi; simpa [μ1] using ‹IsProbabilityMeasure ν0›
      · simp [μ1, Function.update_of_ne hi]; exact hprob i
    obtain ⟨s1, w1, hw1_0, hw1_1, h1⟩ := replace_one_marginal μ1 1
    let ν1 : Measure ℝ := ∑ k : Fin 7, ENNReal.ofReal (w1 k) • Measure.dirac (s1 k)
    let μ2 : Fin 3 → Measure ℝ := Function.update μ1 1 ν1
    have : IsProbabilityMeasure ν1 := isProbabilityMeasure_sum_dirac s1 w1 hw1_0 hw1_1
    have : ∀ i, IsProbabilityMeasure (μ2 i) := fun i => by
      by_cases hi : i = 1
      · subst hi; simpa [μ2] using ‹IsProbabilityMeasure ν1›
      · simp [μ2, Function.update_of_ne hi]; infer_instance
    obtain ⟨s2, w2, hw2_0, hw2_1, h2⟩ := replace_one_marginal μ2 2
    let ν2 : Measure ℝ := ∑ k : Fin 7, ENNReal.ofReal (w2 k) • Measure.dirac (s2 k)
    let μ3 : Fin 3 → Measure ℝ := Function.update μ2 2 ν2
    let s' : Fin 3 → Fin 7 → ℝ := ![s0, s1, s2]
    let w' : Fin 3 → Fin 7 → ℝ := ![w0, w1, w2]
    have hw'_0 : ∀ i k, 0 ≤ w' i k := fun i => by fin_cases i <;> assumption
    have hw'_1 : ∀ i, ∑ k, w' i k = 1 := fun i => by fin_cases i <;> assumption
    have hμ3_eq : μ3 = fun i => ∑ k : Fin 7, ENNReal.ofReal (w' i k) • Measure.dirac (s' i k) := by
      ext i
      fin_cases i <;> simp [μ3, μ2, μ1, ν0, ν1, ν2, s', w']
    obtain ⟨w, hw0, hw1, hpoly⟩ := collapse_to_fin21 s' w' hw'_0 hw'_1
    refine ⟨w, hw0, hw1, fun pi => ?_⟩
    have hmeas : Measure.pi μ3 (orderEvent pi) = ENNReal.ofReal (p pi) := by
      rw [h2 pi, h1 pi, h0 pi, hpi pi]
    rw [hμ3_eq, pi_sum_dirac_orderEvent s' w' hw'_0 hw'_1 pi] at hmeas
    have hsum_nonneg : 0 ≤ ∑ a : Fin 3 → Fin 7,
        if s' (pi 0) (a (pi 0)) < s' (pi 1) (a (pi 1)) ∧
           s' (pi 1) (a (pi 1)) < s' (pi 2) (a (pi 2))
        then ∏ i : Fin 3, w' i (a i) else 0 := by
      refine Finset.sum_nonneg (fun a _ => ?_)
      split_ifs
      · exact Finset.prod_nonneg (fun i _ => hw'_0 i (a i))
      · exact le_rfl
    have heq := (ENNReal.ofReal_eq_ofReal_iff hsum_nonneg (hp0 pi)).mp hmeas
    rw [hpoly pi, heq]
  · rintro ⟨w, hw0, hw1, hpoly⟩
    let s : Fin 3 → Fin 21 → ℝ := fun _ j => (j.val : ℝ)
    refine ⟨fun i => ∑ j : Fin 21, ENNReal.ofReal (w i j) • Measure.dirac (s i j),
      fun i => isProbabilityMeasure_sum_dirac (s i) (w i) (hw0 i) (hw1 i), fun pi => ?_⟩
    rw [pi_sum_dirac_orderEvent s w hw0 hw1 pi, ← hpoly pi]
    congr 1
    dsimp only [orderingPolynomial, s]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hlt : ((a (pi 0)).val : ℝ) < ((a (pi 1)).val : ℝ) ∧
               ((a (pi 1)).val : ℝ) < ((a (pi 2)).val : ℝ) ↔
               a (pi 0) < a (pi 1) ∧ a (pi 1) < a (pi 2) :=
      and_congr (Nat.cast_lt.trans Fin.lt_def.symm) (Nat.cast_lt.trans Fin.lt_def.symm)
    rw [if_congr hlt rfl rfl]
