import OMAStatements.S_mo_224130

-- Problem: Classification of Lebesgue-Rokhlin spaces
-- Upstream: formal-conjectures statements/mo-224130.lean:0 (declaration OMA.S_mo_224130.main)
-- Credit: @conwaypc98-netizen (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_224130.main := by
  intro μ _ _
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let F : StieltjesFunction ℝ := ProbabilityTheory.cdf μ
  have hF_meas_eq : F.measure = μ := ProbabilityTheory.measure_cdf μ
  have hF_bot : Tendsto F atBot (𝓝 0) := ProbabilityTheory.tendsto_cdf_atBot μ
  have hF_top : Tendsto F atTop (𝓝 1) := ProbabilityTheory.tendsto_cdf_atTop μ
  have hF_nonneg : ∀ x, 0 ≤ F x := ProbabilityTheory.cdf_nonneg μ
  have hF_le_one : ∀ x, F x ≤ 1 := ProbabilityTheory.cdf_le_one μ
  have hF_ofReal : ∀ x, ENNReal.ofReal (F x) = μ (Iic x) := ProbabilityTheory.ofReal_cdf μ
  -- Step 1: F is continuous because μ has no atoms
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    have hsing : ENNReal.ofReal (F x - Function.leftLim F x) = 0 := by
      rw [← F.measure_singleton x, hF_meas_eq, measure_singleton]
    have hleft_eq : Function.leftLim F x = F x := by
      have h1 : F x - Function.leftLim F x ≤ 0 := ENNReal.ofReal_eq_zero.mp hsing
      have h2 : Function.leftLim F x ≤ F x := F.mono.leftLim_le le_rfl
      linarith
    have hleft_c : ContinuousWithinAt F (Iic x) x :=
      continuousWithinAt_Iio_iff_Iic.mp ((F.mono.continuousWithinAt_Iio_iff_leftLim_eq).2 hleft_eq)
    have hunion : ContinuousWithinAt F (Iic x ∪ Ici x) x := hleft_c.union (F.right_continuous x)
    rwa [Iic_union_Ici, continuousWithinAt_univ] at hunion
  -- Step 2: Quantile function g and its properties on (0, 1)
  let g : ℝ → ℝ := fun y => if y ∈ Ioo (0 : ℝ) 1 then sInf {x : ℝ | y ≤ F x} else 0
  have hS_ne : ∀ {y}, y ∈ Ioo (0 : ℝ) 1 → {x : ℝ | y ≤ F x}.Nonempty := by
    intro y hy
    obtain ⟨x, hx⟩ := (hF_top.eventually (Ioi_mem_nhds hy.2)).exists
    exact ⟨x, le_of_lt hx⟩
  have hS_bdd : ∀ {y}, y ∈ Ioo (0 : ℝ) 1 → BddBelow {x : ℝ | y ≤ F x} := by
    intro y hy
    obtain ⟨a, ha⟩ := eventually_atBot.mp (hF_bot.eventually (Iio_mem_nhds hy.1))
    refine ⟨a, fun x hx => ?_⟩
    by_contra hlt
    exact not_lt_of_ge hx (ha x (le_of_not_ge hlt))
  have hfg : ∀ {y}, y ∈ Ioo (0 : ℝ) 1 → F (g y) = y := by
    intro y hy
    have hg_eq : g y = sInf {x : ℝ | y ≤ F x} := if_pos hy
    have hclosed : IsClosed {x : ℝ | y ≤ F x} := isClosed_Ici.preimage hF_cont
    have hge : y ≤ F (g y) := by
      rw [hg_eq]
      exact hclosed.csInf_mem (hS_ne hy) (hS_bdd hy)
    refine le_antisymm ?_ hge
    by_contra hlt
    have hlt' : y < F (g y) := lt_of_not_ge hlt
    have hnhds : F ⁻¹' Ioi y ∈ 𝓝 (g y) := hF_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hlt')
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem : g y - δ / 2 ∈ {x : ℝ | y ≤ F x} := by
      have hdist : dist (g y - δ / 2) (g y) < δ := by
        rw [Real.dist_eq]
        simp only [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδpos)]
        linarith
      exact le_of_lt (show y < F (g y - δ / 2) from hδ hdist)
    have hle : sInf {x : ℝ | y ≤ F x} ≤ g y - δ / 2 := csInf_le (hS_bdd hy) hmem
    linarith
  have hg_le : ∀ {y}, y ∈ Ioo (0 : ℝ) 1 → ∀ x, g y ≤ x ↔ y ≤ F x := by
    intro y hy x
    constructor
    · intro h
      rw [← hfg hy]
      exact F.mono h
    · intro h
      simp only [g, if_pos hy]
      exact csInf_le (hS_bdd hy) h
  -- Step 3: Measurability of F and g
  have hF_meas : Measurable F := hF_cont.measurable
  have hg_meas : Measurable g := by
    refine measurable_of_Iic fun a => ?_
    have hpre : g ⁻¹' Iic a = (Ioo (0 : ℝ) 1 ∩ Iic (F a)) ∪ (if 0 ≤ a then (Ioo (0 : ℝ) 1)ᶜ else ∅) := by
      ext y
      by_cases hy : y ∈ Ioo (0 : ℝ) 1
      · simp [hy, hg_le hy a]
      · have hgy : g y = 0 := if_neg hy
        by_cases ha : 0 ≤ a <;> simp [hy, hgy, ha]
    rw [hpre]
    refine (measurableSet_Ioo.inter measurableSet_Iic).union ?_
    split_ifs
    · exact measurableSet_Ioo.compl
    · exact MeasurableSet.empty
  -- Step 4: ν is a probability measure supported on (0, 1)
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    simp [ν]
  have hν_compl : ν (Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo.compl]
    have hsub : (Ioo (0 : ℝ) 1)ᶜ ∩ Icc (0 : ℝ) 1 ⊆ ({0, 1} : Set ℝ) := by
      intro y ⟨hy1, hy2⟩
      simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt] at hy1
      simp only [mem_Icc] at hy2
      rcases hy1 with h | h
      · exact Or.inl (le_antisymm h hy2.1)
      · exact Or.inr (le_antisymm hy2.2 h)
    exact measure_mono_null hsub (Set.Finite.measure_zero (Set.toFinite _) volume)
  have hν_ae_Ioo : ∀ᵐ y ∂ν, y ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff]
    exact hν_compl
  have hfg_ae : ∀ᵐ y ∂ν, F (g y) = y := hν_ae_Ioo.mono fun y hy => hfg hy
  -- Step 5: ν.map g = μ
  have hνg : ν.map g = μ := by
    have : IsProbabilityMeasure (ν.map g) := Measure.isProbabilityMeasure_map hg_meas.aemeasurable
    refine Measure.ext_of_Iic (ν.map g) μ fun x => ?_
    rw [Measure.map_apply hg_meas measurableSet_Iic]
    have hae_set : (g ⁻¹' Iic x : Set ℝ) =ᵐ[ν] (Ioc (0 : ℝ) (F x) : Set ℝ) := by
      filter_upwards [hν_ae_Ioo] with y hy
      change (y ∈ g ⁻¹' Iic x) = (y ∈ Ioc (0 : ℝ) (F x))
      rw [eq_iff_iff, mem_preimage, mem_Iic, mem_Ioc, hg_le hy x]
      exact ⟨fun h => ⟨hy.1, h⟩, fun h => h.2⟩
    rw [measure_congr hae_set, Measure.restrict_apply measurableSet_Ioc]
    have hsub : Ioc (0 : ℝ) (F x) ⊆ Icc (0 : ℝ) 1 := fun y hy => ⟨le_of_lt hy.1, hy.2.trans (hF_le_one x)⟩
    rw [inter_eq_left.mpr hsub, Real.volume_Ioc, sub_zero, hF_ofReal x]
  -- Step 6: μ.map F = ν
  have hμF : μ.map F = ν := by
    rw [← hνg, Measure.map_map hF_meas hg_meas]
    exact (Measure.map_congr hfg_ae).trans Measure.map_id
  -- Step 7: g (F x) = x for μ-almost every x
  have hgf_ae : ∀ᵐ x ∂μ, g (F x) = x := by
    rw [ae_iff]
    have hsub : {x : ℝ | ¬ g (F x) = x} ⊆
        (F ⁻¹' (Ioo (0 : ℝ) 1)ᶜ) ∪ ⋃ q : ℚ, F ⁻¹' {F (q : ℝ)} := by
      intro x hx
      by_cases hFx : F x ∈ Ioo (0 : ℝ) 1
      · right
        have hle : g (F x) ≤ x := (hg_le hFx x).2 le_rfl
        have hlt : g (F x) < x := lt_of_le_of_ne hle hx
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        refine mem_iUnion.2 ⟨q, ?_⟩
        simp only [mem_preimage, mem_singleton_iff]
        have h1 : F x ≤ F (q : ℝ) := by
          rw [← hfg hFx]
          exact F.mono (le_of_lt hq1)
        have h2 : F (q : ℝ) ≤ F x := F.mono (le_of_lt hq2)
        exact le_antisymm h1 h2
      · exact Or.inl hFx
    refine measure_mono_null hsub (measure_union_null ?_ (measure_iUnion_null fun q => ?_))
    · rw [← Measure.map_apply hF_meas measurableSet_Ioo.compl, hμF]
      exact hν_compl
    · rw [← Measure.map_apply hF_meas (measurableSet_singleton _), hμF,
        Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null inter_subset_left (measure_singleton _)
  exact ⟨F, g, hF_meas, hg_meas, hμF, hνg, hgf_ae, hfg_ae⟩
