import OMAStatements.S_mo_235791

-- Problem: Well-definedness on C_0^infty(R^n) (MO 235791)
-- Credit: @conwaypc98-netizen

open MeasureTheory Set Metric
open scoped ENNReal

private lemma bmo_memLp_ball {n : ℕ} {b : OMA.S_mo_235791.X n → ℝ}
    (hb : OMA.S_mo_235791.BMO b) (x : OMA.S_mo_235791.X n) {r : ℝ} (hr : 0 < r) :
    MemLp b 2 (volume.restrict (ball x r)) := by
  rcases hb with ⟨hb_meas, C, hC⟩
  let c : ℝ := OMA.S_mo_235791.ballMean b x r
  have hvol_lt : volume (ball x r) < ⊤ := measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict (ball x r)) := ⟨by simpa using hvol_lt⟩
  have hsub_meas : AEStronglyMeasurable (fun y => b y - c) (volume.restrict (ball x r)) :=
    hb_meas.restrict.sub aestronglyMeasurable_const
  have hsub : MemLp (fun y => b y - c) 2 (volume.restrict (ball x r)) := by
    refine ⟨hsub_meas, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    have hle : (∫⁻ y in ball x r, ‖b y - c‖ₑ ^ (2 : ℝ) ∂volume) ≤
        ENNReal.ofReal (C ^ 2) * volume (ball x r) := hC x r hr
    have hlt : (∫⁻ y in ball x r, ‖b y - c‖ₑ ^ (2 : ℝ) ∂volume) < ⊤ :=
      lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_lt)
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
  have hconst : MemLp (fun _ : OMA.S_mo_235791.X n => c) 2 (volume.restrict (ball x r)) :=
    memLp_const c
  have hadd := hsub.add hconst
  convert hadd using 1
  funext y
  simp [Pi.add_apply]

theorem OMA.solution : type_of% @OMA.S_mo_235791.main := by
  intro n T b f hb hf_smooth hf_supp
  have hf_cont : Continuous f := hf_smooth.continuous
  have hf : MemLp f 2 volume := hf_cont.memLp_of_hasCompactSupport hf_supp
  obtain ⟨R0, hR0⟩ := hf_supp.isBounded.subset_ball (0 : OMA.S_mo_235791.X n)
  let R : ℝ := max R0 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
  have hsupp_ball : tsupport f ⊆ ball (0 : OMA.S_mo_235791.X n) R :=
    hR0.trans (Metric.ball_subset_ball (le_max_left R0 1))
  obtain ⟨M, hM⟩ := hf_supp.exists_bound_of_continuous hf_cont
  have hM_nonneg : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  have hb_ball : MemLp b 2 (volume.restrict (ball (0 : OMA.S_mo_235791.X n) R)) :=
    bmo_memLp_ball hb 0 hR_pos
  have hbf_meas : AEStronglyMeasurable (fun x => b x * f x) volume :=
    hb.1.mul hf_cont.aestronglyMeasurable
  have hbf : MemLp (fun x => b x * f x) 2 volume := by
    refine ⟨hbf_meas, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    have hzero : ∀ x ∉ ball (0 : OMA.S_mo_235791.X n) R, ‖b x * f x‖ₑ ^ (2 : ℝ) = 0 := by
      intro x hx
      have hfx : f x = 0 := by
        by_contra hne
        exact hx (hsupp_ball (subset_tsupport f hne))
      simp [hfx]
    have hint_eq : (∫⁻ x, ‖b x * f x‖ₑ ^ (2 : ℝ) ∂volume) =
        ∫⁻ x in ball (0 : OMA.S_mo_235791.X n) R, ‖b x * f x‖ₑ ^ (2 : ℝ) ∂volume := by
      have hind : (fun x => ‖b x * f x‖ₑ ^ (2 : ℝ)) =
          Set.indicator (ball (0 : OMA.S_mo_235791.X n) R) (fun x => ‖b x * f x‖ₑ ^ (2 : ℝ)) := by
        funext x
        by_cases hx : x ∈ ball (0 : OMA.S_mo_235791.X n) R
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, hzero x hx]
      conv_lhs => rw [hind]
      exact lintegral_indicator measurableSet_ball _
    rw [hint_eq]
    have hbf_ball : MemLp (fun x => b x * f x) 2 (volume.restrict (ball (0 : OMA.S_mo_235791.X n) R)) := by
      refine (hb_ball.const_mul M).mono hbf_meas.restrict ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM_nonneg]
      have hfx : |f x| ≤ M := by simpa [Real.norm_eq_abs] using hM x
      rw [mul_comm M |b x|]
      exact mul_le_mul_of_nonneg_left hfx (abs_nonneg _)
    have hlt := hbf_ball.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), h2] at hlt
    exact hlt
  refine ⟨hf, hbf, ?_⟩
  intro x
  have hball_nhds : ball x (1 : ℝ) ∈ nhds x := Metric.ball_mem_nhds x zero_lt_one
  have hvol_lt : volume (ball x (1 : ℝ)) < ⊤ := measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict (ball x (1 : ℝ))) := ⟨by simpa using hvol_lt⟩
  have hb_loc : MemLp b 2 (volume.restrict (ball x (1 : ℝ))) :=
    bmo_memLp_ball hb x zero_lt_one
  have hT1_loc : MemLp (T (hf.toLp f)) 2 (volume.restrict (ball x (1 : ℝ))) :=
    (Lp.memLp (T (hf.toLp f))).restrict (ball x (1 : ℝ))
  have hT2_loc : MemLp (T (hbf.toLp (fun y => b y * f y))) 2 (volume.restrict (ball x (1 : ℝ))) :=
    (Lp.memLp (T (hbf.toLp (fun y => b y * f y)))).restrict (ball x (1 : ℝ))
  have hint1 : IntegrableOn (fun y => b y * (T (hf.toLp f)) y) (ball x (1 : ℝ)) volume :=
    hb_loc.integrable_mul hT1_loc
  have hint2 : IntegrableOn (fun y => (T (hbf.toLp (fun z => b z * f z))) y) (ball x (1 : ℝ)) volume :=
    hT2_loc.integrable one_le_two
  exact ⟨ball x (1 : ℝ), hball_nhds, hint1.sub hint2⟩
