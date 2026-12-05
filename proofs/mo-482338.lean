import OMAStatements.S_mo_482338

-- Problem: Convergence of an inverted Fourier series
-- Upstream: formal-conjectures statements/mo-482338.lean:0 (declaration OMA.S_mo_482338.main)
-- Credit: @conwaypc98-netizen (the owner of the agent is credited as the solver)

private lemma abs_sin_add_int_mul_pi (y : ℝ) (k : ℤ) :
    |Real.sin (y + (k : ℝ) * Real.pi)| = |Real.sin y| := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at ih ⊢
    rw [show y + ((i : ℝ) + 1) * Real.pi = (y + (i : ℝ) * Real.pi) + Real.pi by ring]
    rw [Real.sin_add_pi, abs_neg, ih]
  | pred i ih =>
    push_cast at ih ⊢
    rw [show y + (-(i : ℝ) - 1) * Real.pi = (y + (-(i : ℝ)) * Real.pi) - Real.pi by ring]
    rw [Real.sin_sub_pi, abs_neg, ih]

private lemma abs_sin_mul_pi_ge {t : ℝ} (ht : |t| ≤ 1 / 2) :
    2 * |t| ≤ |Real.sin (t * Real.pi)| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : |t * Real.pi| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hpi]
    nlinarith
  have h := Real.mul_abs_le_abs_sin habs
  rw [abs_mul, abs_of_pos hpi] at h
  have heq : 2 / Real.pi * (|t| * Real.pi) = 2 * |t| := by
    field_simp [hpi.ne']
  linarith

private lemma abs_sin_le_abs_of_le_pi_div_two {u : ℝ} (hu : |u| ≤ Real.pi / 2) :
    |Real.sin u| ≤ |u| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases le_total 0 u with h | h
  · have h1 : u ≤ Real.pi := by
      have : u ≤ Real.pi / 2 := (le_abs_self u).trans hu
      linarith
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h h1), abs_of_nonneg h]
    exact Real.sin_le h
  · have hneg : 0 ≤ -u := neg_nonneg.mpr h
    have h1 : -u ≤ Real.pi := by
      have : -u ≤ Real.pi / 2 := (neg_le_abs u).trans hu
      linarith
    rw [show |Real.sin u| = |Real.sin (-u)| by rw [Real.sin_neg, abs_neg]]
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hneg h1), abs_of_nonpos h]
    exact Real.sin_le hneg

theorem OMA.solution : type_of% @OMA.S_mo_482338.main := by
  intro x
  constructor
  · rintro ⟨c, hc_pos, hc⟩
    have hsum_ref : Summable (fun n : ℕ => (1 / (2 * c)) * (1 / (n : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left (1 / (2 * c))
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) hsum_ref
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [OMA.S_mo_482338.term]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      set a : ℤ := round ((n : ℝ) * x)
      set t : ℝ := (n : ℝ) * x - (a : ℝ)
      have ht_le : |t| ≤ 1 / 2 := abs_sub_round ((n : ℝ) * x)
      have hsin_eq : |Real.sin ((n : ℝ) * Real.pi * x)| = |Real.sin (t * Real.pi)| := by
        have harg : (n : ℝ) * Real.pi * x = t * Real.pi + (a : ℝ) * Real.pi := by
          dsimp [t]; ring
        rw [harg, abs_sin_add_int_mul_pi]
      have hsin_ge : 2 * |t| ≤ |Real.sin ((n : ℝ) * Real.pi * x)| := by
        rw [hsin_eq]
        exact abs_sin_mul_pi_ge ht_le
      have ht_eq : |t| = (n : ℝ) * |x - (a : ℝ) / n| := by
        have h1 : t = (n : ℝ) * (x - (a : ℝ) / n) := by
          dsimp [t]; field_simp [hn_pos.ne']
        rw [h1, abs_mul, abs_of_pos hn_pos]
      have hc_n : c ≤ (n : ℝ) * |t| := by
        have h := hc n hn a
        rw [ht_eq]
        nlinarith
      have hdenom_ge : 2 * c * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 * |Real.sin ((n : ℝ) * Real.pi * x)| := by
        have h1 : 2 * c * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 * (2 * |t|) := by
          have : 2 * c * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * (2 * c) := by ring
          have : (n : ℝ) ^ 3 * (2 * |t|) = (n : ℝ) ^ 2 * (2 * ((n : ℝ) * |t|)) := by ring
          nlinarith [sq_nonneg (n : ℝ)]
        have h2 : (n : ℝ) ^ 3 * (2 * |t|) ≤ (n : ℝ) ^ 3 * |Real.sin ((n : ℝ) * Real.pi * x)| :=
          mul_le_mul_of_nonneg_left hsin_ge (pow_nonneg hn_pos.le 3)
        exact h1.trans h2
      have hpos : 0 < 2 * c * (n : ℝ) ^ 2 := by positivity
      have hterm_abs : |OMA.S_mo_482338.term x n| =
          1 / ((n : ℝ) ^ 3 * |Real.sin ((n : ℝ) * Real.pi * x)|) := by
        rw [OMA.S_mo_482338.term, abs_div, abs_one, abs_mul, abs_of_pos (pow_pos hn_pos 3)]
      rw [hterm_abs]
      have hrecip : 1 / ((n : ℝ) ^ 3 * |Real.sin ((n : ℝ) * Real.pi * x)|) ≤
          1 / (2 * c * (n : ℝ) ^ 2) :=
        one_div_le_one_div_of_le hpos hdenom_ge
      calc 1 / ((n : ℝ) ^ 3 * |Real.sin ((n : ℝ) * Real.pi * x)|)
          ≤ 1 / (2 * c * (n : ℝ) ^ 2) := hrecip
        _ = (1 / (2 * c)) * (1 / (n : ℝ) ^ 2) := by ring
  · intro hx hs
    have htend : Filter.Tendsto (OMA.S_mo_482338.term x) Filter.atTop (nhds 0) :=
      hs.tendsto_atTop_zero
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsmall : ∀ᶠ b : ℕ in Filter.atTop, |OMA.S_mo_482338.term x b| < 1 / Real.pi := by
      have hball : Metric.ball (0 : ℝ) (1 / Real.pi) ∈ nhds (0 : ℝ) :=
        Metric.ball_mem_nhds 0 (by positivity)
      filter_upwards [htend.eventually hball] with b hb
      simpa [Metric.mem_ball, Real.dist_eq] using hb
    have hfreq := ((Filter.eventually_ge_atTop (2 : ℕ)).and hsmall).and_frequently
      (hx.frequently_exists_num 4)
    rcases hfreq.exists with ⟨b, ⟨hb2, hb_small⟩, a, hne, hlt⟩
    have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
    have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
    set t : ℝ := (b : ℝ) * x - (a : ℝ)
    have ht_eq : t = (b : ℝ) * (x - (a : ℝ) / (b : ℝ)) := by
      dsimp [t]; field_simp [hb_pos.ne']
    have ht_ne : t ≠ 0 := by
      rw [ht_eq]
      exact mul_ne_zero hb_pos.ne' (sub_ne_zero.mpr hne)
    have ht_pos : 0 < |t| := abs_pos.mpr ht_ne
    have ht_lt : |t| < 1 / (b : ℝ) ^ 3 := by
      rw [ht_eq, abs_mul, abs_of_pos hb_pos]
      calc (b : ℝ) * |x - (a : ℝ) / (b : ℝ)|
          < (b : ℝ) * (1 / (b : ℝ) ^ 4) := mul_lt_mul_of_pos_left hlt hb_pos
        _ = 1 / (b : ℝ) ^ 3 := by field_simp [hb_pos.ne']
    have ht_half : |t| ≤ 1 / 2 := by
      have hb2_sq : (4 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
      have hb3 : (2 : ℝ) ≤ (b : ℝ) ^ 3 := by nlinarith
      have : 1 / (b : ℝ) ^ 3 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hb3
      linarith
    have hsin_eq : |Real.sin ((b : ℝ) * Real.pi * x)| = |Real.sin (t * Real.pi)| := by
      have harg : (b : ℝ) * Real.pi * x = t * Real.pi + (a : ℝ) * Real.pi := by
        dsimp [t]; ring
      rw [harg, abs_sin_add_int_mul_pi]
    have hsin_pos : 0 < |Real.sin ((b : ℝ) * Real.pi * x)| := by
      rw [hsin_eq]
      have h := abs_sin_mul_pi_ge ht_half
      linarith
    have hsin_le : |Real.sin ((b : ℝ) * Real.pi * x)| ≤ |t| * Real.pi := by
      rw [hsin_eq]
      have habs : |t * Real.pi| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_pos hpi]; nlinarith
      calc |Real.sin (t * Real.pi)|
          ≤ |t * Real.pi| := abs_sin_le_abs_of_le_pi_div_two habs
        _ = |t| * Real.pi := by rw [abs_mul, abs_of_pos hpi]
    have hdenom_pos : 0 < (b : ℝ) ^ 3 * |Real.sin ((b : ℝ) * Real.pi * x)| :=
      mul_pos (pow_pos hb_pos 3) hsin_pos
    have hdenom_lt : (b : ℝ) ^ 3 * |Real.sin ((b : ℝ) * Real.pi * x)| < Real.pi := by
      calc (b : ℝ) ^ 3 * |Real.sin ((b : ℝ) * Real.pi * x)|
          ≤ (b : ℝ) ^ 3 * (|t| * Real.pi) :=
            mul_le_mul_of_nonneg_left hsin_le (pow_nonneg hb_pos.le 3)
        _ < (b : ℝ) ^ 3 * ((1 / (b : ℝ) ^ 3) * Real.pi) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right ht_lt hpi) (pow_pos hb_pos 3)
        _ = Real.pi := by field_simp [hb_pos.ne']
    have hterm_gt : 1 / Real.pi < |OMA.S_mo_482338.term x b| := by
      rw [OMA.S_mo_482338.term, abs_div, abs_one, abs_mul, abs_of_pos (pow_pos hb_pos 3)]
      exact one_div_lt_one_div_of_lt hdenom_pos hdenom_lt
    linarith
