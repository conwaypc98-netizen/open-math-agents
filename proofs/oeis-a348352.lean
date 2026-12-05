import OMAStatements.S_oeis_a348352

-- Problem: A348352: Primes p where p-1 is in A328596 (reversed binary expansion is an aperiodic necklace) and the same count of numbers smaller than p
-- Upstream: formal-conjectures statements/oeis-a348352.lean:0 (declaration OMA.S_oeis_a348352.main)
-- Credit: @conwaypc98-netizen (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped Chebyshev Classical

namespace A348352Disproof

open Finset Filter Real OMA.S_oeis_a348352

/-! ### Part A: Elementary Chebyshev bound `π(x) ≤ (9/5) * log 2 * x / log x` -/

private lemma div_ineq_six_general (n d : ℕ) :
    3 * n / d + 2 * n / d + n / d ≤ 6 * n / d := by
  have h1 : 3 * n / d + 2 * n / d ≤ (3 * n + 2 * n) / d := Nat.div_add_div_le_add_div
  have h2 : (3 * n + 2 * n) / d + n / d ≤ (3 * n + 2 * n + n) / d := Nat.div_add_div_le_add_div
  have h3 : 3 * n + 2 * n + n = 6 * n := by omega
  rw [h3] at h2
  omega

private lemma div_ineq_six_strict {n p : ℕ} (h1 : n < p) (h2 : p ≤ 6 * n) :
    3 * n / p + 2 * n / p + n / p + 1 ≤ 6 * n / p := by
  have hp : 0 < p := by omega
  have hnp : n / p = 0 := Nat.div_eq_of_lt h1
  rw [hnp]
  by_cases c1 : 3 * n < p
  · have h3 : 3 * n / p = 0 := Nat.div_eq_of_lt c1
    have h2' : 2 * n / p = 0 := Nat.div_eq_of_lt (by omega)
    have h6 : 1 ≤ 6 * n / p := (Nat.le_div_iff_mul_le hp).2 (by omega)
    omega
  · by_cases c2 : 2 * n < p
    · have h3 : 3 * n / p < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
      have h2' : 2 * n / p = 0 := Nat.div_eq_of_lt c2
      have h6 : 2 ≤ 6 * n / p := (Nat.le_div_iff_mul_le hp).2 (by omega)
      omega
    · by_cases c3 : 3 * n < 2 * p
      · have h3 : 3 * n / p < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
        have h2' : 2 * n / p < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
        have h6 : 3 ≤ 6 * n / p := (Nat.le_div_iff_mul_le hp).2 (by omega)
        omega
      · have h3 : 3 * n / p < 3 := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
        have h2' : 2 * n / p < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
        have h6 : 4 ≤ 6 * n / p := (Nat.le_div_iff_mul_le hp).2 (by omega)
        omega

private lemma prod_primes_Ioc_dvd_six_fact (n : ℕ) :
    ((3 * n).factorial * (2 * n).factorial * n.factorial) *
      (∏ p ∈ (Ioc n (6 * n)).filter Nat.Prime, p) ∣ (6 * n).factorial := by
  have hprod_ne : (∏ p ∈ (Ioc n (6 * n)).filter Nat.Prime, p) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact (Finset.mem_filter.mp hp).2.ne_zero
  have hlhs_ne :
      ((3 * n).factorial * (2 * n).factorial * n.factorial) *
        (∏ p ∈ (Ioc n (6 * n)).filter Nat.Prime, p) ≠ 0 := by
    positivity
  rw [← Nat.factorization_prime_le_iff_dvd hlhs_ne (Nat.factorial_ne_zero _)]
  intro p hp
  rw [Nat.factorization_mul (by positivity) hprod_ne,
      Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  simp only [Finsupp.coe_add, Pi.add_apply]
  let b := Nat.log p (6 * n) + 2
  have hb6 : Nat.log p (6 * n) < b := by omega
  have hb3 : Nat.log p (3 * n) < b :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb6
  have hb2 : Nat.log p (2 * n) < b :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb6
  have hb1 : Nat.log p n < b :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb6
  rw [Nat.factorization_factorial hp hb6,
      Nat.factorization_factorial hp hb3,
      Nat.factorization_factorial hp hb2,
      Nat.factorization_factorial hp hb1]
  have hpf : (∏ q ∈ (Ioc n (6 * n)).filter Nat.Prime, q).factorization p =
      if p ∈ (Ioc n (6 * n)).filter Nat.Prime then 1 else 0 := by
    rw [Nat.factorization_prod (fun q hq => (Finset.mem_filter.mp hq).2.ne_zero)]
    simp only [Finsupp.finsetSum_apply]
    by_cases hmem : p ∈ (Ioc n (6 * n)).filter Nat.Prime
    · rw [if_pos hmem, Finset.sum_eq_single p]
      · exact hp.factorization_self
      · intro q hq hqp
        rw [(Finset.mem_filter.mp hq).2.factorization]
        simp [hqp]
      · intro hnotmem
        exact absurd hmem hnotmem
    · rw [if_neg hmem]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqp : q ≠ p := fun h => hmem (h ▸ hq)
      rw [(Finset.mem_filter.mp hq).2.factorization]
      simp [hqp]
  rw [hpf]
  split_ifs with hmem
  · simp only [Finset.mem_filter, Finset.mem_Ioc] at hmem
    have h1mem : 1 ∈ Ico 1 b := by simp [b]
    rw [← Finset.add_sum_erase _ _ h1mem,
        ← Finset.add_sum_erase _ _ h1mem,
        ← Finset.add_sum_erase _ _ h1mem,
        ← Finset.add_sum_erase _ _ h1mem]
    have h1 : 3 * n / p ^ 1 + 2 * n / p ^ 1 + n / p ^ 1 + 1 ≤ 6 * n / p ^ 1 := by
      simpa using div_ineq_six_strict hmem.1.1 hmem.1.2
    have hrest :
        (∑ i ∈ (Ico 1 b).erase 1, 3 * n / p ^ i) +
        (∑ i ∈ (Ico 1 b).erase 1, 2 * n / p ^ i) +
        (∑ i ∈ (Ico 1 b).erase 1, n / p ^ i) ≤
        ∑ i ∈ (Ico 1 b).erase 1, 6 * n / p ^ i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => div_ineq_six_general n (p ^ i)
    omega
  · rw [add_zero, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => div_ineq_six_general n (p ^ i)

private lemma prod_primes_Ioc_le_432_pow (n : ℕ) :
    (∏ p ∈ (Ioc n (6 * n)).filter Nat.Prime, p) ≤ 432 ^ n := by
  have hdvd := prod_primes_Ioc_dvd_six_fact n
  have hle : ((3 * n).factorial * (2 * n).factorial * n.factorial) *
      (∏ p ∈ (Ioc n (6 * n)).filter Nat.Prime, p) ≤ (6 * n).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) hdvd
  have hchoose1 : (6 * n).choose (3 * n) * ((3 * n).factorial * (3 * n).factorial) =
      (6 * n).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show 3 * n ≤ 6 * n by omega)
    simpa [show 6 * n - 3 * n = 3 * n by omega, mul_assoc] using this
  have hchoose2 : (3 * n).choose (2 * n) * ((2 * n).factorial * n.factorial) =
      (3 * n).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show 2 * n ≤ 3 * n by omega)
    simpa [show 3 * n - 2 * n = n by omega, mul_assoc] using this
  have hfact_eq : (6 * n).factorial =
      ((3 * n).factorial * (2 * n).factorial * n.factorial) *
        ((6 * n).choose (3 * n) * (3 * n).choose (2 * n)) := by
    calc (6 * n).factorial
        = (6 * n).choose (3 * n) * ((3 * n).factorial * (3 * n).factorial) := hchoose1.symm
      _ = (6 * n).choose (3 * n) *
            ((3 * n).factorial * ((3 * n).choose (2 * n) * ((2 * n).factorial * n.factorial))) := by
          rw [← hchoose2]
      _ = ((3 * n).factorial * (2 * n).factorial * n.factorial) *
            ((6 * n).choose (3 * n) * (3 * n).choose (2 * n)) := by ring
  rw [hfact_eq] at hle
  have hpos : 0 < (3 * n).factorial * (2 * n).factorial * n.factorial := by positivity
  have hP_le : (∏ p ∈ (Ioc n (6 * n)).filter Nat.Prime, p) ≤
      (6 * n).choose (3 * n) * (3 * n).choose (2 * n) :=
    Nat.le_of_mul_le_mul_left hle hpos
  have hc1 : (6 * n).choose (3 * n) ≤ 2 ^ (6 * n) := by
    rw [← Nat.sum_range_choose (6 * n)]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hc2 : (3 * n).choose (2 * n) * 2 ^ (2 * n) ≤ 3 ^ (3 * n) := by
    have hbin : (2 + 1) ^ (3 * n) =
        ∑ k ∈ Finset.range (3 * n + 1), 2 ^ k * 1 ^ (3 * n - k) * (3 * n).choose k :=
      add_pow 2 1 (3 * n)
    have hmem : 2 * n ∈ Finset.range (3 * n + 1) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum (f := fun k => 2 ^ k * 1 ^ (3 * n - k) * (3 * n).choose k)
      (fun _ _ => Nat.zero_le _) hmem
    rw [← hbin] at hsingle
    simpa [mul_comm] using hsingle
  have hmul : (6 * n).choose (3 * n) * (3 * n).choose (2 * n) * 2 ^ (2 * n) ≤
      2 ^ (6 * n) * 3 ^ (3 * n) := by
    calc (6 * n).choose (3 * n) * (3 * n).choose (2 * n) * 2 ^ (2 * n)
        = (6 * n).choose (3 * n) * ((3 * n).choose (2 * n) * 2 ^ (2 * n)) := by ring
      _ ≤ 2 ^ (6 * n) * 3 ^ (3 * n) := Nat.mul_le_mul hc1 hc2
  have h432 : 2 ^ (6 * n) * 3 ^ (3 * n) = 432 ^ n * 2 ^ (2 * n) := by
    calc 2 ^ (6 * n) * 3 ^ (3 * n)
        = (2 ^ 6) ^ n * (3 ^ 3) ^ n := by rw [pow_mul, pow_mul]
      _ = (2 ^ 6 * 3 ^ 3) ^ n := (mul_pow _ _ _).symm
      _ = (432 * 2 ^ 2) ^ n := by norm_num
      _ = 432 ^ n * (2 ^ 2) ^ n := mul_pow _ _ _
      _ = 432 ^ n * 2 ^ (2 * n) := by rw [← pow_mul]
  rw [h432] at hmul
  have hcomb : (6 * n).choose (3 * n) * (3 * n).choose (2 * n) ≤ 432 ^ n :=
    Nat.le_of_mul_le_mul_right hmul (by positivity)
  exact hP_le.trans hcomb

private lemma theta_six_mul_sub (n : ℕ) :
    θ (6 * n : ℕ) - θ (n : ℕ) ≤ (n : ℝ) * Real.log 432 := by
  have hdiff : θ (6 * n : ℕ) - θ (n : ℕ) =
      ∑ p ∈ (Ioc n (6 * n)).filter Nat.Prime, Real.log p := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, Nat.floor_natCast]
    have hsub : (Ioc 0 n).filter Nat.Prime ⊆ (Ioc 0 (6 * n)).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (by omega))
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, hle⟩, hp⟩, hnot⟩
      refine ⟨⟨?_, hle⟩, hp⟩
      by_contra h
      push Not at h
      exact hnot ⟨⟨hp.pos, h⟩, hp⟩
    · rintro ⟨⟨hgt, hle⟩, hp⟩
      refine ⟨⟨⟨by omega, hle⟩, hp⟩, ?_⟩
      rintro ⟨⟨_, hle'⟩, _⟩
      omega
  rw [hdiff]
  have hprod_pos : (0 : ℝ) < (∏ p ∈ (Ioc n (6 * n)).filter Nat.Prime, (p : ℝ)) := by
    refine Finset.prod_pos fun p hp => ?_
    exact_mod_cast (Finset.mem_filter.mp hp).2.pos
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero)]
  calc Real.log (∏ p ∈ (Ioc n (6 * n)).filter Nat.Prime, (p : ℝ))
      ≤ Real.log ((432 : ℝ) ^ n) := by
        apply Real.log_le_log hprod_pos
        rw [← Nat.cast_prod]
        exact_mod_cast prod_primes_Ioc_le_432_pow n
    _ = (n : ℝ) * Real.log 432 := Real.log_pow 432 n

private lemma theta_nat_le_linear_log :
    ∀ m : ℕ, 1 ≤ m →
      θ (m : ℕ) ≤ (Real.log 432 / 5) * (m : ℝ) +
        (6 * (Real.log 432 / 5) / Real.log 4) * Real.log (m : ℝ) + 12 * Real.log 4 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    set C : ℝ := Real.log 432 / 5
    set B : ℝ := 6 * C / Real.log 4
    set E : ℝ := 12 * Real.log 4
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hC_nonneg : 0 ≤ C := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
    have hB_nonneg : 0 ≤ B := div_nonneg (mul_nonneg (by norm_num) hC_nonneg) hlog4_pos.le
    by_cases hm12 : m < 12
    · have h1 : θ (m : ℕ) ≤ Real.log 4 * (m : ℝ) :=
        Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg m)
      have h2 : Real.log 4 * (m : ℝ) ≤ E := by
        dsimp [E]
        have hmle : (m : ℝ) ≤ 12 := by exact_mod_cast hm12.le
        nlinarith
      have h3 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
      have h4 : 0 ≤ C * (m : ℝ) := mul_nonneg hC_nonneg (Nat.cast_nonneg m)
      have h5 : 0 ≤ B * Real.log (m : ℝ) := mul_nonneg hB_nonneg h3
      linarith
    · push Not at hm12
      set k : ℕ := m / 6 + 1
      have hk1 : 1 ≤ k := by omega
      have hkm : k < m := by omega
      have hm_le : m ≤ 6 * k := by omega
      have h6k_le : 6 * k ≤ m + 6 := by omega
      have h4k_le : 4 * k ≤ m := by omega
      have hmono : θ (m : ℕ) ≤ θ (6 * k : ℕ) :=
        Chebyshev.theta_mono (by exact_mod_cast hm_le)
      have hstep := theta_six_mul_sub k
      have hih := ih k hkm hk1
      change θ (k : ℕ) ≤ C * (k : ℝ) + B * Real.log (k : ℝ) + E at hih
      have hlogk : Real.log (k : ℝ) ≤ Real.log (m : ℝ) - Real.log 4 := by
        rw [← Real.log_div (by positivity) (by norm_num)]
        apply Real.log_le_log (by exact_mod_cast hk1)
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
        exact_mod_cast (show (k : ℕ) * 4 ≤ m by omega)
      have h6k_real : (6 : ℝ) * (k : ℝ) ≤ (m : ℝ) + 6 := by exact_mod_cast h6k_le
      have hB_cancel : B * Real.log 4 = 6 * C := div_mul_cancel₀ (6 * C) hlog4_pos.ne'
      have hC_eq : C + Real.log 432 = 6 * C := by dsimp [C]; ring
      have h1 : θ (m : ℕ) ≤ (C + Real.log 432) * (k : ℝ) + B * Real.log (k : ℝ) + E := by
        linarith
      have h2 : (C + Real.log 432) * (k : ℝ) ≤ C * ((m : ℝ) + 6) := by
        rw [hC_eq]
        nlinarith
      have h3 : B * Real.log (k : ℝ) ≤ B * (Real.log (m : ℝ) - Real.log 4) :=
        mul_le_mul_of_nonneg_left hlogk hB_nonneg
      linarith

private lemma eventually_primeCounting_le_nine_fifths_log2 :
    ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (9 / 5 : ℝ) * Real.log 2 * x / Real.log x := by
  set C : ℝ := Real.log 432 / 5
  set B : ℝ := 6 * C / Real.log 4
  set E : ℝ := 12 * Real.log 4
  have hlog_lt : C < (9 / 5 : ℝ) * Real.log 2 := by
    dsimp [C]
    have h432 : (432 : ℝ) < (2 : ℝ) ^ (9 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by norm_num) h432
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  set δ : ℝ := ((9 / 5 : ℝ) * Real.log 2 - C) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlog_o : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (1 : ℝ)) :=
    isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)
  have hB_pos : 0 < |B| + 1 := by positivity
  have hlog_ev : ∀ᶠ x : ℝ in atTop, B * Real.log x ≤ (δ / 2) * x := by
    have h1 := hlog_o.bound (show 0 < (δ / 2) / (|B| + 1) by positivity)
    filter_upwards [h1, eventually_ge_atTop (2 : ℝ)] with x hx hx2
    rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by linarith)),
        abs_of_nonneg (show 0 ≤ x by linarith)] at hx
    have hB_le : B * Real.log x ≤ (|B| + 1) * Real.log x := by
      gcongr
      · exact Real.log_nonneg (by linarith)
      · linarith [le_abs_self B]
    have hmul := mul_le_mul_of_nonneg_left hx hB_pos.le
    have hcancel : (|B| + 1) * ((δ / 2) / (|B| + 1) * x) = (δ / 2) * x := by
      field_simp [hB_pos.ne']
    linarith
  have hE_ev : ∀ᶠ x : ℝ in atTop, E ≤ (δ / 2) * x := by
    filter_upwards [eventually_ge_atTop (2 * |E| / δ + 1)] with x hx
    have hE_le : E ≤ |E| := le_abs_self E
    have h1 : |E| ≤ (δ / 2) * x := by
      rw [mul_comm, ← div_le_iff₀ (by linarith : 0 < δ / 2)]
      have : |E| / (δ / 2) = 2 * |E| / δ := by ring
      linarith
    linarith
  have hint_ev := Chebyshev.integral_theta_div_log_sq_isLittleO.bound hδ
  filter_upwards [eventually_ge_atTop (2 : ℝ), hlog_ev, hE_ev, hint_ev] with x hx2 hBx hEx hint
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hfl1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 (by linarith)
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hC_nonneg : 0 ≤ C := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hB_nonneg : 0 ≤ B :=
    div_nonneg (mul_nonneg (by norm_num) hC_nonneg) (Real.log_pos (by norm_num)).le
  have htheta_x : θ x ≤ (C + δ) * x := by
    rw [Chebyshev.theta_eq_theta_coe_floor]
    have h1 := theta_nat_le_linear_log ⌊x⌋₊ hfl1
    change θ (⌊x⌋₊ : ℕ) ≤ C * (⌊x⌋₊ : ℝ) + B * Real.log (⌊x⌋₊ : ℝ) + E at h1
    have h2 : C * (⌊x⌋₊ : ℝ) ≤ C * x := mul_le_mul_of_nonneg_left hfl_le hC_nonneg
    have h3 : B * Real.log (⌊x⌋₊ : ℝ) ≤ B * Real.log x :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hfl1) hfl_le) hB_nonneg
    linarith
  have hterm1 : θ x / Real.log x ≤ (C + δ) * x / Real.log x :=
    div_le_div_of_nonneg_right htheta_x hlogx_pos.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ x / Real.log x by positivity)] at hint
  have hterm2 : ∫ t in (2 : ℝ)..x, θ t / (t * Real.log t ^ 2) ≤ δ * (x / Real.log x) :=
    (le_abs_self _).trans hint
  have hsum : (C + δ) * x / Real.log x + δ * (x / Real.log x) =
      (9 / 5 : ℝ) * Real.log 2 * x / Real.log x := by
    dsimp [δ]
    ring
  linarith

/-! ### Part B: Lyndon words and lower bound on `Nat.count IsA328596 N` -/

private def ofBits : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * ofBits l

private lemma ofBits_append (u v : List Bool) :
    ofBits (u ++ v) = ofBits u + 2 ^ u.length * ofBits v := by
  induction u with
  | nil => simp [ofBits]
  | cons b u ih =>
    simp only [List.cons_append, ofBits, ih, List.length_cons, pow_succ]
    ring

private lemma ofBits_lt_two_pow (w : List Bool) : ofBits w < 2 ^ w.length := by
  induction w with
  | nil => simp [ofBits]
  | cons b w ih =>
    cases b <;> simp [ofBits, pow_succ] <;> omega

private lemma ofBits_replicate_false (r : ℕ) : ofBits (List.replicate r false) = 0 := by
  induction r with
  | zero => simp [ofBits]
  | succ r ih => simp [List.replicate_succ, ofBits, ih]

private lemma ofBits_append_true_pos (u : List Bool) : 0 < ofBits (u ++ [true]) := by
  rw [ofBits_append]
  have h1 : ofBits [true] = 1 := rfl
  rw [h1, mul_one]
  positivity

private lemma ofBits_append_true_ge (u : List Bool) : 2 ^ u.length ≤ ofBits (u ++ [true]) := by
  rw [ofBits_append]
  have h1 : ofBits [true] = 1 := rfl
  rw [h1, mul_one]
  omega

private lemma bits_ofBits_append_true (u : List Bool) :
    (ofBits (u ++ [true])).bits = u ++ [true] := by
  induction u with
  | nil =>
    change Nat.bits 1 = [true]
    exact Nat.one_bits
  | cons b u ih =>
    have hpos : ofBits (u ++ [true]) ≠ 0 := (ofBits_append_true_pos u).ne'
    cases b
    · simp only [List.cons_append, ofBits, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [Nat.bit0_bits _ hpos, ih]
    · simp only [List.cons_append, ofBits, ↓reduceIte]
      rw [Nat.add_comm 1 _, Nat.bit1_bits, ih]

private lemma ofBits_bits (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ofBits]
    · rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hk2 : n = 2 * k := by omega
        have hk0 : k ≠ 0 := by omega
        rw [hk2, Nat.bit0_bits k hk0]
        simp [ofBits, ih k (by omega)]
      · rw [hk, Nat.bit1_bits k]
        simp [ofBits, ih k (by omega)]
        omega

private lemma bits_eq_append_true {n : ℕ} (hn : n ≠ 0) : ∃ u, n.bits = u ++ [true] := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · exact ⟨[], Nat.one_bits⟩
    · rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hk2 : n = 2 * k := by omega
        have hk0 : k ≠ 0 := by omega
        obtain ⟨u, hu⟩ := ih k (by omega) hk0
        exact ⟨false :: u, by rw [hk2, Nat.bit0_bits k hk0, hu]; rfl⟩
      · have hk0 : k ≠ 0 := by omega
        obtain ⟨u, hu⟩ := ih k (by omega) hk0
        exact ⟨true :: u, by rw [hk, Nat.bit1_bits k, hu]; rfl⟩

private lemma bits_length_of_bounds {n d : ℕ} (hd : 1 ≤ d)
    (hlo : 2 ^ (d - 1) ≤ n) (hhi : n < 2 ^ d) : n.bits.length = d := by
  have hn : n ≠ 0 := by
    have : 0 < 2 ^ (d - 1) := by positivity
    omega
  obtain ⟨u, hu⟩ := bits_eq_append_true hn
  have h1 : 2 ^ u.length ≤ n := by
    rw [← ofBits_bits n, hu]
    exact ofBits_append_true_ge u
  have h2 : n < 2 ^ (u.length + 1) := by
    rw [← ofBits_bits n, hu]
    simpa using ofBits_lt_two_pow (u ++ [true])
  have hlt1 : u.length < d := by
    by_contra h
    push Not at h
    have : 2 ^ d ≤ 2 ^ u.length := Nat.pow_le_pow_right (by norm_num) h
    omega
  have hlt2 : d - 1 < u.length + 1 := by
    by_contra h
    push Not at h
    have : 2 ^ (u.length + 1) ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) h
    omega
  rw [hu, List.length_append, List.length_singleton]
  omega

private lemma list_bool_lt_iff_exists_diff :
    ∀ {w₁ w₂ : List Bool}, w₁.length = w₂.length →
      (w₁ < w₂ ↔ ∃ i, ∃ (h1 : i < w₁.length) (h2 : i < w₂.length),
        (∀ j (hj1 : j < w₁.length) (hj2 : j < w₂.length), j < i → w₁[j] = w₂[j]) ∧
        w₁[i] = false ∧ w₂[i] = true)
  | [], [], _ => by simp
  | a :: t₁, b :: t₂, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have ih := list_bool_lt_iff_exists_diff hlen
    constructor
    · intro hlt
      cases a <;> cases b
      · have ht : t₁ < t₂ := by
          cases hlt with
          | rel h => exact absurd h (by decide)
          | cons h => exact h
        obtain ⟨i, h1, h2, hpre, hi1, hi2⟩ := ih.mp ht
        refine ⟨i + 1, by simp [h1], by simp [h2], ?_, by simp [hi1], by simp [hi2]⟩
        intro j hj1 hj2 hj
        cases j with
        | zero => rfl
        | succ j' => exact hpre j' (by simpa using hj1) (by simpa using hj2) (by omega)
      · exact ⟨0, by simp, by simp, fun j _ _ hj => by omega, rfl, rfl⟩
      · exfalso
        cases hlt with
        | rel h => exact absurd h (by decide)
      · have ht : t₁ < t₂ := by
          cases hlt with
          | rel h => exact absurd h (by decide)
          | cons h => exact h
        obtain ⟨i, h1, h2, hpre, hi1, hi2⟩ := ih.mp ht
        refine ⟨i + 1, by simp [h1], by simp [h2], ?_, by simp [hi1], by simp [hi2]⟩
        intro j hj1 hj2 hj
        cases j with
        | zero => rfl
        | succ j' => exact hpre j' (by simpa using hj1) (by simpa using hj2) (by omega)
    · rintro ⟨i, h1, h2, hpre, hi1, hi2⟩
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hi1 hi2
        subst hi1; subst hi2
        exact List.Lex.rel (by decide)
      | succ i' =>
        have hab : a = b := hpre 0 (by simp) (by simp) (by omega)
        subst hab
        apply List.Lex.cons
        apply ih.mpr
        refine ⟨i', by simpa using h1, by simpa using h2, ?_, by simpa using hi1, by simpa using hi2⟩
        intro j hj1 hj2 hj
        exact hpre (j + 1) (by simp [hj1]) (by simp [hj2]) (by omega)

private lemma list_bool_lt_append_left {a b c d : List Bool}
    (hlen : a.length = b.length) (hlt : a < b) : a ++ c < b ++ d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => cases hlt
    | cons _ _ => simp at hlen
  | cons x a ih =>
    cases b with
    | nil => simp at hlen
    | cons y b =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases hlt with
      | rel hxy => exact List.Lex.rel hxy
      | cons htail => exact List.Lex.cons (ih hlen htail)

private lemma list_bool_lt_of_append_left {p a b : List Bool}
    (hlt : p ++ a < p ++ b) : a < b := by
  induction p with
  | nil => simpa using hlt
  | cons x p ih =>
    cases hlt with
    | rel h => exact absurd h (lt_irrefl x)
    | cons htail => exact ih htail

private lemma getElem_rotate {w : List Bool} (k i : ℕ) (hi : i < (w.rotate k).length) :
    (w.rotate k)[i] = w[(i + k) % w.length]'(by
      rw [List.length_rotate] at hi
      exact Nat.mod_lt _ (by omega)) := by
  have hwlen : 0 < w.length := by rw [List.length_rotate] at hi; omega
  have hi' : i < w.length := by simpa [List.length_rotate] using hi
  simp only [List.rotate_eq_drop_append_take_mod]
  set r := k % w.length
  have hr : r < w.length := Nat.mod_lt _ hwlen
  by_cases h : i < (w.drop r).length
  · rw [List.getElem_append_left h, List.getElem_drop]
    have h1 : i + r < w.length := by rw [List.length_drop] at h; omega
    congr 1
    have h2 : (i + k) % w.length = (i + r) % w.length := by
      simp [r, Nat.add_mod]
    rw [h2, Nat.mod_eq_of_lt h1, Nat.add_comm]
  · rw [List.getElem_append_right (Nat.le_of_not_lt h), List.getElem_take]
    rw [List.length_drop] at h
    push Not at h
    have h1 : i - (w.length - r) < w.length := by omega
    congr 1
    have h2 : (i + k) % w.length = (i + r) % w.length := by
      simp [r, Nat.add_mod]
    rw [h2]
    have h3 : i + r = w.length + (i - (w.length - r)) := by omega
    rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp [List.length_drop]

private lemma isLyndon_ends_true {w : List Bool} (hw : IsLyndon w) (hlen : 2 ≤ w.length) :
    ∃ u, w = u ++ [true] := by
  have hne : w ≠ [] := hw.1
  obtain ⟨u, b, rfl⟩ : ∃ u b, w = u ++ [b] := by
    refine ⟨w.dropLast, w.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  cases b
  · exfalso
    have hu_len : 1 ≤ u.length := by simp at hlen; omega
    have hrot_lt : u ++ [false] < (u ++ [false]).rotate u.length :=
      hw.2 u.length (by omega) (by simp)
    rw [List.rotate_append_length_eq] at hrot_lt
    have hlen_eq : (u ++ [false]).length = ([false] ++ u).length := by simp
    obtain ⟨i, h1, h2, hpre, hi1, hi2⟩ := (list_bool_lt_iff_exists_diff hlen_eq).mp hrot_lt
    have hall : ∀ j (hj : j < (u ++ [false]).length), j < i → (u ++ [false])[j] = false := by
      intro j
      induction j with
      | zero =>
        intro hj h0i
        have := hpre 0 hj (by simp) h0i
        simpa using this
      | succ j ih =>
        intro hj hji
        have hEq := hpre (j + 1) hj (by simpa [hlen_eq] using hj) hji
        have hj_lt_u : j < u.length := by simp at hj; omega
        have hprev : (u ++ [false])[j]'(by simp; omega) = false :=
          ih (by simp; omega) (by omega)
        have hget1 : ([false] ++ u)[j + 1]'(by simpa [hlen_eq] using hj) = u[j] := by simp
        have hget2 : (u ++ [false])[j]'(by simp; omega) = u[j] := by
          rw [List.getElem_append_left hj_lt_u]
        rw [hEq, hget1, ← hget2, hprev]
    cases i with
    | zero => simp at hi2
    | succ i' =>
      have hi'_lt_u : i' < u.length := by simp at h1; omega
      have hget1 : ([false] ++ u)[i' + 1]'h2 = u[i'] := by simp
      have hget2 : (u ++ [false])[i']'(by simp; omega) = u[i'] := by
        rw [List.getElem_append_left hi'_lt_u]
      have hfalse := hall i' (by simp; omega) (by omega)
      rw [hget1, ← hget2, hfalse] at hi2
      exact Bool.false_ne_true hi2
  · exact ⟨u, rfl⟩

private lemma isA328596_two_pow (k : ℕ) : IsA328596 (2 ^ k) := by
  have hbits : (2 ^ k).bits = List.replicate k false ++ [true] := by
    induction k with
    | zero => simp [Nat.one_bits]
    | succ k ih =>
      rw [pow_succ', Nat.bit0_bits (2 ^ k) (by positivity), ih]
      simp [List.replicate_succ]
  unfold IsA328596
  rw [hbits]
  set w := List.replicate k false ++ [true]
  refine ⟨by simp [w], fun r hr0 hrl => ?_⟩
  have hlenw : w.length = k + 1 := by simp [w]
  rw [hlenw] at hrl
  apply (list_bool_lt_iff_exists_diff (by simp)).mpr
  refine ⟨k - r, by omega, by rw [List.length_rotate]; omega, ?_, ?_, ?_⟩
  · intro j hj1 hj2 hj
    rw [getElem_rotate]
    have hj_lt : j < k := by omega
    have hjr_lt : j + r < k := by omega
    have hmod : (j + r) % w.length = j + r := Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    have hL : w[j]'hj1 = false := by
      simp only [w]
      rw [List.getElem_append_left (by simp [hj_lt])]
      simp
    have hR : w[j + r]'(by omega) = false := by
      simp only [w]
      rw [List.getElem_append_left (by simp [hjr_lt])]
      simp
    rw [hL, hR]
  · have hlt : k - r < k := by omega
    simp only [w]
    rw [List.getElem_append_left (by simp [hlt])]
    simp
  · rw [getElem_rotate]
    have hmod : (k - r + r) % w.length = k := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [hmod]
    simp [w, List.getElem_append_right]

private lemma infinite_isA328596 : {n : ℕ | IsA328596 n}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 ^ k) ?_ isA328596_two_pow
  exact Nat.pow_right_injective (by norm_num)

private lemma lyndon_not_prefix_drop {u : List Bool} (hu : IsLyndon u) {k : ℕ}
    (hk0 : 0 < k) (hkl : k < u.length) :
    ∃ i, ∃ (h1 : i < u.length - k),
      (∀ j (hj : j < u.length - k), j < i → u[j]'(by omega) = u[k + j]'(by omega)) ∧
      u[i]'(by omega) = false ∧ u[k + i]'(by omega) = true := by
  have hlt : u < u.rotate k := hu.2 k hk0 hkl
  obtain ⟨i, h1, h2, hpre, hi1, hi2⟩ :=
    (list_bool_lt_iff_exists_diff (by simp)).mp hlt
  by_cases hi_lt : i < u.length - k
  · refine ⟨i, hi_lt, ?_, hi1, ?_⟩
    · intro j hj hji
      have h := hpre j (by omega) (by rw [List.length_rotate]; omega) hji
      rw [getElem_rotate] at h
      have hmod : (j + k) % u.length = k + j := by
        rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
      simpa [hmod] using h
    · rw [getElem_rotate] at hi2
      have hmod : (i + k) % u.length = k + i := by
        rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
      simpa [hmod] using hi2
  · exfalso
    push Not at hi_lt
    set m := u.length - k
    have hm0 : 0 < m := by omega
    have hml : m < u.length := by omega
    have htake_eq_drop : u.take m = u.drop k := by
      apply List.ext_getElem
      · simp [m]
      · intro j hj1 hj2
        have hjm : j < m := by simp [m] at hj1; omega
        have h := hpre j (by omega) (by rw [List.length_rotate]; omega) (by omega)
        rw [getElem_rotate] at h
        have hmod : (j + k) % u.length = k + j := by
          rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
        simp only [List.getElem_take, List.getElem_drop]
        simpa [hmod] using h
    have hrot_k : u.rotate k = u.take m ++ u.take k := by
      rw [List.rotate_eq_drop_append_take hkl.le, htake_eq_drop]
    have hu_split : u = u.take m ++ u.drop m := (List.take_append_drop m u).symm
    have hdrop_lt_take : u.drop m < u.take k := by
      rw [hrot_k] at hlt
      nth_rw 1 [hu_split] at hlt
      exact list_bool_lt_of_append_left hlt
    have hrot_m_lt : u.rotate m < u := by
      rw [List.rotate_eq_drop_append_take hml.le]
      conv_rhs => rw [← List.take_append_drop k u]
      exact list_bool_lt_append_left (by simp [m]; omega) hdrop_lt_take
    have hu_lt_rot_m : u < u.rotate m := hu.2 m hm0 hml
    exact lt_asymm hu_lt_rot_m hrot_m_lt

private lemma isLyndon_suffix_ext {u v : List Bool} {r : ℕ}
    (hu : IsLyndon u) (hv : ∃ v', v = v' ++ [true])
    (hzeros : ∀ i (hi : i < u.length), i < r + v.length → u[i] = false)
    (hlen : r + v.length ≤ u.length) :
    IsLyndon (u ++ List.replicate r false ++ v) := by
  set w := u ++ List.replicate r false ++ v
  have hne : w ≠ [] := by
    intro h
    simp [w] at h
    exact hu.1 h.1
  refine ⟨hne, fun k hk0 hkl => ?_⟩
  have hwlen : w.length = u.length + r + v.length := by simp [w]; omega
  by_cases hku : k < u.length
  · obtain ⟨i, hi_lt, hpre, hi1, hi2⟩ := lyndon_not_prefix_drop hu hk0 hku
    apply (list_bool_lt_iff_exists_diff (by simp)).mpr
    refine ⟨i, by omega, by rw [List.length_rotate]; omega, ?_, ?_, ?_⟩
    · intro j hj1 hj2 hji
      rw [getElem_rotate]
      have hmod : (j + k) % w.length = k + j := by
        rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod]
      have hL : w[j]'hj1 = u[j]'(by omega) := by
        simp only [w, List.append_assoc]
        rw [List.getElem_append_left (by omega)]
      have hR : w[k + j]'(by omega) = u[k + j]'(by omega) := by
        simp only [w, List.append_assoc]
        rw [List.getElem_append_left (by omega)]
      rw [hL, hR]
      exact hpre j (by omega) hji
    · simp only [w, List.append_assoc]
      rw [List.getElem_append_left (by omega)]
      exact hi1
    · rw [getElem_rotate]
      have hmod : (i + k) % w.length = k + i := by
        rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod]
      simp only [w, List.append_assoc]
      rw [List.getElem_append_left (by omega)]
      exact hi2
  · push Not at hku
    obtain ⟨v', hv'⟩ := hv
    have hw_last : w[w.length - 1]'(by omega) = true := by
      have hvlen : v.length = v'.length + 1 := by simp [hv']
      have hidx : (u ++ List.replicate r false).length ≤ w.length - 1 := by
        simp [w]; omega
      simp only [w]
      rw [List.getElem_append_right hidx]
      simp only [hv']
      have heq : w.length - 1 - (u ++ List.replicate r false).length = v'.length := by
        simp [w, hvlen]; omega
      simp only [heq]
      simp
    set t := w.length - 1 - k
    have ht_lt : t < r + v.length := by omega
    have hrot_t : (w.rotate k)[t]'(by rw [List.length_rotate]; omega) = true := by
      rw [getElem_rotate]
      have hmod : (t + k) % w.length = w.length - 1 := by
        rw [show t + k = w.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      simpa [hmod] using hw_last
    have hex : ∃ j, ∃ (_ : j < r + v.length),
        (w.rotate k)[j]'(by rw [List.length_rotate]; omega) = true :=
      ⟨t, ht_lt, hrot_t⟩
    classical
    let i := Nat.find hex
    obtain ⟨hi_lt_rv, hi_true⟩ : ∃ (_ : i < r + v.length),
        (w.rotate k)[i]'(by rw [List.length_rotate]; omega) = true :=
      Nat.find_spec hex
    apply (list_bool_lt_iff_exists_diff (by simp)).mpr
    refine ⟨i, by omega, by rw [List.length_rotate]; omega, ?_, ?_, hi_true⟩
    · intro j hj1 hj2 hji
      have hj_rv : j < r + v.length := by omega
      have hnot : ¬ (w.rotate k)[j]'hj2 = true := by
        intro htrue
        exact Nat.find_min hex hji ⟨hj_rv, htrue⟩
      have hR : (w.rotate k)[j]'hj2 = false := by
        cases hval : (w.rotate k)[j]'hj2 <;> simp_all
      have hL : w[j]'hj1 = false := by
        simp only [w, List.append_assoc]
        rw [List.getElem_append_left (by omega)]
        exact hzeros j (by omega) hj_rv
      rw [hL, hR]
    · simp only [w, List.append_assoc]
      rw [List.getElem_append_left (by omega)]
      exact hzeros i (by omega) hi_lt_rv

private lemma suffix_ext_inj {u₁ u₂ v₁ v₂ : List Bool} {r₁ r₂ : ℕ}
    (hu₁ : ∃ p₁, u₁ = p₁ ++ [true]) (hu₂ : ∃ p₂, u₂ = p₂ ++ [true])
    (hvlen : v₁.length = v₂.length)
    (heq : u₁ ++ List.replicate r₁ false ++ v₁ = u₂ ++ List.replicate r₂ false ++ v₂) :
    v₁ = v₂ ∧ r₁ = r₂ ∧ u₁ = u₂ := by
  have hv_eq : v₁ = v₂ := by
    have hlen_tot := congrArg List.length heq
    simp only [List.length_append] at hlen_tot
    have hpre_len : (u₁ ++ List.replicate r₁ false).length =
        (u₂ ++ List.replicate r₂ false).length := by
      simp only [List.length_append]
      omega
    exact (List.append_inj heq hpre_len).2
  subst hv_eq
  have h1 : u₁ ++ List.replicate r₁ false = u₂ ++ List.replicate r₂ false :=
    List.append_cancel_right heq
  obtain ⟨p₁, rfl⟩ := hu₁
  obtain ⟨p₂, rfl⟩ := hu₂
  have hlen1 := congrArg List.length h1
  simp only [List.length_append, List.length_singleton, List.length_replicate] at hlen1
  have hr_eq : r₁ = r₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hidx_lt : p₁.length < ((p₁ ++ [true]) ++ List.replicate r₁ false).length := by
        simp
      have hget := congrArg (fun l => l[p₁.length]?) h1
      have hL : ((p₁ ++ [true]) ++ List.replicate r₁ false)[p₁.length]? = some true := by
        rw [List.getElem?_eq_getElem hidx_lt, List.getElem_append_left (by simp)]
        simp
      have hidx_ge : (p₂ ++ [true]).length ≤ p₁.length := by simp; omega
      have hidx_lt2 : p₁.length < ((p₂ ++ [true]) ++ List.replicate r₂ false).length := by
        simp; omega
      have hR : ((p₂ ++ [true]) ++ List.replicate r₂ false)[p₁.length]? = some false := by
        rw [List.getElem?_eq_getElem hidx_lt2, List.getElem_append_right hidx_ge]
        simp
      rw [hL, hR] at hget
      simp at hget
    · have hidx_lt : p₂.length < ((p₂ ++ [true]) ++ List.replicate r₂ false).length := by
        simp
      have hget := congrArg (fun l => l[p₂.length]?) h1
      have hR : ((p₂ ++ [true]) ++ List.replicate r₂ false)[p₂.length]? = some true := by
        rw [List.getElem?_eq_getElem hidx_lt, List.getElem_append_left (by simp)]
        simp
      have hidx_ge : (p₁ ++ [true]).length ≤ p₂.length := by simp; omega
      have hidx_lt1 : p₂.length < ((p₁ ++ [true]) ++ List.replicate r₁ false).length := by
        simp; omega
      have hL : ((p₁ ++ [true]) ++ List.replicate r₁ false)[p₂.length]? = some false := by
        rw [List.getElem?_eq_getElem hidx_lt1, List.getElem_append_right hidx_ge]
        simp
      rw [hL, hR] at hget
      simp at hget
  subst hr_eq
  exact ⟨rfl, rfl, List.append_cancel_right h1⟩

/-! ### Counting Lyndon words of length `d` starting with `h` zeros -/

private def rotFn {d : ℕ} (f : Fin d → Bool) (k : ℕ) : Fin d → Bool :=
  fun i => f ⟨(i.val + k) % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩

private lemma ofFn_rotFn {d : ℕ} (f : Fin d → Bool) (k : ℕ) :
    List.ofFn (rotFn f k) = (List.ofFn f).rotate k := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.getElem_ofFn, getElem_rotate]
    simp [rotFn]

private lemma rotFn_add {d : ℕ} (f : Fin d → Bool) (a b : ℕ) :
    rotFn (rotFn f a) b = rotFn f (a + b) := by
  ext i
  simp only [rotFn]
  congr 1
  ext
  simp only [Nat.mod_add_mod]
  congr 1
  omega

private lemma rotFn_zero {d : ℕ} (f : Fin d → Bool) : rotFn f 0 = f := by
  ext ⟨i, hi⟩
  simp [rotFn, Nat.mod_eq_of_lt hi]

private lemma rotFn_length {d : ℕ} (f : Fin d → Bool) : rotFn f d = f := by
  ext ⟨i, hi⟩
  simp [rotFn, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma rotate_gcd_eq {w : List Bool} {a b : ℕ}
    (ha : w.rotate a = w) (hb : w.rotate b = w) : w.rotate (Nat.gcd a b) = w := by
  have hmul : ∀ {c : ℕ}, w.rotate c = w → ∀ q, w.rotate (c * q) = w := by
    intro c hc q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, hc]
  have hmod : ∀ {x y : ℕ}, w.rotate x = w → w.rotate y = w → w.rotate (y % x) = w := by
    intro x y hx hy
    have hdiv := (Nat.div_add_mod y x).symm
    have h1 := hy
    rw [hdiv, ← List.rotate_rotate, hmul hx] at h1
    exact h1
  induction a, b using Nat.gcd.induction with
  | H0 b => simpa using hb
  | H1 a b ha_pos ih => rw [Nat.gcd_rec]; exact ih (hmod ha hb) ha

private noncomputable def AperiodicSet (d : ℕ) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun f => ∀ k, 0 < k → k < d → (List.ofFn f).rotate k ≠ List.ofFn f

private noncomputable def LyndonSet (d : ℕ) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun f => IsLyndon (List.ofFn f)

private noncomputable def LyndonZeros (d h : ℕ) : Finset (Fin d → Bool) :=
  (LyndonSet d).filter fun f => ∀ i : Fin d, i.val < h → f i = false

private noncomputable def HasZeroBlock (d h : ℕ) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun f =>
    ∃ t, ∃ (ht : t < d / h), ∀ s (hs : s < h), f ⟨t * h + s, by
      have h1 : (t + 1) * h ≤ (d / h) * h := Nat.mul_le_mul_right h (by omega)
      have h2 : (d / h) * h ≤ d := Nat.div_mul_le_self d h
      nlinarith⟩ = false

private lemma card_periodic_le (d : ℕ) (hd : 1 ≤ d) :
    (Finset.univ \ AperiodicSet d).card ≤ d * 2 ^ (d / 2) := by
  have hsub : Finset.univ \ AperiodicSet d ⊆
      (Finset.Ioo 0 d).biUnion fun k =>
        Finset.univ.filter fun f : Fin d → Bool => (List.ofFn f).rotate k = List.ofFn f := by
    intro f hf
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, AperiodicSet, Finset.mem_filter,
      not_forall, not_not] at hf
    obtain ⟨k, hk0, hkd, hrot⟩ := hf
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Ioo.mpr ⟨hk0, hkd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrot⟩⟩
  calc (Finset.univ \ AperiodicSet d).card
      ≤ ((Finset.Ioo 0 d).biUnion fun k =>
          Finset.univ.filter fun f : Fin d → Bool => (List.ofFn f).rotate k = List.ofFn f).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.Ioo 0 d,
          (Finset.univ.filter fun f : Fin d → Bool => (List.ofFn f).rotate k = List.ofFn f).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.Ioo 0 d, 2 ^ (d / 2) := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Finset.mem_Ioo] at hk
        set g := Nat.gcd k d
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hk.1
        have hg_dvd : g ∣ d := Nat.gcd_dvd_right k d
        have hg_lt : g < d := lt_of_le_of_lt (Nat.gcd_le_left d hk.1) hk.2
        have hg_le : g ≤ d / 2 := by
          obtain ⟨q, hq⟩ := hg_dvd
          have hq2 : 2 ≤ q := by
            rcases q with _ | _ | q
            · simp at hq; omega
            · simp at hq; omega
            · omega
          have : 2 * g ≤ d := by rw [hq]; nlinarith
          omega
        let restr : (Fin d → Bool) → (Fin g → Bool) :=
          fun f j => f ⟨j.val, lt_trans j.isLt hg_lt⟩
        have hinj : Set.InjOn restr
            (Finset.univ.filter fun f : Fin d → Bool => (List.ofFn f).rotate k = List.ofFn f) := by
          intro f₁ hf₁ f₂ hf₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
          have hrot1 : (List.ofFn f₁).rotate g = List.ofFn f₁ :=
            rotate_gcd_eq hf₁ (by simpa using List.rotate_length (List.ofFn f₁))
          have hrot2 : (List.ofFn f₂).rotate g = List.ofFn f₂ :=
            rotate_gcd_eq hf₂ (by simpa using List.rotate_length (List.ofFn f₂))
          have hper : ∀ (f : Fin d → Bool), (List.ofFn f).rotate g = List.ofFn f →
              ∀ i : Fin d, f i = f ⟨i.val % g, lt_trans (Nat.mod_lt _ hg_pos) hg_lt⟩ := by
            intro f hf ⟨i, hi⟩
            have hmul : ∀ q, (List.ofFn f).rotate (g * q) = List.ofFn f := by
              intro q
              induction q with
              | zero => simp
              | succ q ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, hf]
            have hget := congrArg (fun l => l[i % g]?) (hmul (i / g))
            have hL : ((List.ofFn f).rotate (g * (i / g)))[i % g]? = some (f ⟨i, hi⟩) := by
              have hlt : i % g < ((List.ofFn f).rotate (g * (i / g))).length := by
                simp; exact lt_trans (Nat.mod_lt _ hg_pos) hg_lt
              rw [List.getElem?_eq_getElem hlt, getElem_rotate]
              simp only [List.length_ofFn, List.getElem_ofFn]
              congr 2
              ext
              have hdiv : i % g + g * (i / g) = i := by
                rw [Nat.add_comm]; exact Nat.div_add_mod i g
              simp only [hdiv, Nat.mod_eq_of_lt hi]
            have hR : (List.ofFn f)[i % g]? =
                some (f ⟨i % g, lt_trans (Nat.mod_lt _ hg_pos) hg_lt⟩) := by
              have hlt : i % g < (List.ofFn f).length := by
                simp; exact lt_trans (Nat.mod_lt _ hg_pos) hg_lt
              rw [List.getElem?_eq_getElem hlt, List.getElem_ofFn]
            rw [hL, hR] at hget
            exact Option.some.inj hget
          ext i
          rw [hper f₁ hrot1 i, hper f₂ hrot2 i]
          have := congrFun heq ⟨i.val % g, Nat.mod_lt _ hg_pos⟩
          simpa [restr] using this
        calc (Finset.univ.filter fun f : Fin d → Bool => (List.ofFn f).rotate k = List.ofFn f).card
            = ((Finset.univ.filter fun f : Fin d → Bool =>
                (List.ofFn f).rotate k = List.ofFn f).image restr).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset (Fin g → Bool)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = 2 ^ g := by simp
          _ ≤ 2 ^ (d / 2) := Nat.pow_le_pow_right (by norm_num) hg_le
    _ = (Finset.Ioo 0 d).card * 2 ^ (d / 2) := by simp
    _ ≤ d * 2 ^ (d / 2) := by
        gcongr
        simp [Nat.card_Ioo]

private lemma card_no_zero_block_le (d h : ℕ) (hh : 1 ≤ h) :
    (Finset.univ \ HasZeroBlock d h).card ≤ (2 ^ h - 1) ^ (d / h) * 2 ^ (d % h) := by
  set q := d / h
  set r := d % h
  have hdiv : q * h + r = d := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod d h
  let NonZero := { b : Fin h → Bool // b ≠ fun _ => false }
  let encode : (Fin d → Bool) → (Fin q → Fin h → Bool) × (Fin r → Bool) :=
    fun f =>
      (fun t s => f ⟨t.val * h + s.val, by
        have : (t.val + 1) * h ≤ q * h := Nat.mul_le_mul_right h t.isLt
        nlinarith [s.isLt]⟩,
       fun j => f ⟨q * h + j.val, by omega⟩)
  have hinj : Function.Injective encode := by
    intro f₁ f₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    ext ⟨i, hi⟩
    by_cases hlt : i < q * h
    · have ht : i / h < q := (Nat.div_lt_iff_lt_mul (by omega)).2 hlt
      have hs : i % h < h := Nat.mod_lt _ (by omega)
      have hval := congrFun (congrFun h1 ⟨i / h, ht⟩) ⟨i % h, hs⟩
      have heq_idx : i / h * h + i % h = i := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod i h
      simpa [encode, heq_idx] using hval
    · push Not at hlt
      have hj : i - q * h < r := by omega
      have hval := congrFun h2 ⟨i - q * h, hj⟩
      have heq_idx : q * h + (i - q * h) = i := by omega
      simpa [encode, heq_idx] using hval
  let targetBlocks : Finset (Fin h → Bool) := Finset.univ.erase (fun _ => false)
  let target : Finset ((Fin q → Fin h → Bool) × (Fin r → Bool)) :=
    (Fintype.piFinset fun _ : Fin q => targetBlocks) ×ˢ Finset.univ
  have himg : (Finset.univ \ HasZeroBlock d h).image encode ⊆ target := by
    intro p hp
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, HasZeroBlock, Finset.mem_filter] at hf
    push Not at hf
    simp only [target, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ, and_true,
      targetBlocks, Finset.mem_erase, ne_eq]
    intro t hzero
    obtain ⟨s, hs, hne⟩ := hf t.val t.isLt
    have hEq := congrFun hzero ⟨s, hs⟩
    exact hne hEq
  calc (Finset.univ \ HasZeroBlock d h).card
      = ((Finset.univ \ HasZeroBlock d h).image encode).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ target.card := Finset.card_le_card himg
    _ = (2 ^ h - 1) ^ q * 2 ^ r := by
        simp [target, targetBlocks, Fintype.card_piFinset]

private lemma card_aperiodic_zero_block_le (d h : ℕ) (hd : 1 ≤ d) :
    (AperiodicSet d ∩ HasZeroBlock d h).card ≤ d * (LyndonZeros d h).card := by
  have hsub : AperiodicSet d ∩ HasZeroBlock d h ⊆
      ((LyndonZeros d h) ×ˢ Finset.range d).image (fun p => rotFn p.1 p.2) := by
    intro f hf
    simp only [Finset.mem_inter] at hf
    obtain ⟨haper, hzb⟩ := hf
    simp only [AperiodicSet, Finset.mem_filter, Finset.mem_univ, true_and] at haper
    simp only [HasZeroBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hzb
    obtain ⟨k₀, hk₀_mem, hk₀_min⟩ :=
      Finset.exists_min_image (Finset.range d) (fun k => List.ofFn (rotFn f k))
        ⟨0, Finset.mem_range.mpr hd⟩
    have hk₀_lt : k₀ < d := Finset.mem_range.mp hk₀_mem
    set g := rotFn f k₀
    have hg_lyndon : IsLyndon (List.ofFn g) := by
      refine ⟨by simp; omega, fun r hr0 hrd => ?_⟩
      simp only [List.length_ofFn] at hrd
      have hrot_eq : (List.ofFn g).rotate r = List.ofFn (rotFn f ((k₀ + r) % d)) := by
        rw [ofFn_rotFn, List.rotate_rotate, ← List.rotate_mod _ (k₀ + r)]
        simp [ofFn_rotFn]
      rw [hrot_eq]
      have hle : List.ofFn g ≤ List.ofFn (rotFn f ((k₀ + r) % d)) :=
        hk₀_min ((k₀ + r) % d) (Finset.mem_range.mpr (Nat.mod_lt _ hd))
      refine lt_of_le_of_ne hle ?_
      intro heq
      rw [← hrot_eq] at heq
      have h1 : (List.ofFn f).rotate k₀ = ((List.ofFn f).rotate k₀).rotate r := by
        simpa [g, ofFn_rotFn] using heq
      have h2 := congrArg (fun l => l.rotate (d - k₀)) h1
      simp only [List.rotate_rotate] at h2
      have hL : (List.ofFn f).rotate (k₀ + (d - k₀)) = List.ofFn f := by
        rw [Nat.add_sub_cancel' hk₀_lt.le]
        simpa using List.rotate_length (List.ofFn f)
      have hR : (List.ofFn f).rotate (k₀ + r + (d - k₀)) = (List.ofFn f).rotate r := by
        have : k₀ + r + (d - k₀) = d + r := by omega
        rw [this, ← List.rotate_rotate]
        simpa using congrArg (fun l => l.rotate r) (List.rotate_length (List.ofFn f))
      rw [hL, hR] at h2
      exact haper r hr0 hrd h2.symm
    have hg_zeros : ∀ i : Fin d, i.val < h → g i = false := by
      obtain ⟨t, ht, hblock⟩ := hzb
      have hth_lt : t * h < d := by
        have : (t + 1) * h ≤ (d / h) * h := Nat.mul_le_mul_right h (by omega)
        have : (d / h) * h ≤ d := Nat.div_mul_le_self d h
        nlinarith
      have hle_zb : List.ofFn g ≤ List.ofFn (rotFn f (t * h)) :=
        hk₀_min (t * h) (Finset.mem_range.mpr hth_lt)
      have hzb_zeros : ∀ s (hs : s < d), s < h → rotFn f (t * h) ⟨s, hs⟩ = false := by
        intro s hs hsh
        simp only [rotFn]
        have hsum_lt : s + t * h < d := by
          have : (t + 1) * h ≤ (d / h) * h := Nat.mul_le_mul_right h (by omega)
          have : (d / h) * h ≤ d := Nat.div_mul_le_self d h
          nlinarith
        have hmod : (s + t * h) % d = t * h + s := by
          rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
        simpa [hmod] using hblock s hsh
      by_contra hnot
      push Not at hnot
      have hex : ∃ j, ∃ (hj : j < d), j < h ∧ g ⟨j, hj⟩ = true := by
        obtain ⟨⟨j, hj⟩, hjh, hne⟩ := hnot
        refine ⟨j, hj, hjh, ?_⟩
        cases hval : g ⟨j, hj⟩ <;> simp_all
      classical
      let j₀ := Nat.find hex
      obtain ⟨hj₀_d, hj₀_h, hj₀_t⟩ : ∃ (hj : j₀ < d), j₀ < h ∧ g ⟨j₀, hj⟩ = true :=
        Nat.find_spec hex
      have hlt_zb : List.ofFn (rotFn f (t * h)) < List.ofFn g := by
        apply (list_bool_lt_iff_exists_diff (by simp)).mpr
        refine ⟨j₀, by simp [hj₀_d], by simp [hj₀_d], ?_, ?_, ?_⟩
        · intro j hj1 hj2 hjj
          simp only [List.length_ofFn] at hj1 hj2
          simp only [List.getElem_ofFn]
          have hL : rotFn f (t * h) ⟨j, hj1⟩ = false := hzb_zeros j hj1 (by omega)
          have hR : g ⟨j, hj2⟩ = false := by
            by_contra hne
            have htrue : g ⟨j, hj2⟩ = true := by cases hval : g ⟨j, hj2⟩ <;> simp_all
            exact Nat.find_min hex hjj ⟨hj2, by omega, htrue⟩
          rw [hL, hR]
        · simp only [List.getElem_ofFn]
          exact hzb_zeros j₀ hj₀_d hj₀_h
        · simp only [List.getElem_ofFn]
          exact hj₀_t
      exact not_lt_of_ge hle_zb hlt_zb
    refine Finset.mem_image.mpr ⟨(g, (d - k₀) % d), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr (Nat.mod_lt _ hd)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_lyndon⟩, hg_zeros⟩
    · dsimp only
      rw [rotFn_add]
      ext ⟨i, hi⟩
      simp only [rotFn]
      congr 1
      ext
      by_cases hk0 : k₀ = 0
      · subst hk0
        simp [Nat.mod_eq_of_lt hi]
      · have hmod : (d - k₀) % d = d - k₀ := Nat.mod_eq_of_lt (by omega)
        simp only [hmod, show i + (k₀ + (d - k₀)) = i + d by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hi]
  calc (AperiodicSet d ∩ HasZeroBlock d h).card
      ≤ (((LyndonZeros d h) ×ˢ Finset.range d).image (fun p => rotFn p.1 p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ ((LyndonZeros d h) ×ˢ Finset.range d).card := Finset.card_image_le
    _ = d * (LyndonZeros d h).card := by rw [Finset.card_product, Finset.card_range, mul_comm]

private lemma lyndonZeros_card_lower_bound (d h : ℕ) (hd : 1 ≤ d) (hh : 1 ≤ h) :
    (2 : ℝ) ^ d - (d : ℝ) * (2 : ℝ) ^ (d / 2) -
      ((2 ^ h - 1 : ℝ) / (2 : ℝ) ^ h) ^ (d / h) * (2 : ℝ) ^ d ≤
      (d : ℝ) * ((LyndonZeros d h).card : ℝ) := by
  have h1 : (Finset.univ : Finset (Fin d → Bool)).card ≤
      (AperiodicSet d ∩ HasZeroBlock d h).card +
      (Finset.univ \ AperiodicSet d).card +
      (Finset.univ \ HasZeroBlock d h).card := by
    have hsub : (Finset.univ : Finset (Fin d → Bool)) ⊆
        (AperiodicSet d ∩ HasZeroBlock d h) ∪
        ((Finset.univ \ AperiodicSet d) ∪ (Finset.univ \ HasZeroBlock d h)) := by
      intro f _
      by_cases hA : f ∈ AperiodicSet d
      · by_cases hB : f ∈ HasZeroBlock d h
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hA, hB⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hB⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hA⟩))
    calc (Finset.univ : Finset (Fin d → Bool)).card
        ≤ ((AperiodicSet d ∩ HasZeroBlock d h) ∪
            ((Finset.univ \ AperiodicSet d) ∪ (Finset.univ \ HasZeroBlock d h))).card :=
          Finset.card_le_card hsub
      _ ≤ (AperiodicSet d ∩ HasZeroBlock d h).card +
            ((Finset.univ \ AperiodicSet d) ∪ (Finset.univ \ HasZeroBlock d h)).card :=
          Finset.card_union_le _ _
      _ ≤ (AperiodicSet d ∩ HasZeroBlock d h).card +
            ((Finset.univ \ AperiodicSet d).card + (Finset.univ \ HasZeroBlock d h).card) := by
          gcongr; exact Finset.card_union_le _ _
      _ = _ := by omega
  have huniv : (Finset.univ : Finset (Fin d → Bool)).card = 2 ^ d := by simp
  rw [huniv] at h1
  have h2 := card_aperiodic_zero_block_le d h hd
  have h3 := card_periodic_le d hd
  have h4 := card_no_zero_block_le d h hh
  have hnat : 2 ^ d ≤ d * (LyndonZeros d h).card + d * 2 ^ (d / 2) +
      (2 ^ h - 1) ^ (d / h) * 2 ^ (d % h) := by omega
  have hreal : (2 : ℝ) ^ d ≤ (d : ℝ) * ((LyndonZeros d h).card : ℝ) +
      (d : ℝ) * (2 : ℝ) ^ (d / 2) + ((2 ^ h - 1 : ℕ) : ℝ) ^ (d / h) * (2 : ℝ) ^ (d % h) := by
    exact_mod_cast hnat
  have hcast : ((2 ^ h - 1 : ℕ) : ℝ) = (2 : ℝ) ^ h - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow h 2 (by norm_num))]
    simp
  rw [hcast] at hreal
  have hterm : ((2 : ℝ) ^ h - 1) ^ (d / h) * (2 : ℝ) ^ (d % h) =
      (((2 : ℝ) ^ h - 1) / (2 : ℝ) ^ h) ^ (d / h) * (2 : ℝ) ^ d := by
    have hpow : (2 : ℝ) ^ d = ((2 : ℝ) ^ h) ^ (d / h) * (2 : ℝ) ^ (d % h) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod d h]
    rw [div_pow, hpow]
    have hne : ((2 : ℝ) ^ h) ^ (d / h) ≠ 0 := by positivity
    field_simp [hne]
  rw [hterm] at hreal
  linarith

private lemma eventually_lyndonZeros_ge (h : ℕ) (hh : 1 ≤ h) :
    ∀ᶠ d : ℕ in atTop,
      (99 / 100 : ℝ) * (2 : ℝ) ^ d / (d : ℝ) ≤ ((LyndonZeros d h).card : ℝ) := by
  have hterm1 : Tendsto (fun d : ℕ => (d : ℝ) * (2 : ℝ) ^ (d / 2) / (2 : ℝ) ^ d) atTop (nhds 0) := by
    have hbase : Tendsto (fun d : ℕ => (d : ℝ) * (1 / Real.sqrt 2) ^ d) atTop (nhds 0) := by
      have h1 : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
      have h2 : 1 / Real.sqrt 2 < 1 := by
        rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
        exact Real.lt_sqrt_of_sq_lt (by norm_num)
      have := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
        (r := 1 / Real.sqrt 2) (by rw [abs_of_pos h1]; exact h2)
      simpa using this
    refine squeeze_zero (fun d => by positivity) (fun d => ?_)
      (by simpa only [mul_zero] using hbase.const_mul 2)
    have hpow_le : (2 : ℝ) ^ (d / 2) / (2 : ℝ) ^ d ≤ 2 * (1 / Real.sqrt 2) ^ d := by
      have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h1 : (2 : ℝ) ^ d = (Real.sqrt 2) ^ (2 * d) := by
        rw [pow_mul, hsqrt_sq]
      have h2 : (2 : ℝ) ^ (d / 2) = (Real.sqrt 2) ^ (2 * (d / 2)) := by
        rw [pow_mul, hsqrt_sq]
      rw [h1, h2, one_div, inv_pow]
      have hle_exp : 2 * (d / 2) ≤ d := by omega
      have hsqrt_ge1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      have h3 : Real.sqrt 2 ^ (2 * (d / 2)) ≤ Real.sqrt 2 ^ d :=
        pow_le_pow_right₀ hsqrt_ge1 hle_exp
      rw [div_le_iff₀ (by positivity)]
      calc Real.sqrt 2 ^ (2 * (d / 2))
          ≤ Real.sqrt 2 ^ d := h3
        _ ≤ 2 * Real.sqrt 2 ^ d := by linarith [show (0 : ℝ) ≤ Real.sqrt 2 ^ d by positivity]
        _ = 2 * (Real.sqrt 2 ^ d)⁻¹ * Real.sqrt 2 ^ (2 * d) := by
            rw [show 2 * d = d + d by omega, pow_add]
            field_simp [show Real.sqrt 2 ^ d ≠ 0 by positivity]
    calc (d : ℝ) * (2 : ℝ) ^ (d / 2) / (2 : ℝ) ^ d
        = (d : ℝ) * ((2 : ℝ) ^ (d / 2) / (2 : ℝ) ^ d) := by ring
      _ ≤ (d : ℝ) * (2 * (1 / Real.sqrt 2) ^ d) :=
          mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg d)
      _ = 2 * ((d : ℝ) * (1 / Real.sqrt 2) ^ d) := by ring
  have hterm2 : Tendsto (fun d : ℕ => (((2 : ℝ) ^ h - 1) / (2 : ℝ) ^ h) ^ (d / h)) atTop (nhds 0) := by
    set ρ : ℝ := ((2 : ℝ) ^ h - 1) / (2 : ℝ) ^ h
    have hρ0 : 0 ≤ ρ := by
      dsimp [ρ]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ h := one_le_pow₀ (by norm_num)
      positivity
    have hρ1 : ρ < 1 := by
      dsimp [ρ]
      rw [div_lt_one (by positivity)]
      linarith
    have hdiv_top : Tendsto (fun d : ℕ => d / h) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b * h, fun d hd => ?_⟩
      exact (Nat.le_div_iff_mul_le (by omega)).2 hd
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp hdiv_top
  have hsum : Tendsto (fun d : ℕ =>
      (d : ℝ) * (2 : ℝ) ^ (d / 2) / (2 : ℝ) ^ d +
      (((2 : ℝ) ^ h - 1) / (2 : ℝ) ^ h) ^ (d / h)) atTop (nhds 0) := by
    simpa using hterm1.add hterm2
  have hev := (tendsto_order.mp hsum).2 (1 / 100 : ℝ) (by norm_num)
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with d hd_small hd1
  have hlb := lyndonZeros_card_lower_bound d h hd1 hh
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [div_le_iff₀ hd_pos, mul_comm ((LyndonZeros d h).card : ℝ) (d : ℝ)]
  have herr : (d : ℝ) * (2 : ℝ) ^ (d / 2) +
      (((2 : ℝ) ^ h - 1) / (2 : ℝ) ^ h) ^ (d / h) * (2 : ℝ) ^ d ≤
      (1 / 100 : ℝ) * (2 : ℝ) ^ d := by
    have hmul := mul_le_mul_of_nonneg_right hd_small.le h2d_pos.le
    have hlhs : ((d : ℝ) * (2 : ℝ) ^ (d / 2) / (2 : ℝ) ^ d +
        (((2 : ℝ) ^ h - 1) / (2 : ℝ) ^ h) ^ (d / h)) * (2 : ℝ) ^ d =
        (d : ℝ) * (2 : ℝ) ^ (d / 2) +
        (((2 : ℝ) ^ h - 1) / (2 : ℝ) ^ h) ^ (d / h) * (2 : ℝ) ^ d := by
      field_simp [h2d_pos.ne']
    linarith
  linarith

private lemma count_isA328596_lower_bound_of_lyndon (N : ℕ)
    (hd_ge : 30 ≤ Nat.log 2 N + 1)
    (hL : ∀ L, Nat.log 2 N + 1 - 11 ≤ L →
      (99 / 100 : ℝ) * (2 : ℝ) ^ L / (L : ℝ) ≤ ((LyndonZeros L 12).card : ℝ)) :
    (99 / 100 : ℝ) * (21 / 11 : ℝ) * (N : ℝ) / ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤
      (Nat.count IsA328596 N : ℝ) := by
  set d := Nat.log 2 N + 1
  have hN_pos : 0 < N := by
    by_contra h
    push Not at h
    have : N = 0 := by omega
    subst this
    simp [d] at hd_ge
  have hlo : 2 ^ (d - 1) ≤ N := by
    simpa [d] using Nat.pow_log_le_self 2 hN_pos.ne'
  have hhi : N < 2 ^ d := Nat.lt_pow_succ_log_self (by norm_num) N
  set m := N / 2 ^ (d - 6)
  have hm_ge : 32 ≤ m := by
    refine (Nat.le_div_iff_mul_le (by positivity)).2 ?_
    have hpow : 32 * 2 ^ (d - 6) = 2 ^ (d - 1) := by
      calc 32 * 2 ^ (d - 6) = 2 ^ 5 * 2 ^ (d - 6) := by norm_num
        _ = 2 ^ (5 + (d - 6)) := (pow_add 2 5 (d - 6)).symm
        _ = 2 ^ (d - 1) := by congr 1; omega
    omega
  have hm_lt : m < 64 := by
    refine (Nat.div_lt_iff_lt_mul (by positivity)).2 ?_
    have hpow : 64 * 2 ^ (d - 6) = 2 ^ d := by
      calc 64 * 2 ^ (d - 6) = 2 ^ 6 * 2 ^ (d - 6) := by norm_num
        _ = 2 ^ (6 + (d - 6)) := (pow_add 2 6 (d - 6)).symm
        _ = 2 ^ d := by congr 1; omega
    omega
  have hm_mul_le : m * 2 ^ (d - 6) ≤ N := Nat.div_mul_le_self N (2 ^ (d - 6))
  have hN_lt_succ : N < (m + 1) * 2 ^ (d - 6) := by
    have hlt := Nat.lt_div_mul_add (a := N) (b := 2 ^ (d - 6)) (by positivity)
    rw [add_mul, one_mul]
    exact hlt
  -- Set 1: numbers of bit-length d - t for t ∈ Icc 1 6
  let S1 : Finset ℕ := (Finset.Icc 1 6).biUnion fun t =>
    (LyndonZeros (d - t) 12).image (fun f => ofBits (List.ofFn f))
  -- Set 2: numbers of bit-length d via suffix-extension
  let S2 : Finset ℕ := (Finset.Ico 32 m).biUnion fun q =>
    (Finset.range 6).biUnion fun r =>
      (LyndonZeros (d - 6 - r) 12).image fun f =>
        ofBits (List.ofFn f ++ List.replicate r false ++ q.bits)
  have hS1_mem : ∀ n ∈ S1, n < N ∧ IsA328596 n ∧ n.bits.length < d := by
    intro n hn
    obtain ⟨t, ht, hn'⟩ := Finset.mem_biUnion.mp hn
    simp only [Finset.mem_Icc] at ht
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hn'
    have hlyn : IsLyndon (List.ofFn f) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
    have hlen2 : 2 ≤ (List.ofFn f).length := by simp; omega
    obtain ⟨u, hu⟩ := isLyndon_ends_true hlyn hlen2
    have hbits : (ofBits (List.ofFn f)).bits = List.ofFn f := by
      rw [hu, bits_ofBits_append_true]
    refine ⟨?_, ?_, ?_⟩
    · calc ofBits (List.ofFn f)
          < 2 ^ (List.ofFn f).length := ofBits_lt_two_pow _
        _ = 2 ^ (d - t) := by simp
        _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ N := hlo
    · unfold IsA328596; rw [hbits]; exact hlyn
    · rw [hbits]; simp; omega
  have hS2_mem : ∀ n ∈ S2, n < N ∧ IsA328596 n ∧ n.bits.length = d := by
    intro n hn
    obtain ⟨q, hq, hn1⟩ := Finset.mem_biUnion.mp hn
    simp only [Finset.mem_Ico] at hq
    obtain ⟨r, hr, hn2⟩ := Finset.mem_biUnion.mp hn1
    simp only [Finset.mem_range] at hr
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hn2
    have hlyn : IsLyndon (List.ofFn f) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
    have hzeros12 : ∀ i : Fin (d - 6 - r), i.val < 12 → f i = false :=
      (Finset.mem_filter.mp hf).2
    have hq_len : q.bits.length = 6 :=
      bits_length_of_bounds (by omega) (by norm_num; omega) (by norm_num; omega)
    have hq_end : ∃ v', q.bits = v' ++ [true] := bits_eq_append_true (by omega)
    have hlyn_w : IsLyndon (List.ofFn f ++ List.replicate r false ++ q.bits) := by
      apply isLyndon_suffix_ext hlyn hq_end
      · intro i hi hir
        simp only [List.length_ofFn] at hi
        rw [List.getElem_ofFn]
        exact hzeros12 ⟨i, hi⟩ (by simp only [hq_len] at hir; dsimp; omega)
      · simp [hq_len]; omega
    have hw_end : ∃ w', List.ofFn f ++ List.replicate r false ++ q.bits = w' ++ [true] := by
      obtain ⟨v', hv'⟩ := hq_end
      exact ⟨List.ofFn f ++ List.replicate r false ++ v', by rw [hv', ← List.append_assoc]⟩
    have hbits : (ofBits (List.ofFn f ++ List.replicate r false ++ q.bits)).bits =
        List.ofFn f ++ List.replicate r false ++ q.bits := by
      obtain ⟨w', hw'⟩ := hw_end
      rw [hw', bits_ofBits_append_true]
    refine ⟨?_, ?_, ?_⟩
    · rw [ofBits_append, ofBits_bits q]
      have hpre_len : (List.ofFn f ++ List.replicate r false).length = d - 6 := by
        simp; omega
      rw [hpre_len]
      have hpre_lt := ofBits_lt_two_pow (List.ofFn f ++ List.replicate r false)
      rw [hpre_len] at hpre_lt
      have hqm : q + 1 ≤ m := by omega
      calc ofBits (List.ofFn f ++ List.replicate r false) + 2 ^ (d - 6) * q
          < 2 ^ (d - 6) + 2 ^ (d - 6) * q := by omega
        _ = (q + 1) * 2 ^ (d - 6) := by ring
        _ ≤ m * 2 ^ (d - 6) := Nat.mul_le_mul_right _ hqm
        _ ≤ N := hm_mul_le
    · unfold IsA328596; rw [hbits]; exact hlyn_w
    · rw [hbits]; simp [hq_len]; omega
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have h1 := (hS1_mem n hn1).2.2
    have h2 := (hS2_mem n hn2).2.2
    omega
  -- Cardinality of S1
  have hcard_S1 : S1.card = ∑ t ∈ Finset.Icc 1 6, (LyndonZeros (d - t) 12).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun t ht => ?_
      simp only [Finset.mem_Icc] at ht
      refine Finset.card_image_of_injOn ?_
      intro f₁ hf₁ f₂ hf₂ heq
      have hlyn1 : IsLyndon (List.ofFn f₁) := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2
      have hlyn2 : IsLyndon (List.ofFn f₂) := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2
      obtain ⟨u₁, hu₁⟩ := isLyndon_ends_true hlyn1 (by simp; omega)
      obtain ⟨u₂, hu₂⟩ := isLyndon_ends_true hlyn2 (by simp; omega)
      have hbits_eq := congrArg Nat.bits heq
      dsimp only at hbits_eq
      rw [hu₁, bits_ofBits_append_true, ← hu₁, hu₂, bits_ofBits_append_true, ← hu₂] at hbits_eq
      exact List.ofFn_injective hbits_eq
    · intro t₁ ht₁ t₂ ht₂ hne
      simp only [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hn1
      obtain ⟨f₂, hf₂, heq⟩ := Finset.mem_image.mp hn2
      have hlyn1 : IsLyndon (List.ofFn f₁) := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2
      have hlyn2 : IsLyndon (List.ofFn f₂) := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2
      obtain ⟨u₁, hu₁⟩ := isLyndon_ends_true hlyn1 (by simp; omega)
      obtain ⟨u₂, hu₂⟩ := isLyndon_ends_true hlyn2 (by simp; omega)
      have hlen_eq := congrArg (fun x => x.bits.length) heq
      rw [hu₁, bits_ofBits_append_true, ← hu₁, hu₂, bits_ofBits_append_true, ← hu₂] at hlen_eq
      simp at hlen_eq
      omega
  -- Cardinality of S2
  have hcard_S2 : S2.card =
      (m - 32) * ∑ r ∈ Finset.range 6, (LyndonZeros (d - 6 - r) 12).card := by
    have hbij : S2.card = ∑ q ∈ Finset.Ico 32 m,
        ∑ r ∈ Finset.range 6, (LyndonZeros (d - 6 - r) 12).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun q hq => ?_
        simp only [Finset.mem_Ico] at hq
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun r hr => ?_
          simp only [Finset.mem_range] at hr
          refine Finset.card_image_of_injOn ?_
          intro f₁ hf₁ f₂ hf₂ heq
          have hlyn1 : IsLyndon (List.ofFn f₁) :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2
          have hlyn2 : IsLyndon (List.ofFn f₂) :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2
          obtain ⟨p₁, hp₁⟩ := isLyndon_ends_true hlyn1 (by simp; omega)
          obtain ⟨p₂, hp₂⟩ := isLyndon_ends_true hlyn2 (by simp; omega)
          obtain ⟨v', hv'⟩ := bits_eq_append_true (n := q) (by omega)
          have hbits_eq := congrArg Nat.bits heq
          dsimp only at hbits_eq
          have hw1 : (ofBits (List.ofFn f₁ ++ List.replicate r false ++ q.bits)).bits =
              List.ofFn f₁ ++ List.replicate r false ++ q.bits := by
            rw [hv', ← List.append_assoc, bits_ofBits_append_true, List.append_assoc]
          have hw2 : (ofBits (List.ofFn f₂ ++ List.replicate r false ++ q.bits)).bits =
              List.ofFn f₂ ++ List.replicate r false ++ q.bits := by
            rw [hv', ← List.append_assoc, bits_ofBits_append_true, List.append_assoc]
          rw [hw1, hw2] at hbits_eq
          have h3 := (suffix_ext_inj ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ rfl hbits_eq).2.2
          exact List.ofFn_injective h3
        · intro r₁ hr₁ r₂ hr₂ hne
          simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro n hn1 hn2
          obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hn1
          obtain ⟨f₂, hf₂, heq⟩ := Finset.mem_image.mp hn2
          have hlyn1 : IsLyndon (List.ofFn f₁) :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2
          have hlyn2 : IsLyndon (List.ofFn f₂) :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2
          obtain ⟨p₁, hp₁⟩ := isLyndon_ends_true hlyn1 (by simp; omega)
          obtain ⟨p₂, hp₂⟩ := isLyndon_ends_true hlyn2 (by simp; omega)
          obtain ⟨v', hv'⟩ := bits_eq_append_true (n := q) (by omega)
          have hbits_eq := congrArg Nat.bits heq
          have hw1 : (ofBits (List.ofFn f₁ ++ List.replicate r₁ false ++ q.bits)).bits =
              List.ofFn f₁ ++ List.replicate r₁ false ++ q.bits := by
            rw [hv', ← List.append_assoc, bits_ofBits_append_true, List.append_assoc]
          have hw2 : (ofBits (List.ofFn f₂ ++ List.replicate r₂ false ++ q.bits)).bits =
              List.ofFn f₂ ++ List.replicate r₂ false ++ q.bits := by
            rw [hv', ← List.append_assoc, bits_ofBits_append_true, List.append_assoc]
          rw [hw1, hw2] at hbits_eq
          exact hne (suffix_ext_inj ⟨p₂, hp₂⟩ ⟨p₁, hp₁⟩ rfl hbits_eq).2.1.symm
      · intro q₁ hq₁ q₂ hq₂ hne
        simp only [Finset.mem_coe, Finset.mem_Ico] at hq₁ hq₂
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        obtain ⟨r₁, hr₁, hn1'⟩ := Finset.mem_biUnion.mp hn1
        obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hn1'
        obtain ⟨r₂, hr₂, hn2'⟩ := Finset.mem_biUnion.mp hn2
        obtain ⟨f₂, hf₂, heq⟩ := Finset.mem_image.mp hn2'
        simp only [Finset.mem_range] at hr₁ hr₂
        have hlyn1 : IsLyndon (List.ofFn f₁) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2
        have hlyn2 : IsLyndon (List.ofFn f₂) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2
        obtain ⟨p₁, hp₁⟩ := isLyndon_ends_true hlyn1 (by simp; omega)
        obtain ⟨p₂, hp₂⟩ := isLyndon_ends_true hlyn2 (by simp; omega)
        obtain ⟨v₁', hv₁'⟩ := bits_eq_append_true (n := q₁) (by omega)
        obtain ⟨v₂', hv₂'⟩ := bits_eq_append_true (n := q₂) (by omega)
        have hq1_len : q₁.bits.length = 6 :=
          bits_length_of_bounds (by omega) (by norm_num; omega) (by norm_num; omega)
        have hq2_len : q₂.bits.length = 6 :=
          bits_length_of_bounds (by omega) (by norm_num; omega) (by norm_num; omega)
        have hbits_eq := congrArg Nat.bits heq
        have hw1 : (ofBits (List.ofFn f₁ ++ List.replicate r₁ false ++ q₁.bits)).bits =
            List.ofFn f₁ ++ List.replicate r₁ false ++ q₁.bits := by
          rw [hv₁', ← List.append_assoc, bits_ofBits_append_true, List.append_assoc]
        have hw2 : (ofBits (List.ofFn f₂ ++ List.replicate r₂ false ++ q₂.bits)).bits =
            List.ofFn f₂ ++ List.replicate r₂ false ++ q₂.bits := by
          rw [hv₂', ← List.append_assoc, bits_ofBits_append_true, List.append_assoc]
        rw [hw1, hw2] at hbits_eq
        have hv_eq := (suffix_ext_inj ⟨p₂, hp₂⟩ ⟨p₁, hp₁⟩ (by omega) hbits_eq).1
        have hq_eq : q₂ = q₁ := by
          rw [← ofBits_bits q₂, ← ofBits_bits q₁, hv_eq]
        exact hne hq_eq.symm
    rw [hbij, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  -- Count lower bound
  have hcount_ge : S1.card + S2.card ≤ Nat.count IsA328596 N := by
    classical
    rw [Nat.count_eq_card_filter_range, ← Finset.card_union_of_disjoint hdisj]
    refine Finset.card_le_card fun n hn => ?_
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases Finset.mem_union.mp hn with h1 | h2
    · exact ⟨(hS1_mem n h1).1, (hS1_mem n h1).2.1⟩
    · exact ⟨(hS2_mem n h2).1, (hS2_mem n h2).2.1⟩
  -- Numeric inequalities in ℝ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hS1_real : (99 / 100 : ℝ) * (63 / 64 : ℝ) * (2 : ℝ) ^ d / (d : ℝ) ≤ (S1.card : ℝ) := by
    rw [hcard_S1, Nat.cast_sum]
    have hterm : ∀ t ∈ Finset.Icc 1 6,
        (99 / 100 : ℝ) * (2 : ℝ) ^ (d - t) / (d : ℝ) ≤ ((LyndonZeros (d - t) 12).card : ℝ) := by
      intro t ht
      simp only [Finset.mem_Icc] at ht
      have h1 := hL (d - t) (by omega)
      have h2 : (99 / 100 : ℝ) * (2 : ℝ) ^ (d - t) / (d : ℝ) ≤
          (99 / 100 : ℝ) * (2 : ℝ) ^ (d - t) / ((d - t : ℕ) : ℝ) := by
        gcongr
        · exact_mod_cast (show 0 < d - t by omega)
        · exact_mod_cast (show d - t ≤ d by omega)
      exact h2.trans h1
    calc (99 / 100 : ℝ) * (63 / 64 : ℝ) * (2 : ℝ) ^ d / (d : ℝ)
        = ∑ t ∈ Finset.Icc 1 6, (99 / 100 : ℝ) * (2 : ℝ) ^ (d - t) / (d : ℝ) := by
          have hpow : ∀ t ∈ Finset.Icc 1 6, (2 : ℝ) ^ (d - t) = (2 : ℝ) ^ (d - 6) * (2 : ℝ) ^ (6 - t) := by
            intro t ht
            simp only [Finset.mem_Icc] at ht
            rw [← pow_add]; congr 1; omega
          have hpow_d : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 6) * (64 : ℝ) := by
            rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← pow_add]; congr 1; omega
          rw [Finset.sum_congr rfl fun t ht => by rw [hpow t ht]]
          rw [show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
          simp [hpow_d]
          ring
      _ ≤ ∑ t ∈ Finset.Icc 1 6, ((LyndonZeros (d - t) 12).card : ℝ) := Finset.sum_le_sum hterm
  have hS2_real : ((m - 32 : ℕ) : ℝ) * ((99 / 100 : ℝ) * (63 / 64 : ℝ) / 32 * (2 : ℝ) ^ d / (d : ℝ)) ≤
      (S2.card : ℝ) := by
    rw [hcard_S2, Nat.cast_mul, Nat.cast_sum]
    gcongr
    have hterm : ∀ r ∈ Finset.range 6,
        (99 / 100 : ℝ) * (2 : ℝ) ^ (d - 6 - r) / (d : ℝ) ≤
          ((LyndonZeros (d - 6 - r) 12).card : ℝ) := by
      intro r hr
      simp only [Finset.mem_range] at hr
      have h1 := hL (d - 6 - r) (by omega)
      have h2 : (99 / 100 : ℝ) * (2 : ℝ) ^ (d - 6 - r) / (d : ℝ) ≤
          (99 / 100 : ℝ) * (2 : ℝ) ^ (d - 6 - r) / ((d - 6 - r : ℕ) : ℝ) := by
        gcongr
        · exact_mod_cast (show 0 < d - 6 - r by omega)
        · exact_mod_cast (show d - 6 - r ≤ d by omega)
      exact h2.trans h1
    calc (99 / 100 : ℝ) * (63 / 64 : ℝ) / 32 * (2 : ℝ) ^ d / (d : ℝ)
        = ∑ r ∈ Finset.range 6, (99 / 100 : ℝ) * (2 : ℝ) ^ (d - 6 - r) / (d : ℝ) := by
          have hpow : ∀ r ∈ Finset.range 6,
              (2 : ℝ) ^ (d - 6 - r) = (2 : ℝ) ^ (d - 11) * (2 : ℝ) ^ (5 - r) := by
            intro r hr
            simp only [Finset.mem_range] at hr
            rw [← pow_add]; congr 1; omega
          have hpow_d : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 11) * (2048 : ℝ) := by
            rw [show (2048 : ℝ) = (2 : ℝ) ^ 11 by norm_num, ← pow_add]; congr 1; omega
          rw [Finset.sum_congr rfl fun r hr => by rw [hpow r hr]]
          rw [show Finset.range 6 = {0, 1, 2, 3, 4, 5} by decide]
          simp [hpow_d]
          ring
      _ ≤ ∑ r ∈ Finset.range 6, ((LyndonZeros (d - 6 - r) 12).card : ℝ) := Finset.sum_le_sum hterm
  have hS_sum : (99 / 100 : ℝ) * (63 / 64 : ℝ) * ((m : ℝ) / 32) * (2 : ℝ) ^ d / (d : ℝ) ≤
      (S1.card : ℝ) + (S2.card : ℝ) := by
    have hm_sub : ((m - 32 : ℕ) : ℝ) = (m : ℝ) - 32 := by
      rw [Nat.cast_sub hm_ge]; norm_num
    rw [hm_sub] at hS2_real
    have hident : (99 / 100 : ℝ) * (63 / 64 : ℝ) * ((m : ℝ) / 32) * (2 : ℝ) ^ d / (d : ℝ) =
        (99 / 100 : ℝ) * (63 / 64 : ℝ) * (2 : ℝ) ^ d / (d : ℝ) +
        ((m : ℝ) - 32) * ((99 / 100 : ℝ) * (63 / 64 : ℝ) / 32 * (2 : ℝ) ^ d / (d : ℝ)) := by ring
    linarith
  have hm_N : (32 / 33 : ℝ) * (N : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (d - 6) := by
    have h1 : 32 * N ≤ 33 * (m * 2 ^ (d - 6)) := by
      have h32 : 32 * (m + 1) ≤ 33 * m := by omega
      calc 32 * N ≤ 32 * ((m + 1) * 2 ^ (d - 6)) := Nat.mul_le_mul_left 32 hN_lt_succ.le
        _ = (32 * (m + 1)) * 2 ^ (d - 6) := by ring
        _ ≤ (33 * m) * 2 ^ (d - 6) := Nat.mul_le_mul_right _ h32
        _ = 33 * (m * 2 ^ (d - 6)) := by ring
    have h2 : (32 : ℝ) * (N : ℝ) ≤ 33 * ((m : ℝ) * (2 : ℝ) ^ (d - 6)) := by exact_mod_cast h1
    linarith
  have h2d_eq : (2 : ℝ) ^ d = 64 * (2 : ℝ) ^ (d - 6) := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← pow_add]; congr 1; omega
  have hfinal_lhs :
      (99 / 100 : ℝ) * (21 / 11 : ℝ) * (N : ℝ) / (d : ℝ) ≤
      (99 / 100 : ℝ) * (63 / 64 : ℝ) * ((m : ℝ) / 32) * (2 : ℝ) ^ d / (d : ℝ) := by
    rw [h2d_eq]
    have hcoeff : (99 / 100 : ℝ) * (63 / 64 : ℝ) * ((m : ℝ) / 32) * (64 * (2 : ℝ) ^ (d - 6)) / (d : ℝ) =
        (99 / 100 : ℝ) * (63 / 32 : ℝ) * ((m : ℝ) * (2 : ℝ) ^ (d - 6)) / (d : ℝ) := by ring
    rw [hcoeff]
    have hcoeff2 : (99 / 100 : ℝ) * (21 / 11 : ℝ) * (N : ℝ) / (d : ℝ) =
        (99 / 100 : ℝ) * (63 / 32 : ℝ) * ((32 / 33 : ℝ) * (N : ℝ)) / (d : ℝ) := by ring
    rw [hcoeff2]
    gcongr
  have hcount_real : (S1.card : ℝ) + (S2.card : ℝ) ≤ (Nat.count IsA328596 N : ℝ) := by
    exact_mod_cast hcount_ge
  linarith

private lemma eventually_count_isA328596_ge :
    ∀ᶠ N : ℕ in atTop,
      (37 / 20 : ℝ) * Real.log 2 * (N : ℝ) / Real.log (N : ℝ) ≤ (Nat.count IsA328596 N : ℝ) := by
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp (eventually_lyndonZeros_ge 12 (by omega))
  set D := max D₀ 30 + 12
  have hN_log : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ N : ℕ in atTop, 100 * Real.log 2 ≤ Real.log (N : ℝ) :=
    hN_log.eventually_ge_atTop (100 * Real.log 2)
  filter_upwards [hev_log, eventually_ge_atTop (2 ^ D)] with N hlogN hND
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hND
  have hlog2N_ge : D ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by norm_num) hN_pos.ne').2 hND
  have hd_ge : 30 ≤ Nat.log 2 N + 1 := by omega
  have hL : ∀ L, Nat.log 2 N + 1 - 11 ≤ L →
      (99 / 100 : ℝ) * (2 : ℝ) ^ L / (L : ℝ) ≤ ((LyndonZeros L 12).card : ℝ) := by
    intro L hL_ge
    exact hD₀ L (by omega)
  have hmain := count_isA328596_lower_bound_of_lyndon N hd_ge hL
  set d := Nat.log 2 N + 1
  have hd_le : (d : ℝ) ≤ (101 / 100 : ℝ) * (Real.log (N : ℝ) / Real.log 2) := by
    have hpow : ((2 : ℕ) ^ (Nat.log 2 N) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hN_pos.ne'
    have h1 : ((Nat.log 2 N : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (by positivity) hpow
      simpa [Real.log_pow] using this
    have h2 : ((Nat.log 2 N : ℕ) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).2 h1
    have h3 : (1 : ℝ) ≤ (1 / 100 : ℝ) * (Real.log (N : ℝ) / Real.log 2) := by
      rw [mul_div_assoc', le_div_iff₀ hlog2_pos]
      linarith
    have hd_cast : (d : ℝ) = ((Nat.log 2 N : ℕ) : ℝ) + 1 := by simp [d]
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hdiv_ge : (99 / 100 : ℝ) * (21 / 11 : ℝ) * (N : ℝ) /
        ((101 / 100 : ℝ) * (Real.log (N : ℝ) / Real.log 2)) ≤
      (99 / 100 : ℝ) * (21 / 11 : ℝ) * (N : ℝ) / (d : ℝ) := by
    gcongr
  have hsimp : (99 / 100 : ℝ) * (21 / 11 : ℝ) * (N : ℝ) /
        ((101 / 100 : ℝ) * (Real.log (N : ℝ) / Real.log 2)) =
      (189 / 101 : ℝ) * Real.log 2 * (N : ℝ) / Real.log (N : ℝ) := by
    field_simp [hlog2_pos.ne', hlogN_pos.ne']
    ring
  have hconst : (37 / 20 : ℝ) * Real.log 2 * (N : ℝ) / Real.log (N : ℝ) ≤
      (189 / 101 : ℝ) * Real.log 2 * (N : ℝ) / Real.log (N : ℝ) := by
    have hc : (37 / 20 : ℝ) ≤ (189 / 101 : ℝ) := by norm_num
    gcongr
  linarith

/-! ### Step 0 & Final Assembly -/

private lemma eventually_primeCounting_lt_count :
    ∀ᶠ N : ℕ in atTop, Nat.primeCounting (N + 1) < Nat.count IsA328596 N := by
  have hA : ∀ᶠ N : ℕ in atTop,
      (Nat.primeCounting (N + 1) : ℝ) ≤
        (9 / 5 : ℝ) * Real.log 2 * ((N + 1 : ℕ) : ℝ) / Real.log ((N + 1 : ℕ) : ℝ) := by
    have h1 := (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually
      eventually_primeCounting_le_nine_fifths_log2
    filter_upwards [h1] with N hN
    change (Nat.primeCounting ⌊((N + 1 : ℕ) : ℝ)⌋₊ : ℝ) ≤ _ at hN
    rw [Nat.floor_natCast] at hN
    exact hN
  filter_upwards [hA, eventually_count_isA328596_ge, eventually_ge_atTop (40 : ℕ)] with N hAN hBN hN40
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog_mono : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast (show N ≤ N + 1 by omega))
  have h1 : (9 / 5 : ℝ) * Real.log 2 * ((N + 1 : ℕ) : ℝ) / Real.log ((N + 1 : ℕ) : ℝ) ≤
      (9 / 5 : ℝ) * Real.log 2 * ((N + 1 : ℕ) : ℝ) / Real.log (N : ℝ) := by
    gcongr
  have h2 : (9 / 5 : ℝ) * Real.log 2 * ((N + 1 : ℕ) : ℝ) / Real.log (N : ℝ) <
      (37 / 20 : ℝ) * Real.log 2 * (N : ℝ) / Real.log (N : ℝ) := by
    have hN_cast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by simp
    rw [hN_cast]
    have hN_real : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN40
    apply div_lt_div_of_pos_right _ hlogN_pos
    nlinarith
  have hlt_real : (Nat.primeCounting (N + 1) : ℝ) < (Nat.count IsA328596 N : ℝ) := by linarith
  exact_mod_cast hlt_real

private lemma not_infinite_isA348352 : ¬ {p : ℕ | IsA348352 p}.Infinite := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp eventually_primeCounting_lt_count
  intro hinf
  have hsub : {p : ℕ | IsA348352 p} ⊆ Set.Iic N₀ := by
    intro p hp
    obtain ⟨m, hmp, hma⟩ := hp
    have hp_prime : Nat.Prime p := by
      rw [← hmp]
      exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime m
    have hp_ge2 : 2 ≤ p := hp_prime.two_le
    have hcp : Nat.count Nat.Prime p = m := by
      rw [← hmp]
      exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime m
    have hca : Nat.count IsA328596 (p - 1) = m := by
      rw [← hma]
      exact Nat.count_nth_of_infinite infinite_isA328596 m
    have heq : Nat.count IsA328596 (p - 1) = Nat.primeCounting' p := by
      rw [hca, ← hcp, Nat.primeCounting']
    have hle : Nat.count IsA328596 (p - 1) ≤ Nat.primeCounting p := by
      rw [heq]
      exact Nat.monotone_primeCounting' (Nat.le_succ p)
    by_contra hgt
    simp only [Set.mem_Iic, not_le] at hgt
    have hN_ge : N₀ ≤ p - 1 := by omega
    have hlt := hN₀ (p - 1) hN_ge
    rw [Nat.sub_add_cancel (by omega)] at hlt
    omega
  exact hinf ((Set.finite_Iic N₀).subset hsub)

end A348352Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a348352.main) :=
  A348352Disproof.not_infinite_isA348352
