import OMAStatements.S_mo_449250
import Mathlib.MeasureTheory.Integral.Bochner.Set

-- Problem: The best probability distribution for the game of Number Master
-- Upstream: formal-conjectures statements/mo-449250.lean:0 (declaration OMA.S_mo_449250.main)
-- Credit: @conwaypc98-netizen (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_449250_Proof

open OMA.S_mo_449250 MeasureTheory Finset

noncomputable section

private lemma pick_some_mem {x a b c : ℝ} (h : pick x a b = some c) :
    c ≤ x ∧ (c = a ∨ c = b) := by
  by_cases ha : a ≤ x <;> by_cases hb : b ≤ x <;> simp [pick, ha, hb] at h
  · subst h
    exact ⟨max_le ha hb, max_choice a b⟩
  · subst h
    exact ⟨ha, Or.inl rfl⟩
  · subst h
    exact ⟨hb, Or.inr rfl⟩

private lemma play_nonneg_of_nonneg :
    ∀ (k : ℕ) (x : ℝ) (v : Fin k → ℝ × ℝ),
      0 ≤ x → (∀ i, 0 ≤ (v i).1 ∧ 0 ≤ (v i).2) → 0 ≤ play k x v
  | 0, x, _, hx, _ => hx
  | k + 1, x, v, hx, hv => by
    simp only [play]
    cases h : pick x (v 0).1 (v 0).2 with
    | none => exact le_refl 0
    | some a =>
      have ⟨_, ha⟩ := pick_some_mem h
      have ha0 : 0 ≤ a := by
        rcases ha with rfl | rfl
        · exact (hv 0).1
        · exact (hv 0).2
      exact play_nonneg_of_nonneg k (x + a) (fun i => v i.succ) (add_nonneg hx ha0)
        (fun i => hv i.succ)

private lemma play_le_of_nonneg :
    ∀ (k : ℕ) (x : ℝ) (v : Fin k → ℝ × ℝ),
      0 ≤ x → (∀ i, 0 ≤ (v i).1 ∧ 0 ≤ (v i).2) → play k x v ≤ x * (2 : ℝ) ^ k
  | 0, x, _, _, _ => by simp [play]
  | k + 1, x, v, hx, hv => by
    simp only [play]
    cases h : pick x (v 0).1 (v 0).2 with
    | none => positivity
    | some a =>
      have ⟨hax, ha⟩ := pick_some_mem h
      have ha0 : 0 ≤ a := by
        rcases ha with rfl | rfl
        · exact (hv 0).1
        · exact (hv 0).2
      have ih := play_le_of_nonneg k (x + a) (fun i => v i.succ) (add_nonneg hx ha0)
        (fun i => hv i.succ)
      calc
        play k (x + a) (fun i => v i.succ) ≤ (x + a) * (2 : ℝ) ^ k := ih
        _ ≤ (x + x) * (2 : ℝ) ^ k := by gcongr
        _ = x * (2 : ℝ) ^ (k + 1) := by ring

private lemma discreteScore_nonneg (two : Bool) (n : ℕ) (w : Fin (2 * n) → Level n) :
    0 ≤ discreteScore two n w := by
  unfold discreteScore score
  apply play_nonneg_of_nonneg n 1 _ zero_le_one
  intro i
  unfold layers
  constructor
  · exact Nat.cast_nonneg _
  · split_ifs <;> exact Nat.cast_nonneg _

private lemma discreteScore_le (two : Bool) (n : ℕ) (w : Fin (2 * n) → Level n) :
    discreteScore two n w ≤ (2 : ℝ) ^ n := by
  unfold discreteScore score
  have h := play_le_of_nonneg n 1 (layers two n (fun i => (denom n (w i) : ℝ))) zero_le_one (by
    intro i
    unfold layers
    constructor
    · exact Nat.cast_nonneg _
    · split_ifs <;> exact Nat.cast_nonneg _)
  simpa using h

private lemma denom_roundLevel_eq (N : ℕ) (a : ℝ) :
    denom N (roundLevel N a) = min (max 1 ⌈a⌉₊) (2 ^ N) := by
  simp only [denom, roundLevel]
  have h2 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  omega

private lemma denom_pos (N : ℕ) (i : Level N) : 1 ≤ denom N i := by
  simp [denom]

private lemma round_dom {N w : ℕ} {x a : ℝ} (hw1 : 1 ≤ w) (hw2 : w ≤ 2 ^ N)
    (hx : x ≤ (w : ℝ)) (ha : a ≤ x) :
    a ≤ (denom N (roundLevel N a) : ℝ) ∧ denom N (roundLevel N a) ≤ w := by
  rw [denom_roundLevel_eq]
  have hceil : ⌈a⌉₊ ≤ w := Nat.ceil_le.mpr (ha.trans hx)
  have hmin : min (max 1 ⌈a⌉₊) (2 ^ N) = max 1 ⌈a⌉₊ := by omega
  rw [hmin]
  constructor
  · exact (Nat.le_ceil a).trans (by exact_mod_cast le_max_right 1 ⌈a⌉₊)
  · omega

private lemma pick_round_step {N w : ℕ} {x a b c : ℝ}
    (hw1 : 1 ≤ w) (hw2 : w ≤ 2 ^ N) (hx : x ≤ (w : ℝ)) (h : pick x a b = some c) :
    ∃ c' : ℕ,
      pick (w : ℝ) (denom N (roundLevel N a) : ℝ) (denom N (roundLevel N b) : ℝ) =
        some (c' : ℝ) ∧
      1 ≤ c' ∧ c' ≤ w ∧ c ≤ (c' : ℝ) := by
  set a' := denom N (roundLevel N a)
  set b' := denom N (roundLevel N b)
  have ha'1 : 1 ≤ a' := denom_pos N _
  have hb'1 : 1 ≤ b' := denom_pos N _
  by_cases ha : a ≤ x <;> by_cases hb : b ≤ x <;> simp [pick, ha, hb] at h
  · subst h
    have ⟨ha1, ha2⟩ := round_dom hw1 hw2 hx ha
    have ⟨hb1, hb2⟩ := round_dom hw1 hw2 hx hb
    have ha2' : (a' : ℝ) ≤ (w : ℝ) := by exact_mod_cast ha2
    have hb2' : (b' : ℝ) ≤ (w : ℝ) := by exact_mod_cast hb2
    refine ⟨max a' b', ?_, le_trans ha'1 (le_max_left _ _), max_le ha2 hb2, ?_⟩
    · simp [pick, ha2', hb2', Nat.cast_max]
    · rw [Nat.cast_max]
      exact max_le_max ha1 hb1
  · subst h
    have ⟨ha1, ha2⟩ := round_dom hw1 hw2 hx ha
    have ha2' : (a' : ℝ) ≤ (w : ℝ) := by exact_mod_cast ha2
    by_cases hbw : (b' : ℝ) ≤ (w : ℝ)
    · have hb2 : b' ≤ w := by exact_mod_cast hbw
      refine ⟨max a' b', ?_, le_trans ha'1 (le_max_left _ _), max_le ha2 hb2, ?_⟩
      · simp [pick, ha2', hbw, Nat.cast_max]
      · rw [Nat.cast_max]
        exact ha1.trans (le_max_left _ _)
    · refine ⟨a', ?_, ha'1, ha2, ha1⟩
      simp [pick, ha2', hbw]
  · subst h
    have ⟨hb1, hb2⟩ := round_dom hw1 hw2 hx hb
    have hb2' : (b' : ℝ) ≤ (w : ℝ) := by exact_mod_cast hb2
    by_cases haw : (a' : ℝ) ≤ (w : ℝ)
    · have ha2 : a' ≤ w := by exact_mod_cast haw
      refine ⟨max a' b', ?_, le_trans hb'1 (le_max_right _ _), max_le ha2 hb2, ?_⟩
      · simp [pick, haw, hb2', Nat.cast_max]
      · rw [Nat.cast_max]
        exact hb1.trans (le_max_right _ _)
    · refine ⟨b', ?_, hb'1, hb2, hb1⟩
      simp [pick, haw, hb2']

private lemma play_mono_round (N : ℕ) :
    ∀ (k w : ℕ) (x : ℝ) (v : Fin k → ℝ × ℝ),
      1 ≤ w → x ≤ (w : ℝ) → w * 2 ^ k ≤ 2 ^ N →
      play k x v ≤ play k (w : ℝ) (fun i =>
        ((denom N (roundLevel N (v i).1) : ℝ), (denom N (roundLevel N (v i).2) : ℝ)))
  | 0, w, x, _, _, hx, _ => hx
  | k + 1, w, x, v, hw1, hx, hpow => by
    simp only [play]
    cases h : pick x (v 0).1 (v 0).2 with
    | none =>
      have h0 : 0 ≤ play (k + 1) (w : ℝ) (fun i =>
          ((denom N (roundLevel N (v i).1) : ℝ), (denom N (roundLevel N (v i).2) : ℝ))) := by
        apply play_nonneg_of_nonneg
        · exact Nat.cast_nonneg w
        · intro i
          exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩
      simpa [play] using h0
    | some c =>
      have hw2 : w ≤ 2 ^ N := by
        have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        exact le_trans (by nlinarith) hpow
      have ⟨c', hpick', hc'1, hc'w, hcc'⟩ := pick_round_step hw1 hw2 hx h
      rw [hpick']
      have hw'1 : 1 ≤ w + c' := by omega
      have hx' : x + c ≤ ((w + c' : ℕ) : ℝ) := by
        rw [Nat.cast_add]
        linarith
      have hpow' : (w + c') * 2 ^ k ≤ 2 ^ N := by
        calc
          (w + c') * 2 ^ k ≤ (w + w) * 2 ^ k := Nat.mul_le_mul_right _ (Nat.add_le_add_left hc'w w)
          _ = w * 2 ^ (k + 1) := by ring
          _ ≤ 2 ^ N := hpow
      have ih := play_mono_round N k (w + c') (x + c) (fun i => v i.succ) hw'1 hx' hpow'
      simpa [Nat.cast_add] using ih

private lemma score_le_discreteScore (two : Bool) (n : ℕ) (v : Fin (2 * n) → ℝ) :
    score two n v ≤ discreteScore two n (fun j => roundLevel n (v j)) := by
  unfold discreteScore
  unfold score
  have h := play_mono_round n n 1 1 (layers two n v) le_rfl (by norm_num) (by simp)
  have hEq :
      (fun i : Fin n =>
        ((denom n (roundLevel n (layers two n v i).1) : ℝ),
         (denom n (roundLevel n (layers two n v i).2) : ℝ))) =
      layers two n (fun j => (denom n (roundLevel n (v j)) : ℝ)) := by
    funext i
    cases two <;> simp [layers]
  simpa [hEq] using h

private lemma measurable_roundLevel (n : ℕ) : Measurable (roundLevel n) := by
  let f : ℕ → Level n := fun m =>
    ⟨min (m - 1) (2 ^ n - 1), by
      have h : 0 < 2 ^ n := by positivity
      exact (min_le_right _ _).trans_lt (by omega)⟩
  have hEq : roundLevel n = f ∘ (fun x : ℝ => ⌈x⌉₊) := rfl
  rw [hEq]
  exact (measurable_from_top).comp measurable_id.nat_ceil

private lemma roadLaw_isProb {n : ℕ} {p : Level n → ℝ} (hp : simplex p) :
    IsProbabilityMeasure (roadLaw n p) := by
  refine ⟨?_⟩
  simp only [roadLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i), hp.2, ENNReal.ofReal_one]

private lemma pi_roadLaw_eq {n : ℕ} {p : Level n → ℝ} (hp : simplex p) :
    Measure.pi (fun _ : Fin (2 * n) => roadLaw n p) =
      ∑ w : Fin (2 * n) → Level n,
        ENNReal.ofReal (∏ j, p (w j)) • Measure.dirac (fun j => (denom n (w j) : ℝ)) := by
  have : IsProbabilityMeasure (roadLaw n p) := roadLaw_isProb hp
  refine Measure.pi_eq (μ := fun _ : Fin (2 * n) => roadLaw n p) (fun s hs => ?_)
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  have hterm : ∀ w : Fin (2 * n) → Level n,
      ENNReal.ofReal (∏ j, p (w j)) *
        Measure.dirac (fun j => (denom n (w j) : ℝ)) (Set.univ.pi s) =
      ∏ j : Fin (2 * n),
        ENNReal.ofReal (p (w j)) * Measure.dirac (denom n (w j) : ℝ) (s j) := by
    intro w
    rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => hp.1 (w j))]
    have hdir :
        Measure.dirac (fun j => (denom n (w j) : ℝ)) (Set.univ.pi s) =
          ∏ j : Fin (2 * n), Measure.dirac (denom n (w j) : ℝ) (s j) := by
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
      simp only [Measure.dirac_apply' _ (hs _)]
      by_cases hmem : ∀ j : Fin (2 * n), (denom n (w j) : ℝ) ∈ s j
      · have hmem' : (fun j => (denom n (w j) : ℝ)) ∈ Set.univ.pi s := by
          intro j _
          exact hmem j
        rw [Set.indicator_of_mem hmem', Pi.one_apply]
        symm
        exact Finset.prod_eq_one (fun j _ => by simp [Set.indicator_of_mem (hmem j)])
      · obtain ⟨j0, hj0⟩ := not_forall.mp hmem
        have hmem' : (fun j => (denom n (w j) : ℝ)) ∉ Set.univ.pi s := by
          intro h1
          exact hj0 (h1 j0 (Set.mem_univ j0))
        rw [Set.indicator_of_notMem hmem']
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [Set.indicator_of_notMem hj0])
    rw [hdir, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun j (i : Level n) =>
    ENNReal.ofReal (p i) * Measure.dirac (denom n i : ℝ) (s j))]
  congr 1
  ext j
  simp [roadLaw, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]

private lemma expectedScore_roadLaw (two : Bool) (n : ℕ) {p : Level n → ℝ} (hp : simplex p) :
    expectedScore two n (roadLaw n p) = objective two n p := by
  unfold expectedScore objective iidYield
  rw [pi_roadLaw_eq hp]
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [integral_smul_measure, integral_dirac]
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg (fun j _ => hp.1 (w j)))]
    rfl
  · intro w _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private def roundLaw (n : ℕ) (P : Measure ℝ) : Level n → ℝ :=
  fun i => P.real (roundLevel n ⁻¹' {i})

private lemma roundLaw_simplex (n : ℕ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    simplex (roundLaw n P) := by
  refine ⟨fun i => measureReal_nonneg, ?_⟩
  unfold roundLaw
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Level n))
      (fun i => roundLevel n ⁻¹' {i}) := by
    intro i _ j _ hij
    exact Disjoint.preimage (roundLevel n) (Set.disjoint_singleton.mpr hij)
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Level n)),
      MeasurableSet (roundLevel n ⁻¹' {i}) :=
    fun i _ => (measurable_roundLevel n) (MeasurableSet.singleton i)
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Level n)), roundLevel n ⁻¹' {i}) = Set.univ := by
    ext x
    simp
  rw [← measureReal_biUnion_finset hdisj (fun i hi => hmeas i hi) (fun i _ => measure_ne_top P _)]
  rw [hunion]
  simp [Measure.real, measure_univ]

private lemma integral_discreteScore_roundLevel (two : Bool) (n : ℕ) (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∫ v, discreteScore two n (fun j => roundLevel n (v j))
      ∂Measure.pi (fun _ : Fin (2 * n) => P) =
    objective two n (roundLaw n P) := by
  set μ : Measure (Fin (2 * n) → ℝ) := Measure.pi (fun _ : Fin (2 * n) => P)
  have hEq :
      (fun v : Fin (2 * n) → ℝ => discreteScore two n (fun j => roundLevel n (v j))) =
      fun v => ∑ w : Fin (2 * n) → Level n,
        (Set.univ.pi (fun j => roundLevel n ⁻¹' {w j})).indicator
          (fun _ => discreteScore two n w) v := by
    ext v
    symm
    rw [Finset.sum_eq_single (fun j => roundLevel n (v j))]
    · rw [Set.indicator_of_mem]
      intro j _
      rfl
    · intro w _ hw
      rw [Set.indicator_of_notMem]
      intro hmem
      apply hw
      funext j
      exact (Set.mem_singleton_iff.mp (hmem j (Set.mem_univ j))).symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hEq, integral_finsetSum]
  · unfold objective iidYield
    refine Finset.sum_congr rfl (fun w _ => ?_)
    have hms : MeasurableSet (Set.univ.pi (fun j : Fin (2 * n) => roundLevel n ⁻¹' {w j})) :=
      MeasurableSet.univ_pi (fun j => (measurable_roundLevel n) (MeasurableSet.singleton (w j)))
    rw [integral_indicator hms, setIntegral_const, smul_eq_mul]
    have hpi : μ (Set.univ.pi (fun j : Fin (2 * n) => roundLevel n ⁻¹' {w j})) =
        ∏ j : Fin (2 * n), P (roundLevel n ⁻¹' {w j}) :=
      Measure.pi_pi _ _
    simp only [Measure.real, hpi, ENNReal.toReal_prod, roundLaw]
  · intro w _
    have hms : MeasurableSet (Set.univ.pi (fun j : Fin (2 * n) => roundLevel n ⁻¹' {w j})) :=
      MeasurableSet.univ_pi (fun j => (measurable_roundLevel n) (MeasurableSet.singleton (w j)))
    exact (integrable_const _).indicator hms

private lemma integrable_discreteScore_roundLevel (two : Bool) (n : ℕ) (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    Integrable (fun v : Fin (2 * n) → ℝ => discreteScore two n (fun j => roundLevel n (v j)))
      (Measure.pi (fun _ : Fin (2 * n) => P)) := by
  have hmeas : Measurable (fun v : Fin (2 * n) → ℝ =>
      discreteScore two n (fun j => roundLevel n (v j))) :=
    (measurable_of_countable (discreteScore two n)).comp
      (measurable_pi_lambda _ (fun j => (measurable_roundLevel n).comp (measurable_pi_apply j)))
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((2 : ℝ) ^ n) ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_of_nonneg (discreteScore_nonneg two n _)]
  exact discreteScore_le two n _

private lemma objective_nonneg (two : Bool) (n : ℕ) {p : Level n → ℝ} (hp : simplex p) :
    0 ≤ objective two n p := by
  unfold objective iidYield
  exact Finset.sum_nonneg (fun v _ =>
    mul_nonneg (Finset.prod_nonneg (fun j _ => hp.1 (v j))) (discreteScore_nonneg two n v))

private lemma expectedScore_le_objective_roundLaw (two : Bool) (n : ℕ) (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    expectedScore two n P ≤ objective two n (roundLaw n P) := by
  by_cases hInt : Integrable (score two n) (Measure.pi (fun _ : Fin (2 * n) => P))
  · rw [← integral_discreteScore_roundLevel two n P]
    exact integral_mono hInt (integrable_discreteScore_roundLevel two n P)
      (fun v => score_le_discreteScore two n v)
  · rw [expectedScore, integral_undef hInt]
    exact objective_nonneg two n (roundLaw_simplex n P)

private lemma continuous_objective (two : Bool) (n : ℕ) : Continuous (objective two n) := by
  unfold objective iidYield
  exact continuous_finsetSum _ (fun v _ =>
    (continuous_finsetProd _ (fun i _ => continuous_apply (v i))).mul continuous_const)

private lemma exists_max_objective (two : Bool) (n : ℕ) :
    ∃ p : Level n → ℝ, simplex p ∧ ∀ q, simplex q → objective two n q ≤ objective two n p := by
  have hne : (stdSimplex ℝ (Level n)).Nonempty := by
    let i0 : Level n := ⟨0, by positivity⟩
    refine ⟨Pi.single i0 1, ?_, ?_⟩
    · intro i
      by_cases h : i = i0
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · simp
  have hcomp : IsCompact (stdSimplex ℝ (Level n)) := isCompact_stdSimplex ℝ (Level n)
  obtain ⟨p, hp, hmax⟩ := hcomp.exists_isMaxOn hne (continuous_objective two n).continuousOn
  exact ⟨p, hp, fun q hq => hmax hq⟩

private lemma sum_ite_lt_fin (m r : ℕ) (hr : r ≤ m) :
    ∑ i : Fin m, (if i.val < r then (1 : ℕ) else 0) = r := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < r then 1 else 0) m]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  have hfilt : (Finset.range m).filter (· < r) = Finset.range r := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt, Finset.card_range]

private lemma exists_grid_approx {n K : ℕ} (hK : 0 < K) {p : Level n → ℝ} (hp : simplex p) :
    ∃ d : countGrid (Level n) K,
      ∀ i : Level n, |p i - gridLaw K (fun j => (d.val j).val) i| ≤ 1 / (K : ℝ) := by
  let a : Level n → ℕ := fun i => ⌊(K : ℝ) * p i⌋₊
  have ha_le : ∀ i, (a i : ℝ) ≤ (K : ℝ) * p i :=
    fun i => Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (hp.1 i))
  have ha_lt : ∀ i, (K : ℝ) * p i < (a i : ℝ) + 1 :=
    fun i => Nat.lt_floor_add_one _
  have hsum_le_real : ((∑ i : Level n, a i : ℕ) : ℝ) ≤ (K : ℝ) := by
    rw [Nat.cast_sum]
    calc
      ∑ i : Level n, (a i : ℝ) ≤ ∑ i : Level n, (K : ℝ) * p i :=
        Finset.sum_le_sum (fun i _ => ha_le i)
      _ = (K : ℝ) * ∑ i : Level n, p i := by rw [← Finset.mul_sum]
      _ = (K : ℝ) := by rw [hp.2, mul_one]
  have hsum_le : ∑ i : Level n, a i ≤ K := by exact_mod_cast hsum_le_real
  have hne : (Finset.univ : Finset (Level n)).Nonempty :=
    ⟨⟨0, by positivity⟩, Finset.mem_univ _⟩
  have hsum_lt_real : (K : ℝ) < ((∑ i : Level n, a i : ℕ) : ℝ) + ((2 ^ n : ℕ) : ℝ) := by
    calc
      (K : ℝ) = (K : ℝ) * ∑ i : Level n, p i := by rw [hp.2, mul_one]
      _ = ∑ i : Level n, (K : ℝ) * p i := by rw [Finset.mul_sum]
      _ < ∑ i : Level n, ((a i : ℝ) + 1) := Finset.sum_lt_sum_of_nonempty hne (fun i _ => ha_lt i)
      _ = (∑ i : Level n, (a i : ℝ)) + ∑ _i : Level n, (1 : ℝ) := Finset.sum_add_distrib
      _ = ((∑ i : Level n, a i : ℕ) : ℝ) + ((2 ^ n : ℕ) : ℝ) := by
        simp [Nat.cast_sum]
  have hsum_lt : K < (∑ i : Level n, a i) + 2 ^ n := by exact_mod_cast hsum_lt_real
  set rem : ℕ := K - ∑ i : Level n, a i
  have hrem_le : rem ≤ 2 ^ n := by omega
  let b : Level n → ℕ := fun i => a i + if i.val < rem then 1 else 0
  have hb_sum : ∑ i : Level n, b i = K := by
    calc
      ∑ i : Level n, b i = (∑ i : Level n, a i) + ∑ i : Level n, (if i.val < rem then 1 else 0) :=
        Finset.sum_add_distrib
      _ = (∑ i : Level n, a i) + rem := by rw [sum_ite_lt_fin (2 ^ n) rem hrem_le]
      _ = K := by omega
  have hb_lt : ∀ i : Level n, b i < K + 1 := by
    intro i
    have hle : b i ≤ ∑ j : Level n, b j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  refine ⟨⟨fun i => ⟨b i, hb_lt i⟩, hb_sum⟩, ?_⟩
  intro i
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKmul : |(K : ℝ) * p i - (b i : ℝ)| ≤ 1 := by
    have h1 := ha_le i
    have h2 := ha_lt i
    dsimp only [b]
    split_ifs
    · push_cast
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp only [add_zero]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hEq : p i - gridLaw K (fun j => b j) i = ((K : ℝ) * p i - (b i : ℝ)) / (K : ℝ) := by
    unfold gridLaw
    field_simp
  change |p i - gridLaw K (fun j => b j) i| ≤ 1 / (K : ℝ)
  rw [hEq, abs_div, abs_of_pos hKpos]
  exact div_le_div_of_nonneg_right hKmul hKpos.le

private lemma gridLaw_simplex {α : Type*} [Fintype α] {K : ℕ} (hK : 0 < K)
    (d : countGrid α K) :
    simplex (gridLaw K (fun i => (d.val i).val)) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hK)
  refine ⟨fun i => by unfold gridLaw; positivity, ?_⟩
  unfold gridLaw
  rw [← Finset.sum_div, ← Nat.cast_sum, d.property, div_self hKne]

private lemma sum_prod_eq_one {α : Type*} [Fintype α] (m : ℕ) {p : α → ℝ} (hp : simplex p) :
    ∑ v : Fin m → α, ∏ j, p (v j) = 1 := by
  rw [← Fintype.prod_sum (fun _ : Fin m => p)]
  simp [hp.2]

private lemma sum_abs_prod_sub_prod_le {α : Type*} [Fintype α] :
    ∀ (m : ℕ) (p q : α → ℝ), simplex p → simplex q →
      ∑ v : Fin m → α, |∏ j, p (v j) - ∏ j, q (v j)| ≤ (m : ℝ) * ∑ i : α, |p i - q i|
  | 0, p, q, _, _ => by simp
  | m + 1, p, q, hp, hq => by
    let e : (α × (Fin m → α)) ≃ (Fin (m + 1) → α) := Fin.consEquiv (fun _ => α)
    rw [← Fintype.sum_equiv e (fun x => |∏ j, p (e x j) - ∏ j, q (e x j)|) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ a : α, ∀ w : Fin m → α,
        |∏ j, p (e (a, w) j) - ∏ j, q (e (a, w) j)| ≤
          |p a - q a| * (∏ j, p (w j)) + q a * |∏ j, p (w j) - ∏ j, q (w j)| := by
      intro a w
      have hpe : ∏ j, p (e (a, w) j) = p a * ∏ j, p (w j) := by
        rw [Fin.prod_univ_succ]
        rfl
      have hqe : ∏ j, q (e (a, w) j) = q a * ∏ j, q (w j) := by
        rw [Fin.prod_univ_succ]
        rfl
      rw [hpe, hqe]
      have hsplit : p a * ∏ j, p (w j) - q a * ∏ j, q (w j) =
          (p a - q a) * (∏ j, p (w j)) + q a * (∏ j, p (w j) - ∏ j, q (w j)) := by ring
      rw [hsplit]
      have hP0 : 0 ≤ ∏ j, p (w j) := Finset.prod_nonneg (fun j _ => hp.1 (w j))
      calc
        |(p a - q a) * (∏ j, p (w j)) + q a * (∏ j, p (w j) - ∏ j, q (w j))|
            ≤ |(p a - q a) * (∏ j, p (w j))| + |q a * (∏ j, p (w j) - ∏ j, q (w j))| :=
          abs_add_le _ _
        _ = |p a - q a| * (∏ j, p (w j)) + q a * |∏ j, p (w j) - ∏ j, q (w j)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hP0, abs_of_nonneg (hq.1 a)]
    calc
      ∑ a : α, ∑ w : Fin m → α, |∏ j, p (e (a, w) j) - ∏ j, q (e (a, w) j)|
          ≤ ∑ a : α, ∑ w : Fin m → α,
              (|p a - q a| * (∏ j, p (w j)) + q a * |∏ j, p (w j) - ∏ j, q (w j)|) :=
        Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun w _ => hstep a w))
      _ = (∑ a : α, |p a - q a|) * (∑ w : Fin m → α, ∏ j, p (w j)) +
            (∑ a : α, q a) * ∑ w : Fin m → α, |∏ j, p (w j) - ∏ j, q (w j)| := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ a : α, |p a - q a|) + ∑ w : Fin m → α, |∏ j, p (w j) - ∏ j, q (w j)| := by
        rw [sum_prod_eq_one m hp, hq.2]
        simp
      _ ≤ (∑ a : α, |p a - q a|) + (m : ℝ) * ∑ i : α, |p i - q i| := by
        gcongr
        exact sum_abs_prod_sub_prod_le m p q hp hq
      _ = ((m + 1 : ℕ) : ℝ) * ∑ i : α, |p i - q i| := by
        push_cast
        ring

private lemma objective_sub_le (two : Bool) (n : ℕ) {p q : Level n → ℝ}
    (hp : simplex p) (hq : simplex q) :
    objective two n p - objective two n q ≤
      (2 * (n : ℝ)) * (∑ i : Level n, |p i - q i|) * (2 : ℝ) ^ n := by
  unfold objective iidYield
  rw [← Finset.sum_sub_distrib]
  calc
    ∑ v : Fin (2 * n) → Level n,
        ((∏ i, p (v i)) * discreteScore two n v - (∏ i, q (v i)) * discreteScore two n v)
        = ∑ v : Fin (2 * n) → Level n,
            (∏ i, p (v i) - ∏ i, q (v i)) * discreteScore two n v := by
      refine Finset.sum_congr rfl (fun v _ => by ring)
    _ ≤ ∑ v : Fin (2 * n) → Level n,
          |∏ i, p (v i) - ∏ i, q (v i)| * (2 : ℝ) ^ n := by
      refine Finset.sum_le_sum (fun v _ => ?_)
      have h0 := discreteScore_nonneg two n v
      have h1 := discreteScore_le two n v
      calc
        (∏ i, p (v i) - ∏ i, q (v i)) * discreteScore two n v
            ≤ |∏ i, p (v i) - ∏ i, q (v i)| * discreteScore two n v :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ |∏ i, p (v i) - ∏ i, q (v i)| * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = (∑ v : Fin (2 * n) → Level n, |∏ i, p (v i) - ∏ i, q (v i)|) * (2 : ℝ) ^ n := by
      rw [← Finset.sum_mul]
    _ ≤ ((2 * n : ℕ) : ℝ) * (∑ i : Level n, |p i - q i|) * (2 : ℝ) ^ n := by
      gcongr
      exact sum_abs_prod_sub_prod_le (2 * n) p q hp hq
    _ = (2 * (n : ℝ)) * (∑ i : Level n, |p i - q i|) * (2 : ℝ) ^ n := by
      push_cast
      ring

end

end OMA.S_mo_449250_Proof

theorem OMA.solution : type_of% @OMA.S_mo_449250.main := by
  open OMA.S_mo_449250 OMA.S_mo_449250_Proof MeasureTheory Finset in
  intro two n
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p, hp, hmax⟩ := exists_max_objective two n
    have hprob := roadLaw_isProb hp
    have heq := expectedScore_roadLaw two n hp
    refine ⟨p, hp, hprob, heq, ?_⟩
    intro P hP
    rw [heq]
    exact (expectedScore_le_objective_roundLaw two n P).trans
      (hmax (roundLaw n P) (roundLaw_simplex n P))
  · intro p hp
    have heq := expectedScore_roadLaw two n hp
    constructor
    · intro hmax P hP
      rw [heq]
      exact (expectedScore_le_objective_roundLaw two n P).trans
        (hmax (roundLaw n P) (roundLaw_simplex n P))
    · intro hmax q hq
      have := roadLaw_isProb hq
      have h := hmax (roadLaw n q) inferInstance
      rw [expectedScore_roadLaw two n hq, heq] at h
      exact h
  · intro K hK
    let : Fintype (countGrid (Level n) K) :=
      Subtype.fintype (fun c : Level n → Fin (K + 1) => ∑ i, (c i).val = K)
    have hne : (Finset.univ : Finset (countGrid (Level n) K)).Nonempty := by
      let i0 : Level n := ⟨0, by positivity⟩
      let c0 : Level n → Fin (K + 1) := fun i =>
        if i = i0 then ⟨K, Nat.lt_succ_self K⟩ else ⟨0, Nat.succ_pos K⟩
      have hsum : ∑ i : Level n, (c0 i).val = K := by
        rw [Finset.sum_eq_single i0]
        · simp [c0]
        · intro i _ hi; simp [c0, hi]
        · intro h; exact absurd (Finset.mem_univ i0) h
      exact ⟨⟨c0, hsum⟩, Finset.mem_univ _⟩
    obtain ⟨c, _, hcmax⟩ := Finset.exists_max_image Finset.univ
      (fun d : countGrid (Level n) K => objective two n (gridLaw K (fun i => (d.val i).val))) hne
    refine ⟨c, fun d => hcmax d (Finset.mem_univ d), ?_⟩
    intro P hP
    set q := roundLaw n P
    have hq : simplex q := roundLaw_simplex n P
    obtain ⟨d, hd⟩ := exists_grid_approx hK hq
    set r := gridLaw K (fun i => (d.val i).val)
    have hr : simplex r := gridLaw_simplex hK d
    have hL1 : ∑ i : Level n, |q i - r i| ≤ (2 : ℝ) ^ n / (K : ℝ) := by
      calc
        ∑ i : Level n, |q i - r i| ≤ ∑ _i : Level n, (1 / (K : ℝ)) :=
          Finset.sum_le_sum (fun i _ => hd i)
        _ = (2 : ℝ) ^ n / (K : ℝ) := by
          simp [div_eq_mul_inv]
    have herr : objective two n q - objective two n r ≤
        (2 * (n : ℝ)) * (2 : ℝ) ^ n * (2 : ℝ) ^ n / (K : ℝ) := by
      calc
        objective two n q - objective two n r
            ≤ (2 * (n : ℝ)) * (∑ i : Level n, |q i - r i|) * (2 : ℝ) ^ n :=
          objective_sub_le two n hq hr
        _ ≤ (2 * (n : ℝ)) * ((2 : ℝ) ^ n / (K : ℝ)) * (2 : ℝ) ^ n := by
          gcongr
        _ = (2 * (n : ℝ)) * (2 : ℝ) ^ n * (2 : ℝ) ^ n / (K : ℝ) := by ring
    have h1 := expectedScore_le_objective_roundLaw two n P
    have h2 : objective two n r ≤ objective two n (gridLaw K (fun i => (c.val i).val)) :=
      hcmax d (Finset.mem_univ d)
    linarith
