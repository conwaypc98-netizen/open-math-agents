import OMAStatements.S_mo_355738

-- Problem: Implicit function theorem for subdifferentiable convex functions (MO 355738)
-- Disproof via F (x, y) = x + |y|, whose unique zero is g y = -|y|.
-- Credit: @conwaypc98-netizen

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355738.main) := by
  intro hmain
  let F : ℝ × ℝ → ℝ := fun p => p.1 + |p.2|
  have hconv : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, ?_⟩
    intro p _ q _ a b ha hb hab
    change (a • p + b • q).1 + |(a • p + b • q).2| ≤ a * (p.1 + |p.2|) + b * (q.1 + |q.2|)
    have h1 : (a • p + b • q).1 = a * p.1 + b * q.1 := by simp [smul_eq_mul]
    have h2 : (a • p + b • q).2 = a * p.2 + b * q.2 := by simp [smul_eq_mul]
    rw [h1, h2]
    have habs : |a * p.2 + b * q.2| ≤ a * |p.2| + b * |q.2| := by
      calc |a * p.2 + b * q.2|
          ≤ |a * p.2| + |b * q.2| := abs_add_le _ _
        _ = |a| * |p.2| + |b| * |q.2| := by rw [abs_mul, abs_mul]
        _ = a * |p.2| + b * |q.2| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
    linarith
  have hsub : ∀ p : ℝ × ℝ, ∃ a b : ℝ, ∀ q : ℝ × ℝ,
      F p + a * (q.1 - p.1) + b * (q.2 - p.2) ≤ F q := by
    intro p
    by_cases hp : 0 ≤ p.2
    · refine ⟨1, 1, fun q => ?_⟩
      change p.1 + |p.2| + 1 * (q.1 - p.1) + 1 * (q.2 - p.2) ≤ q.1 + |q.2|
      rw [abs_of_nonneg hp]
      linarith [le_abs_self q.2]
    · refine ⟨1, -1, fun q => ?_⟩
      change p.1 + |p.2| + 1 * (q.1 - p.1) + (-1) * (q.2 - p.2) ≤ q.1 + |q.2|
      rw [abs_of_neg (lt_of_not_ge hp)]
      linarith [neg_le_abs q.2]
  have h00 : F (0, 0) = 0 := by simp [F]
  have hderiv : HasDerivAt (fun x : ℝ => F (x, 0)) 1 0 := by
    have heq : (fun x : ℝ => F (x, 0)) = id := by
      funext x; simp [F]
    rw [heq]
    exact hasDerivAt_id (0 : ℝ)
  have huniq : ∀ y : ℝ, ∃! x : ℝ, F (x, y) = 0 := by
    intro y
    refine ⟨-|y|, by simp [F], ?_⟩
    intro x hx
    change x + |y| = 0 at hx
    linarith
  obtain ⟨g, hfg, hconc⟩ := hmain F hconv hsub h00 hderiv huniq
  have hgeq : ∀ᶠ y in nhds (0 : ℝ), g y = -|y| := by
    filter_upwards [hfg] with y hy
    change g y + |y| = 0 at hy
    linarith
  have hg0 : g 0 = 0 := by
    have h0 := hgeq.self_of_nhds
    simpa using h0
  rcases hconc with hdiff | ⟨s, hs⟩
  · have hdiff_abs : DifferentiableAt ℝ (fun y : ℝ => -|y|) 0 :=
      hdiff.congr_of_eventuallyEq (hgeq.mono fun y hy => hy.symm)
    have hdiff_pos : DifferentiableAt ℝ (fun y : ℝ => |y|) 0 := by
      simpa using hdiff_abs.neg
    exact not_differentiableAt_abs_zero hdiff_pos
  · have hcomb : ∀ᶠ y in nhds (0 : ℝ), s * y ≤ -|y| := by
      filter_upwards [hgeq, hs] with y hy1 hy2
      rw [hg0, zero_add, hy1] at hy2
      exact hy2
    rw [Metric.eventually_nhds_iff] at hcomb
    obtain ⟨δ, hδ_pos, hδ⟩ := hcomb
    have hpos : s * (δ / 2) ≤ -|δ / 2| := by
      apply hδ
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    have hneg : s * (-(δ / 2)) ≤ -|-(δ / 2)| := by
      apply hδ
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]
      linarith
    rw [abs_of_pos (by linarith)] at hpos
    rw [abs_neg, abs_of_pos (by linarith)] at hneg
    linarith
