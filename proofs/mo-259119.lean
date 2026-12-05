import OMAStatements.S_mo_259119

-- Problem: Symmetries of double trigonometric sum (MO 259119)
-- Credit: @conwaypc98-netizen

theorem OMA.solution : type_of% @OMA.S_mo_259119.main := by
  intro z x y
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine tsum_congr fun n => tsum_congr fun m => ?_
    have hcos : Real.cos ((n : ℝ) * (x + 2 * Real.pi)) = Real.cos ((n : ℝ) * x) := by
      rw [mul_add, mul_comm (n : ℝ) (2 * Real.pi), mul_comm (2 : ℝ) Real.pi]
      rw [show (n : ℝ) * x + Real.pi * 2 * (n : ℝ) = (n : ℝ) * x + (n : ℤ) * (2 * Real.pi) by ring]
      exact Real.cos_add_int_mul_two_pi ((n : ℝ) * x) n
    rw [hcos]
  · refine tsum_congr fun n => tsum_congr fun m => ?_
    rw [mul_neg, Real.cos_neg]
  · refine tsum_congr fun n => tsum_congr fun m => ?_
    have hcos : Real.cos ((m : ℝ) * (y + 2 * Real.pi)) = Real.cos ((m : ℝ) * y) := by
      rw [show (m : ℝ) * (y + 2 * Real.pi) = (m : ℝ) * y + (m : ℤ) * (2 * Real.pi) by ring]
      exact Real.cos_add_int_mul_two_pi ((m : ℝ) * y) m
    rw [hcos]
  · refine tsum_congr fun n => tsum_congr fun m => ?_
    rw [mul_neg, Real.cos_neg]
