import OMAStatements.S_mo_435603

open OMA.S_mo_435603

namespace OMA.P_mo_435603

private def S : Forest → ℝ
  | .nil => 0
  | .cons k s => S k + S s + 8 * (count k : ℝ) ^ 2 + 8 * (count k : ℝ) + 4

private lemma contDiffAt_two_props {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 1) :
    DifferentiableAt ℝ f 1 ∧
    DifferentiableAt ℝ (deriv f) 1 ∧
    (∀ᶠ z in nhds 1, DifferentiableAt ℝ f z) := by
  have h1 : ContDiffAt ℝ 1 (deriv f) 1 := hf.derivWithin (by simp [one_add_one_eq_two])
  have hev : ∀ᶠ z in nhds 1, ContDiffAt ℝ 2 f z := hf.eventually (by simp)
  refine ⟨hf.differentiableAt (by simp), h1.differentiableAt (by simp), ?_⟩
  exact hev.mono fun z hz => hz.differentiableAt (by simp)

private lemma deriv2_add {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 1) (hg : ContDiffAt ℝ 2 g 1) :
    deriv (fun z => f z + g z) 1 = deriv f 1 + deriv g 1 ∧
    deriv (deriv (fun z => f z + g z)) 1 = deriv (deriv f) 1 + deriv (deriv g) 1 := by
  obtain ⟨hf1, hfd1, hfev⟩ := contDiffAt_two_props hf
  obtain ⟨hg1, hgd1, hgev⟩ := contDiffAt_two_props hg
  refine ⟨deriv_add hf1 hg1, ?_⟩
  have heq : deriv (fun z => f z + g z) =ᶠ[nhds 1] fun z => deriv f z + deriv g z :=
    (hfev.and hgev).mono fun z ⟨hzf, hzg⟩ => deriv_add hzf hzg
  rw [heq.deriv_eq]
  exact deriv_add hfd1 hgd1

private lemma deriv2_mul {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 1) (hg : ContDiffAt ℝ 2 g 1) :
    deriv (fun z => f z * g z) 1 = deriv f 1 * g 1 + f 1 * deriv g 1 ∧
    deriv (deriv (fun z => f z * g z)) 1 =
      deriv (deriv f) 1 * g 1 + 2 * deriv f 1 * deriv g 1 + f 1 * deriv (deriv g) 1 := by
  obtain ⟨hf1, hfd1, hfev⟩ := contDiffAt_two_props hf
  obtain ⟨hg1, hgd1, hgev⟩ := contDiffAt_two_props hg
  refine ⟨deriv_mul hf1 hg1, ?_⟩
  have heq : deriv (fun z => f z * g z) =ᶠ[nhds 1]
      fun z => deriv f z * g z + f z * deriv g z :=
    (hfev.and hgev).mono fun z ⟨hzf, hzg⟩ => deriv_mul hzf hzg
  rw [heq.deriv_eq]
  change deriv (deriv f * g + f * deriv g) 1 = _
  rw [deriv_add (hfd1.mul hg1) (hf1.mul hgd1),
      deriv_mul hfd1 hg1, deriv_mul hf1 hgd1]
  ring

private lemma deriv2_id_mul {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 1) :
    deriv (fun z => z * g z) 1 = g 1 + deriv g 1 ∧
    deriv (deriv (fun z => z * g z)) 1 = 2 * deriv g 1 + deriv (deriv g) 1 := by
  have hid : ContDiffAt ℝ 2 (fun z : ℝ => z) 1 := contDiffAt_id
  have h := deriv2_mul hid hg
  have hd1 : deriv (fun z : ℝ => z) 1 = 1 := by simp
  have hdd1 : deriv (deriv (fun z : ℝ => z)) 1 = 0 := by
    have : deriv (fun z : ℝ => z) = fun _ => (1 : ℝ) := by ext z; simp
    rw [this]; simp
  refine ⟨?_, ?_⟩
  · rw [h.1, hd1]; ring
  · rw [h.2, hd1, hdd1]; ring

private lemma deriv2_const_mul (c : ℝ) {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 1) :
    deriv (fun z => c * g z) 1 = c * deriv g 1 ∧
    deriv (deriv (fun z => c * g z)) 1 = c * deriv (deriv g) 1 := by
  have hc : ContDiffAt ℝ 2 (fun _ : ℝ => c) 1 := contDiffAt_const
  have h := deriv2_mul hc hg
  have hd1 : deriv (fun _ : ℝ => c) 1 = 0 := by simp
  have hdd1 : deriv (deriv (fun _ : ℝ => c)) 1 = 0 := by
    have : deriv (fun _ : ℝ => c) = fun _ => (0 : ℝ) := by ext z; simp
    rw [this]; simp
  refine ⟨?_, ?_⟩
  · rw [h.1, hd1]; ring
  · rw [h.2, hd1, hdd1]; ring

private lemma deriv2_const_add (c : ℝ) {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 1) :
    deriv (fun z => c + g z) 1 = deriv g 1 ∧
    deriv (deriv (fun z => c + g z)) 1 = deriv (deriv g) 1 := by
  have hc : ContDiffAt ℝ 2 (fun _ : ℝ => c) 1 := contDiffAt_const
  have h := deriv2_add hc hg
  have hd1 : deriv (fun _ : ℝ => c) 1 = 0 := by simp
  have hdd1 : deriv (deriv (fun _ : ℝ => c)) 1 = 0 := by
    have : deriv (fun _ : ℝ => c) = fun _ => (0 : ℝ) := by ext z; simp
    rw [this]; simp
  refine ⟨?_, ?_⟩
  · rw [h.1, hd1]; ring
  · rw [h.2, hdd1]; ring

private lemma branchSum_props (f : Forest) :
    branchSum f 1 = (width f : ℝ) ∧
    ContDiffAt ℝ 2 (branchSum f) 1 ∧
    deriv (branchSum f) 1 = 2 * (count f : ℝ) - (width f : ℝ) ∧
    deriv (deriv (branchSum f)) 1 = S f - 6 * (count f : ℝ) + 2 * (width f : ℝ) := by
  induction f with
  | nil =>
    have h0 : branchSum .nil = fun _ => (0 : ℝ) := rfl
    have hd1 : deriv (branchSum .nil) = fun _ => (0 : ℝ) := by
      ext z; simp [h0]
    refine ⟨by simp [branchSum, width], ?_, ?_, ?_⟩
    · simpa [h0] using (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ => (0 : ℝ)) 1)
    · simp [hd1, count, width]
    · simp [hd1, S, count, width]
  | cons k s ihk ihs =>
    obtain ⟨hBk1, hcd_k, hdBk1, hddBk1⟩ := ihk
    obtain ⟨hBs1, hcd_s, hdBs1, hddBs1⟩ := ihs
    let D : ℝ → ℝ := fun z => (width k : ℝ) + 1 + (-1) * (z * branchSum k z)
    let h : ℝ → ℝ := fun z => z * (D z)⁻¹
    have hcons : branchSum (.cons k s) = fun z => h z + branchSum s z := rfl
    have hD1 : D 1 = 1 := by simp [D, hBk1]
    have hD1_ne : D 1 ≠ 0 := by rw [hD1]; norm_num
    have hh1 : h 1 = 1 := by simp [h, hD1]
    have hcd_zBk : ContDiffAt ℝ 2 (fun z => z * branchSum k z) 1 := contDiffAt_id.mul hcd_k
    have hcd_neg : ContDiffAt ℝ 2 (fun z => (-1) * (z * branchSum k z)) 1 :=
      contDiffAt_const.mul hcd_zBk
    have hcd_D : ContDiffAt ℝ 2 D 1 :=
      (contDiffAt_const.add contDiffAt_const).add hcd_neg
    have hcd_h : ContDiffAt ℝ 2 h 1 := contDiffAt_id.mul (hcd_D.inv hD1_ne)
    have hcd_cons : ContDiffAt ℝ 2 (branchSum (.cons k s)) 1 := by
      rw [hcons]; exact hcd_h.add hcd_s
    have hdzBk := deriv2_id_mul hcd_k
    have hd_neg := deriv2_const_mul (-1) hcd_zBk
    have hdD_add := deriv2_const_add ((width k : ℝ) + 1) hcd_neg
    have hdD1 : deriv D 1 = -2 * (count k : ℝ) := by
      change deriv (fun z => ((width k : ℝ) + 1) + (-1) * (z * branchSum k z)) 1 = _
      rw [hdD_add.1, hd_neg.1, hdzBk.1, hBk1, hdBk1]; ring
    have hddD1 : deriv (deriv D) 1 =
        -(2 * deriv (branchSum k) 1 + deriv (deriv (branchSum k)) 1) := by
      change deriv (deriv (fun z => ((width k : ℝ) + 1) + (-1) * (z * branchSum k z))) 1 = _
      rw [hdD_add.2, hd_neg.2, hdzBk.2]; ring
    have hDh_ev : (fun z => D z * h z) =ᶠ[nhds 1] fun z => z := by
      have hne : ∀ᶠ z in nhds 1, D z ≠ 0 := hcd_D.continuousAt.eventually_ne hD1_ne
      exact hne.mono fun z hz => by
        dsimp [h]
        field_simp [hz]
    have hd_id : deriv (fun z : ℝ => z) 1 = 1 := by simp
    have hdd_id : deriv (deriv (fun z : ℝ => z)) 1 = 0 := by
      have : deriv (fun z : ℝ => z) = fun _ => (1 : ℝ) := by ext z; simp
      rw [this]; simp
    have hDh_d1 : deriv (fun z => D z * h z) 1 = 1 := by
      rw [hDh_ev.deriv_eq, hd_id]
    have hDh_dd1 : deriv (deriv (fun z => D z * h z)) 1 = 0 := by
      have : deriv (fun z => D z * h z) =ᶠ[nhds 1] deriv (fun z : ℝ => z) :=
        hDh_ev.deriv
      rw [this.deriv_eq, hdd_id]
    have hDh_mul := deriv2_mul hcd_D hcd_h
    have hdh1 : deriv h 1 = 1 + 2 * (count k : ℝ) := by
      have := hDh_mul.1
      rw [hDh_d1, hD1, hh1, hdD1] at this
      linarith
    have hddh1 : deriv (deriv h) 1 = S k + 8 * (count k : ℝ) ^ 2 + 2 * (count k : ℝ) := by
      have := hDh_mul.2
      rw [hDh_dd1, hD1, hh1, hdD1, hddD1, hdh1, hdBk1, hddBk1] at this
      linarith
    have hcons_add := deriv2_add hcd_h hcd_s
    refine ⟨?_, hcd_cons, ?_, ?_⟩
    · rw [hcons]; dsimp; rw [hh1, hBs1]; simp [width]
    · rw [hcons, hcons_add.1, hdh1, hdBs1]
      simp [count, width]; ring
    · rw [hcons, hcons_add.2, hddh1, hddBs1]
      simp [S, count, width]; ring

private lemma width_mul_secondMoment (f : Forest) (hw : 0 < width f) :
    (width f : ℝ) * secondMoment f = S f := by
  obtain ⟨hB1, hcd, hdB1, hddB1⟩ := branchSum_props f
  have hret : returnGen f = fun z => (1 / (width f : ℝ)) * (z * branchSum f z) := rfl
  have hcd_zB : ContDiffAt ℝ 2 (fun z => z * branchSum f z) 1 := contDiffAt_id.mul hcd
  have hdzB := deriv2_id_mul hcd
  have hd_ret := deriv2_const_mul (1 / (width f : ℝ)) hcd_zB
  have h1 : deriv (returnGen f) 1 =
      (1 / (width f : ℝ)) * (branchSum f 1 + deriv (branchSum f) 1) := by
    rw [hret, hd_ret.1, hdzB.1]
  have h2 : deriv (deriv (returnGen f)) 1 =
      (1 / (width f : ℝ)) * (2 * deriv (branchSum f) 1 + deriv (deriv (branchSum f)) 1) := by
    rw [hret, hd_ret.2, hdzB.2]
  have hw_ne : (width f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hw)
  rw [secondMoment, h1, h2, hB1, hdB1, hddB1]
  field_simp [hw_ne]
  ring

private lemma S_le_bound (f : Forest) :
    S f ≤ (8 * (count f : ℝ) ^ 3 + 4 * (count f : ℝ)) / 3 := by
  induction f with
  | nil => simp [S, count]
  | cons k s ihk ihs =>
    have hc : (count (.cons k s) : ℝ) = (count k : ℝ) + 1 + (count s : ℝ) := by
      simp [count]
    have hk0 : (0 : ℝ) ≤ (count k : ℝ) := Nat.cast_nonneg _
    have hs0 : (0 : ℝ) ≤ (count s : ℝ) := Nat.cast_nonneg _
    have hdiff : (0 : ℝ) ≤
        24 * (count k : ℝ) ^ 2 * (count s : ℝ) +
        24 * (count k : ℝ) * (count s : ℝ) ^ 2 +
        24 * (count s : ℝ) ^ 2 +
        24 * (count s : ℝ) +
        48 * (count k : ℝ) * (count s : ℝ) := by positivity
    simp only [S, hc]
    linarith

private lemma count_path (m : ℕ) : count (path m) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [path, count, ih]

private lemma width_path {m : ℕ} (hm : 0 < m) : width (path m) = 1 := by
  cases m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ m => simp [path, width]

private lemma S_path (m : ℕ) : S (path m) = (8 * (m : ℝ) ^ 3 + 4 * (m : ℝ)) / 3 := by
  induction m with
  | zero => simp [path, S]
  | succ m ih =>
    simp only [path, S, ih, count_path, Nat.cast_add, Nat.cast_one]
    ring

end OMA.P_mo_435603

open OMA.S_mo_435603 OMA.P_mo_435603 in
theorem OMA.solution : type_of% @OMA.S_mo_435603.main := by
  refine ⟨?_, ?_⟩
  · intro f hw
    rw [width_mul_secondMoment f hw]
    exact S_le_bound f
  · intro m hm
    have hw : width (path m) = 1 := width_path hm
    have h := width_mul_secondMoment (path m) (by omega)
    rw [hw, Nat.cast_one, one_mul, S_path] at h
    exact h
