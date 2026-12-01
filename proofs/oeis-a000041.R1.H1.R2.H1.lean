import OMAReductions.R_oeis_a000041_R1_H1_R2
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.IntervalCases
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Expand

/-! The quotient of the partition number at 5k+4 modulo five.
The Euler product uses EmadY's merged root reduction. The proof of
the five-dissection uses a sign-reversing reflection on pentagonal indices. -/
namespace OMA.R_oeis_a000041_R1
open private pentagonalSeries_mul_genFun from OMAReductions.R_oeis_a000041_R1
namespace RamanujanFive
open Finset PowerSeries OMA.S_oeis_a000041
noncomputable section

abbrev E := pentagonalSeries ℤ
def part (r : ℕ) (f : PowerSeries ℤ) : PowerSeries ℤ :=
  mk fun n => if n % 5 = r then f.coeff n else 0

@[simp] theorem coeff_part (n r : ℕ) (f : PowerSeries ℤ) :
    (part r f).coeff n = if n % 5 = r then f.coeff n else 0 := coeff_mk _ _

private def G (p : ℤ × ℤ) := (pentagonal p.1, pentagonal p.2)
private theorem injG : Function.Injective G :=
  fun _ _ h => Prod.ext (pentagonal_injective (congrArg Prod.fst h))
    (pentagonal_injective (congrArg Prod.snd h))
private def shell (n : ℕ) := (antidiagonal n).preimage G injG.injOn
private theorem mem_shell {p : ℤ × ℤ} {n : ℕ} :
    p ∈ shell n ↔ pentagonal p.1 + pentagonal p.2 = n := by simp [shell,G]
private def sign (p : ℤ × ℤ) : ℤ := (p.1+p.2).negOnePow
private def line (p : ℤ × ℤ) : Prop := 5 ∣ p.2-2*p.1+1
private instance (p : ℤ × ℤ) : Decidable (line p) := by unfold line; infer_instance
private def reflect (p : ℤ × ℤ) : ℤ × ℤ :=
  let l := (p.2-2*p.1+1)/5
  (1-p.1-4*l,1-2*p.1-3*l)

private theorem refl_facts {p : ℤ × ℤ} (hp : line p) :
    line (reflect p) ∧ reflect (reflect p) = p ∧
    pentagonal (reflect p).1 + pentagonal (reflect p).2 =
      pentagonal p.1 + pentagonal p.2 ∧ sign (reflect p) = -sign p := by
  obtain ⟨i,j⟩ := p
  obtain ⟨l, hl⟩ := hp
  change j-2*i+1=5*l at hl
  have hj : j=2*i-1+5*l := by omega
  subst j
  have hr : reflect (i,2*i-1+5*l)=(1-i-4*l,1-2*i-3*l) := by
    simp [reflect,show 2*i-1+5*l-2*i+1=5*l by ring]
  rw [hr]
  have hl' : 1-2*i-3*l-2*(1-i-4*l)+1=5*l := by ring
  refine ⟨⟨l,hl'⟩, ?_, ?_, ?_⟩
  · simp [reflect,hl']; ring_nf; trivial
  · have hh : 2*((pentagonal (1-i-4*l):ℤ) + pentagonal (1-2*i-3*l)) =
        2*((pentagonal i:ℤ) + pentagonal (2*i-1+5*l)) := by
      simp only [mul_add, two_mul_natCast_pentagonal]; ring
    change pentagonal (1-i-4*l)+pentagonal (1-2*i-3*l)=pentagonal i+pentagonal (2*i-1+5*l)
    exact_mod_cast (by omega : (pentagonal (1-i-4*l):ℤ) + pentagonal (1-2*i-3*l) =
        (pentagonal i:ℤ) + pentagonal (2*i-1+5*l))
  · change ((1-i-4*l)+(1-2*i-3*l)).negOnePow = -((i+(2*i-1+5*l)).negOnePow:ℤ)
    have he : (1-i-4*l)+(1-2*i-3*l) = (i+(2*i-1+5*l)) + (2*(1-3*i-6*l)+1) := by ring
    rw [he,Int.negOnePow_add,Int.negOnePow_odd (2*(1-3*i-6*l)+1) ⟨1-3*i-6*l,by ring⟩]
    simp

private theorem sum_line (n : ℕ) : ∑ p ∈ shell n, (if line p then sign p else 0) = 0 := by
  classical
  let S := (shell n).filter line
  have self : ∑ p ∈ S, sign p = ∑ p ∈ S, -sign p := by
    apply Finset.sum_bij' (fun p _ => reflect p) (fun p _ => reflect p)
    · intro p hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      have h := refl_facts h2
      exact mem_filter.mpr ⟨mem_shell.mpr (h.2.2.1.trans (mem_shell.mp h1)),h.1⟩
    · intro p hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      have h := refl_facts h2
      exact mem_filter.mpr ⟨mem_shell.mpr (h.2.2.1.trans (mem_shell.mp h1)),h.1⟩
    · intro p hp; exact (refl_facts (mem_filter.mp hp).2).2.1
    · intro p hp; exact (refl_facts (mem_filter.mp hp).2).2.1
    · intro p hp; simp [(refl_facts (mem_filter.mp hp).2).2.2.2]
  rw [Finset.sum_neg_distrib] at self
  rw [← Finset.sum_filter]
  change ∑ p ∈ S, sign p = 0
  omega

private def cls (i : ℤ) : ℕ :=
  if i%5=1 then 1 else if i%5=0 ∨ i%5=2 then 0 else 2

private theorem pent_mod (i : ℤ) : pentagonal i % 5 = cls i := by
  have h0 : i-5*(i/5)-i%5=0 := by omega
  have he : 2*(pentagonal i:ℤ) =
      5*((i/5)*(3*(i+i%5)-1)) + 3*(i%5)^2-i%5 := by
    rw [two_mul_natCast_pentagonal]
    linear_combination (3*(i+i%5)-1)*h0
  have hlow : 0 ≤ i%5 := by omega
  have hhigh : i%5 < 5 := by omega
  unfold cls
  generalize hz : i%5 = r at he hlow hhigh ⊢
  interval_cases r <;> norm_num at he ⊢ <;> omega

theorem pent_mod_cases (i : ℤ) : pentagonal i % 5 = 0 ∨ pentagonal i % 5 = 1 ∨ pentagonal i % 5 = 2 := by
  rw [pent_mod]; unfold cls; split_ifs <;> simp

private def wt (r s : ℕ) (p : ℤ × ℤ) : ℤ :=
  if cls p.1 = r ∧ cls p.2 = s then sign p else 0

private theorem coeff_pair (r s n : ℕ) :
    ((part r E)*(part s E)).coeff n = ∑ p ∈ shell n, wt r s p := by
  classical
  let W (p : ℕ × ℕ) : ℤ := (part r E).coeff p.1 * (part s E).coeff p.2
  have he (p : ℤ × ℤ) : W (G p) = wt r s p := by
    simp only [W,G,coeff_part,coeff_pentagonalSeries_pentagonal,pent_mod,wt,sign]
    by_cases ha : cls p.1 = r <;> by_cases hb : cls p.2 = s <;>
      simp only [ha,hb,ite_true,ite_false,and_self,true_and,false_and,Int.negOnePow_add,
        Units.val_mul,Int.cast_id,zero_mul,mul_zero]
  rw [coeff_mul]
  change ∑ p ∈ antidiagonal n, W p = _
  calc
    _ = ∑ p ∈ (shell n).image G, W p := by
      symm
      apply sum_subset
      · intro p hp
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
        simpa [shell] using hu
      · intro p hp hn
        by_cases h1 : p.1 ∈ Set.range pentagonal
        · obtain ⟨u,hu⟩ := h1
          have h2 : p.2 ∉ Set.range pentagonal := by
            rintro ⟨v,hv⟩
            have hG : G (u,v) = p := Prod.ext hu hv
            exact hn (mem_image.mpr ⟨(u,v),by simpa [shell,hG] using hp,hG⟩)
          simp [W,coeff_pentagonalSeries_eq_zero ℤ h2]
        · simp [W,coeff_pentagonalSeries_eq_zero ℤ h1]
    _ = _ := by rw [sum_image (fun _ _ _ _ h => injG h)]; exact sum_congr rfl fun p _ => he p

private theorem wt_ident (p : ℤ × ℤ) :
    wt 0 2 p + wt 2 0 p + (wt 1 1 p + wt 1 1 p) =
    (if line p then sign p else 0) + (if line p.swap then sign p else 0) := by
  obtain ⟨i,j⟩ := p
  have h1 : 5 ∣ j-2*i+1 ↔ (j%5-2*(i%5)+1)%5=0 := by omega
  have h2 : 5 ∣ i-2*j+1 ↔ (i%5-2*(j%5)+1)%5=0 := by omega
  simp only [wt,line,Prod.swap,cls,h1,h2]
  have hi := Int.emod_nonneg i (by decide : (5:ℤ)≠0)
  have hi' := Int.emod_lt_of_pos i (by decide : (0:ℤ)<5)
  have hj := Int.emod_nonneg j (by decide : (5:ℤ)≠0)
  have hj' := Int.emod_lt_of_pos j (by decide : (0:ℤ)<5)
  generalize i%5 = u at hi hi' ⊢
  generalize j%5 = v at hj hj' ⊢
  interval_cases u <;> interval_cases v <;> norm_num

private theorem swap_line (n : ℕ) : ∑ p ∈ shell n, (if line p.swap then sign p else 0) = 0 := by
  refine Eq.trans ?_ (sum_line n)
  refine sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_ ?_
  · intro p hp; exact mem_shell.mpr ((add_comm (pentagonal p.2) (pentagonal p.1)).trans (mem_shell.mp hp))
  · intro p hp; exact mem_shell.mpr ((add_comm (pentagonal p.2) (pentagonal p.1)).trans (mem_shell.mp hp))
  · simp
  · simp
  · intro p _; simp [sign,add_comm]

theorem section_relation : part 0 E * part 2 E = -(part 1 E * part 1 E) := by
  ext n
  have hh := sum_congr (s₁ := shell n) rfl (fun p _ => wt_ident p)
  simp only [sum_add_distrib, ←coeff_pair, sum_line,swap_line,zero_add] at hh
  rw [mul_comm (part 2 E) (part 0 E)] at hh
  simp only [map_neg]
  omega

theorem sections_all : E = part 0 E + part 1 E + part 2 E := by
  ext n
  simp only [map_add,coeff_part]
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨i,rfl⟩ := h
    rcases pent_mod_cases i with h | h | h <;> simp [h]
  · simp [coeff_pentagonalSeries_eq_zero ℤ h]

/-- Nonzero coefficients occur only in the indicated class. -/
def Pure {R : Type*} [CommRing R] (m r : ℕ) (f : PowerSeries R) : Prop :=
  ∀ n, n % m ≠ r % m → f.coeff n = 0

theorem Pure.mul {R : Type*} [CommRing R] {m r s : ℕ} {f g : PowerSeries R}
    (hf : Pure m r f) (hg : Pure m s g) : Pure m (r+s) (f*g) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  dsimp at h ⊢
  by_cases hi : i%m=r%m
  · have hj : j%m≠s%m := by
      intro he; apply hn; rw [←h,Nat.add_mod,hi,he,← Nat.add_mod]
    rw [hg j hj,mul_zero]
  · rw [hf i hi,zero_mul]

theorem Pure.pow {R : Type*} [CommRing R] {m r : ℕ} {f : PowerSeries R}
    (hf : Pure m r f) (k : ℕ) : Pure m (r*k) (f^k) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,pow_zero]
    intro n hn
    have : n≠0 := by rintro rfl; contradiction
    simp [coeff_one,this]
  | succ k ih => simpa [pow_succ,Nat.mul_succ] using ih.mul hf

private theorem part_pure (r : ℕ) (hr : r<5) (f : PowerSeries ℤ) : Pure 5 r (part r f) := by
  intro n hn
  simp [coeff_part,Nat.mod_eq_of_lt hr] at hn ⊢
  exact fun h => False.elim (hn h)

private theorem part_grade {s : ℕ} {f : PowerSeries ℤ} (hf : Pure 5 s f) (r : ℕ) :
    part r f = if s%5=r then f else 0 := by
  ext n
  rw [coeff_part]
  by_cases h : s%5=r
  · rw [if_pos h]; split_ifs with he
    · rfl
    · exact (hf n (by omega)).symm
  · rw [if_neg h, map_zero]; split_ifs with he
    · exact hf n (by omega)
    · rfl

private theorem part_add (r : ℕ) (f g : PowerSeries ℤ) :
    part r (f+g) = part r f + part r g := by
  ext n; by_cases h : n%5=r <;> simp [h]
private theorem part_neg (r : ℕ) (f : PowerSeries ℤ) : part r (-f) = -part r f := by
  ext n; by_cases h : n%5=r <;> simp [h]
private theorem part_nsmul (r k : ℕ) (f : PowerSeries ℤ) :
    part r (k • f) = k • part r f := by
  ext n
  simp only [coeff_part,map_nsmul]
  split_ifs <;> simp

private theorem part_left_zero {f : PowerSeries ℤ} (g : PowerSeries ℤ) (r : ℕ)
    (hr : r<5) (hf : Pure 5 0 f) : part r (f*g) = f*part r g := by
  ext n
  simp only [coeff_part,coeff_mul]
  split_ifs with h
  · apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ hij
    have ht : i+j=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : i%5=0
    · have hj : j%5=r := by omega
      simp [hj]
    · simp [hf i (by simpa using hi)]
  · symm
    apply Finset.sum_eq_zero
    rintro ⟨i,j⟩ hij
    have ht : i+j=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : i%5=0
    · have hj : j%5≠r := by omega
      simp [hj]
    · simp [hf i (by simpa using hi)]

abbrev A := part 0 E
abbrev B := part 1 E
abbrev Cc := part 2 E
abbrev P := Nat.Partition.genFun (fun _ _ => (1 : ℤ))

theorem coeff_P (n : ℕ) : P.coeff n = OMA.S_oeis_a000041.a n := by
  rw [Nat.Partition.coeff_genFun]
  simp [OMA.S_oeis_a000041.a,Finsupp.prod]

def normSeries : PowerSeries ℤ := A^5 + 11*B^5 + Cc^5
private def adjSeries : PowerSeries ℤ :=
  A^4 + -(A^3*B) + (2 : ℕ) • (A^2*B^2) + -((3 : ℕ) • (A*B^3)) + (5 : ℕ) • B^4 +
  -((3 : ℕ) • (B^3*Cc)) + (2 : ℕ) • (B^2*Cc^2) + -(B*Cc^3) + Cc^4


private theorem norm_mul_P : normSeries * P = adjSeries := by
  have hd : E * adjSeries = normSeries := by
    conv_lhs => arg 1; rw [sections_all]
    unfold normSeries adjSeries
    simp only [nsmul_eq_mul]
    linear_combination (A^3-A^2*B+2*A*B^2-6*B^3+2*B^2*Cc-B*Cc^2+Cc^3)*section_relation
  rw [←hd,mul_comm E adjSeries,mul_assoc,pentagonalSeries_mul_genFun,mul_one]

private theorem adj_part : part 4 adjSeries = 5*B^4 := by
  have ha := part_pure 0 (by decide) E
  have hb := part_pure 1 (by decide) E
  have hc := part_pure 2 (by decide) E
  unfold adjSeries
  simp only [part_add,part_neg,part_nsmul,
    part_grade (ha.pow 4),part_grade ((ha.pow 3).mul hb),
    part_grade ((ha.pow 2).mul (hb.pow 2)),part_grade (ha.mul (hb.pow 3)),
    part_grade (hb.pow 4),part_grade ((hb.pow 3).mul hc),
    part_grade ((hb.pow 2).mul (hc.pow 2)),part_grade (hb.mul (hc.pow 3)),
    part_grade (hc.pow 4)]
  norm_num [nsmul_eq_mul]

private theorem norm_pure : Pure 5 0 normSeries := by
  have ha := (part_pure 0 (by decide) E).pow 5
  have hb := (part_pure 1 (by decide) E).pow 5
  have hc := (part_pure 2 (by decide) E).pow 5
  intro n hn
  unfold normSeries
  simp only [map_add,← Nat.cast_ofNat (R := PowerSeries ℤ) (n := 11), ←nsmul_eq_mul,map_nsmul]
  rw [ha n (by simpa using hn),hb n (by simpa using hn),hc n (by simpa using hn)]
  simp

theorem norm_section : normSeries * part 4 P = 5*B^4 := by
  rw [←part_left_zero P 4 (by decide) norm_pure,norm_mul_P,adj_part]

theorem norm_unit : IsUnit normSeries := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  have he : E.coeff 0 = 1 := by
    simpa [pentagonal] using (coeff_pentagonalSeries_pentagonal ℤ 0)
  have hA : constantCoeff A = 1 := by rw [←coeff_zero_eq_constantCoeff]; simpa [A] using he
  have hB : constantCoeff B = 0 := by rw [←coeff_zero_eq_constantCoeff]; simp [B]
  have hC : constantCoeff Cc = 0 := by rw [←coeff_zero_eq_constantCoeff]; simp [Cc]
  simp [normSeries,hA,hB,hC]

theorem normalized_section :
    ∃ H : PowerSeries ℤ, normSeries * H = B^4 ∧ part 4 P = 5*H := by
  obtain ⟨u,hu⟩ := norm_unit
  refine ⟨↑(u⁻¹)*B^4,?_,?_⟩
  · rw [←hu,←mul_assoc,Units.mul_inv,one_mul]
  · have he := norm_section
    rw [←hu] at he
    calc
      part 4 P = (↑(u⁻¹)*↑u)*part 4 P := by simp
      _ = ↑(u⁻¹)*(5*B^4) := by rw [mul_assoc,he]
      _ = _ := by ring

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev red := PowerSeries.map (Int.castRingHom (ZMod 5))

private theorem pow_five (f : PowerSeries (ZMod 5)) :
    f^5 = PowerSeries.expand 5 (by decide) f := by
  have h := MvPowerSeries.map_frobenius_expand (R := ZMod 5) (f := f) 5 (by decide)
  have hh : frobenius (ZMod 5) 5 = RingHom.id _ := Subsingleton.elim _ _
  rw [hh,MvPowerSeries.map_id] at h
  exact h.symm

private theorem red_norm : red normSeries = PowerSeries.expand 5 (by decide) (red E) := by
  rw [←pow_five]
  have he := congrArg red sections_all
  simp only [map_add] at he
  conv_rhs => arg 1; rw [he]
  simp only [normSeries,map_add,map_mul,map_pow,map_ofNat]
  have h11 : (11 : PowerSeries (ZMod 5)) = 1 := by
    simpa only [map_ofNat,map_one] using congrArg (PowerSeries.C (R := ZMod 5)) (show (11:ZMod 5)=1 by decide)
  rw [h11,one_mul]
  simp only [pow_five,map_add]

private theorem coeff_section {H : PowerSeries ℤ} (hh : part 4 P = 5*H) (n : ℕ) :
    (if n%5=4 then (a n : ℤ) else 0) = 5*H.coeff n := by
  have h := congrArg (coeff n) hh
  have hl : (coeff n) ((5:PowerSeries ℤ)*H) = 5 * (H.coeff n) := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using map_nsmul (coeff n) 5 H
  simpa only [coeff_part,coeff_P,hl] using h

private theorem pent_shift (v : ℤ) : pentagonal (1-5*v) = 25*pentagonal v+1 := by
  have h := two_mul_natCast_pentagonal (1-5*v)
  have h' := two_mul_natCast_pentagonal v
  exact_mod_cast (by nlinarith : (pentagonal (1-5*v):ℤ) = 25*(pentagonal v:ℤ)+1)

private theorem sign_shift (v : ℤ) : (1-5*v).negOnePow = -v.negOnePow := by
  rw [show 1-5*v = v+(2*(-3*v)+1) by ring, Int.negOnePow_add,
    Int.negOnePow_odd (2*(-3*v)+1) ⟨-3*v,by ring⟩]
  simp

private theorem section_one : B = -(X * expand 25 (by decide) E) := by
  classical
  ext n
  by_cases hrep : ∃ v : ℤ, n=25*pentagonal v+1
  · obtain ⟨v,rfl⟩ := hrep
    have hmod : (25*pentagonal v+1)%5=1 := by omega
    rw [show B = part 1 E from rfl,coeff_part,if_pos hmod,←pent_shift,
      coeff_pentagonalSeries_pentagonal,sign_shift,pent_shift,map_neg]
    conv_rhs => arg 1; arg 2; arg 1; rw [←pow_one (X (R := ℤ))]
    rw [coeff_X_pow_mul,coeff_expand_mul]
    simp [E]
  · have hl : B.coeff n=0 := by
      rw [show B = part 1 E from rfl,coeff_part]
      split_ifs with hmod
      · apply coeff_pentagonalSeries_eq_zero
        rintro ⟨i,rfl⟩
        rw [pent_mod] at hmod
        have hi : i%5=1 := by contrapose! hmod; simp [cls,hmod]; split_ifs <;> decide
        have hidx : i=1-5*(-(i/5)) := by omega
        exact hrep ⟨-(i/5),(congrArg pentagonal hidx).trans (pent_shift _)⟩
      · rfl
    rw [hl,map_neg]
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [←pow_one (X (R := ℤ)),coeff_X_pow_mul,coeff_expand]
      split_ifs with hd
      · have hw : n/25 ∉ Set.range pentagonal := by
          rintro ⟨v,hv⟩; apply hrep; refine ⟨v,?_⟩; omega
        simp [E,coeff_pentagonalSeries_eq_zero ℤ hw]
      · simp

private theorem red_E : red E = pentagonalSeries (ZMod 5) := by
  ext n
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨i,rfl⟩ := h
    simp [red,E]
  · simp [red,E,coeff_pentagonalSeries_eq_zero _ h]

private theorem normalized_mod {H : PowerSeries ℤ} (hh : normSeries * H = B^4) :
    red H = X^4 * ((red E)^19)^5 := by
  have hu : IsUnit (red E) := by
    apply IsUnit.map
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    have h : E.coeff 0 = 1 := by simpa [E,pentagonal] using coeff_pentagonalSeries_pentagonal ℤ 0
    rw [←coeff_zero_eq_constantCoeff,h]
    exact isUnit_one
  apply (hu.pow 5).mul_left_cancel
  have h := congrArg red hh
  simp only [map_mul,map_pow,red_norm,←pow_five] at h
  rw [h,section_one]
  simp only [map_neg,map_mul,red,map_X,map_expand]
  have he (f : PowerSeries (ZMod 5)) : expand 25 (by decide) f=f^25 := by
    change expand (5*5) _ f = f^(5*5)
    rw [expand_mul 5 (by decide) 5 (by decide),←pow_five,←pow_five,pow_mul]
  rw [he]
  ring

/-- The quotient on Ramanujan's progression is determined modulo five by Euler's series. -/
theorem quotient_filter (k : ℕ) : 5 ∣ a (5*k+4) ∧
    (((a (5*k+4)/5 : ℕ) : ZMod 5) = ((pentagonalSeries (ZMod 5))^19).coeff k) := by
  obtain ⟨H,hN,hP⟩ := normalized_section
  have h := coeff_section hP (5*k+4)
  rw [if_pos (by omega)] at h
  have hd : (5:ℤ) ∣ a (5*k+4) := ⟨_,h⟩
  have hd' : 5 ∣ a (5*k+4) := by exact_mod_cast hd
  refine ⟨hd',?_⟩
  have hi : ((a (5*k+4)/5 : ℕ) : ℤ) = H.coeff (5*k+4) := by
    obtain ⟨v,hv⟩ := hd'
    rw [hv] at h ⊢
    push_cast at h
    simp
    omega
  have hh := congrArg (coeff (5*k+4)) (normalized_mod hN)
  rw [coeff_X_pow_mul,pow_five,coeff_expand_mul,red_E] at hh
  change (H.coeff (5*k+4):ZMod 5) = _ at hh
  simpa only [←hi,Int.cast_natCast] using hh

end
end RamanujanFive
end OMA.R_oeis_a000041_R1

theorem OMA.solution : OMA.R_oeis_a000041_R1_H1_R2.H1 :=
  OMA.R_oeis_a000041_R1.RamanujanFive.quotient_filter
