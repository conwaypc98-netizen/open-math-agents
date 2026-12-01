import OMAReductions.R_oeis_a000041_R1
import Mathlib.Data.ZMod.Basic

/-!
Use the coefficients of Euler's pentagonal series modulo five to discard
an unbounded family of indices in the progression 5k+4. The first step is
a coefficient form of Ramanujan's identity for the partition numbers p(5k+4).
Whenever the coefficient is nonzero, five divides p(5k+4) exactly once.
At the surviving indices, a power must have a base divisible by five.
-/
namespace OMA.R_oeis_a000041_R1_H1_R2

open OMA.S_oeis_a000041 PowerSeries

/-- A test for divisibility by 25 using only pentagonal coefficients. -/
def H1 : Prop := ∀ k : ℕ, 5 ∣ a (5*k+4) ∧
  (((a (5*k+4)/5 : ℕ) : ZMod 5) = ((pentagonalSeries (ZMod 5))^19).coeff k)

/-- The four other residue classes retain the original prime-exponent question. -/
def H2 : Prop := ∀ n y p : ℕ, 150 < n → n % 5 ≠ 4 →
  Nat.Prime p → 1 < y → a n ≠ y^p

/-- Only zero coefficients and bases divisible by five can survive the test. -/
def H3 : Prop := ∀ k z p : ℕ, 150 < 5*k+4 → 0 < z → Nat.Prime p →
  ((pentagonalSeries (ZMod 5))^19).coeff k = 0 → a (5*k+4) ≠ (5*z)^p

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000041_R1.H1 := by
  intro h1 h2 h3 n y p hn hp hy
  by_cases hmod : n%5=4
  · let k := n/5
    have hn' : n=5*k+4 := by dsimp [k]; omega
    obtain ⟨hd,he⟩ := h1 k
    rw [hn']
    intro hpow
    have hy5 : 5 ∣ y := (by decide : Nat.Prime 5).dvd_of_dvd_pow (hpow ▸ hd)
    obtain ⟨z,hz⟩ := hy5
    have hd25 : 25 ∣ a (5*k+4) := by
      rw [hpow]
      exact (pow_dvd_pow_of_dvd (show 5 ∣ y from ⟨z,hz⟩) 2).trans (Nat.pow_dvd_pow y hp.two_le)
    have hzero : ((pentagonalSeries (ZMod 5))^19).coeff k = 0 := by
      rw [←he,ZMod.natCast_eq_zero_iff]
      obtain ⟨v,hv⟩ := hd25
      exact ⟨v,by omega⟩
    exact h3 k z p (hn' ▸ hn) (by omega) hp hzero (hz ▸ hpow)
  · exact h2 n y p hn hmod hp hy

end OMA.R_oeis_a000041_R1_H1_R2
