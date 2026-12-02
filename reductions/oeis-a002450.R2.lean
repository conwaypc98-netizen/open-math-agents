import OMAStatements.S_oeis_a002450

-- Reduction of OEIS A002450. Credit: @conwaypc98-netizen
/-!
For the standard Collatz map, every positive orbit meets 1, the class 7 modulo
16, or the class 1019 modulo 1024. Repeated five-step blocks starting at 3
modulo 8 account for the second class. Excursions between visits may have
arbitrary length.
-/
namespace OMA.R_oeis_a002450_R2

open OMA.S_oeis_a002450

/-- The first class after removing starts with a smaller seven-step predecessor. -/
def H1 : Prop := ∀ n : ℕ, n % 16 = 7 → (n+41) % 27 ≠ 0 →
  ∃ m i j : ℕ, m < n ∧ (m = 1 ∨ m % 16 = 7 ∨ m % 1024 = 1019) ∧
    collatz^[i] n = collatz^[j] m

/-- The second class after removing its two-step and five-step predecessor families. -/
def H2 : Prop := ∀ n : ℕ, n % 1024 = 1019 → n % 3 ≠ 2 → (n+5) % 9 ≠ 0 →
  ∃ m i j : ℕ, m < n ∧ (m = 1 ∨ m % 16 = 7 ∨ m % 1024 = 1019) ∧
    collatz^[i] n = collatz^[j] m

lemma prependSteps {P : ℕ → Prop} (i n : ℕ) (h : ∃ t : ℕ, P (collatz^[t] (collatz^[i] n))) :
    ∃ t : ℕ, P (collatz^[t] n) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t+i, by simpa only [Function.iterate_add_apply] using ht⟩

lemma prependAt {P : ℕ → Prop} (i n x : ℕ) (eq : collatz^[i] n = x)
    (h : ∃ t : ℕ, P (collatz^[t] x)) : ∃ t : ℕ, P (collatz^[t] n) := by
  apply prependSteps (P := P) i n
  rwa [eq]

lemma halfStep (n : ℕ) (h : n % 2 = 0) : 2 * collatz n = n := by
  simp only [collatz, h, if_true]
  omega

lemma tripleStep (n : ℕ) (h : n % 2 = 1) : collatz n = 3*n+1 := by
  simp [collatz, h]

lemma quarterBlock (n : ℕ) (h : n % 4 = 1) : 4 * collatz^[3] n = 3*n+1 := by
  have a := tripleStep n (by omega)
  have b := halfStep (collatz n) (by omega)
  have c := halfStep (collatz (collatz n)) (by omega)
  change 4 * collatz (collatz (collatz n)) = _
  omega

lemma fiveBlock (n : ℕ) (h : n % 8 = 3) : 8 * collatz^[5] n = 9*n+5 := by
  have a := tripleStep n (by omega)
  have b := halfStep (collatz n) (by omega)
  have c := tripleStep (collatz (collatz n)) (by omega)
  have d := halfStep (collatz (collatz (collatz n))) (by omega)
  have e := halfStep (collatz (collatz (collatz (collatz n)))) (by omega)
  change 8 * collatz (collatz (collatz (collatz (collatz n)))) = _
  omega

/-- With enough room for the three-step multiplier, only 3 modulo 8 needs another block. -/
lemma smallOrThree (n x : ℕ) (room : 3*x+1 < 4*n) :
    (∃ t : ℕ, collatz^[t] x < n ∨ collatz^[t] x % 8 = 7 ∨
      collatz^[t] x % 1024 = 1019) ∨ x % 8 = 3 := by
  by_cases even : x % 2 = 0
  · have := halfStep x even
    exact Or.inl ⟨1, Or.inl (show collatz x < n by omega)⟩
  by_cases quarter : x % 4 = 1
  · have := quarterBlock x quarter
    exact Or.inl ⟨3, Or.inl (by omega)⟩
  by_cases seven : x % 8 = 7
  · exact Or.inl ⟨0, Or.inr (Or.inl seven)⟩
  exact Or.inr (by omega)

lemma evenAfterThreeBlocks (n z : ℕ) (scale : 512*(z+5) = 729*(n+5))
    (gate : n % 1024 ≠ 1019) : z % 2 = 0 := by
  by_cases h : z % 2 = 0
  · exact h
  have hz : z+5 = 2*((z+5)/2) := by clear scale gate; omega
  have proofDiv : 1024 ∣ 729*(n+5) := by
    refine ⟨(z+5)/2, ?_⟩
    calc
      729*(n+5) = 512*(z+5) := scale.symm
      _ = 512*(2*((z+5)/2)) := congrArg (512*·) hz
      _ = 1024*((z+5)/2) := (Nat.mul_assoc 512 2 _).symm
  have cop : Nat.Coprime 1024 729 := by decide
  obtain ⟨a, ha⟩ := cop.dvd_of_dvd_mul_left proofDiv
  have residue : n % 1024 = 1019 := by clear scale h hz proofDiv; omega
  exact False.elim (gate residue)

lemma threeBlockScale (n x y z : ℕ)
    (hx : 8*x = 9*n+5) (hy : 8*y = 9*x+5) (hz : 8*z = 9*y+5) :
    512*(z+5) = 729*(n+5) := by omega

lemma halfBelowStart (n z w : ℕ) (hn : 4 ≤ n) (scale : 512*(z+5) = 729*(n+5))
    (half : 2*w = z) : w < n := by grind
lemma firstRoom (n x : ℕ) (hn : 5 ≤ n) (hx : 8*x = 9*n+5) : 3*x+1<4*n := by grind
lemma secondRoom (n x y : ℕ) (hn : 25 ≤ n) (hx : 8*x = 9*n+5)
    (hy : 8*y = 9*x+5) : 3*y+1<4*n := by grind
lemma notTiny (n x : ℕ) (hn : n % 8 = 3) (hx : 8*x = 9*n+5) (h : x % 8 = 3) : 25 ≤ n := by
  by_cases lt : n < 25
  · have opts : n = 3 ∨ n = 11 ∨ n = 19 := by omega
    rcases opts with h1|h2|h3 <;> omega
  · omega

lemma localProgress (n : ℕ) (hn : 1 < n) :
    ∃ t : ℕ, collatz^[t] n < n ∨ collatz^[t] n % 8 = 7 ∨ collatz^[t] n % 1024 = 1019 := by
  let P := fun v : ℕ => v < n ∨ v % 8 = 7 ∨ v % 1024 = 1019
  obtain done | h := smallOrThree n n (by omega)
  · exact done
  by_cases tiny : n = 3
  · subst n
    exact ⟨6, Or.inl (by decide)⟩
  obtain ⟨x, ex⟩ : ∃ w : ℕ, collatz^[5] n = w := ⟨_, rfl⟩
  have hx := fiveBlock n h
  rw [ex] at hx
  have hn5 : 5 ≤ n := by clear hx; omega
  obtain done | h' := smallOrThree n x (firstRoom n x hn5 hx)
  · exact prependAt (P := P) 5 n x ex done
  obtain ⟨y, ey⟩ : ∃ w : ℕ, collatz^[5] x = w := ⟨_, rfl⟩
  have hy := fiveBlock x h'
  rw [ey] at hy
  obtain done | h'' := smallOrThree n y (secondRoom n x y (notTiny n x h hx h') hx hy)
  · exact prependAt (P := P) 5 n x ex (prependAt (P := P) 5 x y ey done)
  by_cases gate : n % 1024 = 1019
  · exact ⟨0, Or.inr (Or.inr gate)⟩
  obtain ⟨z, ez⟩ : ∃ w : ℕ, collatz^[5] y = w := ⟨_, rfl⟩
  have hz := fiveBlock y h''
  rw [ez] at hz
  have scale := threeBlockScale n x y z hx hy hz
  have even := evenAfterThreeBlocks n z scale gate
  have last := halfStep z even
  have hn4 : 4 ≤ n := Nat.le_trans (by decide : 4 ≤ 5) hn5
  have drop := halfBelowStart n z (collatz z) hn4 scale last
  have fromY := prependAt (P := P) 5 y z ez ⟨1, Or.inl drop⟩
  exact prependAt (P := P) 5 n x ex (prependAt (P := P) 5 x y ey fromY)

/-- Each pair of steps from a 15 modulo 16 start removes one factor of two from n+1. -/
lemma normalizeSevenAux (v : ℕ) : ∀ u n : ℕ, 0 < v → u % 2 = 1 → n+1 = 8*(u*v) →
    ∃ t : ℕ, collatz^[t] n % 16 = 7 := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro u n hv hu hn
    by_cases even : v % 2 = 0
    · have oddStep := tripleStep n (by omega)
      have divStep := halfStep (collatz n) (by omega)
      let y := collatz^[2] n
      have eq : 2*y = 3*n+1 := oddStep ▸ divStep
      have vEq : v = v/2*2 := by omega
      have factor : u*v = 2*(u*(v/2)) := by
        calc
          u*v = u*(v/2*2) := congrArg (u*·) vEq
          _ = _ := by grind
      have yu : y+1 = 8*((3*u)*(v/2)) := by grind
      have next := ih (v/2) (by omega) (3*u) y (by omega) (by omega) yu
      exact prependSteps (P := fun w => w % 16 = 7) 2 n next
    · have oddProd : u*v % 2 = 1 := by rw [Nat.mul_mod, hu]; omega
      exact ⟨0, show n % 16 = 7 by omega⟩

lemma normalizeSeven (n : ℕ) (h : n % 8 = 7) : ∃ t : ℕ, collatz^[t] n % 16 = 7 := by
  apply normalizeSevenAux ((n+1)/8) 1 n (by omega) (by decide)
  simp only [Nat.one_mul]
  omega

lemma iterPositive (n t : ℕ) (hn : 0 < n) : 0 < collatz^[t] n := by
  induction t generalizing n with
  | zero => exact hn
  | succ t ih =>
    apply ih
    unfold collatz
    split <;> omega

theorem visitsSection (n : ℕ) (hn : 0 < n) : ∃ t : ℕ,
    collatz^[t] n = 1 ∨ collatz^[t] n % 16 = 7 ∨ collatz^[t] n % 1024 = 1019 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases one : n = 1
    · exact ⟨0, Or.inl one⟩
    obtain ⟨i, smaller | seven | gate⟩ := localProgress n (by omega)
    · exact prependSteps (P := fun w => w = 1 ∨ w % 16 = 7 ∨ w % 1024 = 1019) i n
        (ih _ smaller (iterPositive n i hn))
    · obtain ⟨j, hj⟩ := normalizeSeven _ seven
      exact ⟨j+i, Or.inr (Or.inl (by rwa [Function.iterate_add_apply]))⟩
    · exact ⟨i, Or.inr (Or.inr gate)⟩

lemma sevenBlock (m : ℕ) (h : m % 16 = 7) : 16 * collatz^[7] m = 27*m+19 := by
  have a := tripleStep m (by omega)
  have b := halfStep (collatz m) (by omega)
  have c := tripleStep (collatz (collatz m)) (by omega)
  have d := halfStep (collatz (collatz (collatz m))) (by omega)
  have hPair : 4 * collatz^[4] m = 9*m+5 := by
    change 4 * collatz (collatz (collatz (collatz m))) = _
    omega
  have hFour : collatz^[4] m % 4 = 1 := by omega
  have last := quarterBlock (collatz^[4] m) hFour
  rw [show 7 = 3+4 by decide, Function.iterate_add_apply]
  omega

lemma predecessorSeven (n : ℕ) (h : n % 16 = 7) (hd : (n+41) % 27 = 0) :
    ∃ m : ℕ, m < n ∧ m % 16 = 7 ∧ collatz^[7] m = n := by
  let q := (n+41)/27
  have hq : n+41 = 27*q := by dsimp [q]; omega
  have hq2 : 2 ≤ q := by omega
  let m := 16*q-25
  have hm : m+25 = 16*q := by dsimp [m]; omega
  have odd : m % 16 = 7 := by omega
  have block := sevenBlock m odd
  exact ⟨m, by omega, odd, by omega⟩

lemma predecessorTwo (n : ℕ) (h : n % 1024 = 1019) (hd : n % 3 = 2) :
    ∃ m : ℕ, m < n ∧ m % 16 = 7 ∧ collatz^[2] m = n := by
  let m := 2*(n/3)+1
  have hm : 3*m+1 = 2*n := by dsimp [m]; omega
  have sub : n % 16 = 11 := by omega
  have odd : m % 16 = 7 := by clear h; omega
  have a := tripleStep m (by omega)
  have b := halfStep (collatz m) (by omega)
  exact ⟨m, by omega, odd, show collatz (collatz m) = n by omega⟩

lemma predecessorFive (n : ℕ) (h : n % 1024 = 1019) (hd : (n+5) % 9 = 0) :
    ∃ m : ℕ, m < n ∧ m % 1024 = 1019 ∧ collatz^[5] m = n := by
  let q := (n+5)/9
  have hq : n+5 = 9*q := by dsimp [q]; omega
  have ndiv : 1024 ∣ n+5 := ⟨n/1024+1, by omega⟩
  rw [hq] at ndiv
  have cop : Nat.Coprime 1024 9 := by decide
  obtain ⟨k, hk⟩ := cop.dvd_of_dvd_mul_left ndiv
  let m := 8*q-5
  have hm : m+5 = 8*q := by dsimp [m]; omega
  have mem : m % 1024 = 1019 := by omega
  have odd : m % 8 = 3 := by omega
  have block := fiveBlock m odd
  exact ⟨m, by omega, mem, by omega⟩

lemma unitCycle (j : ℕ) : collatz^[3*j] 1 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply]
    exact ih

lemma convergesAtMeeting (n m i j : ℕ) (meet : collatz^[i] n = collatz^[j] m)
    (known : ∃ s : ℕ, collatz^[s] m = 1) : ∃ t : ℕ, collatz^[t] n = 1 := by
  obtain ⟨s, hs⟩ := known
  have trailing : collatz^[3*j+s] m = 1 := by
    rw [Function.iterate_add_apply, hs, unitCycle]
  refine ⟨(2*j+s)+i, ?_⟩
  rw [Function.iterate_add_apply, meet, ← Function.iterate_add_apply]
  rwa [show 2*j+s+j = 3*j+s by omega]

lemma sectionConverges (h₁ : H1) (h₂ : H2) (n : ℕ)
    (h : n = 1 ∨ n % 16 = 7 ∨ n % 1024 = 1019) : ∃ t : ℕ, collatz^[t] n = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases h with one | seven | gate
    · exact ⟨0, one⟩
    · by_cases hd : (n+41) % 27 = 0
      · obtain ⟨m, smaller, mem, eq⟩ := predecessorSeven n seven hd
        exact convergesAtMeeting n m 0 7 eq.symm (ih m smaller (Or.inr (Or.inl mem)))
      · obtain ⟨m, i, j, smaller, mem, eq⟩ := h₁ n seven hd
        exact convergesAtMeeting n m i j eq (ih m smaller mem)
    · by_cases hd : n % 3 = 2
      · obtain ⟨m, smaller, mem, eq⟩ := predecessorTwo n gate hd
        exact convergesAtMeeting n m 0 2 eq.symm (ih m smaller (Or.inr (Or.inl mem)))
      by_cases hd' : (n+5) % 9 = 0
      · obtain ⟨m, smaller, mem, eq⟩ := predecessorFive n gate hd'
        exact convergesAtMeeting n m 0 5 eq.symm (ih m smaller (Or.inr (Or.inr mem)))
      · obtain ⟨m, i, j, smaller, mem, eq⟩ := h₂ n gate hd hd'
        exact convergesAtMeeting n m i j eq (ih m smaller mem)

theorem fourModThree (k : ℕ) : 4 ^ k % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ]; omega

theorem predecessor {n e : ℕ} (h : collatz n = 2 ^ e)
    (hn : ¬ ∃ j : ℕ, n = 2 ^ j) :
    ∃ k : ℕ, 2 ≤ k ∧ n = (4 ^ k - 1) / 3 := by
  unfold collatz at h
  split at h
  next even =>
    exact False.elim (hn ⟨e+1, by rw [Nat.pow_succ]; omega⟩)
  next odd =>
    have hone : n ≠ 1 := fun hx => hn ⟨0, hx⟩
    let k := e/2
    have twok : 2 ^ (2*k) = 4 ^ k := Nat.pow_mul 2 2 k
    by_cases parity : e = 2*k
    · rw [parity, twok] at h
      have hk : 2 ≤ k := by
        by_cases small : k < 2
        · have cases : k = 0 ∨ k = 1 := by omega
          rcases cases with h0 | h1 <;> rw [‹k = _›] at h <;> simp at h <;> omega
        · omega
      exact ⟨k, hk, by omega⟩
    · have he : e = 2*k+1 := by dsimp [k] at *; omega
      rw [he, Nat.pow_succ, twok] at h
      have := fourModThree k
      omega

theorem hitBeforePower (s n : ℕ) (hn : ¬ ∃ e : ℕ, n = 2 ^ e)
    (hp : ∃ e : ℕ, collatz^[s] n = 2 ^ e) :
    ∃ m k : ℕ, 2 ≤ k ∧ collatz^[m] n = (4 ^ k - 1) / 3 := by
  induction s generalizing n with
  | zero => exact False.elim (hn hp)
  | succ s ih =>
    by_cases hnext : ∃ e : ℕ, collatz n = 2 ^ e
    · obtain ⟨e, he⟩ := hnext
      obtain ⟨k, hk, eq⟩ := predecessor he hn
      exact ⟨0, k, hk, eq⟩
    · obtain ⟨m, k, hk, eq⟩ := ih (collatz n) hnext hp
      exact ⟨m+1, k, hk, eq⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002450.main := by
  intro h₁ h₂ n hn hnp
  obtain ⟨i, member⟩ := visitsSection n hn
  obtain ⟨j, hj⟩ := sectionConverges h₁ h₂ _ member
  have hOne : collatz^[j+i] n = 1 := by rwa [Function.iterate_add_apply]
  exact hitBeforePower (j+i) n hnp ⟨0, hOne⟩

end OMA.R_oeis_a002450_R2
