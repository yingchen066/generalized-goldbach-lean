import GeneralizedGoldbach.MillionCertData
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-!
# Million-Scale Pure-Kernel Certified Strong Binary Goldbach & Lemoine–Levy Theorems
(`GeneralizedGoldbach.MillionKernel`)

Proves the soundness of the Greedy Prime Set-Cover + Balanced GMP Bitmask Convolution engine
(`GeneralizedGoldbach.MillionCertData`) and establishes — **100% inside Lean 4's trusted kernel**
(`decide` only, **ZERO** `native_decide` / `Lean.ofReduceBool`, **ZERO** `sorry`) — both:

1. **`strong_goldbach_up_to_1000000`** (and `strong_goldbach_up_to_1048574`):
   Every even integer `4 ≤ N ≤ 1,000,000` (`500,000` scale; in fact up to `2²⁰ - 2 = 1,048,574`)
   is the sum of two prime numbers `p + q = N`.
2. **`lemoine_levy_up_to_1000000`** (and `lemoine_levy_up_to_1048575`):
   Every odd integer `7 ≤ N ≤ 1,000,000` (in fact up to `2²⁰ - 1 = 1,048,575`) is the sum of
   a prime and twice a prime `p + 2 * q = N` (Lemoine 1894 / Levy 1963).
-/

namespace GeneralizedGoldbach.Million

/-! ### 1. Bitmask & Binary-Exponentiation Soundness Lemmas -/

theorem pow2Iter_eq (k : ℕ) : pow2Iter k = 2 ^ (2 ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold pow2Iter
    dsimp only
    rw [ih, ← pow_add]
    congr 1
    rw [pow_succ, mul_two]

theorem onesPow2_testBit (k : ℕ) : ∀ m : ℕ, m < 2 ^ k → (onesPow2 k).testBit m = true := by
  induction k with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    decide
  | succ k ih =>
    intro m hm
    unfold onesPow2
    dsimp only
    rw [pow2Iter_eq, Nat.testBit_or]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hlo : m < 2 ^ k
    · rw [ih m hlo, Bool.true_or]
    · rw [Nat.testBit_mul_two_pow]
      have hge : 2 ^ k ≤ m := by omega
      have hsub : m - 2 ^ k < 2 ^ k := by omega
      rw [decide_eq_true hge, ih (m - 2 ^ k) hsub, Bool.true_and, Bool.or_true]

theorem pow2Fast_eq : ∀ (f n : ℕ), n < 2 ^ f → pow2Fast f n = 2 ^ n
  | 0, n, hn => by
    have hn0 : n = 0 := by omega
    subst hn0
    rfl
  | f + 1, 0, _ => rfl
  | f + 1, n + 1, hn => by
    unfold pow2Fast
    have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
    have hdiv : (n + 1) / 2 < 2 ^ f := by omega
    have ih := pow2Fast_eq f ((n + 1) / 2) hdiv
    change (match Nat.beq ((n + 1) % 2) 1 with
      | true => pow2Fast f ((n + 1) / 2) * pow2Fast f ((n + 1) / 2) * 2
      | false => pow2Fast f ((n + 1) / 2) * pow2Fast f ((n + 1) / 2)) = 2 ^ (n + 1)
    rw [ih, ← pow_add, ← two_mul]
    cases hodd : Nat.beq ((n + 1) % 2) 1
    · have hev : (n + 1) % 2 = 0 := by
        by_contra hne
        have h1 : (n + 1) % 2 = 1 := by omega
        have hb : Nat.beq ((n + 1) % 2) 1 = true := Nat.beq_eq.mpr h1
        rw [hb] at hodd
        contradiction
      have heq : 2 * ((n + 1) / 2) = n + 1 := by omega
      rw [heq]
    · have h1 : (n + 1) % 2 = 1 := Nat.beq_eq ▸ hodd
      rw [← pow_succ]
      have heq : 2 * ((n + 1) / 2) + 1 = n + 1 := by omega
      rw [heq]

theorem bitAt20_testBit_eq {s j : ℕ} (h : (bitAt20 s).testBit j = true) : s = j := by
  unfold bitAt20 at h
  cases hlt : Nat.blt s 1048576 <;> rw [hlt] at h
  · simp at h
  · have hs : s < 2 ^ 20 := by
      have hs' : s < 1048576 := Nat.blt_eq ▸ hlt
      omega
    change (pow2Fast 20 s).testBit j = true at h
    rw [pow2Fast_eq 20 s hs, Nat.testBit_two_pow] at h
    exact of_decide_eq_true h

theorem mul_bitAt20_testBit {x s j : ℕ} (h : (x * bitAt20 s).testBit j = true) :
    s ≤ j ∧ x.testBit (j - s) = true := by
  unfold bitAt20 at h
  cases hlt : Nat.blt s 1048576 <;> rw [hlt] at h
  · simp at h
  · have hs : s < 2 ^ 20 := by
      have hs' : s < 1048576 := Nat.blt_eq ▸ hlt
      omega
    change (x * pow2Fast 20 s).testBit j = true at h
    rw [pow2Fast_eq 20 s hs, Nat.testBit_mul_two_pow, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h

theorem seven_testBit_of_three_le {m : ℕ} (hm : 3 ≤ m) : (7 : ℕ).testBit m = false := by
  have h7 : (7 : ℕ) = 2 ^ 0 ||| 2 ^ 1 ||| 2 ^ 2 := by decide
  rw [h7, Nat.testBit_or, Nat.testBit_or,
    Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow]
  simp [show 0 ≠ m by omega, show 1 ≠ m by omega, show 2 ≠ m by omega]

/-! ### 2. Soundness of 6-Wheel Primality Test (`isPrime6`) -/

theorem noFactor6_sound {n d fuel : ℕ}
    (hd5 : 5 ≤ d) (hd_mod : d % 6 = 5)
    (hn2 : n % 2 ≠ 0) (hn3 : n % 3 ≠ 0)
    (h_below : ∀ k : ℕ, 2 ≤ k → k < d → ¬ (k ∣ n))
    (hok : noFactor6 n d fuel = true) :
    ∀ k : ℕ, 2 ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    unfold noFactor6 at hok
    cases hlt : Nat.blt n (d * d) <;> rw [hlt] at hok
    · contradiction
    · have hlt' : n < d * d := Nat.blt_eq ▸ hlt
      intro k hk2 hksq
      have hkd : k < d := by
        by_contra hge
        have hle : d ≤ k := by omega
        have hmul : d * d ≤ k * k := Nat.mul_le_mul hle hle
        omega
      exact h_below k hk2 hkd
  | succ f ih =>
    unfold noFactor6 at hok
    cases hlt : Nat.blt n (d * d) <;> rw [hlt] at hok
    · change (match Nat.beq (n % d) 0 with
        | true => false
        | false =>
          match Nat.beq (n % (d + 2)) 0 with
          | true => false
          | false => noFactor6 n (d + 6) f) = true at hok
      cases hm1 : Nat.beq (n % d) 0 <;> rw [hm1] at hok
      · change (match Nat.beq (n % (d + 2)) 0 with
          | true => false
          | false => noFactor6 n (d + 6) f) = true at hok
        cases hm2 : Nat.beq (n % (d + 2)) 0 <;> rw [hm2] at hok
        · have hnd1 : n % d ≠ 0 := by
            intro hz; rw [Nat.beq_eq.mpr hz] at hm1; contradiction
          have hnd2 : n % (d + 2) ≠ 0 := by
            intro hz; rw [Nat.beq_eq.mpr hz] at hm2; contradiction
          change noFactor6 n (d + 6) f = true at hok
          refine ih (d := d + 6) (by omega) (by omega) ?_ hok
          intro k hk2 hkd6
          by_cases hkd : k < d
          · exact h_below k hk2 hkd
          · by_cases hk0 : k = d
            · subst hk0; exact fun hdvd => hnd1 (Nat.mod_eq_zero_of_dvd hdvd)
            · by_cases hk2' : k = d + 2
              · subst hk2'; exact fun hdvd => hnd2 (Nat.mod_eq_zero_of_dvd hdvd)
              · by_cases hk4 : k = d + 4
                · subst hk4
                  intro hdvd
                  have h3k : 3 ∣ d + 4 := ⟨(d + 4) / 3, by omega⟩
                  exact hn3 (Nat.mod_eq_zero_of_dvd (dvd_trans h3k hdvd))
                · -- Remaining cases k ∈ {d + 1, d + 3, d + 5} are all even
                  intro hdvd
                  have h2k : 2 ∣ k := ⟨k / 2, by omega⟩
                  exact hn2 (Nat.mod_eq_zero_of_dvd (dvd_trans h2k hdvd))
        · contradiction
      · contradiction
    · have hlt' : n < d * d := Nat.blt_eq ▸ hlt
      intro k hk2 hksq
      have hkd : k < d := by
        by_contra hge
        have hle : d ≤ k := by omega
        have hmul : d * d ≤ k * k := Nat.mul_le_mul hle hle
        omega
      exact h_below k hk2 hkd

theorem isPrime6_sound {n fuel : ℕ} (hok : isPrime6 n fuel = true) : n.Prime := by
  unfold isPrime6 at hok
  cases hlt2 : Nat.blt n 2 <;> rw [hlt2] at hok
  · have hn2 : 2 ≤ n := by
      by_contra h; rw [Nat.blt_eq.mpr (by omega)] at hlt2; contradiction
    change (match Nat.beq n 2 with
      | true => true
      | false =>
        match Nat.beq n 3 with
        | true => true
        | false =>
          match Nat.beq (n % 2) 0 with
          | true => false
          | false =>
            match Nat.beq (n % 3) 0 with
            | true => false
            | false => noFactor6 n 5 fuel) = true at hok
    cases heq2 : Nat.beq n 2 <;> rw [heq2] at hok
    · change (match Nat.beq n 3 with
        | true => true
        | false =>
          match Nat.beq (n % 2) 0 with
          | true => false
          | false =>
            match Nat.beq (n % 3) 0 with
            | true => false
            | false => noFactor6 n 5 fuel) = true at hok
      cases heq3 : Nat.beq n 3 <;> rw [heq3] at hok
      · change (match Nat.beq (n % 2) 0 with
          | true => false
          | false =>
            match Nat.beq (n % 3) 0 with
            | true => false
            | false => noFactor6 n 5 fuel) = true at hok
        cases hm2 : Nat.beq (n % 2) 0 <;> rw [hm2] at hok
        · change (match Nat.beq (n % 3) 0 with
            | true => false
            | false => noFactor6 n 5 fuel) = true at hok
          cases hm3 : Nat.beq (n % 3) 0 <;> rw [hm3] at hok
          · have hnd2 : n % 2 ≠ 0 := by
              intro hz; rw [Nat.beq_eq.mpr hz] at hm2; contradiction
            have hnd3 : n % 3 ≠ 0 := by
              intro hz; rw [Nat.beq_eq.mpr hz] at hm3; contradiction
            change noFactor6 n 5 fuel = true at hok
            have h_below5 : ∀ k : ℕ, 2 ≤ k → k < 5 → ¬ (k ∣ n) := by
              intro k hk2 hk5 hdvd
              by_cases hk3 : k = 3
              · subst hk3; exact hnd3 (Nat.mod_eq_zero_of_dvd hdvd)
              · have h2k : 2 ∣ k := ⟨k / 2, by omega⟩
                exact hnd2 (Nat.mod_eq_zero_of_dvd (dvd_trans h2k hdvd))
            have h_nofac := noFactor6_sound (by omega) (by omega) hnd2 hnd3 h_below5 hok
            by_contra hnp
            have hmpr : n.minFac.Prime := Nat.minFac_prime (by omega)
            have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
            have hmul : n.minFac * n.minFac ≤ n := by simpa [sq] using hmsq
            exact h_nofac n.minFac hmpr.two_le hmul (Nat.minFac_dvd n)
          · contradiction
        · contradiction
      · have hn_eq_3 : n = 3 := Nat.beq_eq ▸ heq3
        subst hn_eq_3
        exact Nat.prime_three
    · have hn_eq_2 : n = 2 := Nat.beq_eq ▸ heq2
      subst hn_eq_2
      exact Nat.prime_two
  · contradiction

/-! ### 3. Soundness of `evalIdxTree`, `evalConvGB`, and `evalConvLemoine` -/

theorem evalIdxTree_sound (pf : ℕ) :
    ∀ (t : IdxTree) (base k : ℕ),
      (evalIdxTree pf base t).testBit k = true → (2 * (base + k) + 1).Prime
  | .lf a, base, k, h => by
    unfold evalIdxTree at h
    cases hp : isPrime6 (2 * (base + a) + 1) pf <;> rw [hp] at h
    · simp at h
    · change (bitAt20 a).testBit k = true at h
      have hak : a = k := bitAt20_testBit_eq h
      subst hak
      exact isPrime6_sound hp
  | .nd shift lo hi, base, k, h => by
    unfold evalIdxTree at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hlo | hhi
    · exact evalIdxTree_sound pf lo base k hlo
    · obtain ⟨hle, hbit⟩ := mul_bitAt20_testBit hhi
      have hpr := evalIdxTree_sound pf hi (base + shift) (k - shift) hbit
      have heq : base + shift + (k - shift) = base + k := by omega
      rwa [heq] at hpr

theorem evalConvGB_sound {anchorMask pf : ℕ}
    (hAnchor : ∀ a : ℕ, anchorMask.testBit a = true → (2 * a + 1).Prime) :
    ∀ (st : ShiftTree) (m : ℕ),
      (evalConvGB anchorMask pf st).testBit m = true →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m
  | .lf s, m, h => by
    unfold evalConvGB at h
    cases hp : isPrime6 (2 * s + 1) pf <;> rw [hp] at h
    · simp at h
    · change (anchorMask * bitAt20 (s + 1)).testBit m = true at h
      obtain ⟨hle, hbit⟩ := mul_bitAt20_testBit h
      exact ⟨2 * s + 1, 2 * (m - (s + 1)) + 1, isPrime6_sound hp, hAnchor _ hbit, by omega⟩
  | .nd lo hi, m, h => by
    unfold evalConvGB at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hlo | hhi
    · exact evalConvGB_sound hAnchor lo m hlo
    · exact evalConvGB_sound hAnchor hi m hhi

theorem evalConvLemoine_sound {anchorMask pf : ℕ}
    (hAnchor : ∀ a : ℕ, anchorMask.testBit a = true → (2 * a + 1).Prime) :
    ∀ (st : ShiftTree) (m : ℕ),
      (evalConvLemoine anchorMask pf st).testBit m = true →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 2 * q = 2 * m + 1
  | .lf q, m, h => by
    unfold evalConvLemoine at h
    cases hq : isPrime6 q pf <;> rw [hq] at h
    · simp at h
    · change (anchorMask * bitAt20 q).testBit m = true at h
      obtain ⟨hle, hbit⟩ := mul_bitAt20_testBit h
      exact ⟨2 * (m - q) + 1, q, hAnchor _ hbit, isPrime6_sound hq, by omega⟩
  | .nd lo hi, m, h => by
    unfold evalConvLemoine at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hlo | hhi
    · exact evalConvLemoine_sound hAnchor lo m hlo
    · exact evalConvLemoine_sound hAnchor hi m hhi

/-! ### 4. Main Million-Scale Pure-Kernel Theorems -/

private theorem mask_cover_extract {sumMask : ℕ}
    (hok : Nat.beq ((sumMask ||| 7) &&& onesPow2 19) (onesPow2 19) = true)
    {m : ℕ} (hm3 : 3 ≤ m) (hmhi : m < 524288) :
    sumMask.testBit m = true := by
  have heq : (sumMask ||| 7) &&& onesPow2 19 = onesPow2 19 := Nat.beq_eq ▸ hok
  have hbit := congrArg (fun x : ℕ => x.testBit m) heq
  have hm_pow : m < 2 ^ 19 := by omega
  have hones := onesPow2_testBit 19 m hm_pow
  rw [Nat.testBit_and, Nat.testBit_or, hones, seven_testBit_of_three_le hm3,
    Bool.or_false, Bool.and_true] at hbit
  exact hbit

/-- **Pure-Kernel Certified Strong Binary Goldbach (`1+1`) up to `N = 1,048,574` (`2²⁰ - 2`)**. -/
theorem strong_goldbach_up_to_1048574 :
    ∀ N : ℕ, Even N → 4 ≤ N → N ≤ 1048574 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  intro N hEven hlo hhi
  by_cases h4 : N = 4
  · subst h4
    exact ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl⟩
  · rcases hEven with ⟨m, rfl⟩
    have h2m : m + m = 2 * m := by omega
    rw [h2m]
    have hm3 : 3 ≤ m := by omega
    have hmhi : m < 524288 := by omega
    have hboth := million_cert_ok
    unfold checkBothMillion at hboth
    dsimp only at hboth
    rw [Bool.and_eq_true] at hboth
    have hAnchor : ∀ a : ℕ, (evalIdxTree 175 0 anchorTreeData).testBit a = true →
        (2 * a + 1).Prime := by
      intro a ha
      simpa using evalIdxTree_sound 175 anchorTreeData 0 a ha
    have hsumBit := mask_cover_extract hboth.1 hm3 hmhi
    exact evalConvGB_sound hAnchor smallGBTreeData m hsumBit

/-- **Pure-Kernel Certified Strong Binary Goldbach (`1+1`) up to `N = 1,000,000`**:
Every even integer `4 ≤ N ≤ 1,000,000` (`499,999` consecutive even integers) is the sum of
two prime numbers, verified purely inside Lean 4's trusted kernel (`decide` only, zero
`native_decide` / `Lean.ofReduceBool`). -/
theorem strong_goldbach_up_to_1000000 :
    ∀ N : ℕ, Even N → 4 ≤ N → N ≤ 1000000 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N :=
  fun N hEven hlo hhi => strong_goldbach_up_to_1048574 N hEven hlo (by omega)

/-- **Pure-Kernel Certified Lemoine–Levy Conjecture (`p + 2q = N`) up to `N = 1,048,575` (`2²⁰ - 1`)**. -/
theorem lemoine_levy_up_to_1048575 :
    ∀ N : ℕ, Odd N → 7 ≤ N → N ≤ 1048575 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 2 * q = N := by
  intro N hOdd hlo hhi
  rcases hOdd with ⟨m, rfl⟩
  have hm3 : 3 ≤ m := by omega
  have hmhi : m < 524288 := by omega
  have hboth := million_cert_ok
  unfold checkBothMillion at hboth
  dsimp only at hboth
  rw [Bool.and_eq_true] at hboth
  have hAnchor : ∀ a : ℕ, (evalIdxTree 175 0 anchorTreeData).testBit a = true →
      (2 * a + 1).Prime := by
    intro a ha
    simpa using evalIdxTree_sound 175 anchorTreeData 0 a ha
  have hsumBit := mask_cover_extract hboth.2 hm3 hmhi
  exact evalConvLemoine_sound hAnchor smallLemTreeData m hsumBit

/-- **Pure-Kernel Certified Lemoine–Levy Conjecture (`p + 2q = N`) up to `N = 1,000,000`**:
Every odd integer `7 ≤ N ≤ 1,000,000` (`499,997` consecutive odd integers) is the sum of a
prime and twice a prime, verified purely inside Lean 4's trusted kernel (`decide` only, zero
`native_decide` / `Lean.ofReduceBool`). -/
theorem lemoine_levy_up_to_1000000 :
    ∀ N : ℕ, Odd N → 7 ≤ N → N ≤ 1000000 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 2 * q = N :=
  fun N hOdd hlo hhi => lemoine_levy_up_to_1048575 N hOdd hlo (by omega)

end GeneralizedGoldbach.Million
