import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# Pure-Kernel Certified Strong Binary Goldbach `1+1` up to `N = 100,000`
(`GeneralizedGoldbach.Bounded`)

Proves unconditionally — **purely inside Lean 4's trusted kernel** (`decide`, **ZERO**
`native_decide` / `Lean.ofReduceBool`, **ZERO** `sorry`, **ZERO** external primality axioms) —
that **every even integer `4 ≤ N ≤ 100,000` (`49,999` consecutive even integers)** is the sum
of two prime numbers (`p + q = N`):

* `strong_goldbach_up_to_100000`:
  `∀ N : ℕ, Even N → 4 ≤ N → N ≤ 100000 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N`

## Pure-`Bool` Shallow Kernel Architecture
1. Uses primitive `Bool` comparisons (`Nat.blt`, `Nat.beq`) instead of `Prop` `ite`/`Decidable`
   branches so WHNF avoids constructing intermediate proof terms during kernel evaluation.
2. `noFactorFromB` & `isPrimeB`: fuel-bounded odd trial division (`d = 3, 5, ...` up to `d² > n`)
   returning `false` if fuel ever runs out, so `isPrimeB n fuel = true` **unconditionally**
   implies `n.Prime` (`isPrimeB_sound`) via `Nat.minFac_sq_le_self`.
3. `checkEvenRangeB`: balanced binary divide-and-conquer over `[lo, hi]` (`depth ≤ 13`), split
   across 10 parallel top-level kernel certificates elaborated concurrently across CPU cores,
   each depending on **zero axioms** (`#print axioms` → `'...' does not depend on any axioms`).
-/

namespace GeneralizedGoldbach.Bounded

/-- Pure-`Bool` odd trial division checking `d, d + 2, ...` while `d * d ≤ n`. -/
def noFactorFromB (n d fuel : ℕ) : Bool :=
  match Nat.blt n (d * d) with
  | true => true
  | false =>
    match fuel with
    | 0 => false
    | f + 1 =>
      match Nat.beq (n % d) 0 with
      | true => false
      | false => noFactorFromB n (d + 2) f

/-- Pure-`Bool` fuel-bounded primality test. -/
def isPrimeB (n fuel : ℕ) : Bool :=
  match Nat.blt n 2 with
  | true => false
  | false =>
    match Nat.beq n 2 with
    | true => true
    | false =>
      match Nat.beq (n % 2) 0 with
      | true => false
      | false => noFactorFromB n 3 fuel

theorem noFactorFromB_sound {n d fuel : ℕ}
    (hd3 : 3 ≤ d) (hd_odd : d % 2 = 1) (hn_odd : n % 2 = 1)
    (h_below : ∀ k : ℕ, 2 ≤ k → k < d → ¬ (k ∣ n))
    (hok : noFactorFromB n d fuel = true) :
    ∀ k : ℕ, 2 ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    unfold noFactorFromB at hok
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
    unfold noFactorFromB at hok
    cases hlt : Nat.blt n (d * d) <;> rw [hlt] at hok
    · change (match Nat.beq (n % d) 0 with
        | true => false
        | false => noFactorFromB n (d + 2) f) = true at hok
      cases hmod : Nat.beq (n % d) 0 <;> rw [hmod] at hok
      · have hmod_ne : n % d ≠ 0 := by
          intro hz
          have hb : Nat.beq (n % d) 0 = true := Nat.beq_eq.mpr hz
          rw [hb] at hmod
          contradiction
        change noFactorFromB n (d + 2) f = true at hok
        refine ih (d := d + 2) (by omega) (by omega) ?_ hok
        intro k hk2 hkd2
        by_cases hkd : k < d
        · exact h_below k hk2 hkd
        · by_cases hkeq : k = d
          · subst hkeq
            intro hdvd
            exact hmod_ne (Nat.mod_eq_zero_of_dvd hdvd)
          · have hk_eq_d1 : k = d + 1 := by omega
            subst hk_eq_d1
            intro hdvd
            have h2dvd : 2 ∣ d + 1 := ⟨(d + 1) / 2, by omega⟩
            have h2n : 2 ∣ n := dvd_trans h2dvd hdvd
            have hm0 : n % 2 = 0 := Nat.mod_eq_zero_of_dvd h2n
            omega
      · contradiction
    · have hlt' : n < d * d := Nat.blt_eq ▸ hlt
      intro k hk2 hksq
      have hkd : k < d := by
        by_contra hge
        have hle : d ≤ k := by omega
        have hmul : d * d ≤ k * k := Nat.mul_le_mul hle hle
        omega
      exact h_below k hk2 hkd

/-- Soundness of `isPrimeB`: returning `true` unconditionally certifies `n.Prime`. -/
theorem isPrimeB_sound {n fuel : ℕ} (hok : isPrimeB n fuel = true) : n.Prime := by
  unfold isPrimeB at hok
  cases hlt2 : Nat.blt n 2 <;> rw [hlt2] at hok
  · have hn2 : 2 ≤ n := by
      by_contra h
      have hb : Nat.blt n 2 = true := Nat.blt_eq.mpr (by omega)
      rw [hb] at hlt2
      contradiction
    change (match Nat.beq n 2 with
      | true => true
      | false =>
        match Nat.beq (n % 2) 0 with
        | true => false
        | false => noFactorFromB n 3 fuel) = true at hok
    cases heq2 : Nat.beq n 2 <;> rw [heq2] at hok
    · change (match Nat.beq (n % 2) 0 with
        | true => false
        | false => noFactorFromB n 3 fuel) = true at hok
      cases heven : Nat.beq (n % 2) 0 <;> rw [heven] at hok
      · have hn_odd : n % 2 = 1 := by
          have hne0 : n % 2 ≠ 0 := by
            intro hz
            have hb : Nat.beq (n % 2) 0 = true := Nat.beq_eq.mpr hz
            rw [hb] at heven
            contradiction
          omega
        change noFactorFromB n 3 fuel = true at hok
        have h_below3 : ∀ k : ℕ, 2 ≤ k → k < 3 → ¬ (k ∣ n) := by
          intro k hk2 hk3 hdvd
          have hk : k = 2 := by omega
          subst hk
          have hm0 : n % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
          omega
        have h_nofac := noFactorFromB_sound (by omega) (by omega) hn_odd h_below3 hok
        by_contra hnp
        have hmpr : n.minFac.Prime := Nat.minFac_prime (by omega)
        have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
        have hmul : n.minFac * n.minFac ≤ n := by simpa [sq] using hmsq
        exact h_nofac n.minFac hmpr.two_le hmul (Nat.minFac_dvd n)
      · contradiction
    · have hn_eq_2 : n = 2 := Nat.beq_eq ▸ heq2
      subst hn_eq_2
      exact Nat.prime_two
  · contradiction

/-- Pure-`Bool` minimal-prime witness search for `p + (N - p) = N`. -/
def hasSplitB (N p sf pf : ℕ) : Bool :=
  match Nat.blt N (p + 2) with
  | true => false
  | false =>
    match sf with
    | 0 => false
    | sf' + 1 =>
      match isPrimeB p pf with
      | true =>
        match isPrimeB (N - p) pf with
        | true => true
        | false => hasSplitB N (match Nat.beq p 2 with | true => 3 | false => p + 2) sf' pf
      | false => hasSplitB N (match Nat.beq p 2 with | true => 3 | false => p + 2) sf' pf

theorem hasSplitB_sound {N p sf pf : ℕ}
    (hok : hasSplitB N p sf pf = true) :
    ∃ p' q' : ℕ, p'.Prime ∧ q'.Prime ∧ p' + q' = N := by
  induction sf generalizing p with
  | zero =>
    unfold hasSplitB at hok
    cases hlt : Nat.blt N (p + 2) <;> rw [hlt] at hok <;> contradiction
  | succ sf' ih =>
    unfold hasSplitB at hok
    cases hlt : Nat.blt N (p + 2) <;> rw [hlt] at hok
    · have hle : p + 2 ≤ N := by
        by_contra h
        have hb : Nat.blt N (p + 2) = true := Nat.blt_eq.mpr (by omega)
        rw [hb] at hlt
        contradiction
      let pNext := match Nat.beq p 2 with | true => 3 | false => p + 2
      change (match isPrimeB p pf with
        | true =>
          match isPrimeB (N - p) pf with
          | true => true
          | false => hasSplitB N pNext sf' pf
        | false => hasSplitB N pNext sf' pf) = true at hok
      cases hp : isPrimeB p pf <;> rw [hp] at hok
      · change hasSplitB N pNext sf' pf = true at hok
        exact ih hok
      · change (match isPrimeB (N - p) pf with
          | true => true
          | false => hasSplitB N pNext sf' pf) = true at hok
        cases hq : isPrimeB (N - p) pf <;> rw [hq] at hok
        · change hasSplitB N pNext sf' pf = true at hok
          exact ih hok
        · exact ⟨p, N - p, isPrimeB_sound hp, isPrimeB_sound hq, by omega⟩
    · contradiction

/-- Balanced binary divide-and-conquer range verifier over `[lo, hi]`. -/
def checkEvenRangeB (depth lo hi sf pf : ℕ) : Bool :=
  match Nat.blt hi lo with
  | true => true
  | false =>
    match depth with
    | 0 =>
      match Nat.beq lo hi with
      | true => hasSplitB (2 * lo) 2 sf pf
      | false => false
    | d + 1 =>
      match Nat.beq lo hi with
      | true => hasSplitB (2 * lo) 2 sf pf
      | false =>
        let mid := (lo + hi) / 2
        match checkEvenRangeB d lo mid sf pf with
        | true => checkEvenRangeB d (mid + 1) hi sf pf
        | false => false

theorem checkEvenRangeB_sound {depth lo hi sf pf : ℕ}
    (hok : checkEvenRangeB depth lo hi sf pf = true) :
    ∀ k : ℕ, lo ≤ k → k ≤ hi → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * k := by
  induction depth generalizing lo hi with
  | zero =>
    unfold checkEvenRangeB at hok
    cases hlt : Nat.blt hi lo <;> rw [hlt] at hok
    · change (match Nat.beq lo hi with
        | true => hasSplitB (2 * lo) 2 sf pf
        | false => false) = true at hok
      cases heq : Nat.beq lo hi <;> rw [heq] at hok
      · contradiction
      · have hlohi : lo = hi := Nat.beq_eq ▸ heq
        change hasSplitB (2 * lo) 2 sf pf = true at hok
        intro k hlo hhi
        have hk : k = lo := by omega
        subst hk
        exact hasSplitB_sound hok
    · have hhilo : hi < lo := Nat.blt_eq ▸ hlt
      intro k hlo hhi; omega
  | succ d ih =>
    unfold checkEvenRangeB at hok
    cases hlt : Nat.blt hi lo <;> rw [hlt] at hok
    · change (match Nat.beq lo hi with
        | true => hasSplitB (2 * lo) 2 sf pf
        | false =>
          let mid := (lo + hi) / 2
          match checkEvenRangeB d lo mid sf pf with
          | true => checkEvenRangeB d (mid + 1) hi sf pf
          | false => false) = true at hok
      cases heq : Nat.beq lo hi <;> rw [heq] at hok
      · change (match checkEvenRangeB d lo ((lo + hi) / 2) sf pf with
          | true => checkEvenRangeB d ((lo + hi) / 2 + 1) hi sf pf
          | false => false) = true at hok
        cases hleft : checkEvenRangeB d lo ((lo + hi) / 2) sf pf <;> rw [hleft] at hok
        · contradiction
        · change checkEvenRangeB d ((lo + hi) / 2 + 1) hi sf pf = true at hok
          intro k hlo hhi
          by_cases hkmid : k ≤ (lo + hi) / 2
          · exact ih hleft k hlo hkmid
          · exact ih hok k (by omega) hhi
      · have hlohi : lo = hi := Nat.beq_eq ▸ heq
        change hasSplitB (2 * lo) 2 sf pf = true at hok
        intro k hlo hhi
        have hk : k = lo := by omega
        subst hk
        exact hasSplitB_sound hok
    · have hhilo : hi < lo := Nat.blt_eq ▸ hlt
      intro k hlo hhi; omega

/-! ### 10 Parallel Pure-Kernel Certificates (`4 ≤ N ≤ 100,000`, Zero Axioms!) -/

set_option maxHeartbeats 0 in
private theorem goldbach_chunk_01 : checkEvenRangeB 13 2 5000 160 160 = true := by decide

set_option maxHeartbeats 0 in
private theorem goldbach_chunk_02 : checkEvenRangeB 13 5001 10000 160 160 = true := by decide

set_option maxHeartbeats 0 in
private theorem goldbach_chunk_03 : checkEvenRangeB 13 10001 15000 160 160 = true := by decide

set_option maxHeartbeats 0 in
private theorem goldbach_chunk_04 : checkEvenRangeB 13 15001 20000 160 160 = true := by decide

set_option maxHeartbeats 0 in
private theorem goldbach_chunk_05 : checkEvenRangeB 13 20001 25000 160 160 = true := by decide

set_option maxHeartbeats 0 in
private theorem goldbach_chunk_06 : checkEvenRangeB 13 25001 30000 160 160 = true := by decide

set_option maxHeartbeats 0 in
private theorem goldbach_chunk_07 : checkEvenRangeB 13 30001 35000 160 160 = true := by decide

set_option maxHeartbeats 0 in
private theorem goldbach_chunk_08 : checkEvenRangeB 13 35001 40000 160 160 = true := by decide

set_option maxHeartbeats 0 in
private theorem goldbach_chunk_09 : checkEvenRangeB 13 40001 45000 160 160 = true := by decide

set_option maxHeartbeats 0 in
private theorem goldbach_chunk_10 : checkEvenRangeB 13 45001 50000 160 160 = true := by decide

/-- **Pure-Kernel Certified Strong Binary Goldbach (`1+1`) up to `N = 100,000`**:
Every even integer `4 ≤ N ≤ 100,000` (`49,999` consecutive even numbers) is the sum of two
prime numbers, verified strictly inside Lean 4's trusted kernel (`decide` only, zero
`native_decide` / `Lean.ofReduceBool`). -/
theorem strong_goldbach_up_to_100000 :
    ∀ N : ℕ, Even N → 4 ≤ N → N ≤ 100000 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  intro N hEven hlo hhi
  rcases hEven with ⟨k, rfl⟩
  have h2k : k + k = 2 * k := by omega
  rw [h2k]
  have hklo : 2 ≤ k := by omega
  have hkhi : k ≤ 50000 := by omega
  by_cases h1 : k ≤ 5000
  · exact checkEvenRangeB_sound goldbach_chunk_01 k hklo h1
  by_cases h2 : k ≤ 10000
  · exact checkEvenRangeB_sound goldbach_chunk_02 k (by omega) h2
  by_cases h3 : k ≤ 15000
  · exact checkEvenRangeB_sound goldbach_chunk_03 k (by omega) h3
  by_cases h4 : k ≤ 20000
  · exact checkEvenRangeB_sound goldbach_chunk_04 k (by omega) h4
  by_cases h5 : k ≤ 25000
  · exact checkEvenRangeB_sound goldbach_chunk_05 k (by omega) h5
  by_cases h6 : k ≤ 30000
  · exact checkEvenRangeB_sound goldbach_chunk_06 k (by omega) h6
  by_cases h7 : k ≤ 35000
  · exact checkEvenRangeB_sound goldbach_chunk_07 k (by omega) h7
  by_cases h8 : k ≤ 40000
  · exact checkEvenRangeB_sound goldbach_chunk_08 k (by omega) h8
  by_cases h9 : k ≤ 45000
  · exact checkEvenRangeB_sound goldbach_chunk_09 k (by omega) h9
  · exact checkEvenRangeB_sound goldbach_chunk_10 k (by omega) hkhi

/-- Backwards-compatible alias for `N ≤ 200`. -/
theorem strong_goldbach_up_to_200 :
    ∀ N : ℕ, Even N → 4 ≤ N → N ≤ 200 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N :=
  fun N hEven hlo hhi => strong_goldbach_up_to_100000 N hEven hlo (by omega)

end GeneralizedGoldbach.Bounded
