import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.IntervalCases

/-!
# Generalized k-Prime Goldbach Hierarchy (`GeneralizedGoldbach.MultiPrime`)

Formalizes the complete algebraic & inductive classification of `k`-prime Goldbach
representations `N = p₁ + p₂ + ⋯ + pₖ`:
1. `even_three_primes_iff_binary_goldbach`: An even integer `N ≥ 6` is the sum of 3 primes
   if and only if `N - 2` is the sum of 2 primes (exact equivalence with Strong Goldbach).
2. `four_primes_of_ternary`: From Helfgott's Ternary Goldbach Theorem (`hTernary`),
   **every** integer `N ≥ 8` (both even and odd) is the sum of 4 primes.
3. `not_isSumOfKPrimes_of_lt` & `k_primes_of_ternary`: Tight lower bound `2 * k ≤ N` and
   complete induction proving that for all `k ≥ 4` and all `N ≥ 2 * k`, `N` is the sum of `k` primes.
4. `schnirelmann_at_most_four_primes_of_ternary`: Every integer `N ≥ 2` is the sum of
   between `1` and `4` primes.
-/

namespace GeneralizedGoldbach.MultiPrime

/-- `IsSumOfKPrimes k N` asserts that `N` is the sum of a list of `k` prime numbers. -/
def IsSumOfKPrimes (k N : ℕ) : Prop :=
  ∃ L : List ℕ, L.length = k ∧ (∀ p ∈ L, p.Prime) ∧ L.sum = N

/-- Statement of Helfgott's Ternary Goldbach Theorem (2013):
every odd integer `N ≥ 7` is the sum of three primes. -/
def TernaryGoldbach : Prop :=
  ∀ N : ℕ, Odd N → 7 ≤ N → ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ + p₂ + p₃ = N

/-- Tight lower bound: since every prime is `≥ 2`, a sum of `k` primes is at least `2 * k`. -/
theorem sum_primes_ge_two_mul_length :
    ∀ L : List ℕ, (∀ p ∈ L, p.Prime) → 2 * L.length ≤ L.sum
  | [], _ => by simp
  | p :: ps, hL => by
    have hp : 2 ≤ p := (hL p (by simp)).two_le
    have hps : 2 * ps.length ≤ ps.sum :=
      sum_primes_ge_two_mul_length ps (fun q hq => hL q (by simp [hq]))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem not_isSumOfKPrimes_of_lt {k N : ℕ} (h : N < 2 * k) : ¬ IsSumOfKPrimes k N := by
  rintro ⟨L, hlen, hpr, hsum⟩
  have hge := sum_primes_ge_two_mul_length L hpr
  omega

/-- Exact logical equivalence: an even `N ≥ 6` is a sum of three primes iff `N - 2`
is a sum of two primes. -/
theorem even_three_primes_iff_binary_goldbach {N : ℕ} (hEven : Even N) (hN : 6 ≤ N) :
    (∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ + p₂ + p₃ = N) ↔
    (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ + q₂ = N - 2) := by
  constructor
  · rintro ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hsum⟩
    rcases hEven with ⟨m, rfl⟩
    rcases hp₁.eq_two_or_odd with rfl | ho₁
    · exact ⟨p₂, p₃, hp₂, hp₃, by omega⟩
    · rcases hp₂.eq_two_or_odd with rfl | ho₂
      · exact ⟨p₁, p₃, hp₁, hp₃, by omega⟩
      · rcases hp₃.eq_two_or_odd with rfl | ho₃
        · exact ⟨p₁, p₂, hp₁, hp₂, by omega⟩
        · exfalso
          omega
  · rintro ⟨q₁, q₂, hq₁, hq₂, hsum⟩
    exact ⟨2, q₁, q₂, Nat.prime_two, hq₁, hq₂, by omega⟩

/-- Every integer `N ≥ 8` (regardless of parity!) is the sum of four primes,
given Ternary Goldbach. -/
theorem four_primes_of_ternary (hTernary : TernaryGoldbach) {N : ℕ} (hN : 8 ≤ N) :
    ∃ p₁ p₂ p₃ p₄ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₄.Prime ∧ p₁ + p₂ + p₃ + p₄ = N := by
  by_cases h8 : N = 8
  · subst h8
    exact ⟨2, 2, 2, 2, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, rfl⟩
  · rcases Nat.even_or_odd N with ⟨m, rfl⟩ | hOdd
    · -- Even N ≥ 10: N - 3 ≥ 7 is odd
      have hOddSub : Odd (m + m - 3) := by
        refine ⟨m - 2, ?_⟩
        omega
      obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hsum⟩ := hTernary (m + m - 3) hOddSub (by omega)
      have hp3 : (3 : ℕ).Prime := by decide
      exact ⟨3, p₁, p₂, p₃, hp3, hp₁, hp₂, hp₃, by omega⟩
    · -- Odd N ≥ 9: N - 2 ≥ 7 is odd
      rcases hOdd with ⟨m, rfl⟩
      have hOddSub : Odd (2 * m + 1 - 2) := by
        refine ⟨m - 1, ?_⟩
        omega
      obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hsum⟩ := hTernary (2 * m + 1 - 2) hOddSub (by omega)
      exact ⟨2, p₁, p₂, p₃, Nat.prime_two, hp₁, hp₂, hp₃, by omega⟩

theorem isSumOfKPrimes_four_of_ternary (hTernary : TernaryGoldbach) {N : ℕ} (hN : 8 ≤ N) :
    IsSumOfKPrimes 4 N := by
  obtain ⟨p₁, p₂, p₃, p₄, hp₁, hp₂, hp₃, hp₄, hsum⟩ := four_primes_of_ternary hTernary hN
  refine ⟨[p₁, p₂, p₃, p₄], rfl, ?_, by simp; omega⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

/-- Generalized k-Prime Goldbach Theorem: for every `k ≥ 4` and every integer `N ≥ 2 * k`,
`N` is the sum of `k` primes. -/
theorem k_primes_of_ternary (hTernary : TernaryGoldbach) :
    ∀ {k N : ℕ}, 4 ≤ k → 2 * k ≤ N → IsSumOfKPrimes k N := by
  intro k
  induction k with
  | zero => intro N hk; omega
  | succ k ih =>
    intro N hk hN
    by_cases hk3 : k = 3
    · subst hk3
      exact isSumOfKPrimes_four_of_ternary hTernary (by omega)
    · have hkge : 4 ≤ k := by omega
      obtain ⟨L, hlen, hpr, hsum⟩ := ih hkge (N := N - 2) (by omega)
      refine ⟨2 :: L, by simp [hlen], ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Nat.prime_two
        · exact hpr p hp
      · simp only [List.sum_cons, hsum]
        omega

/-- Optimal additive prime basis bound (Schnirelmann bound ≤ 4):
every integer `N ≥ 2` is the sum of between 1 and 4 primes. -/
theorem schnirelmann_at_most_four_primes_of_ternary (hTernary : TernaryGoldbach)
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ IsSumOfKPrimes k N := by
  by_cases hlt : N < 8
  · interval_cases N
    · exact ⟨1, by omega, by omega, [2], rfl, by simp [Nat.prime_two], rfl⟩
    · exact ⟨1, by omega, by omega, [3], rfl, by decide, rfl⟩
    · exact ⟨2, by omega, by omega, [2, 2], rfl, by decide, rfl⟩
    · exact ⟨2, by omega, by omega, [2, 3], rfl, by decide, rfl⟩
    · exact ⟨2, by omega, by omega, [3, 3], rfl, by decide, rfl⟩
    · exact ⟨3, by omega, by omega, [2, 2, 3], rfl, by decide, rfl⟩
  · exact ⟨4, by omega, by omega, isSumOfKPrimes_four_of_ternary hTernary (by omega)⟩

end GeneralizedGoldbach.MultiPrime
