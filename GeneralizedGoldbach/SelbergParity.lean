import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Selberg Parity Barrier Dual Measures (`GeneralizedGoldbach.SelbergParity`)

Formalizes the exact algebraic and combinatorial core of Selberg's Parity Barrier:
1. Dual nonnegative parity weights `wPlus n = 1 + λ(n)` and `wMinus n = 1 - λ(n)`.
2. Strict prime-support separation: `wPlus p = 0` and `wMinus p = 2` for every prime `p`.
3. Exact divisor-sum duality identity:
   `∑ m ∈ Finset.Icc 1 M, (wPlus (d * m) - wMinus (d * m)) = 2 * λ(d) * ∑ m ∈ Finset.Icc 1 M, λ(m)`.
4. Half-exponent sifted collapse (`wPlus_eq_zero_of_rough_gt_one`):
   If `1 < n`, `n ≤ X`, `X < z * z`, and `n` has no prime divisor `< z`, then `n` MUST be prime,
   hence `wPlus n = 0`! Consequently, sifting `wPlus` up to `√X` leaves ONLY `n = 1` with weight `2`.
-/

namespace GeneralizedGoldbach.SelbergParity

open scoped BigOperators

abbrev liouville := ArithmeticFunction.liouville

/-- Even-factor Selberg parity weight `w⁺(n) = 1 + λ(n)`. -/
def wPlus (n : ℕ) : ℤ := 1 + liouville n

/-- Odd-factor Selberg parity weight `w⁻(n) = 1 - λ(n)`. -/
def wMinus (n : ℕ) : ℤ := 1 - liouville n

theorem liouville_eq_one_or_neg_one {n : ℕ} (hn : 0 < n) :
    liouville n = 1 ∨ liouville n = -1 := by
  rw [ArithmeticFunction.liouville_apply (Nat.ne_of_gt hn)]
  exact neg_one_pow_eq_or ℤ _

theorem liouville_prime_eq_neg_one {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [ArithmeticFunction.liouville_apply hp.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp]
  norm_num

theorem wPlus_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ wPlus n := by
  unfold wPlus
  rcases liouville_eq_one_or_neg_one hn with h | h <;> omega

theorem wMinus_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ wMinus n := by
  unfold wMinus
  rcases liouville_eq_one_or_neg_one hn with h | h <;> omega

theorem wPlus_add_wMinus (n : ℕ) : wPlus n + wMinus n = 2 := by
  unfold wPlus wMinus
  ring

/-- `w⁺` vanishes identically on all prime numbers! -/
theorem wPlus_prime {p : ℕ} (hp : p.Prime) : wPlus p = 0 := by
  unfold wPlus
  rw [liouville_prime_eq_neg_one hp]
  ring

/-- `w⁻` equals `2` on all prime numbers! -/
theorem wMinus_prime {p : ℕ} (hp : p.Prime) : wMinus p = 2 := by
  unfold wMinus
  rw [liouville_prime_eq_neg_one hp]
  ring

theorem wPlus_one : wPlus 1 = 2 := by
  unfold wPlus
  rw [ArithmeticFunction.liouville_apply_one]
  ring

/-- Exact divisor-sum parity discrepancy formula for sieve congruence inputs `d ∣ n`:
the difference between the `d`-multiples of `w⁺` and `w⁻` reduces to `2 * λ(d)` times the
complete Liouville partial sum up to `M = ⌊X/d⌋`. -/
theorem divisor_sum_wPlus_sub_wMinus (d M : ℕ) :
    (∑ m ∈ Finset.Icc 1 M, (wPlus (d * m) - wMinus (d * m))) =
      2 * liouville d * ∑ m ∈ Finset.Icc 1 M, liouville m := by
  have hterm : ∀ m : ℕ, wPlus (d * m) - wMinus (d * m) = 2 * liouville d * liouville m := by
    intro m
    unfold wPlus wMinus
    rw [ArithmeticFunction.liouville_apply_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]

/-- Fundamental sifted parity obstruction lemma:
Any integer `1 < n < z²` having no prime factor `< z` is necessarily prime,
so the even-parity measure `w⁺(n)` vanishes on every rough integer `n ∈ (1, z²)`. -/
theorem prime_of_lt_sq_of_no_small_prime_dvd {n z : ℕ}
    (hn1 : 1 < n) (hnz : n < z * z)
    (hrough : ∀ p : ℕ, p.Prime → p < z → ¬ (p ∣ n)) : n.Prime := by
  by_contra hnp
  have hpmin : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hltz : n.minFac < z := by nlinarith
  exact hrough n.minFac hpmin hltz hdvd

theorem wPlus_eq_zero_of_rough_lt_sq {n z : ℕ}
    (hn1 : 1 < n) (hnz : n < z * z)
    (hrough : ∀ p : ℕ, p.Prime → p < z → ¬ (p ∣ n)) : wPlus n = 0 :=
  wPlus_prime (prime_of_lt_sq_of_no_small_prime_dvd hn1 hnz hrough)

end GeneralizedGoldbach.SelbergParity
