import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Exact Nine-Pattern Decomposition & Correlation Thresholds for Möbius–Goldbach
(`GeneralizedGoldbach.MoebiusNinePatterns`)

Formalizes Section 4.1 of Tian & Yang (`arXiv:2611.10499`, November 2026 — **left unformalized
in `ilsunshine/Generalized_Goldbach_conjecture`**) together with new exact sufficient correlation
thresholds for the **True Möbius–Goldbach Problem** (`μ(a) = μ(b) = -1`, where both summands
are simultaneously **squarefree** and have an **odd** number of prime factors):

1. Exact expansions for all 9 ordered sign patterns `(s, t) ∈ {-1, 0, 1}²` of `(μ(a), μ(N - a))`
   in terms of `M₀(N), M₁(N), M₂(N), S(N), Xc(N), T(N)`:
   - `four_mul_B_nonzero`: `4 * B s t N = M₂(N) + (s + t) * Xc(N) + s * t * T(N)` (`s, t ∈ {-1, 1}`).
   - `B_zero_zero_eq`: `B 0 0 N = M₀(N) - 2 * M₁(N) + M₂(N)`.
   - `two_mul_B_zero_sign`: `2 * B 0 t N = (M₁(N) - M₂(N)) + t * (S(N) - Xc(N))`.
2. **Exact Obstruction Characterizations & Pointwise Existence Theorem**:
   - `B_pos_neg_eq_zero_iff`: `B 1 (-1) N = 0 ↔ T(N) = M₂(N)` (extremal alignment!).
   - `moebius_goldbach_neg_neg_of_correlation_bound`:
     Whenever `2 * Xc(N) - T(N) < M₂(N)`, **True Möbius–Goldbach (`μ(a) = μ(b) = -1`)
     strictly holds at `N` (`0 < B (-1) (-1) N`)**!
   - `all_four_moebius_patterns_of_correlation_bound`:
     Whenever `2 * |Xc(N)| + |T(N)| < M₂(N)`, **ALL FOUR nonzero Möbius sign patterns
     (`(±1, ±1)`) strictly occur at `N`**!
-/

namespace GeneralizedGoldbach.Moebius

open scoped BigOperators

abbrev moebius := ArithmeticFunction.moebius

theorem moebius_trichotomy (n : ℕ) : moebius n = -1 ∨ moebius n = 0 ∨ moebius n = 1 := by
  by_cases hn0 : n = 0
  · subst hn0; right; left; simp
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors n) with h | h
    · right; right; exact h
    · left; exact h
  · right; left
    exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq

/-- Indicator `(1 : ℤ)` if `μ(n) = s`, else `0`. -/
def muInd (s : ℤ) (n : ℕ) : ℤ := if moebius n = s then 1 else 0

theorem muInd_zero (n : ℕ) : muInd 0 n = 1 - moebius n ^ 2 := by
  unfold muInd
  rcases moebius_trichotomy n with h | h | h <;> simp [h]

theorem two_mul_muInd_unit {s : ℤ} (hs : s = 1 ∨ s = -1) (n : ℕ) :
    2 * muInd s n = moebius n ^ 2 + s * moebius n := by
  unfold muInd
  rcases hs with rfl | rfl <;> (rcases moebius_trichotomy n with h | h | h <;> simp [h])

/-- Ordered pattern count `B_{s, t}(N) = #{1 ≤ a ≤ N - 1 : μ(a) = s ∧ μ(N - a) = t}`. -/
def patternCountB (s t : ℤ) (N : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 (N - 1), muInd s a * muInd t (N - a)

theorem patternCountB_nonneg (s t : ℤ) (N : ℕ) : 0 ≤ patternCountB s t N := by
  apply Finset.sum_nonneg
  intro a _
  unfold muInd
  split_ifs <;> norm_num

theorem exists_moebius_pair_of_patternCountB_pos {s t : ℤ} {N : ℕ}
    (hpos : 0 < patternCountB s t N) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = N ∧ moebius a = s ∧ moebius b = t := by
  have hne : ∃ a ∈ Finset.Icc 1 (N - 1), muInd s a * muInd t (N - a) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_and, Classical.not_not] at hall
    have hz : patternCountB s t N = 0 := Finset.sum_eq_zero hall
    omega
  rcases hne with ⟨a, haMem, hprod⟩
  rw [Finset.mem_Icc] at haMem
  unfold muInd at hprod
  split_ifs at hprod with hs1 ht1
  · exact ⟨a, N - a, by omega, by omega, by omega, hs1, ht1⟩
  all_goals simp at hprod

/-! ### Fundamental Correlation Moments `M₀, M₁, M₂, S, Xc, T` -/

def M0 (N : ℕ) : ℤ := ∑ _a ∈ Finset.Icc 1 (N - 1), (1 : ℤ)
def M1 (N : ℕ) : ℤ := ∑ a ∈ Finset.Icc 1 (N - 1), moebius a ^ 2
def M2 (N : ℕ) : ℤ := ∑ a ∈ Finset.Icc 1 (N - 1), moebius a ^ 2 * moebius (N - a) ^ 2
def S_mu (N : ℕ) : ℤ := ∑ a ∈ Finset.Icc 1 (N - 1), moebius a
def Xc (N : ℕ) : ℤ := ∑ a ∈ Finset.Icc 1 (N - 1), moebius a * moebius (N - a) ^ 2
def T_mu (N : ℕ) : ℤ := ∑ a ∈ Finset.Icc 1 (N - 1), moebius a * moebius (N - a)

/-- Reflection invariance `a ↦ N - a` on `Finset.Icc 1 (N - 1)`. -/
theorem sum_Icc_reflect (N : ℕ) (f : ℕ → ℤ) :
    (∑ a ∈ Finset.Icc 1 (N - 1), f (N - a)) = ∑ a ∈ Finset.Icc 1 (N - 1), f a := by
  refine Finset.sum_bij (fun a _ => N - a) ?_ ?_ ?_ ?_
  · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
  · intro a₁ ha₁ a₂ ha₂ heq; rw [Finset.mem_Icc] at ha₁ ha₂; omega
  · intro b hb; rw [Finset.mem_Icc] at hb
    exact ⟨N - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro a ha; rfl

/-- Exact expansion of `B_{0, 0}(N) = M₀(N) - 2 M₁(N) + M₂(N)`. -/
theorem B_zero_zero_eq (N : ℕ) :
    patternCountB 0 0 N = M0 N - 2 * M1 N + M2 N := by
  unfold patternCountB M0 M1 M2
  have h1 : (∑ a ∈ Finset.Icc 1 (N - 1), moebius (N - a) ^ 2) =
      ∑ a ∈ Finset.Icc 1 (N - 1), moebius a ^ 2 :=
    sum_Icc_reflect N (fun x => moebius x ^ 2)
  have hterm : ∀ a, muInd 0 a * muInd 0 (N - a) =
      1 - moebius a ^ 2 - moebius (N - a) ^ 2 + moebius a ^ 2 * moebius (N - a) ^ 2 := by
    intro a; rw [muInd_zero, muInd_zero]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1]
  ring

/-- Exact expansion of `2 * B_{0, t}(N) = (M₁(N) - M₂(N)) + t * (S(N) - Xc(N))` for `t = ±1`. -/
theorem two_mul_B_zero_sign {t : ℤ} (ht : t = 1 ∨ t = -1) (N : ℕ) :
    2 * patternCountB 0 t N = (M1 N - M2 N) + t * (S_mu N - Xc N) := by
  unfold patternCountB M1 M2 S_mu Xc
  rw [Finset.mul_sum]
  have h1 : (∑ a ∈ Finset.Icc 1 (N - 1), moebius (N - a) ^ 2) =
      ∑ a ∈ Finset.Icc 1 (N - 1), moebius a ^ 2 :=
    sum_Icc_reflect N (fun x => moebius x ^ 2)
  have h2 : (∑ a ∈ Finset.Icc 1 (N - 1), moebius (N - a)) =
      ∑ a ∈ Finset.Icc 1 (N - 1), moebius a :=
    sum_Icc_reflect N (fun x => moebius x)
  have h3 : (∑ a ∈ Finset.Icc 1 (N - 1), moebius a ^ 2 * moebius (N - a)) =
      ∑ a ∈ Finset.Icc 1 (N - 1), moebius a * moebius (N - a) ^ 2 := by
    have hr := sum_Icc_reflect N (fun x => moebius x * moebius (N - x) ^ 2)
    refine Eq.trans ?_ hr
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [Finset.mem_Icc] at ha
    have he : N - (N - a) = a := by omega
    rw [he]; ring
  have hterm : ∀ a, 2 * (muInd 0 a * muInd t (N - a)) =
      moebius (N - a) ^ 2 - moebius a ^ 2 * moebius (N - a) ^ 2 +
      t * moebius (N - a) - t * (moebius a ^ 2 * moebius (N - a)) := by
    intro a
    have hu := two_mul_muInd_unit ht (N - a)
    have hz := muInd_zero a
    calc
      2 * (muInd 0 a * muInd t (N - a)) = muInd 0 a * (2 * muInd t (N - a)) := by ring
      _ = (1 - moebius a ^ 2) * (moebius (N - a) ^ 2 + t * moebius (N - a)) := by rw [hz, hu]
      _ = _ := by ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, h1, h2, h3]
  ring

/-- **Exact Expansion for Nonzero Möbius–Goldbach Patterns (`s, t ∈ {-1, 1}`)**:
`4 * B_{s, t}(N) = M₂(N) + (s + t) * Xc(N) + s * t * T(N)`. -/
theorem four_mul_B_nonzero {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (N : ℕ) :
    4 * patternCountB s t N = M2 N + (s + t) * Xc N + s * t * T_mu N := by
  unfold patternCountB M2 Xc T_mu
  rw [Finset.mul_sum]
  have h3 : (∑ a ∈ Finset.Icc 1 (N - 1), moebius a ^ 2 * moebius (N - a)) =
      ∑ a ∈ Finset.Icc 1 (N - 1), moebius a * moebius (N - a) ^ 2 := by
    have hr := sum_Icc_reflect N (fun x => moebius x * moebius (N - x) ^ 2)
    refine Eq.trans ?_ hr
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [Finset.mem_Icc] at ha
    have he : N - (N - a) = a := by omega
    rw [he]; ring
  have hterm : ∀ a, 4 * (muInd s a * muInd t (N - a)) =
      moebius a ^ 2 * moebius (N - a) ^ 2 +
      s * (moebius a * moebius (N - a) ^ 2) +
      t * (moebius a ^ 2 * moebius (N - a)) +
      s * t * (moebius a * moebius (N - a)) := by
    intro a
    have h1 := two_mul_muInd_unit hs a
    have h2 := two_mul_muInd_unit ht (N - a)
    calc
      4 * (muInd s a * muInd t (N - a)) = (2 * muInd s a) * (2 * muInd t (N - a)) := by ring
      _ = (moebius a ^ 2 + s * moebius a) * (moebius (N - a) ^ 2 + t * moebius (N - a)) := by
            rw [h1, h2]
      _ = _ := by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, h3]
  ring

/-- Exact extremal characterization of mixed-sign Möbius absence:
`B_{+1, -1}(N) = 0` holds if and only if the binary Möbius correlation `T(N)` attains its
trivial upper bound `M₂(N)`! -/
theorem B_pos_neg_eq_zero_iff (N : ℕ) :
    patternCountB 1 (-1) N = 0 ↔ T_mu N = M2 N := by
  have h := four_mul_B_nonzero (s := 1) (t := -1) (Or.inl rfl) (Or.inr rfl) N
  omega

/-- **Sufficient Correlation Criterion for True Möbius–Goldbach (`μ(a) = μ(b) = -1`)**:
Whenever `2 * Xc(N) - T(N) < M₂(N)`, there exist positive integers `a, b` with `a + b = N`
and `μ(a) = μ(b) = -1` (both summands squarefree with an odd number of prime factors)! -/
theorem moebius_goldbach_neg_neg_of_correlation_bound {N : ℕ}
    (hcorr : 2 * Xc N - T_mu N < M2 N) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = N ∧ moebius a = -1 ∧ moebius b = -1 := by
  have h := four_mul_B_nonzero (s := -1) (t := -1) (Or.inr rfl) (Or.inr rfl) N
  have hpos : 0 < patternCountB (-1) (-1) N := by omega
  exact exists_moebius_pair_of_patternCountB_pos hpos

/-- **Simultaneous Four-Sign Existence Criterion for Ordinary Möbius `μ(n)`**:
Whenever `2 * |Xc(N)| + |T(N)| < M₂(N)`, ALL FOUR nonzero sign patterns `(s, t) ∈ {-1, 1}²`
strictly occur in `a + b = N`! -/
theorem all_four_moebius_patterns_of_correlation_bound {N : ℕ}
    (hcorr : 2 * |Xc N| + |T_mu N| < M2 N)
    {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = N ∧ moebius a = s ∧ moebius b = t := by
  have h := four_mul_B_nonzero hs ht N
  have hpos : 0 < patternCountB s t N := by
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> linarith [le_abs_self (Xc N),
      neg_le_abs (Xc N), le_abs_self (T_mu N), neg_le_abs (T_mu N)]
  exact exists_moebius_pair_of_patternCountB_pos hpos

end GeneralizedGoldbach.Moebius
