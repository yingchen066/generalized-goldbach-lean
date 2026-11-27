import GeneralizedGoldbach.MoebiusNinePatterns
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Estermann's Squarefree Goldbach Theorem & Quantitative Linear Lower Bound on `M₂(N)`
(`GeneralizedGoldbach.SquarefreeGoldbach`)

Establishes unconditionally — with **zero** finite case tables and **zero** uncomputed analytic
constants — for **every integer `N ≥ 2`**:

1. **Strict Rational Telescoping Tail Bound (`sum_odd_sq_inv_lt_one_twelfth`)**:
   `∑ j ∈ Finset.range n, (1 : ℚ) / (2 * j + 7) ^ 2 < 1 / 12`.
2. **Strict Half-Density Surplus of Squarefree Integers (`two_hundred_twenty_five_mul_M1_gt`)**:
   For every `N ≥ 2`, `116 * (N - 1) < 225 * M₁(N)` (strictly exceeding `1/2` of `[1, N - 1]`).
3. **Quantitative Linear Lower Bound on Binary Squarefree Representations (`estermann_M2_linear_lower_bound`)**:
   For every `N ≥ 2`,
   `7 * ((N - 1 : ℕ) : ℤ) < 225 * M₂(N)`.
4. **Estermann's Squarefree Goldbach Theorem (`squarefree_goldbach`)**:
   Every integer `N ≥ 2` is the sum `N = a + b` of two positive **squarefree** integers `a, b`.
5. **Explicit Constant-Free Correlation Criteria for Ordinary Möbius–Goldbach**:
   - `moebius_neg_neg_of_explicit_linear_bound`:
     Whenever `225 * (2 * Xc(N) - T(N)) ≤ 7 * (N - 1)` (`N ≥ 2`), there exist `a + b = N`
     with `μ(a) = μ(b) = -1`.
   - `all_four_moebius_patterns_of_explicit_linear_bound`:
     Whenever `225 * (2 * |Xc(N)| + |T(N)|) ≤ 7 * (N - 1)` (`N ≥ 2`), all four nonzero
     Möbius sign patterns `(±1, ±1)` strictly occur in `a + b = N`.
-/

namespace GeneralizedGoldbach.Moebius

open scoped BigOperators

/-- Multiples of `m` in `[1, X]`. -/
def multSet (X m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n => m ∣ n)

theorem card_multSet_le (X : ℕ) {m : ℕ} (hm : 0 < m) :
    (multSet X m).card ≤ X / m := by
  have hinj : (multSet X m).card = ((multSet X m).image (fun n => n / m)).card := by
    symm
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    dsimp only at hab
    rw [Finset.mem_coe, multSet, Finset.mem_filter] at ha hb
    rcases ha.2 with ⟨qa, rfl⟩
    rcases hb.2 with ⟨qb, rfl⟩
    rw [Nat.mul_div_right qa hm, Nat.mul_div_right qb hm] at hab
    rw [hab]
  rw [hinj]
  have hsub : (multSet X m).image (fun n => n / m) ⊆ Finset.Icc 1 (X / m) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
    rw [multSet, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn.2 with ⟨k, rfl⟩
    rw [Nat.mul_div_right k hm, Finset.mem_Icc]
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      omega
    have hkhi : k ≤ X / m := (Nat.le_div_iff_mul_le hm).mpr (by linarith [hn.1.2])
    exact ⟨hk1, hkhi⟩
  calc
    ((multSet X m).image (fun n => n / m)).card ≤ (Finset.Icc 1 (X / m)).card :=
      Finset.card_le_card hsub
    _ ≤ X / m := by simp [Nat.card_Icc]

theorem card_multSet_rat_le (X : ℕ) {m : ℕ} (hm : 0 < m) :
    ((multSet X m).card : ℚ) ≤ (X : ℚ) / (m : ℚ) := by
  have hnat : m * (multSet X m).card ≤ X := by
    calc
      m * (multSet X m).card ≤ m * (X / m) := Nat.mul_le_mul_left m (card_multSet_le X hm)
      _ ≤ X := Nat.mul_div_le X m
  have hrat : (m : ℚ) * ((multSet X m).card : ℚ) ≤ (X : ℚ) := by exact_mod_cast hnat
  have hm_pos : (0 : ℚ) < (m : ℚ) := by positivity
  exact (le_div_iff₀ hm_pos).mpr (by linarith)

/-- Non-squarefree integers in `[1, X]`. -/
noncomputable def nonSqFreeSet (X : ℕ) : Finset ℕ :=
  by classical exact (Finset.Icc 1 X).filter (fun n => ¬ Squarefree n)

/-- Squarefree integers in `[1, X]`. -/
noncomputable def sqFreeSet (X : ℕ) : Finset ℕ :=
  by classical exact (Finset.Icc 1 X).filter (fun n => Squarefree n)

theorem nonSqFreeSet_subset_union (X : ℕ) :
    nonSqFreeSet X ⊆
      multSet X 4 ∪ multSet X 9 ∪ multSet X 25 ∪
        (Finset.range X).biUnion (fun j => multSet X ((2 * (j + 3) + 1) ^ 2)) := by
  classical
  intro n hn
  simp only [nonSqFreeSet, Finset.mem_filter, Finset.mem_Icc] at hn
  obtain ⟨⟨hn1, hnX⟩, hnsq⟩ := hn
  rw [Nat.squarefree_iff_prime_squarefree] at hnsq
  simp only [not_forall, Classical.not_not] at hnsq
  rcases hnsq with ⟨p, hp, hdvd⟩
  have hpsq_le : p * p ≤ n := Nat.le_of_dvd (by omega) hdvd
  rcases hp.eq_two_or_odd with rfl | hp_odd
  · simp only [Finset.mem_union]
    left; left; left
    rw [multSet, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hn1, hnX⟩, hdvd⟩
  · by_cases hp3 : p = 3
    · subst hp3
      simp only [Finset.mem_union]
      left; left; right
      rw [multSet, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hn1, hnX⟩, hdvd⟩
    · by_cases hp5 : p = 5
      · subst hp5
        simp only [Finset.mem_union]
        left; right
        rw [multSet, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hn1, hnX⟩, hdvd⟩
      · simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
        right
        have hp7 : 7 ≤ p := by
          have hp2 : 2 ≤ p := hp.two_le
          omega
        let j := p / 2 - 3
        refine ⟨j, ?_, ?_⟩
        · have hp_le_X : p ≤ X := by nlinarith
          omega
        · rw [multSet, Finset.mem_filter, Finset.mem_Icc]
          have hj_eq : (2 * (j + 3) + 1) ^ 2 = p * p := by
            have hp_rep : 2 * (j + 3) + 1 = p := by omega
            rw [hp_rep, sq]
          rw [hj_eq]
          exact ⟨⟨hn1, hnX⟩, hdvd⟩

/-- Exact telescoping upper bound on the odd-square reciprocal tail:
`∑ j < n, 1 / (2j + 7)² ≤ 1 / 12 - 1 / (4(n + 3))`. -/
theorem sum_odd_sq_inv_le_telescoping (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 : ℚ) / (2 * (j : ℚ) + 7) ^ 2) ≤
      (1 : ℚ) / 12 - 1 / (4 * ((n : ℚ) + 3)) := by
  induction n with
  | zero => simp; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep : (1 : ℚ) / (2 * (n : ℚ) + 7) ^ 2 ≤
        1 / (4 * ((n : ℚ) + 3)) - 1 / (4 * (((n + 1 : ℕ) : ℚ) + 3)) := by
      push_cast
      have hn4 : (n : ℚ) + 1 + 3 = (n : ℚ) + 4 := by ring
      rw [hn4]
      have hd1 : (0 : ℚ) < (2 * (n : ℚ) + 7) ^ 2 := by positivity
      have hd2 : (0 : ℚ) < 4 * ((n : ℚ) + 3) := by positivity
      have hd3 : (0 : ℚ) < 4 * ((n : ℚ) + 4) := by positivity
      rw [div_sub_div _ _ (ne_of_gt hd2) (ne_of_gt hd3)]
      rw [div_le_div_iff₀ hd1 (mul_pos hd2 hd3)]
      nlinarith
    linarith

theorem sum_odd_sq_inv_lt_one_twelfth (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 : ℚ) / (2 * (j : ℚ) + 7) ^ 2) < (1 : ℚ) / 12 := by
  have hle := sum_odd_sq_inv_le_telescoping n
  have hpos : (0 : ℚ) < 1 / (4 * ((n : ℚ) + 3)) := by positivity
  linarith

theorem nonSqFree_card_lt {X : ℕ} (hX : 1 ≤ X) :
    225 * ((nonSqFreeSet X).card : ℤ) < 109 * (X : ℤ) := by
  have hsub := Finset.card_le_card (nonSqFreeSet_subset_union X)
  have hu1 := Finset.card_union_le (multSet X 4 ∪ multSet X 9 ∪ multSet X 25)
    ((Finset.range X).biUnion (fun j => multSet X ((2 * (j + 3) + 1) ^ 2)))
  have hu2 := Finset.card_union_le (multSet X 4 ∪ multSet X 9) (multSet X 25)
  have hu3 := Finset.card_union_le (multSet X 4) (multSet X 9)
  have hbi := Finset.card_biUnion_le (s := Finset.range X)
    (t := fun j => multSet X ((2 * (j + 3) + 1) ^ 2))
  have hnat : (nonSqFreeSet X).card ≤
      (multSet X 4).card + (multSet X 9).card + (multSet X 25).card +
        ∑ j ∈ Finset.range X, (multSet X ((2 * (j + 3) + 1) ^ 2)).card := by omega
  have hrat_le : ((nonSqFreeSet X).card : ℚ) ≤
      ((multSet X 4).card : ℚ) + ((multSet X 9).card : ℚ) + ((multSet X 25).card : ℚ) +
        ∑ j ∈ Finset.range X, ((multSet X ((2 * (j + 3) + 1) ^ 2)).card : ℚ) := by
    exact_mod_cast hnat
  have hc4 := card_multSet_rat_le X (m := 4) (by omega)
  have hc9 := card_multSet_rat_le X (m := 9) (by omega)
  have hc25 := card_multSet_rat_le X (m := 25) (by omega)
  have hcsum : (∑ j ∈ Finset.range X, ((multSet X ((2 * (j + 3) + 1) ^ 2)).card : ℚ)) ≤
      (X : ℚ) * ∑ j ∈ Finset.range X, (1 : ℚ) / (2 * (j : ℚ) + 7) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hmpos : 0 < (2 * (j + 3) + 1) ^ 2 := by positivity
    have hcj := card_multSet_rat_le X hmpos
    have hcast : (((2 * (j + 3) + 1) ^ 2 : ℕ) : ℚ) = (2 * (j : ℚ) + 7) ^ 2 := by
      push_cast; ring
    rw [hcast] at hcj
    simpa [div_eq_mul_inv, mul_comm] using hcj
  have htail := sum_odd_sq_inv_lt_one_twelfth X
  have hXpos : (0 : ℚ) < (X : ℚ) := by positivity
  have hmul_tail : (X : ℚ) * (∑ j ∈ Finset.range X, (1 : ℚ) / (2 * (j : ℚ) + 7) ^ 2) <
      (X : ℚ) * ((1 : ℚ) / 12) := mul_lt_mul_of_pos_left htail hXpos
  have htotal_rat : ((nonSqFreeSet X).card : ℚ) < (109 : ℚ) / 225 * (X : ℚ) := by
    linarith
  have h225 : (225 : ℚ) * ((nonSqFreeSet X).card : ℚ) < 109 * (X : ℚ) := by linarith
  exact_mod_cast h225

theorem M1_eq_card_sqFreeSet (N : ℕ) :
    M1 N = ((sqFreeSet (N - 1)).card : ℤ) := by
  classical
  unfold M1 sqFreeSet
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Finset.mem_Icc] at ha
  by_cases hsq : Squarefree a
  · simp only [hsq, ↓reduceIte, Nat.cast_one]
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, ← pow_mul, mul_comm, pow_mul]
    norm_num
  · simp only [hsq, ↓reduceIte, Nat.cast_zero]
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    norm_num

/-- **Strict Half-Density Surplus of Squarefree Integers (`N ≥ 2`)**:
`116 * (N - 1) < 225 * M₁(N)` (strictly greater than `1/2` of `[1, N - 1]`). -/
theorem two_hundred_twenty_five_mul_M1_gt {N : ℕ} (hN : 2 ≤ N) :
    116 * ((N - 1 : ℕ) : ℤ) < 225 * M1 N := by
  classical
  have hpart : (sqFreeSet (N - 1)).card + (nonSqFreeSet (N - 1)).card =
      (Finset.Icc 1 (N - 1)).card := by
    unfold sqFreeSet nonSqFreeSet
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have hones : (∑ x ∈ Finset.Icc 1 (N - 1),
        ((if Squarefree x then 1 else 0) + (if ¬Squarefree x then 1 else 0))) =
        ∑ _x ∈ Finset.Icc 1 (N - 1), 1 := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : Squarefree x <;> simp [hx]
    rw [hones, Finset.sum_const, smul_eq_mul, mul_one]
  have hIcc : (Finset.Icc 1 (N - 1)).card = N - 1 := by simp [Nat.card_Icc]
  rw [hIcc] at hpart
  have hpartZ : ((sqFreeSet (N - 1)).card : ℤ) + ((nonSqFreeSet (N - 1)).card : ℤ) =
      ((N - 1 : ℕ) : ℤ) := by exact_mod_cast hpart
  have hnon := nonSqFree_card_lt (X := N - 1) (by omega)
  rw [M1_eq_card_sqFreeSet]
  linarith

/-- **Quantitative Linear Lower Bound for Binary Squarefree Goldbach (`M₂(N)`)**:
For **every** integer `N ≥ 2` (with zero asymptotic threshold!),
`7 * (N - 1) < 225 * M₂(N)`. -/
theorem estermann_M2_linear_lower_bound {N : ℕ} (hN : 2 ≤ N) :
    7 * ((N - 1 : ℕ) : ℤ) < 225 * M2 N := by
  have hB00_nonneg : 0 ≤ patternCountB 0 0 N := patternCountB_nonneg 0 0 N
  rw [B_zero_zero_eq] at hB00_nonneg
  have hM0 : M0 N = ((N - 1 : ℕ) : ℤ) := by
    unfold M0
    simp [Nat.card_Icc]
  have hM1 := two_hundred_twenty_five_mul_M1_gt hN
  linarith

/-- **Estermann's Squarefree Goldbach Theorem (Unconditional for ALL `N ≥ 2`)**:
Every integer `N ≥ 2` can be written as `N = a + b` with `a, b ≥ 1` both **squarefree**. -/
theorem squarefree_goldbach {N : ℕ} (hN : 2 ≤ N) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = N ∧ Squarefree a ∧ Squarefree b := by
  have hpos_scaled := estermann_M2_linear_lower_bound hN
  have hN1 : (1 : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := by omega
  have hM2_pos : 0 < M2 N := by linarith
  have hne : ∃ a ∈ Finset.Icc 1 (N - 1), moebius a ^ 2 * moebius (N - a) ^ 2 ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_and, Classical.not_not] at hall
    have hz : M2 N = 0 := Finset.sum_eq_zero hall
    omega
  rcases hne with ⟨a, haMem, hprod⟩
  rw [Finset.mem_Icc] at haMem
  have hsq_a : Squarefree a := by
    by_contra hna
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hna] at hprod
    simp at hprod
  have hsq_b : Squarefree (N - a) := by
    by_contra hnb
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnb] at hprod
    simp at hprod
  exact ⟨a, N - a, by omega, by omega, by omega, hsq_a, hsq_b⟩

/-- **Explicit Constant-Free Criterion for True Möbius–Goldbach (`μ(a) = μ(b) = -1`)**:
For any `N ≥ 2`, whenever `225 * (2 * Xc(N) - T(N)) ≤ 7 * (N - 1)`, `N` admits a decomposition
`a + b = N` into two squarefree summands each having an odd number of prime factors! -/
theorem moebius_neg_neg_of_explicit_linear_bound {N : ℕ} (hN : 2 ≤ N)
    (hcorr : 225 * (2 * Xc N - T_mu N) ≤ 7 * ((N - 1 : ℕ) : ℤ)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = N ∧ moebius a = -1 ∧ moebius b = -1 := by
  have hM2 := estermann_M2_linear_lower_bound hN
  exact moebius_goldbach_neg_neg_of_correlation_bound (by linarith)

/-- **Explicit Constant-Free Criterion for Simultaneous Four-Sign Möbius–Goldbach**:
For any `N ≥ 2`, whenever `225 * (2 * |Xc(N)| + |T(N)|) ≤ 7 * (N - 1)`, all four nonzero
sign patterns `(±1, ±1)` of `(μ(a), μ(N - a))` strictly occur! -/
theorem all_four_moebius_patterns_of_explicit_linear_bound {N : ℕ} (hN : 2 ≤ N)
    (hcorr : 225 * (2 * |Xc N| + |T_mu N|) ≤ 7 * ((N - 1 : ℕ) : ℤ))
    {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = N ∧ moebius a = s ∧ moebius b = t := by
  have hM2 := estermann_M2_linear_lower_bound hN
  exact all_four_moebius_patterns_of_correlation_bound (by linarith) hs ht

end GeneralizedGoldbach.Moebius
