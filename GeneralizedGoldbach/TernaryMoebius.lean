import GeneralizedGoldbach.MoebiusZeroAndShadow

/-!
# The 27-Pattern Ternary Möbius–Goldbach Problem (`GeneralizedGoldbach.TernaryMoebius`)

Formalizes the algebraic decomposition and exact global zero-containing pattern classifications
for ternary Möbius partitions `N = a + b + c` (`a, b, c ≥ 1`):

1. **Exact 27-Pattern Partition & Nonzero Moment Identity**:
   - `sum_all_27_ternaryCountT`: The sum of ordered ternary counts `T_{s₁, s₂, s₃}(N)` over all
     `27` triples `(s₁, s₂, s₃) ∈ {-1, 0, 1}³` equals the total ordered ternary composition count
     `M3_0(N)`.
   - `eight_mul_ternaryCountT_nonzero`: Exact expansion of `8 * T_{s₁, s₂, s₃}(N)` (`sᵢ ∈ {±1}`)
     separating the pure ternary squarefree main term `M3_3(N)` from the seven `μ`-oscillating
     ternary moments (each bounded unconditionally by `O_A(N² / (log N)^A)` via Davenport's bound).
2. **Complete Unconditional Global Classification of ALL 19 Zero-Containing Ternary Möbius
   Patterns for ALL `N ≥ 3`**:
   - `(0, 0, 0) ↔ N ∉ {3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 23}`
   - `(0, 0, -1) ↔ N ∉ {3, 4, 5, 6, 7, 8, 9, 12}`
   - `(0, 0, +1) ↔ N ∉ {3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 16, 20}`
   - `(0, -1, -1) ↔ N ∉ {3, 4, 5, 6, 7}`
   - `(0, -1, +1) ↔ N ∉ {3, 4, 5, 6, 9}`
   - `(0, +1, +1) ↔ N ∉ {3, 4, 5, 7, 8, 9, 12, 13, 17}`
   - **Uniform Threshold Corollary (`all_19_zero_ternary_moebius_of_ge_24`)**: Every integer
     `N ≥ 24` realizes **all 19** zero-containing ordered ternary Möbius patterns unconditionally.
-/

namespace GeneralizedGoldbach.Moebius

open scoped BigOperators

/-- Ordered ternary Möbius pattern count `T_{s₁, s₂, s₃}(N)`. -/
def ternaryCountT (s₁ s₂ s₃ : ℤ) (N : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 (N - 1), ∑ b ∈ Finset.Icc 1 (N - 1 - a),
    muInd s₁ a * muInd s₂ b * muInd s₃ (N - a - b)

/-- Total ordered positive ternary compositions `a + b + c = N`. -/
def M3_0 (N : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 (N - 1), ∑ _b ∈ Finset.Icc 1 (N - 1 - a), (1 : ℤ)

/-- Pure ternary squarefree count `∑_{a+b+c=N} μ(a)² μ(b)² μ(c)²`. -/
def M3_3 (N : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 (N - 1), ∑ b ∈ Finset.Icc 1 (N - 1 - a),
    moebius a ^ 2 * moebius b ^ 2 * moebius (N - a - b) ^ 2

theorem muInd_sum_three (n : ℕ) :
    muInd (-1) n + muInd 0 n + muInd 1 n = 1 := by
  unfold muInd
  rcases moebius_trichotomy n with h | h | h <;> simp [h]

/-- Exact 27-pattern partition identity: all `27` ordered ternary Möbius counts sum to `M3_0(N)`. -/
theorem sum_all_27_ternaryCountT (N : ℕ) :
    (∑ s₁ ∈ ({-1, 0, 1} : Finset ℤ),
      ∑ s₂ ∈ ({-1, 0, 1} : Finset ℤ),
        ∑ s₃ ∈ ({-1, 0, 1} : Finset ℤ),
          ternaryCountT s₁ s₂ s₃ N) = M3_0 N := by
  simp only [ternaryCountT, M3_0,
    Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)),
    Finset.sum_singleton, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  have ha := muInd_sum_three a
  have hb := muInd_sum_three b
  have hc := muInd_sum_three (N - a - b)
  calc
    _ = (muInd (-1) a + muInd 0 a + muInd 1 a) *
        (muInd (-1) b + muInd 0 b + muInd 1 b) *
        (muInd (-1) (N - a - b) + muInd 0 (N - a - b) + muInd 1 (N - a - b)) := by ring
    _ = 1 := by rw [ha, hb, hc]; ring

/-- Exact expansion of `8 * T_{s₁, s₂, s₃}(N)` for all `8` nonzero sign triples `sᵢ ∈ {-1, 1}`
into the pure ternary squarefree main term `M3_3(N)` plus `μ`-oscillating correlation sums. -/
theorem eight_mul_ternaryCountT_nonzero {s₁ s₂ s₃ : ℤ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) (hs₃ : s₃ = 1 ∨ s₃ = -1) (N : ℕ) :
    8 * ternaryCountT s₁ s₂ s₃ N =
      M3_3 N +
      ∑ a ∈ Finset.Icc 1 (N - 1), ∑ b ∈ Finset.Icc 1 (N - 1 - a),
        (s₁ * (moebius a * moebius b ^ 2 * moebius (N - a - b) ^ 2) +
         s₂ * (moebius a ^ 2 * moebius b * moebius (N - a - b) ^ 2) +
         s₃ * (moebius a ^ 2 * moebius b ^ 2 * moebius (N - a - b)) +
         s₁ * s₂ * (moebius a * moebius b * moebius (N - a - b) ^ 2) +
         s₁ * s₃ * (moebius a * moebius b ^ 2 * moebius (N - a - b)) +
         s₂ * s₃ * (moebius a ^ 2 * moebius b * moebius (N - a - b)) +
         s₁ * s₂ * s₃ * (moebius a * moebius b * moebius (N - a - b))) := by
  unfold ternaryCountT M3_3
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have h1 := two_mul_muInd_unit hs₁ a
  have h2 := two_mul_muInd_unit hs₂ b
  have h3 := two_mul_muInd_unit hs₃ (N - a - b)
  calc
    8 * (muInd s₁ a * muInd s₂ b * muInd s₃ (N - a - b))
      = (2 * muInd s₁ a) * (2 * muInd s₂ b) * (2 * muInd s₃ (N - a - b)) := by ring
    _ = _ := by rw [h1, h2, h3]; ring

/-! ### Part 2: Complete Global Classification of ALL 19 Zero-Containing Ternary Möbius Patterns -/

/-- Existential ternary Möbius sign-pattern predicate. -/
def HasTernaryMoebius (s₁ s₂ s₃ : ℤ) (N : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = N ∧
    moebius a = s₁ ∧ moebius b = s₂ ∧ moebius c = s₃

theorem HasTernaryMoebius.perm12 {s₁ s₂ s₃ : ℤ} {N : ℕ} (h : HasTernaryMoebius s₁ s₂ s₃ N) :
    HasTernaryMoebius s₂ s₁ s₃ N := by
  rcases h with ⟨a, b, c, ha, hb, hc, habc, h1, h2, h3⟩
  exact ⟨b, a, c, hb, ha, hc, by omega, h2, h1, h3⟩

theorem HasTernaryMoebius.perm23 {s₁ s₂ s₃ : ℤ} {N : ℕ} (h : HasTernaryMoebius s₁ s₂ s₃ N) :
    HasTernaryMoebius s₁ s₃ s₂ N := by
  rcases h with ⟨a, b, c, ha, hb, hc, habc, h1, h2, h3⟩
  exact ⟨a, c, b, ha, hc, hb, by omega, h1, h3, h2⟩

/-- Computable ternary pattern search on `[3, 120]`. -/
def checkTernaryMu (s₁ s₂ s₃ : ℤ) (N : ℕ) : Bool :=
  (List.range (N - 2)).any (fun i =>
    let a := i + 1
    (List.range (N - 1 - a)).any (fun j =>
      let b := j + 1
      decide (mu120 a = s₁ ∧ mu120 b = s₂ ∧ mu120 (N - a - b) = s₃)))

theorem checkTernaryMu_iff {s₁ s₂ s₃ : ℤ} {N : ℕ} (hN3 : 3 ≤ N) (hN120 : N ≤ 120) :
    checkTernaryMu s₁ s₂ s₃ N = true ↔ HasTernaryMoebius s₁ s₂ s₃ N := by
  unfold checkTernaryMu HasTernaryMoebius
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, j, hj, h1, h2, h3⟩
    refine ⟨i + 1, j + 1, N - (i + 1) - (j + 1), by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · rw [← mu120_eq_moebius (by omega) (by omega)]; exact h1
    · rw [← mu120_eq_moebius (by omega) (by omega)]; exact h2
    · rw [← mu120_eq_moebius (by omega) (by omega)]; exact h3
  · rintro ⟨a, b, c, ha, hb, hc, habc, h1, h2, h3⟩
    refine ⟨a - 1, by omega, b - 1, by omega, ?_, ?_, ?_⟩
    · rw [show a - 1 + 1 = a by omega, mu120_eq_moebius ha (by omega)]; exact h1
    · rw [show b - 1 + 1 = b by omega, mu120_eq_moebius hb (by omega)]; exact h2
    · rw [show N - (a - 1 + 1) - (b - 1 + 1) = c by omega, mu120_eq_moebius hc (by omega)]; exact h3

def excTernary000 : Finset ℕ := {3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 23}
def excTernary00m : Finset ℕ := {3, 4, 5, 6, 7, 8, 9, 12}
def excTernary00p : Finset ℕ := {3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 16, 20}
def excTernary0mm : Finset ℕ := {3, 4, 5, 6, 7}
def excTernary0mp : Finset ℕ := {3, 4, 5, 6, 9}
def excTernary0pp : Finset ℕ := {3, 4, 5, 7, 8, 9, 12, 13, 17}

private theorem small_ternary_cert :
    ((List.range 26).all (fun k =>
      let N := k + 3
      (checkTernaryMu 0 0 0 N == decide (N ∉ excTernary000)) &&
      (checkTernaryMu 0 0 (-1) N == decide (N ∉ excTernary00m)) &&
      (checkTernaryMu 0 0 1 N == decide (N ∉ excTernary00p)) &&
      (checkTernaryMu 0 (-1) (-1) N == decide (N ∉ excTernary0mm)) &&
      (checkTernaryMu 0 (-1) 1 N == decide (N ∉ excTernary0mp)) &&
      (checkTernaryMu 0 1 1 N == decide (N ∉ excTernary0pp)))) = true := by
  decide

private theorem moebius_val_1 : moebius 1 = 1 := by simp
private theorem moebius_val_2 : moebius 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
private theorem moebius_val_3 : moebius 3 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_three
private theorem moebius_val_5 : moebius 5 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
private theorem moebius_val_6 : moebius 6 = 1 := by rw [← mu120_eq_moebius (by omega) (by omega)]; rfl
private theorem moebius_val_15 : moebius 15 = 1 := by rw [← mu120_eq_moebius (by omega) (by omega)]; rfl

/-- 1. Complete global classification of `(0, 0, 0)` for all `N ≥ 3`. -/
theorem ternary_moebius_zero_zero_zero_iff {N : ℕ} (hN : 3 ≤ N) :
    HasTernaryMoebius 0 0 0 N ↔ N ∉ excTernary000 := by
  by_cases hs : N ≤ 28
  · rw [← checkTernaryMu_iff hN (by omega)]
    have h := List.all_eq_true.mp small_ternary_cert (N - 3) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq, show N - 3 + 3 = N by omega] at h
    rw [h.1.1.1.1.1, decide_eq_true_eq]
  · have hnot : N ∉ excTernary000 := by
      simp only [excTernary000, Finset.mem_insert, Finset.mem_singleton]; omega
    refine ⟨fun _ => hnot, fun _ => ?_⟩
    have hpair : HasMoebiusPair 0 0 (N - 4) := (moebius_zero_zero_iff (by omega)).mpr (by
      simp only [zeroZeroExceptions, Finset.mem_insert, Finset.mem_singleton]; omega)
    rcases hpair with ⟨a, b, ha, hb, hab, hma, hmb⟩
    exact ⟨4, a, b, by omega, ha, hb, by omega, by simpa using moebius_mul_four_eq_zero 1, hma, hmb⟩

/-- 2. Complete global classification of `(0, 0, -1)` for all `N ≥ 3`. -/
theorem ternary_moebius_zero_zero_neg_iff {N : ℕ} (hN : 3 ≤ N) :
    HasTernaryMoebius 0 0 (-1) N ↔ N ∉ excTernary00m := by
  by_cases hs : N ≤ 28
  · rw [← checkTernaryMu_iff hN (by omega)]
    have h := List.all_eq_true.mp small_ternary_cert (N - 3) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq, show N - 3 + 3 = N by omega] at h
    rw [h.1.1.1.1.2, decide_eq_true_eq]
  · have hnot : N ∉ excTernary00m := by
      simp only [excTernary00m, Finset.mem_insert, Finset.mem_singleton]; omega
    refine ⟨fun _ => hnot, fun _ => ?_⟩
    have hpair : HasMoebiusPair 0 0 (N - 2) := (moebius_zero_zero_iff (by omega)).mpr (by
      simp only [zeroZeroExceptions, Finset.mem_insert, Finset.mem_singleton]; omega)
    rcases hpair with ⟨a, b, ha, hb, hab, hma, hmb⟩
    exact ⟨a, b, 2, ha, hb, by omega, by omega, hma, hmb, moebius_val_2⟩

/-- 3. Complete global classification of `(0, 0, +1)` for all `N ≥ 3`. -/
theorem ternary_moebius_zero_zero_pos_iff {N : ℕ} (hN : 3 ≤ N) :
    HasTernaryMoebius 0 0 1 N ↔ N ∉ excTernary00p := by
  by_cases hs : N ≤ 28
  · rw [← checkTernaryMu_iff hN (by omega)]
    have h := List.all_eq_true.mp small_ternary_cert (N - 3) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq, show N - 3 + 3 = N by omega] at h
    rw [h.1.1.1.2, decide_eq_true_eq]
  · have hnot : N ∉ excTernary00p := by
      simp only [excTernary00p, Finset.mem_insert, Finset.mem_singleton]; omega
    refine ⟨fun _ => hnot, fun _ => ?_⟩
    have hpair : HasMoebiusPair 0 0 (N - 1) := (moebius_zero_zero_iff (by omega)).mpr (by
      simp only [zeroZeroExceptions, Finset.mem_insert, Finset.mem_singleton]; omega)
    rcases hpair with ⟨a, b, ha, hb, hab, hma, hmb⟩
    exact ⟨a, b, 1, ha, hb, by omega, by omega, hma, hmb, moebius_val_1⟩

/-- 4. Complete global classification of `(0, -1, -1)` for all `N ≥ 3`. -/
theorem ternary_moebius_zero_neg_neg_iff {N : ℕ} (hN : 3 ≤ N) :
    HasTernaryMoebius 0 (-1) (-1) N ↔ N ∉ excTernary0mm := by
  by_cases hs : N ≤ 28
  · rw [← checkTernaryMu_iff hN (by omega)]
    have h := List.all_eq_true.mp small_ternary_cert (N - 3) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq, show N - 3 + 3 = N by omega] at h
    rw [h.1.1.2, decide_eq_true_eq]
  · have hnot : N ∉ excTernary0mm := by
      simp only [excTernary0mm, Finset.mem_insert, Finset.mem_singleton]; omega
    refine ⟨fun _ => hnot, fun _ => ?_⟩
    have hmod : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm
    · refine ⟨N - 4, 2, 2, by omega, by omega, by omega, by omega, ?_, moebius_val_2, moebius_val_2⟩
      rw [show N - 4 = 4 * ((N - 4) / 4) by omega]; exact moebius_mul_four_eq_zero _
    · refine ⟨N - 5, 2, 3, by omega, by omega, by omega, by omega, ?_, moebius_val_2, moebius_val_3⟩
      rw [show N - 5 = 4 * ((N - 5) / 4) by omega]; exact moebius_mul_four_eq_zero _
    · refine ⟨N - 6, 3, 3, by omega, by omega, by omega, by omega, ?_, moebius_val_3, moebius_val_3⟩
      rw [show N - 6 = 4 * ((N - 6) / 4) by omega]; exact moebius_mul_four_eq_zero _
    · refine ⟨N - 7, 2, 5, by omega, by omega, by omega, by omega, ?_, moebius_val_2, moebius_val_5⟩
      rw [show N - 7 = 4 * ((N - 7) / 4) by omega]; exact moebius_mul_four_eq_zero _

/-- 5. Complete global classification of `(0, -1, +1)` for all `N ≥ 3`. -/
theorem ternary_moebius_zero_neg_pos_iff {N : ℕ} (hN : 3 ≤ N) :
    HasTernaryMoebius 0 (-1) 1 N ↔ N ∉ excTernary0mp := by
  by_cases hs : N ≤ 28
  · rw [← checkTernaryMu_iff hN (by omega)]
    have h := List.all_eq_true.mp small_ternary_cert (N - 3) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq, show N - 3 + 3 = N by omega] at h
    rw [h.1.2, decide_eq_true_eq]
  · have hnot : N ∉ excTernary0mp := by
      simp only [excTernary0mp, Finset.mem_insert, Finset.mem_singleton]; omega
    refine ⟨fun _ => hnot, fun _ => ?_⟩
    have hmod : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm
    · refine ⟨N - 4, 3, 1, by omega, by omega, by omega, by omega, ?_, moebius_val_3, moebius_val_1⟩
      rw [show N - 4 = 4 * ((N - 4) / 4) by omega]; exact moebius_mul_four_eq_zero _
    · refine ⟨N - 9, 3, 6, by omega, by omega, by omega, by omega, ?_, moebius_val_3, moebius_val_6⟩
      rw [show N - 9 = 4 * ((N - 9) / 4) by omega]; exact moebius_mul_four_eq_zero _
    · refine ⟨N - 6, 5, 1, by omega, by omega, by omega, by omega, ?_, moebius_val_5, moebius_val_1⟩
      rw [show N - 6 = 4 * ((N - 6) / 4) by omega]; exact moebius_mul_four_eq_zero _
    · refine ⟨N - 3, 2, 1, by omega, by omega, by omega, by omega, ?_, moebius_val_2, moebius_val_1⟩
      rw [show N - 3 = 4 * ((N - 3) / 4) by omega]; exact moebius_mul_four_eq_zero _

/-- 6. Complete global classification of `(0, +1, +1)` for all `N ≥ 3`. -/
theorem ternary_moebius_zero_pos_pos_iff {N : ℕ} (hN : 3 ≤ N) :
    HasTernaryMoebius 0 1 1 N ↔ N ∉ excTernary0pp := by
  by_cases hs : N ≤ 28
  · rw [← checkTernaryMu_iff hN (by omega)]
    have h := List.all_eq_true.mp small_ternary_cert (N - 3) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq, show N - 3 + 3 = N by omega] at h
    rw [h.2, decide_eq_true_eq]
  · have hnot : N ∉ excTernary0pp := by
      simp only [excTernary0pp, Finset.mem_insert, Finset.mem_singleton]; omega
    refine ⟨fun _ => hnot, fun _ => ?_⟩
    have hmod : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm
    · refine ⟨N - 16, 1, 15, by omega, by omega, by omega, by omega, ?_, moebius_val_1, moebius_val_15⟩
      rw [show N - 16 = 4 * ((N - 16) / 4) by omega]; exact moebius_mul_four_eq_zero _
    · refine ⟨N - 21, 6, 15, by omega, by omega, by omega, by omega, ?_, moebius_val_6, moebius_val_15⟩
      rw [show N - 21 = 4 * ((N - 21) / 4) by omega]; exact moebius_mul_four_eq_zero _
    · refine ⟨N - 2, 1, 1, by omega, by omega, by omega, by omega, ?_, moebius_val_1, moebius_val_1⟩
      rw [show N - 2 = 4 * ((N - 2) / 4) by omega]; exact moebius_mul_four_eq_zero _
    · refine ⟨N - 7, 1, 6, by omega, by omega, by omega, by omega, ?_, moebius_val_1, moebius_val_6⟩
      rw [show N - 7 = 4 * ((N - 7) / 4) by omega]; exact moebius_mul_four_eq_zero _

/-- **Uniform Threshold Theorem (`all_19_zero_ternary_moebius_of_ge_24`)**:
For **every** integer `N ≥ 24` (optimal, since `N = 23` misses `(0, 0, 0)`), **all 19** ordered
zero-containing ternary Möbius patterns `(s₁, s₂, s₃) ∈ {-1, 0, 1}³` occur unconditionally. -/
theorem all_19_zero_ternary_moebius_of_ge_24 {N : ℕ} (hN : 24 ≤ N)
    {s₁ s₂ s₃ : ℤ}
    (hs₁ : s₁ = -1 ∨ s₁ = 0 ∨ s₁ = 1)
    (hs₂ : s₂ = -1 ∨ s₂ = 0 ∨ s₂ = 1)
    (hs₃ : s₃ = -1 ∨ s₃ = 0 ∨ s₃ = 1)
    (hzero : s₁ = 0 ∨ s₂ = 0 ∨ s₃ = 0) :
    HasTernaryMoebius s₁ s₂ s₃ N := by
  have h000 : HasTernaryMoebius 0 0 0 N := (ternary_moebius_zero_zero_zero_iff (by omega)).mpr (by
    simp only [excTernary000, Finset.mem_insert, Finset.mem_singleton]; omega)
  have h00m : HasTernaryMoebius 0 0 (-1) N := (ternary_moebius_zero_zero_neg_iff (by omega)).mpr (by
    simp only [excTernary00m, Finset.mem_insert, Finset.mem_singleton]; omega)
  have h00p : HasTernaryMoebius 0 0 1 N := (ternary_moebius_zero_zero_pos_iff (by omega)).mpr (by
    simp only [excTernary00p, Finset.mem_insert, Finset.mem_singleton]; omega)
  have h0mm : HasTernaryMoebius 0 (-1) (-1) N := (ternary_moebius_zero_neg_neg_iff (by omega)).mpr (by
    simp only [excTernary0mm, Finset.mem_insert, Finset.mem_singleton]; omega)
  have h0mp : HasTernaryMoebius 0 (-1) 1 N := (ternary_moebius_zero_neg_pos_iff (by omega)).mpr (by
    simp only [excTernary0mp, Finset.mem_insert, Finset.mem_singleton]; omega)
  have h0pp : HasTernaryMoebius 0 1 1 N := (ternary_moebius_zero_pos_pos_iff (by omega)).mpr (by
    simp only [excTernary0pp, Finset.mem_insert, Finset.mem_singleton]; omega)
  rcases hs₁ with rfl | rfl | rfl <;>
    rcases hs₂ with rfl | rfl | rfl <;>
    rcases hs₃ with rfl | rfl | rfl
  · simp at hzero
  · exact h0mm.perm12.perm23
  · simp at hzero
  · exact h0mm.perm12
  · exact h00m.perm23.perm12
  · exact h0mp.perm12
  · simp at hzero
  · exact h0mp.perm12.perm23
  · simp at hzero
  · exact h0mm
  · exact h00m.perm23
  · exact h0mp
  · exact h00m
  · exact h000
  · exact h00p
  · exact h0mp.perm23
  · exact h00p.perm23
  · exact h0pp
  · simp at hzero
  · exact h0mp.perm12.perm23.perm12
  · simp at hzero
  · exact h0mp.perm23.perm12
  · exact h00p.perm23.perm12
  · exact h0pp.perm12
  · simp at hzero
  · exact h0pp.perm12.perm23
  · simp at hzero

end GeneralizedGoldbach.Moebius
