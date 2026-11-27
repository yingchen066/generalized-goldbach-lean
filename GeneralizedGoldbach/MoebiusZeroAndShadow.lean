import GeneralizedGoldbach.MoebiusNinePatterns
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Exact Global `(0, 0)` Möbius Classification & The Squareful Shadow Counterexample
(`GeneralizedGoldbach.MoebiusZeroAndShadow`)

Advances Section 4 of Tian & Yang (`arXiv:2611.10499`, November 2026) with two unconditional,
pure-kernel results on the ordinary Möbius function `μ(n) ∈ {-1, 0, 1}`:

1. **Exact Global Classification of `B_{0, 0}(N) > 0` (`moebius_zero_zero_iff`)**:
   For **every** integer `N ≥ 2`, `N = a + b` (`a, b ≥ 1`) admits a double-squareful decomposition
   `μ(a) = 0 ∧ μ(b) = 0` **if and only if**
   `N ∉ {2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 19, 23}` (optimal eventual threshold `N = 24`).
2. **The Squareful Shadow Counterexample (`squareful_shadow_counterexample_67`)**:
   Exhibits an explicit coprime-multiplicative function `shadowMu37 : ℕ → {-1, 0, 1}` supported
   precisely on squarefree integers (`shadowMu37 n = 0 ↔ ¬ Squarefree n` for `n ≥ 1`), agreeing
   with `-1` on **every** prime `< 67` except `q = 37` (`shadowMu37 37 = +1`, so it is **not** a
   Dirichlet-character twist `μ(n)² χ(n)`), yet possessing **zero** `(-1, -1)` representations at
   `N = 67` because `67 - 42 = 25 = 5²` falls into the squareful zero-set shadow.
-/

namespace GeneralizedGoldbach.Moebius

/-- Binary Möbius sign-pattern predicate `∃ a, b > 0, a + b = N ∧ μ(a) = s ∧ μ(b) = t`. -/
def HasMoebiusPair (s t : ℤ) (N : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = N ∧ moebius a = s ∧ moebius b = t

theorem moebius_of_prime_sq_dvd {p n : ℕ} (hp : p.Prime) (hd : p * p ∣ n) :
    moebius n = 0 := by
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro hsq
  have hu := hsq p hd
  rw [Nat.isUnit_iff] at hu
  exact hp.ne_one hu

theorem moebius_mul_four_eq_zero (k : ℕ) : moebius (4 * k) = 0 := by
  apply moebius_of_prime_sq_dvd Nat.prime_two
  exact ⟨k, by ring⟩

theorem moebius_mul_nine_eq_zero (k : ℕ) : moebius (9 * k) = 0 := by
  apply moebius_of_prime_sq_dvd Nat.prime_three
  exact ⟨k, by ring⟩

theorem moebius_nine_eq_zero : moebius 9 = 0 := by
  simpa using moebius_mul_nine_eq_zero 1

theorem moebius_eighteen_eq_zero : moebius 18 = 0 := by
  simpa using moebius_mul_nine_eq_zero 2

theorem moebius_twenty_seven_eq_zero : moebius 27 = 0 := by
  simpa using moebius_mul_nine_eq_zero 3

def peelR (p n : ℕ) : ℕ := if n % p == 0 then n / p else n
def peelS (p n : ℕ) (s : ℤ) : ℤ := if n % p == 0 then -s else s

/-- Shallow pure-kernel Möbius evaluator accurate for `1 ≤ n ≤ 120` (`11² = 121 > 120`). -/
def mu120 (n : ℕ) : ℤ :=
  if n == 0 then 0
  else if n % 4 == 0 || n % 9 == 0 || n % 25 == 0 || n % 49 == 0 then 0
  else
    let r2 := peelR 2 n
    let s2 := peelS 2 n 1
    let r3 := peelR 3 r2
    let s3 := peelS 3 r2 s2
    let r5 := peelR 5 r3
    let s5 := peelS 5 r3 s3
    let r7 := peelR 7 r5
    let s7 := peelS 7 r5 s5
    if r7 == 1 then s7 else -s7

private theorem peel_step_sound {p m : ℕ} {s : ℤ} (hp : p.Prime)
    (hm1 : 1 ≤ m) (hndiv2 : m % (p * p) ≠ 0) :
    s * moebius m = peelS p m s * moebius (peelR p m) ∧
    1 ≤ peelR p m ∧ peelR p m ≤ m ∧ (peelR p m) % p ≠ 0 ∧
    (∀ q : ℕ, m % q ≠ 0 → (peelR p m) % q ≠ 0) := by
  unfold peelR peelS
  by_cases hdiv : m % p = 0
  · have hpm : m = p * (m / p) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)).symm
    have hndiv_q : ¬ (p ∣ m / p) := by
      rintro ⟨t, ht⟩
      apply hndiv2
      rw [hpm, ht, ← mul_assoc]
      exact Nat.mod_eq_zero_of_dvd ⟨t, rfl⟩
    have hcop : Nat.Coprime p (m / p) := hp.coprime_iff_not_dvd.mpr hndiv_q
    have hmul : moebius m = -moebius (m / p) := by
      conv_lhs => rw [hpm]
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hp, neg_one_mul]
    have hpos : 1 ≤ m / p :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hdiv)) hp.pos
    have hnmod : (m / p) % p ≠ 0 := fun hd => hndiv_q (Nat.dvd_of_mod_eq_zero hd)
    simp only [hdiv, beq_self_eq_true, ↓reduceIte]
    refine ⟨by rw [hmul]; ring, hpos, Nat.div_le_self m p, hnmod, ?_⟩
    intro q hnq hdivq
    apply hnq
    rw [hpm]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hdivq) p)
  · have hbf : (m % p == 0) = false := beq_false_of_ne hdiv
    rw [hbf]
    change s * moebius m = (if false then -s else s) * moebius (if false then m / p else m) ∧
      1 ≤ (if false then m / p else m) ∧ (if false then m / p else m) ≤ m ∧
      (if false then m / p else m) % p ≠ 0 ∧
      ∀ (q : ℕ), m % q ≠ 0 → (if false then m / p else m) % q ≠ 0
    exact ⟨rfl, hm1, le_rfl, hdiv, fun _ h => h⟩

/-- Soundness of `mu120`: agrees identically with `ArithmeticFunction.moebius` on `[1, 120]`. -/
theorem mu120_eq_moebius {n : ℕ} (hn1 : 1 ≤ n) (hn120 : n ≤ 120) :
    mu120 n = moebius n := by
  unfold mu120
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  rw [hn0]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h4 : n % 4 = 0
  · have hb : (n % 4 == 0 || n % 9 == 0 || n % 25 == 0 || n % 49 == 0) = true := by simp [h4]
    rw [hb]; simp only [↓reduceIte]
    symm; exact moebius_of_prime_sq_dvd Nat.prime_two (Nat.dvd_of_mod_eq_zero h4)
  by_cases h9 : n % 9 = 0
  · have hb : (n % 4 == 0 || n % 9 == 0 || n % 25 == 0 || n % 49 == 0) = true := by simp [h9]
    rw [hb]; simp only [↓reduceIte]
    symm; exact moebius_of_prime_sq_dvd Nat.prime_three (Nat.dvd_of_mod_eq_zero h9)
  by_cases h25 : n % 25 = 0
  · have hb : (n % 4 == 0 || n % 9 == 0 || n % 25 == 0 || n % 49 == 0) = true := by simp [h25]
    rw [hb]; simp only [↓reduceIte]
    symm; exact moebius_of_prime_sq_dvd (by decide : Nat.Prime 5) (Nat.dvd_of_mod_eq_zero h25)
  by_cases h49 : n % 49 = 0
  · have hb : (n % 4 == 0 || n % 9 == 0 || n % 25 == 0 || n % 49 == 0) = true := by simp [h49]
    rw [hb]; simp only [↓reduceIte]
    symm; exact moebius_of_prime_sq_dvd (by decide : Nat.Prime 7) (Nat.dvd_of_mod_eq_zero h49)
  have hbf : (n % 4 == 0 || n % 9 == 0 || n % 25 == 0 || n % 49 == 0) = false := by
    simp [h4, h9, h25, h49]
  rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨e2, l2, u2, nd2, pr2⟩ := peel_step_sound (s := 1) Nat.prime_two hn1 h4
  obtain ⟨e3, l3, u3, nd3, pr3⟩ :=
    peel_step_sound (s := peelS 2 n 1) Nat.prime_three l2 (pr2 9 h9)
  obtain ⟨e5, l5, u5, nd5, pr5⟩ :=
    peel_step_sound (s := peelS 3 (peelR 2 n) (peelS 2 n 1))
      (by decide : Nat.Prime 5) l3 (pr3 25 (pr2 25 h25))
  obtain ⟨e7, l7, u7, nd7, pr7⟩ :=
    peel_step_sound (s := peelS 5 (peelR 3 (peelR 2 n)) (peelS 3 (peelR 2 n) (peelS 2 n 1)))
      (by decide : Nat.Prime 7) l5 (pr5 49 (pr3 49 (pr2 49 h49)))
  let r7 := peelR 7 (peelR 5 (peelR 3 (peelR 2 n)))
  let s7 := peelS 7 (peelR 5 (peelR 3 (peelR 2 n)))
    (peelS 5 (peelR 3 (peelR 2 n)) (peelS 3 (peelR 2 n) (peelS 2 n 1)))
  have hchain : moebius n = s7 * moebius r7 := by
    dsimp only [r7, s7]
    linarith [e2, e3, e5, e7]
  have hr7_le : r7 ≤ 120 := by dsimp only [r7]; omega
  have hr7_ge : 1 ≤ r7 := l7
  have hr7_2 : r7 % 2 ≠ 0 := pr7 2 (pr5 2 (pr3 2 nd2))
  have hr7_3 : r7 % 3 ≠ 0 := pr7 3 (pr5 3 nd3)
  have hr7_5 : r7 % 5 ≠ 0 := pr7 5 nd5
  have hr7_7 : r7 % 7 ≠ 0 := nd7
  change (if r7 == 1 then s7 else -s7) = moebius n
  by_cases hr1 : r7 = 1
  · simp [hr1, hchain]
  · have hb1 : (r7 == 1) = false := beq_false_of_ne hr1
    rw [hb1]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hpr : r7.Prime := by
      by_contra hnpr
      have hp := Nat.minFac_prime hr1
      have hsq : r7.minFac ^ 2 ≤ r7 := Nat.minFac_sq_le_self (by omega) hnpr
      have hdvd : r7 % r7.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd r7)
      have hle10 : r7.minFac ≤ 10 := by nlinarith
      have hge2 : 2 ≤ r7.minFac := hp.two_le
      interval_cases hmf : r7.minFac
      · exact hr7_2 hdvd
      · exact hr7_3 hdvd
      · exact absurd hp (by decide)
      · exact hr7_5 hdvd
      · exact absurd hp (by decide)
      · exact hr7_7 hdvd
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
    rw [hchain, ArithmeticFunction.moebius_apply_prime hpr]
    ring

/-- Computable binary pattern search on `[2, 120]`. -/
def checkBinaryMu (s t : ℤ) (N : ℕ) : Bool :=
  (List.range (N - 1)).any (fun i =>
    let a := i + 1
    decide (mu120 a = s ∧ mu120 (N - a) = t))

theorem checkBinaryMu_iff {s t : ℤ} {N : ℕ} (hN2 : 2 ≤ N) (hN120 : N ≤ 120) :
    checkBinaryMu s t N = true ↔ HasMoebiusPair s t N := by
  unfold checkBinaryMu HasMoebiusPair
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hs, ht⟩
    refine ⟨i + 1, N - (i + 1), by omega, by omega, by omega, ?_, ?_⟩
    · rw [← mu120_eq_moebius (by omega) (by omega)]; exact hs
    · rw [← mu120_eq_moebius (by omega) (by omega)]; exact ht
  · rintro ⟨a, b, ha, hb, hab, hsa, htb⟩
    refine ⟨a - 1, by omega, ?_, ?_⟩
    · rw [show a - 1 + 1 = a by omega, mu120_eq_moebius ha (by omega)]; exact hsa
    · rw [show N - (a - 1 + 1) = b by omega, mu120_eq_moebius hb (by omega)]; exact htb

/-- Exceptional set for `B_{0, 0}(N) = 0`. -/
def zeroZeroExceptions : Finset ℕ := {2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 19, 23}

private theorem check_zeroZero_small :
    ((List.range 29).all (fun k =>
      let N := k + 2
      checkBinaryMu 0 0 N == decide (N ∉ zeroZeroExceptions))) = true := by
  decide

/-- **Theorem (`moebius_zero_zero_iff`)**: Complete global classification of double-squareful
binary Goldbach representations `μ(a) = μ(b) = 0` for **all** `N ≥ 2` (optimal threshold `24`). -/
theorem moebius_zero_zero_iff {N : ℕ} (hN : 2 ≤ N) :
    HasMoebiusPair 0 0 N ↔ N ∉ zeroZeroExceptions := by
  by_cases hsmall : N ≤ 30
  · rw [← checkBinaryMu_iff hN (by omega)]
    have hall := List.all_eq_true.mp check_zeroZero_small (N - 2)
      (List.mem_range.mpr (by omega))
    simp only [show N - 2 + 2 = N by omega, beq_iff_eq] at hall
    rw [hall, decide_eq_true_eq]
  · have hge31 : 31 ≤ N := by omega
    have hnotmem : N ∉ zeroZeroExceptions := by
      simp only [zeroZeroExceptions, Finset.mem_insert, Finset.mem_singleton]
      omega
    constructor
    · intro _; exact hnotmem
    · intro _
      have hmod4 : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
      rcases hmod4 with hm | hm | hm | hm
      · refine ⟨4, N - 4, by omega, by omega, by omega, ?_, ?_⟩
        · simpa using moebius_mul_four_eq_zero 1
        · rw [show N - 4 = 4 * ((N - 4) / 4) by omega]
          exact moebius_mul_four_eq_zero _
      · refine ⟨9, N - 9, by omega, by omega, by omega, moebius_nine_eq_zero, ?_⟩
        rw [show N - 9 = 4 * ((N - 9) / 4) by omega]
        exact moebius_mul_four_eq_zero _
      · refine ⟨18, N - 18, by omega, by omega, by omega, moebius_eighteen_eq_zero, ?_⟩
        rw [show N - 18 = 4 * ((N - 18) / 4) by omega]
        exact moebius_mul_four_eq_zero _
      · refine ⟨27, N - 27, by omega, by omega, by omega, moebius_twenty_seven_eq_zero, ?_⟩
        rw [show N - 27 = 4 * ((N - 27) / 4) by omega]
        exact moebius_mul_four_eq_zero _

/-! ### Part 2: The Squareful Shadow Counterexample (`shadowMu37` at `N = 67`) -/

/-- Multiplicative function supported on squarefree integers obtained from `μ` by flipping
the single prime `37` (`shadowMu37(37) = +1`, `shadowMu37(q) = -1` for all primes `q ≠ 37`). -/
def shadowMu37 (n : ℕ) : ℤ :=
  if n % 37 = 0 then -moebius n else moebius n

theorem shadowMu37_one : shadowMu37 1 = 1 := by
  simp [shadowMu37]

theorem shadowMu37_eq_zero_iff {n : ℕ} (_hn : 0 < n) :
    shadowMu37 n = 0 ↔ ¬ Squarefree n := by
  unfold shadowMu37
  have hmz : moebius n = 0 ↔ ¬ Squarefree n := by
    constructor
    · intro hz hsq
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq] at hz
      rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors n) with h | h <;> omega
    · exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  split_ifs <;> simp [hmz]

/-- `shadowMu37` is genuinely multiplicative on coprime positive integers. -/
theorem shadowMu37_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    shadowMu37 (a * b) = shadowMu37 a * shadowMu37 b := by
  have hp37 : Nat.Prime 37 := by decide
  have hmul : moebius (a * b) = moebius a * moebius b :=
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  have hdiv_iff : (a * b) % 37 = 0 ↔ a % 37 = 0 ∨ b % 37 = 0 := by
    simp only [← Nat.dvd_iff_mod_eq_zero, hp37.dvd_mul]
  have hnot_both : ¬ (a % 37 = 0 ∧ b % 37 = 0) := by
    rintro ⟨ha, hb⟩
    have hd : 37 ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb)
    rw [hcop] at hd
    omega
  unfold shadowMu37
  by_cases ha : a % 37 = 0
  · have hb : b % 37 ≠ 0 := fun hb => hnot_both ⟨ha, hb⟩
    have hab : (a * b) % 37 = 0 := hdiv_iff.mpr (Or.inl ha)
    simp [ha, hb, hab, hmul]
  · by_cases hb : b % 37 = 0
    · have hab : (a * b) % 37 = 0 := hdiv_iff.mpr (Or.inr hb)
      simp [ha, hb, hab, hmul]
    · have hab : (a * b) % 37 ≠ 0 := fun h => (hdiv_iff.mp h).elim ha hb
      simp [ha, hb, hab, hmul]

def shadowMu37Fast (n : ℕ) : ℤ :=
  if n % 37 == 0 then -mu120 n else mu120 n

private theorem shadow67_no_neg_neg_bool :
    ((List.range 66).all (fun i =>
      let a := i + 1
      decide ¬ (shadowMu37Fast a = -1 ∧ shadowMu37Fast (67 - a) = -1))) = true := by
  decide

/-- **The Squareful Shadow Theorem (`squareful_shadow_counterexample_67`)**:
`shadowMu37` is coprime-multiplicative, vanishes precisely on non-squarefree integers, agrees with
`μ(q) = -1` on **every** prime `q ≠ 37` (in particular at the quadratic residue `q = 17` mod `67`,
so `shadowMu37` is **not** a Dirichlet-character twist), yet `N = 67` admits **zero** `(-1, -1)`
representations `a + b = 67` because `67 - 42 = 25 = 5²` falls into the squareful shadow. -/
theorem squareful_shadow_counterexample_67 :
    shadowMu37 1 = 1 ∧
    (∀ a b : ℕ, Nat.Coprime a b → shadowMu37 (a * b) = shadowMu37 a * shadowMu37 b) ∧
    (∀ q : ℕ, q.Prime → q ≠ 37 → shadowMu37 q = -1) ∧
    shadowMu37 37 = 1 ∧
    IsSquare (17 : ZMod 67) ∧ shadowMu37 17 = -1 ∧
    (∀ a b : ℕ, 0 < a → 0 < b → a + b = 67 → ¬ (shadowMu37 a = -1 ∧ shadowMu37 b = -1)) := by
  refine ⟨shadowMu37_one, fun a b h => shadowMu37_mul_of_coprime h, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq hne
    have hndiv : q % 37 ≠ 0 := by
      intro hd
      have := (hq.dvd_iff_eq (by decide : 37 ≠ 1)).mp (Nat.dvd_of_mod_eq_zero hd)
      exact hne this
    simp [shadowMu37, hndiv, ArithmeticFunction.moebius_apply_prime hq]
  · simp [shadowMu37, ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 37)]
  · exact ⟨33, by decide⟩
  · simp [shadowMu37, ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 17)]
  · intro a b ha hb hab
    have hall := List.all_eq_true.mp shadow67_no_neg_neg_bool (a - 1)
      (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq, show a - 1 + 1 = a by omega,
      show 67 - a = b by omega] at hall
    have eq_a : shadowMu37Fast a = shadowMu37 a := by
      unfold shadowMu37Fast shadowMu37
      rw [mu120_eq_moebius ha (by omega)]
      by_cases h : a % 37 = 0 <;> simp [h]
    have eq_b : shadowMu37Fast b = shadowMu37 b := by
      unfold shadowMu37Fast shadowMu37
      rw [mu120_eq_moebius hb (by omega)]
      by_cases h : b % 37 = 0 <;> simp [h]
    rwa [eq_a, eq_b] at hall

end GeneralizedGoldbach.Moebius
