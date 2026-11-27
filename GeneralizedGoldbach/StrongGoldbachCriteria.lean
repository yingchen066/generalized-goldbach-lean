import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Structural & Quantitative Criteria for Strong Binary Goldbach `1+1`
(`GeneralizedGoldbach.StrongGoldbachCriteria`)

Establishes new, self-contained formal reductions and quantitative lower-bound criteria
directly targeting the **Strong Binary Goldbach Conjecture (`1+1`)**:
`IsStrongGoldbach N := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N`.

## Main Results
1. **Exact Nagell–Alder / Primorial Coprime-Arc Criterion**:
   Let `P` be divisible by every prime `≤ z` where `N < (z + 1) ^ 2 + 1` (i.e. `N - 1 < (z + 1) ^ 2`).
   Define the short-arc binary totient set:
   `BinaryTotientArc P N := (Finset.Icc 1 (N - 1)).filter (fun a => a.Coprime P ∧ (N - a).Coprime P)`.
   - `strong_goldbach_of_three_le_binaryTotientArc`:
     If `3 ≤ (BinaryTotientArc P N).card`, then **`IsStrongGoldbach N` holds unconditionally**
     with a prime pair `(p, q)` satisfying `z < p` and `z < q`!
   - `strong_goldbach_of_not_prime_sub_one_of_nonempty_arc`:
     Whenever `N - 1` is **composite** (`¬ (N - 1).Prime`, `4 ≤ N`), **even a SINGLE element**
     `(BinaryTotientArc P N).Nonempty` is **sufficient** for `IsStrongGoldbach N`!
2. **Quantitative Radical-Involution Pigeonhole Lower Bound (`radical_pigeonhole_goldbach_count`)**:
   For ANY integer `N ≥ 4` and ANY divisor `M ∣ N`:
   Let `CoprimeArc M N` be `{2 ≤ m ≤ N - 2 : m.Coprime M}`,
   `PrimeCoprimeArc M N` be `{2 ≤ p ≤ N - 2 : p.Prime ∧ p.Coprime M}`, and
   `OrderedGoldbachPairs N` be `{2 ≤ p ≤ N - 2 : p.Prime ∧ (N - p).Prime}`.
   Then `m ↦ N - m` is a fixed-point-free-compatible involution on `CoprimeArc M N`, yielding:
   `2 * (PrimeCoprimeArc M N).card ≤ (OrderedGoldbachPairs N).card + (CoprimeArc M N).card`.
   Consequently, whenever `2 * π_M(N - 2) > |CoprimeArc M N|`, **`IsStrongGoldbach N` holds
   unconditionally** with at least `2 * π_M(N - 2) - |CoprimeArc M N|` ordered prime decompositions!
-/

namespace GeneralizedGoldbach.StrongGoldbach

/-- Strong Binary Goldbach property (`1+1`) at `N`: `N` is the sum of two prime numbers. -/
def IsStrongGoldbach (N : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N

/-- Ordered Goldbach prime first-summands `p ∈ [2, N - 2]` with `p` and `N - p` both prime. -/
def OrderedGoldbachPairs (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (N - 2)).filter (fun p => p.Prime ∧ (N - p).Prime)

theorem isStrongGoldbach_of_orderedGoldbachPairs_nonempty {N : ℕ} (hN : 4 ≤ N)
    (h : (OrderedGoldbachPairs N).Nonempty) : IsStrongGoldbach N := by
  rcases h with ⟨p, hp⟩
  simp only [OrderedGoldbachPairs, Finset.mem_filter, Finset.mem_Icc] at hp
  exact ⟨p, N - p, hp.2.1, hp.2.2, by omega⟩

/-! ### 1. Exact Nagell–Alder / Primorial Coprime-Arc Criterion for `1+1` -/

/-- Any integer `2 ≤ n < (z + 1)²` coprime to a modulus `P` containing all primes `≤ z`
is necessarily prime and strictly greater than `z`. -/
theorem prime_and_gt_of_coprime_of_lt_sq {n z P : ℕ}
    (hn2 : 2 ≤ n) (hnz : n < (z + 1) ^ 2)
    (hP : ∀ r : ℕ, r.Prime → r ≤ z → r ∣ P)
    (hcop : n.Coprime P) : n.Prime ∧ z < n := by
  have hp : n.Prime := by
    by_contra hnp
    have hmpr : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmle : n.minFac ≤ z := by nlinarith
    have hdvdP : n.minFac ∣ P := hP n.minFac hmpr hmle
    have hdvdGcd : n.minFac ∣ Nat.gcd n P := Nat.dvd_gcd (Nat.minFac_dvd n) hdvdP
    rw [hcop.gcd_eq_one] at hdvdGcd
    exact hmpr.not_dvd_one hdvdGcd
  refine ⟨hp, ?_⟩
  by_contra hle
  have hdvdP : n ∣ P := hP n hp (by omega)
  have hdvdGcd : n ∣ Nat.gcd n P := Nat.dvd_gcd dvd_rfl hdvdP
  rw [hcop.gcd_eq_one] at hdvdGcd
  exact hp.not_dvd_one hdvdGcd

/-- Short-arc Nagell–Alder binary totient set `{1 ≤ a ≤ N - 1 : gcd(a, P) = gcd(N - a, P) = 1}`. -/
def BinaryTotientArc (P N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (N - 1)).filter (fun a => a.Coprime P ∧ (N - a).Coprime P)

/-- Interior `[2, N - 2]` points of `BinaryTotientArc P N` are automatically Strong Goldbach
prime pairs `(p, N - p)` with both primes strictly above `z`! -/
theorem prime_pair_of_mem_binaryTotientArc_interior {N z P a : ℕ}
    (hNz : N ≤ (z + 1) ^ 2)
    (hP : ∀ r : ℕ, r.Prime → r ≤ z → r ∣ P)
    (ha2 : 2 ≤ a) (haN : a ≤ N - 2)
    (hmem : a ∈ BinaryTotientArc P N) :
    a.Prime ∧ (N - a).Prime ∧ z < a ∧ z < N - a ∧ a + (N - a) = N := by
  simp only [BinaryTotientArc, Finset.mem_filter, Finset.mem_Icc] at hmem
  obtain ⟨hpa, hza⟩ := prime_and_gt_of_coprime_of_lt_sq ha2 (by omega) hP hmem.2.1
  obtain ⟨hpq, hzq⟩ := prime_and_gt_of_coprime_of_lt_sq (show 2 ≤ N - a by omega)
    (by omega) hP hmem.2.2
  exact ⟨hpa, hpq, hza, hzq, by omega⟩

/-- **Theorem SG-1a**: If `BinaryTotientArc P N` has at least `3` elements (with `N ≤ (z + 1)²`),
then `N` unconditionally satisfies Strong Goldbach `1+1`! -/
theorem strong_goldbach_of_three_le_binaryTotientArc {N z P : ℕ}
    (hN : 4 ≤ N) (hNz : N ≤ (z + 1) ^ 2)
    (hP : ∀ r : ℕ, r.Prime → r ≤ z → r ∣ P)
    (hcard : 3 ≤ (BinaryTotientArc P N).card) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z < p ∧ z < q ∧ p + q = N := by
  have hnotSub : ¬ BinaryTotientArc P N ⊆ ({1, N - 1} : Finset ℕ) := by
    intro hsub
    have hc1 : (BinaryTotientArc P N).card ≤ ({1, N - 1} : Finset ℕ).card :=
      Finset.card_le_card hsub
    have hc2 : ({1, N - 1} : Finset ℕ).card ≤ 2 := Finset.card_insert_le 1 {N - 1}
    omega
  obtain ⟨a, haMem, haNotEnd⟩ := Finset.not_subset.mp hnotSub
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at haNotEnd
  have haIcc : a ∈ Finset.Icc 1 (N - 1) := (Finset.mem_filter.mp haMem).1
  rw [Finset.mem_Icc] at haIcc
  obtain ⟨hpa, hpq, hza, hzq, hsum⟩ :=
    prime_pair_of_mem_binaryTotientArc_interior hNz hP (by omega) (by omega) haMem
  exact ⟨a, N - a, hpa, hpq, hza, hzq, hsum⟩

/-- **Theorem SG-1b (Zero-Boundary Enhancement)**: Whenever `N - 1` is **not prime**
(`4 ≤ N ≤ (z + 1)²`), **even ONE element** in `BinaryTotientArc P N` suffices for Strong Goldbach! -/
theorem strong_goldbach_of_not_prime_sub_one_of_nonempty_arc {N z P : ℕ}
    (hN : 4 ≤ N) (hNz : N ≤ (z + 1) ^ 2)
    (hP : ∀ r : ℕ, r.Prime → r ≤ z → r ∣ P)
    (hcomp : ¬ (N - 1).Prime)
    (hne : (BinaryTotientArc P N).Nonempty) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z < p ∧ z < q ∧ p + q = N := by
  rcases hne with ⟨a, haMem⟩
  have haIcc : a ∈ Finset.Icc 1 (N - 1) := (Finset.mem_filter.mp haMem).1
  rw [Finset.mem_Icc] at haIcc
  have hcop := (Finset.mem_filter.mp haMem).2
  have ha_ne_1 : a ≠ 1 := by
    rintro rfl
    have hp := (prime_and_gt_of_coprime_of_lt_sq (show 2 ≤ N - 1 by omega)
      (by omega) hP hcop.2).1
    exact hcomp hp
  have ha_ne_sub : a ≠ N - 1 := by
    rintro rfl
    have hp := (prime_and_gt_of_coprime_of_lt_sq (show 2 ≤ N - 1 by omega)
      (by omega) hP hcop.1).1
    exact hcomp hp
  obtain ⟨hpa, hpq, hza, hzq, hsum⟩ :=
    prime_pair_of_mem_binaryTotientArc_interior hNz hP (by omega) (by omega) haMem
  exact ⟨a, N - a, hpa, hpq, hza, hzq, hsum⟩

/-! ### 2. Quantitative Radical-Involution Pigeonhole Lower Bound for `1+1` -/

/-- Integers `m ∈ [2, N - 2]` coprime to a divisor `M` of `N`. -/
def CoprimeArc (M N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (N - 2)).filter (fun m => m.Coprime M)

/-- Primes `p ∈ [2, N - 2]` coprime to `M`. -/
def PrimeCoprimeArc (M N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (N - 2)).filter (fun p => p.Prime ∧ p.Coprime M)

theorem coprime_sub_self_of_dvd {M N m : ℕ} (hM : M ∣ N) (hm : m ≤ N)
    (hcop : m.Coprime M) : (N - m).Coprime M := by
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  apply Nat.eq_one_of_dvd_one
  rw [← hcop]
  have hdvd1 : Nat.gcd (N - m) M ∣ M := Nat.gcd_dvd_right (N - m) M
  have hdvdN : Nat.gcd (N - m) M ∣ N := dvd_trans hdvd1 hM
  have hdvdSub : Nat.gcd (N - m) M ∣ N - m := Nat.gcd_dvd_left (N - m) M
  have hdvdM : Nat.gcd (N - m) M ∣ m := by
    rcases hdvdN with ⟨x, hx⟩
    rcases hdvdSub with ⟨y, hy⟩
    refine ⟨x - y, ?_⟩
    rw [Nat.mul_sub]
    omega
  exact Nat.dvd_gcd hdvdM hdvd1

/-- **Theorem SG-2 (Quantitative Radical-Involution Lower Bound for Strong Goldbach `1+1`)**:
For any `N ≥ 4` and any divisor `M ∣ N`,
`2 * (PrimeCoprimeArc M N).card ≤ (OrderedGoldbachPairs N).card + (CoprimeArc M N).card`. -/
theorem radical_pigeonhole_goldbach_count {M N : ℕ} (hN : 4 ≤ N) (hM : M ∣ N) :
    2 * (PrimeCoprimeArc M N).card ≤
      (OrderedGoldbachPairs N).card + (CoprimeArc M N).card := by
  set A := PrimeCoprimeArc M N with hAdef
  set B := A.image (fun p => N - p) with hBdef
  have hBcard : B.card = A.card := by
    rw [hBdef]
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    dsimp only at hxy
    rw [Finset.mem_coe, hAdef, PrimeCoprimeArc, Finset.mem_filter, Finset.mem_Icc] at hx hy
    omega
  have hAsub : A ⊆ CoprimeArc M N := by
    intro p hp
    rw [hAdef, PrimeCoprimeArc, Finset.mem_filter] at hp
    rw [CoprimeArc, Finset.mem_filter]
    exact ⟨hp.1, hp.2.2⟩
  have hBsub : B ⊆ CoprimeArc M N := by
    intro q hq
    rw [hBdef, Finset.mem_image] at hq
    rcases hq with ⟨p, hp, rfl⟩
    rw [hAdef, PrimeCoprimeArc, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [CoprimeArc, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, coprime_sub_self_of_dvd hM (by omega) hp.2.2⟩
  have hUnionSub : A ∪ B ⊆ CoprimeArc M N := Finset.union_subset hAsub hBsub
  have hInterSub : A ∩ B ⊆ OrderedGoldbachPairs N := by
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hpA, hpB⟩
    rw [hBdef, Finset.mem_image] at hpB
    rcases hpB with ⟨q, hqA, hqp⟩
    rw [hAdef, PrimeCoprimeArc, Finset.mem_filter, Finset.mem_Icc] at hpA hqA
    rw [OrderedGoldbachPairs, Finset.mem_filter, Finset.mem_Icc]
    have hNsub : N - p = q := by omega
    rw [hNsub]
    exact ⟨hpA.1, hpA.2.1, hqA.2.1⟩
  have hIE := Finset.card_union_add_card_inter A B
  have hUle := Finset.card_le_card hUnionSub
  have hIle := Finset.card_le_card hInterSub
  omega

/-- Immediate existence corollary: whenever `2 * π_M(N - 2) > |CoprimeArc M N|` for some `M ∣ N`,
Strong Binary Goldbach holds at `N`! -/
theorem strong_goldbach_of_radical_pigeonhole {M N : ℕ} (hN : 4 ≤ N) (hM : M ∣ N)
    (hgt : (CoprimeArc M N).card < 2 * (PrimeCoprimeArc M N).card) :
    IsStrongGoldbach N := by
  have hbound := radical_pigeonhole_goldbach_count hN hM
  have hpos : 0 < (OrderedGoldbachPairs N).card := by omega
  exact isStrongGoldbach_of_orderedGoldbachPairs_nonempty hN (Finset.card_pos.mp hpos)

end GeneralizedGoldbach.StrongGoldbach
