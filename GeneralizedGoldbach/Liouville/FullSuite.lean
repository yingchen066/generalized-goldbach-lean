import GeneralizedGoldbach.Liouville.Symmetry
import GeneralizedGoldbach.Liouville.Descent
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Tactic.IntervalCases

/-!
# Complete Unconditional Liouville–Goldbach Theorem Suite (`GeneralizedGoldbach.Liouville.FullSuite`)

Formalizes all three unconditional theorems of Section 2 of the monograph:
1. **Theorem 2.1 (`liouville_goldbach_even_neg_neg`)**:
   Every even integer `N > 2` satisfies `N = a + b` with `λ(a) = -1` and `λ(b) = -1`
   (together with **Theorem 2.1'** `two_mul_prime_pos_pos`).
2. **Theorem 2.2 (`liouville_goldbach_even_pos_pos_iff`)**:
   An even integer `N ≥ 2` admits `N = a + b` with `λ(a) = +1` and `λ(b) = +1`
   **if and only if** `N ≠ 4 ∧ N ≠ 6`.
3. **Theorem 2.3 (`liouville_goldbach_mixed_signs_iff`)**:
   An arbitrary integer `N ≥ 2` (even OR odd!) admits `N = a + b` with `λ(a) = +1` and `λ(b) = -1`
   **if and only if** `N ≠ 2 ∧ N ≠ 5 ∧ N ≠ 10`.
-/

namespace GeneralizedGoldbach.Liouville

abbrev liouville := ArithmeticFunction.liouville

theorem liouville_sign {n : ℕ} (hn : 0 < n) : liouville n = 1 ∨ liouville n = -1 := by
  rw [ArithmeticFunction.liouville_apply (Nat.ne_of_gt hn)]
  exact neg_one_pow_eq_or ℤ _

theorem liouville_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [ArithmeticFunction.liouville_apply hp.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp]
  norm_num

/-- `HasLiouvillePair s t N` asserts `N = a + b` (`a, b > 0`) with `λ(a) = s` and `λ(b) = t`. -/
def HasLiouvillePair (s t : ℤ) (N : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = N ∧ liouville a = s ∧ liouville b = t

theorem HasLiouvillePair.symm {s t : ℤ} {N : ℕ} (h : HasLiouvillePair s t N) :
    HasLiouvillePair t s N := by
  rcases h with ⟨a, b, ha, hb, hab, hsa, htb⟩
  exact ⟨b, a, hb, ha, by omega, htb, hsa⟩

theorem HasLiouvillePair.scale {s t : ℤ} {N c : ℕ} (h : HasLiouvillePair s t N)
    (hc : 0 < c) : HasLiouvillePair (liouville c * s) (liouville c * t) (c * N) := by
  rcases h with ⟨a, b, ha, hb, hab, hsa, htb⟩
  refine ⟨c * a, c * b, Nat.mul_pos hc ha, Nat.mul_pos hc hb, ?_, ?_, ?_⟩
  · rw [← mul_add, hab]
  · rw [ArithmeticFunction.liouville_apply_mul, hsa]
  · rw [ArithmeticFunction.liouville_apply_mul, htb]

/-! ### Part 1: Theorem 2.1' (`two_mul_prime_pos_pos`) and Theorem 2.1 (`liouville_goldbach_even_neg_neg`) -/

/-- Theorem 2.1': For every prime `p > 3`, `2p = u + v` has a `(+1, +1)` Liouville representation. -/
theorem two_mul_prime_pos_pos {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    HasLiouvillePair 1 1 (2 * p) := by
  by_contra hmiss
  let : Fact p.Prime := ⟨hp⟩
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hpmod3 : p % 3 ≠ 0 := by
    intro hz
    have he := (hp.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  have H : LocalExclusionSigns p liouville := by
    refine ⟨fun _ hn _ => liouville_sign hn, ?_, ?_, ?_⟩
    · intro n _ _
      rw [ArithmeticFunction.liouville_apply_mul, liouville_prime Nat.prime_two, neg_one_mul]
    · intro n _ _
      rw [ArithmeticFunction.liouville_apply_mul, liouville_prime Nat.prime_three, neg_one_mul]
    · intro a b ha hb hab hs
      exact hmiss ⟨a, b, ha, hb, hab, hs.1, hs.2⟩
  let F := oddCompletion p liouville
  have hF0 : F 0 = 0 := oddCompletion_zero p liouville
  have hF1 : F 1 = 1 := oddCompletion_one (by omega) ArithmeticFunction.liouville_apply_one
  have hFneg : ∀ x, F (-x) = -F x := oddCompletion_neg hpodd
  have hFtwo : ∀ x, F (2 * x) = -F x := H.exact_mul_two hp3 hpodd hpmod3
  have hFthree : ∀ x, F (3 * x) = -F x := H.exact_mul_three hp3 hpodd hpmod3
  have hm1 : F (-1) = -1 := by simpa [hF1] using hFneg 1
  have h2 : F 2 = -1 := by simpa [hF1] using hFtwo 1
  have h3 : F 3 = -1 := by simpa [hF1] using hFthree 1
  have hsign : ∀ x : ZMod p, x ≠ 0 → F x = 1 ∨ F x = -1 := fun _ hx => oddCompletion_sign H hpodd hx
  have hFnz : ∀ x : ZMod p, x ≠ 0 → F x ≠ 0 := by
    intro x hx; rcases hsign x hx with hs | hs <;> omega
  have hmul := half_interval_extension p hp hp3 F hF0 hF1 hFnz
    (fun x => by simpa [hm1] using hFneg x)
    (fun x => by simpa [h2] using hFtwo x)
    (fun x => by simpa [h3] using hFthree x)
    (fun a b ha hb hab => by
      simpa only [Nat.cast_mul] using
        oddCompletion_short_mul ArithmeticFunction.liouville_apply_mul ha hb hab)
  have hsq1 : ∀ x : ZMod p, x ≠ 0 → IsSquare x → F x = 1 := by
    intro x hx ⟨y, hy⟩
    have hy0 : y ≠ 0 := by intro he; apply hx; simp [he] at hy ⊢; exact hy
    rw [hy, hmul y y]
    rcases hsign y hy0 with hs | hs <;> rw [hs] <;> norm_num
  have hp4 : p % 4 = 3 := by
    by_contra h
    have := hsq1 (-1) (neg_ne_zero.mpr one_ne_zero) (ZMod.exists_sq_eq_neg_one_iff.mpr h)
    omega
  obtain ⟨ℓ, hℓ, hℓhalf, hℓsq⟩ := exists_prime_qr_below_half_of_mod4_eq_3 hp hp3 hp4
  have hℓ0 : (ℓ : ZMod p) ≠ 0 := natCast_ne_zero_of_lt hℓ.pos (by omega)
  have hone := hsq1 ℓ hℓ0 hℓsq
  have hagree : F (ℓ : ZMod p) = liouville ℓ := oddCompletion_nat hℓ.pos hℓhalf
  rw [hagree, liouville_prime hℓ] at hone
  norm_num at hone

private theorem hasNegNeg_eight : HasLiouvillePair (-1) (-1) 8 :=
  ⟨3, 5, by omega, by omega, by omega, liouville_prime (by decide), liouville_prime (by decide)⟩

private theorem hasNegNeg_twelve : HasLiouvillePair (-1) (-1) 12 :=
  ⟨5, 7, by omega, by omega, by omega, liouville_prime (by decide), liouville_prime (by decide)⟩

private theorem hasNegNeg_eighteen : HasLiouvillePair (-1) (-1) 18 :=
  ⟨7, 11, by omega, by omega, by omega, liouville_prime (by decide), liouville_prime (by decide)⟩

private theorem hasNegNeg_of_large_prime_dvd {m p : ℕ}
    (hm : 0 < m) (hlamm : liouville m = 1) (hp : p.Prime) (hp3 : 3 < p) (hpdvd : p ∣ m) :
    HasLiouvillePair (-1) (-1) (2 * m) := by
  rcases hpdvd with ⟨c, rfl⟩
  have hc : 0 < c := Nat.pos_of_mul_pos_left hm
  have hlamc : liouville c = -1 := by
    rw [ArithmeticFunction.liouville_apply_mul, liouville_prime hp] at hlamm; linarith
  have hsc := (two_mul_prime_pos_pos hp hp3).scale hc
  rw [hlamc] at hsc
  convert hsc using 1
  · norm_num
  · norm_num
  · ring

/-- **Theorem 2.1**: Every even integer `N > 2` is the sum of two positive integers with `λ = -1`. -/
theorem liouville_goldbach_even_neg_neg {N : ℕ} (hEven : Even N) (hN : 2 < N) :
    HasLiouvillePair (-1) (-1) N := by
  rcases hEven with ⟨m, rfl⟩
  have hm : 1 < m := by omega
  suffices hgoal : HasLiouvillePair (-1) (-1) (2 * m) by simpa only [two_mul] using hgoal
  rcases liouville_sign (by omega : 0 < m) with hlamm | hlamm
  · obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    by_cases hpbig : 3 < p
    · exact hasNegNeg_of_large_prime_dvd (by omega) hlamm hp hpbig hpdiv
    rcases hpdiv with ⟨c, hmc⟩
    have hc : 0 < c := by nlinarith
    have hlamc : liouville c = -1 := by
      rw [hmc, ArithmeticFunction.liouville_apply_mul, liouville_prime hp] at hlamm; linarith
    have hc1 : c ≠ 1 := by
      intro heq; rw [heq, ArithmeticFunction.liouville_apply_one] at hlamc; norm_num at hlamc
    obtain ⟨q, hq, hqdiv⟩ := Nat.exists_prime_and_dvd hc1
    by_cases hqbig : 3 < q
    · exact hasNegNeg_of_large_prime_dvd (by omega) hlamm hq hqbig
        (dvd_trans hqdiv (by rw [hmc]; exact dvd_mul_left c p))
    rcases hqdiv with ⟨d, hcd⟩
    have hd : 0 < d := by nlinarith
    have hlamd : liouville d = 1 := by
      rw [hcd, ArithmeticFunction.liouville_apply_mul, liouville_prime hq] at hlamc; linarith
    have hp23 : p = 2 ∨ p = 3 := by have := hp.two_le; omega
    have hq23 : q = 2 ∨ q = 3 := by have := hq.two_le; omega
    have hbase : HasLiouvillePair (-1) (-1) (2 * (p * q)) := by
      rcases hp23 with rfl | rfl <;> rcases hq23 with rfl | rfl
      · exact hasNegNeg_eight
      · exact hasNegNeg_twelve
      · exact hasNegNeg_twelve
      · exact hasNegNeg_eighteen
    have hsc := hbase.scale hd
    rw [hlamd] at hsc
    convert hsc using 1
    · norm_num
    · norm_num
    · rw [hmc, hcd]; ring
  · exact ⟨m, m, by omega, by omega, by omega, hlamm, hlamm⟩

/-! ### Part 2: Theorem 2.2 (`liouville_goldbach_even_pos_pos_iff`) -/

/-- **Theorem 2.2**: For any even `N ≥ 2`, `HasLiouvillePair 1 1 N` holds iff `N ≠ 4 ∧ N ≠ 6`. -/
theorem liouville_goldbach_even_pos_pos_iff {N : ℕ} (hEven : Even N) (hN : 2 ≤ N) :
    HasLiouvillePair 1 1 N ↔ (N ≠ 4 ∧ N ≠ 6) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, hla, hlb⟩
    have h1 : liouville 1 = 1 := ArithmeticFunction.liouville_apply_one
    have h2 : liouville 2 = -1 := liouville_prime Nat.prime_two
    have h3 : liouville 3 = -1 := liouville_prime Nat.prime_three
    have h4 : liouville 4 = 1 := by
      show liouville (2 * 2) = 1
      rw [ArithmeticFunction.liouville_apply_mul, h2]; ring
    have h5 : liouville 5 = -1 := liouville_prime (by decide)
    constructor
    · rintro rfl
      have hal : a < 4 := by omega
      have hbl : b < 4 := by omega
      interval_cases a <;> interval_cases b <;> omega
    · rintro rfl
      have hal : a < 6 := by omega
      have hbl : b < 6 := by omega
      interval_cases a <;> interval_cases b <;> omega
  · rintro ⟨hne4, hne6⟩
    rcases hEven with ⟨m, rfl⟩
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨1, 1, by omega, by omega, rfl,
        ArithmeticFunction.liouville_apply_one, ArithmeticFunction.liouville_apply_one⟩
    have hm4 : 4 ≤ m := by omega
    rcases liouville_sign (by omega : 0 < m) with hlamm | hlamm
    · exact ⟨m, m, by omega, by omega, rfl, hlamm, hlamm⟩
    · by_cases hmp : m.Prime
      · convert two_mul_prime_pos_pos hmp (by omega) using 1
        omega
      · obtain ⟨p₁, hp₁, hp₁dvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
        rcases hp₁dvd with ⟨k, hmk⟩
        have hk1 : k ≠ 1 := by
          intro hk1; rw [hk1, mul_one] at hmk; subst hmk; exact hmp hp₁
        have hk2 : 2 ≤ k := by
          have hkpos : 0 < k := by nlinarith [hp₁.pos]
          omega
        have hmm := liouville_goldbach_even_neg_neg (N := 2 * k) ⟨k, by ring⟩ (by omega)
        have hsc := hmm.scale hp₁.pos
        rw [liouville_prime hp₁] at hsc
        convert hsc using 1
        · norm_num
        · norm_num
        · rw [hmk]; ring

/-! ### Part 3: Theorem 2.3 (`liouville_goldbach_mixed_signs_iff`) across ALL integers `N ≥ 2` -/

/-- Divisor inheritance for mixed-sign pairs `(+1, -1)`: if `M ∣ N` (`0 < N`) and `M` has a
`(+1, -1)` pair, then `N` also has a `(+1, -1)` pair (swapping summands if `λ(N/M) = -1`!). -/
theorem hasMixed_of_dvd {M N : ℕ} (hN : 0 < N) (hdvd : M ∣ N)
    (hM : HasLiouvillePair 1 (-1) M) : HasLiouvillePair 1 (-1) N := by
  rcases hdvd with ⟨d, rfl⟩
  have hd : 0 < d := Nat.pos_of_mul_pos_left hN
  rcases liouville_sign hd with hld | hld
  · have hsc := hM.scale hd
    rw [hld, one_mul, one_mul, mul_comm] at hsc
    exact hsc
  · have hsc := hM.symm.scale hd
    rw [hld, mul_comm d M] at hsc
    convert hsc using 1 <;> norm_num

/-- Even completion on `ZMod p` used to rule out full reflection `λ(p - n) = λ(n)` for primes `p ≥ 7`. -/
def evenModCompletion (p : ℕ) (x : ZMod p) : ℤ :=
  if x = 0 then 0 else liouville x.val

/-- Every prime `p ∉ {2, 5}` admits a mixed-sign `(+1, -1)` Liouville pair! -/
theorem hasMixed_of_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    HasLiouvillePair 1 (-1) p := by
  by_cases hp3 : p = 3
  · subst hp3
    exact ⟨1, 2, by omega, by omega, rfl,
      ArithmeticFunction.liouville_apply_one, liouville_prime Nat.prime_two⟩
  have hp7 : 7 ≤ p := by
    by_contra hlt
    have hp2le : 2 ≤ p := hp.two_le
    interval_cases p
    · exact hp2 rfl
    · exact hp3 rfl
    · exact absurd hp (by decide)
    · exact hp5 rfl
    · exact absurd hp (by decide)
  by_contra hmiss
  let : Fact p.Prime := ⟨hp⟩
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  -- Missing `(+1, -1)` forces full reflection `λ(p - n) = λ(n)` for `0 < n < p`
  have hrefl : ∀ n : ℕ, 0 < n → n < p → liouville (p - n) = liouville n := by
    intro n hn hnp
    rcases liouville_sign hn with h1 | h1 <;>
      rcases liouville_sign (show 0 < p - n by omega) with h2 | h2
    · omega
    · exfalso; exact hmiss ⟨n, p - n, hn, by omega, by omega, h1, h2⟩
    · exfalso; exact hmiss ⟨p - n, n, by omega, hn, by omega, h2, h1⟩
    · omega
  let F : ZMod p → ℤ := evenModCompletion p
  have hF0 : F 0 = 0 := by simp [F, evenModCompletion]
  have hFnat : ∀ n : ℕ, 0 < n → n < p → F (n : ZMod p) = liouville n := by
    intro n hn hnp
    have hnz : (n : ZMod p) ≠ 0 := natCast_ne_zero_of_lt hn hnp
    simp only [F, evenModCompletion, hnz, ↓reduceIte, ZMod.val_natCast, Nat.mod_eq_of_lt hnp]
  have hF1 : F 1 = 1 := by
    simpa [ArithmeticFunction.liouville_apply_one] using hFnat 1 (by omega) (by omega)
  have hFeven : ∀ x : ZMod p, F (-x) = F x := by
    intro x
    by_cases hx : x = 0
    · simp [hx, hF0]
    have hvlt : x.val < p := ZMod.val_lt x
    have hvpos : 0 < x.val := by
      by_contra hv; apply hx; rw [← ZMod.natCast_zmod_val x, show x.val = 0 by omega]; simp
    have hnegcast : -(x : ZMod p) = ((p - x.val : ℕ) : ZMod p) := by
      rw [Nat.cast_sub hvlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val]; simp
    have hxcast : x = (x.val : ZMod p) := (ZMod.natCast_zmod_val x).symm
    rw [hnegcast, hFnat (p - x.val) (by omega) (by omega), hrefl x.val hvpos hvlt]
    conv_rhs => rw [hxcast]
    rw [hFnat x.val hvpos hvlt]
  have hFtwo_nat : ∀ n : ℕ, 0 < n → 2 * n < p → F (2 * (n : ZMod p)) = -F (n : ZMod p) := by
    intro n hn hhi
    have he : (2 : ZMod p) * n = ((2 * n : ℕ) : ZMod p) := by push_cast; rfl
    rw [he, hFnat (2 * n) (by omega) hhi, hFnat n hn (by omega),
      ArithmeticFunction.liouville_apply_mul, liouville_prime Nat.prime_two, neg_one_mul]
  have hFtwo : ∀ x : ZMod p, F (2 * x) = -F x := by
    intro x
    by_cases hx : x = 0
    · simp [hx, hF0]
    obtain ⟨n, hn, hhi, rfl | rfl⟩ := central_pos_rep p hpodd x hx
    · exact hFtwo_nat n hn hhi
    · rw [mul_neg, hFeven, hFeven, hFtwo_nat n hn hhi]
  have hFthree_nat : ∀ n : ℕ, 0 < n → 2 * n < p → F (3 * (n : ZMod p)) = -F (n : ZMod p) := by
    intro n hn hhi
    by_cases h3n : 3 * n < p
    · have he : (3 : ZMod p) * n = ((3 * n : ℕ) : ZMod p) := by push_cast; rfl
      rw [he, hFnat (3 * n) (by omega) h3n, hFnat n hn (by omega),
        ArithmeticFunction.liouville_apply_mul, liouville_prime Nat.prime_three, neg_one_mul]
    · have hp3n : p < 3 * n := by
        have hne : 3 * n ≠ p := by
          intro he; apply hp3; have := hp.eq_one_or_self_of_dvd 3 ⟨n, he.symm⟩; omega
        omega
      let u := p - 2 * n
      let v := 3 * n - p
      have hev : (3 : ZMod p) * n = (v : ZMod p) := by
        dsimp [v]
        rw [Nat.cast_sub hp3n.le, ZMod.natCast_self]; push_cast; ring
      rw [hev, hFnat v (by dsimp [v]; omega) (by dsimp [v]; omega), hFnat n hn (by omega)]
      have hsum : p - 3 * u = 2 * v := by dsimp [u, v]; omega
      have hr1 := hrefl (3 * u) (by dsimp [u]; omega) (by dsimp [u]; omega)
      rw [hsum, ArithmeticFunction.liouville_apply_mul, ArithmeticFunction.liouville_apply_mul,
        liouville_prime Nat.prime_two, liouville_prime Nat.prime_three] at hr1
      have hr2 := hrefl (2 * n) (by omega) hhi
      have hu2n : p - 2 * n = u := rfl
      rw [hu2n, ArithmeticFunction.liouville_apply_mul, liouville_prime Nat.prime_two] at hr2
      linarith
  have hFthree : ∀ x : ZMod p, F (3 * x) = -F x := by
    intro x
    by_cases hx : x = 0
    · simp [hx, hF0]
    obtain ⟨n, hn, hhi, rfl | rfl⟩ := central_pos_rep p hpodd x hx
    · exact hFthree_nat n hn hhi
    · rw [mul_neg, hFeven, hFeven, hFthree_nat n hn hhi]
  have hm1 : F (-1) = 1 := by simpa [hF1] using hFeven 1
  have h2 : F 2 = -1 := by simpa [hF1] using hFtwo 1
  have h3 : F 3 = -1 := by simpa [hF1] using hFthree 1
  have hsign : ∀ x : ZMod p, x ≠ 0 → F x = 1 ∨ F x = -1 := by
    intro x hx
    have hvpos : 0 < x.val := by
      by_contra hv; apply hx; rw [← ZMod.natCast_zmod_val x, show x.val = 0 by omega]; simp
    simp only [F, evenModCompletion, hx, ↓reduceIte]
    exact liouville_sign hvpos
  have hFnz : ∀ x : ZMod p, x ≠ 0 → F x ≠ 0 := by
    intro x hx; rcases hsign x hx with hs | hs <;> omega
  have hmul := half_interval_extension p hp (by omega) F hF0 hF1 hFnz
    (fun x => by simpa [hm1] using hFeven x)
    (fun x => by simpa [h2] using hFtwo x)
    (fun x => by simpa [h3] using hFthree x)
    (fun a b ha hb hab => by
      have habp : a * b < p := by omega
      have hap : a < p := by nlinarith
      have hbp : b < p := by nlinarith
      rw [hFnat (a * b) (Nat.mul_pos ha hb) habp, hFnat a ha hap, hFnat b hb hbp,
        ArithmeticFunction.liouville_apply_mul])
  have hsq1 : ∀ x : ZMod p, x ≠ 0 → IsSquare x → F x = 1 := by
    intro x hx ⟨y, hy⟩
    have hy0 : y ≠ 0 := by intro he; apply hx; simp [he] at hy ⊢; exact hy
    rw [hy, hmul y y]
    rcases hsign y hy0 with hs | hs <;> rw [hs] <;> norm_num
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with hp4 | hp4
  · have hp13 : 13 ≤ p := by
      by_contra hlt
      have hp9 : p = 9 := by omega
      subst hp9
      exact absurd hp (by decide)
    obtain ⟨ℓ, hℓ, hℓhalf, hℓsq⟩ := exists_prime_qr_below_half_of_mod4_eq_1 hp hp13 hp4
    have hone := hsq1 ℓ (natCast_ne_zero_of_lt hℓ.pos (by omega)) hℓsq
    rw [hFnat ℓ hℓ.pos (by omega), liouville_prime hℓ] at hone
    norm_num at hone
  · obtain ⟨ℓ, hℓ, hℓhalf, hℓsq⟩ := exists_prime_qr_below_half_of_mod4_eq_3 hp (by omega) hp4
    have hone := hsq1 ℓ (natCast_ne_zero_of_lt hℓ.pos (by omega)) hℓsq
    rw [hFnat ℓ hℓ.pos (by omega), liouville_prime hℓ] at hone
    norm_num at hone

private theorem hasMixed_four : HasLiouvillePair 1 (-1) 4 :=
  ⟨1, 3, by omega, by omega, rfl,
    ArithmeticFunction.liouville_apply_one, liouville_prime Nat.prime_three⟩

private theorem hasMixed_twenty_five : HasLiouvillePair 1 (-1) 25 := by
  refine ⟨22, 3, by omega, by omega, rfl, ?_, liouville_prime Nat.prime_three⟩
  show liouville (2 * 11) = 1
  rw [ArithmeticFunction.liouville_apply_mul, liouville_prime Nat.prime_two,
    liouville_prime (by decide : Nat.Prime 11)]
  norm_num

/-- **Theorem 2.3**: For EVERY integer `N ≥ 2` (even or odd!), `N` admits a mixed-sign
Liouville decomposition `(+1, -1)` if and only if `N ∉ {2, 5, 10}`. -/
theorem liouville_goldbach_mixed_signs_iff {N : ℕ} (hN : 2 ≤ N) :
    HasLiouvillePair 1 (-1) N ↔ (N ≠ 2 ∧ N ≠ 5 ∧ N ≠ 10) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, hla, hlb⟩
    have h1 : liouville 1 = 1 := ArithmeticFunction.liouville_apply_one
    have h2 : liouville 2 = -1 := liouville_prime Nat.prime_two
    have h3 : liouville 3 = -1 := liouville_prime Nat.prime_three
    have h4 : liouville 4 = 1 := by
      show liouville (2 * 2) = 1; rw [ArithmeticFunction.liouville_apply_mul, h2]; ring
    have h5 : liouville 5 = -1 := liouville_prime (by decide)
    have h6 : liouville 6 = 1 := by
      show liouville (2 * 3) = 1; rw [ArithmeticFunction.liouville_apply_mul, h2, h3]; ring
    have h7 : liouville 7 = -1 := liouville_prime (by decide)
    have h8 : liouville 8 = -1 := by
      show liouville (2 * 4) = -1; rw [ArithmeticFunction.liouville_apply_mul, h2, h4]; ring
    have h9 : liouville 9 = 1 := by
      show liouville (3 * 3) = 1; rw [ArithmeticFunction.liouville_apply_mul, h3]; ring
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      have hal : a < 2 := by omega
      have hbl : b < 2 := by omega
      interval_cases a
      interval_cases b
      omega
    · rintro rfl
      have hal : a < 5 := by omega
      have hbl : b < 5 := by omega
      interval_cases a <;> interval_cases b <;> omega
    · rintro rfl
      have hal : a < 10 := by omega
      have hbl : b < 10 := by omega
      interval_cases a <;> interval_cases b <;> omega
  · rintro ⟨hne2, hne5, hne10⟩
    by_contra hmiss
    have hno4 : ¬ (4 ∣ N) := fun h4 => hmiss (hasMixed_of_dvd (by omega) h4 hasMixed_four)
    have hno25 : ¬ (25 ∣ N) := fun h25 => hmiss (hasMixed_of_dvd (by omega) h25 hasMixed_twenty_five)
    have hpr25 : ∀ p : ℕ, p.Prime → p ∣ N → p = 2 ∨ p = 5 := by
      intro p hp hpdvd
      by_contra hnot
      rw [not_or] at hnot
      exact hmiss (hasMixed_of_dvd (by omega) hpdvd (hasMixed_of_prime hp hnot.1 hnot.2))
    by_cases h2dvd : 2 ∣ N
    · rcases h2dvd with ⟨k, rfl⟩
      have hk1 : k ≠ 1 := by omega
      have hno2k : ¬ (2 ∣ k) := by
        rintro ⟨m, rfl⟩; exact hno4 ⟨m, by ring⟩
      obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
      have hp5 : p = 5 := (hpr25 p hp (dvd_mul_of_dvd_right hpk 2)).resolve_left
        (fun hp2 => by subst hp2; exact hno2k hpk)
      subst hp5
      rcases hpk with ⟨m, rfl⟩
      have hm1 : m = 1 := by
        by_contra hmne1
        have hm0 : m ≠ 0 := by omega
        obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hmne1
        have hqN : q ∣ 2 * (5 * m) := by
          rcases hqm with ⟨t, rfl⟩
          exact ⟨10 * t, by ring⟩
        rcases hpr25 q hq hqN with rfl | rfl
        · exact hno2k (dvd_mul_of_dvd_right hqm 5)
        · rcases hqm with ⟨t, rfl⟩
          exact hno25 ⟨2 * t, by ring⟩
      subst hm1
      exact hne10 rfl
    · obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
      have hp5 : p = 5 := (hpr25 p hp hpN).resolve_left (fun hp2 => by subst hp2; exact h2dvd hpN)
      subst hp5
      rcases hpN with ⟨m, rfl⟩
      have hm1 : m = 1 := by
        by_contra hmne1
        obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hmne1
        have hqN : q ∣ 5 * m := dvd_mul_of_dvd_right hqm 5
        rcases hpr25 q hq hqN with rfl | rfl
        · exact h2dvd hqN
        · rcases hqm with ⟨t, rfl⟩
          exact hno25 ⟨t, by ring⟩
      subst hm1
      exact hne5 rfl

end GeneralizedGoldbach.Liouville
