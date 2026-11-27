import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Find
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Short-Representative Descent & Quadratic Reciprocity Obstruction (`GeneralizedGoldbach.Liouville.Descent`)

Formalizes Section 2.3 and Section 2.4's finite-field extension + quadratic reciprocity
contradiction (covering BOTH `p ≡ 3 (mod 4)` for odd completions and `p ≥ 7` arbitrary
for even completions!).
-/

namespace GeneralizedGoldbach.Liouville

/-- Exact multiplier predicate on `ZMod p`. -/
def IsExactMul {p : ℕ} (F : ZMod p → ℤ) (c : ZMod p) : Prop :=
  ∀ x, F (c * x) = F c * F x

theorem isExactMul_one {p : ℕ} {F : ZMod p → ℤ} (hF : F 1 = 1) : IsExactMul F 1 := by
  intro x; simp [hF]

theorem isExactMul_mul {p : ℕ} {F : ZMod p → ℤ} {a b : ZMod p}
    (ha : IsExactMul F a) (hb : IsExactMul F b) : IsExactMul F (a * b) := by
  intro x
  calc
    F (a * b * x) = F a * F (b * x) := by simpa [mul_assoc] using ha (b * x)
    _ = F a * (F b * F x) := by rw [hb]
    _ = F (a * b) * F x := by rw [ha]; ring

theorem exact_mul_preserve_iff {p : ℕ} {F : ZMod p → ℤ} {c q x : ZMod p}
    (hc : IsExactMul F c) (hFc : F c ≠ 0) :
    (F (q * (c * x)) = F q * F (c * x)) ↔ (F (q * x) = F q * F x) := by
  rw [show q * (c * x) = c * (q * x) by ring, hc, hc]
  rw [show F q * (F c * F x) = F c * (F q * F x) by ring]
  exact ⟨mul_left_cancel₀ hFc, fun h => by rw [h]⟩

theorem central_pos_rep (p : ℕ) [NeZero p] (hpodd : p % 2 = 1)
    (x : ZMod p) (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ 2 * n < p ∧ (x = n ∨ x = -(n : ZMod p)) := by
  have hvlt : x.val < p := ZMod.val_lt x
  have hvpos : 0 < x.val := by
    by_contra hv
    have hvz : x.val = 0 := by omega
    apply hx
    rw [← ZMod.natCast_zmod_val x, hvz]; simp
  by_cases hhalf : 2 * x.val < p
  · exact ⟨x.val, hvpos, hhalf, Or.inl (ZMod.natCast_zmod_val x).symm⟩
  · refine ⟨p - x.val, by omega, by omega, Or.inr ?_⟩
    rw [Nat.cast_sub hvlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val]; simp

theorem natCast_ne_zero_of_lt {p n : ℕ} (hn : 0 < n) (hnp : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro hz
  exact Nat.not_dvd_of_pos_of_lt hn hnp ((ZMod.natCast_eq_zero_iff n p).mp hz)

/-- Arithmetic descent certificate covering both `(0, (2q-1)n)` via nearest even multiple
and `((2q-1)n, 2qn)` via halved odd multiple of `3`. -/
theorem descent_certificate
    (p q n : ℕ) (hq : 5 ≤ q) (hn : 1 < n)
    (hnsmall : 2 * n < p) (hshort : p < 2 * q * n)
    (hpodd : p % 2 = 1) (hnodd : n % 2 = 1)
    (hrem : p % n ≠ 0) (hqmod : q % 3 = 1 ∨ q % 3 = 2) :
    ∃ a b j r : ℕ,
      0 < j ∧ j < q ∧ 0 < r ∧ r < n ∧
      (a = 2 * j ∨ a = 3 * j) ∧ (b = 1 ∨ b = 2) ∧
      (a * n = p + b * r ∨ p = a * n + b * r) := by
  have hs : 2 * q - 1 + 1 = 2 * q := by omega
  by_cases hstrip : (2 * q - 1) * n < p
  · rcases hqmod with hqm | hqm
    · let a := 2 * q + 1
      let j := a / 3
      let v := a * n - p
      have ha : a = 3 * j := by dsimp [a, j]; omega
      have hj : 0 < j ∧ j < q := by dsimp [j, a]; omega
      have hvpos : p < a * n := by dsimp [a]; nlinarith
      have hv : v + p = a * n := Nat.sub_add_cancel hvpos.le
      have hvbound : 0 < v ∧ v < 2 * n := by
        constructor
        · dsimp [v]; omega
        · dsimp [a] at hv; nlinarith
      have haodd : a % 2 = 1 := by dsimp [a]; omega
      have heven : v % 2 = 0 := by
        have hm := congrArg (fun t : ℕ => t % 2) hv
        rw [Nat.add_mod, Nat.mul_mod, hpodd, hnodd, haodd] at hm; omega
      refine ⟨3 * j, 2, j, v / 2, hj.1, hj.2, by omega, by omega, Or.inr rfl, Or.inr rfl, Or.inl ?_⟩
      rw [← ha]; omega
    · let a := 2 * q - 1
      let j := a / 3
      let v := p - a * n
      have ha : a = 3 * j := by dsimp [a, j]; omega
      have hj : 0 < j ∧ j < q := by dsimp [j, a]; omega
      have hv : v + a * n = p := Nat.sub_add_cancel hstrip.le
      have hvbound : 0 < v ∧ v < n := by
        constructor
        · exact Nat.sub_pos_of_lt hstrip
        · dsimp [a] at hv; nlinarith
      have haodd : a % 2 = 1 := by dsimp [a]; omega
      have heven : v % 2 = 0 := by
        have hm := congrArg (fun t : ℕ => t % 2) hv
        rw [Nat.add_mod, Nat.mul_mod, hpodd, hnodd, haodd] at hm; omega
      refine ⟨3 * j, 2, j, v / 2, hj.1, hj.2, by omega, by omega, Or.inr rfl, Or.inr rfl, Or.inr ?_⟩
      rw [← ha]; omega
  · have hneq : (2 * q - 1) * n ≠ p := by
      intro heq; apply hrem; rw [← heq]; simp
    have hlarge : p < (2 * q - 1) * n := by omega
    let t := p / n
    let s := p % n
    have hdiv : t * n + s = p := by
      dsimp [t, s]; simpa [Nat.mul_comm] using Nat.div_add_mod p n
    have hspos : 0 < s := by dsimp [s]; omega
    have hslt : s < n := Nat.mod_lt p (by omega)
    have htlo : 2 ≤ t := by
      by_contra ht
      have ht' : t ≤ 1 := by omega
      nlinarith
    have hthi : t < 2 * q - 1 := by
      by_contra ht
      have ht' : 2 * q - 1 ≤ t := by omega
      nlinarith
    by_cases htmod : t % 2 = 0
    · let j := t / 2
      have ht : t = 2 * j := by dsimp [j]; omega
      have hj : 0 < j ∧ j < q := by dsimp [j]; omega
      exact ⟨t, 1, j, s, hj.1, hj.2, hspos, hslt, Or.inl ht, Or.inl rfl, Or.inr (by omega)⟩
    · let a := t + 1
      let j := a / 2
      let r := n - s
      have ha : a = 2 * j := by dsimp [a, j]; omega
      have hj : 0 < j ∧ j < q := by dsimp [j, a]; omega
      have hrpos : 0 < r := by dsimp [r]; omega
      have hrlt : r < n := by dsimp [r]; omega
      have hre : r + s = n := Nat.sub_add_cancel hslt.le
      refine ⟨a, 1, j, r, hj.1, hj.2, hrpos, hrlt, Or.inl ha, Or.inl rfl, Or.inl ?_⟩
      dsimp [a]; nlinarith

/-- Lemma 2.5: Short-representative lemma for invariant sets on `𝔽ₚˣ`. -/
theorem short_representative_of_invariance
    (p q : ℕ) (hp : p.Prime) (hpgt : 3 < p)
    (hq : q.Prime) (hqge : 5 ≤ q) (hqp : 2 * q < p)
    (P : ZMod p → Prop)
    (hneg : ∀ x, P (-x) ↔ P x)
    (hsmall : ∀ j : ℕ, 0 < j → j < q → ∀ x, P ((j : ZMod p) * x) ↔ P x)
    (hex : ∃ x : ZMod p, x ≠ 0 ∧ P x) :
    ∃ n : ℕ, 0 < n ∧ 2 * (q * n) < p ∧ P (n : ZMod p) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hqmod : q % 3 = 1 ∨ q % 3 = 2 := by
    have hm : q % 3 ≠ 0 := by
      intro hm
      have hd := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm)
      omega
    omega
  have hexnat : ∃ n : ℕ, 0 < n ∧ 2 * n < p ∧ P (n : ZMod p) := by
    obtain ⟨x, hx, hPx⟩ := hex
    obtain ⟨n, hn, hnsmall, rfl | rfl⟩ := central_pos_rep p hpodd x hx
    · exact ⟨n, hn, hnsmall, hPx⟩
    · exact ⟨n, hn, hnsmall, (hneg _).mp hPx⟩
  let n := Nat.find hexnat
  have hn : 0 < n ∧ 2 * n < p ∧ P (n : ZMod p) := Nat.find_spec hexnat
  have hminimal : ∀ r : ℕ, 0 < r → r < n → ¬ P (r : ZMod p) := by
    intro r hr hrlt hPr
    have hnr := Nat.find_min' hexnat ⟨hr, by omega, hPr⟩
    change n ≤ r at hnr
    omega
  refine ⟨n, hn.1, ?_, hn.2.2⟩
  by_contra hshort
  have hn1 : 1 < n := by
    have hne : n ≠ 1 := by
      intro he; apply hshort; simpa only [he, mul_one] using hqp
    omega
  have htwo : ∀ x, P ((2 : ZMod p) * x) ↔ P x := by simpa using hsmall 2 (by decide) (by omega)
  have hthree : ∀ x, P ((3 : ZMod p) * x) ↔ P x := by simpa using hsmall 3 (by decide) (by omega)
  have hnodd : n % 2 = 1 := by
    by_contra ho
    have hcast : (2 : ZMod p) * (n / 2 : ℕ) = (n : ZMod p) := by
      have he : 2 * (n / 2) = n := by omega
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun t : ℕ => (t : ZMod p)) he
    exact hminimal (n / 2) (by omega) (by omega) ((htwo _).mp (by rw [hcast]; exact hn.2.2))
  have hshort' : p < 2 * q * n := by
    have hne : 2 * q * n ≠ p := by
      intro he
      have hm := congrArg (fun t : ℕ => t % 2) he
      simp [Nat.mul_mod, hpodd] at hm
    have hle : p ≤ 2 * q * n := by simpa only [mul_assoc] using Nat.le_of_not_gt hshort
    omega
  have hrem : p % n ≠ 0 := by
    intro hr
    have hd := hp.eq_one_or_self_of_dvd n (Nat.dvd_of_mod_eq_zero hr)
    omega
  obtain ⟨a, b, j, r, hjpos, hjlt, hrpos, hrlt, ha, hb, heq⟩ :=
    descent_certificate p q n hqge hn1 hn.2.1 hshort' hpodd hnodd hrem hqmod
  have haP : P ((a : ZMod p) * n) := by
    rcases ha with ha | ha
    · rw [ha, Nat.cast_mul, mul_assoc]
      exact (htwo _).mpr ((hsmall j hjpos hjlt _).mpr hn.2.2)
    · rw [ha, Nat.cast_mul, mul_assoc]
      exact (hthree _).mpr ((hsmall j hjpos hjlt _).mpr hn.2.2)
  have hbP : P ((b : ZMod p) * r) := by
    rcases heq with heq | heq
    · have hcast := congrArg (fun t : ℕ => (t : ZMod p)) heq
      simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_add] at hcast
      rwa [hcast] at haP
    · have hcast := congrArg (fun t : ℕ => (t : ZMod p)) heq
      simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self] at hcast
      have han : (a : ZMod p) * n = -(b * (r : ZMod p)) := by linear_combination -hcast
      rw [han] at haP
      exact (hneg _).mp haP
  apply hminimal r hrpos hrlt
  rcases hb with rfl | rfl
  · simpa using hbP
  · exact (htwo _).mp hbP

/-- Proposition 2.6: Half-interval multiplicativity extends to all of `ZMod p`. -/
theorem half_interval_extension
    (p : ℕ) (hp : p.Prime) (hpgt : 3 < p)
    (F : ZMod p → ℤ) (hFzero : F 0 = 0) (hFone : F 1 = 1)
    (hFnz : ∀ x, x ≠ 0 → F x ≠ 0)
    (hminus : IsExactMul F (-1)) (htwo : IsExactMul F 2) (hthree : IsExactMul F 3)
    (hlocal : ∀ a b : ℕ, 0 < a → 0 < b → 2 * (a * b) < p →
      F ((a * b : ℕ) : ZMod p) = F (a : ZMod p) * F (b : ZMod p)) :
    ∀ x y : ZMod p, F (x * y) = F x * F y := by
  let : Fact p.Prime := ⟨hp⟩
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hgood : ∀ q : ℕ, 0 < q → 2 * q < p → IsExactMul F (q : ZMod p) := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro hqpos hqp
      by_cases hq1 : q = 1
      · subst q; simpa using isExactMul_one hFone
      by_cases hq2 : q = 2
      · subst q; exact htwo
      by_cases hq3 : q = 3
      · subst q; exact hthree
      by_cases hq : q.Prime
      · have hqge := hq.five_le_of_ne_two_of_ne_three hq2 hq3
        have hprev : ∀ j : ℕ, 0 < j → j < q → IsExactMul F (j : ZMod p) :=
          fun j hjpos hjlt => ih j hjlt hjpos (by omega)
        intro x
        by_contra hx
        have hxnz : x ≠ 0 := by intro he; subst x; simp [hFzero] at hx
        let P : ZMod p → Prop := fun y => F ((q : ZMod p) * y) ≠ F q * F y
        have hneg : ∀ y, P (-y) ↔ P y := by
          intro y
          simpa only [neg_one_mul] using
            not_congr (exact_mul_preserve_iff (q := (q : ZMod p)) (x := y) hminus (hFnz (-1) (by simp)))
        have hsmall : ∀ j : ℕ, 0 < j → j < q → ∀ y, P ((j : ZMod p) * y) ↔ P y := by
          intro j hjpos hjlt y
          exact not_congr (exact_mul_preserve_iff (q := (q : ZMod p)) (x := y)
            (hprev j hjpos hjlt) (hFnz j (natCast_ne_zero_of_lt hjpos (by omega))))
        obtain ⟨n, hn, hnshort, hnP⟩ :=
          short_representative_of_invariance p q hp hpgt hq hqge hqp P hneg hsmall ⟨x, hxnz, hx⟩
        apply hnP
        simpa only [Nat.cast_mul] using hlocal q n hqpos hn hnshort
      · obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ q)).mp hq
        rw [← hab, Nat.cast_mul]
        exact isExactMul_mul (ih a ha (by nlinarith) (by omega)) (ih b hb (by nlinarith) (by omega))
  intro x y
  by_cases hx : x = 0
  · simp [hx, hFzero]
  obtain ⟨n, hn, hnsmall, rfl | rfl⟩ := central_pos_rep p hpodd x hx
  · exact hgood n hn hnsmall y
  · simpa using (isExactMul_mul hminus (hgood n hn hnsmall)) y

/-- Lemma 2.7 (case `p ≡ 3 (mod 4)`): Every prime `p > 3` with `p % 4 = 3` admits a prime
quadratic residue `ℓ < p / 2` (any prime divisor of `(p + 1) / 4`). -/
theorem exists_prime_qr_below_half_of_mod4_eq_3 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hp4 : p % 4 = 3) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 2 * ℓ < p ∧ IsSquare (ℓ : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let L := (p + 1) / 4
  have hL : 1 < L := by dsimp [L]; omega
  have hL4 : 4 * L = p + 1 := by dsimp [L]; omega
  obtain ⟨ℓ, hℓ, hℓL⟩ := Nat.exists_prime_and_dvd (by omega : L ≠ 1)
  let : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓbound : ℓ ≤ L := Nat.le_of_dvd (by omega) hℓL
  refine ⟨ℓ, hℓ, by omega, ?_⟩
  by_cases hℓ2 : ℓ = 2
  · subst ℓ
    have hLmod : L % 2 = 0 := Nat.mod_eq_zero_of_dvd hℓL
    exact (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inr (by omega))
  · have hℓdiv : ℓ ∣ p + 1 := by rw [← hL4]; exact dvd_mul_of_dvd_right hℓL 4
    have hpcast : (p : ZMod ℓ) = -1 := by
      have hz := (ZMod.natCast_eq_zero_iff (p + 1) ℓ).mpr hℓdiv
      push_cast at hz
      exact eq_neg_of_add_eq_zero_left hz
    have hℓ4 : ℓ % 4 = 1 ∨ ℓ % 4 = 3 := by
      have := (Nat.Prime.mod_two_eq_one_iff_ne_two hℓ).mpr hℓ2; omega
    rcases hℓ4 with hℓ4 | hℓ4
    · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
        (p := ℓ) (q := p) hℓ4 (by omega : p ≠ 2)).mp
      rw [hpcast]
      exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
        (p := p) (q := ℓ) hp4 hℓ4 (by omega)).mpr
      rw [hpcast]
      intro hs
      exact ZMod.exists_sq_eq_neg_one_iff.mp hs hℓ4

/-- Companion quadratic-residue lemma (case `p ≡ 1 (mod 4)`, `p ≥ 13`) for Theorem 2.3:
any prime divisor `ℓ` of `(p - 1) / 4` satisfies `2 * ℓ < p` and is a square modulo `p`! -/
theorem exists_prime_qr_below_half_of_mod4_eq_1 {p : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p)
    (hp4 : p % 4 = 1) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 2 * ℓ < p ∧ IsSquare (ℓ : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let L := (p - 1) / 4
  have hL : 1 < L := by dsimp [L]; omega
  have hL4 : 4 * L + 1 = p := by dsimp [L]; omega
  obtain ⟨ℓ, hℓ, hℓL⟩ := Nat.exists_prime_and_dvd (by omega : L ≠ 1)
  let : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓbound : ℓ ≤ L := Nat.le_of_dvd (by omega) hℓL
  refine ⟨ℓ, hℓ, by omega, ?_⟩
  by_cases hℓ2 : ℓ = 2
  · subst ℓ
    have hLmod : L % 2 = 0 := Nat.mod_eq_zero_of_dvd hℓL
    exact (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inl (by omega))
  · have hℓdiv : ℓ ∣ p - 1 := by
      have : p - 1 = 4 * L := by omega
      rw [this]
      exact dvd_mul_of_dvd_right hℓL 4
    have hpcast : (p : ZMod ℓ) = 1 := by
      have hz := (ZMod.natCast_eq_zero_iff (p - 1) ℓ).mpr hℓdiv
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hz
      exact sub_eq_zero.mp hz
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
      (p := p) (q := ℓ) hp4 hℓ2).mpr
    rw [hpcast]
    exact ⟨1, by ring⟩

end GeneralizedGoldbach.Liouville
