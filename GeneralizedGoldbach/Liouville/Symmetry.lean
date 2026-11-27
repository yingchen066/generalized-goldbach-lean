import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Commuting Symmetries on `𝔽ₚ` from Missing Liouville Sums (`GeneralizedGoldbach.Liouville.Symmetry`)

Formalizes Section 2.2 of the monograph:
If `2p` (`p > 3` prime) lacks a `(+1, +1)` representation for a sign sequence `f` satisfying
`f(2n) = f(3n) = -f(n)`, then extending `f` oddly from `(0, p/2)` to `ZMod p` yields
exact symmetries `G(2x) = -G(x)` and `G(3x) = -G(x)` via the commuting-square defect identity
`A(-3x) + B(x) = B(-2x) + A(x)`.
-/

namespace GeneralizedGoldbach.Liouville

/-- Local dilation and missing-pair axioms on `(0, 2p)`. -/
structure LocalExclusionSigns (p : ℕ) (f : ℕ → ℤ) : Prop where
  sign : ∀ n, 0 < n → n < 2 * p → f n = 1 ∨ f n = -1
  mul_two : ∀ n, 0 < n → n < p → f (2 * n) = -f n
  mul_three : ∀ n, 0 < n → 3 * n < 2 * p → f (3 * n) = -f n
  no_pos_pos_two_p : ∀ a b, 0 < a → 0 < b → a + b = 2 * p → ¬ (f a = 1 ∧ f b = 1)

namespace LocalExclusionSigns

variable {p : ℕ} {f : ℕ → ℤ} (H : LocalExclusionSigns p f)
include H

theorem no_neg_neg_p {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = p) :
    ¬ (f a = -1 ∧ f b = -1) := by
  intro h
  have h2a := H.mul_two a ha (by omega)
  have h2b := H.mul_two b hb (by omega)
  exact H.no_pos_pos_two_p (2 * a) (2 * b) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩

theorem reflection {n : ℕ} (hn : 0 < n) (hnp : n < p) : -f n ≤ f (p - n) := by
  have h := H.no_neg_neg_p hn (show 0 < p - n by omega) (show n + (p - n) = p by omega)
  rcases H.sign n hn (by omega) with h1 | h1 <;>
    rcases H.sign (p - n) (by omega) (by omega) with h2 | h2 <;> omega

theorem translation {n : ℕ} (hn : 0 < n) (hnp : n < p) : f (p + n) ≤ f n := by
  have hr := H.reflection hn hnp
  have h := H.no_pos_pos_two_p (p - n) (p + n) (by omega) (by omega) (by omega)
  rcases H.sign n hn (by omega) with h1 | h1 <;>
    rcases H.sign (p + n) (by omega) (by omega) with h2 | h2 <;>
    rcases H.sign (p - n) (by omega) (by omega) with h3 | h3 <;> omega

theorem mul_four {n : ℕ} (hn : 0 < n) (hnp : 2 * n < p) : f (4 * n) = f n := by
  have h1 := H.mul_two n hn (by omega)
  have h2 := H.mul_two (2 * n) (by omega) hnp
  have he : 2 * (2 * n) = 4 * n := by omega
  rw [he] at h2
  omega

theorem double_reflection {n : ℕ} (hn : 0 < n) (hnp : 2 * n < p) : f n ≤ f (p - 2 * n) := by
  have hf := H.mul_four hn hnp
  have ht := H.mul_two (p - 2 * n) (by omega) (by omega)
  have h := H.no_pos_pos_two_p (4 * n) (2 * (p - 2 * n)) (by omega) (by omega) (by omega)
  rcases H.sign n hn (by omega) with h1 | h1 <;>
    rcases H.sign (p - 2 * n) (by omega) (by omega) with h2 | h2 <;> omega

/-- Lemma 2.2: Closed inequality chain on `(p/3, p/2)`. -/
theorem upper_third_eq {n : ℕ} (hlo : p < 3 * n) (hhi : 2 * n < p) :
    f n = f (p - 2 * n) ∧ f n = -f (3 * n - p) := by
  have hn : 0 < n := by omega
  have hu : 0 < p - 2 * n := by omega
  have hv : 0 < 3 * n - p := by omega
  have hnu := H.double_reflection hn hhi
  have htv := H.translation hv (show 3 * n - p < p by omega)
  have h3n := H.mul_three n hn (by omega)
  have hev : p + (3 * n - p) = 3 * n := by omega
  rw [hev, h3n] at htv
  have h3u := H.mul_three (p - 2 * n) hu (by omega)
  have h2v := H.mul_two (3 * n - p) hv (by omega)
  have hnn := H.no_neg_neg_p (show 0 < 3 * (p - 2 * n) by omega)
    (show 0 < 2 * (3 * n - p) by omega)
    (show 3 * (p - 2 * n) + 2 * (3 * n - p) = p by omega)
  rcases H.sign n hn (by omega) with h1 | h1 <;>
    rcases H.sign (p - 2 * n) hu (by omega) with h2 | h2 <;>
    rcases H.sign (3 * n - p) hv (by omega) with h3 | h3 <;>
    constructor <;> omega

end LocalExclusionSigns

/-- Odd completion `G : ZMod p → ℤ` extending `f` from `(0, p/2)` oddly to `𝔽ₚ`. -/
def oddCompletion (p : ℕ) (f : ℕ → ℤ) (x : ZMod p) : ℤ :=
  x.valMinAbs.sign * f x.valMinAbs.natAbs

theorem oddCompletion_zero (p : ℕ) (f : ℕ → ℤ) : oddCompletion p f 0 = 0 := by
  simp [oddCompletion]

theorem oddCompletion_nat {p n : ℕ} {f : ℕ → ℤ} (hn : 0 < n) (hhi : 2 * n < p) :
    oddCompletion p f (n : ZMod p) = f n := by
  have hc := ZMod.valMinAbs_natCast_of_le_half (show n ≤ p / 2 by omega)
  simp only [oddCompletion, hc, Int.natAbs_natCast]
  have hs : Int.sign (n : ℤ) = 1 := Int.sign_eq_one_iff_pos.mpr (by exact_mod_cast hn)
  rw [hs, one_mul]

theorem oddCompletion_one {p : ℕ} {f : ℕ → ℤ} (hp : 2 < p) (hf : f 1 = 1) :
    oddCompletion p f 1 = 1 := by
  simpa using (oddCompletion_nat (f := f) (p := p) (n := 1) (by omega) (by omega)).trans hf

theorem oddCompletion_neg {p : ℕ} {f : ℕ → ℤ} (hp2 : p % 2 = 1) (x : ZMod p) :
    oddCompletion p f (-x) = -oddCompletion p f x := by
  have hne : 2 * x.val ≠ p := by omega
  simp [oddCompletion, ZMod.valMinAbs_neg_of_ne_half hne, Int.sign_neg, neg_mul]

theorem centralRepresentative {p : ℕ} [NeZero p] (hp2 : p % 2 = 1)
    {x : ZMod p} (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ 2 * n < p ∧ (x = (n : ZMod p) ∨ x = -(n : ZMod p)) := by
  have hv := x.val_lt
  have hv0 : x.val ≠ 0 := by simpa using hx
  by_cases h : 2 * x.val < p
  · exact ⟨x.val, by omega, h, Or.inl (ZMod.natCast_zmod_val x).symm⟩
  · refine ⟨p - x.val, by omega, by omega, Or.inr ?_⟩
    rw [Nat.cast_sub (by omega : x.val ≤ p), ZMod.natCast_self, ZMod.natCast_zmod_val]
    simp

theorem oddCompletion_sign {p : ℕ} [NeZero p] {f : ℕ → ℤ}
    (H : LocalExclusionSigns p f) (hp2 : p % 2 = 1) {x : ZMod p} (hx : x ≠ 0) :
    oddCompletion p f x = 1 ∨ oddCompletion p f x = -1 := by
  obtain ⟨n, hn, hhi, h | h⟩ := centralRepresentative hp2 hx
  · rw [h, oddCompletion_nat hn hhi]
    exact H.sign n hn (by omega)
  · rw [h, oddCompletion_neg hp2, oddCompletion_nat hn hhi]
    rcases H.sign n hn (show n < 2 * p by omega) with h1 | h1 <;> omega

theorem oddCompletion_short_mul {p a b : ℕ} {f : ℕ → ℤ}
    (hmul : ∀ a b, f (a * b) = f a * f b) (ha : 0 < a) (hb : 0 < b)
    (hhi : 2 * (a * b) < p) :
    oddCompletion p f ((a : ZMod p) * (b : ZMod p)) =
      oddCompletion p f (a : ZMod p) * oddCompletion p f (b : ZMod p) := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have ha' : a ≤ a * b := by nlinarith
  have hb' : b ≤ a * b := by nlinarith
  rw [← Nat.cast_mul, oddCompletion_nat hab hhi,
    oddCompletion_nat ha (by omega), oddCompletion_nat hb (by omega), hmul]

/-- Symmetry defect `A(x) = G(-2x) - G(x)`. -/
def defectA (p : ℕ) (f : ℕ → ℤ) (x : ZMod p) : ℤ :=
  oddCompletion p f (-2 * x) - oddCompletion p f x

/-- Symmetry defect `B(x) = G(-3x) - G(x)`. -/
def defectB (p : ℕ) (f : ℕ → ℤ) (x : ZMod p) : ℤ :=
  oddCompletion p f (-3 * x) - oddCompletion p f x

theorem defectA_zero {p : ℕ} {f : ℕ → ℤ} : defectA p f 0 = 0 := by simp [defectA]
theorem defectB_zero {p : ℕ} {f : ℕ → ℤ} : defectB p f 0 = 0 := by simp [defectB]

theorem defectA_neg {p : ℕ} {f : ℕ → ℤ} (hp2 : p % 2 = 1) (x : ZMod p) :
    defectA p f (-x) = -defectA p f x := by
  simp only [defectA, mul_neg, oddCompletion_neg hp2]; ring

theorem defectB_neg {p : ℕ} {f : ℕ → ℤ} (hp2 : p % 2 = 1) (x : ZMod p) :
    defectB p f (-x) = -defectB p f x := by
  simp only [defectB, mul_neg, oddCompletion_neg hp2]; ring

/-- Commuting-square identity: `A(-3x) + B(x) = B(-2x) + A(x)`. -/
theorem defect_commuting_square {p : ℕ} {f : ℕ → ℤ} (x : ZMod p) :
    defectA p f (-3 * x) + defectB p f x = defectB p f (-2 * x) + defectA p f x := by
  simp only [defectA, defectB]
  have he : (-2 : ZMod p) * (-3 * x) = -3 * (-2 * x) := by ring
  rw [he]; ring

namespace LocalExclusionSigns

variable {p : ℕ} {f : ℕ → ℤ} (H : LocalExclusionSigns p f)
include H

theorem defectA_small (hp2 : p % 2 = 1) {n : ℕ} (hn : 0 < n) (hhi : 4 * n < p) :
    defectA p f n = 0 := by
  have he : (-2 : ZMod p) * n = -((2 * n : ℕ) : ZMod p) := by push_cast; ring
  rw [defectA, he, oddCompletion_neg hp2,
    oddCompletion_nat (by omega) (by omega), oddCompletion_nat hn (by omega),
    H.mul_two n hn (by omega)]
  ring

omit H in
theorem defectA_wrap {n : ℕ} (hlo : p < 4 * n) (hhi : 2 * n < p) :
    defectA p f n = f (p - 2 * n) - f n := by
  have he : (-2 : ZMod p) * n = ((p - 2 * n : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega : 2 * n ≤ p), ZMod.natCast_self]; push_cast; ring
  rw [defectA, he, oddCompletion_nat (by omega) (by omega), oddCompletion_nat (by omega) hhi]

theorem defectA_nonneg (hp2 : p % 2 = 1) {n : ℕ} (hn : 0 < n) (hhi : 2 * n < p) :
    0 ≤ defectA p f n := by
  by_cases hs : 4 * n < p
  · rw [H.defectA_small hp2 hn hs]
  · rw [defectA_wrap (by omega) hhi]
    have h := H.double_reflection hn hhi
    omega

theorem defectA_upper {n : ℕ} (hlo : p < 3 * n) (hhi : 2 * n < p) :
    defectA p f n = 0 := by
  rw [defectA_wrap (by omega) hhi, (H.upper_third_eq hlo hhi).1]; omega

theorem defectA_support (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0) {n : ℕ}
    (hn : 0 < n) (hhi : 2 * n < p) (hd : 0 < defectA p f n) :
    p < 4 * n ∧ 3 * n < p := by
  refine ⟨?_, ?_⟩
  · by_contra h
    rw [H.defectA_small hp2 hn (by omega)] at hd; omega
  · by_contra h
    rw [H.defectA_upper (by omega) hhi] at hd; omega

theorem defectB_small (hp2 : p % 2 = 1) {n : ℕ} (hn : 0 < n) (hhi : 6 * n < p) :
    defectB p f n = 0 := by
  have he : (-3 : ZMod p) * n = -((3 * n : ℕ) : ZMod p) := by push_cast; ring
  rw [defectB, he, oddCompletion_neg hp2,
    oddCompletion_nat (by omega) (by omega), oddCompletion_nat hn (by omega),
    H.mul_three n hn (by omega)]
  ring

omit H in
theorem defectB_middle {n : ℕ} (hlo : p < 6 * n) (hhi : 3 * n < p) :
    defectB p f n = f (p - 3 * n) - f n := by
  have he : (-3 : ZMod p) * n = ((p - 3 * n : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega : 3 * n ≤ p), ZMod.natCast_self]; push_cast; ring
  rw [defectB, he, oddCompletion_nat (by omega) (by omega), oddCompletion_nat (by omega) (by omega)]

theorem defectB_upper (hp2 : p % 2 = 1) {n : ℕ} (hlo : p < 3 * n) (hhi : 2 * n < p) :
    defectB p f n = 0 := by
  have he : (-3 : ZMod p) * n = -((3 * n - p : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega : p ≤ 3 * n), ZMod.natCast_self]; push_cast; ring
  rw [defectB, he, oddCompletion_neg hp2,
    oddCompletion_nat (by omega) (by omega), oddCompletion_nat (by omega) hhi]
  have h := (H.upper_third_eq hlo hhi).2
  omega

theorem defectB_nonneg (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0)
    {n : ℕ} (hn : 0 < n) (hhi : 2 * n < p) : 0 ≤ defectB p f n := by
  by_cases hs : 6 * n < p
  · rw [H.defectB_small hp2 hn hs]
  by_cases hu : p < 3 * n
  · rw [H.defectB_upper hp2 hu hhi]
  rw [defectB_middle (by omega) (by omega)]
  have h := H.reflection (show 0 < 3 * n by omega) (by omega)
  rw [H.mul_three n hn (by omega)] at h
  omega

theorem defects_eq_on_quarter {n : ℕ} (hlo : p < 4 * n) (hhi : 3 * n < p) :
    defectA p f n = defectB p f n := by
  rw [defectA_wrap hlo (by omega), defectB_middle (by omega) hhi]
  have hu := (H.upper_third_eq (n := p - 2 * n) (by omega) (by omega)).2
  have he : 3 * (p - 2 * n) - p = 2 * (p - 3 * n) := by omega
  rw [he, H.mul_two (p - 3 * n) (by omega) (by omega)] at hu
  omega

theorem defectB_lower_middle_eq_zero (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0)
    {n : ℕ} (hlo : p < 6 * n) (hhi : 4 * n < p) : defectB p f n = 0 := by
  have hsq := defect_commuting_square (f := f) (p := p) (n : ZMod p)
  have he2 : (-2 : ZMod p) * n = -((2 * n : ℕ) : ZMod p) := by push_cast; ring
  have he3 : (-3 : ZMod p) * n = ((p - 3 * n : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega : 3 * n ≤ p), ZMod.natCast_self]; push_cast; ring
  rw [he2, defectB_neg hp2, H.defectB_upper hp2 (n := 2 * n) (by omega) (by omega),
    H.defectA_small hp2 (by omega) hhi, he3] at hsq
  have ha := H.defectA_nonneg hp2 (n := p - 3 * n) (by omega) (by omega)
  have hb := H.defectB_nonneg hp2 hp3 (n := n) (by omega) (by omega)
  omega

theorem defects_eq_nat (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0)
    {n : ℕ} (hn : 0 < n) (hhi : 2 * n < p) : defectA p f n = defectB p f n := by
  by_cases hu : p < 3 * n
  · rw [H.defectA_upper hu hhi, H.defectB_upper hp2 hu hhi]
  have hthird : 3 * n < p := by omega
  by_cases hq : p < 4 * n
  · exact H.defects_eq_on_quarter hq hthird
  have hquarter : 4 * n < p := by omega
  rw [H.defectA_small hp2 hn hquarter]
  by_cases hs : 6 * n < p
  · rw [H.defectB_small hp2 hn hs]
  · rw [H.defectB_lower_middle_eq_zero hp2 hp3 (by omega) hquarter]

theorem defects_eq [NeZero p] (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0) (x : ZMod p) :
    defectA p f x = defectB p f x := by
  by_cases hx : x = 0
  · simp [hx, defectA_zero, defectB_zero]
  obtain ⟨n, hn, hhi, h | h⟩ := centralRepresentative hp2 hx
  · rw [h]; exact H.defects_eq_nat hp2 hp3 hn hhi
  · rw [h, defectA_neg hp2, defectB_neg hp2, H.defects_eq_nat hp2 hp3 hn hhi]

theorem completion_two_eq_three [NeZero p] (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0) (x : ZMod p) :
    oddCompletion p f (2 * x) = oddCompletion p f (3 * x) := by
  have hd := H.defects_eq hp2 hp3 x
  simp only [defectA, defectB, neg_mul, oddCompletion_neg hp2] at hd
  omega

theorem defectA_two_eq_three [NeZero p] (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0) (x : ZMod p) :
    defectA p f (2 * x) = defectA p f (3 * x) := by
  have h1 := H.completion_two_eq_three hp2 hp3 x
  have h2 := H.completion_two_eq_three hp2 hp3 (-2 * x)
  have he2 : (2 : ZMod p) * (-2 * x) = -2 * (2 * x) := by ring
  have he3 : (3 : ZMod p) * (-2 * x) = -2 * (3 * x) := by ring
  rw [he2, he3] at h2
  simp only [defectA]
  rw [h1, h2]

theorem defectA_eq_zero_nat [Fact p.Prime] (hpgt : 3 < p)
    (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0) {n : ℕ} (hn : 0 < n) (hhi : 2 * n < p) :
    defectA p f n = 0 := by
  by_contra hne
  have hnonneg := H.defectA_nonneg hp2 hn hhi
  have hd : 0 < defectA p f n := by omega
  obtain ⟨hnlo, hnhi⟩ := H.defectA_support hp2 hp3 hn hhi hd
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro he
    have hv := congrArg ZMod.val he
    simp only [ZMod.val_ofNat, ZMod.val_zero] at hv
    rw [Nat.mod_eq_of_lt hpgt] at hv
    omega
  let z : ZMod p := (n : ZMod p) / 3
  have hz : 3 * z = (n : ZMod p) := by dsimp [z]; field_simp
  have hd23 := H.defectA_two_eq_three hp2 hp3 z
  rw [hz] at hd23
  have hdy : 0 < defectA p f (2 * z) := by omega
  have hy : 2 * z ≠ 0 := by
    intro he; rw [he, defectA_zero] at hdy; omega
  obtain ⟨m, hm, hmhi, he | he⟩ := centralRepresentative hp2 hy
  · rw [he] at hdy
    obtain ⟨hmlo, hmthird⟩ := H.defectA_support hp2 hp3 hm hmhi hdy
    have hc : ((3 * m : ℕ) : ZMod p) = ((2 * n : ℕ) : ZMod p) := by
      push_cast
      calc
        (3 : ZMod p) * m = 3 * (2 * z) := by rw [he]
        _ = 2 * (3 * z) := by ring
        _ = 2 * (n : ZMod p) := by rw [hz]
    have hv := congrArg ZMod.val hc
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt hmthird, Nat.mod_eq_of_lt hhi] at hv
    omega
  · rw [he, defectA_neg hp2] at hdy
    have hnm := H.defectA_nonneg hp2 hm hmhi
    omega

theorem exact_mul_two [Fact p.Prime] (hpgt : 3 < p)
    (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0) (x : ZMod p) :
    oddCompletion p f (2 * x) = -oddCompletion p f x := by
  have hd : defectA p f x = 0 := by
    by_cases hx : x = 0
    · simp [hx, defectA_zero]
    obtain ⟨n, hn, hhi, h | h⟩ := centralRepresentative hp2 hx
    · rw [h]; exact H.defectA_eq_zero_nat hpgt hp2 hp3 hn hhi
    · rw [h, defectA_neg hp2, H.defectA_eq_zero_nat hpgt hp2 hp3 hn hhi]; omega
  simp only [defectA, neg_mul, oddCompletion_neg hp2] at hd
  omega

theorem exact_mul_three [Fact p.Prime] (hpgt : 3 < p)
    (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0) (x : ZMod p) :
    oddCompletion p f (3 * x) = -oddCompletion p f x := by
  have hd : defectB p f x = 0 := by
    rw [← H.defects_eq hp2 hp3 x]
    by_cases hx : x = 0
    · simp [hx, defectA_zero]
    obtain ⟨n, hn, hhi, h | h⟩ := centralRepresentative hp2 hx
    · rw [h]; exact H.defectA_eq_zero_nat hpgt hp2 hp3 hn hhi
    · rw [h, defectA_neg hp2, H.defectA_eq_zero_nat hpgt hp2 hp3 hn hhi]; omega
  simp only [defectB, neg_mul, oddCompletion_neg hp2] at hd
  omega

end LocalExclusionSigns
end GeneralizedGoldbach.Liouville
