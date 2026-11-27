import GeneralizedGoldbach.Liouville.Symmetry
import GeneralizedGoldbach.Liouville.Descent
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.IntervalCases

/-!
# Finite-Spectrum Rigidity & Lacunary Legendre-Tower Dichotomy
(`GeneralizedGoldbach.MultiplicativeDichotomy`)

Formalizes the algebraic and arithmetic rigidity core of our general dichotomy theorem for
completely multiplicative sign functions `f : ℕ → {-1, +1}`:

1. **Unique Non-Principal Quadratic Character Theorem (`char_eq_legendreSym_of_mul_of_two_neg`)**:
   Any multiplicative map `F : ZMod p → ℤ` (`p > 3` prime) taking `{±1}` on units with `F 2 = -1`
   agrees identically with `legendreSym p` on `{1, …, p - 1}`.
2. **Prime & Even-Prime Character Rigidity (`even_prime_samesign_character_rigidity`,
   `prime_mixed_character_rigidity`)**:
   For any completely multiplicative `f : ℕ → {±1}` with `f(2) = f(3) = -1`:
   - If `2p` (`p > 3` prime) misses `(+1, +1)`, then `p % 4 = 3` and `f(n) = legendreSym p n`
     for all `0 < n < p / 2` (forcing every prime quadratic residue `q < p / 2` to satisfy `f(q) = +1`).
   - If `p ≥ 5` (`p` prime) misses `(+1, -1)`, then `p % 4 = 1` and `f(n) = legendreSym p n`
     for all `0 < n < p` (forcing every prime quadratic residue `q < p` to satisfy `f(q) = +1`).
3. **`p`-Adic Lifting Rigidity (`pAdic_mixed_character_rigidity`)**:
   For any prime `p ≥ 5` and `k ≥ 1`, if `p ^ k` misses `(+1, -1)`, then `p % 4 = 1` and
   `f(n) = legendreSym p n` for **every** integer `1 ≤ n < p ^ k` coprime to `p`.
4. **Lacunary Legendre-Tower Stage Extremality (`legendre_tower_stage_extremal`)**:
   Conversely, at any odd prime `p`, if `f(q) = legendreSym p q` on all primes `q < p`, then
   `f(p - a) = ±f(a)` across `1 ≤ a ≤ p - 1`, driving the binary correlation
   `∑_{a=1}^{p-1} f(a) f(p - a)` to the extremal boundary `±(p - 1)` and eliminating either both
   mixed-sign patterns (`p % 4 = 1`) or both same-sign patterns (`p % 4 = 3`).
-/

namespace GeneralizedGoldbach.MultiplicativeDichotomy

open scoped BigOperators
open GeneralizedGoldbach.Liouville

/-- Predicate for a completely multiplicative sign function `f : ℕ → {±1}` on `ℕ₊`. -/
structure IsCompletelyMulSign (f : ℕ → ℤ) : Prop where
  map_one : f 1 = 1
  sign : ∀ n : ℕ, 0 < n → f n = 1 ∨ f n = -1
  map_mul : ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a * f b

/-- Binary additive sign-pattern existence for a general function `f : ℕ → ℤ`. -/
def HasMulPair (f : ℕ → ℤ) (s t : ℤ) (N : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = N ∧ f a = s ∧ f b = t

theorem HasMulPair.symm {f : ℕ → ℤ} {s t : ℤ} {N : ℕ} (h : HasMulPair f s t N) :
    HasMulPair f t s N := by
  rcases h with ⟨a, b, ha, hb, hab, hsa, htb⟩
  exact ⟨b, a, hb, ha, by omega, htb, hsa⟩

theorem HasMulPair.scale {f : ℕ → ℤ} (hf : IsCompletelyMulSign f) {s t : ℤ} {N c : ℕ}
    (h : HasMulPair f s t N) (hc : 0 < c) :
    HasMulPair f (f c * s) (f c * t) (c * N) := by
  rcases h with ⟨a, b, ha, hb, hab, hsa, htb⟩
  refine ⟨c * a, c * b, Nat.mul_pos hc ha, Nat.mul_pos hc hb, ?_, ?_, ?_⟩
  · rw [← mul_add, hab]
  · rw [hf.map_mul c a hc ha, hsa]
  · rw [hf.map_mul c b hc hb, htb]

theorem hasMulPair_mixed_of_dvd {f : ℕ → ℤ} (hf : IsCompletelyMulSign f) {M N : ℕ}
    (hN : 0 < N) (hdvd : M ∣ N) (hM : HasMulPair f 1 (-1) M) :
    HasMulPair f 1 (-1) N := by
  rcases hdvd with ⟨k, rfl⟩
  have hk : 0 < k := Nat.pos_of_mul_pos_left hN
  have hsc : HasMulPair f (f k * 1) (f k * (-1)) (M * k) := by
    rw [mul_comm M k]
    exact hM.scale hf hk
  rcases hf.sign k hk with hfk | hfk
  · rw [hfk, one_mul, one_mul] at hsc
    exact hsc
  · rw [hfk] at hsc
    norm_num at hsc
    exact hsc.symm

/-! ### Part 1: Unique Non-Principal Quadratic Character Lemma on `ZMod p` -/

theorem legendreSym_congr_zmod (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (h : (a : ZMod p) = (b : ZMod p)) :
    legendreSym p a = legendreSym p b := by
  simp only [legendreSym]
  rw [h]

/-- Any `{±1}`-valued multiplicative map on `(ZMod p)ˣ` sending `2 ↦ -1` equals `legendreSym p`. -/
theorem char_eq_legendreSym_of_mul_of_two_neg (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (F : ZMod p → ℤ)
    (hsign : ∀ x : ZMod p, x ≠ 0 → F x = 1 ∨ F x = -1)
    (hmul : ∀ x y : ZMod p, F (x * y) = F x * F y)
    (hF2 : F 2 = -1) :
    ∀ n : ℕ, 0 < n → n < p → F (n : ZMod p) = legendreSym p n := by
  have hsq1 : ∀ x : ZMod p, x ≠ 0 → IsSquare x → F x = 1 := by
    rintro x hx ⟨y, hy⟩
    have hy0 : y ≠ 0 := by intro he; apply hx; simp [he] at hy; exact hy
    rw [hy, hmul y y]
    rcases hsign y hy0 with hs | hs <;> rw [hs] <;> norm_num
  have h2nz : (2 : ZMod p) ≠ 0 := natCast_ne_zero_of_lt (by omega : 0 < 2) (by omega : 2 < p)
  have h2_not_sq : ¬ IsSquare (2 : ZMod p) := by
    intro hsq
    have := hsq1 2 h2nz hsq
    omega
  have hleg2 : legendreSym p 2 = -1 :=
    (legendreSym.eq_neg_one_iff p).mpr (by simpa using h2_not_sq)
  intro n hn hnp
  have hn0 : (n : ZMod p) ≠ 0 := natCast_ne_zero_of_lt hn hnp
  have hn0_int : ((n : ℤ) : ZMod p) ≠ 0 := by simpa using hn0
  by_cases hsq : IsSquare (n : ZMod p)
  · have h1 := hsq1 (n : ZMod p) hn0 hsq
    have hl1 : legendreSym p n = 1 := (legendreSym.eq_one_iff p hn0_int).mpr (by simpa using hsq)
    omega
  · have hl_neg : legendreSym p n = -1 := (legendreSym.eq_neg_one_iff p).mpr (by simpa using hsq)
    have hl2n : legendreSym p (2 * (n : ℤ)) = 1 := by
      rw [legendreSym.mul, hleg2, hl_neg]; norm_num
    have h2n0 : (((2 * (n : ℤ)) : ℤ) : ZMod p) ≠ 0 := by
      push_cast; exact mul_ne_zero h2nz hn0
    have h2n_sq : IsSquare ((2 : ZMod p) * (n : ZMod p)) := by
      simpa using (legendreSym.eq_one_iff p h2n0).mp hl2n
    have hF2n : F ((2 : ZMod p) * (n : ZMod p)) = 1 :=
      hsq1 _ (mul_ne_zero h2nz hn0) h2n_sq
    rw [hmul 2 n, hF2] at hF2n
    omega

/-! ### Part 2: Prime & Even-Prime Character Rigidity -/

/-- **Theorem (`even_prime_samesign_character_rigidity`)**:
If `f` is completely multiplicative with `f(2) = f(3) = -1` and `2p` (`p > 3` prime) misses
`(+1, +1)`, then `p % 4 = 3` and `f(n) = legendreSym p n` for all `0 < n < p / 2`. -/
theorem even_prime_samesign_character_rigidity {f : ℕ → ℤ} (hf : IsCompletelyMulSign f)
    (hf2 : f 2 = -1) (hf3 : f 3 = -1) {p : ℕ} [hp_fact : Fact p.Prime] (hp3 : 3 < p)
    (hmiss : ¬ HasMulPair f 1 1 (2 * p)) :
    p % 4 = 3 ∧ ∀ n : ℕ, 0 < n → 2 * n < p → f n = legendreSym p n := by
  have hp : p.Prime := hp_fact.out
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hpmod3 : p % 3 ≠ 0 := by
    intro hz
    have he := (hp.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  have H : LocalExclusionSigns p f := by
    refine ⟨fun n hn _ => hf.sign n hn, ?_, ?_, ?_⟩
    · intro n hn _
      rw [hf.map_mul 2 n (by omega) hn, hf2, neg_one_mul]
    · intro n hn _
      rw [hf.map_mul 3 n (by omega) hn, hf3, neg_one_mul]
    · intro a b ha hb hab hs
      exact hmiss ⟨a, b, ha, hb, hab, hs.1, hs.2⟩
  let F := oddCompletion p f
  have hF0 : F 0 = 0 := oddCompletion_zero p f
  have hF1 : F 1 = 1 := oddCompletion_one (by omega) hf.map_one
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
      have hab_pos : 0 < a * b := Nat.mul_pos ha hb
      have ha' : 2 * a < p := by nlinarith
      have hb' : 2 * b < p := by nlinarith
      dsimp only [F]
      rw [oddCompletion_nat (f := f) hab_pos hab,
        oddCompletion_nat (f := f) ha ha',
        oddCompletion_nat (f := f) hb hb',
        hf.map_mul a b ha hb])
  have hchar := char_eq_legendreSym_of_mul_of_two_neg p hp3 F hsign hmul h2
  have hp4 : p % 4 = 3 := by
    by_contra h
    rcases ZMod.exists_sq_eq_neg_one_iff.mpr h with ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      intro he; simp [he] at hy
    have hFy := hmul y y
    rw [← hy, hm1] at hFy
    rcases hsign y hy0 with hs | hs <;> rw [hs] at hFy <;> norm_num at hFy
  refine ⟨hp4, fun n hn hnhalf => ?_⟩
  rw [← oddCompletion_nat (f := f) hn hnhalf]
  exact hchar n hn (by omega)

/-- Even completion on `ZMod p` for an arbitrary `f : ℕ → ℤ`. -/
def evenCompletionGen (p : ℕ) (f : ℕ → ℤ) (x : ZMod p) : ℤ :=
  if x = 0 then 0 else f x.val

/-- **Theorem (`prime_mixed_character_rigidity`)**:
If `f` is completely multiplicative with `f(2) = f(3) = -1` and `p ≥ 5` (`p` prime) misses
`(+1, -1)`, then `p % 4 = 1` and `f(n) = legendreSym p n` for **every** `0 < n < p`. -/
theorem prime_mixed_character_rigidity {f : ℕ → ℤ} (hf : IsCompletelyMulSign f)
    (hf2 : f 2 = -1) (hf3 : f 3 = -1) {p : ℕ} [hp_fact : Fact p.Prime] (hp5 : 5 ≤ p)
    (hmiss : ¬ HasMulPair f 1 (-1) p) :
    p % 4 = 1 ∧ ∀ n : ℕ, 0 < n → n < p → f n = legendreSym p n := by
  have hp : p.Prime := hp_fact.out
  by_cases hp_eq5 : p = 5
  · subst hp_eq5
    refine ⟨by decide, fun n hn hnp => ?_⟩
    have hf4 : f 4 = 1 := by
      show f (2 * 2) = 1
      rw [hf.map_mul 2 2 (by omega) (by omega), hf2]; ring
    interval_cases n
    · rw [hf.map_one]; decide +revert
    · rw [hf2]; decide +revert
    · rw [hf3]; decide +revert
    · rw [hf4]; decide +revert
  have hp7 : 7 ≤ p := by
    by_cases hp6 : p = 6
    · subst hp6; exact absurd hp (by decide)
    · omega
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hrefl : ∀ n : ℕ, 0 < n → n < p → f (p - n) = f n := by
    intro n hn hnp
    rcases hf.sign n hn with h1 | h1 <;>
      rcases hf.sign (p - n) (by omega) with h2 | h2
    · omega
    · exfalso; exact hmiss ⟨n, p - n, hn, by omega, by omega, h1, h2⟩
    · exfalso; exact hmiss ⟨p - n, n, by omega, hn, by omega, h2, h1⟩
    · omega
  let F : ZMod p → ℤ := evenCompletionGen p f
  have hF0 : F 0 = 0 := by simp [F, evenCompletionGen]
  have hFnat : ∀ n : ℕ, 0 < n → n < p → F (n : ZMod p) = f n := by
    intro n hn hnp
    have hnz : (n : ZMod p) ≠ 0 := natCast_ne_zero_of_lt hn hnp
    simp only [F, evenCompletionGen, hnz, ↓reduceIte, ZMod.val_natCast, Nat.mod_eq_of_lt hnp]
  have hF1 : F 1 = 1 := by simpa [hf.map_one] using hFnat 1 (by omega) (by omega)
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
      hf.map_mul 2 n (by omega) hn, hf2, neg_one_mul]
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
        hf.map_mul 3 n (by omega) hn, hf3, neg_one_mul]
    · have hp3n : p < 3 * n := by
        have hne : 3 * n ≠ p := by
          intro he; have := hp.eq_one_or_self_of_dvd 3 ⟨n, he.symm⟩; omega
        omega
      let u := p - 2 * n
      let v := 3 * n - p
      have hev : (3 : ZMod p) * n = (v : ZMod p) := by
        dsimp [v]; rw [Nat.cast_sub hp3n.le, ZMod.natCast_self]; push_cast; ring
      rw [hev, hFnat v (by dsimp [v]; omega) (by dsimp [v]; omega), hFnat n hn (by omega)]
      have hsum : p - 3 * u = 2 * v := by dsimp [u, v]; omega
      have hr1 := hrefl (3 * u) (by dsimp [u]; omega) (by dsimp [u]; omega)
      rw [hsum, hf.map_mul 2 v (by omega) (by dsimp [v]; omega),
        hf.map_mul 3 u (by omega) (by dsimp [u]; omega), hf2, hf3] at hr1
      have hr2 := hrefl (2 * n) (by omega) hhi
      have hu2n : p - 2 * n = u := rfl
      rw [hu2n, hf.map_mul 2 n (by omega) hn, hf2] at hr2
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
    simp only [F, evenCompletionGen, hx, ↓reduceIte]
    exact hf.sign x.val hvpos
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
        hf.map_mul a b ha hb])
  have hchar := char_eq_legendreSym_of_mul_of_two_neg p (by omega) F hsign hmul h2
  have hval : ∀ n : ℕ, 0 < n → n < p → f n = legendreSym p n := by
    intro n hn hnp
    rw [← hFnat n hn hnp]
    exact hchar n hn hnp
  have hp4 : p % 4 = 1 := by
    have hpm1 := hchar (p - 1) (by omega) (by omega)
    have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self]; ring
    rw [hcast, hm1] at hpm1
    have hcast_int : (((p - 1 : ℕ) : ℤ) : ZMod p) = ((-1 : ℤ) : ZMod p) := by
      simpa using hcast
    have hleg_m1 : legendreSym p (-1) = 1 := by
      rw [← legendreSym_congr_zmod p hcast_int]
      exact hpm1.symm
    have hsq_m1 : IsSquare (-1 : ZMod p) := by
      simpa using (legendreSym.eq_one_iff p (by simp : ((-1 : ℤ) : ZMod p) ≠ 0)).mp hleg_m1
    have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq_m1
    omega
  exact ⟨hp4, hval⟩

/-! ### Part 3: `p`-Adic Lifting Rigidity (`pAdic_mixed_character_rigidity`) -/

private theorem exists_pow_sandwich {p k n : ℕ} (hlo : p < n) (hhi : n < p ^ k) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ k ∧ p ^ (j - 1) ≤ n ∧ n < p ^ j := by
  induction k with
  | zero => simp at hhi; omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp at hhi; omega
    by_cases hlt : n < p ^ m
    · obtain ⟨j, hj2, hjm, h1, h2⟩ := ih hlt
      exact ⟨j, hj2, by omega, h1, h2⟩
    · exact ⟨m + 1, by omega, le_rfl, Nat.le_of_not_gt hlt, hhi⟩

/-- **Theorem (`pAdic_mixed_character_rigidity`)**:
If `f` is completely multiplicative with `f(2) = f(3) = -1` and `p ^ k` (`p ≥ 5` prime, `k ≥ 1`)
misses `(+1, -1)`, then `p % 4 = 1` and `f(n) = legendreSym p n` for **every** `1 ≤ n < p ^ k`
coprime to `p` (`¬ (p ∣ n)`). -/
theorem pAdic_mixed_character_rigidity {f : ℕ → ℤ} (hf : IsCompletelyMulSign f)
    (hf2 : f 2 = -1) (hf3 : f 3 = -1) {p k : ℕ} [hp_fact : Fact p.Prime]
    (hp5 : 5 ≤ p) (hk : 1 ≤ k) (hmiss : ¬ HasMulPair f 1 (-1) (p ^ k)) :
    p % 4 = 1 ∧ ∀ n : ℕ, 0 < n → n < p ^ k → ¬ (p ∣ n) → f n = legendreSym p n := by
  have hp : p.Prime := hp_fact.out
  have hpk_pos : 0 < p ^ k := Nat.pow_pos hp.pos
  have hmiss_pow : ∀ j : ℕ, 1 ≤ j → j ≤ k → ¬ HasMulPair f 1 (-1) (p ^ j) := by
    intro j hj1 hjk hmj
    have hdvd : p ^ j ∣ p ^ k := Nat.pow_dvd_pow p hjk
    exact hmiss (hasMulPair_mixed_of_dvd hf hpk_pos hdvd hmj)
  have hbase := prime_mixed_character_rigidity hf hf2 hf3 (p := p) hp5
    (by simpa using hmiss_pow 1 le_rfl hk)
  refine ⟨hbase.1, ?_⟩
  have hleg_m1 : legendreSym p (-1) = 1 := by
    have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    exact (legendreSym.eq_one_iff p (by simp : ((-1 : ℤ) : ZMod p) ≠ 0)).mpr (by simpa using hsq)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hnpk hndiv
    by_cases hltp : n < p
    · exact hbase.2 n hn hltp
    have hp_lt_n : p < n := by
      have hne : n ≠ p := fun he => hndiv (by rw [he])
      omega
    by_cases hnpr : n.Prime
    · obtain ⟨j, hj2, hjk, hjlo, hjhi⟩ := exists_pow_sandwich hp_lt_n hnpk
      have hjlo_strict : p ^ (j - 1) < n := by
        have hne : n ≠ p ^ (j - 1) := by
          intro he
          apply hndiv
          rw [he]
          exact dvd_pow_self p (by omega)
        omega
      let t := p ^ j / n
      let r := p ^ j % n
      have hdiv : t * n + r = p ^ j := by
        dsimp [t, r]; simpa [Nat.mul_comm] using Nat.div_add_mod (p ^ j) n
      have ht_pos : 0 < t := Nat.div_pos hjhi.le hn
      have ht_lt_p : t < p := by
        dsimp [t]
        apply Nat.div_lt_of_lt_mul
        have hpow : p ^ j = p * p ^ (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
        rw [hpow, Nat.mul_comm n p]
        exact Nat.mul_lt_mul_of_pos_left hjlo_strict hp.pos
      have hr_lt_n : r < n := Nat.mod_lt _ hn
      have hr_pos : 0 < r := by
        by_contra hr0
        have hrz : r = 0 := by omega
        have hndvd : n ∣ p ^ j := Nat.dvd_of_mod_eq_zero hrz
        have hnp : n ∣ p := hnpr.dvd_of_dvd_pow hndvd
        have := Nat.le_of_dvd hp.pos hnp
        omega
      have hp_ndvd_t : ¬ (p ∣ t) := Nat.not_dvd_of_pos_of_lt ht_pos ht_lt_p
      have hp_ndvd_r : ¬ (p ∣ r) := by
        intro hpr
        have hpj : p ∣ p ^ j := dvd_pow_self p (by omega)
        have hptn : p ∣ t * n := by
          have hsub : p ^ j - r = t * n := by omega
          rw [← hsub]
          exact Nat.dvd_sub hpj hpr
        rcases hp.dvd_mul.mp hptn with hpt | hpn
        · exact hp_ndvd_t hpt
        · exact hndiv hpn
      have hrefl_j : f (t * n) = f r := by
        have hmj := hmiss_pow j (by omega) hjk
        rcases hf.sign (t * n) (Nat.mul_pos ht_pos hn) with h1 | h1 <;>
          rcases hf.sign r hr_pos with h2 | h2
        · omega
        · exfalso; exact hmj ⟨t * n, r, Nat.mul_pos ht_pos hn, hr_pos, hdiv, h1, h2⟩
        · exfalso; exact hmj ⟨r, t * n, hr_pos, Nat.mul_pos ht_pos hn, by omega, h2, h1⟩
        · omega
      rw [hf.map_mul t n ht_pos hn] at hrefl_j
      have hft : f t = legendreSym p t :=
        ih t (by omega) ht_pos (by omega) hp_ndvd_t
      have hfr : f r = legendreSym p r :=
        ih r hr_lt_n hr_pos (by omega) hp_ndvd_r
      have hcast_pj : ((p ^ j : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_pow, ZMod.natCast_self, zero_pow (by omega)]
      have hcast_eq : ((r : ℤ) : ZMod p) = ((-((t : ℤ) * (n : ℤ)) : ℤ) : ZMod p) := by
        have hc := congrArg (fun m : ℕ => (m : ZMod p)) hdiv
        rw [hcast_pj] at hc
        push_cast at hc ⊢
        linear_combination hc
      have hleg_r : legendreSym p r = legendreSym p t * legendreSym p n := by
        rw [legendreSym_congr_zmod p hcast_eq,
          show -((t : ℤ) * (n : ℤ)) = (-1) * ((t : ℤ) * (n : ℤ)) by ring,
          legendreSym.mul, legendreSym.mul, hleg_m1, one_mul]
      have ht_sq : f t * f t = 1 := by
        rcases hf.sign t ht_pos with hs | hs <;> rw [hs] <;> norm_num
      calc
        f n = f t * (f t * f n) := by rw [← mul_assoc, ht_sq, one_mul]
        _ = f t * f r := by rw [hrefl_j]
        _ = legendreSym p t * (legendreSym p t * legendreSym p n) := by
          rw [hft, hfr, hleg_r]
        _ = (f t * f t) * legendreSym p n := by rw [← hft]; ring
        _ = legendreSym p n := by rw [ht_sq, one_mul]
    · obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hnpr
      subst hab
      have ha0 : 0 < a := by nlinarith
      have hb0 : 0 < b := by nlinarith
      have hp_na : ¬ (p ∣ a) := fun h => hndiv (dvd_mul_of_dvd_left h b)
      have hp_nb : ¬ (p ∣ b) := fun h => hndiv (dvd_mul_of_dvd_right h a)
      rw [hf.map_mul a b ha0 hb0,
        ih a ha ha0 (by omega) hp_na,
        ih b hb hb0 (by omega) hp_nb,
        Nat.cast_mul, legendreSym.mul]

/-! ### Part 4: Lacunary Legendre-Tower Stage Extremality (`legendre_tower_stage_extremal`) -/

theorem eq_legendreSym_below_prime_of_primes {f : ℕ → ℤ} (hf : IsCompletelyMulSign f)
    {p : ℕ} [Fact p.Prime]
    (hprimes : ∀ q : ℕ, q.Prime → q < p → f q = legendreSym p q) :
    ∀ n : ℕ, 0 < n → n < p → f n = legendreSym p n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hnp
    by_cases hn1 : n = 1
    · subst hn1; rw [hf.map_one]; simp
    by_cases hnpr : n.Prime
    · exact hprimes n hnpr hnp
    · obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hnpr
      subst hab
      have ha0 : 0 < a := by nlinarith
      have hb0 : 0 < b := by nlinarith
      rw [hf.map_mul a b ha0 hb0,
        ih a ha ha0 (by omega),
        ih b hb hb0 (by omega),
        Nat.cast_mul, legendreSym.mul]

/-- **Theorem (`legendre_tower_stage_extremal`)**:
At any odd prime `p`, if `f : ℕ → {±1}` is completely multiplicative and agrees with `legendreSym p`
on all primes `q < p`, then:
- If `p % 4 = 1`: `∑_{a=1}^{p-1} f(a) f(p - a) = p - 1` and `p` misses both `(+1, -1)` and `(-1, +1)`.
- If `p % 4 = 3`: `∑_{a=1}^{p-1} f(a) f(p - a) = -(p - 1)` and `p` misses both `(+1, +1)` and `(-1, -1)`. -/
theorem legendre_tower_stage_extremal {f : ℕ → ℤ} (hf : IsCompletelyMulSign f)
    {p : ℕ} [hp_fact : Fact p.Prime] (hp2 : p ≠ 2)
    (hprimes : ∀ q : ℕ, q.Prime → q < p → f q = legendreSym p q) :
    (p % 4 = 1 →
      (∑ a ∈ Finset.Icc 1 (p - 1), f a * f (p - a)) = (p : ℤ) - 1 ∧
      ¬ HasMulPair f 1 (-1) p ∧ ¬ HasMulPair f (-1) 1 p) ∧
    (p % 4 = 3 →
      (∑ a ∈ Finset.Icc 1 (p - 1), f a * f (p - a)) = -((p : ℤ) - 1) ∧
      ¬ HasMulPair f 1 1 p ∧ ¬ HasMulPair f (-1) (-1) p) := by
  have hp : p.Prime := hp_fact.out
  have hval := eq_legendreSym_below_prime_of_primes hf hprimes
  have hp_pos : 2 < p := by
    have := hp.two_le; omega
  have hrefl_gen : ∀ a : ℕ, 0 < a → a < p → f (p - a) = legendreSym p (-1) * f a := by
    intro a ha hap
    rw [hval (p - a) (by omega) (by omega), hval a ha hap]
    have hcast : (((p - a : ℕ) : ℤ) : ZMod p) = ((-(a : ℤ) : ℤ) : ZMod p) := by
      push_cast [Nat.cast_sub hap.le]
      rw [ZMod.natCast_self]; ring
    rw [legendreSym_congr_zmod p hcast,
      show -(a : ℤ) = (-1) * (a : ℤ) by ring, legendreSym.mul]
  constructor
  · intro hp4
    have hleg_m1 : legendreSym p (-1) = 1 := by
      have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
      exact (legendreSym.eq_one_iff p (by simp : ((-1 : ℤ) : ZMod p) ≠ 0)).mpr (by simpa using hsq)
    have hsame : ∀ a : ℕ, 0 < a → a < p → f (p - a) = f a := by
      intro a ha hap; rw [hrefl_gen a ha hap, hleg_m1, one_mul]
    refine ⟨?_, ?_, ?_⟩
    · calc
        (∑ a ∈ Finset.Icc 1 (p - 1), f a * f (p - a))
          = ∑ _a ∈ Finset.Icc 1 (p - 1), (1 : ℤ) := by
            refine Finset.sum_congr rfl (fun a ha => ?_)
            rw [Finset.mem_Icc] at ha
            rw [hsame a ha.1 (by omega)]
            rcases hf.sign a ha.1 with hs | hs <;> rw [hs] <;> norm_num
        _ = (p : ℤ) - 1 := by simp [Nat.card_Icc]; omega
    · rintro ⟨a, b, ha, hb, hab, hfa, hfb⟩
      have := hsame a ha (by omega)
      rw [show p - a = b by omega, hfa, hfb] at this; omega
    · rintro ⟨a, b, ha, hb, hab, hfa, hfb⟩
      have := hsame a ha (by omega)
      rw [show p - a = b by omega, hfa, hfb] at this; omega
  · intro hp4
    have hleg_m1 : legendreSym p (-1) = -1 := by
      have hnsq : ¬ IsSquare (-1 : ZMod p) := fun hsq =>
        (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
      exact (legendreSym.eq_neg_one_iff p).mpr (by simpa using hnsq)
    have hopp : ∀ a : ℕ, 0 < a → a < p → f (p - a) = -f a := by
      intro a ha hap; rw [hrefl_gen a ha hap, hleg_m1, neg_one_mul]
    refine ⟨?_, ?_, ?_⟩
    · calc
        (∑ a ∈ Finset.Icc 1 (p - 1), f a * f (p - a))
          = ∑ _a ∈ Finset.Icc 1 (p - 1), (-1 : ℤ) := by
            refine Finset.sum_congr rfl (fun a ha => ?_)
            rw [Finset.mem_Icc] at ha
            rw [hopp a ha.1 (by omega)]
            rcases hf.sign a ha.1 with hs | hs <;> rw [hs] <;> norm_num
        _ = -((p : ℤ) - 1) := by simp [Nat.card_Icc]; omega
    · rintro ⟨a, b, ha, hb, hab, hfa, hfb⟩
      have := hopp a ha (by omega)
      rw [show p - a = b by omega, hfa, hfb] at this; omega
    · rintro ⟨a, b, ha, hb, hab, hfa, hfb⟩
      have := hopp a ha (by omega)
      rw [show p - a = b by omega, hfa, hfb] at this; omega

end GeneralizedGoldbach.MultiplicativeDichotomy
