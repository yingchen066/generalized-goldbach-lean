import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hayes's Polynomial Goldbach Theorem over `ℤ[X]`
(`GeneralizedGoldbach.Polynomial`)

Proves unconditionally — using **zero** `sorry` and **zero** analytic/Dirichlet machinery —
David R. Hayes's 1965 theorem (*Amer. Math. Monthly* **72**, 45–46):

* `int_polynomial_goldbach`:
  Every polynomial `f : Polynomial ℤ` of degree `d = f.natDegree ≥ 1` admits a decomposition
  `f = g + h` into **two irreducible polynomials `g, h : Polynomial ℤ` of the same degree `d`**.

## Proof Architecture
1. Split `a_d := f.leadingCoeff ≠ 0` as `u + v = a_d` where `u ∈ {1, -1}` is a unit (`u = -1` if
   `a_d = 1`, else `u = 1`) and `v = a_d - u ≠ 0`.
2. Choose two primes `5 ≤ p < q` strictly exceeding `v.natAbs`.
   - Since `g.leadingCoeff = u = ±1`, `g` is automatically primitive (`isPrimitive_of_isCoprime_coeffs`)
     and `p ∤ g.leadingCoeff`.
   - For intermediate degrees `1 ≤ k < d`, decompose `f.coeff k = p * g_k + q * h_k` via Bézout
     (`isCoprime_int_of_nat_coprime`).
   - For the constant term `f.coeff 0`, solve `p * x_t + q * w_t = f.coeff 0` along the shifted
     Bézout family `w_t = 1 + v * y_t` (`t ∈ {0, 1, 2}`):
     * Every `w_t` satisfies `IsCoprime v (q * w_t)`, making `h` primitive for all `t`.
     * At most one `t ∈ {0, 1, 2}` has `p ∣ x_t` and at most one has `q ∣ w_t`; by 3-point
       pigeonhole, some `t ∈ {0, 1, 2}` avoids both, ensuring `p² ∤ g_0` and `q² ∤ h_0`.
3. Apply `Polynomial.IsEisensteinAt.irreducible` directly over `ℤ[X]` at `(p)` and `(q)`.
-/

namespace GeneralizedGoldbach.PolyGoldbach

open scoped BigOperators
open Polynomial

/-- Constructs a polynomial of formal degree at most `d` from a coefficient function `c : ℕ → ℤ`. -/
noncomputable def mkPolyOfCoeffs (d : ℕ) (c : ℕ → ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (c i)

theorem coeff_mkPolyOfCoeffs (d : ℕ) (c : ℕ → ℤ) (n : ℕ) :
    (mkPolyOfCoeffs d c).coeff n = if n ≤ d then c n else 0 := by
  unfold mkPolyOfCoeffs
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  by_cases hle : n ≤ d
  · have hlt : n < d + 1 := by omega
    simp [hle, hlt]
  · have hlt : ¬ (n < d + 1) := by omega
    simp [hle, hlt]

theorem natDegree_mkPolyOfCoeffs {d : ℕ} {c : ℕ → ℤ} (hcd : c d ≠ 0) :
    (mkPolyOfCoeffs d c).natDegree = d := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_mkPolyOfCoeffs]
    have hnot : ¬ (N ≤ d) := by omega
    simp [hnot]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_mkPolyOfCoeffs]
    simp [hcd]

theorem leadingCoeff_mkPolyOfCoeffs {d : ℕ} {c : ℕ → ℤ} (hcd : c d ≠ 0) :
    (mkPolyOfCoeffs d c).leadingCoeff = c d := by
  rw [Polynomial.leadingCoeff, natDegree_mkPolyOfCoeffs hcd, coeff_mkPolyOfCoeffs]
  simp

/-- Any polynomial over `ℤ` having two coprime coefficients is primitive. -/
theorem isPrimitive_of_isCoprime_coeffs {g : Polynomial ℤ} {a b : ℕ}
    (hcop : IsCoprime (g.coeff a) (g.coeff b)) : g.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  rintro r ⟨q, hq⟩
  rcases hcop with ⟨u, v, huv⟩
  have ha : g.coeff a = r * q.coeff a := by rw [hq, Polynomial.coeff_C_mul]
  have hb : g.coeff b = r * q.coeff b := by rw [hq, Polynomial.coeff_C_mul]
  exact .of_mul_eq_one (u * q.coeff a + v * q.coeff b)
    (by linear_combination huv - u * ha - v * hb)

/-- Direct wrapper around `Polynomial.IsEisensteinAt.irreducible` over `ℤ[X]` for `p.Prime`. -/
theorem irreducible_of_int_eisenstein {g : Polynomial ℤ} {p : ℕ}
    (hp : p.Prime) (hd : 0 < g.natDegree) (hprim : g.IsPrimitive)
    (hlead : ¬ ((p : ℤ) ∣ g.leadingCoeff))
    (hmid : ∀ n : ℕ, n < g.natDegree → (p : ℤ) ∣ g.coeff n)
    (hconst : ¬ (((p : ℤ) ^ 2) ∣ g.coeff 0)) :
    Irreducible g := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int
  have heis : g.IsEisensteinAt P :=
    { leading := fun hm => hlead (Ideal.mem_span_singleton.mp hm)
      mem := fun hn => Ideal.mem_span_singleton.mpr (hmid _ hn)
      notMem := fun hm => by
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
        exact hconst hm }
  exact heis.irreducible hP_prime hprim hd

/-- Converts `Nat.Coprime a b` into Bézout `IsCoprime (a : ℤ) (b : ℤ)`. -/
theorem isCoprime_int_of_nat_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    IsCoprime (a : ℤ) (b : ℤ) := by
  refine ⟨Int.gcdA a b, Int.gcdB a b, ?_⟩
  have hab := Int.gcd_eq_gcd_ab (a : ℤ) (b : ℤ)
  have hgcd : Int.gcd (a : ℤ) (b : ℤ) = 1 := by
    unfold Int.gcd
    simp [h.gcd_eq_one]
  rw [hgcd] at hab
  linear_combination -hab

private theorem prime_coprime_of_gt {p m : ℕ} (hp : p.Prime) (hmpos : 0 < m) (hmp : m < p) :
    Nat.Coprime p m := by
  rw [hp.coprime_iff_not_dvd]
  exact Nat.not_dvd_of_pos_of_lt hmpos hmp

private theorem isCoprime_prime_int_of_natAbs_lt {p : ℕ} {v : ℤ}
    (hp : p.Prime) (hv0 : v ≠ 0) (hvp : v.natAbs < p) :
    IsCoprime (p : ℤ) v := by
  have hmpos : 0 < v.natAbs := Int.natAbs_pos.mpr hv0
  have hcopM : IsCoprime (p : ℤ) (v.natAbs : ℤ) :=
    isCoprime_int_of_nat_coprime (prime_coprime_of_gt hp hmpos hvp)
  rcases Int.natAbs_eq v with hv | hv
  · rwa [← hv] at hcopM
  · obtain ⟨a, b, hab⟩ := hcopM
    exact ⟨a, -b, by linear_combination hab - b * hv⟩

private theorem not_prime_int_dvd_of_natAbs_lt {p : ℕ} {v : ℤ}
    (hv0 : v ≠ 0) (hvp : v.natAbs < p) :
    ¬ ((p : ℤ) ∣ v) := by
  intro hdvd
  have hndvd : p ∣ v.natAbs := Int.ofNat_dvd_left.mp hdvd
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hv0) hvp hndvd

private theorem not_sq_dvd_mul_of_not_dvd {p : ℕ} {x : ℤ} (hp0 : p ≠ 0)
    (hndvd : ¬ ((p : ℤ) ∣ x)) : ¬ (((p : ℤ) ^ 2) ∣ (p : ℤ) * x) := by
  rintro ⟨k, hk⟩
  apply hndvd
  refine ⟨k, ?_⟩
  have hpz : (p : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hp0
  apply mul_left_cancel₀ hpz
  linear_combination hk

/-- Shifted Bézout constant-term lemma: chooses `(x, w)` such that `p * x + q * w = a0`,
`IsCoprime v (q * w)`, `p ∤ x`, and `q ∤ w`. -/
theorem exists_eisenstein_const_split (a0 v : ℤ) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q)
    (hv0 : v ≠ 0) (hvp : v.natAbs < p) :
    ∃ x w : ℤ,
      (p : ℤ) * x + (q : ℤ) * w = a0 ∧
      IsCoprime v ((q : ℤ) * w) ∧
      ¬ ((p : ℤ) ∣ x) ∧
      ¬ ((q : ℤ) ∣ w) := by
  have hcop_pq : IsCoprime (p : ℤ) (q : ℤ) :=
    isCoprime_int_of_nat_coprime (prime_coprime_of_gt hq hp.pos hpq).symm
  have hcop_pv : IsCoprime (p : ℤ) v := isCoprime_prime_int_of_natAbs_lt hp hv0 hvp
  have hcop_pqv : IsCoprime (p : ℤ) ((q : ℤ) * v) := hcop_pq.mul_right hcop_pv
  rcases hcop_pqv with ⟨α, β, hαβ⟩
  let x0 : ℤ := α * (a0 - q)
  let y0 : ℤ := β * (a0 - q)
  let x : ℤ → ℤ := fun t => x0 - (q : ℤ) * v * t
  let y : ℤ → ℤ := fun t => y0 + (p : ℤ) * t
  let w : ℤ → ℤ := fun t => 1 + v * y t
  have hsum : ∀ t : ℤ, (p : ℤ) * x t + (q : ℤ) * w t = a0 := by
    intro t
    dsimp [x, w, y, x0, y0]
    linear_combination (a0 - q) * hαβ
  have hcop_qv : IsCoprime v (q : ℤ) :=
    (isCoprime_prime_int_of_natAbs_lt hq hv0 (by omega)).symm
  have hcop_w : ∀ t : ℤ, IsCoprime v ((q : ℤ) * w t) := by
    intro t
    apply hcop_qv.mul_right
    exact ⟨-(y t), 1, by dsimp [w]; ring⟩
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hp_ndvd_q : ¬ ((p : ℤ) ∣ (q : ℤ)) := by
    intro hd
    have hnq : p ∣ q := Int.ofNat_dvd.mp hd
    rcases hq.eq_one_or_self_of_dvd p hnq with rfl | rfl <;> omega
  have hq_ndvd_p : ¬ ((q : ℤ) ∣ (p : ℤ)) := by
    intro hd
    have hnp : q ∣ p := Int.ofNat_dvd.mp hd
    exact Nat.not_dvd_of_pos_of_lt hp.pos hpq hnp
  have hp_ndvd_v : ¬ ((p : ℤ) ∣ v) := not_prime_int_dvd_of_natAbs_lt hv0 hvp
  have hq_ndvd_v : ¬ ((q : ℤ) ∣ v) := not_prime_int_dvd_of_natAbs_lt hv0 (by omega)
  have hx_unique : ∀ {t₁ t₂ : ℤ}, 0 ≤ t₁ → t₁ < t₂ → t₂ ≤ 2 →
      (p : ℤ) ∣ x t₁ → (p : ℤ) ∣ x t₂ → False := by
    intro t₁ t₂ ht1 hlt ht2 hd1 hd2
    have hdiff : (p : ℤ) ∣ x t₁ - x t₂ := dvd_sub hd1 hd2
    have heq : x t₁ - x t₂ = (q : ℤ) * v * (t₂ - t₁) := by dsimp [x]; ring
    rw [heq] at hdiff
    rcases hp_int.dvd_or_dvd hdiff with hqv | ht
    · rcases hp_int.dvd_or_dvd hqv with hqp | hvp'
      · exact hp_ndvd_q hqp
      · exact hp_ndvd_v hvp'
    · have hdt : p ∣ (t₂ - t₁).natAbs := Int.ofNat_dvd_left.mp ht
      have hpos : 0 < (t₂ - t₁).natAbs := by omega
      have hsmall : (t₂ - t₁).natAbs < p := by omega
      exact Nat.not_dvd_of_pos_of_lt hpos hsmall hdt
  have hw_unique : ∀ {t₁ t₂ : ℤ}, 0 ≤ t₁ → t₁ < t₂ → t₂ ≤ 2 →
      (q : ℤ) ∣ w t₁ → (q : ℤ) ∣ w t₂ → False := by
    intro t₁ t₂ ht1 hlt ht2 hd1 hd2
    have hdiff : (q : ℤ) ∣ w t₂ - w t₁ := dvd_sub hd2 hd1
    have heq : w t₂ - w t₁ = (p : ℤ) * v * (t₂ - t₁) := by dsimp [w, y]; ring
    rw [heq] at hdiff
    rcases hq_int.dvd_or_dvd hdiff with hpv | ht
    · rcases hq_int.dvd_or_dvd hpv with hqp | hvq'
      · exact hq_ndvd_p hqp
      · exact hq_ndvd_v hvq'
    · have hdt : q ∣ (t₂ - t₁).natAbs := Int.ofNat_dvd_left.mp ht
      have hpos : 0 < (t₂ - t₁).natAbs := by omega
      have hsmall : (t₂ - t₁).natAbs < q := by omega
      exact Nat.not_dvd_of_pos_of_lt hpos hsmall hdt
  -- 3-point pigeonhole over t ∈ {0, 1, 2}
  by_cases hp0 : (p : ℤ) ∣ x 0
  · by_cases hq1 : (q : ℤ) ∣ w 1
    · refine ⟨x 2, w 2, hsum 2, hcop_w 2, ?_, ?_⟩
      · intro hp2; exact hx_unique (by omega) (by omega) (by omega) hp0 hp2
      · intro hq2; exact hw_unique (by omega) (by omega) (by omega) hq1 hq2
    · refine ⟨x 1, w 1, hsum 1, hcop_w 1, ?_, hq1⟩
      intro hp1; exact hx_unique (by omega) (by omega) (by omega) hp0 hp1
  · by_cases hq0 : (q : ℤ) ∣ w 0
    · by_cases hp1 : (p : ℤ) ∣ x 1
      · refine ⟨x 2, w 2, hsum 2, hcop_w 2, ?_, ?_⟩
        · intro hp2; exact hx_unique (by omega) (by omega) (by omega) hp1 hp2
        · intro hq2; exact hw_unique (by omega) (by omega) (by omega) hq0 hq2
      · refine ⟨x 1, w 1, hsum 1, hcop_w 1, hp1, ?_⟩
        intro hq1; exact hw_unique (by omega) (by omega) (by omega) hq0 hq1
    · exact ⟨x 0, w 0, hsum 0, hcop_w 0, hp0, hq0⟩

/-- **Hayes's Polynomial Goldbach Theorem over `ℤ[X]` (1965)**:
Every polynomial `f : Polynomial ℤ` of degree `d = f.natDegree ≥ 1` is the sum `f = g + h`
of two irreducible polynomials `g, h : Polynomial ℤ` of the same degree `d`. -/
theorem int_polynomial_goldbach (f : Polynomial ℤ) (hd : 1 ≤ f.natDegree) :
    ∃ g h : Polynomial ℤ,
      g.natDegree = f.natDegree ∧
      h.natDegree = f.natDegree ∧
      Irreducible g ∧
      Irreducible h ∧
      g + h = f := by
  let d := f.natDegree
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega
  have had_ne : f.coeff d ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  -- Split leading coefficient into unit `u ∈ {1, -1}` plus nonzero `v`
  let u : ℤ := if f.coeff d = 1 then -1 else 1
  let v : ℤ := f.coeff d - u
  have hu_unit : u = 1 ∨ u = -1 := by
    dsimp [u]; split_ifs <;> [right; left] <;> rfl
  have hu_ne : u ≠ 0 := by rcases hu_unit with h | h <;> omega
  have hv_ne : v ≠ 0 := by
    by_cases h1 : f.coeff d = 1
    · have hu_eq : u = -1 := by simp [u, h1]
      dsimp [v]
      omega
    · have hu_eq : u = 1 := by simp [u, h1]
      dsimp [v]
      omega
  -- Pick two distinct primes 5 ≤ p < q strictly above v.natAbs
  obtain ⟨p, hp_lo, hp⟩ := Nat.exists_infinite_primes (max 5 (v.natAbs + 1))
  have hp5 : 5 ≤ p := le_trans (le_max_left _ _) hp_lo
  have hvp : v.natAbs < p := by
    have : v.natAbs + 1 ≤ p := le_trans (le_max_right _ _) hp_lo
    omega
  obtain ⟨q, hq_lo, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have hpq : p < q := by omega
  -- Bézout coefficients for intermediate terms
  have hcop_pq : IsCoprime (p : ℤ) (q : ℤ) :=
    isCoprime_int_of_nat_coprime (prime_coprime_of_gt hq hp.pos hpq).symm
  rcases hcop_pq with ⟨s, t, hst⟩
  -- Constant-term split
  obtain ⟨x, w, hconst_sum, hcop_vqw, hp_ndvd_x, hq_ndvd_w⟩ :=
    exists_eisenstein_const_split (f.coeff 0) v hp hq hp5 hpq hv_ne hvp
  -- Coefficient functions for g and h
  let cg : ℕ → ℤ := fun k =>
    if k = 0 then (p : ℤ) * x
    else if k = d then u
    else (p : ℤ) * (s * f.coeff k)
  let ch : ℕ → ℤ := fun k =>
    if k = 0 then (q : ℤ) * w
    else if k = d then v
    else (q : ℤ) * (t * f.coeff k)
  let g := mkPolyOfCoeffs d cg
  let h := mkPolyOfCoeffs d ch
  have hcg_d : cg d ≠ 0 := by
    have hd0 : d ≠ 0 := by omega
    simp [cg, hd0, hu_ne]
  have hch_d : ch d ≠ 0 := by
    have hd0 : d ≠ 0 := by omega
    simp [ch, hd0, hv_ne]
  have hg_deg : g.natDegree = d := natDegree_mkPolyOfCoeffs hcg_d
  have hh_deg : h.natDegree = d := natDegree_mkPolyOfCoeffs hch_d
  have hg_lead : g.leadingCoeff = u := by
    have hd0 : d ≠ 0 := by omega
    rw [leadingCoeff_mkPolyOfCoeffs hcg_d]
    simp [cg, hd0]
  have hh_lead : h.leadingCoeff = v := by
    have hd0 : d ≠ 0 := by omega
    rw [leadingCoeff_mkPolyOfCoeffs hch_d]
    simp [ch, hd0]
  have hg_0 : g.coeff 0 = (p : ℤ) * x := by
    rw [coeff_mkPolyOfCoeffs]; simp [cg]
  have hh_0 : h.coeff 0 = (q : ℤ) * w := by
    rw [coeff_mkPolyOfCoeffs]; simp [ch]
  -- Primitivity of g and h
  have hg_prim : g.IsPrimitive := by
    apply isPrimitive_of_isCoprime_coeffs (a := d) (b := 0)
    have hgd : g.coeff d = u := by rw [← hg_deg]; exact hg_lead
    rw [hgd]
    rcases hu_unit with hu1 | hum1
    · exact ⟨1, 0, by rw [hu1]; ring⟩
    · exact ⟨-1, 0, by rw [hum1]; ring⟩
  have hh_prim : h.IsPrimitive := by
    apply isPrimitive_of_isCoprime_coeffs (a := d) (b := 0)
    have hhd : h.coeff d = v := by rw [← hh_deg]; exact hh_lead
    rw [hhd, hh_0]
    exact hcop_vqw
  -- Irreducibility of g via Eisenstein at p
  have hg_irr : Irreducible g := by
    refine irreducible_of_int_eisenstein hp (by omega) hg_prim ?_ ?_ ?_
    · rw [hg_lead]
      have hu_abs : u.natAbs < p := by
        rcases hu_unit with hu1 | hum1 <;> [rw [hu1]; rw [hum1]] <;> simp <;> omega
      exact not_prime_int_dvd_of_natAbs_lt hu_ne hu_abs
    · intro n hn
      rw [hg_deg] at hn
      rw [coeff_mkPolyOfCoeffs]
      have hle : n ≤ d := by omega
      have hnd : n ≠ d := by omega
      simp only [hle, ↓reduceIte, cg, hnd]
      split_ifs
      · exact ⟨x, rfl⟩
      · exact ⟨s * f.coeff n, rfl⟩
    · rw [hg_0]
      exact not_sq_dvd_mul_of_not_dvd hp.ne_zero hp_ndvd_x
  -- Irreducibility of h via Eisenstein at q
  have hh_irr : Irreducible h := by
    refine irreducible_of_int_eisenstein hq (by omega) hh_prim ?_ ?_ ?_
    · rw [hh_lead]
      exact not_prime_int_dvd_of_natAbs_lt hv_ne (by omega)
    · intro n hn
      rw [hh_deg] at hn
      rw [coeff_mkPolyOfCoeffs]
      have hle : n ≤ d := by omega
      have hnd : n ≠ d := by omega
      simp only [hle, ↓reduceIte, ch, hnd]
      split_ifs
      · exact ⟨w, rfl⟩
      · exact ⟨t * f.coeff n, rfl⟩
    · rw [hh_0]
      exact not_sq_dvd_mul_of_not_dvd hq.ne_zero hq_ndvd_w
  -- Polynomial identity g + h = f
  have hsum_poly : g + h = f := by
    ext n
    rw [Polynomial.coeff_add, coeff_mkPolyOfCoeffs, coeff_mkPolyOfCoeffs]
    by_cases hle : n ≤ d
    · simp only [hle, ↓reduceIte, cg, ch]
      by_cases hn0 : n = 0
      · subst hn0; exact hconst_sum
      · by_cases hnd : n = d
        · subst hnd; simp [hn0, v]
        · simp only [hn0, hnd, ↓reduceIte]
          linear_combination f.coeff n * hst
    · simp only [hle, ↓reduceIte, add_zero]
      symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact ⟨g, h, hg_deg, hh_deg, hg_irr, hh_irr, hsum_poly⟩

end GeneralizedGoldbach.PolyGoldbach
