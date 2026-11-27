import GeneralizedGoldbach

/-!
# Automated Kernel & Axiom Integrity Audit (`GeneralizedGoldbach.Audit`)

Prints the complete transitive axiom footprint of every primary theorem in `GeneralizedGoldbach`,
verifying:
1. **Zero** `sorryAx` (complete proofs, no holes),
2. **Zero** `Lean.ofReduceBool` / `Lean.trustCompiler` (no `native_decide` compiler bypass),
3. **Only** Lean 4's three foundational mathematics axioms `{propext, Classical.choice, Quot.sound}`
   (and subsets thereof — with `million_cert_ok` depending **solely** on `[propext]`).
-/

-- 1. General Completely Multiplicative Rigidity & Lacunary Legendre-Tower Dichotomy
#print axioms GeneralizedGoldbach.MultiplicativeDichotomy.char_eq_legendreSym_of_mul_of_two_neg
#print axioms GeneralizedGoldbach.MultiplicativeDichotomy.even_prime_samesign_character_rigidity
#print axioms GeneralizedGoldbach.MultiplicativeDichotomy.prime_mixed_character_rigidity
#print axioms GeneralizedGoldbach.MultiplicativeDichotomy.pAdic_mixed_character_rigidity
#print axioms GeneralizedGoldbach.MultiplicativeDichotomy.legendre_tower_stage_extremal

-- 2. Squarefree Goldbach, Exact (0,0) Möbius Classification & Squareful Shadow Theorem
#print axioms GeneralizedGoldbach.Moebius.estermann_M2_linear_lower_bound
#print axioms GeneralizedGoldbach.Moebius.squarefree_goldbach
#print axioms GeneralizedGoldbach.Moebius.B_zero_zero_eq
#print axioms GeneralizedGoldbach.Moebius.two_mul_B_zero_sign
#print axioms GeneralizedGoldbach.Moebius.four_mul_B_nonzero
#print axioms GeneralizedGoldbach.Moebius.B_pos_neg_eq_zero_iff
#print axioms GeneralizedGoldbach.Moebius.moebius_neg_neg_of_explicit_linear_bound
#print axioms GeneralizedGoldbach.Moebius.all_four_moebius_patterns_of_explicit_linear_bound
#print axioms GeneralizedGoldbach.Moebius.moebius_zero_zero_iff
#print axioms GeneralizedGoldbach.Moebius.squareful_shadow_counterexample_67

-- 3. 27-Pattern Ternary Möbius–Goldbach Decomposition & All-19 Zero-Pattern Global Classifications
#print axioms GeneralizedGoldbach.Moebius.sum_all_27_ternaryCountT
#print axioms GeneralizedGoldbach.Moebius.eight_mul_ternaryCountT_nonzero
#print axioms GeneralizedGoldbach.Moebius.ternary_moebius_zero_zero_zero_iff
#print axioms GeneralizedGoldbach.Moebius.ternary_moebius_zero_zero_neg_iff
#print axioms GeneralizedGoldbach.Moebius.ternary_moebius_zero_zero_pos_iff
#print axioms GeneralizedGoldbach.Moebius.ternary_moebius_zero_neg_neg_iff
#print axioms GeneralizedGoldbach.Moebius.ternary_moebius_zero_neg_pos_iff
#print axioms GeneralizedGoldbach.Moebius.ternary_moebius_zero_pos_pos_iff
#print axioms GeneralizedGoldbach.Moebius.all_19_zero_ternary_moebius_of_ge_24

-- 4. Complete Liouville–Goldbach Sign-Pattern Suite
#print axioms GeneralizedGoldbach.Liouville.two_mul_prime_pos_pos
#print axioms GeneralizedGoldbach.Liouville.liouville_goldbach_even_neg_neg
#print axioms GeneralizedGoldbach.Liouville.liouville_goldbach_even_pos_pos_iff
#print axioms GeneralizedGoldbach.Liouville.liouville_goldbach_mixed_signs_iff

-- 5. Million-Scale Pure-Kernel Strong Goldbach (`1+1`), Lemoine (`p+2q`) & Structural Criteria
#print axioms GeneralizedGoldbach.Million.million_cert_ok
#print axioms GeneralizedGoldbach.Million.strong_goldbach_up_to_1000000
#print axioms GeneralizedGoldbach.Million.strong_goldbach_up_to_1048574
#print axioms GeneralizedGoldbach.Million.lemoine_levy_up_to_1000000
#print axioms GeneralizedGoldbach.Million.lemoine_levy_up_to_1048575
#print axioms GeneralizedGoldbach.Bounded.strong_goldbach_up_to_100000
#print axioms GeneralizedGoldbach.StrongGoldbach.strong_goldbach_of_three_le_binaryTotientArc
#print axioms GeneralizedGoldbach.StrongGoldbach.strong_goldbach_of_not_prime_sub_one_of_nonempty_arc
#print axioms GeneralizedGoldbach.StrongGoldbach.radical_pigeonhole_goldbach_count
#print axioms GeneralizedGoldbach.StrongGoldbach.strong_goldbach_of_radical_pigeonhole

-- 6. Polynomial Goldbach over `ℤ[X]`, Multi-Prime Hierarchy & Selberg Parity Barrier
#print axioms GeneralizedGoldbach.PolyGoldbach.int_polynomial_goldbach
#print axioms GeneralizedGoldbach.MultiPrime.even_three_primes_iff_binary_goldbach
#print axioms GeneralizedGoldbach.MultiPrime.k_primes_of_ternary
#print axioms GeneralizedGoldbach.MultiPrime.schnirelmann_at_most_four_primes_of_ternary
#print axioms GeneralizedGoldbach.SelbergParity.divisor_sum_wPlus_sub_wMinus
#print axioms GeneralizedGoldbach.SelbergParity.wPlus_eq_zero_of_rough_lt_sq
