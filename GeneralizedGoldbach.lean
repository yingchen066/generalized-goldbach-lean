import GeneralizedGoldbach.Bounded
import GeneralizedGoldbach.MillionCertData
import GeneralizedGoldbach.MillionKernel
import GeneralizedGoldbach.StrongGoldbachCriteria
import GeneralizedGoldbach.MoebiusNinePatterns
import GeneralizedGoldbach.SquarefreeGoldbach
import GeneralizedGoldbach.MoebiusZeroAndShadow
import GeneralizedGoldbach.TernaryMoebius
import GeneralizedGoldbach.Liouville.Symmetry
import GeneralizedGoldbach.Liouville.Descent
import GeneralizedGoldbach.Liouville.FullSuite
import GeneralizedGoldbach.MultiplicativeDichotomy
import GeneralizedGoldbach.MultiPrime
import GeneralizedGoldbach.SelbergParity
import GeneralizedGoldbach.Polynomial

/-!
# Multiplicative, Squarefree & Strong Goldbach Hierarchy — Lean 4 Formalization Suite
(`GeneralizedGoldbach`)

Root module exporting the complete, zero-`sorry`, zero-`Lean.ofReduceBool` Lean 4 formalization
accompanying the pure-mathematics research study *"Rigidity, Lacunary Legendre Towers, and
Sign-Pattern Dichotomies in Multiplicative and Squarefree Goldbach Partitions"*:

1. `GeneralizedGoldbach.MultiplicativeDichotomy`:
   - `char_eq_legendreSym_of_mul_of_two_neg`, `even_prime_samesign_character_rigidity`,
     `prime_mixed_character_rigidity`: Universal finite-field character rigidity forcing
     `f(n) = legendreSym p n` whenever a completely multiplicative `f : ℕ → {±1}` (`f(2)=f(3)=-1`)
     misses `(+1, +1)` at `2p` or `(+1, -1)` at `p ≥ 5`.
   - `pAdic_mixed_character_rigidity`: `p`-adic lifting rigidity forcing `f(n) = legendreSym p n`
     across all `1 ≤ n < p ^ k` (`¬ p ∣ n`) whenever `p ^ k` misses `(+1, -1)`.
   - `legendre_tower_stage_extremal`: Extremal correlation `∑ f(a)f(p-a) = ±(p - 1)` along
     lacunary Legendre-tower primes.
2. `GeneralizedGoldbach.MoebiusNinePatterns`, `SquarefreeGoldbach`, `MoebiusZeroAndShadow`:
   - `estermann_M2_linear_lower_bound` & `squarefree_goldbach`: Threshold-free `7(N - 1) < 225 M₂(N)`
     for all `N ≥ 2`.
   - `moebius_zero_zero_iff`: Complete global classification `B_{0,0}(N) > 0 ↔ N ∉ {2..7,9,10,11,14,15,19,23}`.
   - `squareful_shadow_counterexample_67`: The Squareful Shadow Counterexample (`shadowMu37` at `N = 67`)
     demonstrating non-character local multiplicative exclusion on squarefree integers.
3. `GeneralizedGoldbach.TernaryMoebius`:
   - `sum_all_27_ternaryCountT` & `eight_mul_ternaryCountT_nonzero`: Exact 27-pattern ternary
     Möbius partition and moment identities.
   - `ternary_moebius_zero_*_iff` & `all_19_zero_ternary_moebius_of_ge_24`: Complete global
     classifications for all `19` zero-containing ternary Möbius patterns across all `N ≥ 3`.
4. `GeneralizedGoldbach.Liouville.FullSuite` (`Symmetry`, `Descent`):
   - Complete even and mixed-sign Liouville–Goldbach classifications (`N ∉ {4, 6}`, `N ∉ {2, 5, 10}`).
5. `GeneralizedGoldbach.MillionKernel` (`MillionCertData`, `Bounded`) & `StrongGoldbachCriteria`:
   - Pure-kernel verification of Strong Goldbach (`4 ≤ N ≤ 1,048,574`) and Lemoine–Levy
     (`7 ≤ N ≤ 1,048,575`), plus short-arc and radical-involution criteria.
6. `GeneralizedGoldbach.Polynomial`, `MultiPrime`, `SelbergParity`:
   - CRT-free Hayes's theorem over `ℤ[X]`, `k`-prime reductions, and Selberg dual parity weights.
-/
