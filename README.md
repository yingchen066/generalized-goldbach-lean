# GeneralizedGoldbach — Multiplicative Rigidity, Squarefree Collapse, Ternary Möbius & Million-Scale Pure-Kernel Goldbach in Lean 4

**Author:** Ying Chen (Independent Researcher, Wuhan, Hubei, China — `yingchen066@gmail.com`; ORCID `0009-0006-1483-7524`)  
**Repository:** https://github.com/yingchen066/generalized-goldbach-lean  
**Zenodo Archive DOI:** [10.5281/zenodo.24553226](https://doi.org/10.5281/zenodo.24553226)  
**AI Collaboration Disclosure:** Developed in research collaboration with Antigravity (Google DeepMind); all proofs and Lean 4 formalizations verified by the author (`lake build` + `#print axioms`).

A complete, **zero-`sorry`**, **zero-`native_decide` (`Lean.ofReduceBool`)**, standard-axioms-only (`{propext, Classical.choice, Quot.sound}`) **Lean 4 + Mathlib (`v4.34.0-rc2`)** formalization library (**17 modules, 4,679 lines, 44 audited main theorems**) accompanying the pure-mathematics research paper *"Character Rigidity, Lacunary Legendre Towers, and Sign-Pattern Dichotomies in Multiplicative and Squarefree Goldbach Partitions"* (`paper/main.tex` / `paper/main.pdf`).

## New Pure-Mathematics & Formalization Advances Over 2026 Literature

| Research Axis | Prior State of the Art (Nov 2026) | This Work (`GeneralizedGoldbach` + `paper/main.pdf`) |
| :--- | :--- | :--- |
| **1. General Completely Multiplicative Dichotomy (`f : ℕ → {±1}`)** | Mangerel (*IMRN* 2024; `arXiv:2412.17199`) & Meng (2026) treat only `λ(n) = (-1)^Ω(n)` | **`MultiplicativeDichotomy.lean` + §2**: Universal finite-field & **`p`-adic character rigidity** (`f(n) = legendreSym p n` on `p ∤ n < p^k`), **unconditional finite-spectrum universality** (`\|𝒫₊(f)\| < ∞`) via Burgess + Dirichlet Hyperbola + Siegel/Tatuzawa, and **$2^{\aleph_0}$ aperiodic Lacunary Legendre-Tower counterexamples** (`legendre_tower_stage_extremal`) |
| **2. Ordinary Binary Möbius `μ(n)` Extremal Collapse & Shadow** | Tian & Yang (`arXiv:2611.10499`, Nov 7, 2026, §4) give unformalized asymptotics without extremal envelope or rigidity obstruction | **`SquarefreeGoldbach.lean` & `MoebiusZeroAndShadow.lean` + §3**: Threshold-free `7(N-1) < 225 M₂(N)` (`∀ N ≥ 2`), exact global `B_{0,0}(N) > 0` classification, **primorial-square density collapse** with exact envelope `liminf ((log N)(log log N)/N) B_{0,±1}(N) = 6/π²`, and the **Squareful Shadow Counterexample** (`shadowMu37` at `N = 67`) |
| **3. 27-Pattern Ternary Möbius–Goldbach (`a + b + c = N`)** | Krishnamoorthy (`arXiv:2608.13266`) bounds `λ` sums `G_k(N)` without `μ(n)` zero-stratification or global thresholds | **`TernaryMoebius.lean` + §4**: Simultaneous pointwise equidistribution for **all 27 triples** `(s₁, s₂, s₃) ∈ {-1, 0, 1}³`, **elimination of density collapse at `k = 3`** (`inf κ > 0.0245`), and **exact global exceptional sets for all 19 zero-containing ternary patterns** across all `N ≥ 3` (`all_19_zero_ternary_moebius_of_ge_24`) |
| **4. Liouville, Prime `1+1`, Lemoine `p+2q` & `ℤ[X]`** | `CaptainSude` (even `(-1,-1)` only); `decide` fails at `N ≈ 200`; no Mathlib `ℤ[X]` Goldbach | **`FullSuite.lean`**, **`StrongGoldbachCriteria.lean`**, **`MillionKernel.lean`** (pure-kernel `4 ≤ N ≤ 1,048,574` & Lemoine `7 ≤ N ≤ 1,048,575` in `109.9s`), and CRT-free **`Polynomial.lean`** |

## Build, 42-Theorem Axiom Audit & Paper Compilation

```bash
# 1. Build all 17 Lean 4 modules & run 42-theorem #print axioms audit
lake build GeneralizedGoldbach GeneralizedGoldbach.Audit
lake env lean GeneralizedGoldbach/Audit.lean > AXIOM_AUDIT.log

# 2. Compile pure-mathematics research paper PDF
cd paper && tectonic main.tex
```
