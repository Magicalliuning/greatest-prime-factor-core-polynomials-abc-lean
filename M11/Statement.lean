import Mathlib

/-!
# Statements: Unconditional Greatest Prime Factor Lower Bounds, `k`-Free Core Growth,
# Mahler `S`-Smooth Finiteness, and Schinzel–Tijdeman Superelliptic Curves (`M11`)

Pure-Mathlib statement definitions (zero upstream `abc-lean` imports).
-/

open scoped BigOperators

namespace M11

/-- The greatest prime factor `P^+(m)` of a natural number `m` (`0` for `m ≤ 1`, and the largest
prime dividing `m` for `m ≥ 2`). -/
def maxPrimeFac (m : ℕ) : ℕ :=
  m.primeFactors.sup id

/-- **Theorem 1 (Sharp greatest prime factor lower bound for squarefree polynomials)**:
for every `F ∈ ℤ[X]` squarefree over `ℚ` of degree `d ≥ 2` and every `ε > 0`, there exists
`C : ℝ` such that for every nonzero `n : ℤ` with `F.eval n ≠ 0`,
`((d - 1) / log 4 - ε) * log |n| - C ≤ maxPrimeFac (F.eval n).natAbs`. -/
def PolynomialGPFStmt : Prop :=
  ∀ (F : Polynomial ℤ), Squarefree (F.map (Int.castRingHom ℚ)) → 2 ≤ F.natDegree →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℤ, n ≠ 0 → F.eval n ≠ 0 →
      (((F.natDegree : ℝ) - 1) / Real.log 4 - ε) * Real.log (n.natAbs : ℝ) - C ≤
        (maxPrimeFac (F.eval n).natAbs : ℝ)

/-- **Theorem 2 (Sharp greatest prime factor lower bound for `n^2 + 1`, surpassing Pasten 2024)**:
for every `ε > 0`, there exists `C : ℝ` such that for every `n ≥ 1`,
`(1 / log 4 - ε) * log n - C ≤ maxPrimeFac (n ^ 2 + 1)`. -/
def NSqAddOneGPFStmt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    (1 / Real.log 4 - ε) * Real.log (n : ℝ) - C ≤ (maxPrimeFac (n ^ 2 + 1) : ℝ)

/-- **Theorem 3 (Sharp quantitative Pólya / Erdős #368 bound for `k` consecutive integers)**:
for every `k ≥ 2` and every `ε > 0`, there exists `C : ℝ` such that for every `n ≥ 1`,
`((k - 1) / log 4 - ε) * log n - C ≤ maxPrimeFac (∏ j ∈ Finset.range k, (n + j))`. -/
def ConsecutiveProdGPFStmt : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    (((k : ℝ) - 1) / Real.log 4 - ε) * Real.log (n : ℝ) - C ≤
      (maxPrimeFac (∏ j ∈ Finset.range k, (n + j)) : ℝ)

/-- **Theorem 4 (Complete Størmer–Pólya–Mahler `S`-smooth polynomial finiteness)**:
for every `F ∈ ℤ[X]` squarefree over `ℚ` of degree `d ≥ 2` and every finite set `S` of primes,
only finitely many `n : ℤ` have `F.eval n ≠ 0` and all prime factors of `|F(n)|` in `S`. -/
def PolynomialSSmoothFiniteStmt : Prop :=
  ∀ (F : Polynomial ℤ), Squarefree (F.map (Int.castRingHom ℚ)) → 2 ≤ F.natDegree →
    ∀ S : Finset ℕ,
      {n : ℤ | F.eval n ≠ 0 ∧ ∀ p ∈ (F.eval n).natAbs.primeFactors, p ∈ S}.Finite

/-- **Theorem 5 (Granville–Vojta sharp `k`-free core growth for squarefree polynomials)**:
for every `F ∈ ℤ[X]` squarefree over `ℚ` of degree `d ≥ 2`, every `k ≥ 2`, and every `ε > 0`,
there exists `c > 0` such that for every nonzero `n : ℤ` with `F.eval n ≠ 0` and every
factorization `(F.eval n).natAbs = s * y ^ k`,
`c * |n| ^ (d - 1 - 1 / (k - 1) - ε) ≤ s`. -/
def PolynomialKFreeCoreStmt : Prop :=
  ∀ (F : Polynomial ℤ), Squarefree (F.map (Int.castRingHom ℚ)) → 2 ≤ F.natDegree →
    ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∀ (n : ℤ) (s y : ℕ), n ≠ 0 → F.eval n ≠ 0 →
        (F.eval n).natAbs = s * y ^ k →
          c * (n.natAbs : ℝ) ^ ((F.natDegree : ℝ) - 1 - 1 / ((k : ℝ) - 1) - ε) ≤ (s : ℝ)

/-- **Theorem 6 (Schinzel–Tijdeman simultaneous superelliptic curve finiteness)**:
for every `F ∈ ℤ[X]` squarefree over `ℚ` of degree `d ≥ 2` and every nonzero `A : ℤ`:
- `(a)` for every fixed `k ≥ 2` with `(d - 1) * (k - 1) > 1`, `{(x, y) : ℤ × ℤ | F.eval x = A * y^k}`
  is finite;
- `(b)` simultaneously over all `(x, y, k)` with `|y| ≥ 2` and `(3 ≤ d ∧ 2 ≤ k) ∨ (2 ≤ d ∧ 3 ≤ k)`,
  `{(x, y, k) : ℤ × ℤ × ℕ | 2 ≤ y.natAbs ∧ ((3 ≤ F.natDegree ∧ 2 ≤ k) ∨ (2 ≤ F.natDegree ∧ 3 ≤ k)) ∧ F.eval x = A * y^k}`
  is finite. -/
def SuperellipticSimultaneousFiniteStmt : Prop :=
  ∀ (F : Polynomial ℤ), Squarefree (F.map (Int.castRingHom ℚ)) → 2 ≤ F.natDegree →
    ∀ A : ℤ, A ≠ 0 →
      (∀ k : ℕ, 2 ≤ k → 1 < (F.natDegree - 1) * (k - 1) →
        {(x, y) : ℤ × ℤ | F.eval x = A * y ^ k}.Finite) ∧
      {(x, y, k) : ℤ × ℤ × ℕ |
        2 ≤ y.natAbs ∧
        ((3 ≤ F.natDegree ∧ 2 ≤ k) ∨ (2 ≤ F.natDegree ∧ 3 ≤ k)) ∧
        F.eval x = A * y ^ k}.Finite

/-- **Theorem 7 (Stewart linear greatest prime factor & exponential `k`-free core for `a^n ± b^n`)**:
for coprime `a > b ≥ 1` and every `ε > 0`:
- `(a)` linear greatest prime factor lower bound:
  `∃ C, ∀ n ≥ 1, (log a / log 4 - ε) * n - C ≤ maxPrimeFac (a^n - b^n)` and
  `(log a / log 4 - ε) * n - C ≤ maxPrimeFac (a^n + b^n)`;
- `(b)` uniform exponential `k`-free core growth (independent of `k ≥ 2`):
  `∃ c > 0, ∀ n ≥ 1, ∀ k ≥ 2, ∀ s y, (a^n - b^n = s * y^k ∨ a^n + b^n = s * y^k) → c * a^((1 - ε) * n) ≤ s`. -/
def ExponentialDiffGPFAndCoreStmt : Prop :=
  ∀ (a b : ℕ), 1 ≤ b → b < a → a.Coprime b → ∀ ε : ℝ, 0 < ε →
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (Real.log (a : ℝ) / Real.log 4 - ε) * (n : ℝ) - C ≤ (maxPrimeFac (a ^ n - b ^ n) : ℝ) ∧
      (Real.log (a : ℝ) / Real.log 4 - ε) * (n : ℝ) - C ≤ (maxPrimeFac (a ^ n + b ^ n) : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ (n k s y : ℕ), 1 ≤ n → 2 ≤ k →
      (a ^ n - b ^ n = s * y ^ k ∨ a ^ n + b ^ n = s * y ^ k) →
        c * (a : ℝ) ^ ((1 - ε) * (n : ℝ)) ≤ (s : ℝ))

end M11
