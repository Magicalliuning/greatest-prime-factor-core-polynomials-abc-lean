# Unconditional Greatest Prime Factor Lower Bounds, $k$-Free Core Growth, Mahler $S$-Smooth Finiteness, and Schinzel–Tijdeman Superelliptic Curves (Lean 4)

An unconditional Lean 4 (`v4.36.0`) formalization combining [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) (`Theorems.vojta_truncated`, `Theorems.abc`, and Chebyshev's primorial bound `Theorems.Bridge.radical_factorial_le`, commit `6b1a33c1`) to prove **seven** landmark theorems on the prime-factor structure and power-free cores of polynomial values and exponential differences.

All theorem statements in [`M11/Statement.lean`](M11/Statement.lean) are pure Mathlib (zero `abc-lean` imports).

## Main Results (`M11/GPFAndCore.lean`)

Let $P^+(m) = \operatorname{maxPrimeFac}(m) = \sup \{p \in m.\text{primeFactors}\}$ denote the greatest prime factor of $m$.

1. **`M11.unconditional_polynomial_gpf_lower_bound`** (*Chowla–Mahler–Erdős–Pasten sharp GPF lower bound for all squarefree $F \in \mathbb{Z}[X]$ of degree $d \ge 2$*):
   For every $\varepsilon > 0$, there exists $C \in \mathbb{R}$ such that for all nonzero $n \in \mathbb{Z}$ (both positive and negative) with $F(n) \neq 0$,
   $$\left(\frac{d - 1}{\log 4} - \varepsilon\right) \log |n| - C \le P^+(|F(n)|).$$
2. **`M11.unconditional_n_sq_add_one_gpf_lower_bound`** (*Explicit Pasten-surpassing bound for $n^2 + 1$*):
   For every $\varepsilon > 0$, there exists $C \in \mathbb{R}$ such that for all $n \ge 1$,
   $$\left(\frac{1}{\log 4} - \varepsilon\right) \log n - C \le P^+(n^2 + 1)$$
   (exponentially stronger than Pasten's 2024 *Inventiones* record $(\log\log n)^2 / \log\log\log n$).
3. **`M11.unconditional_consecutive_prod_gpf_lower_bound`** (*Sharp quantitative Pólya 1918 / Erdős #368 bound for $k$ consecutive integers*):
   For every $k \ge 2$ and $\varepsilon > 0$, there exists $C \in \mathbb{R}$ such that for all $n \ge 1$,
   $$\left(\frac{k - 1}{\log 4} - \varepsilon\right) \log n - C \le P^+\!\left(\prod_{j=0}^{k-1} (n + j)\right).$$
4. **`M11.unconditional_polynomial_ssmooth_finite`** (*Complete Størmer–Pólya–Mahler $S$-smooth polynomial finiteness*):
   For every squarefree $F \in \mathbb{Z}[X]$ of degree $d \ge 2$ and every finite set $S$ of primes,
   $$\{n \in \mathbb{Z} \mid F(n) \neq 0 \wedge \forall p \in |F(n)|.\text{primeFactors},\; p \in S\}\quad\text{is finite.}$$
5. **`M11.unconditional_polynomial_kFree_core_lower_bound`** (*Granville–Vojta sharp $k$-free core lower bound*):
   For every squarefree $F \in \mathbb{Z}[X]$ of degree $d \ge 2$, every $k \ge 2$, and every $\varepsilon > 0$, there exists $c > 0$ such that for every nonzero $n \in \mathbb{Z}$ with $F(n) \neq 0$ and every factorization $|F(n)| = s \cdot y^k$,
   $$c \cdot |n|^{d - 1 - \frac{1}{k - 1} - \varepsilon} \le s.$$
   (At $k = 2, d \ge 3$, the squarefree core grows at least like $|n|^{d - 2 - \varepsilon}$; at $k = 3, d = 2$, the cubefree core of quadratics grows at least like $|n|^{1/2 - \varepsilon}$.)
6. **`M11.unconditional_superelliptic_curves_finite`** (*Schinzel–Tijdeman superelliptic curve finiteness*):
   For every squarefree $F \in \mathbb{Z}[X]$ of degree $d \ge 2$ and every nonzero $A \in \mathbb{Z}$:
   - `(a)` for every fixed $k \ge 2$ with $(d - 1)(k - 1) > 1$, $\{(x, y) \in \mathbb{Z}^2 \mid F(x) = A y^k\}$ is finite;
   - `(b)` simultaneously over all $(x, y, k)$ with $|y| \ge 2$ and $(d \ge 3 \wedge k \ge 2) \vee (d \ge 2 \wedge k \ge 3)$, $\{(x, y, k) \in \mathbb{Z}^2 \times \mathbb{N} \mid \dots \wedge F(x) = A y^k\}$ is finite.
7. **`M11.unconditional_exponential_diff_gpf_and_core`** (*Stewart linear GPF & uniform exponential $k$-free core for $a^n \pm b^n$*):
   For coprime $a > b \ge 1$ and every $\varepsilon > 0$:
   - `(a)` $\exists C,\; \forall n \ge 1,\; (\log a / \log 4 - \varepsilon) n - C \le P^+(a^n \pm b^n)$;
   - `(b)` $\exists c > 0$ (uniform in all $k \ge 2$), $\forall n \ge 1, k \ge 2, s, y,\; (a^n \pm b^n = s y^k) \implies c \cdot a^{(1 - \varepsilon) n} \le s$.

## Repository Structure

- [`M11/Statement.lean`](M11/Statement.lean) — Pure-Mathlib statement definitions (zero `abc-lean` imports).
- [`M11/VojtaRadical.lean`](M11/VojtaRadical.lean) — Radical lower bound for squarefree integer polynomials via `Theorems.vojta_truncated` on $\mathbb{P}^1_{\mathbb{Q}}$ (495 lines).
- [`M11/GPFAndCore.lean`](M11/GPFAndCore.lean) — Complete proofs of all seven theorems.
- [`M11/Audit.lean`](M11/Audit.lean) — `#guard_msgs in #print axioms` audit for all seven theorems.
- [`VERIFICATION.md`](VERIFICATION.md) — Exact build metrics, SHA-256 digests, and axiom audit log.
- [`replay.sh`](replay.sh) — Standalone replay verifier.

## Verification Status

Author-verified in Lean `v4.36.0` (0 errors, 0 warnings, default 200,000 heartbeats, 0 `sorry`/`admit`/`native_decide`/custom axioms; all seven main theorems verified via `#guard_msgs in #print axioms` to depend strictly on `[propext, Classical.choice, Quot.sound]`). Palomar manifests (`formalization.yaml`, `palomar-metadata.json`, `comparator.json`) are included; this repository has **not** yet been submitted to or accepted by the Palomar registry.

## License

Apache-2.0 (see [`LICENSE`](LICENSE)).
