# Verification Record — `M11`

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Upstream Dependency**: `lsernau/abc-lean` (commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, independently verified at MIT `https://math.mit.edu/~drew/abc-lean/`)
- **Verification Date**: `2026-12-31`
- **Verification Scope**: Author-verified end-to-end compilation of all 4 local modules + root module with default `maxHeartbeats = 200000`, `-j2 -M8704`, 0 errors, 0 warnings, 0 forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`). Not yet submitted to or accepted by Palomar.

## Module Build Summary

| Module | Lines | Wall Time (s) | Peak RSS (GiB) | Warnings / Errors |
|---|---:|---:|---:|---|
| `M11/Statement.lean` | 97 | 25.87 | 6.57 | 0 / 0 |
| `M11/VojtaRadical.lean` | 495 | 68.73 | 7.08 | 0 / 0 |
| `M11/GPFAndCore.lean` | 876 | 223.27 | 7.21 | 0 / 0 |
| `M11/Audit.lean` | 40 | 26.75 | 7.01 | 0 / 0 |
| `M11.lean` | 4 | 29.88 | 7.00 | 0 / 0 |
| **Total** | **1,512** | **374.50** | **≤ 7.21** | **0 / 0** |

## Axiom Audit (`M11/Audit.lean`)

All seven `#guard_msgs in #print axioms` checks passed identically:

- `M11.unconditional_polynomial_gpf_lower_bound`: `[propext, Classical.choice, Quot.sound]`
- `M11.unconditional_n_sq_add_one_gpf_lower_bound`: `[propext, Classical.choice, Quot.sound]`
- `M11.unconditional_consecutive_prod_gpf_lower_bound`: `[propext, Classical.choice, Quot.sound]`
- `M11.unconditional_polynomial_ssmooth_finite`: `[propext, Classical.choice, Quot.sound]`
- `M11.unconditional_polynomial_kFree_core_lower_bound`: `[propext, Classical.choice, Quot.sound]`
- `M11.unconditional_superelliptic_curves_finite`: `[propext, Classical.choice, Quot.sound]`
- `M11.unconditional_exponential_diff_gpf_and_core`: `[propext, Classical.choice, Quot.sound]`

## Source SHA-256 Checksums (100% Local / Remote Parity)

```
a92267b97cabda722413bf3f36d73808f618f5f11eebaaa7d006c6bd31fc7eff  M11.lean
05c16552c64d85f452c7ba0b9473a146742d26a9c07d51e03293655f46b23a06  M11/Statement.lean
be70df5e5afadd5d208085dbc371666b246cb4b1264c9e54cfc7441b48eec05c  M11/VojtaRadical.lean
8a4736074395f6b37b401b22ccb5e6f641315c4dfab6a71134a5eb81cb6a2c90  M11/GPFAndCore.lean
ba17043f69d5c8ec6cbf4603270e5ab286b97ce818b97662b1ce7295af1ed9b4  M11/Audit.lean
```
