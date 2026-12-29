> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# Erdős Problem 409: Unconditional `F(n) <= sqrt(n)` in Zero-Import Lean 4

This repository gives standalone, zero-import Lean `4.37.1` formalizations proving unconditional explicit `O(sqrt(n))` upper bounds on the stopping time `F(n)` of the Erdős Problem 409 iteration `n |-> phi(n) + 1` until a prime is reached:

- **`Erdos409.lean`** (`3 * sqrt(n)`):
  - **`Erdos409.phi_add_div_le`**: for every `n`, `p >= 2`, and `p | n`, we have `phi(n) + n / p <= n`.
  - **`Erdos409.erdos409_termination`**: for every `n >= 1`, the iteration `n |-> phi(n) + 1` reaches a prime.
  - **`Erdos409.erdos409_sqrt_bound`**: for every `n >= 1`, `stopTime n * stopTime n <= 9 * n` (i.e., `F(n) <= 3 * sqrt(n)`), beating the trivial `O(n)` bound by a factor of `sqrt(n)` using only elementary number theory.
  - **`Erdos409.erdos409_sample_records`**: kernel-verified values `F(4) = 1`, `F(15) = 2`, `F(35) = 3`, `F(69) = 4`.
- **`Erdos409Tight.lean`** (`2 * sqrt(n)`, strictly sharpens `Erdos409.lean` by `1.5x` / `2.25x` in `n`):
  - **`Erdos409Tight.phi_prime_sq`**: exact formula `phi (p * p) = p * p - p` for any prime `p`.
  - **`Erdos409Tight.erdos409_two_sqrt_bound`**: for every `n >= 1`, `stopTime n * stopTime n <= 4 * n` (i.e., `F(n) <= 2 * sqrt(n)`).
  - **`Erdos409Tight.erdos409_sample_records`**: kernel-verified values `F(4) = 1`, `F(15) = 2`, `F(35) = 3`, `F(69) = 4`.
- **`Erdos409Sqrt.lean`** (`sqrt(n)`, strictly sharpens `Erdos409Tight.lean` by `2x` / `4x` in `n` and `Erdos409.lean` by `3x` / `9x` in `n`):
  - **`Erdos409Sqrt.phi_add_two_factors_le`**: `phi n + p + q - 1 <= n` for coprime `n = p * q` (`p, q >= 2`).
  - **`Erdos409Sqrt.erdos409_sqrt_tight`**: for every `n >= 1`, `stopTime n * stopTime n <= n` (i.e., `F(n) <= sqrt(n)`).
  - **`Erdos409Sqrt.erdos409_le_nat_sqrt`**: for every `n >= 1`, `stopTime n <= Nat.sqrt n`.
  - **`Erdos409Sqrt.erdos409_sample_records`**: kernel-verified values `F(4) = 1`, `F(15) = 2`, `F(35) = 3`, `F(69) = 4`.
  - *(Minor comment nit: line 585 of `Erdos409Sqrt.lean` carries an older comment mentioning `2 * sqrt(n)`; the proved theorem is `stopTime n * stopTime n <= n`.)*

## Verification

```bash
lean -DautoImplicit=false Erdos409.lean
lean -DautoImplicit=false Erdos409Tight.lean
lean -DautoImplicit=false Erdos409Sqrt.lean
sha256sum -c SHA256SUMS.txt
```

- Zero imports (pure Lean `4.37.1` core, no Mathlib, no `Std`).
- Zero `sorry`, zero `native_decide`, zero errors, zero warnings.
- `#print axioms`:
  - `phi_add_div_le`, `erdos409_termination`, `erdos409_sqrt_bound`: `[propext, Classical.choice, Quot.sound]`
  - `erdos409_sample_records`: no axioms

## Scope Note

The exact asymptotic order of `F(n)` (`erdos_409.parts.i` and its `sigma(n) - 1` counterpart in `FormalConjectures/ErdosProblems/409.lean`) remains open. This repository establishes the elementary explicit upper bounds `F(n) <= 3 * sqrt(n)` (`Erdos409.lean`), `F(n) <= 2 * sqrt(n)` (`Erdos409Tight.lean`), and `F(n) <= sqrt(n)` (`Erdos409Sqrt.lean`) for all `n >= 1`.

## Author

`@staccoverflow` (https://x.com/staccoverflow)
