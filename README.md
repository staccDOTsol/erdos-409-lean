# Erdős Problem 409: Unconditional `F(n) <= 3 * sqrt(n)` in Zero-Import Lean 4

This repository gives a standalone, zero-import Lean `4.37.1` formalization proving an unconditional explicit `O(sqrt(n))` upper bound on the stopping time `F(n)` of the Erdős Problem 409 iteration `n |-> phi(n) + 1` until a prime is reached:

- **`Erdos409.phi_add_div_le`**: for every `n`, `p >= 2`, and `p | n`, we have `phi(n) + n / p <= n`.
- **`Erdos409.erdos409_termination`**: for every `n >= 1`, the iteration `n |-> phi(n) + 1` reaches a prime.
- **`Erdos409.erdos409_sqrt_bound`**: for every `n >= 1`, `stopTime n * stopTime n <= 9 * n` (i.e., `F(n) <= 3 * sqrt(n)`), beating the trivial `O(n)` bound by a factor of `sqrt(n)` using only elementary number theory.
- **`Erdos409.erdos409_sample_records`**: kernel-verified values `F(4) = 1`, `F(15) = 2`, `F(35) = 3`, `F(69) = 4`.

## Verification

```bash
lean -DautoImplicit=false Erdos409.lean
sha256sum -c SHA256SUMS.txt
```

- Zero imports (pure Lean `4.37.1` core, no Mathlib, no `Std`).
- Zero `sorry`, zero `native_decide`, zero errors, zero warnings.
- `#print axioms`:
  - `phi_add_div_le`, `erdos409_termination`, `erdos409_sqrt_bound`: `[propext, Classical.choice, Quot.sound]`
  - `erdos409_sample_records`: no axioms

## Scope Note

The exact asymptotic order of `F(n)` (`erdos_409.parts.i` and its `sigma(n) - 1` counterpart in `FormalConjectures/ErdosProblems/409.lean`) remains open. This repository establishes the elementary explicit upper bound `F(n) <= 3 * sqrt(n)` for all `n >= 1`.

## Author

`@staccoverflow` (https://x.com/staccoverflow)
