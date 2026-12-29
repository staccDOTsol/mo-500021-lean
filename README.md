> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# mo-500021-lean

Standalone zero-import Lean `4.37.1` proofs of exact small Ramsey numbers (`R(2, t) = t`, `R(3, 3) = 6`, `R(3, 4) = 9`, `R(4, 4) = 18` via Paley `P_17`) and the smallest instance `t = 4` of MathOverflow 500021 (`google-deepmind/formal-conjectures#12858`).

Author: `@staccoverflow` (https://x.com/staccoverflow)

## Verified Theorems (`namespace Mathoverflow500021`)

- `hasRamsey_symm`: symmetry `R(s, t) = R(t, s)` (`[propext, Quot.sound]`).
- `ramsey_2_exact`: exact `R(2, t) = t` for every `t` (std-3).
- `hasRamsey_add`: Erdos-Szekeres recursion (`hs : 1 <= s`, std-3).
- `sum_deg_even`: handshaking lemma for finite simple graphs (std-3).
- `ramsey_3_3_exact`: exact `R(3, 3) = 6` (`C_5` lower bound, `0` axioms on `c5_no_k3`; Erdos-Szekeres upper bound, std-3).
- `ramsey_3_4_exact`: exact `R(3, 4) = 9` (`circulant(8, {1, 4, 7})` lower bound, `0` axioms on `circ8_no_k3`; handshaking parity `9 * 3 = 27` odd upper bound, std-3).
- `ramsey_4_4_exact`: exact `R(4, 4) = 18` (Paley graph `P_17` lower bound, `0` axioms on `paley17_no_k4`; Erdos-Szekeres `9 + 9 = 18` upper bound, std-3).
- `mo500021_t4`: complete proof of `a = b = 3, t = 4`: `R(3, 4) - R(2, 4) = 5 <= 9 = R(4, 4) - R(3, 4)` (std-3).

Note on docstring: line 14 of `MO500021.lean` writes `not_hasRamsey_2_left_pred`; the actual theorem name is `not_hasRamsey_2_left_of_lt`. The file is kept byte-for-byte identical to the audited SHA256.

## Contents

- `MO500021.lean` (`887` lines, `41,953` bytes, zero Mathlib, zero Std, zero `sorry`, zero `native_decide`, `-DautoImplicit=false`)
- `LICENSE` (MIT)
- `CHANGELOG.md`
- `.github/FUNDING.yml`
- `SHA256SUMS.txt`

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO500021.lean
shasum -a 256 -c SHA256SUMS.txt
```

All `31/31` theorems depend only on subsets of `[propext, Classical.choice, Quot.sound]`.
The general `t >= 5` monotonicity question from MathOverflow 500021 remains open.
