# JSP-000301 · Consecutive powerful numbers

Lean 4 formalization for **JSP-000301**: *if two consecutive positive integers are
powerful, must at least one be a perfect square?*

The answer is **no**. The consecutive integers

* `12167 = 23 ^ 3`
* `12168 = 2 ^ 3 * 3 ^ 2 * 13 ^ 2`

are both powerful, and neither is a perfect square (both lie strictly between
`110 ^ 2 = 12100` and `111 ^ 2 = 12321`).

## Contents

`JSP301.lean`:

| Name | Statement |
| --- | --- |
| `JSP301.Powerful` | `n` is powerful: every prime `p ∣ n` satisfies `p ^ 2 ∣ n` |
| `JSP301.powerful_12167` | `Powerful 12167` |
| `JSP301.powerful_12168` | `Powerful 12168` |
| `JSP301.not_square_12167` | `¬ IsSquare 12167` |
| `JSP301.not_square_12168` | `¬ IsSquare 12168` |
| `JSP301.exists_counterexample` | explicit consecutive pair, both powerful, neither square |
| `JSP301.solution` | the universal statement of the catalog question is false |

## Build

Requires [elan](https://github.com/leanprover/elan). The toolchain is pinned in
`lean-toolchain` and the dependencies in `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

## Axiom audit

```
#print axioms JSP301.solution
-- 'JSP301.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All other declarations in the file have the same standard footprint; there is no
`sorry` and no `native_decide`.

## Mathematical solution

The problem was answered negatively by Solomon W. Golomb, *Powerful numbers*,
Amer. Math. Monthly 77(8) (1970), 848–852 (https://doi.org/10.2307/2317020). The
specific pair above is the one recorded in the Justin Sun Prize catalog review
note for JSP-000301.
