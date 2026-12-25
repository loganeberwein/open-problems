# Lean project for #1141

**Nothing is proved here yet, and this project has not been built.**

It fixes the versions used by [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) (commit `cd181234`):

| | Version |
|---|---|
| Lean | `v4.38.0-rc2` |
| Mathlib | `3b556f815b81` |
| Tau Ceti | `234714a1` (tag `v4.38.0-rc2`) |

Tau Ceti pins the same Mathlib commit. It contains Hadamard factorization for entire functions of finite order (`TauCeti.finite_order_hadamard`, by Matteo Cipollina and Tau Ceti contributors).
