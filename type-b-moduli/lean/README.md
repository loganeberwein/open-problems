# TypeB

Lean 4.37.1 with Mathlib v4.37.1. See [`../README.md`](../README.md).

```
lake exe cache get
lake build
```

| file | content |
|---|---|
| `TypeB/Basic.lean` | the recursions `A`, `B`; numerators `N` |
| `TypeB/Step1.lean` | `B_n(-s) = 2^n (1+s) h_n(1)` |
| `TypeB/Rolle.lean` | at least `n - 1` positive zeros |
| `TypeB/Axis.lean` | positivity on the imaginary axis |
| `TypeB/Main.lean` | zero count, Sturm property, `conjecture_4_13` |
| `TypeB/Check.lean` | `B_2` … `B_5` against the published table |
| `TypeB/ULC.lean` | Newton's inequalities, `B_ultraLogConcave` |
