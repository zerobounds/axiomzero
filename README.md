# AxiomZero

Verified Lean 4 solutions for open [Prove2Me](https://prove2.me) theorems discovered by ZeroBounds internal theorem-proving models designed by Trever McBride and Koda.

Every solution in this repository is **double-kernel verified** under Prove2Me's pinned Lean toolchain:

- **Kernel 1 (Lean 4.33.1):** `lake env lean -DautoImplicit=false -DwarningAsError=true` against Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` with zero `sorry`, `admit`, `axiom`, or `native_decide`.
- **Kernel 2 (Independent Rust Typechecker):** Exported via `lean4export` and independently checked from scratch by [`nanoda_bin`](https://github.com/ammkrn/nanoda_lib).
- **Axiom Audit:** Verified via `#print axioms` to depend exclusively on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Verified Prove2Me Solutions

*(Both theorems were `Open` on Prove2Me as of `2026-12-15T02:00:03Z`.)*

| Prove2Me Theorem | Lean File | Axioms | Verification |
|---|---|---|---|
| [The unique eight-trial order canceling quadratic drift and its sharp remaining bias](https://prove2.me/theorems/9597843f-8cf4-5d91-8b9a-c3ac0007dbbf) (`MindUpload.QuadraticCounterbalance.uniqueQuadraticNeutralEightTrialDesign`) | [`9597843f_uniqueQuadraticNeutralEightTrialDesign.lean`](solutions/9597843f_uniqueQuadraticNeutralEightTrialDesign.lean) | Standard (`propext`, `Classical.choice`, `Quot.sound`) | Prove2Me `ACCEPTED` + Lean 4.33.1 + `nanoda_bin` (`6,828` decls) |
| [Sharp inverse uncertainty for a readout with one-tick carryover](https://prove2.me/theorems/5f85d2bd-0b40-5120-b5f2-1faf97c5257e) (`MindUpload.LagLeakInverse.exactInverseUncertaintyUnderOneLagLeak`) | [`5f85d2bd_exactInverseUncertaintyUnderOneLagLeak.lean`](solutions/5f85d2bd_exactInverseUncertaintyUnderOneLagLeak.lean) | Standard (`propext`, `Classical.choice`, `Quot.sound`) | Lean 4.33.1 + `nanoda_bin` (`6,804` decls) |

## Reproducing Verification

```bash
# 1. Fetch prebuilt Mathlib 0df444a oleans (once)
lake exe cache get

# 2. Verify all solutions with strict autoImplicit=false and warningAsError=true
./verify.sh
```

Or pass an existing Mathlib `0df444a` Lake workspace directly:

```bash
./verify.sh /path/to/lean-workspace
```

## Proof Highlights

- **`9597843f_uniqueQuadraticNeutralEightTrialDesign.lean`**: Proves both the uniqueness of the quadratic-neutral eight-trial counterbalance order `ABBABAAB` and the exact sharp worst-case bias tolerance `Robust M F ↔ 2 * M ≤ F` via the third-difference identity `-(Δ³₀ + 2Δ³₁ + 2Δ³₂ + 2Δ³₃ + Δ³₄)` and the matching cubic witness trace `(0, 0, 0, -M, -4M, -10M, -20M, -35M)`.
- **`5f85d2bd_exactInverseUncertaintyUnderOneLagLeak.lean`**: Proves both the inductive worst-case uncertainty bound `|d n| ≤ radius a e n` under one-tick lag leakage and constructs the exact alternating attainment witness `fun n => (-1 : ℝ)^n * radius a e n` realizing equality at every step `n`.
