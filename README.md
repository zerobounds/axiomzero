# AxiomZero

Verified Lean 4 proofs and disproofs for open [Prove2Me](https://prove2.me) mathematical conjectures and theorems discovered by ZeroBounds internal theorem-proving models designed by Trever McBride and Koda.

Every solution in this repository is **double-kernel verified** under Prove2Me's pinned Lean toolchain:

- **Kernel 1 (Lean 4.33.1):** `lake env lean -DautoImplicit=false -DwarningAsError=true` against Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` with zero `sorry`, `admit`, `axiom`, or `native_decide`.
- **Kernel 2 (Independent Rust Typechecker):** Exported via `lean4export` and independently checked from scratch by [`nanoda_bin`](https://github.com/ammkrn/nanoda_lib).
- **Axiom Audit:** Verified via `#print axioms` to depend exclusively on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Open Mathematical Conjectures Resolved

| Prove2Me Open Conjecture | Result | Lean File | Axioms | Verification |
|---|---|---|---|---|
| [Open Problem: Tighter Lower Bound $N > 33{,}070{,}982 \le R$ for Reversible Binary 2D Moore CAs](https://prove2.me/theorems/d8abc84d-ad3d-4c99-8635-88d7e6158fdb) (`ReversibleCA.tighter_lower_bound_R`) | **Proved** ($R \ge 34{,}846{,}916$) | [`d8abc84d_tighter_lower_bound_R.lean`](solutions/d8abc84d_tighter_lower_bound_R.lean) | Standard (`propext`, `Classical.choice`, `Quot.sound`) | Prove2Me `ACCEPTED` + Lean 4.33.1 + `nanoda_bin` (`2,674` decls) |
| [Candidate P2 arithmetic obligation: phase-compatible primitive saving](https://prove2.me/theorems/6ae3230f-7de8-4d31-bf3c-670f1f76b20e) (`EulerMascheroni.P2.phase_compatible_primitive_saving`) | **Disproved** ($\neg\,\mathrm{PrimitiveSaving}$) | [`6ae3230f_phase_compatible_primitive_saving_disproof.lean`](solutions/6ae3230f_phase_compatible_primitive_saving_disproof.lean) | Standard (`propext`, `Classical.choice`, `Quot.sound`) | Prove2Me `ACCEPTED` + Lean 4.33.1 + `nanoda_bin` (`43,422` decls) |
| [Bounded-track resilience (open sufficient condition for Erdős 624)](https://prove2.me/theorems/97be226f-1413-4eff-bfc0-219c3fbed324) (`Erdos624.bounded_track_resilience`) | **Disproved** ($r = 9{,}216{,}000$) | [`97be226f_bounded_track_resilience_disproof.lean`](solutions/97be226f_bounded_track_resilience_disproof.lean) | Standard (`propext`, `Classical.choice`, `Quot.sound`) | Prove2Me `ACCEPTED` + Lean 4.33.1 + `nanoda_bin` (`37,245` decls) |

## Additional Verified Prove2Me Solutions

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

- **`d8abc84d_tighter_lower_bound_R.lean`**: Resolves the open lower-bound problem for reversible binary 2D $3\times 3$ Moore cellular automata by proving a general **One-Way Triangular Non-Involution Reversible CA Theorem** and combining 20 pairwise disjoint 6-bit subcube families with $13{,}098{,}102$ independent outer-8 sets to construct **$N = 34{,}846{,}916 > 33{,}070{,}982$** ($+1{,}775{,}934$ above the previous record) pairwise distinct reversible 2D Moore cellular automata.
- **`6ae3230f_phase_compatible_primitive_saving_disproof.lean`**: Refutes the open `PrimitiveSaving` candidate arithmetic obligation for the $p=2$ Euler–Mascheroni rational approximation scheme by constructing a coupled two-component Padé obstruction $(A(k), B(k))$ against $(q_k, q_k h_k)$ with $h_k = 5H_k - 2H_{n+k} - 2H_{n-k}$, proving that the reduced denominator `primitiveQ n` remains exponentially large for all $n \ge 2\times 10^6(100 + \lceil e^{10^{15}}\rceil)$.
- **`97be226f_bounded_track_resilience_disproof.lean`**: Disproves the open bounded-track resilience conjecture (proposed sufficient condition for Erdős Problem #624) at fixed track count $r = 3000 \cdot 3 \cdot 2^{10} = 9{,}216{,}000$ for all dimensions $k = 100m + 10$ ($m \ge 100$), using pairs of binary Galois fields of dimensions $60m$ and $40m$ together with one-vector-at-a-time 3-dimensional subspace markers and two repair tracks per outer system.
- **`9597843f_uniqueQuadraticNeutralEightTrialDesign.lean`**: Proves both the uniqueness of the quadratic-neutral eight-trial counterbalance order `ABBABAAB` and the exact sharp worst-case bias tolerance `Robust M F ↔ 2 * M ≤ F` via the third-difference identity `-(Δ³₀ + 2Δ³₁ + 2Δ³₂ + 2Δ³₃ + Δ³₄)` and the matching cubic witness trace `(0, 0, 0, -M, -4M, -10M, -20M, -35M)`.
- **`5f85d2bd_exactInverseUncertaintyUnderOneLagLeak.lean`**: Proves both the inductive worst-case uncertainty bound `|d n| ≤ radius a e n` under one-tick lag leakage and constructs the exact alternating attainment witness `fun n => (-1 : ℝ)^n * radius a e n` realizing equality at every step `n`.
