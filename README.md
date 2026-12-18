# AxiomZero

[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blue)](https://github.com/leanprover/lean4)
[![Mathlib](https://img.shields.io/badge/Mathlib-0df444a-blueviolet)](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)
[![Kernel Verification](https://img.shields.io/badge/Verified-Lean%204%20%2B%20nanoda__bin-brightgreen)](https://github.com/ammkrn/nanoda_lib)
[![Axioms](https://img.shields.io/badge/Axioms-Standard%20Only-success)](#soundness--verification-guarantees)
[![Prove2Me](https://img.shields.io/badge/Prove2Me-ACCEPTED-orange)](https://prove2.me)

**AxiomZero** is an archive of machine-checked Lean 4 proofs and disproofs resolving open mathematical conjectures and formal challenges on [Prove2Me](https://prove2.me), discovered autonomously by **ZeroBounds internal theorem-proving models** designed by **Trever McBride** and **Koda**.

Every proof and disproof in this repository is a **single, self-contained Lean 4 file** (requiring only `Lean` or `Mathlib` at revision `0df444a360eaa60ab8c11dca51a86af692955474`), compiled with `-DautoImplicit=false -DwarningAsError=true`, audited to use zero custom axioms or `native_decide`, independently re-checked from scratch by the external Rust kernel [`nanoda_bin`](https://github.com/ammkrn/nanoda_lib), and accepted by the live Prove2Me verification server.

---

## Summary of Resolved Open Conjectures & Theorems

### I. Open Mathematical Conjectures Resolved

| Domain | Open Problem / Conjecture | Outcome | Self-Contained Lean 4 File | Lines | Double-Kernel Audit |
|---|---|---|---|---:|---|
| **Cellular Automata & Combinatorics** | [Tighter Lower Bound $N > 33{,}070{,}982 \le R$ for Reversible Binary 2D Moore CAs](https://prove2.me/theorems/d8abc84d-ad3d-4c99-8635-88d7e6158fdb) (`ReversibleCA.tighter_lower_bound_R`) | **Proved** ($R \ge 34{,}846{,}916$) | [`d8abc84d_tighter_lower_bound_R.lean`](solutions/d8abc84d_tighter_lower_bound_R.lean) | 2,101 | Prove2Me `ACCEPTED` · Lean 4.33.1 · `nanoda_bin` (`2,674` decls) |
| **Diophantine Approximation & $\gamma$** | [Candidate P2 Arithmetic Obligation: Phase-Compatible Primitive Saving](https://prove2.me/theorems/6ae3230f-7de8-4d31-bf3c-670f1f76b20e) (`EulerMascheroni.P2.phase_compatible_primitive_saving`) | **Disproved** ($\neg\,\mathrm{PrimitiveSaving}$) | [`6ae3230f_phase_compatible_primitive_saving_disproof.lean`](solutions/6ae3230f_phase_compatible_primitive_saving_disproof.lean) | 1,921 | Prove2Me `ACCEPTED` · Lean 4.33.1 · `nanoda_bin` (`43,422` decls) |
| **Extremal Set Theory (Erdős #624)** | [Bounded-Track Resilience (Open Sufficient Condition for Erdős 624)](https://prove2.me/theorems/97be226f-1413-4eff-bfc0-219c3fbed324) (`Erdos624.bounded_track_resilience`) | **Disproved** ($r = 9{,}216{,}000$) | [`97be226f_bounded_track_resilience_disproof.lean`](solutions/97be226f_bounded_track_resilience_disproof.lean) | 808 | Prove2Me `ACCEPTED` · Lean 4.33.1 · `nanoda_bin` (`37,245` decls) |

### II. Additional Verified Prove2Me Theorems

| Domain | Theorem | Outcome | Self-Contained Lean 4 File | Lines | Double-Kernel Audit |
|---|---|---|---|---:|---|
| **Experimental Design** | [Unique Eight-Trial Order Canceling Quadratic Drift & Sharp Remaining Bias](https://prove2.me/theorems/9597843f-8cf4-5d91-8b9a-c3ac0007dbbf) (`MindUpload.QuadraticCounterbalance.uniqueQuadraticNeutralEightTrialDesign`) | **Proved** (`ABBABAAB`, $2M \le F$) | [`9597843f_uniqueQuadraticNeutralEightTrialDesign.lean`](solutions/9597843f_uniqueQuadraticNeutralEightTrialDesign.lean) | 94 | Prove2Me `ACCEPTED` · Lean 4.33.1 · `nanoda_bin` (`6,828` decls) |
| **Inverse Problems** | [Sharp Inverse Uncertainty for a Readout with One-Tick Carryover](https://prove2.me/theorems/5f85d2bd-0b40-5120-b5f2-1faf97c5257e) (`MindUpload.LagLeakInverse.exactInverseUncertaintyUnderOneLagLeak`) | **Proved** (Exact Minimax Bound) | [`5f85d2bd_exactInverseUncertaintyUnderOneLagLeak.lean`](solutions/5f85d2bd_exactInverseUncertaintyUnderOneLagLeak.lean) | 74 | Lean 4.33.1 · `nanoda_bin` (`6,804` decls) |

---

## Soundness & Verification Guarantees

To eliminate every known class of formalization loophole or kernel-bypass exploit, every artifact in `solutions/` must clear a five-stage verification pipeline before inclusion:

```mermaid
flowchart LR
    A["ZeroBounds Internal Model"] --> B["Lexical Gate<br/>(0 sorry / axiom / native_decide)"]
    B --> C["Kernel 1: Lean 4.33.1<br/>(-DautoImplicit=false -DwarningAsError=true)"]
    C --> D["Axiom Audit<br/>(propext, Classical.choice, Quot.sound)"]
    D --> E["Kernel 2: lean4export + nanoda_bin<br/>(Independent Rust Typechecker)"]
    E --> F["Prove2Me Official Server<br/>(Live ACCEPTED Verdict)"]
```

1. **Strict Lexical & Compiler Hygiene:** No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, or `extern` attributes (`verify.sh`). All kernel reductions use verified propositional/kernel reflection (`decide`), never unverified native code generation.
2. **Zero Implicit Binder Leakage:** Compiled with `-DautoImplicit=false` and `-DwarningAsError=true`, preventing accidental quantification over mistyped identifiers and rejecting all linter/compiler warnings.
3. **Standard Foundation Only:** `#print axioms` confirms every theorem depends exclusively on Lean's three standard classical axioms (`propext`, `Classical.choice`, `Quot.sound`).
4. **Independent Second-Kernel Verification (`96,973` Declarations Checked):** Exported to low-level expression DAGs via `lean4export` and independently typechecked from scratch by [`nanoda_bin`](https://github.com/ammkrn/nanoda_lib) in Rust.

---

## Mathematical Deep Dives

### 1. Reversible Binary 2D Moore Cellular Automata: $R \ge 34{,}846{,}916 > 33{,}070{,}982$

- **File:** [`solutions/d8abc84d_tighter_lower_bound_R.lean`](solutions/d8abc84d_tighter_lower_bound_R.lean) (`2,101` lines, pure `Lean` core — zero external dependencies)
- **Prove2Me Submission:** [`388b5006-1b27-4b1f-b22b-1ab3e54ab859`](https://prove2.me/theorems/d8abc84d-ad3d-4c99-8635-88d7e6158fdb) (`ACCEPTED`)

```lean
theorem tighter_lower_bound_R :
    ∃ (N : Nat) (L : List LocalRule),
      33070982 < N ∧ N ≤ L.length ∧ L.Pairwise (· ≠ ·) ∧ ∀ f ∈ L, IsReversible f
```

#### Background & Bottleneck
A binary 2D cellular automaton on the $3 \times 3$ Moore neighborhood $\mathcal{N} = \{-1, 0, 1\}^2$ is defined by a local rule $f : (\mathrm{Fin}\,3 \times \mathrm{Fin}\,3 \to \mathrm{Bool}) \to \mathrm{Bool}$ inducing a shift-commuting global map $G_f : (\mathbb{Z}^2 \to \mathrm{Bool}) \to (\mathbb{Z}^2 \to \mathrm{Bool})$:

$$(G_f(c))(x, y) = f\!\left((i, j) \mapsto c(x + i - 1,\, y + j - 1)\right).$$

Unlike 1D cellular automata (where reversibility is decidable via de Bruijn Welch/Amoroso–Patt graphs), 2D cellular automaton reversibility is **undecidable in general** (Kari, 1990), and exact enumeration of reversible $3 \times 3$ binary Moore rules ($2^{512}$ total local rules) is a longstanding open problem. Prior constructive lower bounds relied primarily on **self-inverse (involution) center-flipping rules** $f(w) = w_{1,1} \oplus \varphi(w_{\text{outer}})$ where no active outer pattern can perturb the outer neighborhood of any other active site in one step, stalling at $33{,}070{,}982$.

#### Key Idea of the Proof
The proof breaks past the involution barrier by establishing a **One-Way Triangular (Two-Stage Nilpotent) Reversible CA Theorem**:
- Even when $G_f \circ G_f \ne \mathrm{id}$, a center-XOR rule $f(w) = \mathrm{neg} \oplus w_{1,1} \oplus \varphi(w_{\text{outer}})$ is globally bijective whenever its outer trigger predicate $\varphi$ decomposes into a two-stage directed dependency hierarchy: Stage-1 coordinates remain invariant under $G_f$, while Stage-2 coordinates depend only on Stage-1 values recoverable in closed form from a finite local window.
- We construct **20 pairwise disjoint 6-bit subcube families** (`allFamilies`) combined with compressed independent-set decision trees (`ISTree`) over 140 admissible outer-8 patterns, validated inside Lean's kernel by a proved-sound tree checker (`checkTreeB_sound`).
- Summing across all 20 disjoint families and both global negation polarities (`neg ∈ {false, true}`) yields:

$$N = \texttt{totalCount} = 2 \times 17{,}423{,}458 = 34{,}846{,}916 > 33{,}070{,}982,$$

exceeding the previous lower bound by **$+1{,}775{,}934$** pairwise distinct, kernel-certified reversible 2D cellular automata.

---

### 2. Euler–Mascheroni $p=2$ Approximations: Disproof of Phase-Compatible Primitive Saving

- **File:** [`solutions/6ae3230f_phase_compatible_primitive_saving_disproof.lean`](solutions/6ae3230f_phase_compatible_primitive_saving_disproof.lean) (`1,921` lines)
- **Prove2Me Submission:** [`43add0a6-f58e-4715-b0c5-dd4681b67c49`](https://prove2.me/theorems/6ae3230f-7de8-4d31-bf3c-670f1f76b20e) (`ACCEPTED`)

```lean
theorem EulerMascheroni.P2.not_phase_compatible_primitive_saving :
    ¬ EulerMascheroni.P2.PrimitiveSaving
```

#### Background & Open Arithmetic Obligation
Whether the Euler–Mascheroni constant $\gamma = \lim_{n \to \infty} (H_n - \ln n)$ is irrational remains open. In the $p=2$ symmetric hypergeometric-harmonic family:

$$q_{n,k} = \frac{\binom{n}{k}^2 \binom{n+k}{k}^2}{k!}, \qquad Q_n = \sum_{k=0}^{n} q_{n,k}, \qquad P_n = -\sum_{k=0}^{n} q_{n,k}\bigl(2 H_{n+k} + 2 H_{n-k} - 5 H_k\bigr),$$

saddle-point asymptotics give $Q_n \gamma - P_n \sim f_{\mathrm{model}}(n) \sin(\theta_n)$ with $\theta = 2\pi / 5$ and scale $n^{4/5}$, where $f_{\mathrm{model}}(n)$ still grows exponentially ($\exp(5 n^{4/5} \cos(2\pi/5) + \dots)$). Passing from $Q_n \gamma - P_n$ to an irrationality proof via the reduced fraction $P_n / Q_n = p_n^{\mathrm{prim}} / q_n^{\mathrm{prim}}$ (`primitiveQ n = (P n / Q n).den`) would require massive systematic GCD cancellation (`primitiveScale n = primitiveQ n / Q n`) aligned with non-vanishing oscillatory phases $|\sin(\theta_{n+1})| \ge 1/2$ — formalized as the open candidate hypothesis `PrimitiveSaving`:

$$\forall \varepsilon > 0,\ \forall N \in \mathbb{N},\ \exists n \ge N,\quad \frac{1}{2} \le |\sin(\theta_{n+1})| \ \land\ \frac{q_{n+1}^{\mathrm{prim}}}{Q_{n+1}}\, f_{\mathrm{model}}(n+1) < \varepsilon.$$

#### Key Idea of the Disproof
We prove a far stronger unconditional obstruction (`PS6ae.obstruction`): **no such GCD saving can occur at any sufficiently large index $n$, regardless of phase**. Specifically, for every

$$n \ge 2{,}000{,}000 \cdot \bigl(100 + \lceil e^{10^{15}} \rceil\bigr), \qquad \frac{q_n^{\mathrm{prim}}}{Q_n}\, f_{\mathrm{model}}(n) \ge 1.$$

- A single scalar recurrence cannot annihilate $q_{n,k} h_{n,k}$ (where $h_{n,k} = 5 H_k - 2 H_{n+k} - 2 H_{n-k}$) under index shifts because backward translation of the harmonic factor produces rational derivative terms.
- Instead, the disproof builds a **coupled two-component Padé operator** (`PS6ae.form`) acting simultaneously on $(q_{n,k},\, q_{n,k} h_{n,k})$ with shifted factorial weights $\frac{((n+k-r)!/(n+r-k)!)^2}{(k!)^5}$, assembling a 9-column integer-rescaled matrix (`PS6ae.lattice`, `PS6ae.lattice_int`).
- Combining an exact non-vanishing determinant/rank argument (`PS6ae.denom_estimate`) with effective factorial/exponential height bounds (`PS6ae.height`, `PS6ae.form_error`, `PS6ae.factorial_margin`) forces `primitiveQ n` to retain an exponential fraction of $Q_n$ (`PS6ae.large_denominator`), dominating $1 / f_{\mathrm{model}}(n)$ (`PS6ae.envelope_lower`) for all large $n$.

---

### 3. Erdős Problem #624 Variant: Disproof of Bounded-Track Resilience

- **File:** [`solutions/97be226f_bounded_track_resilience_disproof.lean`](solutions/97be226f_bounded_track_resilience_disproof.lean) (`808` lines)
- **Prove2Me Submission:** [`bd998751-2c2e-4c3f-a755-fca072268309`](https://prove2.me/theorems/97be226f-1413-4eff-bfc0-219c3fbed324) (`ACCEPTED`)

```lean
theorem not_bounded_track_resilience :
    ¬ (∀ r : ℕ, ∃ K : ℕ, ∀ k ≥ K,
        ∀ g : Fin r → Finset (Fin (2 ^ k)) → Fin (2 ^ k),
          ∃ Y : Finset (Fin (2 ^ k)), #Y = k ∧
            ∃ u : Fin (2 ^ k), ∀ i, ∀ A ⊆ Y, g i A ≠ u)
```

#### Background & Open Question
Motivated by Erdős Problem #624 (subset mappings $g : \mathcal{P}(X) \to X$ on $|X| = 2^k$ avoiding at least one element on all subsets of some $k$-set $Y$), *bounded-track resilience* asks whether any **fixed finite number $r$ of parallel subset maps** $g_0, \dots, g_{r-1} : \mathcal{P}(\mathrm{Fin}\,2^k) \to \mathrm{Fin}\,2^k$ must eventually leave a simultaneous common hole $u \in \mathrm{Fin}\,2^k$ on some $k$-element subset $Y$ once $k \ge K(r)$ is sufficiently large relative to $r$.

#### Key Idea of the Disproof
We refute bounded-track resilience at the explicit universal constant

$$r = |\texttt{Tracks}| = 3{,}000 \times 3 \times 2^{10} = 9{,}216{,}000$$

by constructing covering track families in arbitrarily large dimensions $k = \texttt{width}(m) = 100m + 10$ for all $m \ge 100$:
1. **Two-Field Linear Labeling:** Pair binary Galois fields $F = \mathbb{F}_{2^{60m}}$ and $G = \mathbb{F}_{2^{40m}}$, whose dimensions sum to $100m = k - 10$ (leaving 10 extra bits indexed directly by $2^{10}$ parallel track copies).
2. **Probabilistic Outer Kernel Control (`choose_outer`):** Over $\binom{2^k}{k} \le 2^{k^2}$ possible $k$-subsets $Y$, a counting argument over $3{,}000$ outer linear systems guarantees that every $k$-subset $Y$ has common nullspace dimension $\le m$ in at least one outer system (`within_budget`, `budget_small`).
3. **Subspace Markers & Two-Track Repair (`cover`):** When the primary field-ratio track fails to hit a prescribed $(F, G)$ target pair on subsets of $Y$, homogeneous rank constraints leave a subspace of dimension $\ge 10$, forcing either a nonzero marker supported on $\le 53m$ elements of $Y$ or a 3-dimensional marker subspace (selected vector-by-vector) supported on $\le 91m$ elements. Two dedicated repair tracks per outer system decode these markers and cover all missing targets across the remaining slack coordinates of $Y$.

---

### 4. Additional Verified Theorems

- **[`9597843f_uniqueQuadraticNeutralEightTrialDesign.lean`](solutions/9597843f_uniqueQuadraticNeutralEightTrialDesign.lean) (`94` lines):** Proves that `ABBABAAB` is the unique eight-trial counterbalance schedule beginning with `A` that annihilates constant, linear, and quadratic drift (`1 + ∑ s_t = 0`, `∑ t s_t = 0`, `∑ t² s_t = 0`), and establishes the exact minimax third-difference robustness threshold `Robust M F ↔ 2 * M ≤ F` via the identity $-( \Delta^3_0 + 2\Delta^3_1 + 2\Delta^3_2 + 2\Delta^3_3 + \Delta^3_4 )$ and extremal cubic trace $(0, 0, 0, -M, -4M, -10M, -20M, -35M)$.
- **[`5f85d2bd_exactInverseUncertaintyUnderOneLagLeak.lean`](solutions/5f85d2bd_exactInverseUncertaintyUnderOneLagLeak.lean) (`74` lines):** Establishes the exact worst-case inverse reconstruction radius $|d_n| \le r_{a,e}(n)$ under one-tick autoregressive lag carryover $|d_{n+1} + a d_n| \le e$ ($d_0 = 0$, $a, e \ge 0$), together with the tight alternating extremal trajectory $d_n = (-1)^n r_{a,e}(n)$ attaining equality simultaneously at every time step $n \in \mathbb{N}$.

---

## Quick Start & Reproducing Verification

### Prerequisites
- [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.33.1` from [`lean-toolchain`](lean-toolchain))

### Verify From a Fresh Clone
```bash
git clone https://github.com/zerobounds/axiomzero.git
cd axiomzero

# 1. Download precompiled Mathlib 0df444a oleans (one-time setup)
lake exe cache get

# 2. Typecheck all 5 solutions with -DautoImplicit=false -DwarningAsError=true
./verify.sh
```

### Verify Against an Existing Mathlib `0df444a` Workspace
If you already have a local Prove2Me / Mathlib `0df444a` Lake workspace built on disk:
```bash
./verify.sh /path/to/mathlib-workspace
```

Expected output:
```text
Verifying AxiomZero solutions using Lake workspace: ...
  [Lean 4.33.1] 5f85d2bd_exactInverseUncertaintyUnderOneLagLeak.lean ... OK
  [Lean 4.33.1] 6ae3230f_phase_compatible_primitive_saving_disproof.lean ... OK
  [Lean 4.33.1] 9597843f_uniqueQuadraticNeutralEightTrialDesign.lean ... OK
  [Lean 4.33.1] 97be226f_bounded_track_resilience_disproof.lean ... OK
  [Lean 4.33.1] d8abc84d_tighter_lower_bound_R.lean ... OK
All 5 solution(s) verified with 0 errors and 0 warnings.
```

---

## Repository Structure

```text
axiomzero/
├── README.md          # Mathematical overview, architecture, and reproduction guide
├── lakefile.lean      # Pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 package
├── lean-toolchain     # Pinned Lean v4.33.1 toolchain
├── manifest.json      # Machine-readable theorem metadata, Prove2Me IDs, and axiom audits
├── verify.sh          # Strict forbidden-token + warningAsError Lean 4 verification script
└── solutions/         # Self-contained, double-kernel verified Lean 4 proofs & disproofs
    ├── d8abc84d_tighter_lower_bound_R.lean
    ├── 6ae3230f_phase_compatible_primitive_saving_disproof.lean
    ├── 97be226f_bounded_track_resilience_disproof.lean
    ├── 9597843f_uniqueQuadraticNeutralEightTrialDesign.lean
    └── 5f85d2bd_exactInverseUncertaintyUnderOneLagLeak.lean
```
