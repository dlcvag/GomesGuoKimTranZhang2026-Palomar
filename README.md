# Newton's Method and Policy Iterations for Viscous Hamilton–Jacobi Equations: Palomar source repository

This repository contains a standalone Lean 4 formalization of **Newton's Method and Policy
Iterations for Viscous Hamilton–Jacobi Equations** by Diogo A. Gomes, Xiaoqin Guo, Yeoneung
Kim, Hung V. Tran, and Yuming P. Zhang.

## Challenge scope

[Challenge.lean](Challenge.lean) specifies the **six main results** shared by
`main_short.tex` and `main_revised.tex`. Both abstracts highlight the five theorems
and the policy iteration result in Corollary 4.2. The table gives the statement lines
in each manuscript and the Lean names in the `NewtonViscousHJ` namespace.

| Result | Statement | Short | Revised | Lean target |
|---|---|---:|---:|---|
| Theorem 3.1 | Global geometric convergence of Newton iterates in $L^\infty$ | 556–569 | 732–745 | `theorem_3_1_global_Linfty_convergence` |
| Theorem 3.2 | Local quadratic convergence in the parabolic Hölder norm | 656–674 | 880–907 | `theorem_3_2_local_quadratic_convergence` |
| Corollary 4.2 | Policy iteration produces the Newton iterates and inherits both rates | 808–820 | 1111–1125 | `corollary_4_2_policy_convergence` |
| Theorem 5.1 | Local quadratic convergence for fully nonlinear parabolic equations | 915–936 | 1254–1284 | `theorem_5_1_fully_nonlinear_local_quadratic` |
| Theorem 6.1 | Small-viscosity Nash–Moser convergence criterion | 1056–1105 | 1488–1541 | `theorem_6_1_nash_moser_criterion` |
| Theorem 7.4 | A posteriori PINN energy error bound on the torus | 2050–2072 | 2919–2962 | `theorem_7_4_pinn_aposteriori` |

For Theorem 3.1 the challenge takes the global bound $\|D_pH\| \le M_1$ explicitly,
so the constant depends only on $T$ and $M_1$. The modified Hamiltonian in both
manuscripts satisfies this bound. Corollary 4.2 gives the same uniformity, with
$M_1$ bounding either $D_pH$ or the control drift $b$. The representation guarantees
a finite bound on $b$.

[comparator.json](comparator.json) selects exactly these six statements. Each has one
intentional `sorry` in the Mathlib-only challenge. [Solution.lean](Solution.lean) imports
[MainTheorems.lean](NewtonViscousHJ/MainTheorems.lean), which proves all six and retains
17 supporting results from Sections 2–7. These include the modified-Hamiltonian case,
well-posedness of each Newton step, the policy coefficient identity, the smoothing and
linear estimates, and the PINN energy and residual lemmas.

## Conventions and divergences

- `Challenge.lean` imports only `Mathlib` and defines `IsInitC2Alpha`, `IsParabolicC2Holder`, and
  the explicit paper norm `parabolicC2Norm` directly on raw functions.
  `NewtonViscousHJ/Bridge.lean` proves exact equivalence to the `TauCeti` `CkHolderSpace` and
  `ParabolicC2HolderSpace` carriers used inside the proofs.
- All 78 definitions, structures and abbreviations in the standalone challenge are
  used by the six statements. They appear verbatim at the beginning of
  `NewtonViscousHJ/Spec/Definitions.lean`. Its final section keeps 11 additional
  declarations for the solution, including the cutoff and heat kernel definitions.
- `ValueFn`, `Hamiltonian` and `FNOperator` abbreviate the underlying function types.
  `HasInitialTrace g u` means $u(x,0)=g(x)$ for every $x$. Function sums, differences
  and negatives are pointwise. The local name `e` denotes the error in the parabolic
  norm. In Theorem 6.1, `steps` specifies the correction rule used for both existence
  and uniqueness.
- Theorems 3.2 and 5.1 and Corollary 4.2 use `parabolicC2Norm`. Each states
  $0 < \delta_0 \le 1$ and $C_*\delta_0 \le 1/2$ explicitly. Theorem 5.1 obtains
  these bounds by reducing the original radius to $\min(\delta,1,1/(2C_*))$.
- Corollary 4.2 extends any evaluated initial policy to a full policy iteration.
  Evaluation requires the equation only for $0<t<T$, with the trace and regularity
  on the closed slab. After each minimizing update the Newton residual extends
  continuously to both endpoints. Uniqueness gives equality on the slab with
  every Newton sequence from the same starting value. The initial evaluation
  and the exact solution are inputs.
- Theorem 6.1 uses the isotropic $C_b^{m+6}$ predicate `IsotropicCb` with Hamiltonian
  regularity `HamLocalSmooth n (m + 6) H`. As in (6.4), `SmoothingKernel` accepts
  any smooth, compactly supported kernel of mass one whose moments vanish through
  order $N_* \ge m+3$. No symmetry or fixed support radius is required.
  Every iterate has a right time derivative at zero. Each residual and its
  spatial derivatives through order $m+3$ are bounded and jointly continuous
  on the closed slab.
  In Lemma 6.3, compactness supplies a radius $R\ge 1$ for the given kernel.
  The Taylor increments have length at most $R/\theta$, so the constant absorbs
  $R^{r+\sigma}$ while the rate $\theta^{s-r-\sigma}$ stays unchanged.
- Both versions of Theorem 7.4 use $C(T,M_1)$. Lean uses the explicit value
  $\sqrt{2}\exp((1+M_1^2)T/2)$ from the short manuscript's proof of Lemma 7.1.
  The predicate `SmoothPeriodic` requires regularity and spatial periodicity only
  on $[0,T]$. Both residuals use the time derivative within that interval.
  The proof extends each function by reflection in time and shows that the
  extension preserves the residuals, energy norm and certificate on $[0,T]$.
- Section 8 (numerical experiments) is out of scope.

[formalization.yaml](formalization.yaml) records the same metadata in the registry `v0.4` format.

## Layout

| Path | Contents |
|---|---|
| `Challenge.lean` | Mathlib definitions and six target statements |
| `Solution.lean` | Entry point importing `NewtonViscousHJ.MainTheorems` |
| `NewtonViscousHJ/Spec/Definitions.lean` | Shared definitions followed by the supporting declarations |
| `NewtonViscousHJ/TimeExtension.lean` | Differentiable extension across both time endpoints |
| `NewtonViscousHJ/PeriodicExtension.lean` | Preservation of spatial regularity, periodicity and time derivatives |
| `NewtonViscousHJ/Bridge.lean` | Proofs connecting the specification to the internal definitions and estimates |
| `NewtonViscousHJ/MainTheorems.lean` | Proofs of the six targets and 17 supporting results |
| `NewtonViscousHJ/Proofs/` | Paper proof modules: 28 modules, 28,033 lines |
| `NewtonViscousHJ/PaperLib/` | Vendored transitive `PaperLib` cone: 22 modules, 13,944 lines |
| `comparator.json` | Six comparisons and permitted standard Lean axioms |
| `formalization.yaml` | Registry metadata (`v0.4`) |
| `reference/source-manifest.json` | Provenance, line counts, and SHA-256 hashes |
| `verification/` | Local build, axiom, and comparator logs (gitignored) |

## Provenance

The public paper is [arXiv:2611.15678](https://arxiv.org/abs/2611.15678). The proof
development used a 2,652-line snapshot of `main_short.tex`, independently of the
earlier arXiv v1 formalization. In the [source manifest](reference/source-manifest.json),
`manuscript` records this original snapshot and `challenge_manuscripts` records the two
versions used for the table above. Line references within the Lean definitions and
supporting proofs use the original snapshot. Shared equation labels identify formulas
whose numbers differ between manuscripts. The repository excludes the raw TeX files.

This repository is completely standalone and depends only on public `mathlib` and `TauCeti`
(pinned in `lakefile.toml` and `lake-manifest.json`, Lean `v4.36.0`). The 22 transitive
`PaperLib` modules under `NewtonViscousHJ/PaperLib/` are vendored from `formal-papers` at rev
`91adefe6461210c45db016e24d90cbff62062886` with import-only rewrites. The 28 modules under
`NewtonViscousHJ/Proofs/` come from `newton-viscous-hj-short`. In addition to rewriting
imports, we generalized the kernel assumptions and estimates in `SmoothingKernel.lean`
and `SpatialSmoothing.lean`, exposed iterate and residual regularity in
`NashMoserConvergence.lean`, and corrected references in six other modules.
No `cslib`, `cslib-frontier`, or private package dependency is required. See
[reference/source-manifest.json](reference/source-manifest.json) for per-file source paths and
SHA-256 hashes.

## Building and verification

On 21 December 2026, `lake build` passed with Lean 4.36.0. All 23 proofs in
`MainTheorems.lean` depend only on `propext`, `Classical.choice` and `Quot.sound`. The comparator
checked all six targets and Lean's default kernel accepted the solution. The local
macOS run used `--inadvisably-no-sandbox`. The Linux sandbox and official Palomar
preflight remain untested.

To build the project, run

```bash
lake exe cache get
lake build
```

To check the axioms of exactly the six configured targets, run

```bash
python3 -c '
import json
print("import Solution")
for name in json.load(open("comparator.json"))["theorem_names"]:
    print("#print axioms", name)
' | lake env lean --stdin
```

On Linux with `bwrap`, run the sandboxed comparator with

```bash
lake comparator --config comparator.json
```
