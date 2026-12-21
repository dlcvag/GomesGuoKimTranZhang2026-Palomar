# Newton's Method and Policy Iterations for Viscous Hamilton–Jacobi Equations: Palomar source repository

This repository contains the standalone Lean 4 formalization of Sections 2–7 of **Newton's Method
and Policy Iterations for Viscous Hamilton–Jacobi Equations**, by Diogo A. Gomes, Xiaoqin Guo,
Yeoneung Kim, Hung V. Tran, and Yuming P. Zhang, together with the Lean source needed to prove
all 23 target results. The public paper is [arXiv:2611.15678](https://arxiv.org/abs/2611.15678)
(v1). This formalization was made from the authors' revised manuscript snapshot `main_short.tex`
(SHA-256 `f26cf775640e2667ec4b8012f398120a4a38129c5cb3d7ce3bdca5ae1f5327a2`, 2,652 lines),
independent of the earlier `arXiv:2611.15678v1` formalization. Section 8 (numerical experiments)
is out of scope. Raw `.tex` manuscript sources are not committed to this repository.

The statements are independently specified in [Challenge.lean](Challenge.lean).
[Solution.lean](Solution.lean) imports `NewtonViscousHJ.MainTheorems`, which connects those
statements to the included proof development via [NewtonViscousHJ/Bridge.lean](NewtonViscousHJ/Bridge.lean),
and [comparator.json](comparator.json) selects all 23 comparisons. `Challenge.lean` imports only
`Mathlib` (960 lines, 54 KB) and contains 23 deliberate `sorry` placeholders: those are the
statement specification, not unfinished proofs in `Solution.lean`.

**Verification:** on 21 December 2026 the full build (`lake build`) passed on Lean 4.36.0
(`19484 jobs`), including `Challenge` and `Solution`, with zero errors. The only `sorry`
warnings are the 23 intentional placeholders in `Challenge.lean` (plus harmless
module-system warnings on the non-`module` wrapper files and 4 unused-variable warnings matching
the signature of `lemma_4_1_policy_eq_newton`). All 23 `Solution` theorems depend only on the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), checked via
`lake env lean verification/Axioms.lean`. On the same day
`lake comparator --config comparator.json --inadvisably-no-sandbox` checked all 23 comparisons
and reported `"Lean default kernel accepts the solution"` and `"Your solution is okay!"`
(exit `0`). That local macOS run used `--inadvisably-no-sandbox`, so it was not sandboxed; the
comparator's Linux `bwrap` sandbox was not run, and no official Palomar preflight, editorial
review, or registration is claimed.

## Mathematical content

The paper analyzes Newton's method and classical policy iteration for viscous Hamilton–Jacobi
equations on $\mathbb{R}^n \times [0, T]$ (and the periodic torus $\mathbb{T}^n \times [0, T]$
for PINN certificates):

1. **Setup & well-posedness (Section 2):** smooth truncation of Hamiltonians into the
   globally bounded class (`ModifiedHam`) and parabolic Schauder well-posedness of each
   linearized Newton step.
2. **Global and local convergence (Section 3):** global exponential $L^\infty$ convergence under
   a uniform gradient bound $\|D_p H\| \le M_1$, and local quadratic convergence in the
   standard parabolic Hölder norm `parabolicC2Norm`.
3. **Policy iteration (Section 4):** equivalence between classical policy iteration and Newton's
   method via the control envelope identity, yielding global $L^\infty$ and local quadratic
   convergence.
4. **Fully nonlinear equations (Section 5):** local quadratic convergence of Newton's method for
   uniformly parabolic $F(x, Du, D^2 u)$.
5. **Small-viscosity Nash–Moser iteration (Section 6):** spatial smoothing estimates,
   $\varepsilon$-uniform $C_b^s$ linear estimates with jointly continuous spatial derivatives,
   heat Duhamel gradient Hölder bounds, residual identity, explicit continuous residual extension
   and one-step estimate, and the small-viscosity Nash–Moser convergence criterion from an
   isotropic $C_b^{m+6}$ initial guess.
6. **Deterministic PINN a posteriori certificates (Section 7):** exponential-weight linear energy
   estimate with exact constant $\sqrt{2} e^{(1 + B^2)T/2}$, nonlinear stability, residual
   identity, a posteriori bound, and $L^4$/calibration remark on the periodic torus.

The 23 targets, all in the namespace `NewtonViscousHJ`:

| Paper | Statement | Target |
|---|---|---|
| Remark 2 | Smooth truncation of $H$ yielding bounded $C^1$ derivatives | `remark_2_modifiedHam` |
| Remark 3 | Existence and uniqueness of each Newton step in $X_T$ | `remark_3_newtonStep_exists_unique` |
| Theorem 3.1 | Global $L^\infty$ exponential convergence under $\|D_p H\| \le M_1$ | `theorem_3_1_global_Linfty_convergence` |
| Theorem 3.1 (via Remark 2) | Global $L^\infty$ convergence for `ModifiedHam` | `theorem_3_1_of_modifiedHam` |
| Theorem 3.2 | Local quadratic convergence in `parabolicC2Norm` | `theorem_3_2_local_quadratic_convergence` |
| Lemma 4.1 (coefficients) | Per-step equality of policy and Newton coefficients | `lemma_4_1_step_coeff_eq` |
| Lemma 4.1 | Classical policy iteration coincides with Newton's method | `lemma_4_1_policy_eq_newton` |
| Corollary 4.2 | Global $L^\infty$ and local quadratic convergence of policy iteration | `corollary_4_2_policy_convergence` |
| Theorem 5.1 | Local quadratic convergence for uniformly parabolic fully nonlinear PDEs | `theorem_5_1_fully_nonlinear_local_quadratic` |
| Lemma 6.2 (same-order) | Same-order $C^{s,\sigma}$ stability of spatial smoothing | `lemma_6_2_smoothing_same` |
| Lemma 6.2 (gain) | Derivative-gain estimate for spatial smoothing | `lemma_6_2_smoothing` |
| Lemma 6.3 | Vanishing-moment approximation estimate for $(I - S_\theta)w$ | `lemma_6_3_smoothing_approx` |
| Lemma 6.4 | $\varepsilon$-uniform $C_b^s$ linear estimate with continuous spatial derivatives | `lemma_6_4_linear_uniform` |
| Lemma 6.5 | Heat Duhamel spatial Hölder gradient bound | `lemma_6_5_heat_gradient_holder` |
| Corollary 6.6 | Spatial $C^{l+1,\sigma}$ gradient Hölder bound for linear viscous PDE | `corollary_6_6_linear_holder` |
| Lemma 6.7 | Linearized viscous residual identity | `lemma_6_7_residual_identity` |
| Proposition 6.8 | One-step Nash–Moser estimate with continuous residual extension | `proposition_6_8_onestep_estimate` |
| Theorem 6.1 | Small-viscosity Nash–Moser convergence criterion | `theorem_6_1_nash_moser_criterion` |
| Lemma 7.1 | Periodic torus linear energy estimate ($\sqrt{2} e^{(1+B^2)T/2}$) | `lemma_7_1_pinn_linear_energy` |
| Lemma 7.2 | Nonlinear stability estimate on the periodic torus | `lemma_7_2_pinn_nonlinear_stability` |
| Lemma 7.3 | PINN residual identity | `lemma_7_3_pinn_residual_identity` |
| Theorem 7.4 | Deterministic a posteriori PINN certificate | `theorem_7_4_pinn_aposteriori` |
| Remark after Thm. 7.4 | $L^4$ and calibration form of the PINN certificate | `remark_7_5_pinn_L4_and_calibration` |

## Conventions and divergences

- `Challenge.lean` imports only `Mathlib` and defines `IsInitC2Alpha`, `IsParabolicC2Holder`, and
  the explicit paper norm `parabolicC2Norm` directly on raw functions.
  `NewtonViscousHJ/Bridge.lean` proves exact equivalence to the `TauCeti` `CkHolderSpace` and
  `ParabolicC2HolderSpace` carriers used inside the proofs.
- `NewtonViscousHJ/Spec/Definitions.lean` is byte-identical to the definitions section of
  `Challenge.lean` (differing only in the file header docstring and closing `end NewtonViscousHJ`).
- Theorems 3.2, 5.1, and Corollary 4.2 are stated directly in `parabolicC2Norm`.
- Lemma 6.4 explicitly returns jointly continuous spatial derivatives through order $s$
  (`HasContBoundedSpatialDerivs`), proved non-circularly via comparison, Lemma 6.5 Hölder
  bounds, and interpolation.
- Proposition 6.8 uses the explicit continuous extension `residualExtension` agreeing with
  `viscousResidual` on $(0, T]$.
- Theorem 6.1 uses the isotropic $C_b^{m+6}$ predicate `IsotropicCb` with Hamiltonian
  regularity `HamLocalSmooth n (m + 6) H`.
- Lemma 7.1 uses the exponential-weight test function $2 e^{-At} z$ with $A = 1 + B^2$ and
  exact constant `pinnEnergyConst T B = √2 * exp((1 + B^2) * T / 2)`.
- Section 8 (numerical experiments) is out of scope.

[formalization.yaml](formalization.yaml) records the same metadata in the registry `v0.4` format.

## Layout

| Path | Contents |
|---|---|
| `Challenge.lean` | Pure-Mathlib definitions and the 23 target statements (960 lines, 54,168 bytes) |
| `Solution.lean` | Entry point importing `NewtonViscousHJ.MainTheorems` (13 lines) |
| `NewtonViscousHJ/Spec/Definitions.lean` | Definitions matching `Challenge.lean` (565 lines) |
| `NewtonViscousHJ/Bridge.lean` | Equivalence bridge between pure-Mathlib spec and proof carriers (1,237 lines) |
| `NewtonViscousHJ/MainTheorems.lean` | Proofs of all 23 target theorems (745 lines) |
| `NewtonViscousHJ/Proofs/` | Paper proof modules: 28 modules, 28,036 lines |
| `NewtonViscousHJ/PaperLib/` | Vendored transitive `PaperLib` cone: 22 modules, 13,944 lines |
| `comparator.json` | All 23 comparisons and permitted standard Lean axioms |
| `formalization.yaml` | Registry metadata (`v0.4`, validated) |
| `reference/source-manifest.json` | Provenance, line counts, and SHA-256 hashes |
| `verification/` | Local build, axiom, and comparator logs (gitignored) |

## Provenance

This repository is completely standalone and depends only on public `mathlib` and `TauCeti`
(pinned in `lakefile.toml` and `lake-manifest.json`, Lean `v4.36.0`). The 22 transitive
`PaperLib` modules under `NewtonViscousHJ/PaperLib/` are vendored from `formal-papers` at rev
`91adefe6461210c45db016e24d90cbff62062886` with import-only rewrites, and the 28 modules under
`NewtonViscousHJ/Proofs/` are copied from `newton-viscous-hj-short` with import-only rewrites.
No `cslib`, `cslib-frontier`, or private package dependency is required. See
[reference/source-manifest.json](reference/source-manifest.json) for per-file source paths and
SHA-256 hashes.

## Building

```bash
lake exe cache get
lake build
```

To verify axioms for all 23 target theorems:

```bash
lake env lean verification/Axioms.lean
```

To run the comparator (on Linux, where the `bwrap` sandbox is available):

```bash
lake comparator --config comparator.json
```
