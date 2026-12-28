# Newton's Method and Policy Iterations for Viscous Hamilton–Jacobi Equations

This standalone Lean 4 project formalizes six results from the
[paper](https://arxiv.org/abs/2611.15678) by Diogo A. Gomes, Xiaoqin Guo,
Yeoneung Kim, Hung V. Tran, and Yuming P. Zhang for the Palomar registry.

## Challenge scope

[Challenge.lean](Challenge.lean) specifies the **six main results** shared by
`main_short.tex` and `main_revised.tex`. The Lean declarations are in the
`NewtonViscousHJ` namespace.

**Theorem 6.1 follows the version submitted for publication.** It is slightly stronger
than [Theorem 6.1 in arXiv:2611.15678v2](https://arxiv.org/html/2611.15678v2#S6.Thmthm1).
The preprint allows the threshold and error constant to depend on the individual
initial guess and its trace. In the submitted version and the Lean proof, the
same two constants work for all guesses whose mixed derivatives through order
$m+6$ satisfy a common bound.

| Result | Statement | Short | Revised | Lean target |
|---|---|---:|---:|---|
| Theorem 3.1 | Global geometric convergence of Newton iterates in $L^\infty$ | 576–589 | 732–745 | `theorem_3_1_global_Linfty_convergence` |
| Theorem 3.2 | Local quadratic convergence in the parabolic Hölder norm | 676–694 | 880–907 | `theorem_3_2_local_quadratic_convergence` |
| Corollary 4.2 | Policy iteration produces the Newton iterates and inherits both rates | 829–841 | 1111–1125 | `corollary_4_2_policy_convergence` |
| Theorem 5.1 | Local quadratic convergence for fully nonlinear parabolic equations | 936–957 | 1254–1284 | `theorem_5_1_fully_nonlinear_local_quadratic` |
| Theorem 6.1 | Small-viscosity Nash–Moser convergence criterion | 1077–1121 | 1488–1541 | `theorem_6_1_nash_moser_criterion` |
| Theorem 7.4 | A posteriori PINN energy error bound on the torus | 2090–2112 | 2940–2983 | `theorem_7_4_pinn_aposteriori` |

[comparator.json](comparator.json) selects exactly these six statements. Each has one
intentional `sorry` in the Mathlib-only challenge. [Solution.lean](Solution.lean) imports
[MainTheorems.lean](NewtonViscousHJ/MainTheorems.lean), which proves all six and retains
17 supporting results from Sections 2–7. These include the modified-Hamiltonian case,
well-posedness of each Newton step, the policy coefficient identity, the smoothing and
linear estimates, and the PINN energy and residual lemmas.

## What the six results establish

The first four results explain when solving successive linear parabolic equations
recovers a nonlinear solution and how fast the error decreases. They assume a
classical solution $u$ on $\mathbb R^n\times[0,T]$ with $T>0$, initial trace
$g\in C_b^{2,\alpha}$ and $0<\alpha<1$. The solution and iterates belong to
$X_T=C_b^{2+\alpha,1+\alpha/2}$ and have the same trace $g$. Here $D$
denotes the spatial gradient. Time derivatives at the endpoints are one-sided.

### Newton's method and policy iteration

For Sections 3 and 4 the equation is $u_t+H(x,Du)-\Delta u=0$. Assume $H$ is
$C^3$ and that $H$, $D_pH$ and $D^2_{pp}H$ have uniform $C^1$ bounds on each
bounded momentum range, for all $x$. A Newton step replaces $H(x,Du^{k+1})$
by its affine approximation in momentum at $Du^k$. Convexity is unnecessary.

**Theorem 3.1.** If $\|D_pH\|\le M_1$ globally, every such Newton sequence
satisfies the geometric estimate

$$
\|u^k-u\|_\infty \le C(T,M_1)\,2^{-k}\|D(u^0-u)\|_\infty,\qquad k\ge 1.
$$

The initial error can be arbitrarily large. Both norms are over the whole slab.
The constant depends only on the time horizon and the global derivative bound.
The modified Hamiltonian in both manuscripts satisfies the explicit global bound.

**Theorem 3.2.** The local estimate needs only the common hypotheses.
Write $e_k=\|u^k-u\|_{X_T}$. There exist $C_{\ast}>0$ and $0<\delta_0\le 1$ with
$C_{\ast}\delta_0\le 1/2$, independent of the chosen sequence. If $e_0\le\delta_0$,
then for every $k\ge 0$

$$
e_{k+1}\le C_{\ast} e_k^2,\qquad e_k\le C_{\ast}^{-1}(C_{\ast} e_0)^{2^k}.
$$

**Corollary 4.2.** Suppose $H(x,p)=\min_{a\in A}(c(x,a)+p\cdot b(x,a))$
with $A$ a nonempty compact metric space and $c,b$ continuous and bounded.
Start from an initial policy and its evaluated value, which solves
$v_t+c(x,a)+Dv\cdot b(x,a)-\Delta v=0$ for $0<t<T$. The pair extends to a
full sequence by minimizing at the current gradient and evaluating the new
policy. Every such value sequence is a Newton sequence and agrees on the closed
slab with every Newton sequence from the same starting value. Thus the local
quadratic estimate holds, and the global estimate holds with $M_1$ bounding
either $D_pH$ or $b$. Boundedness of $b$ supplies such a constant.

### Fully nonlinear equations

**Theorem 5.1.** Consider $u_t+F(x,Du,D^2u)=0$ with $F$ of class $C^3$.
On bounded ranges of $(p,X)$ assume uniform $C^1$ bounds on $F$ and its first
and second derivatives in $(p,X)$. For $Y$ positive semidefinite assume

$$
-\Lambda\operatorname{tr}Y \le F(x,p,X+Y)-F(x,p,X)
\le -\lambda\operatorname{tr}Y,\qquad 0<\lambda\le\Lambda.
$$

Newton iteration now linearizes in both the gradient and the Hessian.
The two local bounds of Theorem 3.2 hold with constants for this equation,
including the same restrictions on the convergence radius.

### Small viscosity

**Theorem 6.1.** Write $f_\varepsilon[v]=v_t+H(x,Dv)-\varepsilon\Delta v$
and let $|v|_s$ be the largest supremum norm of the spatial derivatives through
order $s$ on the slab, including $v$ itself. For each $0\le\mu<1$ one can
choose $a,\chi\in(1,2)$ depending only on $\mu$. Fix $T>0$, an integer
$m\ge 1$, and a smooth compactly supported kernel of mass one with vanishing
moments of orders $1$ through $N_{\ast}\ge m+3$. Assume $H$ is $C^{m+6}$ with
uniform bounds through that order for bounded momenta. For each bound $\Lambda\ge 0$
there are constants $\Theta_{\ast}\ge 2$ and $C>0$ that work for every initial
guess $u^0\in C_b^{m+6}$ with trace $g$ and
$\max_{0\le j\le m+6}|\partial_t^j u^0|_{m+6-j}\le\Lambda$.
The Nash–Moser iteration converges whenever

$$
0<\varepsilon\le 1,\quad \theta_0\ge\Theta_{\ast},\quad
\theta_0^{-\mu}\le\varepsilon,\quad |f_\varepsilon[u^0]|_m\le\theta_0^{-a}.
$$

Under these conditions let $\theta_k=\theta_0^{\chi^k}$ and let $S_{\theta_k}$
denote spatial convolution at length scale $1/\theta_k$. The correction
$u^{k+1}-u^k$ solves the linearized equation at $g+S_{\theta_k}(u^k-g)$
with zero trace and forcing $-S_{\theta_k}f_\varepsilon[u^k]$. This determines
a unique sequence on the slab. It converges to a classical solution $u$ with
trace $g$ and $f_\varepsilon[u]=0$ for $0<t\le T$, with estimates

$$
|f_\varepsilon[u^k]|_m\le\theta_k^{-a},\qquad |u^k-u|_{m+1}\le C\theta_k^{1-a}.
$$

**Remark 4** in both manuscripts illustrates why uniformity matters. For
$0<\mu<1$ and $0<\varepsilon\le\Theta_{\ast}^{-\mu}$, set
$\theta_0=\varepsilon^{-1/\mu}$. If the guesses $u^{0,\varepsilon}$ share the
bound $\Lambda$ and satisfy $|f_\varepsilon[u^{0,\varepsilon}]|_m\le\varepsilon^{a/\mu}$,
the estimate at $k=0$ gives
$|u^{0,\varepsilon}-u^\varepsilon|_{m+1}\le C\varepsilon^{(a-1)/\mu}$.

### Certifying an inexact correction

**Theorem 7.4.** On the $2\pi$-periodic torus over $[0,T]$, $T\ge 0$, let
$u$ solve $f_1[u]=0$, let $\hat u$ have the same initial trace, and let $h$
be a correction with zero trace. All three are periodic with $C^2$ spatial
slices and continuous values, time derivatives, gradients and diagonal spatial
second derivatives on the slab. Assume $H,D_pH$ are continuous, $H$ is $C^2$
in momentum and $\|D_pH\|\le M_1$, $\|D^2_{pp}H\|\le M_2$ globally. Write
$\rho=h_t+D_pH(x,D\hat u)\cdot Dh-\Delta h+f_1[\hat u]$. Then

$$
\|\hat u+h-u\|_E\le \sqrt{2}\exp((1+M_1^2)T/2)
\left(\|\rho\|_{L^2}+\frac{M_2}{2}\big\||Dh|^2\big\|_{L^2}\right).
$$

Here $\|z\|_E^2=\sup_{0\le t\le T}\|z(t)\|_{L^2_x}^2+\|Dz\|_{L^2}^2$,
with unqualified $L^2$ norms taken over space and time. The right side
uses only the approximate solution, the correction and known bounds, so it
can certify a correction from a physics-informed neural network (PINN).

## Conventions and divergences

- `Challenge.lean` imports only `Mathlib` and defines `IsInitC2Alpha`, `IsParabolicC2Holder`, and
  the explicit paper norm `parabolicC2Norm` directly on raw functions.
  `NewtonViscousHJ/Bridge.lean` converts initial data to TauCeti's `CkHolderSpace`
  and proves that conversion to and from `ParabolicC2HolderSpace` preserves
  the values on the slab and the paper's norm.
- All 78 definitions, structures and abbreviations in the standalone challenge are
  used by the six statements. They appear verbatim at the beginning of
  `NewtonViscousHJ/Spec/Definitions.lean`. Its final section keeps 11 additional
  declarations for the solution, including the cutoff and heat kernel definitions.
- `ValueFn`, `Hamiltonian` and `FNOperator` abbreviate the underlying function types.
  `HasInitialTrace g u` means $u(x,0)=g(x)$ for every $x$. Function sums, differences
  and negatives are pointwise. The local name `e` denotes the error in the parabolic
  norm. In Theorem 6.1, `steps` specifies the correction rule used for both existence
  and uniqueness.
- Theorem 5.1 obtains the radius bounds by reducing the original radius to
  $\min(\delta,1,1/(2C_{\ast}))$.
- In Corollary 4.2, after each minimizing update the Newton residual extends
  continuously to both endpoints even though policy evaluation is imposed
  only in the open cylinder.
- In Theorem 6.1 the iterates, their residuals and the limit have bounded,
  jointly continuous spatial derivatives through orders $m+4$, $m+3$ and
  $m+1$, respectively. Every iterate has a right time derivative at zero.
  As in (6.4), `SmoothingKernel` requires no symmetry or fixed support radius.
  In Lemma 6.3, compactness supplies a radius $R\ge 1$ for the given kernel.
  The Taylor increments have length at most $R/\theta$, so the constant absorbs
  $R^{r+\sigma}$ while the rate $\theta^{s-r-\sigma}$ stays unchanged.
- Both versions of Theorem 7.4 use $C(T,M_1)$. The explicit constant above
  comes from the short manuscript's proof of Lemma 7.1.
  The predicate `SmoothPeriodic` requires regularity and spatial periodicity only
  on $[0,T]$. Both residuals use the time derivative within that interval.
  The proof extends each function by reflection in time and shows that the
  extension preserves the residuals, energy norm and certificate on $[0,T]$.
- Section 8 (numerical experiments) is out of scope.

## Deformalization

On 22 December 2026 the challenge was checked against the paper, declaration
by declaration, and on 28 December 2026 the check was brought up to date with
the manuscript submitted for publication: [Challenge.lean](Challenge.lean) at
commit `5c52a33` (SHA-256 `cd9de37a…`, unchanged since) against the short
manuscript `main_short.tex` (SHA-256 `09cbd47b…`). Among the six statements,
only the wording of Theorem 6.1 changed between the two dates, and its content
did not. The check covers all 84 declarations, six of them theorems, with 40
passages of the paper. Three models worked separately (Gemini 4 through
Antigravity, Claude Opus 5.5 through Claude Code, and GPT-6, in its version
6.3, through Codex). Each searched the challenge for Lean pitfalls, read
every declaration without seeing the paper, and compared the readings with
the Lean and the Lean with the paper.

- The pitfall search raised 10 claims. All describe known behaviour that
  leaves the six results unaffected, such as the case $T=0$ in Theorem 7.4.
- All 252 comparisons of the readings with the Lean agree.
- The comparison with the paper raised 166 claims and none is open: 121
  describe known differences, and 45 led to corrections of the reading
  document. The challenge was not changed.
- Two models conclude that the challenge is faithful to the paper. The third
  concludes that it is faithful with differences: Theorems 3.1, 3.2 and 5.1
  take the classical solution and the Newton sequence as given, and the
  cutoff of the Hamiltonian and the well-posedness of the Newton steps are
  outside the six statements.

The resulting document quotes the manuscript, so it is kept outside this
repository.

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
| `NewtonViscousHJ/Proofs/` | Paper proof modules: 28 modules, 28,138 lines |
| `NewtonViscousHJ/PaperLib/` | Vendored transitive `PaperLib` cone: 22 modules, 14,120 lines |
| `comparator.json` | Six comparisons and permitted standard Lean axioms |
| `formalization.yaml` | Registry metadata (`v0.4`) |
| `reference/source-manifest.json` | Provenance, line counts, and SHA-256 hashes |
| `verification/` | Local build, axiom, and comparator logs (gitignored) |

## Provenance

The [Lean code](LICENSE) is licensed under Apache-2.0. The current public preprint,
[arXiv:2611.15678v2](https://arxiv.org/abs/2611.15678v2), carries the
[CC BY 4.0 license](https://creativecommons.org/licenses/by/4.0/). The first
version, v1, was posted under CC BY-NC-ND 4.0.
The proof development used a 2,652-line snapshot of `main_short.tex`.
In the [source manifest](reference/source-manifest.json),
`manuscript` records this original snapshot and `challenge_manuscripts` records the two
versions used for the table above. Line references within the Lean definitions and
supporting proofs use the original snapshot. Shared equation labels identify formulas
whose numbers differ between manuscripts. The repository excludes the raw TeX files.

The 28 modules under `NewtonViscousHJ/Proofs/` come from
`newton-viscous-hj-short`, the authors' formalization of the short manuscript.
Gemini 4 agents generated it for the authors with the pipeline, the templates
and the PaperLib library of Google DeepMind's
[`formal-papers`](https://github.com/google-deepmind/formal-papers) project.
The file headers follow that project's template. The package is not part of
the formal-papers repositories. It shares proof code with the earlier
`arxiv-2611.15678` formalization of the first preprint. The repository builds
without either external package. In addition to rewriting imports, we
generalized the kernel assumptions and estimates in `SmoothingKernel.lean`
and `SpatialSmoothing.lean`, exposed iterate and residual regularity in
`NashMoserConvergence.lean`, and corrected references in six other modules.
We also revised the four Nash–Moser proof modules to make the constants in
Theorem 6.1 uniform over bounded families of initial guesses.
The 22 modules under `NewtonViscousHJ/PaperLib/` are copied from Google DeepMind's
[`formal-papers`](https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886/PaperLib),
released under Apache-2.0, with import-only rewrites. Each file starts with a
notice giving its origin and this change. The source manifest records the
original paths and SHA-256 hashes. The direct Lake dependencies are the public Mathlib and
TauCeti packages pinned for Lean 4.36.0.

Diogo A. Gomes supplied the short manuscript and supervised the choice of
results and preparation of the submission. Gemini 4 and GPT-6 agents worked
on the formalization, proof adaptations, and checks against the manuscripts.
Claude agents, through Claude Code, took part in the check of the challenge
against the short manuscript described under Deformalization, settled its
claims, corrected the provenance and license statements, and updated this
documentation. [formalization.yaml](formalization.yaml) details their roles. The recorded
review was performed by agents.

## Building and verification

On 22 December 2026, `lake build` passed with Lean 4.36.0. All 57 Lean sources
use the module system. All 23 proofs in `MainTheorems.lean` depend only on
`propext`, `Classical.choice` and `Quot.sound`. Separate local Lean checks
recovered all 23 previous statements, including the fixed-guess criterion,
and derived the estimate in Remark 4 from Theorem 6.1.

Comparator checked the six targets and Lean's default kernel accepted the
solution. The local macOS run used `--inadvisably-no-sandbox`. It was repeated
on 28 December 2026, with the Lean sources unchanged and the same result. Palomar's
sandboxed verification and independent kernel check remain outstanding.

To build the project, run

```bash
lake exe cache get
lake build
```

To check the axioms of exactly the six configured targets, run

```bash
python3 -c '
import json
print("module\nimport Solution")
for name in json.load(open("comparator.json"))["theorem_names"]:
    print("#print axioms", name)
' | lake env lean --stdin
```

On Linux with `bwrap`, run the sandboxed comparator with

```bash
lake comparator --config comparator.json
```
