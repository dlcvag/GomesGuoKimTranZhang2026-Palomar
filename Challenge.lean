/-
Copyright (c) 2026 Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang
-/
import Mathlib

/-!
# Challenge: Newton's Method and Policy Iterations for Viscous Hamilton--Jacobi Equations

Independent pure-Mathlib specification of all 23 main results across Sections 2--7 of
`main_short.tex` (Gomes, Guo, Kim, Tran, and Zhang, 2026). The definitions above the
theorems are byte-identical to `NewtonViscousHJ/Spec/Definitions.lean`. The 23 `sorry`
declarations below are the intentional challenge statement placeholders; every one is
proved without `sorry` in `Solution.lean` (`NewtonViscousHJ/MainTheorems.lean`).
-/

noncomputable section

namespace NewtonViscousHJ

open Filter Finset MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff InnerProductSpace NNReal Real

/-! ## Base Spaces, Derivatives, and Parabolic Hölder Norms (Section 2.1) -/

/-- Euclidean space `ℝⁿ` with the standard `ℓ²` inner product norm. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Coordinate partial derivative `∂_i f(x)`. -/
def partialDeriv {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin n) (f : Euc n → F) (x : Euc n) : F :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Spatial gradient `D_x u(x, t) ∈ ℝⁿ`. -/
def spatialGradVec {n : ℕ} (u : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) : Euc n :=
  WithLp.toLp 2 fun i : Fin n ↦ partialDeriv i (fun y ↦ u y t) x

/-- Spatial Laplacian `Δ_x f(x) = ∑_i ∂_i ∂_i f(x)`. -/
def spatialLaplAt {n : ℕ} (f : Euc n → ℝ) (x : Euc n) : ℝ :=
  ∑ i : Fin n, partialDeriv i (partialDeriv i f) x

/-- Spatial second Fréchet derivative `D²_x u(x, t)`. -/
def spatialHessBilin {n : ℕ} (u : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) :
    Euc n →L[ℝ] Euc n →L[ℝ] ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z t) y) x

/-- Frobenius flattening of a bilinear form on `ℝⁿ`. -/
def bilinToFrob (n : ℕ) (A : Euc n →L[ℝ] Euc n →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin n × Fin n) :=
  WithLp.toLp 2 fun ij ↦ A (EuclideanSpace.single ij.1 1) (EuclideanSpace.single ij.2 1)

/-- Time derivative `∂_t u(x, t)` within `[0, T]`. -/
def timeDeriv (T : ℝ) {n : ℕ} (u : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) : ℝ :=
  derivWithin (u x) (Icc 0 T) t

/-- Ordinary time derivative `∂_t u(x, t)` (used on the torus in Section 7). -/
def timeDerivAt {n : ℕ} (u : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t

/-- Momentum gradient `D_p H(x, p) ∈ ℝⁿ`. -/
def gradP {n : ℕ} (H : Euc n → Euc n → ℝ) (x p : Euc n) : Euc n :=
  WithLp.toLp 2 fun i : Fin n ↦ partialDeriv i (H x) p

/-- Spatial gradient `D_x H(x, p) ∈ ℝⁿ`. -/
def gradX {n : ℕ} (H : Euc n → Euc n → ℝ) (x p : Euc n) : Euc n :=
  WithLp.toLp 2 fun i : Fin n ↦ partialDeriv i (fun y ↦ H y p) x

/-- Momentum Hessian `D²_{pp} H(x, p)` as a continuous bilinear form on `ℝⁿ`. -/
def hessPP {n : ℕ} (H : Euc n → Euc n → ℝ) (x p : Euc n) :
    Euc n →L[ℝ] Euc n →L[ℝ] ℝ :=
  fderiv ℝ (fun q ↦ fderiv ℝ (H x) q) p

/-- Supremum norm `|v|_0` on `ℝⁿ × [0, T]`. -/
def slabSupNorm (n : ℕ) (T : ℝ) {G : Type*} [NormedAddCommGroup G]
    (v : Euc n → ℝ → G) : ℝ :=
  sSup (insert 0 { q : ℝ | ∃ x : Euc n, ∃ t ∈ Icc (0 : ℝ) T, q = ‖v x t‖ })

/-- Spatial unit-step Hölder seminorm `[v]_σ` on `ℝⁿ × [0, T]`. -/
def unitSpaceSemiNorm (n : ℕ) (T : ℝ) (σ : ℝ≥0) {G : Type*} [NormedAddCommGroup G]
    (v : Euc n → ℝ → G) : ℝ :=
  sSup (insert 0 { q : ℝ | ∃ (x y : Euc n), ∃ t ∈ Icc (0 : ℝ) T,
    x ≠ y ∧ ‖x - y‖ ≤ 1 ∧ q = ‖v x t - v y t‖ / ‖x - y‖ ^ (σ : ℝ) })

/-- Temporal unit-step Hölder seminorm `[v]_{t;γ}` on `ℝⁿ × [0, T]`. -/
def unitTimeSemiNorm (n : ℕ) (T : ℝ) (γ : ℝ≥0) {G : Type*} [NormedAddCommGroup G]
    (v : Euc n → ℝ → G) : ℝ :=
  sSup (insert 0 { q : ℝ | ∃ (x : Euc n), ∃ t ∈ Icc (0 : ℝ) T, ∃ τ ∈ Icc (0 : ℝ) T,
    t ≠ τ ∧ |t - τ| ≤ 1 ∧ q = ‖v x t - v x τ‖ / |t - τ| ^ (γ : ℝ) })

/-- Parabolic norm `|v|_{α, α/2} = |v|_0 + [v]_α + [v]_{t;α/2}`. -/
def paperParabolicNorm (n : ℕ) (T : ℝ) (α : ℝ≥0) {G : Type*} [NormedAddCommGroup G]
    (v : Euc n → ℝ → G) : ℝ :=
  slabSupNorm n T v + unitSpaceSemiNorm n T α v + unitTimeSemiNorm n T (α / 2) v

/-- Spatial supremum norm `|u|_0` of a scalar function on `ℝⁿ × [0, T]`. -/
def spatialSupNorm (n : ℕ) (T : ℝ) (u : Euc n → ℝ → ℝ) : ℝ :=
  slabSupNorm n T u

/-- Gradient supremum norm `|Du|_0` on `ℝⁿ × [0, T]`. -/
def gradSupNorm (n : ℕ) (T : ℝ) (u : Euc n → ℝ → ℝ) : ℝ :=
  slabSupNorm n T (spatialGradVec u)

/-- Standard parabolic `C_b^{2+α, 1+α/2}` norm from Section 2.1 of `main_short.tex`. -/
def parabolicC2Norm (n : ℕ) (T : ℝ) (α : ℝ≥0) (u : Euc n → ℝ → ℝ) : ℝ :=
  spatialSupNorm n T u + gradSupNorm n T u +
    paperParabolicNorm n T α (fun x t ↦ bilinToFrob n (spatialHessBilin u x t)) +
    paperParabolicNorm n T α (timeDeriv T u) +
    unitTimeSemiNorm n T ((1 + α) / 2) (spatialGradVec u)

/-- Bounded `C_b^{2,α}(ℝⁿ)` initial data predicate (`main_short.tex:386`). -/
structure IsInitC2Alpha (n : ℕ) (α : ℝ≥0) (g : Euc n → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 g
  bdd : ∀ i ≤ 2, ∃ C, ∀ x : Euc n, ‖iteratedFDeriv ℝ i g x‖ ≤ C
  holder : ∃ H : ℝ≥0, ∀ x y : Euc n,
    ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y‖ ≤ (H : ℝ) * ‖x - y‖ ^ (α : ℝ)

/-- Bounded parabolic Hölder space `X_T = C_b^{2+α, 1+α/2}(ℝⁿ × [0, T])`. -/
structure IsParabolicC2Holder (n : ℕ) (T : ℝ) (α : ℝ≥0) (u : Euc n → ℝ → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry u) (univ ×ˢ Icc 0 T)
  bdd_val : ∃ C, ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T, |u x t| ≤ C
  cont_grad : ContinuousOn (fun p : Euc n × ℝ ↦ fderiv ℝ (fun y ↦ u y p.2) p.1)
    (univ ×ˢ Icc 0 T)
  bdd_grad : ∃ C, ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T, ‖fderiv ℝ (fun y ↦ u y t) x‖ ≤ C
  cont_hess : ContinuousOn (Function.uncurry (spatialHessBilin u)) (univ ×ˢ Icc 0 T)
  bdd_hess : ∃ C, ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T, ‖spatialHessBilin u x t‖ ≤ C
  holder_hess : ∃ H : ℝ≥0, ∀ x y : Euc n, ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T,
    ‖spatialHessBilin u x t - spatialHessBilin u y s‖ ≤ (H : ℝ) * (‖x - y‖ + √|t - s|) ^ (α : ℝ)
  cont_time : ContinuousOn (Function.uncurry (timeDeriv T u)) (univ ×ˢ Icc 0 T)
  bdd_time : ∃ C, ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T, |timeDeriv T u x t| ≤ C
  holder_time : ∃ H : ℝ≥0, ∀ x y : Euc n, ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T,
    |timeDeriv T u x t - timeDeriv T u y s| ≤ (H : ℝ) * (‖x - y‖ + √|t - s|) ^ (α : ℝ)
  hasSpatialFDeriv : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Euc n,
    DifferentiableAt ℝ (fun y ↦ u y t) x
  hasSpatialHess : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Euc n,
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z t) y) x
  hasTimeDeriv : ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T,
    HasDerivWithinAt (u x) (timeDeriv T u x t) (Icc 0 T) t

/-! ## Section 2: Assumptions and the Newton Iteration -/

/-- Assumption 1 (`\ref{A1}` in `main_short.tex:426-440`). -/
structure AssumpA1 {n : ℕ} (H : Euc n → Euc n → ℝ) : Prop where
  smooth : ContDiff ℝ 2 (Function.uncurry H)
  bounded_buc : ∀ R : ℝ, 0 < R →
    (∃ M ≥ 0, ∀ x p : Euc n, ‖p‖ < R → |H x p| ≤ M ∧ ‖gradP H x p‖ ≤ M) ∧
    UniformContinuousOn (Function.uncurry H) (univ ×ˢ ball (0 : Euc n) R) ∧
    UniformContinuousOn (Function.uncurry (gradP H)) (univ ×ˢ ball (0 : Euc n) R)
  coercive : 0 < n → ∀ M : ℝ, ∃ R > 0, ∀ x p : Euc n,
    R ≤ ‖p‖ → M ≤ (H x p) ^ 2 / (2 * (n : ℝ)) + ⟪gradX H x p, p⟫_ℝ

/-- Assumption 2 (`\ref{A2}` in `main_short.tex:454-466`). -/
structure AssumpA2 {n : ℕ} (H : Euc n → Euc n → ℝ) : Prop where
  smooth : ContDiff ℝ 3 (Function.uncurry H)
  local_C1_bound : ∀ R : ℝ, 0 < R → ∃ C ≥ 0, ∀ x p : Euc n, ‖p‖ < R →
    |H x p| ≤ C ∧
    ‖fderiv ℝ (Function.uncurry H) (x, p)‖ ≤ C ∧
    ‖gradP H x p‖ ≤ C ∧
    ‖fderiv ℝ (Function.uncurry (gradP H)) (x, p)‖ ≤ C ∧
    ‖hessPP H x p‖ ≤ C ∧
    ‖fderiv ℝ (Function.uncurry (hessPP H)) (x, p)‖ ≤ C

/-- Modified Hamiltonian satisfying `AssumpA2` and global `C¹` bounds on `D_p H`, `D²_{pp} H`. -/
structure ModifiedHam {n : ℕ} (H : Euc n → Euc n → ℝ) : Prop where
  toAssumpA2 : AssumpA2 H
  gradP_C1_bound : ∃ M₁ ≥ 0, ∀ x p : Euc n,
    ‖gradP H x p‖ ≤ M₁ ∧ ‖fderiv ℝ (Function.uncurry (gradP H)) (x, p)‖ ≤ M₁
  hessPP_C1_bound : ∃ M₂ ≥ 0, ∀ x p : Euc n,
    ‖hessPP H x p‖ ≤ M₂ ∧ ‖fderiv ℝ (Function.uncurry (hessPP H)) (x, p)‖ ≤ M₂

/-- Classical `X_T` solution of `u_t + H(x, Du) - Δu = 0`, `u(·, 0) = g`. -/
structure IsClassicalHJBSol (n : ℕ) (T : ℝ) (α : ℝ≥0)
    (H : Euc n → Euc n → ℝ) (g : Euc n → ℝ) (u : Euc n → ℝ → ℝ) : Prop where
  mem_XT : IsParabolicC2Holder n T α u
  init : ∀ x : Euc n, u x 0 = g x
  pde : ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T,
    timeDeriv T u x t + H x (spatialGradVec u x t) - spatialLaplAt (fun y ↦ u y t) x = 0

/-- Admissible initial guess `u₀ ∈ X_T` with `u₀(·, 0) = g`. -/
def IsAdmissibleInit (n : ℕ) (T : ℝ) (α : ℝ≥0) (g : Euc n → ℝ) (u₀ : Euc n → ℝ → ℝ) : Prop :=
  IsParabolicC2Holder n T α u₀ ∧ ∀ x : Euc n, u₀ x 0 = g x

/-- One step `v = T(u)` of Newton's method (Definition 1, Eq. (2.5)). -/
def IsNewtonStep (n : ℕ) (T : ℝ) (α : ℝ≥0)
    (H : Euc n → Euc n → ℝ) (g : Euc n → ℝ) (u v : Euc n → ℝ → ℝ) : Prop :=
  IsParabolicC2Holder n T α v ∧
    (∀ x : Euc n, v x 0 = g x) ∧
    (∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T,
      timeDeriv T v x t + ⟪gradP H x (spatialGradVec u x t), spatialGradVec v x t⟫_ℝ -
        spatialLaplAt (fun y ↦ v y t) x +
        (H x (spatialGradVec u x t) -
          ⟪gradP H x (spatialGradVec u x t), spatialGradVec u x t⟫_ℝ) = 0)

/-- A Newton iteration sequence `{u^k}_{k ≥ 0}` starting from `u^0`. -/
def IsNewtonSeq (n : ℕ) (T : ℝ) (α : ℝ≥0)
    (H : Euc n → Euc n → ℝ) (g : Euc n → ℝ) (u : ℕ → Euc n → ℝ → ℝ) : Prop :=
  IsParabolicC2Holder n T α (u 0) ∧
    ∀ k : ℕ, IsNewtonStep n T α H g (u k) (u (k + 1))

/-! ## Section 4: Classical Policy Iteration -/

/-- Control representation Eq. (4.1): `H(x, p) = min_{a ∈ A} (c(x, a) + p · b(x, a))`. -/
structure ControlRep {n : ℕ} (A : Type*) [MetricSpace A] [CompactSpace A] [Nonempty A]
    (H : Euc n → Euc n → ℝ) (c : Euc n → A → ℝ) (b : Euc n → A → Euc n) : Prop where
  c_cont : Continuous (Function.uncurry c)
  b_cont : Continuous (Function.uncurry b)
  c_bdd : ∃ M_c ≥ 0, ∀ x a, |c x a| ≤ M_c
  b_bdd : ∃ M_b ≥ 0, ∀ x a, ‖b x a‖ ≤ M_b
  inf_eq : ∀ x p : Euc n,
    (∀ a : A, H x p ≤ c x a + ⟪p, b x a⟫_ℝ) ∧
    (∃ a_min : A, H x p = c x a_min + ⟪p, b x a_min⟫_ℝ)

/-- Minimizing policy selector condition Eq. (4.2). -/
def IsMinimizingSelector {n : ℕ} (T : ℝ) {A : Type*}
    (c : Euc n → A → ℝ) (b : Euc n → A → Euc n)
    (u : Euc n → ℝ → ℝ) (a : Euc n → ℝ → A) : Prop :=
  ∀ (x : Euc n), ∀ t ∈ Icc (0 : ℝ) T, ∀ a' : A,
    c x (a x t) + ⟪spatialGradVec u x t, b x (a x t)⟫_ℝ ≤
      c x a' + ⟪spatialGradVec u x t, b x a'⟫_ℝ

/-- Policy evaluation PDE step: `v ∈ X_T` solves `v_t + c(x, a) + Dv · b(x, a) - Δv = 0`. -/
def IsPolicyEvalSol (n : ℕ) (T : ℝ) (α : ℝ≥0) {A : Type*}
    (c : Euc n → A → ℝ) (b : Euc n → A → Euc n)
    (g : Euc n → ℝ) (a : Euc n → ℝ → A) (v : Euc n → ℝ → ℝ) : Prop :=
  IsParabolicC2Holder n T α v ∧
    (∀ x : Euc n, v x 0 = g x) ∧
    (∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T,
      timeDeriv T v x t + c x (a x t) +
        ⟪spatialGradVec v x t, b x (a x t)⟫_ℝ - spatialLaplAt (fun y ↦ v y t) x = 0)

/-- Classical Policy Iteration sequence (Definition 2). -/
def IsPolicyIterationSeq (n : ℕ) (T : ℝ) (α : ℝ≥0) {A : Type*}
    (c : Euc n → A → ℝ) (b : Euc n → A → Euc n)
    (g : Euc n → ℝ) (a : ℕ → Euc n → ℝ → A) (u : ℕ → Euc n → ℝ → ℝ) : Prop :=
  (∀ k : ℕ, IsPolicyEvalSol n T α c b g (a k) (u k)) ∧
  (∀ k : ℕ, IsMinimizingSelector T c b (u k) (a (k + 1)))

/-! ## Section 5: Fully Nonlinear Parabolic Equations -/

/-- Real symmetric `n × n` matrices with Frobenius inner product and norm. -/
def symMatSubmodule (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n)) where
  carrier := {A | ∀ i j, A (i, j) = A (j, i)}
  zero_mem' _ _ := rfl
  add_mem' ha hb i j := by simp only [PiLp.add_apply]; rw [ha i j, hb i j]
  smul_mem' c _ ha i j := by simp only [PiLp.smul_apply, smul_eq_mul]; rw [ha i j]

/-- Carrier type of real symmetric `n × n` matrices. -/
abbrev SymMat (n : ℕ) := ↥(symMatSubmodule n)

/-- Entry `(i, j)` of a symmetric matrix. -/
def SymMat.entry {n : ℕ} (A : SymMat n) (i j : Fin n) : ℝ := A.1 (i, j)

/-- Trace of a symmetric matrix. -/
def SymMat.tr {n : ℕ} (A : SymMat n) : ℝ := ∑ i : Fin n, SymMat.entry A i i

/-- Frobenius inner product `A : B = ∑_{i,j} A_{ij} B_{ij}`. -/
def SymMat.frobInner {n : ℕ} (A B : SymMat n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, SymMat.entry A i j * SymMat.entry B i j

/-- Positive semidefiniteness of a symmetric matrix. -/
def SymMat.isPosSemidef {n : ℕ} (A : SymMat n) : Prop :=
  ∀ ξ : Euc n, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, SymMat.entry A i j * ξ i * ξ j

/-- Spatial Hessian `D²u(x, t)` as a symmetric matrix. -/
def hessSymMat {n : ℕ} (u : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) : SymMat n :=
  ⟨WithLp.toLp 2 fun ij ↦
      (spatialHessBilin u x t (EuclideanSpace.single ij.1 1) (EuclideanSpace.single ij.2 1) +
        spatialHessBilin u x t (EuclideanSpace.single ij.2 1) (EuclideanSpace.single ij.1 1)) / 2,
    fun i j ↦ by simp [add_comm]⟩

/-- Uncurried version of `F(x, p, X)`. -/
def fnFlat {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ)
    (q : Euc n × Euc n × SymMat n) : ℝ := F q.1 q.2.1 q.2.2

/-- Momentum gradient `D_p F(x, p, X)`. -/
def gradPF {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ)
    (x p : Euc n) (X : SymMat n) : Euc n :=
  WithLp.toLp 2 fun i : Fin n ↦ partialDeriv i (fun q ↦ F x q X) p

/-- Matrix gradient `D_X F(x, p, X)` via Frobenius inner product. -/
def gradXF {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ)
    (x p : Euc n) (X : SymMat n) : SymMat n :=
  (InnerProductSpace.toDual ℝ (SymMat n)).symm (fderiv ℝ (fun Z ↦ F x p Z) X)

/-- Joint jet Hessian `D²_{(p,X)} F(x, p, X)`. -/
def hessJetF {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ)
    (x p : Euc n) (X : SymMat n) :
    (Euc n × SymMat n) →L[ℝ] (Euc n × SymMat n) →L[ℝ] ℝ :=
  fderiv ℝ (fun z : Euc n × SymMat n ↦ fderiv ℝ (fun w : Euc n × SymMat n ↦ F x w.1 w.2) z)
    (p, X)

/-- Assumption 3 (`\ref{ass:fully-nonlinear}` in `main_short.tex:854-878`). -/
structure AssumpFN {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ) (lam Lam : ℝ) : Prop where
  lam_pos : 0 < lam
  lam_le_Lam : lam ≤ Lam
  smooth : ContDiff ℝ 3 (fnFlat F)
  local_C1_bound : ∀ R : ℝ, 0 < R → ∃ C ≥ 0, ∀ (x p : Euc n) (X : SymMat n),
    ‖p‖ < R → ‖X‖ < R →
      |F x p X| ≤ C ∧
      ‖fderiv ℝ (fnFlat F) (x, p, X)‖ ≤ C ∧
      ‖gradPF F x p X‖ ≤ C ∧
      ‖fderiv ℝ (fun q : Euc n × Euc n × SymMat n ↦ gradPF F q.1 q.2.1 q.2.2) (x, p, X)‖ ≤ C ∧
      ‖gradXF F x p X‖ ≤ C ∧
      ‖fderiv ℝ (fun q : Euc n × Euc n × SymMat n ↦ gradXF F q.1 q.2.1 q.2.2) (x, p, X)‖ ≤ C ∧
      ‖hessJetF F x p X‖ ≤ C ∧
      ‖fderiv ℝ (fun q : Euc n × Euc n × SymMat n ↦ hessJetF F q.1 q.2.1 q.2.2)
        (x, p, X)‖ ≤ C
  unifParabolic : ∀ (x p : Euc n) (X Y : SymMat n), SymMat.isPosSemidef Y →
    -Lam * SymMat.tr Y ≤ F x p (X + Y) - F x p X ∧
      F x p (X + Y) - F x p X ≤ -lam * SymMat.tr Y

/-- Classical `X_T` solution of `u_t + F(x, Du, D²u) = 0`, `u(·, 0) = g`. -/
structure IsClassicalFNSol (n : ℕ) (T : ℝ) (α : ℝ≥0)
    (F : Euc n → Euc n → SymMat n → ℝ) (g : Euc n → ℝ) (u : Euc n → ℝ → ℝ) : Prop where
  mem_XT : IsParabolicC2Holder n T α u
  init : ∀ x : Euc n, u x 0 = g x
  pde : ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T,
    timeDeriv T u x t + F x (spatialGradVec u x t) (hessSymMat u x t) = 0

/-- One fully nonlinear Newton step Eq. (5.5). -/
def IsFNNewtonStep (n : ℕ) (T : ℝ) (α : ℝ≥0)
    (F : Euc n → Euc n → SymMat n → ℝ) (g : Euc n → ℝ) (u v : Euc n → ℝ → ℝ) : Prop :=
  IsParabolicC2Holder n T α v ∧
    (∀ x : Euc n, v x 0 = g x) ∧
    (∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T,
      let p := spatialGradVec u x t
      let X := hessSymMat u x t
      timeDeriv T v x t + ⟪gradPF F x p X, spatialGradVec v x t⟫_ℝ +
        SymMat.frobInner (gradXF F x p X) (hessSymMat v x t) +
        (F x p X - ⟪gradPF F x p X, p⟫_ℝ - SymMat.frobInner (gradXF F x p X) X) = 0)

/-- A fully nonlinear Newton iteration sequence `{u^k}_{k ≥ 0}`. -/
def IsFNNewtonSeq (n : ℕ) (T : ℝ) (α : ℝ≥0)
    (F : Euc n → Euc n → SymMat n → ℝ) (g : Euc n → ℝ) (u : ℕ → Euc n → ℝ → ℝ) : Prop :=
  IsParabolicC2Holder n T α (u 0) ∧
    ∀ k : ℕ, IsFNNewtonStep n T α F g (u k) (u (k + 1))

/-! ## Section 6: Spatial Hölder Spaces, Smoothing, and Small-Viscosity Nash--Moser -/

/-- Multi-index `α ∈ ℕⁿ`. -/
abbrev MultiIndex (n : ℕ) : Type := Fin n → ℕ

/-- Total degree `|α| = ∑_i α_i`. -/
def MultiIndex.degree {n : ℕ} (α : MultiIndex n) : ℕ := ∑ i : Fin n, α i

/-- Monomial `x^α = ∏_i x_i^{α_i}`. -/
def MultiIndex.monomial {n : ℕ} (x : Fin n → ℝ) (α : MultiIndex n) : ℝ :=
  ∏ i : Fin n, (x i) ^ (α i)

/-- Finite set of multi-indices of degree `≤ s`. -/
def MultiIndex.degreeLeFinset (n s : ℕ) : Finset (MultiIndex n) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (s + 1)).filter
    fun α : MultiIndex n ↦ α.degree ≤ s

/-- Iterated multi-index coordinate partial derivative `∂^α f`. -/
def partialDerivAlpha {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex n) (f : Euc n → F) : Euc n → F :=
  (List.finRange n).foldr (fun i g ↦ (partialDeriv i)^[α i] g) f

/-- Spatial partial derivative `D_x^α w(x, t)`. -/
def spatialPartial {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex n) (w : Euc n → ℝ → F) (x : Euc n) (t : ℝ) : F :=
  partialDerivAlpha α (fun y ↦ w y t) x

/-- Mixed `(x, p)` partial derivative `D_x^α D_p^β F(x, p)`. -/
def jointPartial {n m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Euc n → Euc m → E) (α : MultiIndex n) (β : MultiIndex m) (x : Euc n) (p : Euc m) : E :=
  partialDerivAlpha α (fun y ↦ partialDerivAlpha β (fun q ↦ F y q) p) x

/-- Bounded spatial derivatives through order `s` on `ℝⁿ × [0, T]`. -/
def HasBoundedSpatialDerivs (n : ℕ) (T : ℝ) (s : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ (s : ℕ) (fun x ↦ w x t)) ∧
    ∃ M, ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T,
      ‖spatialPartial α w x t‖ ≤ M

/-- Bounded *jointly continuous* spatial derivatives through order `k` on `ℝⁿ × [0, T]`. -/
def HasContBoundedSpatialDerivs (n : ℕ) (T : ℝ) (k : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) : Prop :=
  HasBoundedSpatialDerivs n T k w ∧
    ∀ β ∈ MultiIndex.degreeLeFinset n k,
      ContinuousOn (Function.uncurry (spatialPartial β w)) (univ ×ˢ Icc 0 T)

/-- Spatial norm `|w|_s`. -/
def spatialNorm (n : ℕ) (T : ℝ) (s : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) : ℝ :=
  sSup (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s, ∃ x : Euc n,
    ∃ t ∈ Icc (0 : ℝ) T, r = ‖spatialPartial α w x t‖})

/-- Spatial Hölder norm `|w|_{s, σ}`. -/
def spatialHolderNorm (n : ℕ) (T : ℝ) (s : ℕ) (σ : ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) : ℝ :=
  if σ = 0 then spatialNorm n T s w
  else spatialNorm n T s w +
    sSup (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s,
      ∃ x y : Euc n, ∃ t ∈ Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
        r = ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ})

/-- Finiteness of the spatial Hölder norm `|w|_{s, σ}`. -/
def HasFiniteSpatialHolder (n : ℕ) (T : ℝ) (s : ℕ) (σ : ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) : Prop :=
  HasBoundedSpatialDerivs n T s w ∧
    (σ ≠ 0 → ∃ H, ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x y : Euc n, ∀ t ∈ Icc (0 : ℝ) T,
      x ≠ y → ‖x - y‖ ≤ 1 →
        ‖spatialPartial α w x t - spatialPartial α w y t‖ ≤ H * ‖x - y‖ ^ σ)

/-- Smooth compactly supported unit-mass even smoothing kernel with vanishing moments up to `r`. -/
structure SmoothingKernel (n r : ℕ) where
  fn : Euc n → ℝ
  smooth : ∀ k : ℕ, ContDiff ℝ (k : ℕ) fn
  support_subset : Function.support fn ⊆ closedBall 0 1
  integral_eq_one : ∫ y : Euc n, fn y = 1
  even_symm : ∀ y : Euc n, fn (-y) = fn y
  vanishing_moments : ∀ α : MultiIndex n, 1 ≤ α.degree → α.degree ≤ r →
    ∫ y : Euc n, MultiIndex.monomial y.ofLp α * fn y = 0

/-- Convolution smoothing operator `(S_θ w)(x, t) = ∫ ρ(y) w(x - θ⁻¹ y, t) dy`. -/
def smoothOp {n r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : SmoothingKernel n r) (θ : ℝ) (w : Euc n → ℝ → F) (x : Euc n) (t : ℝ) : F :=
  ∫ y : Euc n, K.fn y • w (x - θ⁻¹ • y) t

/-- Trace-preserving smoothed iterate `ũ = g + S_θ (u - g)`. -/
def smoothedIterate {n Nstar : ℕ} (K : SmoothingKernel n Nstar) (θ : ℝ)
    (g : Euc n → ℝ) (u : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) : ℝ :=
  g x + smoothOp K θ (fun y s ↦ u y s - g y) x t

/-- Bounded classical parabolic solution on `ℝⁿ × [0, T]`. -/
structure IsClassicalParabolicSol (n : ℕ) (T : ℝ) (h : Euc n → ℝ → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry h) (univ ×ˢ Icc 0 T)
  spatial_bd : HasBoundedSpatialDerivs n T 2 h
  diff_time : ∀ x : Euc n, ∀ t ∈ Ioc (0 : ℝ) T,
    HasDerivWithinAt (h x) (timeDeriv T h x t) (Icc 0 T) t

/-- Classical solution of `h_t + b · Dh - ε Δh = f`, `h(·, 0) = 0`. -/
structure SolvesViscousLin (n : ℕ) (T ε : ℝ) (b : Euc n → ℝ → Euc n)
    (f h : Euc n → ℝ → ℝ) : Prop where
  classical : IsClassicalParabolicSol n T h
  init_zero : ∀ x : Euc n, h x 0 = 0
  eq_pde : ∀ x : Euc n, ∀ t ∈ Ioc (0 : ℝ) T,
    timeDeriv T h x t + ⟪b x t, spatialGradVec h x t⟫_ℝ -
      ε * spatialLaplAt (fun y ↦ h y t) x = f x t

/-- Euclidean heat kernel `K_t(x) = (4πt)^{-n/2} exp(-‖x‖² / (4t))`. -/
def heatKernel {n : ℕ} (t : ℝ) (x : Euc n) : ℝ :=
  (4 * π * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t))

/-- Rescaled heat Duhamel mild solution of `h_t - ε Δh = Γ`, `h(·, 0) = 0`. -/
def heatMildSol {n : ℕ} (ε : ℝ) (Γ : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..(ε * t), ∫ y : Euc n, heatKernel (ε * t - s) y * (ε⁻¹ * Γ (x - y) (s / ε))

/-- Local `C_b^s` smoothness of `H(x, p)` on `ℝⁿ × B(0, R)` for all `R ≥ 0`. -/
def HamLocalSmooth (n s : ℕ) (H : Euc n → Euc n → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ,
    0 ≤ M ∧ ContDiff ℝ (s : ℕ) (Function.uncurry H) ∧
      ∀ (α β : MultiIndex n), α.degree + β.degree ≤ s →
        ∀ x p : Euc n, ‖p‖ ≤ R → |jointPartial H α β x p| ≤ M

/-- Nonlinear viscous HJ residual `f_ε[u] = u_t + H(x, Du) - ε Δu`. -/
def viscousResidual {n : ℕ} (T ε : ℝ) (H : Euc n → Euc n → ℝ)
    (u : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) : ℝ :=
  timeDeriv T u x t + H x (spatialGradVec u x t) - ε * spatialLaplAt (fun y ↦ u y t) x

/-- Quadratic Taylor remainder `Q_u(h) = H(x, Du + Dh) - H(x, Du) - D_p H(x, Du) · Dh`. -/
def viscousQuadRem {n : ℕ} (H : Euc n → Euc n → ℝ)
    (u h : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) : ℝ :=
  H x (spatialGradVec u x t + spatialGradVec h x t) - H x (spatialGradVec u x t) -
    ⟪gradP H x (spatialGradVec u x t), spatialGradVec h x t⟫_ℝ

/-- Continuous residual extension on `ℝⁿ × [0, T]` from Eq. (6.17) of `main_short.tex`. -/
def residualExtension {n Nstar : ℕ} (K : SmoothingKernel n Nstar) (θ : ℝ)
    (H : Euc n → Euc n → ℝ) (g : Euc n → ℝ) (u R h : Euc n → ℝ → ℝ)
    (x : Euc n) (t : ℝ) : ℝ :=
  (R x t - smoothOp K θ R x t) +
    ⟪gradP H x (spatialGradVec u x t) -
      gradP H x (spatialGradVec (smoothedIterate K θ g u) x t), spatialGradVec h x t⟫_ℝ +
    viscousQuadRem H u h x t

/-- Iterated time derivative within `[0, T]`. -/
def iterTimeDeriv {n : ℕ} (T : ℝ) : ℕ → (Euc n → ℝ → ℝ) → Euc n → ℝ → ℝ
  | 0, u => u
  | j + 1, u => timeDeriv T (iterTimeDeriv T j u)

/-- Isotropic space-time regularity `u ∈ C_b^k(ℝⁿ × [0, T])`. -/
structure IsotropicCb (n : ℕ) (T : ℝ) (k : ℕ) (u : Euc n → ℝ → ℝ) : Prop where
  spatial_cb : ∀ j ≤ k, HasContBoundedSpatialDerivs n T (k - j) (iterTimeDeriv T j u)
  diff_time : ∀ j < k, ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T,
    HasDerivWithinAt (iterTimeDeriv T j u x) (iterTimeDeriv T (j + 1) u x t) (Icc 0 T) t

/-! ## Section 7: Periodic Torus Energy and PINN Residual Certificates -/

/-- Lebesgue measure restricted to `[0, 2π]`. -/
def torus1D : Measure ℝ := Measure.restrict volume (Icc (0 : ℝ) (2 * π))

/-- Product Lebesgue measure on the fundamental domain `[0, 2π]^n`. -/
def torusMeasure (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ torus1D

/-- View a tuple `x : Fin n → ℝ` as a point in `Euc n`. -/
def toEuc {n : ℕ} (x : Fin n → ℝ) : Euc n := WithLp.toLp 2 x

/-- `2π`-periodicity in every coordinate direction on `ℝⁿ`. -/
def IsPeriodic2Pi {n : ℕ} (f : Euc n → ℝ) : Prop :=
  ∀ (x : Euc n) (i : Fin n), f (x + (2 * π) • EuclideanSpace.single i 1) = f x

/-- Smooth `2π`-periodic function `v ∈ C^{2,1}(𝕋ⁿ × [0, T])`. -/
structure SmoothPeriodic (n : ℕ) (T : ℝ) (v : Euc n → ℝ → ℝ) : Prop where
  periodic : ∀ t : ℝ, IsPeriodic2Pi (fun x ↦ v x t)
  cont : Continuous (fun q : Euc n × ℝ ↦ v q.1 q.2)
  hasDerivAt_time : ∀ x : Euc n, ∀ t : ℝ, HasDerivAt (fun s ↦ v x s) (timeDerivAt v x t) t
  cont_timeDeriv : Continuous (fun q : Euc n × ℝ ↦ timeDerivAt v q.1 q.2)
  spatial_contDiff : ∀ t : ℝ, ContDiff ℝ 2 (fun x ↦ v x t)
  cont_grad : Continuous (fun q : Euc n × ℝ ↦ spatialGradVec v q.1 q.2)
  cont_hess_diag : ∀ i : Fin n, Continuous (fun q : Euc n × ℝ ↦
    partialDeriv i (partialDeriv i (fun z ↦ v z q.2)) q.1)

/-- Squared `L²(𝕋ⁿ)` norm. -/
def torusL2Sq (n : ℕ) (f : Euc n → ℝ) : ℝ := ∫ x, (f (toEuc x)) ^ 2 ∂(torusMeasure n)

/-- Squared gradient `L²(𝕋ⁿ)` norm. -/
def torusGradL2Sq (n : ℕ) (f : Euc n → ℝ) : ℝ :=
  ∫ x, ∑ i : Fin n, (partialDeriv i f (toEuc x)) ^ 2 ∂(torusMeasure n)

/-- Space-time `L²(Q_T)` norm. -/
def slabL2Norm (n : ℕ) (T : ℝ) (F : Euc n → ℝ → ℝ) : ℝ :=
  √(∫ t in (0 : ℝ)..T, torusL2Sq n (fun x ↦ F x t))

/-- Parabolic energy norm `‖z‖_{E(Q_T)}` from Eq. (7.4) of `main_short.tex`. -/
def energyNorm (n : ℕ) (T : ℝ) (z : Euc n → ℝ → ℝ) : ℝ :=
  √(sSup ((fun t ↦ torusL2Sq n (fun x ↦ z x t)) '' Icc (0 : ℝ) T) +
    ∫ t in (0 : ℝ)..T, torusGradL2Sq n (fun x ↦ z x t))

/-- Global bounded-derivative hypotheses on `H` in Eq. (7.3) of `main_short.tex`. -/
structure PinnHamBound {n : ℕ} (H : Euc n → Euc n → ℝ) (M₁ M₂ : ℝ) : Prop where
  M₁_nonneg : 0 ≤ M₁
  M₂_nonneg : 0 ≤ M₂
  smooth_p : ∀ x : Euc n, ContDiff ℝ 2 (H x)
  cont : Continuous (fun q : Euc n × Euc n ↦ H q.1 q.2)
  cont_gradP : Continuous (fun q : Euc n × Euc n ↦ gradP H q.1 q.2)
  gradP_bound : ∀ x p : Euc n, ‖gradP H x p‖ ≤ M₁
  hessPP_bound : ∀ x p : Euc n, ‖hessPP H x p‖ ≤ M₂

/-- Explicit energy stability constant `C(T, B) = √2 exp((1 + B²) T / 2)`
(`main_short.tex:1979`). -/
def pinnEnergyConst (T B : ℝ) : ℝ := √2 * Real.exp ((1 + B ^ 2) * T / 2)

/-- Unit-viscosity HJ residual `f[v] = v_t + H(x, Dv) - Δv`. -/
def pinnResidual {n : ℕ} (H : Euc n → Euc n → ℝ) (v : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) : ℝ :=
  timeDerivAt v x t + H x (spatialGradVec v x t) - spatialLaplAt (fun y ↦ v y t) x

/-- Linearized PINN step residual `ρ_k = h_t + D_p H(x, Dû) · Dh - Δh + f[û]`. -/
def pinnLinearResidual {n : ℕ} (H : Euc n → Euc n → ℝ) (uHat h : Euc n → ℝ → ℝ)
    (x : Euc n) (t : ℝ) : ℝ :=
  timeDerivAt h x t + ⟪gradP H x (spatialGradVec uHat x t), spatialGradVec h x t⟫_ℝ -
    spatialLaplAt (fun y ↦ h y t) x + pinnResidual H uHat x t

/-- Quadratic Newton remainder `Q_k`. -/
def pinnQuadRemainder {n : ℕ} (H : Euc n → Euc n → ℝ) (uHat h : Euc n → ℝ → ℝ)
    (x : Euc n) (t : ℝ) : ℝ :=
  H x (spatialGradVec uHat x t + spatialGradVec h x t) - H x (spatialGradVec uHat x t) -
    ⟪gradP H x (spatialGradVec uHat x t), spatialGradVec h x t⟫_ℝ

/-- Deterministic PINN residual indicator `C_{k+1} = ‖ρ_k‖_{L²} + (M₂/2) ‖|Dh|²‖_{L²}`. -/
def pinnCertificate {n : ℕ} (H : Euc n → Euc n → ℝ) (M₂ T : ℝ)
    (uHat h : Euc n → ℝ → ℝ) : ℝ :=
  slabL2Norm n T (pinnLinearResidual H uHat h) +
    (M₂ / 2) * slabL2Norm n T (fun x t ↦ ‖spatialGradVec h x t‖ ^ 2)

/-! ## Target Theorems (Sections 2--7 of `main_short.tex`) -/

/-- **Remark 2** (`\ref{truncatedham}`, `main_short.tex:467-481`): smooth `p`-cutoff modification
satisfying `ModifiedHam` and agreeing with `H` on `‖p‖ ≤ 2 C₀ + 1`. -/
theorem remark_2_modifiedHam {n : ℕ} {H : Euc n → Euc n → ℝ}
    (hH : AssumpA2 H) (C₀ : ℝ) :
    ∃ H_mod : Euc n → Euc n → ℝ,
      ModifiedHam H_mod ∧ ∀ x p : Euc n, ‖p‖ ≤ 2 * C₀ + 1 → H_mod x p = H x p := by
  sorry

/-- **Remark 3** (`main_short.tex:535-549`): existence and uniqueness of the Newton step in
`X_T = C_b^{2+α, 1+α/2}(ℝⁿ × [0, T])`. -/
theorem remark_3_newtonStep_exists_unique
    {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H)
    {g : Euc n → ℝ} (hg : IsInitC2Alpha n α g)
    {u : Euc n → ℝ → ℝ} (hu : IsParabolicC2Holder n T α u) :
    ∃ v : Euc n → ℝ → ℝ, IsNewtonStep n T α H g u v ∧
      ∀ v' : Euc n → ℝ → ℝ, IsNewtonStep n T α H g u v' →
        ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T, v' x t = v x t := by
  sorry

/-- **Theorem 3.1** (`\ref{thm:main1}`, `main_short.tex:556-568`): global `L^∞` exponential
convergence of Newton's method under a global bound `‖D_p H‖ ≤ M₁`. -/
theorem theorem_3_1_global_Linfty_convergence
    {T M₁ : ℝ} (hT : 0 < T) (hM₁ : 0 ≤ M₁) :
    ∃ C_T : ℝ, 0 < C_T ∧ ∀ {n : ℕ} {α : ℝ≥0}, 0 < α → α < 1 →
      ∀ {H : Euc n → Euc n → ℝ}, AssumpA2 H →
      (∀ x p : Euc n, ‖gradP H x p‖ ≤ M₁) →
      ∀ {g : Euc n → ℝ}, IsInitC2Alpha n α g →
      ∀ {u : Euc n → ℝ → ℝ}, IsClassicalHJBSol n T α H g u →
      ∀ {uSeq : ℕ → Euc n → ℝ → ℝ}, IsNewtonSeq n T α H g uSeq →
      (∀ x : Euc n, uSeq 0 x 0 = g x) →
      ∀ k : ℕ, 1 ≤ k →
        spatialSupNorm n T (fun x t ↦ uSeq k x t - u x t) ≤
          C_T * gradSupNorm n T (fun x t ↦ uSeq 0 x t - u x t) * (2 : ℝ) ^ (-(k : ℤ)) := by
  sorry

/-- **Theorem 3.1 (via `ModifiedHam`)** (`main_short.tex:556-568, 467-481`): global `L^∞`
convergence for a modified Hamiltonian satisfying Remark 2. -/
theorem theorem_3_1_of_modifiedHam
    {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {H : Euc n → Euc n → ℝ} (hH : ModifiedHam H)
    {g : Euc n → ℝ} (hg : IsInitC2Alpha n α g)
    {u : Euc n → ℝ → ℝ} (hu : IsClassicalHJBSol n T α H g u)
    {uSeq : ℕ → Euc n → ℝ → ℝ} (hseq : IsNewtonSeq n T α H g uSeq)
    (hinit : ∀ x : Euc n, uSeq 0 x 0 = g x) :
    ∃ C_T : ℝ, 0 < C_T ∧ ∀ k : ℕ, 1 ≤ k →
      spatialSupNorm n T (fun x t ↦ uSeq k x t - u x t) ≤
        C_T * gradSupNorm n T (fun x t ↦ uSeq 0 x t - u x t) * (2 : ℝ) ^ (-(k : ℤ)) := by
  sorry

/-- **Theorem 3.2** (`\ref{thm:main2}`, `main_short.tex:656-737`): local quadratic convergence
of Newton's method in the parabolic Hölder norm `parabolicC2Norm`. -/
theorem theorem_3_2_local_quadratic_convergence
    {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H)
    {g : Euc n → ℝ} (hg : IsInitC2Alpha n α g)
    {u : Euc n → ℝ → ℝ} (hu : IsClassicalHJBSol n T α H g u) :
    ∃ C_star δ₀ : ℝ, 0 < C_star ∧ 0 < δ₀ ∧
      ∀ {uSeq : ℕ → Euc n → ℝ → ℝ}, IsNewtonSeq n T α H g uSeq →
        (∀ x : Euc n, uSeq 0 x 0 = g x) →
        parabolicC2Norm n T α (fun x t ↦ uSeq 0 x t - u x t) ≤ δ₀ →
        (∀ k : ℕ,
          parabolicC2Norm n T α (fun x t ↦ uSeq (k + 1) x t - u x t) ≤
            C_star * (parabolicC2Norm n T α (fun x t ↦ uSeq k x t - u x t)) ^ 2) ∧
        (∀ k : ℕ,
          parabolicC2Norm n T α (fun x t ↦ uSeq k x t - u x t) ≤
            C_star⁻¹ * (C_star * parabolicC2Norm n T α (fun x t ↦ uSeq 0 x t - u x t)) ^
              (2 ^ k)) := by
  sorry

/-- **Lemma 4.1 (per-step coefficient identity)** (`main_short.tex:770-806`): under pointwise
differentiability of `H(x, ·)` at `Du^k(x, t)`, the linearized policy coefficients agree with
the Newton coefficients. -/
theorem lemma_4_1_step_coeff_eq
    {n : ℕ} {T : ℝ} {A : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
    {H : Euc n → Euc n → ℝ} {c : Euc n → A → ℝ} {b : Euc n → A → Euc n}
    (hrep : ControlRep A H c b)
    {u_k : Euc n → ℝ → ℝ} {a_next : Euc n → ℝ → A}
    (hdiff : ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ (H x) (spatialGradVec u_k x t))
    (hmin : IsMinimizingSelector T c b u_k a_next)
    (x : Euc n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (q : Euc n) :
    (H x (spatialGradVec u_k x t) -
        ⟪gradP H x (spatialGradVec u_k x t), spatialGradVec u_k x t⟫_ℝ) +
      ⟪gradP H x (spatialGradVec u_k x t), q⟫_ℝ =
    c x (a_next x t) + ⟪b x (a_next x t), q⟫_ℝ := by
  sorry

/-- **Lemma 4.1** (`main_short.tex:770-806`): classical policy iteration coincides with Newton's
method at every step. -/
theorem lemma_4_1_policy_eq_newton
    {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {A : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H)
    {c : Euc n → A → ℝ} {b : Euc n → A → Euc n} (hrep : ControlRep A H c b)
    {g : Euc n → ℝ} (hg : IsInitC2Alpha n α g)
    {a : ℕ → Euc n → ℝ → A} {u : ℕ → Euc n → ℝ → ℝ}
    (hpol : IsPolicyIterationSeq n T α c b g a u) :
    (∀ (k : ℕ) (x : Euc n), ∀ t ∈ Icc (0 : ℝ) T, ∀ q : Euc n,
      (H x (spatialGradVec (u k) x t) -
          ⟪gradP H x (spatialGradVec (u k) x t), spatialGradVec (u k) x t⟫_ℝ) +
        ⟪gradP H x (spatialGradVec (u k) x t), q⟫_ℝ =
      c x (a (k + 1) x t) + ⟪b x (a (k + 1) x t), q⟫_ℝ) ∧
    IsNewtonSeq n T α H g u := by
  sorry

/-- **Corollary 4.2** (`\ref{cor:policy-convergence}`, `main_short.tex:808-827`): global `L^∞`
and local quadratic convergence of classical policy iteration. -/
theorem corollary_4_2_policy_convergence
    {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {A : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H)
    {c : Euc n → A → ℝ} {b : Euc n → A → Euc n} (hrep : ControlRep A H c b)
    {g : Euc n → ℝ} (hg : IsInitC2Alpha n α g)
    {u_sol : Euc n → ℝ → ℝ} (hu_sol : IsClassicalHJBSol n T α H g u_sol) :
    (∃ C_T : ℝ, 0 < C_T ∧ ∀ {a : ℕ → Euc n → ℝ → A} {u : ℕ → Euc n → ℝ → ℝ},
      IsPolicyIterationSeq n T α c b g a u →
      IsNewtonSeq n T α H g u ∧
      (∀ k : ℕ, 1 ≤ k →
        spatialSupNorm n T (fun x t ↦ u k x t - u_sol x t) ≤
          C_T * gradSupNorm n T (fun x t ↦ u 0 x t - u_sol x t) * (2 : ℝ) ^ (-(k : ℤ)))) ∧
    (∃ δ₀ C_star : ℝ, 0 < δ₀ ∧ 0 < C_star ∧
      ∀ {a : ℕ → Euc n → ℝ → A} {u : ℕ → Euc n → ℝ → ℝ},
        IsPolicyIterationSeq n T α c b g a u →
        parabolicC2Norm n T α (fun x t ↦ u 0 x t - u_sol x t) ≤ δ₀ →
        (∀ k : ℕ,
          parabolicC2Norm n T α (fun x t ↦ u (k + 1) x t - u_sol x t) ≤
            C_star * (parabolicC2Norm n T α (fun x t ↦ u k x t - u_sol x t)) ^ 2) ∧
        (∀ k : ℕ,
          parabolicC2Norm n T α (fun x t ↦ u k x t - u_sol x t) ≤
            C_star⁻¹ * (C_star * parabolicC2Norm n T α (fun x t ↦ u 0 x t - u_sol x t)) ^
              (2 ^ k))) := by
  sorry

/-- **Theorem 5.1** (`\ref{thm:main3}`, `main_short.tex:915-978`): local quadratic convergence
of Newton's method for uniformly parabolic fully nonlinear equations. -/
theorem theorem_5_1_fully_nonlinear_local_quadratic
    {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    {g : Euc n → ℝ} (hg : IsInitC2Alpha n α g)
    {u : Euc n → ℝ → ℝ} (hu : IsClassicalFNSol n T α F g u) :
    ∃ C_paper δ_paper : ℝ, 0 < C_paper ∧ 0 < δ_paper ∧
      ∀ {uSeq : ℕ → Euc n → ℝ → ℝ}, IsFNNewtonSeq n T α F g uSeq →
        (∀ x : Euc n, uSeq 0 x 0 = g x) →
        parabolicC2Norm n T α (fun x t ↦ uSeq 0 x t - u x t) ≤ δ_paper →
        ∀ k : ℕ,
          parabolicC2Norm n T α (fun x t ↦ uSeq (k + 1) x t - u x t) ≤
            C_paper * (parabolicC2Norm n T α (fun x t ↦ uSeq k x t - u x t)) ^ 2 ∧
          parabolicC2Norm n T α (fun x t ↦ uSeq k x t - u x t) ≤
            C_paper⁻¹ * (C_paper * parabolicC2Norm n T α (fun x t ↦ uSeq 0 x t - u x t)) ^
              (2 ^ k) := by
  sorry

/-- **Lemma 6.2 (same-order stability)** (`\ref{lem:smoothing}`, `main_short.tex:1116`). -/
theorem lemma_6_2_smoothing_same {n r : ℕ} (K : SmoothingKernel n r) {θ : ℝ} (hθ : 0 < θ)
    {T : ℝ} {s : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {w : Euc n → ℝ → F}
    (hw : HasFiniteSpatialHolder n T s σ w) :
    HasFiniteSpatialHolder n T s σ (smoothOp K θ w) ∧
      spatialHolderNorm n T s σ (smoothOp K θ w) ≤
        (∫ y : Euc n, |K.fn y|) * spatialHolderNorm n T s σ w := by
  sorry

/-- **Lemma 6.2 (derivative gain)** (`\ref{lem:smoothing}`, `main_short.tex:1117`). -/
theorem lemma_6_2_smoothing (n Nstar s r : ℕ) (hsr : s ≤ r) (K : SmoothingKernel n Nstar)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ (T θ : ℝ), 1 ≤ θ → ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] (w : Euc n → ℝ → F), HasBoundedSpatialDerivs n T s w →
      HasFiniteSpatialHolder n T r σ (smoothOp K θ w) ∧
        spatialHolderNorm n T r σ (smoothOp K θ w) ≤
          C * θ ^ ((r : ℝ) + σ - s) * spatialNorm n T s w := by
  sorry

/-- **Lemma 6.3** (`\ref{lem:smoothing'}`, `main_short.tex:1156-1164`): vanishing-moment
approximation estimate for `(I - S_θ) w`. -/
theorem lemma_6_3_smoothing_approx (n Nstar s r : ℕ) (hsr : s ≤ r)
    (K : SmoothingKernel n Nstar) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hN : (r : ℝ) + σ ≤ (Nstar : ℝ) + 1) :
    ∃ C > 0, ∀ (T θ : ℝ), 1 ≤ θ → ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] (w : Euc n → ℝ → F), HasFiniteSpatialHolder n T r σ w →
      HasBoundedSpatialDerivs n T s (fun x t ↦ w x t - smoothOp K θ w x t) ∧
        spatialNorm n T s (fun x t ↦ w x t - smoothOp K θ w x t) ≤
          C * θ ^ ((s : ℝ) - r - σ) * spatialHolderNorm n T r σ w := by
  sorry

/-- **Lemma 6.4** (`\ref{lem:linear-new}`, `main_short.tex:1221-1240`): `ε`-uniform `C_b^s`
linear estimate with jointly continuous spatial derivatives on `ℝⁿ × [0, T]`. -/
theorem lemma_6_4_linear_uniform (n s : ℕ) {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ {b : Euc n → ℝ → Euc n} {f h : Euc n → ℝ → ℝ},
        HasContBoundedSpatialDerivs n T (max s 1) b →
        HasContBoundedSpatialDerivs n T (max s 1) f →
        spatialNorm n T 1 b ≤ M →
        SolvesViscousLin n T ε b f h →
        HasContBoundedSpatialDerivs n T s h ∧
          spatialNorm n T s h ≤
            C * (spatialNorm n T s f + spatialNorm n T s b * spatialNorm n T 1 f) := by
  sorry

/-- **Lemma 6.5** (`\ref{L.7.6}`, `main_short.tex:1320-1335`): spatial Hölder gradient bound
for the rescaled heat Duhamel mild solution. -/
theorem lemma_6_5_heat_gradient_holder (n : ℕ) {T σ : ℝ} (hT : 0 < T)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {Γ : Euc n → ℝ → ℝ},
      ContinuousOn (Function.uncurry Γ) (univ ×ˢ Icc 0 T) →
      HasBoundedSpatialDerivs n T 0 Γ →
      HasFiniteSpatialHolder n T 0 σ (spatialGradVec (heatMildSol ε Γ)) ∧
        spatialHolderNorm n T 0 σ (spatialGradVec (heatMildSol ε Γ)) ≤
          C * ε ^ (-(1 + σ) / 2) * spatialNorm n T 0 Γ := by
  sorry

/-- **Corollary 6.6** (`\ref{C.5.7}`, `main_short.tex:1364-1376`): spatial `C^{l+1, σ}`
gradient Hölder estimate for linear viscous advection--diffusion solutions. -/
theorem corollary_6_6_linear_holder (n l : ℕ) (hl : 1 ≤ l) {T σ : ℝ} (hT : 0 < T)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ {b : Euc n → ℝ → Euc n} {f h : Euc n → ℝ → ℝ},
        HasContBoundedSpatialDerivs n T l b →
        HasContBoundedSpatialDerivs n T l f →
        SolvesViscousLin n T ε b f h →
        HasFiniteSpatialHolder n T (l + 1) σ h ∧
          spatialHolderNorm n T (l + 1) σ h ≤ C * ε ^ (-(1 + σ) / 2) *
            (spatialNorm n T l f + spatialNorm n T l b * spatialNorm n T 1 h +
              spatialNorm n T 0 b * spatialNorm n T (l + 1) h) := by
  sorry

/-- **Lemma 6.7** (`\ref{lem:residual-identity-new}`, `main_short.tex:1400-1425`): nonlinear
residual decomposition after one smoothed Newton step. -/
theorem lemma_6_7_residual_identity {n Nstar : ℕ} {T ε θ : ℝ} (hT : 0 < T)
    (K : SmoothingKernel n Nstar) (H : Euc n → Euc n → ℝ) (g : Euc n → ℝ)
    {u h : Euc n → ℝ → ℝ} (hu : IsClassicalParabolicSol n T u)
    (hh : SolvesViscousLin n T ε
      (fun x t ↦ gradP H x (spatialGradVec (smoothedIterate K θ g u) x t))
      (fun x t ↦ -smoothOp K θ (viscousResidual T ε H u) x t) h)
    {x : Euc n} {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    viscousResidual T ε H (fun y s ↦ u y s + h y s) x t =
      (viscousResidual T ε H u x t - smoothOp K θ (viscousResidual T ε H u) x t) +
        ⟪gradP H x (spatialGradVec u x t) -
          gradP H x (spatialGradVec (smoothedIterate K θ g u) x t), spatialGradVec h x t⟫_ℝ +
        viscousQuadRem H u h x t := by
  sorry

/-- **Proposition 6.8** (`\ref{prop:onestep-new}`, `main_short.tex:1436-1469`): sharp one-step
Nash--Moser estimate with explicit continuous extension `residualExtension`. -/
theorem proposition_6_8_onestep_estimate (n m N Nstar : ℕ) (hm : 1 ≤ m) (hN : m + 2 ≤ N)
    (K : SmoothingKernel n Nstar) {T σ M : ℝ} (hT : 0 < T) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hNstar : (N : ℝ) + σ ≤ (Nstar : ℝ) + 1) (hM : 0 ≤ M) (H : Euc n → Euc n → ℝ)
    (hH : HamLocalSmooth n (m + 2) H) (g : Euc n → ℝ)
    (hg : HasFiniteSpatialHolder n T N σ (fun x _ ↦ g x)) :
    ∃ C > 0, ∀ {ε θ : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ θ → ∀ {u R h : Euc n → ℝ → ℝ},
      IsClassicalParabolicSol n T u →
      spatialNorm n T (m + 1) u ≤ M →
      HasContBoundedSpatialDerivs n T N u →
      HasFiniteSpatialHolder n T N σ u →
      (∀ x : Euc n, ∀ t ∈ Ioc (0 : ℝ) T, R x t = viscousResidual T ε H u x t) →
      HasContBoundedSpatialDerivs n T N R →
      spatialNorm n T 1 R ≤ 1 →
      HasFiniteSpatialHolder n T N σ R →
      SolvesViscousLin n T ε
        (fun x t ↦ gradP H x (spatialGradVec (smoothedIterate K θ g u) x t))
        (fun x t ↦ -smoothOp K θ R x t) h →
      HasContBoundedSpatialDerivs n T (m + 1) h ∧
        spatialNorm n T (m + 1) h ≤ C * θ * spatialNorm n T m R ∧
        spatialNorm n T 1 h ≤ C * spatialNorm n T m R ∧
        (∀ x : Euc n, ∀ t ∈ Ioc (0 : ℝ) T,
          residualExtension K θ H g u R h x t =
            viscousResidual T ε H (fun y s ↦ u y s + h y s) x t) ∧
        HasBoundedSpatialDerivs n T m (residualExtension K θ H g u R h) ∧
        spatialNorm n T m (residualExtension K θ H g u R h) ≤
          C * θ ^ ((m : ℝ) - N - σ) * spatialHolderNorm n T N σ R +
            C * θ ^ ((m : ℝ) + 1 - N - σ) *
              spatialHolderNorm n T N σ (fun y s ↦ u y s - g y) * spatialNorm n T m R +
            C * θ * (spatialNorm n T m R) ^ 2 := by
  sorry

/-- **Theorem 6.1** (`\ref{thm:criterion-new}`, `main_short.tex:1055-1104`): small-viscosity
Nash--Moser convergence criterion with isotropic `C_b^{m+6}` initial guess. -/
theorem theorem_6_1_nash_moser_criterion {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ∃ a χ : ℝ, 1 < a ∧ a < 2 ∧ 1 < χ ∧ χ < 2 ∧
      ∀ (n m Nstar : ℕ), 1 ≤ m → m + 3 ≤ Nstar →
        ∀ (K : SmoothingKernel n Nstar) {T : ℝ}, 0 < T →
          ∀ (H : Euc n → Euc n → ℝ), HamLocalSmooth n (m + 6) H →
            ∀ (g : Euc n → ℝ) (u0 : Euc n → ℝ → ℝ),
              IsotropicCb n T (m + 6) u0 → (∀ x : Euc n, u0 x 0 = g x) →
        ∃ Θ_star C : ℝ, 2 ≤ Θ_star ∧ 0 < C ∧
          ∀ {ε θ₀ : ℝ}, 0 < ε → ε ≤ 1 → Θ_star ≤ θ₀ → θ₀ ^ (-μ) ≤ ε →
            spatialNorm n T m (viscousResidual T ε H u0) ≤ θ₀ ^ (-a) →
            ∃ (uSeq : ℕ → Euc n → ℝ → ℝ) (u : Euc n → ℝ → ℝ),
              uSeq 0 = u0 ∧
              (∀ k : ℕ, IsClassicalParabolicSol n T (uSeq k) ∧
                (∀ x : Euc n, uSeq k x 0 = g x) ∧
                HasContBoundedSpatialDerivs n T (m + 4) (uSeq k)) ∧
              (∀ k : ℕ, SolvesViscousLin n T ε
                (fun x t ↦ gradP H x (spatialGradVec
                  (smoothedIterate K (θ₀ ^ (χ ^ k)) g (uSeq k)) x t))
                (fun x t ↦ -smoothOp K (θ₀ ^ (χ ^ k))
                  (viscousResidual T ε H (uSeq k)) x t)
                (fun x t ↦ uSeq (k + 1) x t - uSeq k x t)) ∧
              (∀ uSeq' : ℕ → Euc n → ℝ → ℝ, uSeq' 0 = u0 →
                (∀ k : ℕ, SolvesViscousLin n T ε
                  (fun x t ↦ gradP H x (spatialGradVec
                    (smoothedIterate K (θ₀ ^ (χ ^ k)) g (uSeq' k)) x t))
                  (fun x t ↦ -smoothOp K (θ₀ ^ (χ ^ k))
                    (viscousResidual T ε H (uSeq' k)) x t)
                  (fun x t ↦ uSeq' (k + 1) x t - uSeq' k x t)) →
                ∀ k : ℕ, ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T, uSeq' k x t = uSeq k x t) ∧
              (∀ k : ℕ, spatialNorm n T m (viscousResidual T ε H (uSeq k)) ≤
                θ₀ ^ (-a * χ ^ k)) ∧
              IsClassicalParabolicSol n T u ∧
              HasContBoundedSpatialDerivs n T (m + 1) u ∧
              (∀ x : Euc n, u x 0 = g x) ∧
              (∀ x : Euc n, ∀ t ∈ Ioc (0 : ℝ) T, viscousResidual T ε H u x t = 0) ∧
              (∀ k : ℕ, spatialNorm n T (m + 1) (fun x t ↦ uSeq k x t - u x t) ≤
                C * (θ₀ ^ (1 - a)) ^ (χ ^ k)) := by
  sorry

/-- **Lemma 7.1** (`\ref{lem:pinn-linear-energy}`, `main_short.tex:1952-1980`): linear energy
stability estimate with `C(T, B) = √2 exp((1 + B²) T / 2)`. -/
theorem lemma_7_1_pinn_linear_energy
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {z : Euc n → ℝ → ℝ} (hz : SmoothPeriodic n T z)
    {b : Euc n → ℝ → Euc n} {η : Euc n → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T, ‖b x t‖ ≤ B)
    (hpde : ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T,
      timeDerivAt z x t + ⟪b x t, spatialGradVec z x t⟫_ℝ -
        spatialLaplAt (fun y ↦ z y t) x = η x t)
    (hinit : ∀ x : Euc n, z x 0 = 0)
    (hη_slice : ∀ t ∈ Icc (0 : ℝ) T,
      Integrable (fun x ↦ (η (toEuc x) t) ^ 2) (torusMeasure n))
    (hη_t : IntervalIntegrable (fun t ↦ torusL2Sq n (fun x ↦ η x t)) volume 0 T) :
    energyNorm n T z ≤ pinnEnergyConst T B * slabL2Norm n T η := by
  sorry

/-- **Lemma 7.2** (`\ref{lem:pinn-nonlinear-stability}`, `main_short.tex:1983-2005`): nonlinear
parabolic energy stability on the periodic torus. -/
theorem lemma_7_2_pinn_nonlinear_stability
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {H : Euc n → Euc n → ℝ} {M₁ M₂ : ℝ}
    (hH : PinnHamBound H M₁ M₂) {g : Euc n → ℝ} {u v η : Euc n → ℝ → ℝ}
    (hu : SmoothPeriodic n T u) (hv : SmoothPeriodic n T v)
    (hu_init : ∀ x : Euc n, u x 0 = g x) (hv_init : ∀ x : Euc n, v x 0 = g x)
    (hu_pde : ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T, pinnResidual H u x t = 0)
    (hv_pde : ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T, pinnResidual H v x t = η x t)
    (hη_slice : ∀ t ∈ Icc (0 : ℝ) T,
      Integrable (fun x ↦ (η (toEuc x) t) ^ 2) (torusMeasure n))
    (hη_t : IntervalIntegrable (fun t ↦ torusL2Sq n (fun x ↦ η x t)) volume 0 T) :
    energyNorm n T (fun x t ↦ v x t - u x t) ≤ pinnEnergyConst T M₁ * slabL2Norm n T η := by
  sorry

/-- **Lemma 7.3** (`\ref{lem:pinn-residual-identity}`, `main_short.tex:2008-2046`): inexact
Newton residual identity and quadratic remainder `L²` bound. -/
theorem lemma_7_3_pinn_residual_identity
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {H : Euc n → Euc n → ℝ} {M₁ M₂ : ℝ}
    (hH : PinnHamBound H M₁ M₂) {uHat h : Euc n → ℝ → ℝ}
    (huHat : SmoothPeriodic n T uHat) (hh : SmoothPeriodic n T h) :
    (∀ (x : Euc n) (t : ℝ),
      pinnResidual H (fun y s ↦ uHat y s + h y s) x t =
        pinnLinearResidual H uHat h x t + pinnQuadRemainder H uHat h x t) ∧
    slabL2Norm n T (pinnQuadRemainder H uHat h) ≤
      (M₂ / 2) * slabL2Norm n T (fun x t ↦ ‖spatialGradVec h x t‖ ^ 2) := by
  sorry

/-- **Theorem 7.4** (`\ref{thm:pinn-aposteriori}`, `main_short.tex:2049-2090`): deterministic
a posteriori PINN residual certificate. -/
theorem theorem_7_4_pinn_aposteriori
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {H : Euc n → Euc n → ℝ} {M₁ M₂ : ℝ}
    (hH : PinnHamBound H M₁ M₂) {g : Euc n → ℝ} {u uHat h : Euc n → ℝ → ℝ}
    (hu : SmoothPeriodic n T u) (huHat : SmoothPeriodic n T uHat) (hh : SmoothPeriodic n T h)
    (hu_init : ∀ x : Euc n, u x 0 = g x)
    (huHat_init : ∀ x : Euc n, uHat x 0 = g x)
    (hh_init : ∀ x : Euc n, h x 0 = 0)
    (hu_pde : ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T, pinnResidual H u x t = 0) :
    energyNorm n T (fun x t ↦ (uHat x t + h x t) - u x t) ≤
      pinnEnergyConst T M₁ * pinnCertificate H M₂ T uHat h := by
  sorry

/-- **Remark after Theorem 7.4** (`main_short.tex:2092-2118`): `L⁴` equivalence of the
quadratic gradient term and algorithmic calibration ratio bound. -/
theorem remark_7_5_pinn_L4_and_calibration
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {H : Euc n → Euc n → ℝ} {M₁ M₂ : ℝ}
    (hH : PinnHamBound H M₁ M₂) {g : Euc n → ℝ} {u uHat h : Euc n → ℝ → ℝ}
    (hu : SmoothPeriodic n T u) (huHat : SmoothPeriodic n T uHat) (hh : SmoothPeriodic n T h)
    (hu_init : ∀ x : Euc n, u x 0 = g x)
    (huHat_init : ∀ x : Euc n, uHat x 0 = g x)
    (hh_init : ∀ x : Euc n, h x 0 = 0)
    (hu_pde : ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T, pinnResidual H u x t = 0) :
    slabL2Norm n T (fun x t ↦ ‖spatialGradVec h x t‖ ^ 2) =
      (√(√(∫ t in (0 : ℝ)..T, ∫ x, ‖spatialGradVec h (toEuc x) t‖ ^ 4 ∂(torusMeasure n)))) ^ 2 ∧
    (0 < pinnCertificate H M₂ T uHat h →
      energyNorm n T (fun x t ↦ (uHat x t + h x t) - u x t) / pinnCertificate H M₂ T uHat h ≤
        pinnEnergyConst T M₁) := by
  sorry

end NewtonViscousHJ
