/-
Copyright (c) 2026 Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang
-/
module

public import Mathlib

/-!
# Challenge: Newton's Method and Policy Iterations for Viscous Hamilton--Jacobi Equations

The five theorems and Corollary 4.2 are the main results shared by `main_short.tex`
and `main_revised.tex`. The labels below refer to both manuscripts. This specification
imports only Mathlib and shares its definitions with `NewtonViscousHJ.Spec.Definitions`.
`Solution.lean` supplies the proofs of the six statements below.
-/

@[expose] public section

noncomputable section

namespace NewtonViscousHJ
set_option maxSynthPendingDepth 3

open Filter Finset MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff InnerProductSpace NNReal Real

/-! ## Base Spaces, Derivatives, and Parabolic Hölder Norms (Section 2.1) -/

/-- Euclidean space `ℝⁿ` with the standard `ℓ²` inner product norm. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Real-valued space-time functions. Each regularity condition specifies its time interval. -/
abbrev ValueFn (n : ℕ) := Euc n → ℝ → ℝ

/-- A Hamiltonian with position and momentum arguments. -/
abbrev Hamiltonian (n : ℕ) := Euc n → Euc n → ℝ

/-- Initial trace `u(·, 0) = g`. -/
abbrev HasInitialTrace {n : ℕ} (g : Euc n → ℝ) (u : ValueFn n) : Prop := ∀ x, u x 0 = g x

/-- Coordinate partial derivative `∂_i f(x)`. -/
def partialDeriv {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin n) (f : Euc n → F) (x : Euc n) : F :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Spatial gradient `D_x u(x, t) ∈ ℝⁿ`. -/
def spatialGradVec {n : ℕ} (u : ValueFn n) (x : Euc n) (t : ℝ) : Euc n :=
  WithLp.toLp 2 fun i : Fin n ↦ partialDeriv i (fun y ↦ u y t) x

/-- Spatial Laplacian `Δ_x f(x) = ∑_i ∂_i ∂_i f(x)`. -/
def spatialLaplAt {n : ℕ} (f : Euc n → ℝ) (x : Euc n) : ℝ :=
  ∑ i : Fin n, partialDeriv i (partialDeriv i f) x

/-- Spatial second Fréchet derivative `D²_x u(x, t)`. -/
def spatialHessBilin {n : ℕ} (u : ValueFn n) (x : Euc n) (t : ℝ) :
    Euc n →L[ℝ] Euc n →L[ℝ] ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z t) y) x

/-- Frobenius flattening of a bilinear form on `ℝⁿ`. -/
def bilinToFrob (n : ℕ) (A : Euc n →L[ℝ] Euc n →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin n × Fin n) :=
  WithLp.toLp 2 fun ij ↦ A (EuclideanSpace.single ij.1 1) (EuclideanSpace.single ij.2 1)

/-- Time derivative `∂_t u(x, t)` within `[0, T]`. -/
def timeDeriv (T : ℝ) {n : ℕ} (u : ValueFn n) (x : Euc n) (t : ℝ) : ℝ :=
  derivWithin (u x) (Icc 0 T) t

/-- Momentum gradient `D_p H(x, p) ∈ ℝⁿ`. -/
def gradP {n : ℕ} (H : Hamiltonian n) (x p : Euc n) : Euc n :=
  WithLp.toLp 2 fun i : Fin n ↦ partialDeriv i (H x) p

/-- Momentum Hessian `D²_{pp} H(x, p)` as a continuous bilinear form on `ℝⁿ`. -/
def hessPP {n : ℕ} (H : Hamiltonian n) (x p : Euc n) :
    Euc n →L[ℝ] Euc n →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (H x)) p

/-- Supremum norm `|v|_0` on `ℝⁿ × [0, T]`. -/
def slabSupNorm (n : ℕ) (T : ℝ) {G : Type*} [NormedAddCommGroup G]
    (v : Euc n → ℝ → G) : ℝ :=
  sSup (insert 0 { q : ℝ | ∃ x : Euc n, ∃ t ∈ Icc 0 T, q = ‖v x t‖ })

/-- Spatial unit-step Hölder seminorm `[v]_σ` on `ℝⁿ × [0, T]`. -/
def unitSpaceSemiNorm (n : ℕ) (T : ℝ) (σ : ℝ≥0) {G : Type*} [NormedAddCommGroup G]
    (v : Euc n → ℝ → G) : ℝ :=
  sSup (insert 0 { q : ℝ | ∃ (x y : Euc n), ∃ t ∈ Icc 0 T,
    x ≠ y ∧ ‖x - y‖ ≤ 1 ∧ q = ‖v x t - v y t‖ / ‖x - y‖ ^ (σ : ℝ) })

/-- Temporal unit-step Hölder seminorm `[v]_{t;γ}` on `ℝⁿ × [0, T]`. -/
def unitTimeSemiNorm (n : ℕ) (T : ℝ) (γ : ℝ≥0) {G : Type*} [NormedAddCommGroup G]
    (v : Euc n → ℝ → G) : ℝ :=
  sSup (insert 0 { q : ℝ | ∃ (x : Euc n), ∃ t ∈ Icc 0 T, ∃ τ ∈ Icc 0 T,
    t ≠ τ ∧ |t - τ| ≤ 1 ∧ q = ‖v x t - v x τ‖ / |t - τ| ^ (γ : ℝ) })

/-- Parabolic norm `|v|_{α, α/2} = |v|_0 + [v]_α + [v]_{t;α/2}`. -/
def paperParabolicNorm (n : ℕ) (T : ℝ) (α : ℝ≥0) {G : Type*} [NormedAddCommGroup G]
    (v : Euc n → ℝ → G) : ℝ :=
  slabSupNorm n T v + unitSpaceSemiNorm n T α v + unitTimeSemiNorm n T (α / 2) v

/-- Spatial supremum norm `|u|_0` of a scalar function on `ℝⁿ × [0, T]`. -/
def spatialSupNorm (n : ℕ) (T : ℝ) (u : ValueFn n) : ℝ := slabSupNorm n T u

/-- Gradient supremum norm `|Du|_0` on `ℝⁿ × [0, T]`. -/
def gradSupNorm (n : ℕ) (T : ℝ) (u : ValueFn n) : ℝ := slabSupNorm n T (spatialGradVec u)

/-- Standard parabolic `C_b^{2+α, 1+α/2}` norm from Section 2.1 of `main_short.tex`. -/
def parabolicC2Norm (n : ℕ) (T : ℝ) (α : ℝ≥0) (u : ValueFn n) : ℝ :=
  spatialSupNorm n T u + gradSupNorm n T u +
    paperParabolicNorm n T α (fun x t ↦ bilinToFrob n (spatialHessBilin u x t)) +
    paperParabolicNorm n T α (timeDeriv T u) +
    unitTimeSemiNorm n T ((1 + α) / 2) (spatialGradVec u)

/-- Bounded `C_b^{2,α}(ℝⁿ)` initial data predicate (`set:HJB`). -/
structure IsInitC2Alpha (n : ℕ) (α : ℝ≥0) (g : Euc n → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 g
  bdd : ∀ i ≤ 2, ∃ C, ∀ x : Euc n, ‖iteratedFDeriv ℝ i g x‖ ≤ C
  holder : ∃ H : ℝ≥0, ∀ x y : Euc n,
    ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y‖ ≤ (H : ℝ) * ‖x - y‖ ^ (α : ℝ)

/-- Bounded parabolic Hölder space `X_T = C_b^{2+α, 1+α/2}(ℝⁿ × [0, T])`. -/
structure IsParabolicC2Holder (n : ℕ) (T : ℝ) (α : ℝ≥0) (u : ValueFn n) : Prop where
  cont : ContinuousOn (Function.uncurry u) (univ ×ˢ Icc 0 T)
  bdd_val : ∃ C, ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ C
  cont_grad : ContinuousOn (fun p : Euc n × ℝ ↦ fderiv ℝ (fun y ↦ u y p.2) p.1)
    (univ ×ˢ Icc 0 T)
  bdd_grad : ∃ C, ∀ x, ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun y ↦ u y t) x‖ ≤ C
  cont_hess : ContinuousOn (Function.uncurry (spatialHessBilin u)) (univ ×ˢ Icc 0 T)
  bdd_hess : ∃ C, ∀ x, ∀ t ∈ Icc 0 T, ‖spatialHessBilin u x t‖ ≤ C
  holder_hess : ∃ H : ℝ≥0, ∀ x y : Euc n, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
    ‖spatialHessBilin u x t - spatialHessBilin u y s‖ ≤ (H : ℝ) * (‖x - y‖ + √|t - s|) ^ (α : ℝ)
  cont_time : ContinuousOn (Function.uncurry (timeDeriv T u)) (univ ×ˢ Icc 0 T)
  bdd_time : ∃ C, ∀ x, ∀ t ∈ Icc 0 T, |timeDeriv T u x t| ≤ C
  holder_time : ∃ H : ℝ≥0, ∀ x y : Euc n, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
    |timeDeriv T u x t - timeDeriv T u y s| ≤ (H : ℝ) * (‖x - y‖ + √|t - s|) ^ (α : ℝ)
  hasSpatialFDeriv : ∀ t ∈ Icc 0 T, ∀ x, DifferentiableAt ℝ (fun y ↦ u y t) x
  hasSpatialHess : ∀ t ∈ Icc 0 T, ∀ x : Euc n,
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z t) y) x
  hasTimeDeriv : ∀ x, ∀ t ∈ Icc 0 T, HasDerivWithinAt (u x) (timeDeriv T u x t) (Icc 0 T) t

/-! ## Section 2: Assumptions and the Newton Iteration -/

/-- Assumption 2 (`\ref{A2}` in `main_short.tex:454-466`). -/
structure AssumpA2 {n : ℕ} (H : Hamiltonian n) : Prop where
  smooth : ContDiff ℝ 3 (Function.uncurry H)
  local_C1_bound : ∀ R : ℝ, 0 < R → ∃ C ≥ 0, ∀ x p : Euc n, ‖p‖ < R →
    |H x p| ≤ C ∧ ‖fderiv ℝ (Function.uncurry H) (x, p)‖ ≤ C ∧
    ‖gradP H x p‖ ≤ C ∧ ‖fderiv ℝ (Function.uncurry (gradP H)) (x, p)‖ ≤ C ∧
    ‖hessPP H x p‖ ≤ C ∧ ‖fderiv ℝ (Function.uncurry (hessPP H)) (x, p)‖ ≤ C

/-- Classical `X_T` solution of `u_t + H(x, Du) - Δu = 0`, `u(·, 0) = g`. -/
structure IsClassicalHJBSol (n : ℕ) (T : ℝ) (α : ℝ≥0)
    (H : Hamiltonian n) (g : Euc n → ℝ) (u : ValueFn n) : Prop where
  mem_XT : IsParabolicC2Holder n T α u
  init : HasInitialTrace g u
  pde : ∀ x, ∀ t ∈ Icc 0 T,
    timeDeriv T u x t + H x (spatialGradVec u x t) - spatialLaplAt (fun y ↦ u y t) x = 0

/-- One step `v = T(u)` of Newton's method (Definition 1, Eq. (2.5)). -/
def IsNewtonStep (n : ℕ) (T : ℝ) (α : ℝ≥0)
    (H : Hamiltonian n) (g : Euc n → ℝ) (u v : ValueFn n) : Prop :=
  IsParabolicC2Holder n T α v ∧ HasInitialTrace g v ∧
    (∀ x, ∀ t ∈ Icc 0 T,
      timeDeriv T v x t + ⟪gradP H x (spatialGradVec u x t), spatialGradVec v x t⟫_ℝ -
        spatialLaplAt (fun y ↦ v y t) x +
        (H x (spatialGradVec u x t) -
          ⟪gradP H x (spatialGradVec u x t), spatialGradVec u x t⟫_ℝ) = 0)

/-- A Newton iteration sequence `{u^k}_{k ≥ 0}` starting from `u^0`. -/
def IsNewtonSeq (n : ℕ) (T : ℝ) (α : ℝ≥0)
    (H : Hamiltonian n) (g : Euc n → ℝ) (u : ℕ → ValueFn n) : Prop :=
  IsParabolicC2Holder n T α (u 0) ∧ ∀ k, IsNewtonStep n T α H g (u k) (u (k + 1))

/-! ## Section 4: Classical Policy Iteration -/

/-- Control representation Eq. (4.1): `H(x, p) = min_{a ∈ A} (c(x, a) + p · b(x, a))`. -/
structure ControlRep {n : ℕ} (A : Type*) [MetricSpace A] [CompactSpace A] [Nonempty A]
    (H : Hamiltonian n) (c : Euc n → A → ℝ) (b : Euc n → A → Euc n) : Prop where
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
    (u : ValueFn n) (a : Euc n → ℝ → A) : Prop :=
  ∀ (x : Euc n), ∀ t ∈ Icc 0 T, ∀ a' : A,
    c x (a x t) + ⟪spatialGradVec u x t, b x (a x t)⟫_ℝ ≤
      c x a' + ⟪spatialGradVec u x t, b x a'⟫_ℝ

/-- Policy evaluation for `0 < t < T`. The value solves `v_t + c(x, a) + Dv · b(x, a) - Δv = 0`. -/
def IsPolicyEvalSol (n : ℕ) (T : ℝ) (α : ℝ≥0) {A : Type*}
    (c : Euc n → A → ℝ) (b : Euc n → A → Euc n)
    (g : Euc n → ℝ) (a : Euc n → ℝ → A) (v : ValueFn n) : Prop :=
  IsParabolicC2Holder n T α v ∧ HasInitialTrace g v ∧
    (∀ x, ∀ t ∈ Ioo 0 T,
      timeDeriv T v x t + c x (a x t) +
        ⟪spatialGradVec v x t, b x (a x t)⟫_ℝ - spatialLaplAt (fun y ↦ v y t) x = 0)

/-- Classical Policy Iteration sequence (Definition 2). -/
def IsPolicyIterationSeq (n : ℕ) (T : ℝ) (α : ℝ≥0) {A : Type*}
    (c : Euc n → A → ℝ) (b : Euc n → A → Euc n)
    (g : Euc n → ℝ) (a : ℕ → Euc n → ℝ → A) (u : ℕ → ValueFn n) : Prop :=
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
def hessSymMat {n : ℕ} (u : ValueFn n) (x : Euc n) (t : ℝ) : SymMat n :=
  ⟨WithLp.toLp 2 fun ij ↦
      (spatialHessBilin u x t (EuclideanSpace.single ij.1 1) (EuclideanSpace.single ij.2 1) +
        spatialHessBilin u x t (EuclideanSpace.single ij.2 1) (EuclideanSpace.single ij.1 1)) / 2,
    fun i j ↦ by simp [add_comm]⟩

/-- A fully nonlinear operator acting on position, gradient and symmetric Hessian. -/
abbrev FNOperator (n : ℕ) := Euc n → Euc n → SymMat n → ℝ

/-- Uncurried version of `F(x, p, X)`. -/
def fnFlat {n : ℕ} (F : FNOperator n)
    (q : Euc n × Euc n × SymMat n) : ℝ := F q.1 q.2.1 q.2.2

/-- Momentum gradient `D_p F(x, p, X)`. -/
def gradPF {n : ℕ} (F : FNOperator n) (x p : Euc n) (X : SymMat n) : Euc n :=
  WithLp.toLp 2 fun i : Fin n ↦ partialDeriv i (fun q ↦ F x q X) p

/-- Matrix gradient `D_X F(x, p, X)` via Frobenius inner product. -/
def gradXF {n : ℕ} (F : FNOperator n) (x p : Euc n) (X : SymMat n) : SymMat n :=
  (InnerProductSpace.toDual ℝ (SymMat n)).symm (fderiv ℝ (fun Z ↦ F x p Z) X)

/-- Joint jet Hessian `D²_{(p,X)} F(x, p, X)`. -/
def hessJetF {n : ℕ} (F : FNOperator n) (x p : Euc n) (X : SymMat n) :
    (Euc n × SymMat n) →L[ℝ] (Euc n × SymMat n) →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (Function.uncurry (F x))) (p, X)

/-- Assumption 3 (`\ref{ass:fully-nonlinear}` in `main_short.tex:854-878`). -/
structure AssumpFN {n : ℕ} (F : FNOperator n) (lam Lam : ℝ) : Prop where
  lam_pos : 0 < lam
  lam_le_Lam : lam ≤ Lam
  smooth : ContDiff ℝ 3 (fnFlat F)
  local_C1_bound : ∀ R : ℝ, 0 < R → ∃ C ≥ 0, ∀ (x p : Euc n) (X : SymMat n),
    ‖p‖ < R → ‖X‖ < R →
      |F x p X| ≤ C ∧ ‖fderiv ℝ (fnFlat F) (x, p, X)‖ ≤ C ∧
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
    (F : FNOperator n) (g : Euc n → ℝ) (u : ValueFn n) : Prop where
  mem_XT : IsParabolicC2Holder n T α u
  init : HasInitialTrace g u
  pde : ∀ x, ∀ t ∈ Icc 0 T,
    timeDeriv T u x t + F x (spatialGradVec u x t) (hessSymMat u x t) = 0

/-- One fully nonlinear Newton step (Eq. (5.4), `eq:iter-F`). -/
def IsFNNewtonStep (n : ℕ) (T : ℝ) (α : ℝ≥0)
    (F : FNOperator n) (g : Euc n → ℝ) (u v : ValueFn n) : Prop :=
  IsParabolicC2Holder n T α v ∧ HasInitialTrace g v ∧
    (∀ x, ∀ t ∈ Icc 0 T,
      let p := spatialGradVec u x t
      let X := hessSymMat u x t
      timeDeriv T v x t + ⟪gradPF F x p X, spatialGradVec v x t⟫_ℝ +
        SymMat.frobInner (gradXF F x p X) (hessSymMat v x t) +
        (F x p X - ⟪gradPF F x p X, p⟫_ℝ - SymMat.frobInner (gradXF F x p X) X) = 0)

/-- A fully nonlinear Newton iteration sequence `{u^k}_{k ≥ 0}`. -/
def IsFNNewtonSeq (n : ℕ) (T : ℝ) (α : ℝ≥0)
    (F : FNOperator n) (g : Euc n → ℝ) (u : ℕ → ValueFn n) : Prop :=
  IsParabolicC2Holder n T α (u 0) ∧ ∀ k, IsFNNewtonStep n T α F g (u k) (u (k + 1))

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
  (∀ t ∈ Icc 0 T, ContDiff ℝ (s : ℕ) (fun x ↦ w x t)) ∧
    ∃ M, ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x, ∀ t ∈ Icc 0 T,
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
    ∃ t ∈ Icc 0 T, r = ‖spatialPartial α w x t‖})

/-- Smooth, compactly supported kernel of mass one with vanishing moments through order `r`. -/
structure SmoothingKernel (n r : ℕ) where
  fn : Euc n → ℝ
  smooth : ∀ k : ℕ, ContDiff ℝ (k : ℕ) fn
  compact_support : HasCompactSupport fn
  integral_eq_one : ∫ y : Euc n, fn y = 1
  vanishing_moments : ∀ α : MultiIndex n, 1 ≤ α.degree → α.degree ≤ r →
    ∫ y : Euc n, MultiIndex.monomial y.ofLp α * fn y = 0

/-- Convolution smoothing operator `(S_θ w)(x, t) = ∫ ρ(y) w(x - θ⁻¹ y, t) dy`. -/
def smoothOp {n r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : SmoothingKernel n r) (θ : ℝ) (w : Euc n → ℝ → F) (x : Euc n) (t : ℝ) : F :=
  ∫ y : Euc n, K.fn y • w (x - θ⁻¹ • y) t

/-- Trace-preserving smoothed iterate `ũ = g + S_θ (u - g)`. -/
def smoothedIterate {n Nstar : ℕ} (K : SmoothingKernel n Nstar) (θ : ℝ)
    (g : Euc n → ℝ) (u : ValueFn n) (x : Euc n) (t : ℝ) : ℝ :=
  g x + smoothOp K θ (fun y s ↦ u y s - g y) x t

/-- Bounded classical parabolic solution on `ℝⁿ × [0, T]`. -/
structure IsClassicalParabolicSol (n : ℕ) (T : ℝ) (h : ValueFn n) : Prop where
  cont : ContinuousOn (Function.uncurry h) (univ ×ˢ Icc 0 T)
  spatial_bd : HasBoundedSpatialDerivs n T 2 h
  diff_time : ∀ x, ∀ t ∈ Ioc 0 T, HasDerivWithinAt (h x) (timeDeriv T h x t) (Icc 0 T) t

/-- Classical solution of `h_t + b · Dh - ε Δh = f`, `h(·, 0) = 0`. -/
structure SolvesViscousLin (n : ℕ) (T ε : ℝ) (b : Euc n → ℝ → Euc n)
    (f h : ValueFn n) : Prop where
  classical : IsClassicalParabolicSol n T h
  init_zero : HasInitialTrace 0 h
  eq_pde : ∀ x, ∀ t ∈ Ioc 0 T,
    timeDeriv T h x t + ⟪b x t, spatialGradVec h x t⟫_ℝ -
      ε * spatialLaplAt (fun y ↦ h y t) x = f x t

/-- Local `C_b^s` smoothness of `H(x, p)` on `ℝⁿ × B(0, R)` for all `R ≥ 0`. -/
def HamLocalSmooth (n s : ℕ) (H : Hamiltonian n) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ,
    0 ≤ M ∧ ContDiff ℝ (s : ℕ) (Function.uncurry H) ∧
      ∀ (α β : MultiIndex n), α.degree + β.degree ≤ s →
        ∀ x p : Euc n, ‖p‖ ≤ R → |jointPartial H α β x p| ≤ M

/-- Nonlinear viscous HJ residual `f_ε[u] = u_t + H(x, Du) - ε Δu`. -/
def viscousResidual {n : ℕ} (T ε : ℝ) (H : Hamiltonian n) (u : ValueFn n) (x : Euc n) (t : ℝ) : ℝ :=
  timeDeriv T u x t + H x (spatialGradVec u x t) - ε * spatialLaplAt (fun y ↦ u y t) x

/-- Iterated time derivative within `[0, T]`. -/
def iterTimeDeriv {n : ℕ} (T : ℝ) : ℕ → (ValueFn n) → ValueFn n
  | 0, u => u
  | j + 1, u => timeDeriv T (iterTimeDeriv T j u)

/-- Isotropic space-time regularity `u ∈ C_b^k(ℝⁿ × [0, T])`. -/
structure IsotropicCb (n : ℕ) (T : ℝ) (k : ℕ) (u : ValueFn n) : Prop where
  spatial_cb : ∀ j ≤ k, HasContBoundedSpatialDerivs n T (k - j) (iterTimeDeriv T j u)
  diff_time : ∀ j < k, ∀ x, ∀ t ∈ Icc 0 T,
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

/-- Periodic spatial slices and continuous derivatives on `𝕋ⁿ × [0, T]`.
At each endpoint the time derivative is taken within the interval. -/
structure SmoothPeriodic (n : ℕ) (T : ℝ) (v : ValueFn n) : Prop where
  periodic : ∀ t ∈ Icc 0 T, IsPeriodic2Pi (fun x ↦ v x t)
  cont : ContinuousOn (Function.uncurry v) (univ ×ˢ Icc 0 T)
  hasDerivWithinAt_time : ∀ x, ∀ t ∈ Icc 0 T, HasDerivWithinAt (v x) (timeDeriv T v x t) (Icc 0 T) t
  cont_timeDeriv : ContinuousOn (Function.uncurry (timeDeriv T v)) (univ ×ˢ Icc 0 T)
  spatial_contDiff : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun x ↦ v x t)
  cont_grad : ContinuousOn (Function.uncurry (spatialGradVec v)) (univ ×ˢ Icc 0 T)
  cont_hess_diag : ∀ i : Fin n, ContinuousOn (fun q : Euc n × ℝ ↦
    partialDeriv i (partialDeriv i (fun z ↦ v z q.2)) q.1) (univ ×ˢ Icc 0 T)

/-- Squared `L²(𝕋ⁿ)` norm. -/
def torusL2Sq (n : ℕ) (f : Euc n → ℝ) : ℝ := ∫ x, (f (toEuc x)) ^ 2 ∂(torusMeasure n)

/-- Squared gradient `L²(𝕋ⁿ)` norm. -/
def torusGradL2Sq (n : ℕ) (f : Euc n → ℝ) : ℝ :=
  ∫ x, ∑ i : Fin n, (partialDeriv i f (toEuc x)) ^ 2 ∂(torusMeasure n)

/-- Space-time `L²(Q_T)` norm. -/
def slabL2Norm (n : ℕ) (T : ℝ) (F : ValueFn n) : ℝ :=
  √(∫ t in (0 : ℝ)..T, torusL2Sq n (fun x ↦ F x t))

/-- Parabolic energy norm `‖z‖_{E(Q_T)}` from `eq:pinn-energy-norm`. -/
def energyNorm (n : ℕ) (T : ℝ) (z : ValueFn n) : ℝ :=
  √(sSup ((fun t ↦ torusL2Sq n (fun x ↦ z x t)) '' Icc 0 T) +
    ∫ t in (0 : ℝ)..T, torusGradL2Sq n (fun x ↦ z x t))

/-- Global bounded-derivative hypotheses on `H` in `eq:pinn-bounded-H`. -/
structure PinnHamBound {n : ℕ} (H : Hamiltonian n) (M₁ M₂ : ℝ) : Prop where
  M₁_nonneg : 0 ≤ M₁
  M₂_nonneg : 0 ≤ M₂
  smooth_p : ∀ x : Euc n, ContDiff ℝ 2 (H x)
  cont : Continuous (Function.uncurry H)
  cont_gradP : Continuous (Function.uncurry (gradP H))
  gradP_bound : ∀ x p, ‖gradP H x p‖ ≤ M₁
  hessPP_bound : ∀ x p : Euc n, ‖hessPP H x p‖ ≤ M₂

/-- Explicit energy stability constant `C(T, B) = √2 exp((1 + B²) T / 2)`
(proof of `lem:pinn-linear-energy` in `main_short.tex`). -/
def pinnEnergyConst (T B : ℝ) : ℝ := √2 * Real.exp ((1 + B ^ 2) * T / 2)

/-- Unit-viscosity HJ residual `f[v] = v_t + H(x, Dv) - Δv`. -/
def pinnResidual {n : ℕ} (T : ℝ) (H : Hamiltonian n) (v : ValueFn n) (x : Euc n) (t : ℝ) : ℝ :=
  timeDeriv T v x t + H x (spatialGradVec v x t) - spatialLaplAt (fun y ↦ v y t) x

/-- Linearized PINN step residual `ρ_k = h_t + D_p H(x, Dû) · Dh - Δh + f[û]`. -/
def pinnLinearResidual {n : ℕ} (T : ℝ) (H : Hamiltonian n)
    (uHat h : ValueFn n) (x : Euc n) (t : ℝ) : ℝ :=
  timeDeriv T h x t + ⟪gradP H x (spatialGradVec uHat x t), spatialGradVec h x t⟫_ℝ -
    spatialLaplAt (fun y ↦ h y t) x + pinnResidual T H uHat x t

/-- Deterministic PINN residual indicator `C_{k+1} = ‖ρ_k‖_{L²} + (M₂/2) ‖|Dh|²‖_{L²}`. -/
def pinnCertificate {n : ℕ} (H : Hamiltonian n) (M₂ T : ℝ)
    (uHat h : ValueFn n) : ℝ :=
  slabL2Norm n T (pinnLinearResidual T H uHat h) +
    (M₂ / 2) * slabL2Norm n T (fun x t ↦ ‖spatialGradVec h x t‖ ^ 2)

/-! ## Main results shared by both manuscripts -/

/-- **Theorem 3.1** (`thm:main1`). Newton iterates converge geometrically in `L^∞`.
The constant depends only on `T` and the global bound `M₁` on `‖D_p H‖`. -/
theorem theorem_3_1_global_Linfty_convergence
    {T M₁ : ℝ} (hT : 0 < T) (hM₁ : 0 ≤ M₁) :
    ∃ C_T : ℝ, 0 < C_T ∧ ∀ {n : ℕ} {α : ℝ≥0}, 0 < α → α < 1 →
      ∀ {H : Hamiltonian n}, AssumpA2 H → (∀ x p, ‖gradP H x p‖ ≤ M₁) →
      ∀ {g : Euc n → ℝ}, IsInitC2Alpha n α g →
      ∀ {u : ValueFn n}, IsClassicalHJBSol n T α H g u →
      ∀ {uSeq : ℕ → ValueFn n}, IsNewtonSeq n T α H g uSeq → HasInitialTrace g (uSeq 0) →
      ∀ k : ℕ, 1 ≤ k → spatialSupNorm n T (uSeq k - u) ≤
        C_T * gradSupNorm n T (uSeq 0 - u) * (2 : ℝ) ^ (-(k : ℤ)) := by
  sorry

/-- **Theorem 3.2** (`thm:main2`). Newton's method converges locally quadratically
in the parabolic Hölder norm `parabolicC2Norm`. -/
theorem theorem_3_2_local_quadratic_convergence
    {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {H : Hamiltonian n} (hH : AssumpA2 H) {g : Euc n → ℝ} (hg : IsInitC2Alpha n α g)
    {u : ValueFn n} (hu : IsClassicalHJBSol n T α H g u) :
    ∃ C_star δ₀ : ℝ, 0 < C_star ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧ C_star * δ₀ ≤ 1 / 2 ∧
      ∀ {uSeq : ℕ → ValueFn n}, IsNewtonSeq n T α H g uSeq → HasInitialTrace g (uSeq 0) →
        let e (k : ℕ) := parabolicC2Norm n T α (uSeq k - u)
        e 0 ≤ δ₀ →
        (∀ k : ℕ, e (k + 1) ≤ C_star * (e k) ^ 2) ∧
        (∀ k : ℕ, e k ≤ C_star⁻¹ * (C_star * e 0) ^ (2 ^ k)) := by
  sorry

/-- **Corollary 4.2** (`cor:policy-convergence`). An evaluated policy extends to a sequence.
Its values agree on the slab with every Newton sequence from the same starting value.
The global constant depends only on `T` and a bound `M₁` for `D_p H` or the control drift. -/
theorem corollary_4_2_policy_convergence
    {T M₁ : ℝ} (hT : 0 < T) (hM₁ : 0 ≤ M₁) :
    ∃ C_T : ℝ, 0 < C_T ∧ ∀ {n : ℕ} {α : ℝ≥0}, 0 < α → α < 1 →
      ∀ {A : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
        {H : Hamiltonian n}, AssumpA2 H →
      ∀ {c : Euc n → A → ℝ} {b : Euc n → A → Euc n}, ControlRep A H c b →
      ∀ {g : Euc n → ℝ}, IsInitC2Alpha n α g →
      ∀ {u_sol : ValueFn n}, IsClassicalHJBSol n T α H g u_sol →
      (∀ {a₀ : Euc n → ℝ → A} {u₀ : ValueFn n}, IsPolicyEvalSol n T α c b g a₀ u₀ →
        ∃ (a : ℕ → Euc n → ℝ → A) (u : ℕ → ValueFn n),
          a 0 = a₀ ∧ u 0 = u₀ ∧ IsPolicyIterationSeq n T α c b g a u) ∧
      ∃ δ₀ C_star : ℝ, 0 < δ₀ ∧ 0 < C_star ∧ δ₀ ≤ 1 ∧ C_star * δ₀ ≤ 1 / 2 ∧
        ∀ {a : ℕ → Euc n → ℝ → A} {u : ℕ → ValueFn n},
          IsPolicyIterationSeq n T α c b g a u →
          IsNewtonSeq n T α H g u ∧
          (∀ {v : ℕ → ValueFn n}, IsNewtonSeq n T α H g v →
            (∀ x, ∀ t ∈ Icc 0 T, v 0 x t = u 0 x t) →
            ∀ k x, ∀ t ∈ Icc 0 T, v k x t = u k x t) ∧
          (((∀ x p, ‖gradP H x p‖ ≤ M₁) ∨ (∀ x a, ‖b x a‖ ≤ M₁)) →
            ∀ k : ℕ, 1 ≤ k → spatialSupNorm n T (u k - u_sol) ≤
              C_T * gradSupNorm n T (u 0 - u_sol) * (2 : ℝ) ^ (-(k : ℤ))) ∧
          (let e (k : ℕ) := parabolicC2Norm n T α (u k - u_sol)
           e 0 ≤ δ₀ →
           (∀ k : ℕ, e (k + 1) ≤ C_star * (e k) ^ 2) ∧
           (∀ k : ℕ, e k ≤ C_star⁻¹ * (C_star * e 0) ^ (2 ^ k))) := by
  sorry

/-- **Theorem 5.1** (`thm:main3`). Newton's method converges locally quadratically
for uniformly parabolic fully nonlinear equations. -/
theorem theorem_5_1_fully_nonlinear_local_quadratic
    {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {F : FNOperator n} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    {g : Euc n → ℝ} (hg : IsInitC2Alpha n α g)
    {u : ValueFn n} (hu : IsClassicalFNSol n T α F g u) :
    ∃ C_star δ₀ : ℝ, 0 < C_star ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧ C_star * δ₀ ≤ 1 / 2 ∧
      ∀ {uSeq : ℕ → ValueFn n}, IsFNNewtonSeq n T α F g uSeq → HasInitialTrace g (uSeq 0) →
        let e (k : ℕ) := parabolicC2Norm n T α (uSeq k - u)
        e 0 ≤ δ₀ →
        ∀ k : ℕ, e (k + 1) ≤ C_star * (e k) ^ 2 ∧
          e k ≤ C_star⁻¹ * (C_star * e 0) ^ (2 ^ k) := by
  sorry

/-- **Theorem 6.1** (`thm:criterion-new`) follows the version submitted for publication.
It slightly strengthens the statement in arXiv:2611.15678v2. Given a common bound `Λ` on
mixed derivatives through order `m + 6`, the Nash--Moser threshold and error constant
are uniform over all admissible initial guesses, their traces and viscosities. -/
theorem theorem_6_1_nash_moser_criterion {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ∃ a χ : ℝ, 1 < a ∧ a < 2 ∧ 1 < χ ∧ χ < 2 ∧
      ∀ (n m Nstar : ℕ), 1 ≤ m → m + 3 ≤ Nstar →
        ∀ (K : SmoothingKernel n Nstar) {T : ℝ}, 0 < T →
        ∀ (H : Hamiltonian n), HamLocalSmooth n (m + 6) H →
        ∀ Λ : ℝ, 0 ≤ Λ → ∃ Θ_star C : ℝ, 2 ≤ Θ_star ∧ 0 < C ∧
          ∀ (g : Euc n → ℝ) (u0 : ValueFn n),
            IsotropicCb n T (m + 6) u0 → HasInitialTrace g u0 →
            (∀ j ≤ m + 6, spatialNorm n T (m + 6 - j) (iterTimeDeriv T j u0) ≤ Λ) →
          ∀ {ε θ₀ : ℝ}, 0 < ε → ε ≤ 1 → Θ_star ≤ θ₀ → θ₀ ^ (-μ) ≤ ε →
            spatialNorm n T m (viscousResidual T ε H u0) ≤ θ₀ ^ (-a) →
            let steps (w : ℕ → ValueFn n) : Prop :=
              ∀ k : ℕ,
                let θ := θ₀ ^ (χ ^ k)
                let v := smoothedIterate K θ g (w k)
                SolvesViscousLin n T ε (fun x t ↦ gradP H x (spatialGradVec v x t))
                  (-smoothOp K θ (viscousResidual T ε H (w k))) (w (k + 1) - w k)
            ∃ (uSeq : ℕ → ValueFn n) (u : ValueFn n),
              uSeq 0 = u0 ∧
              (∀ k : ℕ, IsClassicalParabolicSol n T (uSeq k) ∧ HasInitialTrace g (uSeq k) ∧
                HasContBoundedSpatialDerivs n T (m + 4) (uSeq k) ∧
                (∀ x : Euc n, HasDerivWithinAt (uSeq k x) (timeDeriv T (uSeq k) x 0) (Icc 0 T) 0) ∧
                HasContBoundedSpatialDerivs n T (m + 3) (viscousResidual T ε H (uSeq k))) ∧
              steps uSeq ∧
              (∀ uSeq' : ℕ → ValueFn n, uSeq' 0 = u0 → steps uSeq' →
                ∀ k x, ∀ t ∈ Icc 0 T, uSeq' k x t = uSeq k x t) ∧
              (∀ k : ℕ, spatialNorm n T m (viscousResidual T ε H (uSeq k)) ≤
                θ₀ ^ (-a * χ ^ k)) ∧
              IsClassicalParabolicSol n T u ∧
              HasContBoundedSpatialDerivs n T (m + 1) u ∧ HasInitialTrace g u ∧
              (∀ x, ∀ t ∈ Ioc 0 T, viscousResidual T ε H u x t = 0) ∧
              (∀ k : ℕ, spatialNorm n T (m + 1) (uSeq k - u) ≤
                C * (θ₀ ^ (1 - a)) ^ (χ ^ k)) := by
  sorry

/-- **Theorem 7.4** (`thm:pinn-aposteriori`). The PINN residual indicator bounds the energy
error after an inexact Newton correction on the torus. -/
theorem theorem_7_4_pinn_aposteriori
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {H : Hamiltonian n} {M₁ M₂ : ℝ}
    (hH : PinnHamBound H M₁ M₂) {g : Euc n → ℝ} {u uHat h : ValueFn n}
    (hu : SmoothPeriodic n T u) (huHat : SmoothPeriodic n T uHat) (hh : SmoothPeriodic n T h)
    (hu_init : HasInitialTrace g u) (huHat_init : HasInitialTrace g uHat)
    (hh_init : HasInitialTrace 0 h)
    (hu_pde : ∀ x, ∀ t ∈ Icc 0 T, pinnResidual T H u x t = 0) :
    energyNorm n T (uHat + h - u) ≤ pinnEnergyConst T M₁ * pinnCertificate H M₂ T uHat h := by
  sorry

end NewtonViscousHJ
