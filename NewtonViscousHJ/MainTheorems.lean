/-
Copyright (c) 2026 Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang
-/
module

public import NewtonViscousHJ.Spec.Definitions

import all NewtonViscousHJ.Bridge
import all NewtonViscousHJ.Proofs.PolicyIteration

/-!
# Main Theorems (Proof-Bearing Counterpart of `Challenge.lean`)

This module proves the six statements in `Challenge.lean` and the supporting results
from Sections 2--7. The proofs use `NewtonViscousHJ.Bridge` to connect the specification
to the development in `NewtonViscousHJ.Proofs.*`.
-/

public section

noncomputable section

namespace NewtonViscousHJ

open Filter Finset MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff InnerProductSpace NNReal Real

open NewtonViscousHJ.Bridge

/-! ## Main results and supporting results from Sections 2--7 -/

/-- **Remark 2** (`\ref{truncatedham}`, `main_short.tex:467-481`): smooth `p`-cutoff modification
satisfying `ModifiedHam` and agreeing with `H` on `‖p‖ ≤ 2 C₀ + 1`. -/
theorem remark_2_modifiedHam {n : ℕ} {H : Euc n → Euc n → ℝ}
    (hH : AssumpA2 H) (C₀ : ℝ) :
    ∃ H_mod : Euc n → Euc n → ℝ,
      ModifiedHam H_mod ∧ ∀ x p : Euc n, ‖p‖ ≤ 2 * C₀ + 1 → H_mod x p = H x p := by
  obtain ⟨H_mod, hmod, heq⟩ :=
    Papers.newton_viscous_hj_short.exists_modifiedHam_of_assumpA2 ((assumpA2_iff H).mp hH) C₀
  exact ⟨H_mod, (modifiedHam_iff H_mod).mpr hmod, heq⟩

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
  let v := Papers.newton_viscous_hj_short.newtonStep hα₀ hα₁
    ((assumpA2_iff H).mp hH) (toInitSpace hg) (toXT hT hu)
  refine ⟨xtToFun v, newtonStep_to_isNewtonStep hα₀ hα₁ hH hg hu, fun v' hv' x t ht ↦ ?_⟩
  have huniq := toXT_newtonStep_eq (hT := hT) hα₀ hα₁ hH hg hu hv'
  rw [← xtToFun_toXT_eq_on (hT := hT) hv'.1 x ht, huniq]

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
  dsimp only [Pi.sub_def]
  obtain ⟨C_T, hCT, hmain⟩ :=
    Papers.newton_viscous_hj_short.theorem_3_1_global_Linfty_convergence hT hM₁
  refine ⟨C_T, hCT, fun {n} {α} hα₀ hα₁ {H} hH hDp {g} hg {u} hu {uSeq} hseq hinit k hk ↦ ?_⟩
  have ⟨hall, heq_seq⟩ := isNewtonSeq_toXT (hT := hT) hα₀ hα₁ hH hg hseq
  have hDp' : ∀ x p : Euc n, ‖Papers.newton_viscous_hj_short.gradP H x p‖ ≤ M₁ := fun x p ↦ by
    rw [← gradP_eq]; exact hDp x p
  have hbd := hmain hα₀ hα₁ ((assumpA2_iff H).mp hH) hDp'
    (isClassicalHJBSol_toXT (hT := hT) hg hu)
    (spatialTrace_toXT_eq (hT := hT) hg hseq.1 hinit) k hk
  have hlhs : spatialSupNorm n T (fun x t ↦ uSeq k x t - u x t) =
      Papers.newton_viscous_hj_short.spatialSupNorm
        (Papers.newton_viscous_hj_short.newtonSeq hα₀ hα₁ ((assumpA2_iff H).mp hH)
          (toInitSpace hg) (toXT hT hseq.1) k - toXT hT hu.mem_XT) := by
    rw [← heq_seq k (hall k), ← toXT_sub (hall k) hu.mem_XT (isParabolicC2Holder_sub (hT := hT)
      (hall k) hu.mem_XT), ← spatialSupNorm_xtToFun]
    simp only [spatialSupNorm, slabSupNorm]
    congr 1; congr 1; ext q; constructor
    · rintro ⟨x, t, ht, rfl⟩
      exact ⟨x, t, ht, by rw [xtToFun_toXT_eq_on _ x ht]⟩
    · rintro ⟨x, t, ht, rfl⟩
      exact ⟨x, t, ht, by rw [xtToFun_toXT_eq_on _ x ht]⟩
  have hrhs : gradSupNorm n T (fun x t ↦ uSeq 0 x t - u x t) =
      Papers.newton_viscous_hj_short.gradSupNorm (toXT hT hseq.1 - toXT hT hu.mem_XT) := by
    rw [← toXT_sub hseq.1 hu.mem_XT (isParabolicC2Holder_sub (hT := hT) hseq.1 hu.mem_XT),
      ← gradSupNorm_xtToFun]
    simp only [gradSupNorm, slabSupNorm]
    congr 1; congr 1; ext q; constructor
    · rintro ⟨x, t, ht, rfl⟩
      refine ⟨x, t, ht, ?_⟩
      congr 1; ext i; simp only [spatialGradVec, partialDeriv]
      rw [show (fun y ↦ uSeq 0 y t - u y t) =
        fun y ↦ xtToFun (toXT hT (isParabolicC2Holder_sub (hT := hT) hseq.1 hu.mem_XT)) y t from
        funext fun y ↦ (xtToFun_toXT_eq_on (hT := hT)
          (isParabolicC2Holder_sub (hT := hT) hseq.1 hu.mem_XT) y ht).symm]
    · rintro ⟨x, t, ht, rfl⟩
      refine ⟨x, t, ht, ?_⟩
      congr 1; ext i; simp only [spatialGradVec, partialDeriv]
      rw [show (fun y ↦ uSeq 0 y t - u y t) =
        fun y ↦ xtToFun (toXT hT (isParabolicC2Holder_sub (hT := hT) hseq.1 hu.mem_XT)) y t from
        funext fun y ↦ (xtToFun_toXT_eq_on (hT := hT)
          (isParabolicC2Holder_sub (hT := hT) hseq.1 hu.mem_XT) y ht).symm]
  rw [hlhs, hrhs]; exact hbd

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
  obtain ⟨M₁, hM₁, hDp⟩ := hH.gradP_C1_bound
  obtain ⟨C_T, hCT, hmain⟩ := theorem_3_1_global_Linfty_convergence hT hM₁
  exact ⟨C_T, hCT, hmain hα₀ hα₁ hH.toAssumpA2 (fun x p ↦ (hDp x p).1) hg hu hseq hinit⟩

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
  dsimp only [Pi.sub_def]
  obtain ⟨δ₀, C_star, hδ, hC, hδ₁, hCδ, hmain⟩ :=
    Papers.newton_viscous_hj_short.theorem_3_2_local_quadratic_convergence_paperNorm
      hT hα₀ hα₁ ((assumpA2_iff H).mp hH) (isClassicalHJBSol_toXT (hT := hT) hg hu)
  refine ⟨C_star, δ₀, hC, hδ, hδ₁, hCδ, fun {uSeq} hseq hinit hsmall ↦ ?_⟩
  have ⟨hall, heq_seq⟩ := isNewtonSeq_toXT (hT := hT) hα₀ hα₁ hH hg hseq
  have hnorm : ∀ k, parabolicC2Norm n T α (fun x t ↦ uSeq k x t - u x t) =
      Papers.newton_viscous_hj_short.paperXTNorm
        (Papers.newton_viscous_hj_short.newtonSeq hα₀ hα₁ ((assumpA2_iff H).mp hH)
          (toInitSpace hg) (toXT hT hseq.1) k - toXT hT hu.mem_XT) := fun k ↦ by
    rw [parabolicC2Norm_eq_paperXTNorm (hT := hT) (isParabolicC2Holder_sub (hT := hT)
      (hall k) hu.mem_XT), toXT_sub (hall k) hu.mem_XT, heq_seq k (hall k)]
  have hres := hmain (spatialTrace_toXT_eq (hT := hT) hg hseq.1 hinit)
    (by simpa only [hnorm 0, Papers.newton_viscous_hj_short.newtonSeq_zero] using hsmall)
  exact ⟨fun k ↦ by simpa only [hnorm] using hres.1 k,
    fun k ↦ by simpa only [hnorm, Papers.newton_viscous_hj_short.newtonSeq_zero] using hres.2 k⟩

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
  have hrep' := (controlRep_iff H c b).mp hrep
  have henv := Papers.newton_viscous_hj_short.control_envelope_identity hrep' (hdiff x t ht)
    (a_star := a_next x t) (hmin x t ht)
  rw [gradP_eq, henv.2, henv.1]

/-- **Lemma 4.1** (`main_short.tex:770-806`): classical policy iteration coincides with Newton's
method at every step. -/
theorem lemma_4_1_policy_eq_newton
    {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (_hα₀ : 0 < α) (_hα₁ : α < 1)
    {A : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H)
    {c : Euc n → A → ℝ} {b : Euc n → A → Euc n} (hrep : ControlRep A H c b)
    {g : Euc n → ℝ} (_hg : IsInitC2Alpha n α g)
    {a : ℕ → Euc n → ℝ → A} {u : ℕ → Euc n → ℝ → ℝ}
    (hpol : IsPolicyIterationSeq n T α c b g a u) :
    (∀ (k : ℕ) (x : Euc n), ∀ t ∈ Icc (0 : ℝ) T, ∀ q : Euc n,
      (H x (spatialGradVec (u k) x t) -
          ⟪gradP H x (spatialGradVec (u k) x t), spatialGradVec (u k) x t⟫_ℝ) +
        ⟪gradP H x (spatialGradVec (u k) x t), q⟫_ℝ =
      c x (a (k + 1) x t) + ⟪b x (a (k + 1) x t), q⟫_ℝ) ∧
    IsNewtonSeq n T α H g u := by
  have hcoeff : ∀ (k : ℕ) (x : Euc n), ∀ t ∈ Icc (0 : ℝ) T, ∀ q : Euc n,
      (H x (spatialGradVec (u k) x t) -
          ⟪gradP H x (spatialGradVec (u k) x t), spatialGradVec (u k) x t⟫_ℝ) +
        ⟪gradP H x (spatialGradVec (u k) x t), q⟫_ℝ =
      c x (a (k + 1) x t) + ⟪b x (a (k + 1) x t), q⟫_ℝ := fun k x t ht q ↦ by
    have hdiff : ∀ x' : Euc n, ∀ t' ∈ Icc (0 : ℝ) T,
        DifferentiableAt ℝ (H x') (spatialGradVec (u k) x' t') := fun x' t' _ ↦
      ((hH.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)) _
    exact lemma_4_1_step_coeff_eq hrep hdiff (hpol.2 k) x t ht q
  refine ⟨hcoeff, (hpol.1 0).1, fun k ↦ ?_⟩
  refine isNewtonStep_of_interior hT hH (hpol.1 k).1 (hpol.1 (k + 1)).1
    (hpol.1 (k + 1)).2.1 ?_
  intro x t ht
  have hc := hcoeff k x t (Ioo_subset_Icc_self ht) (spatialGradVec (u (k + 1)) x t)
  rw [real_inner_comm (spatialGradVec (u (k + 1)) x t) (b x (a (k + 1) x t))] at hc
  linarith [(hpol.1 (k + 1)).2.2 x t ht, hc]

/-- Extend an evaluated policy by choosing minimizing actions and solving the corresponding
Newton problems. Only the initial evaluation has to be supplied. -/
private lemma policyIteration_exists
    {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {A : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H)
    {c : Euc n → A → ℝ} {b : Euc n → A → Euc n} (hrep : ControlRep A H c b)
    {g : Euc n → ℝ} (hg : IsInitC2Alpha n α g)
    {a₀ : Euc n → ℝ → A} {u₀ : Euc n → ℝ → ℝ} (hi : IsPolicyEvalSol n T α c b g a₀ u₀) :
    ∃ (a : ℕ → Euc n → ℝ → A) (u : ℕ → Euc n → ℝ → ℝ),
      a 0 = a₀ ∧ u 0 = u₀ ∧ IsPolicyIterationSeq n T α c b g a u := by
  let V := {v : Euc n → ℝ → ℝ // IsParabolicC2Holder n T α v}
  choose step hstep using fun v : V ↦
    remark_3_newtonStep_exists_unique hT hα₀ hα₁ hH hg v.property
  let seq : ℕ → V := Nat.rec ⟨u₀, hi.1⟩ fun _ v ↦ ⟨step v, (hstep v).1.1⟩
  let u := fun k ↦ (seq k).val
  have hn : ∀ k, IsNewtonStep n T α H g (u k) (u (k + 1)) := fun k ↦ (hstep (seq k)).1
  choose sel hsel using fun x p ↦ (hrep.inf_eq x p).2
  let a : ℕ → Euc n → ℝ → A
    | 0 => a₀
    | k + 1 => fun x t ↦ sel x (spatialGradVec (u k) x t)
  have hmin : ∀ k, IsMinimizingSelector T c b (u k) (a (k + 1)) := by
    intro k x t _ a'
    exact (hsel x (spatialGradVec (u k) x t)).symm.le.trans ((hrep.inf_eq x _).1 a')
  refine ⟨a, u, rfl, rfl, ?_, hmin⟩
  rintro (_ | k)
  · exact hi
  refine ⟨(hn k).1, (hn k).2.1, ?_⟩
  intro x t ht
  have hdiff : ∀ y : Euc n, ∀ s ∈ Icc (0 : ℝ) T,
      DifferentiableAt ℝ (H y) (spatialGradVec (u k) y s) := fun y s _ ↦
    ((hH.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)) _
  have ht' := Ioo_subset_Icc_self ht
  have hc := lemma_4_1_step_coeff_eq hrep hdiff (hmin k) x t ht' (spatialGradVec (u (k + 1)) x t)
  rw [real_inner_comm (spatialGradVec (u (k + 1)) x t) (b x (a (k + 1) x t))] at hc
  linarith [(hn k).2.2 x t ht', hc]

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
  obtain ⟨C_T, hCT, hglob⟩ := theorem_3_1_global_Linfty_convergence hT hM₁
  refine ⟨C_T, hCT, ?_⟩
  intro n α hα₀ hα₁ A _ _ _ H hH c b hrep g hg u_sol hu_sol
  obtain ⟨C_star, δ₀, hCs, hδ₀, hδ₁, hCδ, hloc⟩ :=
    theorem_3_2_local_quadratic_convergence hT hα₀ hα₁ hH hg hu_sol
  refine ⟨fun {_ _} hi ↦ policyIteration_exists hT hα₀ hα₁ hH hrep hg hi,
    δ₀, C_star, hδ₀, hCs, hδ₁, hCδ, ?_⟩
  intro a u hpol
  have hnewt := (lemma_4_1_policy_eq_newton hT hα₀ hα₁ hH hrep hg hpol).2
  refine ⟨hnewt, ?_, ?_, hloc hnewt (hpol.1 0).2.1⟩
  · intro v hv hinit k
    induction k with
    | zero => exact hinit
    | succ k ih =>
      have hstep : IsNewtonStep n T α H g (u k) (v (k + 1)) := by
        obtain ⟨hreg, hi, heq⟩ := hv.2 k
        refine ⟨hreg, hi, ?_⟩
        intro x t ht
        have hgrad : spatialGradVec (v k) x t = spatialGradVec (u k) x t := by
          unfold spatialGradVec
          rw [show (fun y ↦ v k y t) = (fun y ↦ u k y t) from funext (fun y ↦ ih y t ht)]
        simpa only [hgrad] using heq x t ht
      obtain ⟨w, _, huniq⟩ :=
        remark_3_newtonStep_exists_unique hT hα₀ hα₁ hH hg (hpol.1 k).1
      exact fun x t ht ↦ (huniq _ hstep x t ht).trans (huniq _ (hnewt.2 k) x t ht).symm
  · intro hbound
    refine hglob hα₀ hα₁ hH ?_ hg hu_sol hnewt (hpol.1 0).2.1
    rcases hbound with hDp | hb
    · exact hDp
    intro x p
    rw [gradP_eq]
    exact Papers.newton_viscous_hj_short.ControlRep.norm_gradP_le
      ((controlRep_iff H c b).mp hrep) hb
      (fun y ↦ (hH.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num))
      x p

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
  dsimp only [Pi.sub_def]
  obtain ⟨C_paper, δ_paper, hC, hδ, hmain⟩ :=
    Papers.newton_viscous_hj_short.theorem_5_1_fully_nonlinear_local_quadratic_paperNorm
      hT hα₀ hα₁ ((assumpFN_iff F lam Lam).mp hF) (isClassicalFNSol_toXT (hT := hT) hg hu)
  let δ₀ := min δ_paper (min 1 ((1 / 2) / C_paper))
  have hδ₀ : 0 < δ₀ := lt_min hδ (lt_min zero_lt_one (by positivity))
  have hδ₁ : δ₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hCδ : C_paper * δ₀ ≤ 1 / 2 :=
    (le_div_iff₀' hC).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨C_paper, δ₀, hC, hδ₀, hδ₁, hCδ, fun {uSeq} hseq _hinit hsmall k ↦ ?_⟩
  have ⟨hall, heq_seq⟩ := isFNNewtonSeq_toXT (hT := hT) hα₀ hα₁ hF hg hseq
  have hnorm : ∀ j, parabolicC2Norm n T α (fun x t ↦ uSeq j x t - u x t) =
      Papers.newton_viscous_hj_short.paperXTNorm
        (Papers.newton_viscous_hj_short.fnNewtonSeq hα₀ hα₁ ((assumpFN_iff F lam Lam).mp hF)
          (toInitSpace hg) (toXT hT hseq.1) j - toXT hT hu.mem_XT) := fun j ↦ by
    rw [parabolicC2Norm_eq_paperXTNorm (hT := hT) (isParabolicC2Holder_sub (hT := hT)
      (hall j) hu.mem_XT), toXT_sub (hall j) hu.mem_XT, heq_seq j (hall j)]
  have hres := hmain (toXT hT hseq.1)
    (by
      rw [← Papers.newton_viscous_hj_short.fnNewtonSeq_zero hα₀ hα₁
        ((assumpFN_iff F lam Lam).mp hF) (toInitSpace hg) (toXT hT hseq.1), ← hnorm 0]
      exact hsmall.trans (min_le_left _ _)) k
  rw [hnorm (k + 1), hnorm k, hnorm 0,
    Papers.newton_viscous_hj_short.fnNewtonSeq_zero hα₀ hα₁ ((assumpFN_iff F lam Lam).mp hF)]
  exact hres

/-- **Lemma 6.2 (same-order stability)** (`\ref{lem:smoothing}`, `main_short.tex:1116`). -/
theorem lemma_6_2_smoothing_same {n r : ℕ} (K : SmoothingKernel n r) {θ : ℝ} (hθ : 0 < θ)
    {T : ℝ} {s : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {w : Euc n → ℝ → F}
    (hw : HasFiniteSpatialHolder n T s σ w) :
    HasFiniteSpatialHolder n T s σ (smoothOp K θ w) ∧
      spatialHolderNorm n T s σ (smoothOp K θ w) ≤
        (∫ y : Euc n, |K.fn y|) * spatialHolderNorm n T s σ w := by
  have h := Papers.newton_viscous_hj_short.lemma_6_2_smoothing_same (toProofKernel K) hθ hσ0 hσ1
    ((hasFiniteSpatialHolder_iff n T s σ w).mp hw)
  exact ⟨(hasFiniteSpatialHolder_iff n T s σ _).mpr h.1, by
    simpa only [smoothOp_eq, spatialHolderNorm_eq, toProofKernel] using h.2⟩

/-- **Lemma 6.2 (derivative gain)** (`\ref{lem:smoothing}`, `main_short.tex:1117`). -/
theorem lemma_6_2_smoothing (n Nstar s r : ℕ) (hsr : s ≤ r) (K : SmoothingKernel n Nstar)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ (T θ : ℝ), 1 ≤ θ → ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] (w : Euc n → ℝ → F), HasBoundedSpatialDerivs n T s w →
      HasFiniteSpatialHolder n T r σ (smoothOp K θ w) ∧
        spatialHolderNorm n T r σ (smoothOp K θ w) ≤
          C * θ ^ ((r : ℝ) + σ - s) * spatialNorm n T s w := by
  obtain ⟨C, hC, hmain⟩ :=
    Papers.newton_viscous_hj_short.lemma_6_2_smoothing n Nstar s r hsr (toProofKernel K) hσ0 hσ1
  refine ⟨C, hC, fun T θ hθ {F} _ _ _ w hw ↦ ?_⟩
  have h := hmain T θ hθ w ((hasBoundedSpatialDerivs_iff n T s w).mp hw)
  exact ⟨(hasFiniteSpatialHolder_iff n T r σ _).mpr h.1, by
    simpa only [smoothOp_eq, spatialHolderNorm_eq, spatialNorm_eq] using h.2⟩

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
  obtain ⟨C, hC, hmain⟩ :=
    Papers.newton_viscous_hj_short.lemma_6_3_smoothing_approx n Nstar s r hsr (toProofKernel K)
      hσ0 hσ1 hN
  refine ⟨C, hC, fun T θ hθ {F} _ _ _ w hw ↦ ?_⟩
  have h := hmain T θ hθ w ((hasFiniteSpatialHolder_iff n T r σ w).mp hw)
  exact ⟨(hasBoundedSpatialDerivs_iff n T s _).mpr h.1, by
    simpa only [smoothOp_eq, spatialNorm_eq, spatialHolderNorm_eq] using h.2⟩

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
  obtain ⟨C, hC, hmain⟩ := Papers.newton_viscous_hj_short.lemma_6_4_linear_uniform n s hT hM
  refine ⟨C, hC, fun {ε} hε hε1 {b f h} hb hf hb1 hh ↦ ?_⟩
  have res := hmain hε hε1
    ((hasContBoundedSpatialDerivs_iff n T (max s 1) b).mp hb)
    ((hasContBoundedSpatialDerivs_iff n T (max s 1) f).mp hf)
    (by simpa only [spatialNorm_eq] using hb1)
    ((solvesViscousLin_iff n T ε b f h).mp hh)
  exact ⟨(hasContBoundedSpatialDerivs_iff n T s h).mpr res.1, by
    simpa only [spatialNorm_eq] using res.2⟩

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
  obtain ⟨C, hC, hmain⟩ :=
    Papers.newton_viscous_hj_short.lemma_6_5_heat_gradient_holder n hT hσ0 hσ1
  refine ⟨C, hC, fun {ε} hε hε1 {Γ} hcont hbd ↦ ?_⟩
  have heq : heatMildSol ε Γ = Papers.newton_viscous_hj_short.heatMildSol ε Γ :=
    funext fun x ↦ funext fun t ↦ heatMildSol_eq ε Γ x t
  have res := hmain hε hε1 hcont ((hasBoundedSpatialDerivs_iff n T 0 Γ).mp hbd)
  have hgr : Papers.newton_viscous_hj_short.spatialGradVec
      (Papers.newton_viscous_hj_short.heatMildSol ε Γ) = spatialGradVec (heatMildSol ε Γ) := by
    funext x t; rw [← spatialGradVec_eq, heq]
  rw [hgr] at res
  exact ⟨(hasFiniteSpatialHolder_iff n T 0 σ _).mpr res.1, by
    simpa only [spatialHolderNorm_eq, spatialNorm_eq] using res.2⟩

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
  obtain ⟨C, hC, hmain⟩ :=
    Papers.newton_viscous_hj_short.corollary_6_6_linear_holder n l hl hT hσ0 hσ1
  refine ⟨C, hC, fun {ε} hε hε1 {b f h} hb hf hh ↦ ?_⟩
  have res := hmain hε hε1
    ((hasContBoundedSpatialDerivs_iff n T l b).mp hb)
    ((hasContBoundedSpatialDerivs_iff n T l f).mp hf)
    ((solvesViscousLin_iff n T ε b f h).mp hh)
  exact ⟨(hasFiniteSpatialHolder_iff n T (l + 1) σ h).mpr res.1, by
    simpa only [spatialHolderNorm_eq, spatialNorm_eq] using res.2⟩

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
  have hres_eq : ∀ y : Euc n, ∀ s ∈ Set.Icc (0 : ℝ) T,
      viscousResidual T ε H u y s =
        Papers.newton_viscous_hj_short.viscousResidual T ε H u y s := fun y s hs ↦
    viscousResidual_eq_of_contDiffAt (hu.spatial_bd.1 s hs).contDiffAt
  have hh' : Papers.newton_viscous_hj_short.SolvesViscousLin n T ε
      (fun y s ↦ Papers.newton_viscous_hj_short.hamGradP H y
        (Papers.newton_viscous_hj_short.spatialGradVec
          (Papers.newton_viscous_hj_short.smoothedIterate (toProofKernel K) θ g u) y s))
      (fun y s ↦ -Papers.newton_viscous_hj_short.smoothOp (toProofKernel K) θ
        (Papers.newton_viscous_hj_short.viscousResidual T ε H u) y s) h := by
    have h0 := (solvesViscousLin_iff n T ε _ _ h).mp hh
    refine ⟨h0.classical, h0.init_zero, fun y s hs ↦ ?_⟩
    have hsm : Papers.newton_viscous_hj_short.smoothOp (toProofKernel K) θ
        (Papers.newton_viscous_hj_short.viscousResidual T ε H u) y s =
        smoothOp K θ (viscousResidual T ε H u) y s := by
      rw [smoothOp_eq, Papers.newton_viscous_hj_short.smoothOp_def,
        Papers.newton_viscous_hj_short.smoothOp_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        dsimp only; rw [hres_eq _ s (Set.Ioc_subset_Icc_self hs)])
    rw [hsm]; exact h0.eq_pde y s hs
  have hcd_uh : ContDiffAt ℝ 2 (fun y ↦ u y t + h y t) x :=
    ((hu.spatial_bd.1 t (Set.Ioc_subset_Icc_self ht)).add
      (hh.classical.spatial_bd.1 t (Set.Ioc_subset_Icc_self ht))).contDiffAt
  have hsm_t : Papers.newton_viscous_hj_short.smoothOp (toProofKernel K) θ
      (Papers.newton_viscous_hj_short.viscousResidual T ε H u) x t =
      smoothOp K θ (viscousResidual T ε H u) x t := by
    rw [smoothOp_eq, Papers.newton_viscous_hj_short.smoothOp_def,
      Papers.newton_viscous_hj_short.smoothOp_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [hres_eq _ t (Set.Ioc_subset_Icc_self ht)])
  rw [viscousResidual_eq_of_contDiffAt hcd_uh,
    Papers.newton_viscous_hj_short.lemma_6_7_residual_identity hT (toProofKernel K) H g
      ((isClassicalParabolicSol_iff n T u).mp hu) hh' ht,
    hsm_t, ← hres_eq x t (Set.Ioc_subset_Icc_self ht)]
  rfl

/-- **Proposition 6.8** (`\ref{prop:onestep-new}`, `main_short.tex:1436-1469`): sharp one-step
Nash--Moser estimate with explicit continuous extension `residualExtension` and a
common constant for traces with spatial norm of order `m + 2` at most `G`. -/
theorem proposition_6_8_onestep_estimate (n m N Nstar : ℕ) (hm : 1 ≤ m) (hN : m + 2 ≤ N)
    (K : SmoothingKernel n Nstar) {T σ M : ℝ} (hT : 0 < T) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hNstar : (N : ℝ) + σ ≤ (Nstar : ℝ) + 1) (hM : 0 ≤ M) (H : Euc n → Euc n → ℝ)
    (hH : HamLocalSmooth n (m + 2) H) (G : ℝ) (hG : 0 ≤ G) :
    ∃ C > 0, ∀ (g : Euc n → ℝ), HasFiniteSpatialHolder n T N σ (fun x _ ↦ g x) →
      spatialNorm n T (m + 2) (fun x _ ↦ g x) ≤ G →
      ∀ {ε θ : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ θ → ∀ {u R h : Euc n → ℝ → ℝ},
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
  obtain ⟨C, hC, hmain⟩ :=
    Papers.newton_viscous_hj_short.proposition_6_8_onestep_estimate n m N Nstar hm hN
      (toProofKernel K) hT hσ0 hσ1 hNstar hM H ((hamLocalSmooth_iff n (m + 2) H).mp hH)
      G hG
  refine ⟨C, hC, fun g hg hgG {ε θ} hε hε1 hθ {u R h} hu huM hu_cb hu_h
    hR_eq hR_cb hR1 hR_h hh ↦ ?_⟩
  have hR_eq' : ∀ x : Euc n, ∀ t ∈ Ioc (0 : ℝ) T,
      R x t = Papers.newton_viscous_hj_short.viscousResidual T ε H u x t := fun x t ht ↦ by
    rw [hR_eq x t ht, viscousResidual_eq_of_contDiffAt (hu.spatial_bd.1 t
      (Set.Ioc_subset_Icc_self ht)).contDiffAt]
  have res := hmain g ((hasFiniteSpatialHolder_iff n T N σ _).mp hg)
    (by simpa only [spatialNorm_eq] using hgG) hε hε1 hθ
    ((isClassicalParabolicSol_iff n T u).mp hu)
    (by simpa only [spatialNorm_eq] using huM)
    ((hasContBoundedSpatialDerivs_iff n T N u).mp hu_cb)
    ((hasFiniteSpatialHolder_iff n T N σ u).mp hu_h)
    hR_eq'
    ((hasContBoundedSpatialDerivs_iff n T N R).mp hR_cb)
    (by simpa only [spatialNorm_eq] using hR1)
    ((hasFiniteSpatialHolder_iff n T N σ R).mp hR_h)
    ((solvesViscousLin_iff n T ε _ _ h).mp hh)
  refine ⟨(hasContBoundedSpatialDerivs_iff n T (m + 1) h).mpr res.1,
    by simpa only [spatialNorm_eq] using res.2.1,
    by simpa only [spatialNorm_eq] using res.2.2.1,
    fun x t ht ↦ ?_,
    (hasBoundedSpatialDerivs_iff n T m _).mpr res.2.2.2.2.1,
    by
      have hre : residualExtension K θ H g u R h =
          Papers.newton_viscous_hj_short.residualExtension (toProofKernel K) θ H g u R h :=
        funext fun x ↦ funext fun t ↦ residualExtension_eq K θ H g u R h x t
      simpa only [hre, spatialNorm_eq, spatialHolderNorm_eq] using res.2.2.2.2.2⟩
  have hcd_uh : ContDiffAt ℝ 2 (fun y ↦ u y t + h y t) x :=
    ((hu.spatial_bd.1 t (Set.Ioc_subset_Icc_self ht)).add
      (hh.classical.spatial_bd.1 t (Set.Ioc_subset_Icc_self ht))).contDiffAt
  rw [residualExtension_eq, viscousResidual_eq_of_contDiffAt hcd_uh]
  exact res.2.2.2.1 x t ht

/-- **Theorem 6.1** (`thm:criterion-new`). The Nash--Moser threshold and convergence bound
are uniform in the viscosity and over all initial guesses with mixed derivatives through
order `m + 6` bounded by `Λ`, including their traces. -/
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
  dsimp only [Pi.sub_def, Pi.neg_def]
  obtain ⟨a, χ, ha1, ha2, hχ1, hχ2, hmain⟩ :=
    Papers.newton_viscous_hj_short.theorem_6_1_nash_moser_criterion hμ0 hμ1
  refine ⟨a, χ, ha1, ha2, hχ1, hχ2, fun n m Nstar hm hNstar K {T} hT H hH Λ hΛ ↦ ?_⟩
  obtain ⟨Θ_star, C, hΘ, hC, hrun⟩ :=
    hmain n m Nstar hm hNstar (toProofKernel K) hT H
      ((hamLocalSmooth_iff n (m + 6) H).mp hH) Λ hΛ
  refine ⟨Θ_star, C, hΘ, hC, fun g u0 hiso hinit hb {ε θ₀} hε hε1 hΘ_le hboot hR0 ↦ ?_⟩
  have hres_u0 : ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T,
      viscousResidual T ε H u0 x t =
        Papers.newton_viscous_hj_short.viscousResidual T ε H u0 x t := fun x t ht ↦ by
    have hcd : ContDiff ℝ ((m + 6 : ℕ) : WithTop ℕ∞) (fun y ↦ u0 y t) :=
      ((hiso.spatial_cb 0 (Nat.zero_le _)).1.1 t ht)
    exact viscousResidual_eq_of_contDiffAt
      (hcd.of_le (by exact_mod_cast (by omega : 2 ≤ m + 6))).contDiffAt
  have hR0' : Papers.newton_viscous_hj_short.spatialNorm n T m
      (Papers.newton_viscous_hj_short.viscousResidual T ε H u0) ≤ θ₀ ^ (-a) := by
    rw [← Papers.newton_viscous_hj_short.spatialNorm_congr (n := n) (T := T) (s := m) hres_u0,
      ← spatialNorm_eq]
    exact hR0
  obtain ⟨uSeq, u, h0, hreg, hstep, huniq, hres, hu_cl, hu_cb, hu_g, hpde, hrate⟩ :=
    hrun g u0 ((isotropicCb_iff n T (m + 6) u0).mp hiso) hinit
      (fun j hj ↦ by simpa only [spatialNorm_eq, iterTimeDeriv_eq] using hb j hj)
      hε hε1 hΘ_le hboot hR0'
  have hres_eq_k : ∀ k : ℕ, ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T,
      viscousResidual T ε H (uSeq k) x t =
        Papers.newton_viscous_hj_short.viscousResidual T ε H (uSeq k) x t := fun k x t ht ↦
    viscousResidual_eq_of_contDiffAt ((hreg k).1.spatial_bd.1 t ht).contDiffAt
  refine ⟨uSeq, u, h0,
    fun k ↦ ?_,
    fun k ↦ ?_,
    fun uSeq' hu0' hstep' k x t ht ↦ ?_,
    fun k ↦ ?_,
    (isClassicalParabolicSol_iff n T u).mpr hu_cl,
    (hasContBoundedSpatialDerivs_iff n T (m + 1) u).mpr hu_cb,
    hu_g,
    fun x t ht ↦ by
      rw [viscousResidual_eq_of_contDiffAt (hu_cl.spatial_bd.1 t
        (Set.Ioc_subset_Icc_self ht)).contDiffAt]
      exact hpde x t ht,
    fun k ↦ by simpa only [spatialNorm_eq] using hrate k⟩
  · obtain ⟨hcl, hinit_k, hcb, htd0, hres_cb⟩ := hreg k
    exact ⟨(isClassicalParabolicSol_iff n T _).mpr hcl, hinit_k,
      (hasContBoundedSpatialDerivs_iff n T (m + 4) _).mpr hcb, htd0,
      (hasContBoundedSpatialDerivs_iff n T (m + 3) _).mpr
        (hres_cb.congr fun x t ht ↦ (hres_eq_k k x t ht).symm)⟩
  · have hs := (solvesViscousLin_iff n T ε _ _ _).mpr (hstep k)
    refine ⟨hs.classical, hs.init_zero, fun x t ht ↦ ?_⟩
    have hsm : smoothOp K (θ₀ ^ (χ ^ k)) (viscousResidual T ε H (uSeq k)) x t =
        Papers.newton_viscous_hj_short.smoothOp (toProofKernel K) (θ₀ ^ (χ ^ k))
          (Papers.newton_viscous_hj_short.viscousResidual T ε H (uSeq k)) x t := by
      rw [smoothOp_eq, Papers.newton_viscous_hj_short.smoothOp_def,
        Papers.newton_viscous_hj_short.smoothOp_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        dsimp only; rw [hres_eq_k k _ t (Set.Ioc_subset_Icc_self ht)])
    rw [hsm]; exact hs.eq_pde x t ht
  · have hseq'_cl : ∀ j : ℕ, IsClassicalParabolicSol n T (uSeq' j) := by
      intro j; induction j with
      | zero => rw [hu0']; rw [← h0]; exact (isClassicalParabolicSol_iff n T _).mpr (hreg 0).1
      | succ j ih =>
        have hc := (hstep' j).classical
        have hsum : uSeq' (j + 1) = fun y s ↦ uSeq' j y s + (uSeq' (j + 1) y s - uSeq' j y s) := by
          funext y s; ring
        rw [hsum]
        exact ⟨ih.cont.add hc.cont,
          (hasBoundedSpatialDerivs_iff n T 2 _).mpr
            (((hasBoundedSpatialDerivs_iff n T 2 _).mp ih.spatial_bd).add
              ((hasBoundedSpatialDerivs_iff n T 2 _).mp hc.spatial_bd)),
          fun y s hs ↦ by
            have hd := (ih.diff_time y s hs).fun_add (hc.diff_time y s hs)
            rw [NewtonViscousHJ.timeDeriv,
              hd.derivWithin (uniqueDiffOn_Icc hT s (Set.Ioc_subset_Icc_self hs))]
            exact hd⟩
    refine huniq uSeq' hu0' (fun j ↦ ?_) k x t ht
    have hs := (solvesViscousLin_iff n T ε _ _ _).mp (hstep' j)
    refine ⟨hs.classical, hs.init_zero, fun y s hs_mem ↦ ?_⟩
    have hsm : Papers.newton_viscous_hj_short.smoothOp (toProofKernel K) (θ₀ ^ (χ ^ j))
        (Papers.newton_viscous_hj_short.viscousResidual T ε H (uSeq' j)) y s =
        smoothOp K (θ₀ ^ (χ ^ j)) (viscousResidual T ε H (uSeq' j)) y s := by
      rw [smoothOp_eq, Papers.newton_viscous_hj_short.smoothOp_def,
        Papers.newton_viscous_hj_short.smoothOp_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        dsimp only
        rw [viscousResidual_eq_of_contDiffAt
          ((hseq'_cl j).spatial_bd.1 s (Set.Ioc_subset_Icc_self hs_mem)).contDiffAt])
    rw [hsm]; exact hs.eq_pde y s hs_mem
  · rw [spatialNorm_eq, Papers.newton_viscous_hj_short.spatialNorm_congr (hres_eq_k k)]
    exact hres k

/-- **Lemma 7.1** (`\ref{lem:pinn-linear-energy}`, `main_short.tex:1952-1980`): linear energy
stability estimate with `C(T, B) = √2 exp((1 + B²) T / 2)`. -/
theorem lemma_7_1_pinn_linear_energy
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {z : Euc n → ℝ → ℝ} (hz : SmoothPeriodic n T z)
    {b : Euc n → ℝ → Euc n} {η : Euc n → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T, ‖b x t‖ ≤ B)
    (hpde : ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T,
      timeDeriv T z x t + ⟪b x t, spatialGradVec z x t⟫_ℝ -
        spatialLaplAt (fun y ↦ z y t) x = η x t)
    (hinit : ∀ x : Euc n, z x 0 = 0)
    (hη_slice : ∀ t ∈ Icc (0 : ℝ) T,
      Integrable (fun x ↦ (η (toEuc x) t) ^ 2) (torusMeasure n))
    (hη_t : IntervalIntegrable (fun t ↦ torusL2Sq n (fun x ↦ η x t)) volume 0 T) :
    energyNorm n T z ≤ pinnEnergyConst T B * slabL2Norm n T η := by
  obtain ⟨z', hz'⟩ := exists_periodicExtension hT hz
  rw [← energyNorm_congr hT hz'.value]
  refine Papers.newton_viscous_hj_short.lemma_7_1_pinn_linear_energy hT hz'.smooth hB hb
    ?_ (hz'.init hT hinit) hη_slice hη_t
  intro x t ht
  rw [hz'.time t ht, hz'.grad ht, hz'.lapl ht]
  exact hpde x t ht

/-- **Lemma 7.2** (`\ref{lem:pinn-nonlinear-stability}`, `main_short.tex:1983-2005`): nonlinear
parabolic energy stability on the periodic torus. -/
theorem lemma_7_2_pinn_nonlinear_stability
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {H : Euc n → Euc n → ℝ} {M₁ M₂ : ℝ}
    (hH : PinnHamBound H M₁ M₂) {g : Euc n → ℝ} {u v η : Euc n → ℝ → ℝ}
    (hu : SmoothPeriodic n T u) (hv : SmoothPeriodic n T v)
    (hu_init : ∀ x : Euc n, u x 0 = g x) (hv_init : ∀ x : Euc n, v x 0 = g x)
    (hu_pde : ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T, pinnResidual T H u x t = 0)
    (hv_pde : ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T, pinnResidual T H v x t = η x t)
    (hη_slice : ∀ t ∈ Icc (0 : ℝ) T,
      Integrable (fun x ↦ (η (toEuc x) t) ^ 2) (torusMeasure n))
    (hη_t : IntervalIntegrable (fun t ↦ torusL2Sq n (fun x ↦ η x t)) volume 0 T) :
    energyNorm n T (fun x t ↦ v x t - u x t) ≤ pinnEnergyConst T M₁ * slabL2Norm n T η := by
  obtain ⟨u', hu'⟩ := exists_periodicExtension hT hu
  obtain ⟨v', hv'⟩ := exists_periodicExtension hT hv
  have heq : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, v' x t - u' x t = v x t - u x t :=
    fun t ht x ↦ congrArg₂ (· - ·) (hv'.value t ht x) (hu'.value t ht x)
  rw [← energyNorm_congr hT heq]
  exact Papers.newton_viscous_hj_short.lemma_7_2_pinn_nonlinear_stability hT
    ((pinnHamBound_iff H M₁ M₂).mp hH) hu'.smooth hv'.smooth
    (hu'.init hT hu_init) (hv'.init hT hv_init)
    (fun x t ht ↦ (hu'.residual H ht x).trans (hu_pde x t ht))
    (fun x t ht ↦ (hv'.residual H ht x).trans (hv_pde x t ht)) hη_slice hη_t

/-- **Lemma 7.3** (`\ref{lem:pinn-residual-identity}`, `main_short.tex:2008-2046`): inexact
Newton residual identity and quadratic remainder `L²` bound. -/
theorem lemma_7_3_pinn_residual_identity
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {H : Euc n → Euc n → ℝ} {M₁ M₂ : ℝ}
    (hH : PinnHamBound H M₁ M₂) {uHat h : Euc n → ℝ → ℝ}
    (huHat : SmoothPeriodic n T uHat) (hh : SmoothPeriodic n T h) :
    (∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T,
      pinnResidual T H (fun y s ↦ uHat y s + h y s) x t =
        pinnLinearResidual T H uHat h x t + pinnQuadRemainder H uHat h x t) ∧
    slabL2Norm n T (pinnQuadRemainder H uHat h) ≤
      (M₂ / 2) * slabL2Norm n T (fun x t ↦ ‖spatialGradVec h x t‖ ^ 2) := by
  obtain ⟨uHat', huHat'⟩ := exists_periodicExtension hT huHat
  obtain ⟨h', hh'⟩ := exists_periodicExtension hT hh
  have res := Papers.newton_viscous_hj_short.lemma_7_3_pinn_residual_identity hT
    ((pinnHamBound_iff H M₁ M₂).mp hH) huHat'.smooth hh'.smooth
  refine ⟨fun x t ht ↦ ?_, ?_⟩
  · rw [← (huHat'.add hh' huHat hh).residual H ht, ← huHat'.linearResidual hh' H ht,
      ← huHat'.remainder hh' H ht]
    exact res.1 x t
  · rw [← slabL2Norm_congr hT (fun t ht ↦ huHat'.remainder hh' H ht), ← hh'.gradSq hT]
    exact res.2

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
  dsimp only [Pi.sub_def, Pi.add_def]
  obtain ⟨u', hu'⟩ := exists_periodicExtension hT hu
  obtain ⟨uHat', huHat'⟩ := exists_periodicExtension hT huHat
  obtain ⟨h', hh'⟩ := exists_periodicExtension hT hh
  have heq : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      (uHat' x t + h' x t) - u' x t = (uHat x t + h x t) - u x t := by
    intro t ht x
    rw [huHat'.value t ht, hh'.value t ht, hu'.value t ht]
  rw [← energyNorm_congr hT heq, ← huHat'.certificate hh' hT H M₂]
  exact Papers.newton_viscous_hj_short.theorem_7_4_pinn_aposteriori hT
    ((pinnHamBound_iff H M₁ M₂).mp hH) hu'.smooth huHat'.smooth hh'.smooth
    (hu'.init hT hu_init) (huHat'.init hT huHat_init) (hh'.init hT hh_init)
    (fun x t ht ↦ (hu'.residual H ht x).trans (hu_pde x t ht))

/-- **Remark after Theorem 7.4** (`main_short.tex:2092-2118`): `L⁴` equivalence of the
quadratic gradient term and algorithmic calibration ratio bound. -/
theorem remark_7_5_pinn_L4_and_calibration
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {H : Euc n → Euc n → ℝ} {M₁ M₂ : ℝ}
    (hH : PinnHamBound H M₁ M₂) {g : Euc n → ℝ} {u uHat h : Euc n → ℝ → ℝ}
    (hu : SmoothPeriodic n T u) (huHat : SmoothPeriodic n T uHat) (hh : SmoothPeriodic n T h)
    (hu_init : ∀ x : Euc n, u x 0 = g x)
    (huHat_init : ∀ x : Euc n, uHat x 0 = g x)
    (hh_init : ∀ x : Euc n, h x 0 = 0)
    (hu_pde : ∀ x : Euc n, ∀ t ∈ Icc (0 : ℝ) T, pinnResidual T H u x t = 0) :
    slabL2Norm n T (fun x t ↦ ‖spatialGradVec h x t‖ ^ 2) =
      (√(√(∫ t in (0 : ℝ)..T, ∫ x, ‖spatialGradVec h (toEuc x) t‖ ^ 4 ∂(torusMeasure n)))) ^ 2 ∧
    (0 < pinnCertificate H M₂ T uHat h →
      energyNorm n T (fun x t ↦ (uHat x t + h x t) - u x t) / pinnCertificate H M₂ T uHat h ≤
        pinnEnergyConst T M₁) :=
  ⟨Papers.newton_viscous_hj_short.slabL2Norm_gradSq_eq_L4_sq n T h, fun hC ↦
    (div_le_iff₀ hC).mpr
      (theorem_7_4_pinn_aposteriori hT hH hu huHat hh hu_init huHat_init hh_init hu_pde)⟩

end NewtonViscousHJ
