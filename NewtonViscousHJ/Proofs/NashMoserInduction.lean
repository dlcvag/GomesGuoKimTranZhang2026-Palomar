/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang
-/
module

public import NewtonViscousHJ.Proofs.NashMoserBootstrap

/-!
# Nash--Moser High-Norm Recurrence and Inductive Closure (`Section 6`)

This module closes Steps 2 and 3 of Theorem 6.1 (`main_short.tex:1607-1832`):
- `nm_res_holder_step_rec`: one-step `C^{m+3, σ}` residual recurrence via
  `lemma_6_7_residual_identity_Icc`, `spatialHolderNorm_inner_zero_le`,
  `lemma_6_3_smoothing_approx` (at `σ = 0`), `spatialHolderNorm_comp_le`, `nm_corr_step_bounds`,
  and `viscousQuadRem_spatialHolderNorm_le`.
- `nm_bootstrap_induction`: global `(ε, θ₀)`-uniform strong induction closing Steps 1–3 via
  the rescaled variable `Y_i := ε^p θ_i^{-d/χ} |R_i|_{N, σ}` (`damped_contraction_le`) and the
  two-term Step 3 bound (`nm_exp_smooth_le`, `nm_exp_quad_le`) for `θ₀ ≥ Θ_*`, `θ₀^(-μ) ≤ ε ≤ 1`.
-/

namespace Papers.newton_viscous_hj_short

open Filter Finset InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Topology

public section

noncomputable section

/-! ### Step 2 High-Residual Holder Recurrence (`main_short.tex:1700-1805`) -/

/-- One-step `C^{m+3, σ}` residual recurrence estimate for Step 2 of Theorem 6.1
(`main_short.tex:1700-1805`). Combines `lemma_6_7_residual_identity_Icc` with
`lemma_6_2_smoothing_same`, `spatialHolderNorm_inner_zero_le`, `hamGradP_sub_spatialNorm_zero_le`,
`lemma_6_3_smoothing_approx` (at `σ = 0`), `spatialHolderNorm_comp_le`, `nm_corr_step_bounds`,
and `viscousQuadRem_spatialHolderNorm_le`. The constants are uniform over initial
traces whose spatial and Hölder norms satisfy the given bound `G`. -/
theorem nm_res_holder_step_rec (n m Nstar : ℕ) (hm : 1 ≤ m) (hNstar : m + 3 ≤ Nstar)
    (K : SmoothingKernel n Nstar) {T σ M M_h : ℝ} (hT : 0 < T) (hσ0 : 0 ≤ σ)
    (hσ1 : σ < 1) (hM : 0 ≤ M) (hMh : 0 ≤ M_h) (H : Euc n → Euc n → ℝ)
    (hH : HamLocalSmooth n (m + 6) H) (G : ℝ) (hG : 0 ≤ G) :
    ∃ C_ρ C_B : ℝ, 1 ≤ C_ρ ∧ 0 < C_B ∧
      ∀ (g : Euc n → ℝ),
        HasContBoundedSpatialDerivs n T (m + 6) (fun x _ ↦ g x) →
        HasFiniteSpatialHolder n T (m + 4) σ (fun x _ ↦ g x) →
        spatialNorm n T (m + 5) (fun x _ ↦ g x) ≤ G →
        spatialHolderNorm n T (m + 4) σ (fun x _ ↦ g x) ≤ G →
      ∀ {ε θ : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ θ →
      ∀ {u h : Euc n → ℝ → ℝ},
        IsClassicalParabolicSol n T u →
        (∀ y : Euc n, HasDerivWithinAt (u y) (timeDeriv T u y 0) (Set.Icc 0 T) 0) →
        HasContBoundedSpatialDerivs n T (m + 4) u →
        HasFiniteSpatialHolder n T (m + 4) σ u →
        spatialNorm n T (m + 1) u ≤ M →
        HasContBoundedSpatialDerivs n T (m + 3) (viscousResidual T ε H u) →
        HasFiniteSpatialHolder n T (m + 3) σ (viscousResidual T ε H u) →
        spatialNorm n T m (viscousResidual T ε H u) ≤ 1 →
        HasContBoundedSpatialDerivs n T (m + 4) h →
        HasFiniteSpatialHolder n T (m + 4) σ h →
        spatialNorm n T 2 h ≤ M_h →
        SolvesViscousLin n T ε
          (fun x t ↦ hamGradP H x (spatialGradVec (smoothedIterate K θ g u) x t))
          (fun x t ↦ -smoothOp K θ (viscousResidual T ε H u) x t) h →
        spatialHolderNorm n T (m + 3) σ
            (viscousResidual T ε H (fun y s ↦ u y s + h y s)) ≤
          C_ρ * spatialHolderNorm n T (m + 3) σ (viscousResidual T ε H u) +
            C_B * ((1 + spatialHolderNorm n T (m + 4) σ u) *
              spatialNorm n T m (viscousResidual T ε H u) +
              ε ^ (-(1 + σ) / 2) * θ ^ (4 : ℝ) *
                (θ ^ (-(m : ℝ)) * spatialNorm n T m (viscousResidual T ε H u) +
                  (spatialNorm n T m (viscousResidual T ε H u)) ^ 2)) := by
  let intK : ℝ := ∫ y : Euc n, |K.fn y|
  have hintK_nn : 0 ≤ intK := integral_nonneg fun _ ↦ abs_nonneg _
  let M_uT1 : ℝ := G + intK * (M + G)
  have hMuT1_nn : 0 ≤ M_uT1 := add_nonneg hG (mul_nonneg hintK_nn (add_nonneg hM hG))
  let R_ball : ℝ := (n : ℝ) * max (M + M_h) M_uT1 + 1
  have hRball_nn : 0 ≤ R_ball :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg n) (le_max_of_le_right hMuT1_nn)) zero_le_one
  obtain ⟨M_H, hM_H⟩ := hH R_ball hRball_nn
  have hMH_nn : 0 ≤ M_H := ((hasBoundedJointDerivsOnBall_iff n n (m + 6) R_ball M_H H).mp hM_H).1
  obtain ⟨C_ap, hC_ap, hap⟩ := lemma_6_3_smoothing_approx n Nstar 1 (m + 1) (by omega) K
    le_rfl zero_lt_one (by norm_cast; omega)
  obtain ⟨C_in, hC_in, hin⟩ := spatialHolderNorm_inner_zero_le n (m + 3) hσ0 hσ1
  obtain ⟨C_comp, hC_comp, hcomp⟩ := spatialHolderNorm_comp_le n n (m + 3) hσ0 hσ1
  obtain ⟨C_h1, C_hNs, C_hN1s, hCh1, _hChNs, hChN1s, hcorr⟩ :=
    nm_corr_step_bounds n m Nstar hm K hT hσ0 hσ1 hM H hH G hG
  obtain ⟨C_q, hC_q, hquad⟩ := viscousQuadRem_spatialHolderNorm_le n (m + 3) (by omega) hσ0 hσ1
  let B_u : ℝ := 1 + (1 + (n : ℝ)) * (n : ℝ) * M
  let B_uT : ℝ := 1 + (1 + (n : ℝ)) * (n : ℝ) * M_uT1
  let K_g : ℝ := (1 + intK) * G
  let C_uT4 : ℝ := (1 + (n : ℝ) * (1 + K_g) + (n : ℝ) * intK)
  let C_A : ℝ := C_comp * ((n : ℝ) * M_H) *
    (B_u ^ (m + 3) * (1 + (n : ℝ)) + B_uT ^ (m + 3) * C_uT4)
  let C_A0 : ℝ := (n : ℝ) ^ 3 * M_H * C_ap * (M + G)
  let M_1 : ℝ := 1 + M + M_h
  let C_termB1 : ℝ := C_in * C_A0 * ((n : ℝ) * C_hN1s)
  let C_termB2 : ℝ := C_in * C_A * ((n : ℝ) * C_h1)
  let C_quad1 : ℝ := C_q * M_H * M_1 ^ (m + 3) * C_h1 ^ 2
  let C_quad2 : ℝ := C_q * M_H * (M_1 ^ (m + 3) * C_h1 + 1) * (C_hN1s * C_h1)
  let C_ρ : ℝ := 1 + intK
  let C_B : ℝ := max (C_termB2 + C_quad1) (max C_termB1 C_quad2) + 1
  have hB_u_nn : 0 ≤ B_u :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg n))
      (Nat.cast_nonneg n)) hM)
  have hB_uT_nn : 0 ≤ B_uT :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg n))
      (Nat.cast_nonneg n)) hMuT1_nn)
  have hKg_nn : 0 ≤ K_g := mul_nonneg (add_nonneg zero_le_one hintK_nn) hG
  have hCuT4_nn : 0 ≤ C_uT4 :=
    add_nonneg (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg n)
      (add_nonneg zero_le_one hKg_nn))) (mul_nonneg (Nat.cast_nonneg n) hintK_nn)
  have hCA_nn : 0 ≤ C_A :=
    mul_nonneg (mul_nonneg hC_comp.le (mul_nonneg (Nat.cast_nonneg n) hMH_nn))
      (add_nonneg (mul_nonneg (pow_nonneg hB_u_nn _) (add_nonneg zero_le_one (Nat.cast_nonneg n)))
        (mul_nonneg (pow_nonneg hB_uT_nn _) hCuT4_nn))
  have hCA0_nn : 0 ≤ C_A0 :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 3) hMH_nn) hC_ap.le)
      (add_nonneg hM hG)
  have hM1_nn : 0 ≤ M_1 := add_nonneg (add_nonneg zero_le_one hM) hMh
  have hCB1_nn : 0 ≤ C_termB1 :=
    mul_nonneg (mul_nonneg hC_in.le hCA0_nn) (mul_nonneg (Nat.cast_nonneg n) hChN1s.le)
  have hCB2_nn : 0 ≤ C_termB2 :=
    mul_nonneg (mul_nonneg hC_in.le hCA_nn) (mul_nonneg (Nat.cast_nonneg n) hCh1.le)
  have hCQ1_nn : 0 ≤ C_quad1 :=
    mul_nonneg (mul_nonneg (mul_nonneg hC_q.le hMH_nn) (pow_nonneg hM1_nn _)) (sq_nonneg C_h1)
  have hCB_pos : 0 < C_B := by
    have h0m : 0 ≤ max (C_termB2 + C_quad1) (max C_termB1 C_quad2) :=
      le_max_of_le_left (add_nonneg hCB2_nn hCQ1_nn)
    dsimp only [C_B]; linarith
  refine ⟨C_ρ, C_B, le_add_of_nonneg_right hintK_nn, hCB_pos,
    fun g hg_cb hg_hol hg5 hg4 {ε θ} hε0 hε1 hθ1 {u h} hu_cl hu_td0 hu_cb4 hu_hol4 hu_low
      hR_cb3 hR_hol3 hR_le1 hh_cb4 hh_hol4 hh_low hh_sol ↦ ?_⟩
  have hg1 : spatialNorm n T (m + 1) (fun x _ ↦ g x) ≤ G :=
    (spatialNorm_mono (hg_cb.bounded.mono (by omega : m + 5 ≤ m + 6))
      (by omega : m + 1 ≤ m + 5)).trans hg5
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ1
  let R := viscousResidual T ε H u
  let uTilde := smoothedIterate K θ g u
  have hb_cb := nm_drift_cb hθ1 K hH hg_cb (hu_cb4.mono (Nat.zero_le _))
  have hf_cb : HasContBoundedSpatialDerivs n T 0
      (fun x t ↦ -smoothOp K θ (viscousResidual T ε H u) x t) :=
    ((HasContBoundedSpatialDerivs.of_smoothOp K hθ1 0
      (hR_cb3.mono (Nat.zero_le _))).const_smul (-1 : ℝ)).congr
      fun _ _ _ ↦ by simp only [smul_eq_mul, neg_one_mul]
  have hres_eq : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      viscousResidual T ε H (fun y s ↦ u y s + h y s) x t =
        (R x t - smoothOp K θ R x t) +
          inner ℝ (hamGradP H x (spatialGradVec u x t) -
            hamGradP H x (spatialGradVec uTilde x t)) (spatialGradVec h x t) +
          viscousQuadRem H u h x t := fun x t ht ↦
    lemma_6_7_residual_identity_Icc hT K H g hu_cl hu_td0 hb_cb.cont_zero hf_cb.cont_zero
      (hh_cb4.mono (by omega : 2 ≤ m + 4)) hh_sol ht
  -- Term A: `(I - S_θ) R`
  have hS_R := lemma_6_2_smoothing_same K hθ_pos hσ0 hσ1 hR_hol3
  have hTermA_hol : HasFiniteSpatialHolder n T (m + 3) σ (fun x t ↦ R x t - smoothOp K θ R x t) :=
    hR_hol3.sub hS_R.1
  have hTermA_norm : spatialHolderNorm n T (m + 3) σ (fun x t ↦ R x t - smoothOp K θ R x t) ≤
      C_ρ * spatialHolderNorm n T (m + 3) σ R := by
    refine (spatialHolderNorm_sub_le hR_hol3 hS_R.1).trans ?_
    exact (add_le_add le_rfl hS_R.2).trans_eq (by dsimp only [C_ρ]; ring)
  -- Correction bounds
  obtain ⟨hh1_le, _hhNs, hhN1s⟩ := hcorr g hg_cb hg5 hε0 hε1 hθ1
    (hu_cb4.mono (Nat.zero_le _)) hu_low (hu_cb4.bounded.mono (by omega : m + 1 ≤ m + 4))
    (hR_cb3.mono (by omega : m ≤ m + 3)) hh_sol
  have hRm_nn := spatialNorm_nonneg n T m R
  have hRm_le1 : spatialNorm n T m R ≤ 1 := hR_le1
  have hRmq_le : (spatialNorm n T m R) ^ 2 ≤ spatialNorm n T m R := by
    rw [sq]; exact (mul_le_mul_of_nonneg_right hRm_le1 hRm_nn).trans_eq (one_mul _)
  -- Gradient norms and ball bounds
  have hug_bd : HasBoundedSpatialDerivs n T (m + 1) (fun y s ↦ u y s - g y) :=
    (hu_cb4.bounded.mono (by omega : m + 1 ≤ m + 4)).sub
      (hg_cb.bounded.mono (by omega : m + 1 ≤ m + 6))
  have hug_le : spatialNorm n T (m + 1) (fun y s ↦ u y s - g y) ≤ M + G :=
    (spatialNorm_sub_le (hu_cb4.bounded.mono (by omega : m + 1 ≤ m + 4))
      (hg_cb.bounded.mono (by omega : m + 1 ≤ m + 6))).trans (add_le_add hu_low hg1)
  have hS_m1 := lemma_6_2_smoothing_same K hθ_pos le_rfl zero_lt_one
    ((hasFiniteSpatialHolder_iff _).mpr ⟨hug_bd, fun h0 ↦ absurd rfl h0⟩)
  simp only [spatialHolderNorm_zero_exp] at hS_m1
  have huT_cb5 : HasContBoundedSpatialDerivs n T (m + 5) uTilde :=
    smoothedIterate_cb hθ1 K hg_cb (hu_cb4.mono (Nat.zero_le _)) (m + 5) (by omega)
  have huT_m1 : spatialNorm n T (m + 1) uTilde ≤ M_uT1 := by
    refine (spatialNorm_add_le (hg_cb.bounded.mono (by omega : m + 1 ≤ m + 6))
      hS_m1.1.bounded).trans ?_
    exact add_le_add hg1 (hS_m1.2.trans (mul_le_mul_of_nonneg_left hug_le hintK_nn))
  have hS_hol4 := lemma_6_2_smoothing_same K hθ_pos hσ0 hσ1 (hu_hol4.sub hg_hol)
  have huT_hol4 : HasFiniteSpatialHolder n T (m + 4) σ uTilde :=
    hg_hol.add hS_hol4.1
  have huT_hol4_le : spatialHolderNorm n T (m + 4) σ uTilde ≤
      K_g + intK * spatialHolderNorm n T (m + 4) σ u := by
    have hug := (spatialHolderNorm_sub_le hu_hol4 hg_hol).trans (add_le_add le_rfl hg4)
    have h1 := (spatialHolderNorm_add_le hg_hol hS_hol4.1).trans
      (add_le_add hg4 (hS_hol4.2.trans (mul_le_mul_of_nonneg_left hug hintK_nn)))
    exact h1.trans_eq (by dsimp only [K_g]; ring)
  have hDu_ball : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖spatialGradVec u x t‖ ≤ R_ball :=
    fun x t ht ↦ by
      have h1 := (norm_le_spatialNorm
        ((hu_cb4.bounded.mono (by omega : 1 ≤ m + 4)).spatialGradVec) x ht).trans
        (spatialNorm_spatialGradVec_le (hu_cb4.bounded.mono (by omega : 1 ≤ m + 4)))
      have h2 := mul_le_mul_of_nonneg_left
        ((spatialNorm_mono (hu_cb4.bounded.mono (by omega : m + 1 ≤ m + 4))
          (by omega : 1 ≤ m + 1)).trans hu_low) (Nat.cast_nonneg n)
      have hM_le : M ≤ max (M + M_h) M_uT1 := le_max_of_le_left (le_add_of_nonneg_right hMh)
      have h3 := mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg n)
      dsimp only [R_ball]
      linarith
  have hDuT_ball : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖spatialGradVec uTilde x t‖ ≤ R_ball :=
    fun x t ht ↦ by
      have h1 := (norm_le_spatialNorm
        ((huT_cb5.bounded.mono (by omega : 1 ≤ m + 5)).spatialGradVec) x ht).trans
        (spatialNorm_spatialGradVec_le (huT_cb5.bounded.mono (by omega : 1 ≤ m + 5)))
      have h2 := mul_le_mul_of_nonneg_left
        ((spatialNorm_mono (huT_cb5.bounded.mono (by omega : m + 1 ≤ m + 5))
          (by omega : 1 ≤ m + 1)).trans huT_m1) (Nat.cast_nonneg n)
      have h3 := mul_le_mul_of_nonneg_left
        (le_max_right (M + M_h) M_uT1) (Nat.cast_nonneg n)
      dsimp only [R_ball]
      linarith
  have hseg_uT_u : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialGradVec uTilde x t + r • (spatialGradVec u x t - spatialGradVec uTilde x t)‖ ≤
        R_ball := fun r hr x t ht ↦ by
    have hcvx : spatialGradVec uTilde x t + r • (spatialGradVec u x t - spatialGradVec uTilde x t) =
        (1 - r) • spatialGradVec uTilde x t + r • spatialGradVec u x t := by module
    rw [hcvx]
    calc ‖(1 - r) • spatialGradVec uTilde x t + r • spatialGradVec u x t‖
        ≤ ‖(1 - r) • spatialGradVec uTilde x t‖ + ‖r • spatialGradVec u x t‖ := norm_add_le _ _
      _ = (1 - r) * ‖spatialGradVec uTilde x t‖ + r * ‖spatialGradVec u x t‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr.2),
            Real.norm_of_nonneg hr.1]
      _ ≤ (1 - r) * R_ball + r * R_ball :=
          add_le_add (mul_le_mul_of_nonneg_left (hDuT_ball x t ht) (sub_nonneg.mpr hr.2))
            (mul_le_mul_of_nonneg_left (hDu_ball x t ht) hr.1)
      _ = R_ball := by ring
  have hball_uh : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialGradVec u x t + r • spatialGradVec h x t‖ ≤ R_ball :=
    fun r hr x t ht ↦ by
      have h1 := (norm_le_spatialNorm
        ((hu_cb4.bounded.mono (by omega : 1 ≤ m + 4)).spatialGradVec) x ht).trans
        (spatialNorm_spatialGradVec_le (hu_cb4.bounded.mono (by omega : 1 ≤ m + 4)))
      have hu1 := mul_le_mul_of_nonneg_left
        ((spatialNorm_mono (hu_cb4.bounded.mono (by omega : m + 1 ≤ m + 4))
          (by omega : 1 ≤ m + 1)).trans hu_low) (Nat.cast_nonneg n)
      have hh_1 := (norm_le_spatialNorm
        ((hh_cb4.bounded.mono (by omega : 1 ≤ m + 4)).spatialGradVec) x ht).trans
        (spatialNorm_spatialGradVec_le (hh_cb4.bounded.mono (by omega : 1 ≤ m + 4)))
      have hh2 := mul_le_mul_of_nonneg_left
        ((spatialNorm_mono (hh_cb4.bounded.mono (by omega : 2 ≤ m + 4))
          (by omega : 1 ≤ 2)).trans hh_low) (Nat.cast_nonneg n)
      have hrh : ‖r • spatialGradVec h x t‖ ≤ (n : ℝ) * M_h := by
        rw [norm_smul, Real.norm_of_nonneg hr.1]
        have hr_le : r * ‖spatialGradVec h x t‖ ≤ r * ((n : ℝ) * M_h) :=
          mul_le_mul_of_nonneg_left (hh_1.trans hh2) hr.1
        exact hr_le.trans (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg n) hMh) hr.2)
      have hn : ‖spatialGradVec u x t + r • spatialGradVec h x t‖ ≤ (n : ℝ) * (M + M_h) :=
        ((norm_add_le (spatialGradVec u x t) (r • spatialGradVec h x t)).trans
          (add_le_add (h1.trans hu1) hrh)).trans_eq (by ring)
      have hm_le := mul_le_mul_of_nonneg_left (le_max_left (M + M_h) M_uT1) (Nat.cast_nonneg n)
      dsimp only [R_ball]
      linarith
  -- Term B: `⟨A, Dh⟩` where `A = D_p H(x, Du) - D_p H(x, Dũ)`
  let A : Euc n → ℝ → Euc n :=
    fun x t ↦ hamGradP H x (spatialGradVec u x t) - hamGradP H x (spatialGradVec uTilde x t)
  have hgp_diff := hamGradP_sub_spatialNorm_zero_le (hM_H.mono (by omega : 2 ≤ m + 6))
    (hu_cb4.bounded.mono (by omega : 1 ≤ m + 4))
    (huT_cb5.bounded.mono (by omega : 1 ≤ m + 5)) hseg_uT_u
  have hap_ug := hap T θ hθ1 (fun y s ↦ u y s - g y)
    ((hasFiniteSpatialHolder_iff _).mpr ⟨hug_bd, fun h0 ↦ absurd rfl h0⟩)
  simp only [spatialHolderNorm_zero_exp] at hap_ug
  have hDiff_uT : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      u x t - uTilde x t =
        (u x t - g x) - smoothOp K θ (fun y s ↦ u y s - g y) x t := fun x t _ ↦ by
    dsimp only [uTilde, smoothedIterate]; ring
  have hA0_le : spatialNorm n T 0 A ≤ C_A0 * θ ^ (-(m : ℝ)) := by
    have hexp : ((1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) - 0 = -(m : ℝ) := by
      simp only [Nat.cast_one, Nat.cast_add]; ring
    rw [hexp] at hap_ug
    have huuT_1 : spatialNorm n T 1 (fun x t ↦ u x t - uTilde x t) ≤
        C_ap * θ ^ (-(m : ℝ)) * (M + G) := by
      rw [spatialNorm_congr hDiff_uT]
      exact hap_ug.2.trans (mul_le_mul_of_nonneg_left hug_le
        (mul_nonneg hC_ap.le (Real.rpow_nonneg hθ_pos.le _)))
    exact (hgp_diff.2.trans (mul_le_mul_of_nonneg_left huuT_1
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 3) hMH_nn))).trans_eq (by dsimp only [C_A0]; ring)
  have hDu_h3 := spatialHolderNorm_spatialGradVec_le hu_hol4
  have hDuT_h3 := spatialHolderNorm_spatialGradVec_le huT_hol4
  have hcomp_u := hcomp T R_ball ((n : ℝ) * M_H) (hamGradP H) (spatialGradVec u)
    ((hM_H.mono (by omega : m + 5 ≤ m + 6)).hamGradP) hDu_h3.1 hDu_ball
  have hcomp_uT := hcomp T R_ball ((n : ℝ) * M_H) (hamGradP H) (spatialGradVec uTilde)
    ((hM_H.mono (by omega : m + 5 ≤ m + 6)).hamGradP) hDuT_h3.1 hDuT_ball
  have hDu_hol0 : spatialHolderNorm n T 0 σ (spatialGradVec u) ≤
      (1 + (n : ℝ)) * (n : ℝ) * M :=
    (spatialHolderNorm_gradVec_zero_le hσ0 hσ1 (hu_cb4.bounded.mono (by omega : 2 ≤ m + 4))
      le_rfl).trans (mul_le_mul_of_nonneg_left
        ((spatialNorm_mono (hu_cb4.bounded.mono (by omega : m + 1 ≤ m + 4))
          (by omega : 2 ≤ m + 1)).trans hu_low)
        (mul_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg n)) (Nat.cast_nonneg n)))
  have hDuT_hol0 : spatialHolderNorm n T 0 σ (spatialGradVec uTilde) ≤
      (1 + (n : ℝ)) * (n : ℝ) * M_uT1 :=
    (spatialHolderNorm_gradVec_zero_le hσ0 hσ1 (huT_cb5.bounded.mono (by omega : 2 ≤ m + 5))
      le_rfl).trans (mul_le_mul_of_nonneg_left
        ((spatialNorm_mono (huT_cb5.bounded.mono (by omega : m + 1 ≤ m + 5))
          (by omega : 2 ≤ m + 1)).trans huT_m1)
        (mul_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg n)) (Nat.cast_nonneg n)))
  have hu4_nn := spatialHolderNorm_nonneg n T (m + 4) σ u
  have h1u4_nn : 0 ≤ 1 + spatialHolderNorm n T (m + 4) σ u := add_nonneg zero_le_one hu4_nn
  have hDu_1_s : 1 + spatialHolderNorm n T (m + 3) σ (spatialGradVec u) ≤
      (1 + (n : ℝ)) * (1 + spatialHolderNorm n T (m + 4) σ u) := by
    have h1 := add_le_add (le_rfl : (1 : ℝ) ≤ 1) hDu_h3.2
    have h2 : (1 : ℝ) + (n : ℝ) * spatialHolderNorm n T (m + 4) σ u ≤
        (1 + (n : ℝ)) * (1 + spatialHolderNorm n T (m + 4) σ u) := by
      have hextra : 0 ≤ spatialHolderNorm n T (m + 4) σ u + (n : ℝ) :=
        add_nonneg hu4_nn (Nat.cast_nonneg n)
      exact (le_add_of_nonneg_right hextra).trans_eq (by ring)
    exact h1.trans h2
  have hDuT_1_s : 1 + spatialHolderNorm n T (m + 3) σ (spatialGradVec uTilde) ≤
      C_uT4 * (1 + spatialHolderNorm n T (m + 4) σ u) := by
    have h1 := add_le_add (le_rfl : (1 : ℝ) ≤ 1) (hDuT_h3.2.trans (mul_le_mul_of_nonneg_left
      huT_hol4_le (Nat.cast_nonneg n)))
    have h2 : 1 + (n : ℝ) * (K_g + intK * spatialHolderNorm n T (m + 4) σ u) ≤
        C_uT4 * (1 + spatialHolderNorm n T (m + 4) σ u) := by
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hextra : 0 ≤ spatialHolderNorm n T (m + 4) σ u + (n : ℝ) +
          (n : ℝ) * spatialHolderNorm n T (m + 4) σ u +
          (n : ℝ) * K_g * spatialHolderNorm n T (m + 4) σ u + (n : ℝ) * intK :=
        add_nonneg (add_nonneg (add_nonneg (add_nonneg hu4_nn hn0) (mul_nonneg hn0 hu4_nn))
          (mul_nonneg (mul_nonneg hn0 hKg_nn) hu4_nn)) (mul_nonneg hn0 hintK_nn)
      exact (le_add_of_nonneg_right hextra).trans_eq (by dsimp only [C_uT4]; ring)
    exact h1.trans h2
  have hcomp_u_le : spatialHolderNorm n T (m + 3) σ
        (fun x t ↦ hamGradP H x (spatialGradVec u x t)) ≤
      C_comp * ((n : ℝ) * M_H) * (B_u ^ (m + 3) * (1 + (n : ℝ))) *
        (1 + spatialHolderNorm n T (m + 4) σ u) := by
    have h0_nn := add_nonneg zero_le_one (spatialHolderNorm_nonneg n T 0 σ (spatialGradVec u))
    have hs_nn := add_nonneg zero_le_one (spatialHolderNorm_nonneg n T (m + 3) σ (spatialGradVec u))
    have hp0 := pow_le_pow_left₀ h0_nn (add_le_add le_rfl hDu_hol0 : _ ≤ B_u) (m + 3)
    have hpre := mul_nonneg hC_comp.le (mul_nonneg (Nat.cast_nonneg n) hMH_nn)
    exact (hcomp_u.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp0 hpre) hDu_1_s
      hs_nn (mul_nonneg hpre (pow_nonneg hB_u_nn _)))).trans_eq (by ring)
  have hcomp_uT_le : spatialHolderNorm n T (m + 3) σ
        (fun x t ↦ hamGradP H x (spatialGradVec uTilde x t)) ≤
      C_comp * ((n : ℝ) * M_H) * (B_uT ^ (m + 3) * C_uT4) *
        (1 + spatialHolderNorm n T (m + 4) σ u) := by
    have h0_nn := add_nonneg zero_le_one (spatialHolderNorm_nonneg n T 0 σ (spatialGradVec uTilde))
    have hs_nn := add_nonneg zero_le_one
      (spatialHolderNorm_nonneg n T (m + 3) σ (spatialGradVec uTilde))
    have hp0 := pow_le_pow_left₀ h0_nn (add_le_add le_rfl hDuT_hol0 : _ ≤ B_uT) (m + 3)
    have hpre := mul_nonneg hC_comp.le (mul_nonneg (Nat.cast_nonneg n) hMH_nn)
    exact (hcomp_uT.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp0 hpre) hDuT_1_s
      hs_nn (mul_nonneg hpre (pow_nonneg hB_uT_nn _)))).trans_eq (by ring)
  have hA_hol3 : HasFiniteSpatialHolder n T (m + 3) σ A := hcomp_u.1.sub hcomp_uT.1
  have hA_hol3_le : spatialHolderNorm n T (m + 3) σ A ≤
      C_A * (1 + spatialHolderNorm n T (m + 4) σ u) :=
    ((spatialHolderNorm_sub_le hcomp_u.1 hcomp_uT.1).trans
      (add_le_add hcomp_u_le hcomp_uT_le)).trans_eq (by dsimp only [C_A]; ring)
  have hDh_h3 := spatialHolderNorm_spatialGradVec_le hh_hol4
  have hDh0_le : spatialNorm n T 0 (spatialGradVec h) ≤ (n : ℝ) * C_h1 * spatialNorm n T m R :=
    ((spatialNorm_spatialGradVec_le (hh_cb4.bounded.mono (by omega : 1 ≤ m + 4))).trans
      (mul_le_mul_of_nonneg_left hh1_le (Nat.cast_nonneg n))).trans_eq (by ring)
  have hDh_h3_le : spatialHolderNorm n T (m + 3) σ (spatialGradVec h) ≤
      (n : ℝ) * C_hN1s * ε ^ (-(1 + σ) / 2) * θ ^ (4 : ℝ) * spatialNorm n T m R :=
    (hDh_h3.2.trans (mul_le_mul_of_nonneg_left hhN1s (Nat.cast_nonneg n))).trans_eq (by ring)
  have hTermB := hin T hA_hol3 hDh_h3.1
  have hTermB_norm : spatialHolderNorm n T (m + 3) σ
        (fun x t ↦ inner ℝ (A x t) (spatialGradVec h x t)) ≤
      C_termB2 * ((1 + spatialHolderNorm n T (m + 4) σ u) * spatialNorm n T m R) +
        C_termB1 * (ε ^ (-(1 + σ) / 2) * θ ^ (4 : ℝ) * (θ ^ (-(m : ℝ)) * spatialNorm n T m R)) := by
    have hp1 := mul_le_mul hA0_le hDh_h3_le (spatialHolderNorm_nonneg _ _ _ _ _)
      (mul_nonneg hCA0_nn (Real.rpow_nonneg hθ_pos.le _))
    have hp2 := mul_le_mul hA_hol3_le hDh0_le (spatialNorm_nonneg _ _ _ _)
      (mul_nonneg hCA_nn h1u4_nn)
    have hp1' : spatialNorm n T 0 A * spatialHolderNorm n T (m + 3) σ (spatialGradVec h) ≤
        C_termB1 / C_in * (ε ^ (-(1 + σ) / 2) * θ ^ (4 : ℝ) *
          (θ ^ (-(m : ℝ)) * spatialNorm n T m R)) := by
      refine hp1.trans_eq ?_
      dsimp only [C_termB1]
      field_simp [hC_in.ne']
    have hp2' : spatialHolderNorm n T (m + 3) σ A * spatialNorm n T 0 (spatialGradVec h) ≤
        C_termB2 / C_in * ((1 + spatialHolderNorm n T (m + 4) σ u) * spatialNorm n T m R) := by
      refine hp2.trans_eq ?_
      dsimp only [C_termB2]
      field_simp [hC_in.ne']
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hp1' hp2') hC_in.le
    refine hTermB.2.trans (hsum.trans_eq ?_)
    rw [mul_add, ← mul_assoc C_in (C_termB1 / C_in) _, ← mul_assoc C_in (C_termB2 / C_in) _,
      mul_div_cancel₀ _ hC_in.ne', mul_div_cancel₀ _ hC_in.ne']
    ring
  -- Term C: quadratic remainder
  have hTermC := hquad T R_ball M_H hM_H hu_hol4 hh_hol4 hball_uh
  have hTermC_norm : spatialHolderNorm n T (m + 3) σ (viscousQuadRem H u h) ≤
      C_quad1 * ((1 + spatialHolderNorm n T (m + 4) σ u) * spatialNorm n T m R) +
        C_quad2 * (ε ^ (-(1 + σ) / 2) * θ ^ (4 : ℝ) * (spatialNorm n T m R) ^ 2) := by
    have hu2_le : spatialNorm n T 2 u ≤ M :=
      (spatialNorm_mono (hu_cb4.bounded.mono (by omega : m + 1 ≤ m + 4))
        (by omega : 2 ≤ m + 1)).trans hu_low
    have hM1_bd : 1 + spatialNorm n T 2 u + spatialNorm n T 2 h ≤ M_1 := by
      dsimp only [M_1]; linarith
    have h1uh_nn : 0 ≤ 1 + spatialNorm n T 2 u + spatialNorm n T 2 h :=
      add_nonneg (add_nonneg zero_le_one (spatialNorm_nonneg _ _ _ _)) (spatialNorm_nonneg _ _ _ _)
    have hM1p := pow_le_pow_left₀ h1uh_nn hM1_bd (m + 3)
    have hh4_nn := spatialHolderNorm_nonneg n T (m + 4) σ h
    have hh1_nn := spatialNorm_nonneg n T 1 h
    have hh1_bd1 : spatialNorm n T 1 h ≤ C_h1 :=
      hh1_le.trans ((mul_le_of_le_one_right hCh1.le hRm_le1))
    have hq1_le : (1 + spatialNorm n T 2 u + spatialNorm n T 2 h) ^ (m + 3) *
          (1 + spatialHolderNorm n T (m + 4) σ u + spatialHolderNorm n T (m + 4) σ h) *
          (spatialNorm n T 1 h) ^ 2 +
          spatialHolderNorm n T (m + 4) σ h * spatialNorm n T 1 h ≤
        M_1 ^ (m + 3) * C_h1 ^ 2 * ((1 + spatialHolderNorm n T (m + 4) σ u) * spatialNorm n T m R) +
          (M_1 ^ (m + 3) * C_h1 + 1) *
            (spatialHolderNorm n T (m + 4) σ h * spatialNorm n T 1 h) := by
      have ha1 : (1 + spatialNorm n T 2 u + spatialNorm n T 2 h) ^ (m + 3) *
            (1 + spatialHolderNorm n T (m + 4) σ u) * (spatialNorm n T 1 h) ^ 2 ≤
          M_1 ^ (m + 3) * C_h1 ^ 2 *
            ((1 + spatialHolderNorm n T (m + 4) σ u) * spatialNorm n T m R) := by
        have hsq : (spatialNorm n T 1 h) ^ 2 ≤ C_h1 ^ 2 * spatialNorm n T m R := by
          have hs := pow_le_pow_left₀ hh1_nn hh1_le 2
          rw [mul_pow] at hs
          exact hs.trans (mul_le_mul_of_nonneg_left hRmq_le (sq_nonneg C_h1))
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hM1p h1u4_nn) hsq
          (sq_nonneg _) (mul_nonneg (pow_nonneg hM1_nn _) h1u4_nn)
        exact hmul.trans_eq (by ring)
      have ha2 : (1 + spatialNorm n T 2 u + spatialNorm n T 2 h) ^ (m + 3) *
            spatialHolderNorm n T (m + 4) σ h * (spatialNorm n T 1 h) ^ 2 ≤
          M_1 ^ (m + 3) * C_h1 * (spatialHolderNorm n T (m + 4) σ h * spatialNorm n T 1 h) := by
        have hsq : (spatialNorm n T 1 h) ^ 2 ≤ C_h1 * spatialNorm n T 1 h := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hh1_bd1 hh1_nn
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hM1p hh4_nn) hsq
          (sq_nonneg _) (mul_nonneg (pow_nonneg hM1_nn _) hh4_nn)
        exact hmul.trans_eq (by ring)
      calc _ = (1 + spatialNorm n T 2 u + spatialNorm n T 2 h) ^ (m + 3) *
                (1 + spatialHolderNorm n T (m + 4) σ u) * (spatialNorm n T 1 h) ^ 2 +
              ((1 + spatialNorm n T 2 u + spatialNorm n T 2 h) ^ (m + 3) *
                spatialHolderNorm n T (m + 4) σ h * (spatialNorm n T 1 h) ^ 2 +
                spatialHolderNorm n T (m + 4) σ h * spatialNorm n T 1 h) := by ring
        _ ≤ _ := add_le_add ha1 ((add_le_add ha2 le_rfl).trans_eq (by ring))
    have hhh_prod : spatialHolderNorm n T (m + 4) σ h * spatialNorm n T 1 h ≤
        C_hN1s * C_h1 * (ε ^ (-(1 + σ) / 2) * θ ^ (4 : ℝ) * (spatialNorm n T m R) ^ 2) :=
      (mul_le_mul hhN1s hh1_le hh1_nn
        (mul_nonneg (mul_nonneg (mul_nonneg hChN1s.le (Real.rpow_nonneg hε0.le _))
          (Real.rpow_nonneg hθ_pos.le _)) hRm_nn)).trans_eq (by ring)
    have hq_nn := add_nonneg (mul_nonneg (pow_nonneg hM1_nn (m + 3)) hCh1.le) zero_le_one
    have hcomb := hq1_le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hhh_prod hq_nn))
    have hfull := hTermC.2.trans (mul_le_mul_of_nonneg_left hcomb (mul_nonneg hC_q.le hMH_nn))
    exact hfull.trans_eq (by dsimp only [C_quad1, C_quad2]; ring)
  -- Assemble all 3 terms
  have h12_hol := hTermA_hol.add hTermB.1
  rw [spatialHolderNorm_congr hres_eq]
  have htri := (spatialHolderNorm_add_le h12_hol hTermC.1).trans
    (add_le_add (spatialHolderNorm_add_le hTermA_hol hTermB.1) le_rfl)
  have hrest :
      (C_termB2 * ((1 + spatialHolderNorm n T (m + 4) σ u) * spatialNorm n T m R) +
        C_termB1 * (ε ^ (-(1 + σ) / 2) * θ ^ (4 : ℝ) * (θ ^ (-(m : ℝ)) * spatialNorm n T m R))) +
      (C_quad1 * ((1 + spatialHolderNorm n T (m + 4) σ u) * spatialNorm n T m R) +
        C_quad2 * (ε ^ (-(1 + σ) / 2) * θ ^ (4 : ℝ) * (spatialNorm n T m R) ^ 2)) ≤
      C_B * ((1 + spatialHolderNorm n T (m + 4) σ u) * spatialNorm n T m R +
        ε ^ (-(1 + σ) / 2) * θ ^ (4 : ℝ) *
          (θ ^ (-(m : ℝ)) * spatialNorm n T m R + (spatialNorm n T m R) ^ 2)) := by
    have hc1 : C_termB2 + C_quad1 ≤ C_B := by
      dsimp only [C_B]
      exact le_add_of_le_of_nonneg (le_max_left _ _) zero_le_one
    have hc2 : C_termB1 ≤ C_B := by
      dsimp only [C_B]
      exact le_add_of_le_of_nonneg (le_max_of_le_right (le_max_left _ _)) zero_le_one
    have hc3 : C_quad2 ≤ C_B := by
      dsimp only [C_B]
      exact le_add_of_le_of_nonneg (le_max_of_le_right (le_max_right _ _)) zero_le_one
    have ht1 := mul_le_mul_of_nonneg_right hc1 (mul_nonneg h1u4_nn hRm_nn)
    have hep_nn := mul_nonneg (Real.rpow_nonneg hε0.le (-(1 + σ) / 2))
      (Real.rpow_nonneg hθ_pos.le (4 : ℝ))
    have ht2 := mul_le_mul_of_nonneg_right hc2
      (mul_nonneg hep_nn (mul_nonneg (Real.rpow_nonneg hθ_pos.le (-(m : ℝ))) hRm_nn))
    have ht3 := mul_le_mul_of_nonneg_right hc3
      (mul_nonneg hep_nn (sq_nonneg (spatialNorm n T m R)))
    linarith
  exact (htri.trans ((add_le_add (add_le_add hTermA_norm hTermB_norm) hTermC_norm).trans_eq
    (add_assoc _ _ _))).trans (add_le_add le_rfl hrest)

/-! ### Step 3 Bootstrap Induction (`main_short.tex:1575-1832`) -/

private lemma rpow_neg_le_scale_rpow_mul {θ₀ χ μ p ε : ℝ} (hθ0 : 2 ≤ θ₀) (hχ : 1 < χ)
    (hμ0 : 0 ≤ μ) (hp : 0 ≤ p) (_hε : 0 < ε) (hboot : θ₀ ^ (-μ) ≤ ε) (k : ℕ) :
    ε ^ (-p) ≤ (nmScale θ₀ χ k) ^ (p * μ) := by
  have hθ_pos : 0 < θ₀ := by linarith
  have hθμ_pos : 0 < θ₀ ^ (-μ) := Real.rpow_pos_of_pos hθ_pos _
  have h1 : ε ^ (-p) ≤ (θ₀ ^ (-μ)) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos hθμ_pos hboot (neg_nonpos.mpr hp)
  have h2 : (θ₀ ^ (-μ)) ^ (-p) = θ₀ ^ (p * μ) := by
    rw [← Real.rpow_mul hθ_pos.le]; congr 1; ring
  have h3 : θ₀ ^ (p * μ) ≤ (nmScale θ₀ χ k) ^ (p * μ) :=
    Real.rpow_le_rpow hθ_pos.le (nmScale_ge_theta0 (by linarith) hχ.le k) (mul_nonneg hp hμ0)
  exact h1.trans (h2 ▸ h3)

/-- Global `(ε, θ₀)`-uniform strong induction for Theorem 6.1 (`main_short.tex:1575-1832`).
For fixed `n, m, N_* ≥ m + 3, K, T > 0, μ ∈ [0, 1), H` and an initial norm bound `L`,
choose `Θ_star ≥ 2`, `M ≥ 0`, `C_step > 0` uniformly in `g, u⁰, ε, θ₀`. Whenever
`Θ_star ≤ θ₀`, `θ₀ ^ (-μ) ≤ ε ≤ 1`, and `|R₀|_m ≤ θ₀ ^ (-nmExpA)`, the Newton iterates
`u^k = nmSeq ... k` and residuals `R_k = nmRes ... k` satisfy `|R_k|_m ≤ θ_k ^ (-a)`,
`|u^k|_{m+1} ≤ M`, and `|u^{k+1} - u^k|_{m+1} ≤ C_step * θ_k ^ (1 - a)` for all `k : ℕ`. -/
theorem nm_bootstrap_induction (n m Nstar : ℕ) (hm : 1 ≤ m) (hNstar : m + 3 ≤ Nstar)
    (K : SmoothingKernel n Nstar) {T μ : ℝ} (hT : 0 < T) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (H : Euc n → Euc n → ℝ) (hH : HamLocalSmooth n (m + 6) H) {L : ℝ} (hL : 0 ≤ L) :
    ∃ Θ_star M C_step : ℝ, 2 ≤ Θ_star ∧ 0 ≤ M ∧ 0 < C_step ∧
      ∀ {g : Euc n → ℝ} {u0 : Euc n → ℝ → ℝ} (hu0 : InitGuessSmooth n m T g u0),
        spatialNorm n T (m + 6) u0 ≤ L → spatialNorm n T (m + 4) (timeDeriv T u0) ≤ L →
      ∀ {ε θ₀ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : 2 ≤ θ₀),
        Θ_star ≤ θ₀ → θ₀ ^ (-μ) ≤ ε →
        spatialNorm n T m (viscousResidual T ε H u0) ≤ θ₀ ^ (-nmExpA) →
        ∀ k : ℕ,
          let θ_k := nmScale θ₀ (nmExpChi μ) k
          spatialNorm n T m (nmRes hm hT hε hε1 hθ (nmExpChi_gt_one hμ1)
            (nmSigma_pos hμ0 hμ1).le (nmSigma_lt_one hμ0 hμ1) K hH hu0 k) ≤
            θ_k ^ (-nmExpA) ∧
          spatialNorm n T (m + 1) (nmSeq hm hT hε hε1 hθ (nmExpChi_gt_one hμ1)
            (nmSigma_pos hμ0 hμ1).le (nmSigma_lt_one hμ0 hμ1) K hH hu0 k) ≤ M ∧
          spatialNorm n T (m + 1) (nmCorr hm hT hε hε1 hθ (nmExpChi_gt_one hμ1)
            (nmSigma_pos hμ0 hμ1).le (nmSigma_lt_one hμ0 hμ1) K hH hu0 k) ≤
            C_step * θ_k ^ (1 - nmExpA) := by
  let a : ℝ := nmExpA
  let σ : ℝ := nmSigma μ
  let p : ℝ := nmExpP μ
  let χ : ℝ := nmExpChi μ
  let ω_exp : ℝ := nmOmega μ
  have ha_gt1 : 1 < a := nmExpA_gt_one
  have hσ0 : 0 ≤ σ := (nmSigma_pos hμ0 hμ1).le
  have hσ1 : σ < 1 := nmSigma_lt_one hμ0 hμ1
  have hp_pos : 0 < p := nmExpP_pos hμ0 hμ1
  have hχ_gt1 : 1 < χ := nmExpChi_gt_one hμ1
  have hω_pos : 0 < ω_exp := nmOmega_pos hμ0 hμ1
  let M : ℝ := L + 1
  have hM_nn : 0 ≤ M := add_nonneg hL zero_le_one
  -- The same Hölder bound applies to the initial guess and its trace.
  let M_u04 : ℝ := (1 + (n : ℝ)) * L
  let M_u0g : ℝ := M_u04 + M_u04
  have hMu04_nn : 0 ≤ M_u04 := mul_nonneg (by positivity) hL
  have hMu0g_nn : 0 ≤ M_u0g := add_nonneg hMu04_nn hMu04_nn
  obtain ⟨M_R0, hMR0_nn, hR0_spec⟩ :=
    InitGuessSmooth.R0_reg_and_uniform_bound (T := T) hσ0 hσ1 hH hL
  obtain ⟨C_68, hC68_pos, h68⟩ := proposition_6_8_onestep_estimate n m (m + 3) Nstar hm (by omega)
    K hT hσ0 hσ1 (by
      have h1 : ((m + 3 : ℕ) : ℝ) ≤ (Nstar : ℝ) := by exact_mod_cast hNstar
      linarith) hM_nn H
    (fun R hR ↦ let ⟨M', hM'⟩ := hH R hR; ⟨M', hM'.mono (by omega : m + 2 ≤ m + 6)⟩)
    L hL
  obtain ⟨_C_h1, C_hNs, C_hN1s, _hCh1, hChNs, hChN1s, hcorr⟩ :=
    nm_corr_step_bounds n m Nstar hm K hT hσ0 hσ1 hM_nn H hH L hL
  obtain ⟨_C_c3, _hCc3, hstep_hol⟩ :=
    corollary_6_6_step_holder n m (m + 3) Nstar hm (by omega) K hT hσ0 hσ1
  obtain ⟨C_ρ, C_B, hCρ_ge1, hCB_pos, hrec⟩ := nm_res_holder_step_rec n m Nstar hm hNstar K hT hσ0
    hσ1 hM_nn hC68_pos.le H hH M_u04 hMu04_nn
  obtain ⟨C_tail, hCtail, htail⟩ := nm_superexp_tail_sum ha_gt1 hχ_gt1
  obtain ⟨C_hi3, hChi3, hhi3⟩ :=
    nm_high_sum_le (show 0 < 3 - a by dsimp only [a]; rw [nmExpA]; norm_num) hχ_gt1
  obtain ⟨C_hi4, hChi4, hhi4⟩ :=
    nm_high_sum_le (show 0 < 4 - a by dsimp only [a]; rw [nmExpA]; norm_num) hχ_gt1
  let d_exp : ℝ := 4 - a - min a (m : ℝ)
  have hd_pos : 0 < d_exp := by
    dsimp only [d_exp, a]; rw [nmExpA]; linarith [min_le_left (3 / 2 : ℝ) (m : ℝ)]
  have hd_le_3a : d_exp ≤ 3 - a := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have hmin1 : (1 : ℝ) ≤ min a (m : ℝ) := le_min (by dsimp only [a]; rw [nmExpA]; norm_num) hm1
    dsimp only [d_exp]; linarith
  have hdrop_pos : 0 < d_exp * (1 - 1 / χ) :=
    mul_pos hd_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr hχ_gt1))
  let C_u4_fac : ℝ := 1 + M_u04 + C_hN1s * C_hi4
  let C_rec : ℝ := C_B * (C_u4_fac + 2)
  let C_Y : ℝ := max M_R0 (2 * C_rec)
  let C_ug : ℝ := M_u0g + C_hNs * C_hi3
  let C_sm_tot : ℝ := C_68 * (C_Y + C_ug)
  let K_tot : ℝ := 2 * max C_sm_tot C_68
  have hCu4_nn : 0 ≤ C_u4_fac :=
    add_nonneg (add_nonneg zero_le_one hMu04_nn) (mul_nonneg hChN1s.le hChi4.le)
  have hCrec_nn : 0 ≤ C_rec := mul_nonneg hCB_pos.le (add_nonneg hCu4_nn (by norm_num))
  have hCY_nn : 0 ≤ C_Y := le_max_of_le_left hMR0_nn
  have hCug_nn : 0 ≤ C_ug := add_nonneg hMu0g_nn (mul_nonneg hChNs.le hChi3.le)
  have hKtot_pos : 0 < K_tot := by
    have : 0 < max C_sm_tot C_68 := lt_of_lt_of_le hC68_pos (le_max_right _ _)
    dsimp only [K_tot]; linarith
  obtain ⟨Θ₁, hΘ1_ge2, hΘ1⟩ :=
    exists_rpow_neg_mul_le_one (mul_pos hC68_pos hCtail) (by linarith : 0 < a - 1)
  obtain ⟨Θ₂, hΘ2_ge2, hΘ2⟩ :=
    exists_rpow_neg_mul_le_one (show 0 < 2 * C_ρ by linarith) hdrop_pos
  obtain ⟨Θ₃, hΘ3_ge2, hΘ3⟩ := exists_rpow_neg_mul_le_one hKtot_pos hω_pos
  let Θ_star : ℝ := max Θ₁ (max Θ₂ Θ₃)
  have hΘ_ge2 : 2 ≤ Θ_star := le_max_of_le_left hΘ1_ge2
  refine ⟨Θ_star, M, C_68, hΘ_ge2, hM_nn, hC68_pos,
    fun {g u0} hu0 hu0_bd ht0_bd {ε θ₀} hε hε1 hθ hΘ_le hboot hR0 ↦ ?_⟩
  have hu0_m1 := (spatialNorm_mono hu0.spatial_cb.bounded (by omega : m + 1 ≤ m + 6)).trans hu0_bd
  have hu0_m1_le : spatialNorm n T (m + 1) u0 ≤ M :=
    hu0_m1.trans (le_add_of_nonneg_right zero_le_one)
  have hg_cb := hu0.g_cb hT
  have hg_hol := hu0.g_holder hT hσ0 hσ1
  have hg5 := (spatialNorm_mono hg_cb.bounded (by omega : m + 5 ≤ m + 6)).trans
    ((hu0.trace_norm_le hT).trans hu0_bd)
  have hg2 := (spatialNorm_mono (hg_cb.bounded.mono (by omega : m + 5 ≤ m + 6))
    (by omega : m + 2 ≤ m + 5)).trans hg5
  have hL_le : L ≤ M_u04 := le_mul_of_one_le_left hL (by simp)
  have hhol : ∀ {v : Euc n → ℝ → ℝ}, HasBoundedSpatialDerivs n T (m + 5) v →
      spatialNorm n T (m + 5) v ≤ L → spatialHolderNorm n T (m + 4) σ v ≤ M_u04 :=
    fun {_} hv hvL ↦ (spatialHolderNorm_le_of_bounded_succ hv hσ0 hσ1.le).trans
      (mul_le_mul_of_nonneg_left hvL (by positivity))
  have hg4 := hhol (hg_cb.bounded.mono (by omega)) hg5
  have hu4 := hhol (hu0.spatial_cb.bounded.mono (by omega : m + 5 ≤ m + 6))
    ((spatialNorm_mono hu0.spatial_cb.bounded (by omega)).trans hu0_bd)
  have hu0_hol4 := hu0.u0_holder hσ0 hσ1
  have hu0g_hol3 := (hu0_hol4.sub hg_hol).mono (by omega : m + 3 ≤ m + 4)
  have hug3 : spatialHolderNorm n T (m + 3) σ (fun y s ↦ u0 y s - g y) ≤ M_u0g :=
    (spatialHolderNorm_mono (hu0_hol4.sub hg_hol) (by omega : m + 3 ≤ m + 4)).trans
      ((spatialHolderNorm_sub_le hu0_hol4 hg_hol).trans (add_le_add hu4 hg4))
  have hg3 := hg_hol.mono (by omega : m + 3 ≤ m + 4)
  have hΘ1_le : Θ₁ ≤ θ₀ := (le_max_left _ _).trans hΘ_le
  have hΘ2_le : Θ₂ ≤ θ₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hΘ_le
  have hΘ3_le : Θ₃ ≤ θ₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hΘ_le
  let uSeq := nmSeq hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0
  let hSeq := nmCorr hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0
  let RSeq := nmRes hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0
  let stSeq := nmStateSeq hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0
  let θSeq := nmScale θ₀ χ
  have hθSeq_pos : ∀ j : ℕ, 0 < θSeq j := fun j ↦ nmScale_pos hθ hχ_gt1 j
  have hθSeq_ge2 : ∀ j : ℕ, 2 ≤ θSeq j := fun j ↦ nmScale_ge_two hθ hχ_gt1 j
  have hθSeq_ge1 : ∀ j : ℕ, 1 ≤ θSeq j := fun j ↦ by linarith [hθSeq_ge2 j]
  have hep_ge1 : 1 ≤ ε ^ (-p) := by
    rw [Real.rpow_neg hε.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hε p)).mpr (Real.rpow_le_one hε.le hε1 hp_pos.le)
  have hep_le_scale : ∀ j : ℕ, ε ^ (-p) ≤ θSeq j ^ (p * μ) :=
    rpow_neg_le_scale_rpow_mul hθ hχ_gt1 hμ0 hp_pos.le hε hboot
  have hneg_p : -(1 + σ) / 2 = -p := by dsimp only [p, nmExpP, σ]; ring
  have h_step_h : ∀ j : ℕ,
      spatialNorm n T m (RSeq j) ≤ θSeq j ^ (-a) →
      spatialNorm n T (m + 1) (uSeq j) ≤ M →
      spatialNorm n T (m + 1) (hSeq j) ≤ C_68 * θSeq j ^ (1 - a) ∧
        spatialHolderNorm n T (m + 3) σ (hSeq j) ≤ C_hNs * ε ^ (-p) * θSeq j ^ (3 - a) ∧
        spatialHolderNorm n T (m + 4) σ (hSeq j) ≤ C_hN1s * ε ^ (-p) * θSeq j ^ (4 - a) ∧
        HasFiniteSpatialHolder n T (m + 4) σ (hSeq j) := by
    intro j hRj hu_j
    have hθj1 := hθSeq_ge1 j
    have hθj_pos := hθSeq_pos j
    have hsol_j := nmCorr_solves hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0 j
    have hRj_1 : spatialNorm n T 1 (RSeq j) ≤ 1 := by
      have h1 := (spatialNorm_mono ((stSeq j).res_cb.bounded.mono (by omega : m ≤ m + 3))
        hm).trans hRj
      exact h1.trans (Real.rpow_le_one_of_one_le_of_nonpos hθj1 (by linarith))
    have h68_j := h68 g hg3 hg2 hε hε1 hθj1 (stSeq j).classical hu_j
      ((stSeq j).u_cb.mono (by omega : m + 3 ≤ m + 4))
      ((stSeq j).u_holder.mono (by omega : m + 3 ≤ m + 4))
      (fun _ _ _ ↦ rfl) (stSeq j).res_cb hRj_1 (stSeq j).res_holder hsol_j.1
    have hcorr_j := hcorr g hg_cb hg5 hε hε1 hθj1 ((stSeq j).u_cb.mono (Nat.zero_le _)) hu_j
      ((stSeq j).u_cb.bounded.mono (by omega : m + 1 ≤ m + 4))
      ((stSeq j).res_cb.mono (by omega : m ≤ m + 3)) hsol_j.1
    have hb_cb := nm_drift_cb hθj1 K hH hg_cb ((stSeq j).u_cb.mono (Nat.zero_le _))
    have hh_hol := (hstep_hol hε hε1 hθj1 (hb_cb.mono (by omega))
      ((stSeq j).res_cb.mono (by omega : m ≤ m + 3)) hsol_j.1).1
    have hm1 : spatialNorm n T (m + 1) (hSeq j) ≤ C_68 * θSeq j ^ (1 - a) := by
      refine h68_j.2.1.trans ?_
      have hmul := mul_le_mul_of_nonneg_left hRj (mul_nonneg hC68_pos.le hθj_pos.le)
      refine hmul.trans_eq ?_
      have hth : θSeq j * θSeq j ^ (-a) = θSeq j ^ (1 - a) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (θSeq j)]
        rw [← Real.rpow_add hθj_pos, sub_eq_add_neg]
      rw [mul_assoc, hth]
    have hN3 : spatialHolderNorm n T (m + 3) σ (hSeq j) ≤
        C_hNs * ε ^ (-p) * θSeq j ^ (3 - a) := by
      have hm_le := mul_le_mul_of_nonneg_left hRj
        (mul_nonneg (mul_nonneg hChNs.le (Real.rpow_nonneg hε.le (-p)))
          (Real.rpow_nonneg hθj_pos.le (3 : ℝ)))
      have hth : θSeq j ^ (3 : ℝ) * θSeq j ^ (-a) = θSeq j ^ (3 - a) := by
        rw [← Real.rpow_add hθj_pos, sub_eq_add_neg]
      rw [hneg_p] at hcorr_j
      exact hcorr_j.2.1.trans (hm_le.trans_eq (by rw [mul_assoc, hth]))
    have hN4 : spatialHolderNorm n T (m + 4) σ (hSeq j) ≤
        C_hN1s * ε ^ (-p) * θSeq j ^ (4 - a) := by
      have hm_le := mul_le_mul_of_nonneg_left hRj
        (mul_nonneg (mul_nonneg hChN1s.le (Real.rpow_nonneg hε.le (-p)))
          (Real.rpow_nonneg hθj_pos.le (4 : ℝ)))
      have hth : θSeq j ^ (4 : ℝ) * θSeq j ^ (-a) = θSeq j ^ (4 - a) := by
        rw [← Real.rpow_add hθj_pos, sub_eq_add_neg]
      rw [hneg_p] at hcorr_j
      exact hcorr_j.2.2.trans (hm_le.trans_eq (by rw [mul_assoc, hth]))
    exact ⟨hm1, hN3, hN4, hh_hol⟩
  have hP : ∀ k : ℕ,
      (∀ j ≤ k, spatialNorm n T m (RSeq j) ≤ θSeq j ^ (-a) ∧
        spatialNorm n T (m + 1) (uSeq j) ≤ M) ∧
      (∀ i < k, spatialNorm n T (m + 1) (hSeq i) ≤ C_68 * θSeq i ^ (1 - a) ∧
        spatialHolderNorm n T (m + 3) σ (hSeq i) ≤ C_hNs * ε ^ (-p) * θSeq i ^ (3 - a) ∧
        spatialHolderNorm n T (m + 4) σ (hSeq i) ≤ C_hN1s * ε ^ (-p) * θSeq i ^ (4 - a) ∧
        HasFiniteSpatialHolder n T (m + 4) σ (hSeq i)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun j hj ↦ ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
      obtain rfl := Nat.le_zero.mp hj
      have hR0' : spatialNorm n T m (RSeq 0) ≤ θSeq 0 ^ (-a) := by
        dsimp only [RSeq, nmRes]; rw [nmSeq_zero]; simpa only [θSeq, nmScale_zero] using hR0
      have hu0' : spatialNorm n T (m + 1) (uSeq 0) ≤ M := by
        dsimp only [uSeq]; rw [nmSeq_zero]; exact hu0_m1_le
      exact ⟨hR0', hu0'⟩
    | succ k ih =>
      obtain ⟨ih_j, ih_i⟩ := ih
      have hhk := h_step_h k (ih_j k le_rfl).1 (ih_j k le_rfl).2
      have hi_succ : ∀ i < k + 1,
          spatialNorm n T (m + 1) (hSeq i) ≤ C_68 * θSeq i ^ (1 - a) ∧
          spatialHolderNorm n T (m + 3) σ (hSeq i) ≤ C_hNs * ε ^ (-p) * θSeq i ^ (3 - a) ∧
          spatialHolderNorm n T (m + 4) σ (hSeq i) ≤ C_hN1s * ε ^ (-p) * θSeq i ^ (4 - a) ∧
          HasFiniteSpatialHolder n T (m + 4) σ (hSeq i) := fun i hi ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | rfl
        · exact ih_i i hi_lt
        · exact hhk
      -- Step 1: `|u^{k+1}|_{m+1} ≤ M`
      have hu_k1_m1 : spatialNorm n T (m + 1) (uSeq (k + 1)) ≤ M := by
        have hdiff_eq : uSeq (k + 1) =
            fun x t ↦ u0 x t + ∑ r ∈ Finset.range (k + 1), hSeq r x t := by
          ext x t
          have hs := nmSeq_sub_eq_sum_corr hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0 0 (k + 1) x t
          simp only [Nat.zero_add, nmSeq_zero] at hs
          calc uSeq (k + 1) x t
              = u0 x t +
                  (nmSeq hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0 (k + 1) x t - u0 x t) := by
                dsimp only [uSeq]; ring
            _ = u0 x t + ∑ r ∈ Finset.range (k + 1), hSeq r x t := by rw [hs]
        have hsum_bd := spatialNorm_finset_sum_le (Finset.range (k + 1)) (n := n) (m := m + 1)
          (T := T) hSeq fun r _ ↦
            ((nmCorr_solves hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0 r).2.bounded.mono
              (by omega : m + 1 ≤ m + 4))
        have hsum_tail : ∑ r ∈ Finset.range (k + 1), spatialNorm n T (m + 1) (hSeq r) ≤
            C_68 * (C_tail * θ₀ ^ (1 - a)) := by
          have hterm := Finset.sum_le_sum fun r hr ↦ (hi_succ r (Finset.mem_range.mp hr)).1
          have htl := htail hθ 0 (k + 1)
          simp only [Nat.zero_add, nmScale_zero] at htl
          rw [← Finset.mul_sum] at hterm
          exact hterm.trans (mul_le_mul_of_nonneg_left htl hC68_pos.le)
        have hth1 : C_68 * (C_tail * θ₀ ^ (1 - a)) ≤ 1 := by
          have h1 := hΘ1 hΘ1_le
          have heq : C_68 * C_tail * θ₀ ^ (-(a - 1)) = C_68 * (C_tail * θ₀ ^ (1 - a)) := by
            rw [show -(a - 1) = 1 - a by ring]; ring
          exact heq ▸ h1
        rw [hdiff_eq]
        exact (spatialNorm_add_le (hu0.spatial_cb.bounded.mono (by omega : m + 1 ≤ m + 6))
          hsum_bd.1).trans (add_le_add hu0_m1 (hsum_bd.2.trans (hsum_tail.trans hth1)))
      -- Step 2: high-norm bounds on `u^i` and `u^k - \bar g`
      have hu_high : ∀ i ≤ k, 1 + spatialHolderNorm n T (m + 4) σ (uSeq i) ≤
          C_u4_fac * ε ^ (-p) * θSeq i ^ ((4 - a) / χ) := by
        intro i hi
        have hdiff_eq : uSeq i = fun x t ↦ u0 x t + ∑ r ∈ Finset.range i, hSeq r x t := by
          ext x t
          have hs := nmSeq_sub_eq_sum_corr hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0 0 i x t
          simp only [Nat.zero_add, nmSeq_zero] at hs
          calc uSeq i x t
              = u0 x t +
                  (nmSeq hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0 i x t - u0 x t) := by
                dsimp only [uSeq]; ring
            _ = u0 x t + ∑ r ∈ Finset.range i, hSeq r x t := by rw [hs]
        have hsum_hol := spatialHolderNorm_finset_sum_le (Finset.range i) (n := n) (s := m + 4)
          (T := T) (σ := σ) hSeq fun r hr ↦
            (ih_i r ((Finset.mem_range.mp hr).trans_le hi)).2.2.2
        have hsum_hi4 : ∑ r ∈ Finset.range i, spatialHolderNorm n T (m + 4) σ (hSeq r) ≤
            C_hN1s * C_hi4 * ε ^ (-p) * θSeq i ^ ((4 - a) / χ) := by
          have hterm := Finset.sum_le_sum fun r hr ↦
            (ih_i r ((Finset.mem_range.mp hr).trans_le hi)).2.2.1
          have h4 := hhi4 hθ i
          have h4' : ∑ r ∈ Finset.range i, C_hN1s * ε ^ (-p) * θSeq r ^ (4 - a) =
              C_hN1s * ε ^ (-p) * ∑ r ∈ Finset.range i, θSeq r ^ (4 - a) := by
            rw [← Finset.mul_sum]
          rw [h4'] at hterm
          exact hterm.trans ((mul_le_mul_of_nonneg_left h4 (mul_nonneg hChN1s.le
            (Real.rpow_nonneg hε.le _))).trans_eq (by ring))
        have hu_bd : spatialHolderNorm n T (m + 4) σ (uSeq i) ≤
            M_u04 + C_hN1s * C_hi4 * ε ^ (-p) * θSeq i ^ ((4 - a) / χ) := by
          rw [hdiff_eq]
          exact (spatialHolderNorm_add_le hu0_hol4 hsum_hol.1).trans
            (add_le_add hu4 (hsum_hol.2.trans hsum_hi4))
        have h1_le : 1 ≤ ε ^ (-p) * θSeq i ^ ((4 - a) / χ) :=
          one_mul (1 : ℝ) ▸ mul_le_mul hep_ge1
            (Real.one_le_rpow (hθSeq_ge1 i) (div_nonneg (by dsimp only [a]; rw [nmExpA]; norm_num)
              (by linarith)))
            zero_le_one (Real.rpow_nonneg hε.le _)
        have hfac : 1 + M_u04 ≤ (1 + M_u04) * (ε ^ (-p) * θSeq i ^ ((4 - a) / χ)) :=
          (mul_one (1 + M_u04)).symm.trans_le
            (mul_le_mul_of_nonneg_left h1_le (add_nonneg zero_le_one hMu04_nn))
        calc 1 + spatialHolderNorm n T (m + 4) σ (uSeq i)
            ≤ 1 + (M_u04 + C_hN1s * C_hi4 * ε ^ (-p) * θSeq i ^ ((4 - a) / χ)) :=
              add_le_add le_rfl hu_bd
          _ = (1 + M_u04) + C_hN1s * C_hi4 * (ε ^ (-p) * θSeq i ^ ((4 - a) / χ)) := by
              rw [← add_assoc, mul_assoc (C_hN1s * C_hi4)]
          _ ≤ (1 + M_u04) * (ε ^ (-p) * θSeq i ^ ((4 - a) / χ)) +
                C_hN1s * C_hi4 * (ε ^ (-p) * θSeq i ^ ((4 - a) / χ)) :=
              add_le_add hfac le_rfl
          _ = C_u4_fac * ε ^ (-p) * θSeq i ^ ((4 - a) / χ) := by
              rw [← add_mul, ← mul_assoc]
      have huk_g_hol : spatialHolderNorm n T (m + 3) σ (fun y s ↦ uSeq k y s - g y) ≤
          C_ug * ε ^ (-p) * θSeq k ^ ((3 - a) / χ) := by
        have hdiff_eq : (fun y s ↦ uSeq k y s - g y) =
            fun x t ↦ (u0 x t - g x) + ∑ r ∈ Finset.range k, hSeq r x t := by
          ext x t
          have hs := nmSeq_sub_eq_sum_corr hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0 0 k x t
          simp only [Nat.zero_add, nmSeq_zero] at hs
          calc uSeq k x t - g x
              = (u0 x t - g x) +
                  (nmSeq hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0 k x t - u0 x t) := by
                dsimp only [uSeq]; ring
            _ = (u0 x t - g x) + ∑ r ∈ Finset.range k, hSeq r x t := by rw [hs]
        have hsum_hol := spatialHolderNorm_finset_sum_le (Finset.range k) (n := n) (s := m + 3)
          (T := T) (σ := σ) hSeq fun r hr ↦
            ((ih_i r (Finset.mem_range.mp hr)).2.2.2.mono (by omega : m + 3 ≤ m + 4))
        have hsum_hi3 : ∑ r ∈ Finset.range k, spatialHolderNorm n T (m + 3) σ (hSeq r) ≤
            C_hNs * C_hi3 * ε ^ (-p) * θSeq k ^ ((3 - a) / χ) := by
          have hterm := Finset.sum_le_sum fun r hr ↦
            (ih_i r (Finset.mem_range.mp hr)).2.1
          have h3 := hhi3 hθ k
          have h3' : ∑ r ∈ Finset.range k, C_hNs * ε ^ (-p) * θSeq r ^ (3 - a) =
              C_hNs * ε ^ (-p) * ∑ r ∈ Finset.range k, θSeq r ^ (3 - a) := by
            rw [← Finset.mul_sum]
          rw [h3'] at hterm
          exact hterm.trans ((mul_le_mul_of_nonneg_left h3 (mul_nonneg hChNs.le
            (Real.rpow_nonneg hε.le _))).trans_eq (by ring))
        have h1_le : 1 ≤ ε ^ (-p) * θSeq k ^ ((3 - a) / χ) :=
          one_mul (1 : ℝ) ▸ mul_le_mul hep_ge1
            (Real.one_le_rpow (hθSeq_ge1 k) (div_nonneg (by dsimp only [a]; rw [nmExpA]; norm_num)
              (by linarith)))
            zero_le_one (Real.rpow_nonneg hε.le _)
        have hM_le : M_u0g ≤ M_u0g * (ε ^ (-p) * θSeq k ^ ((3 - a) / χ)) :=
          (mul_one M_u0g).symm.trans_le (mul_le_mul_of_nonneg_left h1_le hMu0g_nn)
        rw [hdiff_eq]
        calc spatialHolderNorm n T (m + 3) σ
                (fun x t ↦ (u0 x t - g x) + ∑ r ∈ Finset.range k, hSeq r x t)
            ≤ M_u0g + C_hNs * C_hi3 * ε ^ (-p) * θSeq k ^ ((3 - a) / χ) :=
              (spatialHolderNorm_add_le hu0g_hol3 hsum_hol.1).trans
                (add_le_add hug3 (hsum_hol.2.trans hsum_hi3))
          _ ≤ M_u0g * (ε ^ (-p) * θSeq k ^ ((3 - a) / χ)) +
                C_hNs * C_hi3 * (ε ^ (-p) * θSeq k ^ ((3 - a) / χ)) :=
              add_le_add hM_le (by rw [mul_assoc (C_hNs * C_hi3)])
          _ = C_ug * ε ^ (-p) * θSeq k ^ ((3 - a) / χ) := by
              rw [← add_mul, ← mul_assoc]
      -- Step 2: `|R_k|_{m+3, σ} ≤ C_Y ε^{-p} θ_k^{d/χ}` via `Y_i` (`main_short.tex:1780-1792`)
      have hRk_hol3 : spatialHolderNorm n T (m + 3) σ (RSeq k) ≤
          C_Y * ε ^ (-p) * θSeq k ^ (d_exp / χ) := by
        let Y : ℕ → ℝ := fun i ↦
          ε ^ p * θSeq i ^ (-d_exp / χ) * spatialHolderNorm n T (m + 3) σ (RSeq i)
        have hY0 : Y 0 ≤ M_R0 := by
          have hεp1 : ε ^ p ≤ 1 := Real.rpow_le_one hε.le hε1 hp_pos.le
          have hθp1 : θSeq 0 ^ (-d_exp / χ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (hθSeq_ge1 0)
              (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
          have hR0h : spatialHolderNorm n T (m + 3) σ (RSeq 0) ≤ M_R0 := by
            dsimp only [RSeq, nmRes]; rw [nmSeq_zero]
            exact (hR0_spec hu0 hu0_bd ht0_bd hε hε1).2.2
          have hp_le1 : ε ^ p * θSeq 0 ^ (-d_exp / χ) ≤ 1 :=
            (mul_le_mul hεp1 hθp1 (Real.rpow_nonneg (hθSeq_pos 0).le _) zero_le_one).trans_eq
              (one_mul 1)
          exact (mul_le_mul hp_le1 hR0h (spatialHolderNorm_nonneg _ _ _ _ _) zero_le_one).trans_eq
            (one_mul _)
        have hY_step : ∀ i < k, Y (i + 1) ≤ (1 / 2 : ℝ) * Y i + C_rec := by
          intro i hi_lt
          have hik' : i ≤ k := Nat.le_of_lt hi_lt
          have hseq_succ : RSeq (i + 1) =
              viscousResidual T ε H (fun y s ↦ (stSeq i).u y s +
                nmCorr hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0 i y s) := by
            dsimp only [RSeq, nmRes, stSeq, nmCorr]; congr 1
            ext y s; dsimp only [nmSeq]; ring
          have hhi_all := ih_i i hi_lt
          have hhi_2 : spatialNorm n T 2 (hSeq i) ≤ C_68 :=
            ((spatialNorm_mono ((nmCorr_solves hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1
              K hH hu0 i).2.bounded.mono (by omega : m + 1 ≤ m + 4))
              (by omega : 2 ≤ m + 1)).trans hhi_all.1).trans
              (mul_le_of_le_one_right hC68_pos.le
                (Real.rpow_le_one_of_one_le_of_nonpos (hθSeq_ge1 i) (by linarith [ha_gt1])))
          have hRi_m := (ih_j i hik').1
          have hRi_le1 : spatialNorm n T m (RSeq i) ≤ 1 :=
            hRi_m.trans (Real.rpow_le_one_of_one_le_of_nonpos (hθSeq_ge1 i) (by linarith))
          have hrec_i := hrec g hg_cb hg_hol (hg5.trans hL_le) hg4
            hε hε1 (hθSeq_ge1 i) (stSeq i).classical (stSeq i).td0
            (stSeq i).u_cb (stSeq i).u_holder (ih_j i hik').2 (stSeq i).res_cb
            (stSeq i).res_holder hRi_le1
            (nmCorr_solves hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0 i).2
            hhi_all.2.2.2 hhi_2 (nmCorr_solves hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0 i).1
          rw [hneg_p, ← hseq_succ] at hrec_i
          have hθi1 := hθSeq_ge1 i
          have hθi_pos := hθSeq_pos i
          have hRi_nn := spatialNorm_nonneg n T m (RSeq i)
          have hmin_a : min a (m : ℝ) ≤ a := min_le_left _ _
          have hmin_m : min a (m : ℝ) ≤ m := min_le_right _ _
          have h4_nn : 0 ≤ 4 - a := by dsimp only [a]; rw [nmExpA]; norm_num
          have ht1 : (1 + spatialHolderNorm n T (m + 4) σ (uSeq i)) * spatialNorm n T m (RSeq i) ≤
              C_u4_fac * ε ^ (-p) * θSeq i ^ d_exp := by
            have hm1 := mul_le_mul (hu_high i hik') hRi_m hRi_nn
              (mul_nonneg (mul_nonneg hCu4_nn (Real.rpow_nonneg hε.le _))
                (Real.rpow_nonneg hθi_pos.le _))
            have hth : θSeq i ^ ((4 - a) / χ) * θSeq i ^ (-a) ≤ θSeq i ^ d_exp := by
              rw [← Real.rpow_add hθi_pos]
              exact Real.rpow_le_rpow_of_exponent_le hθi1
                (by have := div_le_self h4_nn hχ_gt1.le; dsimp only [d_exp]; linarith)
            exact (hm1.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hth
              (mul_nonneg hCu4_nn (Real.rpow_nonneg hε.le _))).trans_eq (by ring))
          have ht2 : ε ^ (-p) * θSeq i ^ (4 : ℝ) *
                (θSeq i ^ (-(m : ℝ)) * spatialNorm n T m (RSeq i)) ≤
              ε ^ (-p) * θSeq i ^ d_exp := by
            have h2 := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hRi_m (Real.rpow_nonneg hθi_pos.le (-(m : ℝ))))
              (mul_nonneg (Real.rpow_nonneg hε.le (-p)) (Real.rpow_nonneg hθi_pos.le (4 : ℝ)))
            have hth : θSeq i ^ (4 : ℝ) * (θSeq i ^ (-(m : ℝ)) * θSeq i ^ (-a)) ≤
                θSeq i ^ d_exp := by
              rw [← Real.rpow_add hθi_pos, ← Real.rpow_add hθi_pos]
              exact Real.rpow_le_rpow_of_exponent_le hθi1 (by dsimp only [d_exp]; linarith)
            exact (h2.trans_eq (mul_assoc _ _ _)).trans
              (mul_le_mul_of_nonneg_left hth (Real.rpow_nonneg hε.le (-p)))
          have ht3 : ε ^ (-p) * θSeq i ^ (4 : ℝ) * (spatialNorm n T m (RSeq i)) ^ 2 ≤
              ε ^ (-p) * θSeq i ^ d_exp := by
            have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRi_nn hRi_m 2)
              (mul_nonneg (Real.rpow_nonneg hε.le (-p)) (Real.rpow_nonneg hθi_pos.le (4 : ℝ)))
            have hth : θSeq i ^ (4 : ℝ) * (θSeq i ^ (-a)) ^ 2 ≤ θSeq i ^ d_exp := by
              rw [← Real.rpow_natCast (θSeq i ^ (-a)) 2, ← Real.rpow_mul hθi_pos.le,
                ← Real.rpow_add hθi_pos]
              exact Real.rpow_le_rpow_of_exponent_le hθi1
                (by simp only [Nat.cast_ofNat]; dsimp only [d_exp]; linarith)
            exact (h1.trans_eq (mul_assoc _ _ _)).trans
              (mul_le_mul_of_nonneg_left hth (Real.rpow_nonneg hε.le (-p)))
          have hRi_rec : spatialHolderNorm n T (m + 3) σ (RSeq (i + 1)) ≤
              C_ρ * spatialHolderNorm n T (m + 3) σ (RSeq i) +
                C_rec * ε ^ (-p) * θSeq i ^ d_exp := by
            have hadd := mul_le_mul_of_nonneg_left
              (add_le_add ht1 ((le_of_eq (mul_add _ _ _)).trans (add_le_add ht2 ht3))) hCB_pos.le
            exact hrec_i.trans (add_le_add le_rfl (hadd.trans_eq (by dsimp only [C_rec]; ring)))
          have hscale_succ : θSeq (i + 1) ^ (-d_exp / χ) = θSeq i ^ (-d_exp) := by
            have hsc : θSeq (i + 1) = θSeq i ^ χ := nmScale_succ (by linarith) χ i
            rw [hsc, ← Real.rpow_mul hθi_pos.le, mul_div_cancel₀ (-d_exp) (by linarith : χ ≠ 0)]
          have hw_nn : 0 ≤ ε ^ p * θSeq i ^ (-d_exp) :=
            mul_nonneg (Real.rpow_nonneg hε.le p) (Real.rpow_nonneg hθi_pos.le _)
          have hcancel_wt : (ε ^ p * θSeq i ^ (-d_exp)) * (ε ^ (-p) * θSeq i ^ d_exp) = 1 := by
            have he1 : ε ^ p * ε ^ (-p) = 1 := by
              rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
            have ht1' : θSeq i ^ (-d_exp) * θSeq i ^ d_exp = 1 := by
              rw [← Real.rpow_add hθi_pos, neg_add_cancel, Real.rpow_zero]
            calc (ε ^ p * θSeq i ^ (-d_exp)) * (ε ^ (-p) * θSeq i ^ d_exp)
                = (ε ^ p * ε ^ (-p)) * (θSeq i ^ (-d_exp) * θSeq i ^ d_exp) := by ring
              _ = 1 := by rw [he1, ht1', mul_one]
          have hdrop_eq : θSeq i ^ (-d_exp) =
              θSeq i ^ (-d_exp * (1 - 1 / χ)) * θSeq i ^ (-d_exp / χ) := by
            rw [← Real.rpow_add hθi_pos]; congr 1; field_simp [show χ ≠ 0 by linarith]; ring
          have hCρ_half : C_ρ * θSeq i ^ (-d_exp * (1 - 1 / χ)) ≤ 1 / 2 := by
            rw [show -d_exp * (1 - 1 / χ) = -(d_exp * (1 - 1 / χ)) by ring]
            have hmono := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < θ₀)
              (nmScale_ge_theta0 (by linarith : 1 ≤ θ₀) hχ_gt1.le i) (neg_nonpos.mpr hdrop_pos.le)
            have h2 := hΘ2 hΘ2_le
            have h1 := mul_le_mul_of_nonneg_left hmono (by linarith : 0 ≤ 2 * C_ρ)
            linarith
          have hY_def : Y (i + 1) ≤
              (C_ρ * θSeq i ^ (-d_exp * (1 - 1 / χ))) * Y i + C_rec := by
            dsimp only [Y]; rw [hscale_succ]
            have hm := mul_le_mul_of_nonneg_left hRi_rec hw_nn
            refine hm.trans_eq ?_
            rw [mul_add, show ε ^ p * θSeq i ^ (-d_exp) * (C_rec * ε ^ (-p) * θSeq i ^ d_exp) =
              C_rec * ((ε ^ p * θSeq i ^ (-d_exp)) * (ε ^ (-p) * θSeq i ^ d_exp)) by ring,
              hcancel_wt, mul_one, hdrop_eq]
            ring
          have hYi_nn : 0 ≤ Y i := mul_nonneg
            (mul_nonneg (Real.rpow_nonneg hε.le p) (Real.rpow_nonneg hθi_pos.le _))
            (spatialHolderNorm_nonneg _ _ _ _ _)
          exact hY_def.trans (add_le_add (mul_le_mul_of_nonneg_right hCρ_half hYi_nn) le_rfl)
        have hYk : Y k ≤ C_Y := damped_contraction_le hCrec_nn hMR0_nn hY0 hY_step k le_rfl
        have hinv : ε ^ (-p) * θSeq k ^ (d_exp / χ) * (ε ^ p * θSeq k ^ (-d_exp / χ)) = 1 := by
          have he1 : ε ^ (-p) * ε ^ p = 1 := by
            rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
          have ht1' : θSeq k ^ (d_exp / χ) * θSeq k ^ (-d_exp / χ) = 1 := by
            rw [← Real.rpow_add (hθSeq_pos k), show d_exp / χ + -d_exp / χ = 0 by ring,
              Real.rpow_zero]
          calc _ = (ε ^ (-p) * ε ^ p) * (θSeq k ^ (d_exp / χ) * θSeq k ^ (-d_exp / χ)) := by ring
            _ = 1 := by rw [he1, ht1', mul_one]
        have hm := mul_le_mul_of_nonneg_left hYk
          (mul_nonneg (Real.rpow_nonneg hε.le (-p))
            (Real.rpow_nonneg (hθSeq_pos k).le (d_exp / χ)))
        have hlhs : ε ^ (-p) * θSeq k ^ (d_exp / χ) * Y k =
            spatialHolderNorm n T (m + 3) σ (RSeq k) := by
          dsimp only [Y]
          calc _ = (ε ^ (-p) * θSeq k ^ (d_exp / χ) * (ε ^ p * θSeq k ^ (-d_exp / χ))) *
                spatialHolderNorm n T (m + 3) σ (RSeq k) := by ring
            _ = _ := by rw [hinv, one_mul]
        exact (hlhs ▸ hm).trans_eq (by ring)
      -- Use the bound `eq:R-k1-five-terms` in `main_short.tex` to close the induction.
      have hR_k1_m : spatialNorm n T m (RSeq (k + 1)) ≤ θSeq (k + 1) ^ (-a) := by
        have hRk_m := (ih_j k le_rfl).1
        have hu_k := (ih_j k le_rfl).2
        have hθk1 := hθSeq_ge1 k
        have hθk_pos := hθSeq_pos k
        have hRk_1 : spatialNorm n T 1 (RSeq k) ≤ 1 :=
          ((spatialNorm_mono ((stSeq k).res_cb.bounded.mono (by omega : m ≤ m + 3)) hm).trans
            hRk_m).trans (Real.rpow_le_one_of_one_le_of_nonpos hθk1 (by linarith))
        have h68_k := h68 g hg3 hg2 hε hε1 hθk1 (stSeq k).classical hu_k
          ((stSeq k).u_cb.mono (by omega : m + 3 ≤ m + 4))
          ((stSeq k).u_holder.mono (by omega : m + 3 ≤ m + 4))
          (fun _ _ _ ↦ rfl) (stSeq k).res_cb hRk_1 (stSeq k).res_holder
          (nmCorr_solves hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0 k).1
        have hres_ext_eq : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
            RSeq (k + 1) x t = residualExtension K (θSeq k) H g (uSeq k) (RSeq k) (hSeq k) x t :=
          fun x t ht ↦ by
            have hseq_succ : RSeq (k + 1) x t =
                viscousResidual T ε H (fun y s ↦ uSeq k y s + hSeq k y s) x t := by
              dsimp only [RSeq, nmRes, uSeq, hSeq, nmCorr]; congr 1; ext y s; ring
            rw [hseq_succ]
            have hsol_k := nmCorr_solves hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0 k
            have hb_cb := nm_drift_cb hθk1 K hH hg_cb ((stSeq k).u_cb.mono (Nat.zero_le _))
            have hf_cb : HasContBoundedSpatialDerivs n T (m + 1)
                (fun y s ↦ -smoothOp K (θSeq k) (viscousResidual T ε H (stSeq k).u) y s) :=
              ((HasContBoundedSpatialDerivs.of_smoothOp K hθk1 (m + 1)
                ((stSeq k).res_cb.mono (Nat.zero_le _))).const_smul (-1 : ℝ)).congr
                fun _ _ _ ↦ by simp only [neg_one_smul]
            exact lemma_6_7_residual_identity_Icc hT K H g (stSeq k).classical (stSeq k).td0
              hb_cb.cont_zero hf_cb.cont_zero (hsol_k.2.mono (by omega : 2 ≤ m + 4)) hsol_k.1 ht
        have hexp_a : ((m : ℝ) - ((m + 3 : ℕ) : ℝ) - σ) = -3 - σ := by
          simp only [Nat.cast_add, Nat.cast_ofNat]; ring
        have hexp_b : ((m : ℝ) + 1 - ((m + 3 : ℕ) : ℝ) - σ) = -2 - σ := by
          simp only [Nat.cast_add, Nat.cast_ofNat]; ring
        have heps_k := hep_le_scale k
        let E_sm : ℝ := θSeq k ^ (-3 - σ + p * μ + (3 - a) / χ)
        let E_qu : ℝ := θSeq k ^ (1 - 2 * a)
        have hA_res : C_68 * θSeq k ^ ((m : ℝ) - ((m + 3 : ℕ) : ℝ) - σ) *
              spatialHolderNorm n T (m + 3) σ (RSeq k) ≤ C_68 * C_Y * E_sm := by
          rw [hexp_a]
          have h1 := mul_le_mul_of_nonneg_left hRk_hol3
            (mul_nonneg hC68_pos.le (Real.rpow_nonneg hθk_pos.le (-3 - σ)))
          have hxp : θSeq k ^ (-3 - σ) * (ε ^ (-p) * θSeq k ^ (d_exp / χ)) ≤ E_sm := by
            have hd_div : d_exp / χ ≤ (3 - a) / χ :=
              div_le_div_of_nonneg_right hd_le_3a (by linarith)
            have hm1 := mul_le_mul heps_k (Real.rpow_le_rpow_of_exponent_le hθk1 hd_div)
              (Real.rpow_nonneg hθk_pos.le _) (Real.rpow_nonneg hθk_pos.le _)
            have hm2 := mul_le_mul_of_nonneg_left hm1 (Real.rpow_nonneg hθk_pos.le (-3 - σ))
            refine hm2.trans_eq ?_
            dsimp only [E_sm]
            rw [← Real.rpow_add hθk_pos, ← Real.rpow_add hθk_pos]; congr 1; ring
          exact (h1.trans_eq (by ring)).trans
            ((mul_le_mul_of_nonneg_left hxp (mul_nonneg hC68_pos.le hCY_nn)).trans_eq (by ring))
        have hB_res : C_68 * θSeq k ^ ((m : ℝ) + 1 - ((m + 3 : ℕ) : ℝ) - σ) *
              spatialHolderNorm n T (m + 3) σ (fun y s ↦ uSeq k y s - g y) *
              spatialNorm n T m (RSeq k) ≤ C_68 * C_ug * E_sm := by
          rw [hexp_b]
          have h1 := mul_le_mul
            (mul_le_mul_of_nonneg_left huk_g_hol
              (mul_nonneg hC68_pos.le (Real.rpow_nonneg hθk_pos.le (-2 - σ))))
            hRk_m (spatialNorm_nonneg _ _ _ _)
            (mul_nonneg (mul_nonneg hC68_pos.le (Real.rpow_nonneg hθk_pos.le (-2 - σ)))
              (mul_nonneg (mul_nonneg hCug_nn (Real.rpow_nonneg hε.le _))
                (Real.rpow_nonneg hθk_pos.le _)))
          have hxp : θSeq k ^ (-2 - σ) * (ε ^ (-p) * θSeq k ^ ((3 - a) / χ)) * θSeq k ^ (-a) ≤
              E_sm := by
            have hmp := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right heps_k (Real.rpow_nonneg hθk_pos.le ((3 - a) / χ)))
              (Real.rpow_nonneg hθk_pos.le (-2 - σ))
            have hmp2 := mul_le_mul_of_nonneg_right hmp (Real.rpow_nonneg hθk_pos.le (-a))
            refine hmp2.trans ?_
            rw [← Real.rpow_add hθk_pos, ← Real.rpow_add hθk_pos, ← Real.rpow_add hθk_pos]
            exact Real.rpow_le_rpow_of_exponent_le hθk1 (by linarith [ha_gt1])
          exact (h1.trans_eq (by ring)).trans
            ((mul_le_mul_of_nonneg_left hxp (mul_nonneg hC68_pos.le hCug_nn)).trans_eq (by ring))
        have hC_res : C_68 * θSeq k * (spatialNorm n T m (RSeq k)) ^ 2 ≤ C_68 * E_qu := by
          have h1 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (spatialNorm_nonneg _ _ _ _) hRk_m 2)
            (mul_nonneg hC68_pos.le hθk_pos.le)
          refine h1.trans_eq ?_
          dsimp only [E_qu]
          rw [mul_assoc, ← Real.rpow_natCast (θSeq k ^ (-a)) 2, ← Real.rpow_mul hθk_pos.le]
          conv_lhs => arg 2; arg 1; rw [← Real.rpow_one (θSeq k)]
          rw [← Real.rpow_add hθk_pos]; congr 2; simp only [Nat.cast_ofNat]; ring
        have htwo_term : spatialNorm n T m (RSeq (k + 1)) ≤ C_sm_tot * E_sm + C_68 * E_qu := by
          rw [spatialNorm_congr hres_ext_eq]
          exact (h68_k.2.2.2.2.2.trans (add_le_add (add_le_add hA_res hB_res) hC_res)).trans_eq
            (by dsimp only [C_sm_tot]; ring)
        have hEsm_le : E_sm ≤ θSeq k ^ (-a * χ - ω_exp) :=
          Real.rpow_le_rpow_of_exponent_le hθk1 (nm_exp_smooth_le μ)
        have hEqu_le : E_qu ≤ θSeq k ^ (-a * χ - ω_exp) :=
          Real.rpow_le_rpow_of_exponent_le hθk1 (nm_exp_quad_le μ)
        have hsum_le : C_sm_tot * E_sm + C_68 * E_qu ≤ K_tot * θSeq k ^ (-a * χ - ω_exp) := by
          have h1 := mul_le_mul (le_max_left C_sm_tot C_68) hEsm_le
            (Real.rpow_nonneg hθk_pos.le _) (le_trans hC68_pos.le (le_max_right _ _))
          have h2 := mul_le_mul (le_max_right C_sm_tot C_68) hEqu_le
            (Real.rpow_nonneg hθk_pos.le _) (le_trans hC68_pos.le (le_max_right _ _))
          dsimp only [K_tot]; linarith
        have hfac : K_tot * θSeq k ^ (-a * χ - ω_exp) =
            (K_tot * θSeq k ^ (-ω_exp)) * θSeq (k + 1) ^ (-a) := by
          have hsc : θSeq (k + 1) = θSeq k ^ χ := nmScale_succ (by linarith) χ k
          rw [hsc, ← Real.rpow_mul hθk_pos.le,
            mul_assoc K_tot (θSeq k ^ (-ω_exp)) (θSeq k ^ (χ * -a)),
            ← Real.rpow_add hθk_pos]
          congr 2; ring
        have hK_le1 : K_tot * θSeq k ^ (-ω_exp) ≤ 1 :=
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by linarith)
              (nmScale_ge_theta0 (by linarith) hχ_gt1.le k) (by linarith)) hKtot_pos.le).trans
            (hΘ3 hΘ3_le)
        exact ((htwo_term.trans hsum_le).trans_eq hfac).trans
          ((mul_le_mul_of_nonneg_right hK_le1
            (Real.rpow_nonneg (hθSeq_pos (k + 1)).le (-a))).trans_eq (one_mul _))
      have hj_succ : ∀ j ≤ k + 1,
          spatialNorm n T m (RSeq j) ≤ θSeq j ^ (-a) ∧
          spatialNorm n T (m + 1) (uSeq j) ≤ M := fun j hj ↦ by
        rcases Nat.le_succ_iff.mp hj with hj_le | rfl
        · exact ih_j j hj_le
        · exact ⟨hR_k1_m, hu_k1_m1⟩
      exact ⟨hj_succ, hi_succ⟩
  intro k
  have hk1 := hP (k + 1)
  exact ⟨(hk1.1 k (Nat.le_succ k)).1, (hk1.1 k (Nat.le_succ k)).2,
    (hk1.2 k (Nat.lt_succ_self k)).1⟩

end

end

end Papers.newton_viscous_hj_short

