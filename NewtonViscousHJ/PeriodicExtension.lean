/-
Copyright (c) 2026 Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang
-/
module

public import NewtonViscousHJ.Spec.Definitions
public import NewtonViscousHJ.Proofs.TorusEnergy

import NewtonViscousHJ.TimeExtension
-- Unfold the global periodicity and derivative definitions in the extension proof.
import all NewtonViscousHJ.Proofs.TorusEnergy

/-!
# Extending periodic functions in time

The energy estimate uses functions defined on all real times. Reflecting the time slices
preserves spatial periodicity and regularity, and matches the one-sided derivatives at
the endpoints of the original interval.
-/

public section

noncomputable section

namespace NewtonViscousHJ.Bridge

open Set TimeExtension

/-- An extension to all real times that preserves the values and the time derivative on
`[0,T]`. -/
structure PeriodicExtension {n : ℕ} (T : ℝ) (v w : Euc n → ℝ → ℝ) : Prop where
  smooth : Papers.newton_viscous_hj_short.SmoothPeriodic n T w
  value : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Euc n, w x t = v x t
  time : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Euc n,
    Papers.newton_viscous_hj_short.timeDerivAt w x t = timeDeriv T v x t

private lemma partial_reflection {n : ℕ} (i : Fin n) {f g : Euc n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    partialDeriv i (fun x ↦ f x + f x - g x) =
      fun x ↦ partialDeriv i f x + partialDeriv i f x - partialDeriv i g x := by
  funext x
  unfold partialDeriv
  rw [fderiv_fun_sub ((hf x).fun_add (hf x)) (hg x), fderiv_fun_add (hf x) (hf x),
    _root_.sub_apply, _root_.add_apply]

private lemma differentiable_partial_slice {n : ℕ} (i : Fin n) {f : Euc n → ℝ}
    (hf : ContDiff ℝ 2 f) : Differentiable ℝ (partialDeriv i f) := by
  have h₁ : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact (h₁.differentiable (by norm_num)).clm_apply (differentiable_const _)

private lemma continuous_at_times {n : ℕ} {T : ℝ} {Y : Type*} [TopologicalSpace Y]
    {F : Euc n × ℝ → Y} (hF : ContinuousOn F (univ ×ˢ Icc 0 T))
    {p : ℝ → ℝ} (hp : Continuous p) (hmem : ∀ t, p t ∈ Icc 0 T) :
    Continuous (fun q : Euc n × ℝ ↦ F (q.1, p q.2)) :=
  hF.comp_continuous (continuous_fst.prodMk (hp.comp continuous_snd))
    fun q ↦ ⟨mem_univ _, hmem q.2⟩

private lemma periodicExtension_zero {n : ℕ} {v : Euc n → ℝ → ℝ}
    (hv : SmoothPeriodic n 0 v) :
    PeriodicExtension 0 v (fun x _ ↦ v x 0) := by
  have h0 : ∀ _ : ℝ, (0 : ℝ) ∈ Icc (0 : ℝ) 0 := fun _ ↦ ⟨le_rfl, le_rfl⟩
  refine ⟨⟨fun _ ↦ hv.periodic 0 (h0 0), continuous_at_times hv.cont continuous_const h0,
    ?_, ?_, fun _ ↦ hv.spatial_contDiff 0 (h0 0),
    continuous_at_times hv.cont_grad continuous_const h0,
    fun i ↦ continuous_at_times (hv.cont_hess_diag i) continuous_const h0⟩, ?_, ?_⟩
  · intro x t
    simpa [Papers.newton_viscous_hj_short.timeDerivAt_def] using hasDerivAt_const t (v x 0)
  · simp only [Papers.newton_viscous_hj_short.timeDerivAt_def, deriv_const]
    exact continuous_const
  · simp
  · intro t ht x
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    have heq : EqOn (v x) (fun _ ↦ v x 0) (Icc 0 0) := by simp
    rw [timeDeriv, derivWithin_congr heq rfl]
    simp [Papers.newton_viscous_hj_short.timeDerivAt_def]

/-- Every periodic function regular on the closed slab has a global extension with
the same values and time derivative there. -/
theorem exists_periodicExtension {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {v : Euc n → ℝ → ℝ}
    (hv : SmoothPeriodic n T v) : ∃ w, PeriodicExtension T v w := by
  rcases hT.eq_or_lt with rfl | hT
  · exact ⟨_, periodicExtension_zero hv⟩
  let w := fun x t ↦ v x (clip T t) + v x (clip T t) - v x (reflect T t)
  have hd (x : Euc n) (t : ℝ) :
      HasDerivAt (w x) (timeDeriv T v x (reflect T t) * weight T t) t :=
    hasDerivAt_extend hT (hv.hasDerivWithinAt_time x) t
  have htime (x : Euc n) (t : ℝ) :
      Papers.newton_viscous_hj_short.timeDerivAt w x t =
        timeDeriv T v x (reflect T t) * weight T t := (hd x t).deriv
  have hc (t : ℝ) := hv.spatial_contDiff _ (clip_mem hT t)
  have hr (t : ℝ) := hv.spatial_contDiff _ (reflect_mem hT t)
  have hpartial (i : Fin n) (t : ℝ) :
      partialDeriv i (fun x ↦ w x t) =
        fun x ↦ partialDeriv i (fun y ↦ v y (clip T t)) x +
          partialDeriv i (fun y ↦ v y (clip T t)) x -
          partialDeriv i (fun y ↦ v y (reflect T t)) x :=
    partial_reflection i ((hc t).differentiable (by norm_num))
      ((hr t).differentiable (by norm_num))
  refine ⟨w, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t x i
    simp only [w, hv.periodic _ (clip_mem hT t) x i, hv.periodic _ (reflect_mem hT t) x i]
  · have h := continuous_at_times hv.cont (continuous_clip T) (clip_mem hT)
    exact (h.add h).sub (continuous_at_times hv.cont (continuous_reflect hT) (reflect_mem hT))
  · intro x t
    rw [htime]
    exact hd x t
  · have h := continuous_at_times hv.cont_timeDeriv (continuous_reflect hT) (reflect_mem hT)
    exact (h.mul ((continuous_weight hT).comp continuous_snd)).congr fun q ↦ (htime q.1 q.2).symm
  · exact fun t ↦ ((hc t).add (hc t)).sub (hr t)
  · have h := continuous_at_times hv.cont_grad (continuous_clip T) (clip_mem hT)
    have h' := continuous_at_times hv.cont_grad (continuous_reflect hT) (reflect_mem hT)
    refine ((h.add h).sub h').congr fun q ↦ ?_
    ext i
    exact (congrFun (hpartial i q.2) q.1).symm
  · intro i
    have h := continuous_at_times (hv.cont_hess_diag i) (continuous_clip T) (clip_mem hT)
    have h' := continuous_at_times (hv.cont_hess_diag i) (continuous_reflect hT) (reflect_mem hT)
    refine ((h.add h).sub h').congr fun q ↦ ?_
    change _ = partialDeriv i (partialDeriv i (fun x ↦ w x q.2)) q.1
    rw [hpartial]
    exact (congrFun (partial_reflection i (differentiable_partial_slice i (hc q.2))
      (differentiable_partial_slice i (hr q.2))) q.1).symm
  · intro t ht x
    simp [w, clip_eq hT ht, reflect_eq hT ht]
  · intro t ht x
    rw [htime, reflect_eq hT ht, weight_eq hT ht, mul_one]

end NewtonViscousHJ.Bridge
