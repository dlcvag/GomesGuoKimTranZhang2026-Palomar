/-
Copyright (c) 2026 Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang
-/
module

public import NewtonViscousHJ.Spec.Definitions
public import NewtonViscousHJ.Proofs.Notation

import NewtonViscousHJ.PeriodicExtension
import NewtonViscousHJ.Proofs.PolicyIteration
import NewtonViscousHJ.Proofs.FullyNonlinear
import NewtonViscousHJ.Proofs.NashMoserConvergence

-- The equivalence proofs unfold the internal norms, operators and residuals.
import all TauCeti.Analysis.Holder.Normed
import all TauCeti.Analysis.PDE.Parabolic.Holder.Two
import all TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic
import all NewtonViscousHJ.Proofs.BieleckiExistence
import all NewtonViscousHJ.Proofs.FullyNonlinearSetup
import all NewtonViscousHJ.Proofs.NewtonSetup
import all NewtonViscousHJ.Proofs.Notation
import all NewtonViscousHJ.Proofs.PINNCertificate
import all NewtonViscousHJ.Proofs.SpatialHolder
import all NewtonViscousHJ.Proofs.SymmetricMatrix
import all NewtonViscousHJ.Proofs.TorusEnergy

/-!
# Bridge Between Pure-Mathlib Specification and Proof Development

Connects the pure-Mathlib definitions in `NewtonViscousHJ.Spec.Definitions` (byte-identical to
the definitions section of `Challenge.lean`) to the internal carriers used by the proof modules
under `NewtonViscousHJ.Proofs.*`.
-/

noncomputable section

namespace NewtonViscousHJ.Bridge

open Filter Finset MeasureTheory Metric Set Topology
open scoped BigOperators BoundedContinuousFunction ContDiff InnerProductSpace NNReal Real

/-! ## Elementary Derivative & Multi-Index Bridges -/

lemma partialDeriv_eq {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin n) (f : Euc n → F) (x : Euc n) :
    NewtonViscousHJ.partialDeriv i f x = PaperLib.Analysis.PDE.partialDeriv i f x := rfl

lemma spatialGradVec_eq {n : ℕ} (u : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) :
    NewtonViscousHJ.spatialGradVec u x t = Papers.newton_viscous_hj_short.spatialGradVec u x t :=
  rfl

lemma spatialLaplAt_eq_laplacian_of_contDiffAt {n : ℕ} {f : Euc n → ℝ} {x : Euc n}
    (hf : ContDiffAt ℝ 2 f x) :
    NewtonViscousHJ.spatialLaplAt f x = Laplacian.laplacian f x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdf]
  simp only [NewtonViscousHJ.spatialLaplAt, EuclideanSpace.basisFun_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

lemma gradP_eq {n : ℕ} (H : Euc n → Euc n → ℝ) (x p : Euc n) :
    NewtonViscousHJ.gradP H x p = Papers.newton_viscous_hj_short.gradP H x p := by
  ext i
  simp [NewtonViscousHJ.gradP, NewtonViscousHJ.partialDeriv,
    Papers.newton_viscous_hj_short.gradP, Papers.newton_viscous_hj_short.covectorToEucL_apply]

lemma gradX_eq {n : ℕ} (H : Euc n → Euc n → ℝ) (x p : Euc n) :
    NewtonViscousHJ.gradX H x p = Papers.newton_viscous_hj_short.gradX H x p := by
  ext i
  simp [NewtonViscousHJ.gradX, NewtonViscousHJ.partialDeriv,
    Papers.newton_viscous_hj_short.gradX, Papers.newton_viscous_hj_short.covectorToEucL_apply]

lemma hamGradP_eq {n : ℕ} (H : Euc n → Euc n → ℝ) (x p : Euc n) :
    NewtonViscousHJ.gradP H x p = Papers.newton_viscous_hj_short.hamGradP H x p := rfl

lemma hessPP_eq {n : ℕ} (H : Euc n → Euc n → ℝ) (x p : Euc n) :
    NewtonViscousHJ.hessPP H x p = Papers.newton_viscous_hj_short.hessPP H x p := rfl

lemma timeDeriv_eq {n : ℕ} (T : ℝ) (u : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) :
    NewtonViscousHJ.timeDeriv T u x t = Papers.newton_viscous_hj_short.timeDeriv T u x t := rfl

lemma degreeLeFinset_eq (n s : ℕ) :
    NewtonViscousHJ.MultiIndex.degreeLeFinset n s = _root_.MultiIndex.degreeLeFinset n s := by
  ext α
  simp only [NewtonViscousHJ.MultiIndex.degreeLeFinset, Finset.mem_filter,
    Fintype.mem_piFinset, Finset.mem_range, _root_.MultiIndex.mem_degreeLeFinset_iff]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨fun i ↦ Nat.lt_succ_of_le ?_, h⟩
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h

lemma partialDerivAlpha_eq {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : NewtonViscousHJ.MultiIndex n) (f : Euc n → F) :
    NewtonViscousHJ.partialDerivAlpha α f = _root_.MultiIndex.partialDerivAlpha α f := by
  rw [NewtonViscousHJ.partialDerivAlpha, _root_.MultiIndex.partialDerivAlpha_def]
  rfl

lemma spatialPartial_eq {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : NewtonViscousHJ.MultiIndex n) (w : Euc n → ℝ → F) (x : Euc n) (t : ℝ) :
    NewtonViscousHJ.spatialPartial α w x t =
      Papers.newton_viscous_hj_short.spatialPartial α w x t := by
  rw [NewtonViscousHJ.spatialPartial, Papers.newton_viscous_hj_short.spatialPartial,
    partialDerivAlpha_eq]

lemma jointPartial_eq {n m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Euc n → Euc m → E) (α : NewtonViscousHJ.MultiIndex n)
    (β : NewtonViscousHJ.MultiIndex m) (x : Euc n) (p : Euc m) :
    NewtonViscousHJ.jointPartial F α β x p =
      Papers.newton_viscous_hj_short.jointPartial F α β x p := by
  rw [NewtonViscousHJ.jointPartial, Papers.newton_viscous_hj_short.jointPartial_def]
  simp only [partialDerivAlpha_eq]

/-! ## Section 2--3: Assumptions and Parabolic Hölder Space Bridges -/

lemma gradP_fun_eq {n : ℕ} (H : Euc n → Euc n → ℝ) :
    NewtonViscousHJ.gradP H = Papers.newton_viscous_hj_short.gradP H :=
  funext fun x ↦ funext fun p ↦ gradP_eq H x p

lemma hessPP_fun_eq {n : ℕ} (H : Euc n → Euc n → ℝ) :
    NewtonViscousHJ.hessPP H = Papers.newton_viscous_hj_short.hessPP H := rfl

lemma assumpA2_iff {n : ℕ} (H : Euc n → Euc n → ℝ) :
    NewtonViscousHJ.AssumpA2 H ↔ Papers.newton_viscous_hj_short.AssumpA2 H := by
  constructor
  · rintro ⟨hs, hb⟩
    refine ⟨hs, fun R hR ↦ ?_⟩
    obtain ⟨C, hC0, hC⟩ := hb R hR
    exact ⟨C, hC0, fun x p hp ↦ by
      simpa only [gradP_fun_eq, hessPP_fun_eq] using hC x p hp⟩
  · rintro ⟨hs, hb⟩
    refine ⟨hs, fun R hR ↦ ?_⟩
    obtain ⟨C, hC0, hC⟩ := hb R hR
    exact ⟨C, hC0, fun x p hp ↦ by
      simpa only [gradP_fun_eq, hessPP_fun_eq] using hC x p hp⟩

lemma modifiedHam_iff {n : ℕ} (H : Euc n → Euc n → ℝ) :
    NewtonViscousHJ.ModifiedHam H ↔ Papers.newton_viscous_hj_short.ModifiedHam H := by
  constructor
  · rintro ⟨hA, h1, h2⟩
    exact ⟨(assumpA2_iff H).mp hA, by simpa only [gradP_fun_eq] using h1,
      by simpa only [hessPP_fun_eq] using h2⟩
  · rintro ⟨hA, h1, h2⟩
    exact ⟨(assumpA2_iff H).mpr hA, by simpa only [gradP_fun_eq] using h1,
      by simpa only [hessPP_fun_eq] using h2⟩

public section HolderBridges

/-- Convert a pure-Mathlib `IsInitC2Alpha` datum into `TauCeti.CkHolderSpace`. -/
def toInitSpace {n : ℕ} {α : ℝ≥0} {g : Euc n → ℝ} (hg : NewtonViscousHJ.IsInitC2Alpha n α g) :
    Papers.newton_viscous_hj_short.InitSpace n α :=
  TauCeti.CkHolderSpace.ofContDiff g hg.contDiff hg.bdd <| by
    obtain ⟨H, hH⟩ := hg.holder
    exact ⟨H, fun x y ↦ by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      calc ENNReal.ofReal ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y‖
          ≤ ENNReal.ofReal ((H : ℝ) * ‖x - y‖ ^ (α : ℝ)) := ENNReal.ofReal_le_ofReal (hH x y)
        _ = (H : ENNReal) * ENNReal.ofReal ‖x - y‖ ^ (α : ℝ) := by
            rw [ENNReal.ofReal_mul (NNReal.coe_nonneg H), ENNReal.ofReal_coe_nnreal,
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (NNReal.coe_nonneg α)]⟩

@[simp]
lemma toInitSpace_apply {n : ℕ} {α : ℝ≥0} {g : Euc n → ℝ}
    (hg : NewtonViscousHJ.IsInitC2Alpha n α g) (x : Euc n) :
    toInitSpace hg x = g x := by
  simp [toInitSpace]

/-- View an element of `XT n hT α` as a raw function on `Euc n × ℝ` (clamped outside `[0, T]`). -/
def xtToFun {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : Papers.newton_viscous_hj_short.XT n hT α) (x : Euc n) (t : ℝ) : ℝ :=
  u (TauCeti.ParabolicSpaceTime.slabMk x (Set.projIcc 0 T hT.le t))

lemma xtToFun_apply_of_mem {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : Papers.newton_viscous_hj_short.XT n hT α) (x : Euc n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    xtToFun u x t = u (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩) := by
  simp [xtToFun, Set.projIcc_of_mem hT.le ht]

lemma xtToFun_sub {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u v : Papers.newton_viscous_hj_short.XT n hT α) :
    (fun x t ↦ xtToFun u x t - xtToFun v x t) = xtToFun (u - v) := by
  funext x t; simp [xtToFun]

lemma spatialGradVec_xtToFun {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : Papers.newton_viscous_hj_short.XT n hT α) (x : Euc n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    NewtonViscousHJ.spatialGradVec (xtToFun u) x t =
      Papers.newton_viscous_hj_short.gradVec u (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩) := by
  ext i
  simp only [NewtonViscousHJ.spatialGradVec, NewtonViscousHJ.partialDeriv,
    Papers.newton_viscous_hj_short.gradVec_apply]
  have hfun : (fun y ↦ xtToFun u y t) =
      fun y ↦ u (TauCeti.ParabolicSpaceTime.slabMk y ⟨t, ht⟩) :=
    funext fun y ↦ xtToFun_apply_of_mem u y ht
  rw [hfun, TauCeti.ParabolicC2HolderSpace.fderiv_eq u ⟨t, ht⟩ x]

lemma spatialHessBilin_xtToFun {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : Papers.newton_viscous_hj_short.XT n hT α) (x : Euc n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    NewtonViscousHJ.spatialHessBilin (xtToFun u) x t =
      TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL u
        (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩) := by
  simp only [NewtonViscousHJ.spatialHessBilin]
  have hfun : (fun y ↦ fderiv ℝ (fun z ↦ xtToFun u z t) y) =
      fun y ↦ TauCeti.ParabolicC2HolderSpace.spatialFDerivL u
        (TauCeti.ParabolicSpaceTime.slabMk y ⟨t, ht⟩) := by
    funext y
    rw [show (fun z ↦ xtToFun u z t) =
      fun z ↦ u (TauCeti.ParabolicSpaceTime.slabMk z ⟨t, ht⟩) from
      funext fun z ↦ xtToFun_apply_of_mem u z ht]
    exact TauCeti.ParabolicC2HolderSpace.fderiv_eq u ⟨t, ht⟩ y
  rw [hfun]
  exact TauCeti.ParabolicC2HolderSpace.fderiv_spatialFDeriv_eq u ⟨t, ht⟩ x

lemma spatialLaplAt_xtToFun {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : Papers.newton_viscous_hj_short.XT n hT α) (x : Euc n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    NewtonViscousHJ.spatialLaplAt (fun y ↦ xtToFun u y t) x =
      Papers.newton_viscous_hj_short.laplVal u
        (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩) := by
  have hfun : (fun y ↦ xtToFun u y t) =
      fun y ↦ u (TauCeti.ParabolicSpaceTime.slabMk y ⟨t, ht⟩) :=
    funext fun y ↦ xtToFun_apply_of_mem u y ht
  rw [hfun]
  simp only [NewtonViscousHJ.spatialLaplAt, NewtonViscousHJ.partialDeriv,
    Papers.newton_viscous_hj_short.laplVal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf1 : NewtonViscousHJ.partialDeriv i
      (fun y ↦ u (TauCeti.ParabolicSpaceTime.slabMk y ⟨t, ht⟩)) =
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘
      (fun y ↦ TauCeti.ParabolicC2HolderSpace.spatialFDerivL u
        (TauCeti.ParabolicSpaceTime.slabMk y ⟨t, ht⟩)) := by
    funext y
    exact congrArg (fun L ↦ L (EuclideanSpace.single i 1))
      (TauCeti.ParabolicC2HolderSpace.fderiv_eq u ⟨t, ht⟩ y)
  have hd := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp x
    (TauCeti.ParabolicC2HolderSpace.hasSpatialSecondFDerivAt u ⟨t, ht⟩ x)).fderiv
  rw [hf1, hd]
  rfl

lemma timeDeriv_xtToFun {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : Papers.newton_viscous_hj_short.XT n hT α) (x : Euc n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    NewtonViscousHJ.timeDeriv T (xtToFun u) x t =
      TauCeti.ParabolicC2HolderSpace.timeDerivL u
        (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩) :=
  TauCeti.ParabolicC2HolderSpace.derivWithin_eq u x ⟨t, ht⟩

lemma slabDist_eq {n : ℕ} {T : ℝ} (x y : Euc n) (t s : Set.Icc (0 : ℝ) T) :
    dist (TauCeti.ParabolicSpaceTime.slabMk x t) (TauCeti.ParabolicSpaceTime.slabMk y s) =
      ‖x - y‖ + √|(t : ℝ) - (s : ℝ)| := by
  rw [Subtype.dist_eq, TauCeti.ParabolicSpaceTime.dist_eq,
    TauCeti.ParabolicSpaceTime.space_slabMk, TauCeti.ParabolicSpaceTime.space_slabMk,
    TauCeti.ParabolicSpaceTime.time_slabMk, TauCeti.ParabolicSpaceTime.time_slabMk,
    dist_eq_norm]

lemma xtToFun_mem_isParabolicC2Holder {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : Papers.newton_viscous_hj_short.XT n hT α) :
    NewtonViscousHJ.IsParabolicC2Holder n T α (xtToFun u) := by
  let S : Set (Euc n × ℝ) := Set.univ ×ˢ Set.Icc (0 : ℝ) T
  have hmap : ContinuousOn (fun p : Euc n × ℝ ↦
      TauCeti.ParabolicSpaceTime.slabMk (a := 0) (b := T) p.1 (Set.projIcc 0 T hT.le p.2)) S :=
    Continuous.continuousOn
      ((TauCeti.ParabolicSpaceTime.continuous_slabMk (E := Euc n) (a := 0) (b := T)).comp
        (continuous_fst.prodMk
          ((continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT.le)).comp continuous_snd)))
  refine {
    cont := (TauCeti.ParabolicC2HolderSpace.valueL u).continuous.comp_continuousOn hmap
    bdd_val := ⟨‖TauCeti.ParabolicC2HolderSpace.valueL u‖, fun x t ht ↦ by
      rw [xtToFun_apply_of_mem u x ht, ← Real.norm_eq_abs]
      exact (TauCeti.ParabolicC2HolderSpace.valueL u).norm_coe_le_norm _⟩
    cont_grad := ((TauCeti.ParabolicC2HolderSpace.spatialFDerivL u).continuous.comp_continuousOn
      hmap).congr fun p hp ↦ by
        simp only [Function.comp_apply, Set.projIcc_of_mem hT.le hp.2]
        rw [show (fun y ↦ xtToFun u y p.2) =
          fun y ↦ u (TauCeti.ParabolicSpaceTime.slabMk y ⟨p.2, hp.2⟩) from
          funext fun y ↦ xtToFun_apply_of_mem u y hp.2]
        exact TauCeti.ParabolicC2HolderSpace.fderiv_eq u ⟨p.2, hp.2⟩ p.1
    bdd_grad := ⟨‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL u‖, fun x t ht ↦ by
      rw [show (fun y ↦ xtToFun u y t) =
        fun y ↦ u (TauCeti.ParabolicSpaceTime.slabMk y ⟨t, ht⟩) from
        funext fun y ↦ xtToFun_apply_of_mem u y ht,
        TauCeti.ParabolicC2HolderSpace.fderiv_eq u ⟨t, ht⟩ x]
      exact (TauCeti.ParabolicC2HolderSpace.spatialFDerivL u).norm_coe_le_norm _⟩
    cont_hess :=
      ((TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL u).continuous.comp_continuousOn
      hmap).congr fun p hp ↦ by
        simp only [Function.comp_apply, Function.uncurry, Set.projIcc_of_mem hT.le hp.2]
        exact spatialHessBilin_xtToFun u p.1 hp.2
    bdd_hess :=
      ⟨‖(TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL u).toBoundedContinuousFunction‖,
        fun x t ht ↦ by
          rw [spatialHessBilin_xtToFun u x ht]
          exact (TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL
            u).toBoundedContinuousFunction.norm_coe_le_norm _⟩
    holder_hess := by
      let H2 := TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL u
      obtain ⟨K, hK⟩ : ∃ K : ℝ≥0,
          HolderWith K α (H2 : Papers.newton_viscous_hj_short.Slab n T → _) :=
        ⟨_, H2.holderWith⟩
      refine ⟨K, fun x y t ht s hs ↦ ?_⟩
      rw [spatialHessBilin_xtToFun u x ht, spatialHessBilin_xtToFun u y hs]
      have hd := hK.dist_le (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩)
        (TauCeti.ParabolicSpaceTime.slabMk y ⟨s, hs⟩)
      rw [dist_eq_norm, slabDist_eq] at hd
      exact hd
    cont_time := ((TauCeti.ParabolicC2HolderSpace.timeDerivL u).continuous.comp_continuousOn
      hmap).congr fun p hp ↦ by
        simp only [Function.comp_apply, Function.uncurry, Set.projIcc_of_mem hT.le hp.2]
        exact timeDeriv_xtToFun u p.1 hp.2
    bdd_time := ⟨‖(TauCeti.ParabolicC2HolderSpace.timeDerivL u).toBoundedContinuousFunction‖,
      fun x t ht ↦ by
        rw [timeDeriv_xtToFun u x ht, ← Real.norm_eq_abs]
        exact (TauCeti.ParabolicC2HolderSpace.timeDerivL
          u).toBoundedContinuousFunction.norm_coe_le_norm _⟩
    holder_time := by
      let Ht := TauCeti.ParabolicC2HolderSpace.timeDerivL u
      obtain ⟨K, hK⟩ : ∃ K : ℝ≥0,
          HolderWith K α (Ht : Papers.newton_viscous_hj_short.Slab n T → _) :=
        ⟨_, Ht.holderWith⟩
      refine ⟨K, fun x y t ht s hs ↦ ?_⟩
      rw [timeDeriv_xtToFun u x ht, timeDeriv_xtToFun u y hs, ← Real.norm_eq_abs]
      have hd := hK.dist_le (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩)
        (TauCeti.ParabolicSpaceTime.slabMk y ⟨s, hs⟩)
      rw [dist_eq_norm, slabDist_eq] at hd
      exact hd
    hasSpatialFDeriv := fun t ht x ↦ by
      rw [show (fun y ↦ xtToFun u y t) =
        fun y ↦ u (TauCeti.ParabolicSpaceTime.slabMk y ⟨t, ht⟩) from
        funext fun y ↦ xtToFun_apply_of_mem u y ht]
      exact (TauCeti.ParabolicC2HolderSpace.hasSpatialFDerivAt u ⟨t, ht⟩ x).differentiableAt
    hasSpatialHess := fun t ht x ↦ by
      have hfun : (fun y ↦ fderiv ℝ (fun z ↦ xtToFun u z t) y) =
          fun y ↦ TauCeti.ParabolicC2HolderSpace.spatialFDerivL u
            (TauCeti.ParabolicSpaceTime.slabMk y ⟨t, ht⟩) := by
        funext y
        rw [show (fun z ↦ xtToFun u z t) =
          fun z ↦ u (TauCeti.ParabolicSpaceTime.slabMk z ⟨t, ht⟩) from
          funext fun z ↦ xtToFun_apply_of_mem u z ht]
        exact TauCeti.ParabolicC2HolderSpace.fderiv_eq u ⟨t, ht⟩ y
      rw [hfun]
      exact (TauCeti.ParabolicC2HolderSpace.hasSpatialSecondFDerivAt u ⟨t, ht⟩ x).differentiableAt
    hasTimeDeriv := fun x t ht ↦ by
      rw [timeDeriv_xtToFun u x ht]
      exact TauCeti.ParabolicC2HolderSpace.hasTimeDerivWithinAt u x ⟨t, ht⟩ }

/-- Lift a raw function satisfying `IsParabolicC2Holder` into `XT n hT α`. -/
def toXT {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} {u : Euc n → ℝ → ℝ}
    (hu : NewtonViscousHJ.IsParabolicC2Holder n T α u) :
    Papers.newton_viscous_hj_short.XT n hT α :=
  let toSlab : Papers.newton_viscous_hj_short.Slab n T → Euc n × ℝ :=
    fun p ↦ (Papers.newton_viscous_hj_short.slabSpace p,
      Papers.newton_viscous_hj_short.slabTimeVal p)
  have htoSlab_cont : Continuous toSlab :=
    Papers.newton_viscous_hj_short.continuous_slabSpace.prodMk
      Papers.newton_viscous_hj_short.continuous_slabTimeVal
  have htoSlab_mem : ∀ p, toSlab p ∈ Set.univ ×ˢ Set.Icc (0 : ℝ) T := fun p ↦
    ⟨trivial, Papers.newton_viscous_hj_short.slabTimeVal_nonneg p,
      Papers.newton_viscous_hj_short.slabTimeVal_le p⟩
  let valB : Papers.newton_viscous_hj_short.Slab n T →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ u (toSlab p).1 (toSlab p).2)
      (hu.cont.comp_continuous htoSlab_cont htoSlab_mem) hu.bdd_val.choose
      (fun p ↦ by simpa only [Real.norm_eq_abs] using
        hu.bdd_val.choose_spec (toSlab p).1 (toSlab p).2 (htoSlab_mem p).2)
  let gradB : Papers.newton_viscous_hj_short.Slab n T →ᵇ (Euc n →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p ↦ fderiv ℝ (fun y ↦ u y (toSlab p).2) (toSlab p).1)
      (hu.cont_grad.comp_continuous htoSlab_cont htoSlab_mem) hu.bdd_grad.choose
      (fun p ↦ hu.bdd_grad.choose_spec (toSlab p).1 (toSlab p).2 (htoSlab_mem p).2)
  let hessB : Papers.newton_viscous_hj_short.Slab n T →ᵇ (Euc n →L[ℝ] Euc n →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p ↦ NewtonViscousHJ.spatialHessBilin u (toSlab p).1 (toSlab p).2)
      (hu.cont_hess.comp_continuous htoSlab_cont htoSlab_mem) hu.bdd_hess.choose
      (fun p ↦ hu.bdd_hess.choose_spec (toSlab p).1 (toSlab p).2 (htoSlab_mem p).2)
  let timeB : Papers.newton_viscous_hj_short.Slab n T →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p ↦ NewtonViscousHJ.timeDeriv T u (toSlab p).1 (toSlab p).2)
      (hu.cont_time.comp_continuous htoSlab_cont htoSlab_mem) hu.bdd_time.choose
      (fun p ↦ by simpa only [Real.norm_eq_abs] using
        hu.bdd_time.choose_spec (toSlab p).1 (toSlab p).2 (htoSlab_mem p).2)
  let hessH : TauCeti.HolderSpace α (Papers.newton_viscous_hj_short.Slab n T)
      (Euc n →L[ℝ] Euc n →L[ℝ] ℝ) :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction hessB <| by
      obtain ⟨K, hK⟩ := hu.holder_hess
      refine ⟨K, fun p q ↦ ?_⟩
      rw [edist_dist, edist_dist, dist_eq_norm]
      have hd := slabDist_eq (Papers.newton_viscous_hj_short.slabSpace p)
        (Papers.newton_viscous_hj_short.slabSpace q)
        (TauCeti.ParabolicSpaceTime.slabTime p) (TauCeti.ParabolicSpaceTime.slabTime q)
      simp only [Papers.newton_viscous_hj_short.slabMk_slabSpace_slabTime] at hd
      have hbd := hK (toSlab p).1 (toSlab q).1 (toSlab p).2 (htoSlab_mem p).2
        (toSlab q).2 (htoSlab_mem q).2
      dsimp only [toSlab] at hbd
      simp only [Papers.newton_viscous_hj_short.slabTimeVal_eq] at hbd
      rw [← hd] at hbd
      calc ENNReal.ofReal ‖hessB p - hessB q‖
          ≤ ENNReal.ofReal ((K : ℝ) * dist p q ^ (α : ℝ)) := ENNReal.ofReal_le_ofReal hbd
        _ = (K : ENNReal) * ENNReal.ofReal (dist p q) ^ (α : ℝ) := by
            rw [ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal,
              ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α)]
  let timeH : TauCeti.HolderSpace α (Papers.newton_viscous_hj_short.Slab n T) ℝ :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction timeB <| by
      obtain ⟨K, hK⟩ := hu.holder_time
      refine ⟨K, fun p q ↦ ?_⟩
      rw [edist_dist, edist_dist, dist_eq_norm, Real.norm_eq_abs]
      have hd := slabDist_eq (Papers.newton_viscous_hj_short.slabSpace p)
        (Papers.newton_viscous_hj_short.slabSpace q)
        (TauCeti.ParabolicSpaceTime.slabTime p) (TauCeti.ParabolicSpaceTime.slabTime q)
      simp only [Papers.newton_viscous_hj_short.slabMk_slabSpace_slabTime] at hd
      have hbd := hK (toSlab p).1 (toSlab q).1 (toSlab p).2 (htoSlab_mem p).2
        (toSlab q).2 (htoSlab_mem q).2
      dsimp only [toSlab] at hbd
      simp only [Papers.newton_viscous_hj_short.slabTimeVal_eq] at hbd
      rw [← hd] at hbd
      calc ENNReal.ofReal |timeB p - timeB q|
          ≤ ENNReal.ofReal ((K : ℝ) * dist p q ^ (α : ℝ)) := ENNReal.ofReal_le_ofReal hbd
        _ = (K : ENNReal) * ENNReal.ofReal (dist p q) ^ (α : ℝ) := by
            rw [ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal,
              ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α)]
  TauCeti.ParabolicC2HolderSpace.mk valB gradB hessH timeH
    (fun t x ↦ (hu.hasSpatialFDeriv t.1 t.2 x).hasFDerivAt)
    (fun t x ↦ (hu.hasSpatialHess t.1 t.2 x).hasFDerivAt)
    (fun x t ↦ by
      have heq : Set.EqOn (TauCeti.ParabolicC2HolderSpace.timeExtension hT.le valB x) (u x)
          (Set.Icc 0 T) := fun s hs ↦ by
        rw [TauCeti.ParabolicC2HolderSpace.timeExtension_def]
        dsimp only
        rw [Set.projIcc_of_mem hT.le hs]
        change u (Papers.newton_viscous_hj_short.slabSpace
            (TauCeti.ParabolicSpaceTime.slabMk x ⟨s, hs⟩))
          (Papers.newton_viscous_hj_short.slabTimeVal
            (TauCeti.ParabolicSpaceTime.slabMk x ⟨s, hs⟩)) = u x s
        rw [Papers.newton_viscous_hj_short.slabSpace_slabMk,
          Papers.newton_viscous_hj_short.slabTimeVal_slabMk]
      exact (hu.hasTimeDeriv x t.1 t.2).congr heq (heq t.2))

lemma toXT_apply {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} {u : Euc n → ℝ → ℝ}
    (hu : NewtonViscousHJ.IsParabolicC2Holder n T α u) (x : Euc n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    toXT hT hu (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩) = u x t := by
  change u (Papers.newton_viscous_hj_short.slabSpace (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩))
    (Papers.newton_viscous_hj_short.slabTimeVal (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩)) =
    u x t
  rw [Papers.newton_viscous_hj_short.slabSpace_slabMk,
    Papers.newton_viscous_hj_short.slabTimeVal_slabMk]

lemma xtToFun_toXT_eq_on {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} {u : Euc n → ℝ → ℝ}
    (hu : NewtonViscousHJ.IsParabolicC2Holder n T α u) (x : Euc n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    xtToFun (toXT hT hu) x t = u x t := by
  rw [xtToFun_apply_of_mem _ x ht, toXT_apply hu x ht]

lemma spatialTrace_toXT_eq {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    {g : Euc n → ℝ} (hg : NewtonViscousHJ.IsInitC2Alpha n α g)
    {u : Euc n → ℝ → ℝ} (hu : NewtonViscousHJ.IsParabolicC2Holder n T α u)
    (hinit : ∀ x : Euc n, u x 0 = g x) :
    (toXT hT hu).spatialTrace (Papers.newton_viscous_hj_short.initTime hT) = toInitSpace hg := by
  ext x
  rw [TauCeti.ParabolicC2HolderSpace.spatialTrace_apply, toInitSpace_apply,
    Papers.newton_viscous_hj_short.initTime_eq, toXT_apply hu x (left_mem_Icc.mpr hT.le), hinit x]

private lemma sSup_insert_zero_eq_sSup {s : Set ℝ} (hne : s.Nonempty)
    (hnn : ∀ x ∈ s, 0 ≤ x) : sSup (insert 0 s) = sSup s := by
  by_cases hb : BddAbove s
  · apply le_antisymm
    · refine csSup_le (Set.insert_nonempty 0 s) fun y hy ↦ ?_
      rcases hy with rfl | hy
      · obtain ⟨z, hz⟩ := hne
        exact (hnn z hz).trans (le_csSup hb hz)
      · exact le_csSup hb hy
    · exact csSup_le_csSup (bddAbove_insert.mpr hb) hne (Set.subset_insert 0 s)
  · have hb' : ¬ BddAbove (insert 0 s) := fun h ↦ hb (h.mono (Set.subset_insert 0 s))
    rw [Real.sSup_of_not_bddAbove hb', Real.sSup_of_not_bddAbove hb]

private lemma slabSupNorm_congr {n : ℕ} {T : ℝ} (hT : 0 < T) {G : Type*} [NormedAddCommGroup G]
    (f : Euc n → ℝ → G) (g : Papers.newton_viscous_hj_short.Slab n T → G)
    (hfg : ∀ (x : Euc n) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
      f x t = g (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩)) :
    NewtonViscousHJ.slabSupNorm n T f = Papers.newton_viscous_hj_short.slabSupNorm g := by
  simp only [NewtonViscousHJ.slabSupNorm, Papers.newton_viscous_hj_short.slabSupNorm]
  have hset : { q : ℝ | ∃ x : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, q = ‖f x t‖ } =
      Set.range fun p ↦ ‖g p‖ := Set.ext fun q ↦ by
    constructor
    · rintro ⟨x, t, ht, rfl⟩
      exact ⟨TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩, by rw [hfg x t ht]⟩
    · rintro ⟨p, rfl⟩
      have hp_mem : Papers.newton_viscous_hj_short.slabTimeVal p ∈ Set.Icc (0 : ℝ) T :=
        ⟨Papers.newton_viscous_hj_short.slabTimeVal_nonneg p,
          Papers.newton_viscous_hj_short.slabTimeVal_le p⟩
      refine ⟨Papers.newton_viscous_hj_short.slabSpace p,
        Papers.newton_viscous_hj_short.slabTimeVal p, hp_mem, ?_⟩
      rw [hfg _ _ hp_mem]
      congr 1
  rw [hset]
  have : Nonempty (Papers.newton_viscous_hj_short.Slab n T) :=
    Papers.newton_viscous_hj_short.slab_nonempty hT.le
  exact sSup_insert_zero_eq_sSup (Set.range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact norm_nonneg _)

lemma spatialSupNorm_xtToFun {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : Papers.newton_viscous_hj_short.XT n hT α) :
    NewtonViscousHJ.spatialSupNorm n T (xtToFun u) =
      Papers.newton_viscous_hj_short.spatialSupNorm u :=
  slabSupNorm_congr hT _ _ fun x _ ht ↦ xtToFun_apply_of_mem u x ht

lemma gradSupNorm_xtToFun {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : Papers.newton_viscous_hj_short.XT n hT α) :
    NewtonViscousHJ.gradSupNorm n T (xtToFun u) =
      Papers.newton_viscous_hj_short.gradSupNorm u :=
  slabSupNorm_congr hT _ _ fun x _ ht ↦ spatialGradVec_xtToFun u x ht

lemma parabolicC2Norm_eq_paperXTNorm {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    {u : Euc n → ℝ → ℝ} (hu : NewtonViscousHJ.IsParabolicC2Holder n T α u) :
    NewtonViscousHJ.parabolicC2Norm n T α u =
      Papers.newton_viscous_hj_short.paperXTNorm (toXT hT hu) := by
  have heq_val_xt : ∀ (x : Euc n) (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) T),
      u x t = xtToFun (toXT hT hu) x t := fun x t ht ↦ (xtToFun_toXT_eq_on hu x ht).symm
  have heq_val : ∀ (x : Euc n) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
      u x t = (toXT hT hu) (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩) :=
    fun x t ht ↦ (toXT_apply hu x ht).symm
  have heq_grad : ∀ (x : Euc n) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
      NewtonViscousHJ.spatialGradVec u x t =
        Papers.newton_viscous_hj_short.gradVec (toXT hT hu)
          (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩) := fun x t ht ↦ by
    rw [← spatialGradVec_xtToFun (toXT hT hu) x ht]
    ext i; simp only [NewtonViscousHJ.spatialGradVec, NewtonViscousHJ.partialDeriv]
    rw [show (fun y ↦ u y t) = fun y ↦ xtToFun (toXT hT hu) y t from
      funext fun y ↦ heq_val_xt y t ht]
  have heq_hess : ∀ (x : Euc n) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
      NewtonViscousHJ.spatialHessBilin u x t =
        TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL (toXT hT hu)
          (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩) := fun x t ht ↦ by
    rw [← spatialHessBilin_xtToFun (toXT hT hu) x ht]
    simp only [NewtonViscousHJ.spatialHessBilin]
    rw [show (fun y ↦ fderiv ℝ (fun z ↦ u z t) y) =
      fun y ↦ fderiv ℝ (fun z ↦ xtToFun (toXT hT hu) z t) y from
      funext fun y ↦ by rw [show (fun z ↦ u z t) = fun z ↦ xtToFun (toXT hT hu) z t from
        funext fun z ↦ heq_val_xt z t ht]]
  have heq_time : ∀ (x : Euc n) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
      NewtonViscousHJ.timeDeriv T u x t =
        TauCeti.ParabolicC2HolderSpace.timeDerivL (toXT hT hu)
          (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩) := fun x t ht ↦ by
    rw [← timeDeriv_xtToFun (toXT hT hu) x ht, NewtonViscousHJ.timeDeriv, NewtonViscousHJ.timeDeriv]
    exact derivWithin_congr (fun s hs ↦ heq_val_xt x s hs) (heq_val_xt x t ht)
  have hsup_congr := @slabSupNorm_congr n T hT
  have hspace_congr : ∀ {G : Type} [NormedAddCommGroup G] (σ : ℝ≥0)
      (f : Euc n → ℝ → G) (g : Papers.newton_viscous_hj_short.Slab n T → G),
      (∀ (x : Euc n) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
        f x t = g (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩)) →
      NewtonViscousHJ.unitSpaceSemiNorm n T σ f =
        Papers.newton_viscous_hj_short.unitSpaceSemiNorm σ g := by
    intro G _ σ f g hfg
    simp only [NewtonViscousHJ.unitSpaceSemiNorm, Papers.newton_viscous_hj_short.unitSpaceSemiNorm]
    refine congrArg sSup (congrArg (insert (0 : ℝ)) (Set.ext fun q ↦ ?_))
    constructor
    · rintro ⟨x, y, t, ht, hxy, hle, rfl⟩
      exact ⟨x, y, ⟨t, ht⟩, hxy, hle, by rw [hfg x t ht, hfg y t ht]⟩
    · rintro ⟨x, y, t, hxy, hle, rfl⟩
      exact ⟨x, y, t.1, t.2, hxy, hle, by rw [hfg x t.1 t.2, hfg y t.1 t.2]⟩
  have htime_congr : ∀ {G : Type} [NormedAddCommGroup G] (γ : ℝ≥0)
      (f : Euc n → ℝ → G) (g : Papers.newton_viscous_hj_short.Slab n T → G),
      (∀ (x : Euc n) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
        f x t = g (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩)) →
      NewtonViscousHJ.unitTimeSemiNorm n T γ f =
        Papers.newton_viscous_hj_short.unitTimeSemiNorm γ g := by
    intro G _ γ f g hfg
    simp only [NewtonViscousHJ.unitTimeSemiNorm, Papers.newton_viscous_hj_short.unitTimeSemiNorm]
    refine congrArg sSup (congrArg (insert (0 : ℝ)) (Set.ext fun q ↦ ?_))
    constructor
    · rintro ⟨x, t, ht, τ, hτ, hne, hle, rfl⟩
      exact ⟨x, ⟨t, ht⟩, ⟨τ, hτ⟩, Subtype.coe_ne_coe.mp hne, hle, by rw [hfg x t ht, hfg x τ hτ]⟩
    · rintro ⟨x, t, τ, hne, hle, rfl⟩
      exact ⟨x, t.1, t.2, τ.1, τ.2, Subtype.coe_ne_coe.mpr hne, hle,
        by rw [hfg x t.1 t.2, hfg x τ.1 τ.2]⟩
  simp only [NewtonViscousHJ.parabolicC2Norm, NewtonViscousHJ.spatialSupNorm,
    NewtonViscousHJ.gradSupNorm, NewtonViscousHJ.paperParabolicNorm,
    Papers.newton_viscous_hj_short.paperXTNorm, Papers.newton_viscous_hj_short.spatialSupNorm,
    Papers.newton_viscous_hj_short.gradSupNorm, Papers.newton_viscous_hj_short.paperParabolicNorm]
  let hessFrob : Papers.newton_viscous_hj_short.Slab n T → _ :=
    fun p ↦ Papers.newton_viscous_hj_short.bilinToFrob n
      (TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL (toXT hT hu) p)
  have heq_hessFrob : ∀ (x : Euc n) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
      NewtonViscousHJ.bilinToFrob n (NewtonViscousHJ.spatialHessBilin u x t) =
        hessFrob (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩) :=
    fun x t ht ↦ by rw [heq_hess x t ht]; rfl
  have h_u := hsup_congr u _ heq_val
  have h_g := hsup_congr _ _ heq_grad
  have h_h0 := hsup_congr _ hessFrob heq_hessFrob
  have h_hs := hspace_congr α _ hessFrob heq_hessFrob
  have h_ht := htime_congr (α / 2) _ hessFrob heq_hessFrob
  have h_t0 := hsup_congr _ _ heq_time
  have h_ts := hspace_congr α _ _ heq_time
  have h_tt := htime_congr (α / 2) _ _ heq_time
  have h_gt := htime_congr ((1 + α) / 2) _ _ heq_grad
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) h_u h_g)
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) h_h0 h_hs) h_ht))
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) h_t0 h_ts) h_tt))
    h_gt

lemma toXT_sub {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} {u v : Euc n → ℝ → ℝ}
    (hu : NewtonViscousHJ.IsParabolicC2Holder n T α u)
    (hv : NewtonViscousHJ.IsParabolicC2Holder n T α v)
    (huv : NewtonViscousHJ.IsParabolicC2Holder n T α (fun x t ↦ u x t - v x t)) :
    toXT hT huv = toXT hT hu - toXT hT hv := by
  ext p
  rw [TauCeti.ParabolicC2HolderSpace.sub_apply]
  have hp := Papers.newton_viscous_hj_short.slabMk_slabSpace_slabTime p
  rw [← hp, toXT_apply huv _ (TauCeti.ParabolicSpaceTime.slabTime p).2,
    toXT_apply hu _ (TauCeti.ParabolicSpaceTime.slabTime p).2,
    toXT_apply hv _ (TauCeti.ParabolicSpaceTime.slabTime p).2]

lemma isParabolicC2Holder_sub {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} {u v : Euc n → ℝ → ℝ}
    (hu : NewtonViscousHJ.IsParabolicC2Holder n T α u)
    (hv : NewtonViscousHJ.IsParabolicC2Holder n T α v) :
    NewtonViscousHJ.IsParabolicC2Holder n T α (fun x t ↦ u x t - v x t) := by
  have h := xtToFun_mem_isParabolicC2Holder (toXT hT hu - toXT hT hv)
  have heq : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) T,
      xtToFun (toXT hT hu - toXT hT hv) x t = u x t - v x t := fun x t ht ↦ by
    rw [xtToFun_apply_of_mem _ x ht, TauCeti.ParabolicC2HolderSpace.sub_apply,
      toXT_apply hu x ht, toXT_apply hv x ht]
  have hfg : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) T,
      fderiv ℝ (fun y ↦ u y t - v y t) x =
        fderiv ℝ (fun y ↦ xtToFun (toXT hT hu - toXT hT hv) y t) x := fun x t ht ↦ by
    rw [show (fun y ↦ u y t - v y t) = fun y ↦ xtToFun (toXT hT hu - toXT hT hv) y t from
      funext fun y ↦ (heq y t ht).symm]
  have hfh : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) T,
      NewtonViscousHJ.spatialHessBilin (fun y s ↦ u y s - v y s) x t =
        NewtonViscousHJ.spatialHessBilin (xtToFun (toXT hT hu - toXT hT hv)) x t := fun x t ht ↦ by
    simp only [NewtonViscousHJ.spatialHessBilin]
    rw [show (fun y ↦ fderiv ℝ (fun z ↦ u z t - v z t) y) =
      fun y ↦ fderiv ℝ (fun z ↦ xtToFun (toXT hT hu - toXT hT hv) z t) y from
      funext fun y ↦ hfg y t ht]
  have hft : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) T,
      NewtonViscousHJ.timeDeriv T (fun y s ↦ u y s - v y s) x t =
        NewtonViscousHJ.timeDeriv T (xtToFun (toXT hT hu - toXT hT hv)) x t := fun x t ht ↦ by
    exact derivWithin_congr (fun s hs ↦ (heq x s hs).symm) (heq x t ht).symm
  exact {
    cont := h.cont.congr fun p hp ↦ (heq p.1 p.2 hp.2).symm
    bdd_val := by obtain ⟨C, hC⟩ := h.bdd_val; exact ⟨C, fun x t ht ↦ by
      rw [← heq x t ht]; exact hC x t ht⟩
    cont_grad := h.cont_grad.congr fun p hp ↦ hfg p.1 p.2 hp.2
    bdd_grad := by obtain ⟨C, hC⟩ := h.bdd_grad; exact ⟨C, fun x t ht ↦ by
      rw [hfg x t ht]; exact hC x t ht⟩
    cont_hess := h.cont_hess.congr fun p hp ↦ hfh p.1 p.2 hp.2
    bdd_hess := by obtain ⟨C, hC⟩ := h.bdd_hess; exact ⟨C, fun x t ht ↦ by
      rw [hfh x t ht]; exact hC x t ht⟩
    holder_hess := by obtain ⟨K, hK⟩ := h.holder_hess; exact ⟨K, fun x y t ht s hs ↦ by
      rw [hfh x t ht, hfh y s hs]; exact hK x y t ht s hs⟩
    cont_time := h.cont_time.congr fun p hp ↦ hft p.1 p.2 hp.2
    bdd_time := by obtain ⟨C, hC⟩ := h.bdd_time; exact ⟨C, fun x t ht ↦ by
      rw [hft x t ht]; exact hC x t ht⟩
    holder_time := by obtain ⟨K, hK⟩ := h.holder_time; exact ⟨K, fun x y t ht s hs ↦ by
      rw [hft x t ht, hft y s hs]; exact hK x y t ht s hs⟩
    hasSpatialFDeriv := fun t ht x ↦ by
      rw [show (fun y ↦ u y t - v y t) = fun y ↦ xtToFun (toXT hT hu - toXT hT hv) y t from
        funext fun y ↦ (heq y t ht).symm]
      exact h.hasSpatialFDeriv t ht x
    hasSpatialHess := fun t ht x ↦ by
      rw [show (fun y ↦ fderiv ℝ (fun z ↦ u z t - v z t) y) =
        fun y ↦ fderiv ℝ (fun z ↦ xtToFun (toXT hT hu - toXT hT hv) z t) y from
        funext fun y ↦ hfg y t ht]
      exact h.hasSpatialHess t ht x
    hasTimeDeriv := fun x t ht ↦ by
      rw [hft x t ht]
      exact (h.hasTimeDeriv x t ht).congr (fun s hs ↦ (heq x s hs).symm) (heq x t ht).symm }

end HolderBridges

lemma isClassicalHJBSol_toXT {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    {H : Euc n → Euc n → ℝ} {g : Euc n → ℝ} (hg : NewtonViscousHJ.IsInitC2Alpha n α g)
    {u : Euc n → ℝ → ℝ} (hu : NewtonViscousHJ.IsClassicalHJBSol n T α H g u) :
    Papers.newton_viscous_hj_short.IsClassicalHJBSol H (toInitSpace hg) (toXT hT hu.mem_XT) := by
  refine ⟨spatialTrace_toXT_eq hg hu.mem_XT hu.init, fun p ↦ ?_⟩
  have hp := Papers.newton_viscous_hj_short.slabMk_slabSpace_slabTime p
  let x := Papers.newton_viscous_hj_short.slabSpace p
  let t := TauCeti.ParabolicSpaceTime.slabTime p
  have ht := t.2
  rw [← hp]
  have hval : ∀ y, ∀ s ∈ Set.Icc (0 : ℝ) T, xtToFun (toXT hT hu.mem_XT) y s = u y s :=
    fun y s hs ↦ xtToFun_toXT_eq_on hu.mem_XT y hs
  have htd : TauCeti.ParabolicC2HolderSpace.timeDerivL (toXT hT hu.mem_XT)
      (TauCeti.ParabolicSpaceTime.slabMk x t) = NewtonViscousHJ.timeDeriv T u x t.1 := by
    rw [← timeDeriv_xtToFun (toXT hT hu.mem_XT) x ht]
    exact derivWithin_congr (fun s hs ↦ hval x s hs) (hval x t.1 ht)
  have hgr : Papers.newton_viscous_hj_short.gradVec (toXT hT hu.mem_XT)
      (TauCeti.ParabolicSpaceTime.slabMk x t) = NewtonViscousHJ.spatialGradVec u x t.1 := by
    rw [← spatialGradVec_xtToFun (toXT hT hu.mem_XT) x ht]
    ext i; simp only [NewtonViscousHJ.spatialGradVec, NewtonViscousHJ.partialDeriv]
    rw [show (fun y ↦ xtToFun (toXT hT hu.mem_XT) y t.1) = fun y ↦ u y t.1 from
      funext fun y ↦ hval y t.1 ht]
  have hlp : Papers.newton_viscous_hj_short.laplVal (toXT hT hu.mem_XT)
      (TauCeti.ParabolicSpaceTime.slabMk x t) =
      NewtonViscousHJ.spatialLaplAt (fun y ↦ u y t.1) x := by
    rw [← spatialLaplAt_xtToFun (toXT hT hu.mem_XT) x ht]
    rw [show (fun y ↦ xtToFun (toXT hT hu.mem_XT) y t.1) = fun y ↦ u y t.1 from
      funext fun y ↦ hval y t.1 ht]
  rw [htd, hgr, hlp]
  exact hu.pde x t.1 ht

lemma toXT_newtonStep_eq {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {H : Euc n → Euc n → ℝ} (hH : NewtonViscousHJ.AssumpA2 H)
    {g : Euc n → ℝ} (hg : NewtonViscousHJ.IsInitC2Alpha n α g)
    {u v : Euc n → ℝ → ℝ} (hu : NewtonViscousHJ.IsParabolicC2Holder n T α u)
    (hstep : NewtonViscousHJ.IsNewtonStep n T α H g u v) :
    toXT hT hstep.1 =
      Papers.newton_viscous_hj_short.newtonStep hα₀ hα₁ ((assumpA2_iff H).mp hH)
        (toInitSpace hg) (toXT hT hu) := by
  refine Papers.newton_viscous_hj_short.newtonStep_unique hα₀ hα₁ ((assumpA2_iff H).mp hH)
    (toInitSpace hg) (toXT hT hu) (toXT hT hstep.1) ?_ (spatialTrace_toXT_eq hg hstep.1 hstep.2.1)
  ext p
  rw [Papers.newton_viscous_hj_short.linOp_apply]
  have hp := Papers.newton_viscous_hj_short.slabMk_slabSpace_slabTime p
  let x := Papers.newton_viscous_hj_short.slabSpace p
  let t := TauCeti.ParabolicSpaceTime.slabTime p
  have ht := t.2
  rw [← hp]
  have hval_u : ∀ y, ∀ s ∈ Set.Icc (0 : ℝ) T, xtToFun (toXT hT hu) y s = u y s :=
    fun y s hs ↦ xtToFun_toXT_eq_on hu y hs
  have hval_v : ∀ y, ∀ s ∈ Set.Icc (0 : ℝ) T, xtToFun (toXT hT hstep.1) y s = v y s :=
    fun y s hs ↦ xtToFun_toXT_eq_on hstep.1 y hs
  have hgr_u : Papers.newton_viscous_hj_short.gradVec (toXT hT hu)
      (TauCeti.ParabolicSpaceTime.slabMk x t) = NewtonViscousHJ.spatialGradVec u x t.1 := by
    rw [← spatialGradVec_xtToFun (toXT hT hu) x ht]
    ext i; simp only [NewtonViscousHJ.spatialGradVec, NewtonViscousHJ.partialDeriv]
    rw [show (fun y ↦ xtToFun (toXT hT hu) y t.1) = fun y ↦ u y t.1 from
      funext fun y ↦ hval_u y t.1 ht]
  have hgr_v : Papers.newton_viscous_hj_short.gradVec (toXT hT hstep.1)
      (TauCeti.ParabolicSpaceTime.slabMk x t) = NewtonViscousHJ.spatialGradVec v x t.1 := by
    rw [← spatialGradVec_xtToFun (toXT hT hstep.1) x ht]
    ext i; simp only [NewtonViscousHJ.spatialGradVec, NewtonViscousHJ.partialDeriv]
    rw [show (fun y ↦ xtToFun (toXT hT hstep.1) y t.1) = fun y ↦ v y t.1 from
      funext fun y ↦ hval_v y t.1 ht]
  have htd_v : TauCeti.ParabolicC2HolderSpace.timeDerivL (toXT hT hstep.1)
      (TauCeti.ParabolicSpaceTime.slabMk x t) = NewtonViscousHJ.timeDeriv T v x t.1 := by
    rw [← timeDeriv_xtToFun (toXT hT hstep.1) x ht]
    exact derivWithin_congr (fun s hs ↦ hval_v x s hs) (hval_v x t.1 ht)
  have hlp_v : Papers.newton_viscous_hj_short.laplVal (toXT hT hstep.1)
      (TauCeti.ParabolicSpaceTime.slabMk x t) =
      NewtonViscousHJ.spatialLaplAt (fun y ↦ v y t.1) x := by
    rw [← spatialLaplAt_xtToFun (toXT hT hstep.1) x ht]
    rw [show (fun y ↦ xtToFun (toXT hT hstep.1) y t.1) = fun y ↦ v y t.1 from
      funext fun y ↦ hval_v y t.1 ht]
  have hdrift : (∑ i : Fin n,
      Papers.newton_viscous_hj_short.newtonDrift hα₁.le ((assumpA2_iff H).mp hH) (toXT hT hu) i
        (TauCeti.ParabolicSpaceTime.slabMk x t) *
        Papers.newton_viscous_hj_short.gradVec (toXT hT hstep.1)
          (TauCeti.ParabolicSpaceTime.slabMk x t) i) =
      ⟪NewtonViscousHJ.gradP H x (NewtonViscousHJ.spatialGradVec u x t.1),
        NewtonViscousHJ.spatialGradVec v x t.1⟫_ℝ := by
    rw [PiLp.inner_apply, gradP_eq, ← hgr_u, ← hgr_v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Papers.newton_viscous_hj_short.newtonDrift_apply,
      Papers.newton_viscous_hj_short.slabSpace_slabMk, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [TauCeti.HolderSpace.neg_apply, Papers.newton_viscous_hj_short.newtonZeroCoeff_apply,
    Papers.newton_viscous_hj_short.slabSpace_slabMk,
    htd_v, hlp_v, hdrift, hgr_u, ← gradP_eq]
  linarith [hstep.2.2 x t.1 ht]

lemma newtonStep_to_isNewtonStep {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {H : Euc n → Euc n → ℝ} (hH : NewtonViscousHJ.AssumpA2 H)
    {g : Euc n → ℝ} (hg : NewtonViscousHJ.IsInitC2Alpha n α g)
    {u : Euc n → ℝ → ℝ} (hu : NewtonViscousHJ.IsParabolicC2Holder n T α u) :
    NewtonViscousHJ.IsNewtonStep n T α H g u
      (xtToFun (Papers.newton_viscous_hj_short.newtonStep hα₀ hα₁
        ((assumpA2_iff H).mp hH) (toInitSpace hg) (toXT hT hu))) := by
  let v := Papers.newton_viscous_hj_short.newtonStep hα₀ hα₁
    ((assumpA2_iff H).mp hH) (toInitSpace hg) (toXT hT hu)
  refine ⟨xtToFun_mem_isParabolicC2Holder v, fun x ↦ ?_, fun x t ht ↦ ?_⟩
  · rw [xtToFun_apply_of_mem v x (left_mem_Icc.mpr hT.le)]
    have hi := congrArg (fun f : Papers.newton_viscous_hj_short.InitSpace n α ↦ f x)
      (Papers.newton_viscous_hj_short.newtonStep_init hα₀ hα₁ ((assumpA2_iff H).mp hH)
        (toInitSpace hg) (toXT hT hu))
    simpa only [v, TauCeti.ParabolicC2HolderSpace.spatialTrace_apply,
      Papers.newton_viscous_hj_short.initTime_eq, toInitSpace_apply] using hi
  · have hval_u : ∀ y, ∀ s ∈ Set.Icc (0 : ℝ) T, xtToFun (toXT hT hu) y s = u y s :=
      fun y s hs ↦ xtToFun_toXT_eq_on hu y hs
    have hgr_u : Papers.newton_viscous_hj_short.gradVec (toXT hT hu)
        (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩) = NewtonViscousHJ.spatialGradVec u x t := by
      rw [← spatialGradVec_xtToFun (toXT hT hu) x ht]
      ext i; simp only [NewtonViscousHJ.spatialGradVec, NewtonViscousHJ.partialDeriv]
      rw [show (fun y ↦ xtToFun (toXT hT hu) y t) = fun y ↦ u y t from funext fun y ↦ hval_u y t ht]
    have hpde := Papers.newton_viscous_hj_short.newtonStep_pde hα₀ hα₁
      ((assumpA2_iff H).mp hH) (toInitSpace hg) (toXT hT hu)
      (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩)
    rw [Papers.newton_viscous_hj_short.slabSpace_slabMk, ← timeDeriv_xtToFun v x ht,
      ← spatialGradVec_xtToFun v x ht, ← spatialLaplAt_xtToFun v x ht, hgr_u, ← gradP_eq] at hpde
    linarith [hpde]

lemma isNewtonSeq_toXT {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {H : Euc n → Euc n → ℝ} (hH : NewtonViscousHJ.AssumpA2 H)
    {g : Euc n → ℝ} (hg : NewtonViscousHJ.IsInitC2Alpha n α g)
    {uSeq : ℕ → Euc n → ℝ → ℝ} (hseq : NewtonViscousHJ.IsNewtonSeq n T α H g uSeq) :
    (∀ k, NewtonViscousHJ.IsParabolicC2Holder n T α (uSeq k)) ∧
    ∀ k (huk : NewtonViscousHJ.IsParabolicC2Holder n T α (uSeq k)),
      toXT hT huk = Papers.newton_viscous_hj_short.newtonSeq hα₀ hα₁
        ((assumpA2_iff H).mp hH) (toInitSpace hg) (toXT hT hseq.1) k := by
  have hall : ∀ k, NewtonViscousHJ.IsParabolicC2Holder n T α (uSeq k) := by
    intro k; induction k with
    | zero => exact hseq.1
    | succ k _ => exact (hseq.2 k).1
  refine ⟨hall, fun k ↦ ?_⟩
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro huk1
    have hstep := toXT_newtonStep_eq (hT := hT) hα₀ hα₁ hH hg (hall k) (hseq.2 k)
    rw [ih (hall k)] at hstep
    exact hstep

/-! ## Section 4: Policy Iteration Bridges -/

lemma controlRep_iff {n : ℕ} {A : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
    (H : Euc n → Euc n → ℝ) (c : Euc n → A → ℝ) (b : Euc n → A → Euc n) :
    NewtonViscousHJ.ControlRep A H c b ↔
      Papers.newton_viscous_hj_short.ControlRep A H c b := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩

private lemma continuousOn_grad_time {n : ℕ} {T : ℝ} {α : ℝ≥0}
    {w : Euc n → ℝ → ℝ} (hw : IsParabolicC2Holder n T α w) (x : Euc n) :
    ContinuousOn (spatialGradVec w x) (Icc 0 T) := by
  have hd : ContinuousOn (fun t ↦ fderiv ℝ (fun y ↦ w y t) x) (Icc 0 T) :=
    hw.cont_grad.comp (f := fun t : ℝ ↦ (x, t))
      (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨mem_univ _, ht⟩
  refine ((Papers.newton_viscous_hj_short.covectorToEucL n).continuous.comp_continuousOn
    hd).congr ?_
  intro t _
  ext i
  exact (Papers.newton_viscous_hj_short.covectorToEucL_apply
    (fderiv ℝ (fun y ↦ w y t) x) i).symm

private lemma continuousOn_lapl_time {n : ℕ} {T : ℝ} {α : ℝ≥0}
    {v : Euc n → ℝ → ℝ} (hv : IsParabolicC2Holder n T α v) (x : Euc n) :
    ContinuousOn (fun t ↦ spatialLaplAt (fun y ↦ v y t) x) (Icc 0 T) := by
  have hh : ContinuousOn (spatialHessBilin v x) (Icc 0 T) :=
    hv.cont_hess.comp (f := fun t : ℝ ↦ (x, t))
      (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨mem_univ _, ht⟩
  unfold spatialLaplAt
  refine continuousOn_finsetSum _ fun i _ ↦ ?_
  let e : Euc n := EuclideanSpace.single i 1
  have he : ContinuousOn (fun _ : ℝ ↦ e) (Icc 0 T) := continuousOn_const
  refine ((hh.clm_apply he).clm_apply he).congr ?_
  intro t ht
  have hd := ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x
    (hv.hasSpatialHess t ht x).hasFDerivAt).fderiv
  have hde := congrArg (fun L : Euc n →L[ℝ] ℝ ↦ L e) hd
  exact hde

/-- The Newton equation extends to the endpoints by continuity of its residual.
This applies after the policy coefficients have been identified with the Newton coefficients,
without any continuity hypothesis on the selected policy itself. -/
lemma isNewtonStep_of_interior {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0}
    {H : Euc n → Euc n → ℝ} (hH : NewtonViscousHJ.AssumpA2 H)
    {g : Euc n → ℝ} {u v : Euc n → ℝ → ℝ}
    (hu : NewtonViscousHJ.IsParabolicC2Holder n T α u)
    (hv : NewtonViscousHJ.IsParabolicC2Holder n T α v)
    (hi : ∀ x : Euc n, v x 0 = g x)
    (heq : ∀ x : Euc n, ∀ t ∈ Ioo (0 : ℝ) T,
      timeDeriv T v x t + ⟪gradP H x (spatialGradVec u x t), spatialGradVec v x t⟫_ℝ -
        spatialLaplAt (fun y ↦ v y t) x +
        (H x (spatialGradVec u x t) -
          ⟪gradP H x (spatialGradVec u x t), spatialGradVec u x t⟫_ℝ) = 0) :
    NewtonViscousHJ.IsNewtonStep n T α H g u v := by
  refine ⟨hv, hi, fun x ↦ ?_⟩
  have hs : ContinuousOn (fun t : ℝ ↦ (x, t)) (Icc 0 T) :=
    continuousOn_const.prodMk continuousOn_id
  have hm : MapsTo (fun t : ℝ ↦ (x, t)) (Icc 0 T) (univ ×ˢ Icc 0 T) :=
    fun _ ht ↦ ⟨mem_univ _, ht⟩
  have hgu := continuousOn_grad_time hu x
  have hgv := continuousOn_grad_time hv x
  have htime : ContinuousOn (timeDeriv T v x) (Icc 0 T) := hv.cont_time.comp hs hm
  have hlap := continuousOn_lapl_time hv x
  have hHx : ContDiff ℝ 3 (H x) :=
    hH.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hHval := hHx.continuous.comp_continuousOn hgu
  have hb : ContinuousOn (fun t ↦ gradP H x (spatialGradVec u x t)) (Icc 0 T) := by
    rw [gradP_fun_eq]
    exact (Papers.newton_viscous_hj_short.covectorToEucL n).continuous.comp_continuousOn
      ((hHx.continuous_fderiv (by norm_num)).comp_continuousOn hgu)
  have hres := ((htime.add (hb.inner (𝕜 := ℝ) hgv)).sub hlap).add
    (hHval.sub (hb.inner (𝕜 := ℝ) hgu))
  exact fun t ht ↦ Set.EqOn.of_subset_closure (fun s hs ↦ heq x s hs) hres
    (continuousOn_const (c := (0 : ℝ))) Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne]) ht

/-! ## Section 5: Symmetric Matrices and Fully Nonlinear Bridges -/

lemma hessSymMat_xtToFun {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : Papers.newton_viscous_hj_short.XT n hT α) (x : Euc n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    NewtonViscousHJ.hessSymMat (xtToFun u) x t =
      Papers.newton_viscous_hj_short.hessSymMat u
        (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩) := by
  apply Subtype.ext; ext ⟨i, j⟩
  simp only [NewtonViscousHJ.hessSymMat, Papers.newton_viscous_hj_short.hessSymMat,
    Papers.newton_viscous_hj_short.SymMat.ofFn, spatialHessBilin_xtToFun u x ht]
  have hs := Papers.newton_viscous_hj_short.spatialSecondFDerivL_symm u
    (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩)
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  linarith

lemma hessSymMat_toXT {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    {u : Euc n → ℝ → ℝ} (hu : NewtonViscousHJ.IsParabolicC2Holder n T α u)
    (x : Euc n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Papers.newton_viscous_hj_short.hessSymMat (toXT hT hu)
      (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ht⟩) =
      NewtonViscousHJ.hessSymMat u x t := by
  rw [← hessSymMat_xtToFun (toXT hT hu) x ht]
  apply Subtype.ext; ext ⟨i, j⟩
  simp only [NewtonViscousHJ.hessSymMat, NewtonViscousHJ.spatialHessBilin]
  rw [show (fun y ↦ fderiv ℝ (fun z ↦ xtToFun (toXT hT hu) z t) y) =
    fun y ↦ fderiv ℝ (fun z ↦ u z t) y from
    funext fun y ↦ by rw [show (fun z ↦ xtToFun (toXT hT hu) z t) = fun z ↦ u z t from
      funext fun z ↦ xtToFun_toXT_eq_on hu z ht]]

lemma assumpFN_iff {n : ℕ} (F : Euc n → Euc n → NewtonViscousHJ.SymMat n → ℝ) (lam Lam : ℝ) :
    NewtonViscousHJ.AssumpFN F lam Lam ↔ Papers.newton_viscous_hj_short.AssumpFN F lam Lam := by
  have hfl : NewtonViscousHJ.fnFlat F = Papers.newton_viscous_hj_short.fnFlat F := rfl
  have hgp : NewtonViscousHJ.gradPF F = Papers.newton_viscous_hj_short.gradPF F := by
    funext x p X; ext i
    simp [NewtonViscousHJ.gradPF, NewtonViscousHJ.partialDeriv,
      Papers.newton_viscous_hj_short.gradPF, Papers.newton_viscous_hj_short.covectorToEucL_apply]
  have hgx : NewtonViscousHJ.gradXF F = Papers.newton_viscous_hj_short.gradXF F := rfl
  have hhj : NewtonViscousHJ.hessJetF F = Papers.newton_viscous_hj_short.hessJetF F := rfl
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, fun R hR ↦ ?_, h5⟩
    obtain ⟨C, hC0, hC⟩ := h4 R hR
    exact ⟨C, hC0, fun x p X hp hX ↦ by
      have h := hC x p X hp hX
      simp only [hfl, hgp, hgx, hhj] at h
      exact h⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, fun R hR ↦ ?_, h5⟩
    obtain ⟨C, hC0, hC⟩ := h4 R hR
    exact ⟨C, hC0, fun x p X hp hX ↦ by
      have h := hC x p X hp hX
      simp only [← hfl, ← hgp, ← hgx, ← hhj] at h
      exact h⟩

lemma isClassicalFNSol_toXT {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    {F : Euc n → Euc n → NewtonViscousHJ.SymMat n → ℝ}
    {g : Euc n → ℝ} (hg : NewtonViscousHJ.IsInitC2Alpha n α g)
    {u : Euc n → ℝ → ℝ} (hu : NewtonViscousHJ.IsClassicalFNSol n T α F g u) :
    Papers.newton_viscous_hj_short.IsClassicalFNSol F (toInitSpace hg) (toXT hT hu.mem_XT) := by
  refine ⟨spatialTrace_toXT_eq hg hu.mem_XT hu.init, fun p ↦ ?_⟩
  have hp := Papers.newton_viscous_hj_short.slabMk_slabSpace_slabTime p
  let x := Papers.newton_viscous_hj_short.slabSpace p
  let t := TauCeti.ParabolicSpaceTime.slabTime p
  have ht := t.2
  rw [← hp]
  have hval : ∀ y, ∀ s ∈ Set.Icc (0 : ℝ) T, xtToFun (toXT hT hu.mem_XT) y s = u y s :=
    fun y s hs ↦ xtToFun_toXT_eq_on hu.mem_XT y hs
  have htd : TauCeti.ParabolicC2HolderSpace.timeDerivL (toXT hT hu.mem_XT)
      (TauCeti.ParabolicSpaceTime.slabMk x t) = NewtonViscousHJ.timeDeriv T u x t.1 := by
    rw [← timeDeriv_xtToFun (toXT hT hu.mem_XT) x ht]
    exact derivWithin_congr (fun s hs ↦ hval x s hs) (hval x t.1 ht)
  have hgr : Papers.newton_viscous_hj_short.gradVec (toXT hT hu.mem_XT)
      (TauCeti.ParabolicSpaceTime.slabMk x t) = NewtonViscousHJ.spatialGradVec u x t.1 := by
    rw [← spatialGradVec_xtToFun (toXT hT hu.mem_XT) x ht]
    ext i; simp only [NewtonViscousHJ.spatialGradVec, NewtonViscousHJ.partialDeriv]
    rw [show (fun y ↦ xtToFun (toXT hT hu.mem_XT) y t.1) = fun y ↦ u y t.1 from
      funext fun y ↦ hval y t.1 ht]
  rw [htd, hgr, hessSymMat_toXT hu.mem_XT x ht]
  exact hu.pde x t.1 ht

lemma isFNNewtonSeq_toXT {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {F : Euc n → Euc n → NewtonViscousHJ.SymMat n → ℝ} {lam Lam : ℝ}
    (hF : NewtonViscousHJ.AssumpFN F lam Lam)
    {g : Euc n → ℝ} (hg : NewtonViscousHJ.IsInitC2Alpha n α g)
    {uSeq : ℕ → Euc n → ℝ → ℝ} (hseq : NewtonViscousHJ.IsFNNewtonSeq n T α F g uSeq) :
    (∀ k, NewtonViscousHJ.IsParabolicC2Holder n T α (uSeq k)) ∧
    ∀ k (huk : NewtonViscousHJ.IsParabolicC2Holder n T α (uSeq k)),
      toXT hT huk = Papers.newton_viscous_hj_short.fnNewtonSeq hα₀ hα₁
        ((assumpFN_iff F lam Lam).mp hF) (toInitSpace hg) (toXT hT hseq.1) k := by
  have hall : ∀ k, NewtonViscousHJ.IsParabolicC2Holder n T α (uSeq k) := by
    intro k; induction k with
    | zero => exact hseq.1
    | succ k _ => exact (hseq.2 k).1
  refine ⟨hall, fun k ↦ ?_⟩
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro huk1
    rw [Papers.newton_viscous_hj_short.fnNewtonSeq_succ hα₀ hα₁ ((assumpFN_iff F lam Lam).mp hF),
      ← ih (hall k)]
    have hstep := hseq.2 k
    have hpde_eq : Papers.newton_viscous_hj_short.fnLinOp hα₁.le
        ((assumpFN_iff F lam Lam).mp hF) (toXT hT (hall k)) (toXT hT hstep.1) =
        Papers.newton_viscous_hj_short.fnEllRhs hα₁.le
          ((assumpFN_iff F lam Lam).mp hF) (toXT hT (hall k)) := by
      ext p
      rw [Papers.newton_viscous_hj_short.fnLinOp_apply hα₁.le ((assumpFN_iff F lam Lam).mp hF),
        Papers.newton_viscous_hj_short.fnEllRhs_apply hα₁.le ((assumpFN_iff F lam Lam).mp hF)]
      have hp := Papers.newton_viscous_hj_short.slabMk_slabSpace_slabTime p
      let x := Papers.newton_viscous_hj_short.slabSpace p
      let t := TauCeti.ParabolicSpaceTime.slabTime p
      have ht := t.2
      rw [← hp]
      have hval_u : ∀ y, ∀ s ∈ Set.Icc (0 : ℝ) T, xtToFun (toXT hT (hall k)) y s = uSeq k y s :=
        fun y s hs ↦ xtToFun_toXT_eq_on (hall k) y hs
      have hval_v : ∀ y, ∀ s ∈ Set.Icc (0 : ℝ) T,
          xtToFun (toXT hT hstep.1) y s = uSeq (k + 1) y s :=
        fun y s hs ↦ xtToFun_toXT_eq_on hstep.1 y hs
      have hgr_u : Papers.newton_viscous_hj_short.gradVec (toXT hT (hall k))
          (TauCeti.ParabolicSpaceTime.slabMk x t) =
          NewtonViscousHJ.spatialGradVec (uSeq k) x t.1 := by
        rw [← spatialGradVec_xtToFun (toXT hT (hall k)) x ht]
        ext i; simp only [NewtonViscousHJ.spatialGradVec, NewtonViscousHJ.partialDeriv]
        rw [show (fun y ↦ xtToFun (toXT hT (hall k)) y t.1) = fun y ↦ uSeq k y t.1 from
          funext fun y ↦ hval_u y t.1 ht]
      have hgr_v : Papers.newton_viscous_hj_short.gradVec (toXT hT hstep.1)
          (TauCeti.ParabolicSpaceTime.slabMk x t) =
          NewtonViscousHJ.spatialGradVec (uSeq (k + 1)) x t.1 := by
        rw [← spatialGradVec_xtToFun (toXT hT hstep.1) x ht]
        ext i; simp only [NewtonViscousHJ.spatialGradVec, NewtonViscousHJ.partialDeriv]
        rw [show (fun y ↦ xtToFun (toXT hT hstep.1) y t.1) = fun y ↦ uSeq (k + 1) y t.1 from
          funext fun y ↦ hval_v y t.1 ht]
      have htd_v : TauCeti.ParabolicC2HolderSpace.timeDerivL (toXT hT hstep.1)
          (TauCeti.ParabolicSpaceTime.slabMk x t) =
          NewtonViscousHJ.timeDeriv T (uSeq (k + 1)) x t.1 := by
        rw [← timeDeriv_xtToFun (toXT hT hstep.1) x ht]
        exact derivWithin_congr (fun s hs ↦ hval_v x s hs) (hval_v x t.1 ht)
      have hgp : Papers.newton_viscous_hj_short.gradPF F = NewtonViscousHJ.gradPF F := by
        funext x' p' X'; ext i
        simp [NewtonViscousHJ.gradPF, NewtonViscousHJ.partialDeriv,
          Papers.newton_viscous_hj_short.gradPF,
          Papers.newton_viscous_hj_short.covectorToEucL_apply]
      have hgx : Papers.newton_viscous_hj_short.gradXF F = NewtonViscousHJ.gradXF F := rfl
      have hfrob_in : Papers.newton_viscous_hj_short.SymMat.frobInner (n := n) =
          NewtonViscousHJ.SymMat.frobInner (n := n) := rfl
      rw [Papers.newton_viscous_hj_short.slabSpace_slabMk, htd_v, hgr_u, hgr_v,
        hessSymMat_toXT (hall k) x ht, hessSymMat_toXT hstep.1 x ht, hgp, hgx, hfrob_in]
      linarith [hstep.2.2 x t.1 ht]
    have hinit_eq := spatialTrace_toXT_eq (hT := hT) hg hstep.1 hstep.2.1
    have hcle := (TauCeti.ParabolicC2HolderSpace.euclideanCauchyDataCLE_symm_eq_iff hT hα₀ hα₁
      (Papers.newton_viscous_hj_short.fnDiffCoeff hα₁.le ((assumpFN_iff F lam Lam).mp hF)
        (toXT hT (hall k)))
      (Papers.newton_viscous_hj_short.fnDriftCoeff hα₁.le ((assumpFN_iff F lam Lam).mp hF)
        (toXT hT (hall k))) 0 ((assumpFN_iff F lam Lam).mp hF).lam_pos
      (fun p ξ ↦ (Papers.newton_viscous_hj_short.fnDiffCoeff_quadForm_bounds hα₁.le
        ((assumpFN_iff F lam Lam).mp hF) (toXT hT (hall k)) p ξ).1)
      (Papers.newton_viscous_hj_short.fnEllRhs hα₁.le ((assumpFN_iff F lam Lam).mp hF)
        (toXT hT (hall k)))
      (toInitSpace hg) (toXT hT hstep.1)).mpr
      ⟨hpde_eq, by simpa only [Papers.newton_viscous_hj_short.initTime_eq] using hinit_eq⟩
    exact hcle.symm

/-! ## Section 6: Spatial Hölder, Smoothing, and Nash--Moser Bridges -/

lemma hasBoundedSpatialDerivs_iff (n : ℕ) (T : ℝ) (s : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) :
    NewtonViscousHJ.HasBoundedSpatialDerivs n T s w ↔
      Papers.newton_viscous_hj_short.HasBoundedSpatialDerivs n T s w := by
  simp only [NewtonViscousHJ.HasBoundedSpatialDerivs,
    Papers.newton_viscous_hj_short.HasBoundedSpatialDerivs, degreeLeFinset_eq, spatialPartial_eq]

lemma hasContBoundedSpatialDerivs_iff (n : ℕ) (T : ℝ) (k : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) :
    NewtonViscousHJ.HasContBoundedSpatialDerivs n T k w ↔
      Papers.newton_viscous_hj_short.HasContBoundedSpatialDerivs n T k w := by
  rw [NewtonViscousHJ.HasContBoundedSpatialDerivs,
    Papers.newton_viscous_hj_short.hasContBoundedSpatialDerivs_iff, hasBoundedSpatialDerivs_iff,
    degreeLeFinset_eq]
  refine and_congr_right fun _ ↦ forall₂_congr fun β _ ↦ ?_
  have heq : Function.uncurry (NewtonViscousHJ.spatialPartial β w) =
      Function.uncurry (Papers.newton_viscous_hj_short.spatialPartial β w) :=
    funext fun p ↦ spatialPartial_eq β w p.1 p.2
  rw [heq]

lemma spatialNorm_eq (n : ℕ) (T : ℝ) (s : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) :
    NewtonViscousHJ.spatialNorm n T s w =
      Papers.newton_viscous_hj_short.spatialNorm n T s w := by
  simp only [NewtonViscousHJ.spatialNorm, Papers.newton_viscous_hj_short.spatialNorm,
    degreeLeFinset_eq, spatialPartial_eq]

lemma spatialHolderNorm_eq (n : ℕ) (T : ℝ) (s : ℕ) (σ : ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) :
    NewtonViscousHJ.spatialHolderNorm n T s σ w =
      Papers.newton_viscous_hj_short.spatialHolderNorm n T s σ w := by
  simp only [NewtonViscousHJ.spatialHolderNorm, Papers.newton_viscous_hj_short.spatialHolderNorm,
    spatialNorm_eq, degreeLeFinset_eq, spatialPartial_eq]

lemma hasFiniteSpatialHolder_iff (n : ℕ) (T : ℝ) (s : ℕ) (σ : ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) :
    NewtonViscousHJ.HasFiniteSpatialHolder n T s σ w ↔
      Papers.newton_viscous_hj_short.HasFiniteSpatialHolder n T s σ w := by
  rw [NewtonViscousHJ.HasFiniteSpatialHolder,
    Papers.newton_viscous_hj_short.hasFiniteSpatialHolder_iff, hasBoundedSpatialDerivs_iff]
  simp only [degreeLeFinset_eq, spatialPartial_eq]

/-- Translate a `NewtonViscousHJ.SmoothingKernel` into the internal proof kernel type. -/
def toProofKernel {n r : ℕ} (K : NewtonViscousHJ.SmoothingKernel n r) :
    Papers.newton_viscous_hj_short.SmoothingKernel n r :=
  ⟨K.fn, K.smooth, K.compact_support, K.integral_eq_one, K.vanishing_moments⟩

lemma smoothOp_eq {n r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : NewtonViscousHJ.SmoothingKernel n r) (θ : ℝ) (w : Euc n → ℝ → F) :
    NewtonViscousHJ.smoothOp K θ w =
      Papers.newton_viscous_hj_short.smoothOp (toProofKernel K) θ w := rfl

lemma smoothedIterate_eq {n Nstar : ℕ} (K : NewtonViscousHJ.SmoothingKernel n Nstar) (θ : ℝ)
    (g : Euc n → ℝ) (u : Euc n → ℝ → ℝ) :
    NewtonViscousHJ.smoothedIterate K θ g u =
      Papers.newton_viscous_hj_short.smoothedIterate (toProofKernel K) θ g u := rfl

lemma isClassicalParabolicSol_iff (n : ℕ) (T : ℝ) (h : Euc n → ℝ → ℝ) :
    NewtonViscousHJ.IsClassicalParabolicSol n T h ↔
      Papers.newton_viscous_hj_short.IsClassicalParabolicSol n T h := by
  constructor
  · rintro ⟨hc, hb, hd⟩; exact ⟨hc, (hasBoundedSpatialDerivs_iff n T 2 h).mp hb, hd⟩
  · rintro ⟨hc, hb, hd⟩; exact ⟨hc, (hasBoundedSpatialDerivs_iff n T 2 h).mpr hb, hd⟩

lemma solvesViscousLin_iff (n : ℕ) (T ε : ℝ) (b : Euc n → ℝ → Euc n) (f h : Euc n → ℝ → ℝ) :
    NewtonViscousHJ.SolvesViscousLin n T ε b f h ↔
      Papers.newton_viscous_hj_short.SolvesViscousLin n T ε b f h := by
  constructor
  · rintro ⟨hc, h0, hp⟩
    refine ⟨(isClassicalParabolicSol_iff n T h).mp hc, h0, fun x t ht ↦ ?_⟩
    have hcd : ContDiffAt ℝ 2 (fun y ↦ h y t) x :=
      ((hc.spatial_bd.1 t (Set.Ioc_subset_Icc_self ht)).contDiffAt)
    rw [← spatialLaplAt_eq_laplacian_of_contDiffAt hcd]
    exact hp x t ht
  · rintro ⟨hc, h0, hp⟩
    refine ⟨(isClassicalParabolicSol_iff n T h).mpr hc, h0, fun x t ht ↦ ?_⟩
    have hcd : ContDiffAt ℝ 2 (fun y ↦ h y t) x :=
      ((hc.spatial_bd.1 t (Set.Ioc_subset_Icc_self ht)).contDiffAt)
    rw [spatialLaplAt_eq_laplacian_of_contDiffAt hcd]
    exact hp x t ht

lemma heatMildSol_eq {n : ℕ} (ε : ℝ) (Γ : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) :
    NewtonViscousHJ.heatMildSol ε Γ x t =
      Papers.newton_viscous_hj_short.heatMildSol ε Γ x t := by
  rw [NewtonViscousHJ.heatMildSol, Papers.newton_viscous_hj_short.heatMildSol_def,
    TauCeti.heatDuhamelPotential_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [MeasureTheory.convolution_def]
  simp only [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, NewtonViscousHJ.heatKernel,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul]

lemma hamLocalSmooth_iff (n s : ℕ) (H : Euc n → Euc n → ℝ) :
    NewtonViscousHJ.HamLocalSmooth n s H ↔ Papers.newton_viscous_hj_short.HamLocalSmooth n s H := by
  constructor
  · intro h R hR
    obtain ⟨M, hM0, hcd, hbd⟩ := h R hR
    refine ⟨M, (Papers.newton_viscous_hj_short.hasBoundedJointDerivsOnBall_iff n n s R M H).mpr
      ⟨hM0, hcd, fun α β hdeg x p hp ↦ ?_⟩⟩
    rw [← jointPartial_eq, Real.norm_eq_abs]
    exact hbd α β hdeg x p hp
  · intro h R hR
    obtain ⟨M, hM⟩ := h R hR
    obtain ⟨hM0, hcd, hbd⟩ :=
      (Papers.newton_viscous_hj_short.hasBoundedJointDerivsOnBall_iff n n s R M H).mp hM
    refine ⟨M, hM0, hcd, fun α β hdeg x p hp ↦ ?_⟩
    rw [jointPartial_eq, ← Real.norm_eq_abs]
    exact hbd α β hdeg x p hp

lemma viscousResidual_eq_of_contDiffAt {n : ℕ} {T ε : ℝ} {H : Euc n → Euc n → ℝ}
    {u : Euc n → ℝ → ℝ} {x : Euc n} {t : ℝ} (hcd : ContDiffAt ℝ 2 (fun y ↦ u y t) x) :
    NewtonViscousHJ.viscousResidual T ε H u x t =
      Papers.newton_viscous_hj_short.viscousResidual T ε H u x t := by
  simp only [NewtonViscousHJ.viscousResidual, Papers.newton_viscous_hj_short.viscousResidual,
    spatialLaplAt_eq_laplacian_of_contDiffAt hcd, spatialGradVec_eq, timeDeriv_eq]

lemma viscousQuadRem_eq {n : ℕ} (H : Euc n → Euc n → ℝ) (u h : Euc n → ℝ → ℝ)
    (x : Euc n) (t : ℝ) :
    NewtonViscousHJ.viscousQuadRem H u h x t =
      Papers.newton_viscous_hj_short.viscousQuadRem H u h x t := rfl

lemma residualExtension_eq {n Nstar : ℕ} (K : NewtonViscousHJ.SmoothingKernel n Nstar) (θ : ℝ)
    (H : Euc n → Euc n → ℝ) (g : Euc n → ℝ) (u R h : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) :
    NewtonViscousHJ.residualExtension K θ H g u R h x t =
      Papers.newton_viscous_hj_short.residualExtension (toProofKernel K) θ H g u R h x t := rfl

lemma iterTimeDeriv_eq {n : ℕ} (T : ℝ) (j : ℕ) (u : Euc n → ℝ → ℝ) :
    NewtonViscousHJ.iterTimeDeriv T j u = Papers.newton_viscous_hj_short.iterTimeDeriv T j u := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [NewtonViscousHJ.iterTimeDeriv, Papers.newton_viscous_hj_short.iterTimeDeriv, ih]
    rfl

lemma isotropicCb_iff (n : ℕ) (T : ℝ) (k : ℕ) (u : Euc n → ℝ → ℝ) :
    NewtonViscousHJ.IsotropicCb n T k u ↔ Papers.newton_viscous_hj_short.IsotropicCb n T k u := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj ↦ ?_, fun j hj x t ht ↦ ?_⟩
    · rw [← iterTimeDeriv_eq]; exact (hasContBoundedSpatialDerivs_iff _ _ _ _).mp (h1 j hj)
    · simpa only [← iterTimeDeriv_eq] using h2 j hj x t ht
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj ↦ ?_, fun j hj x t ht ↦ ?_⟩
    · rw [iterTimeDeriv_eq]; exact (hasContBoundedSpatialDerivs_iff _ _ _ _).mpr (h1 j hj)
    · simpa only [iterTimeDeriv_eq] using h2 j hj x t ht

/-! ## Section 7: Periodic Torus and PINN Certificate Bridges -/

lemma torusMeasure_eq (n : ℕ) :
    NewtonViscousHJ.torusMeasure n = Papers.newton_viscous_hj_short.torusMeasure n := rfl

lemma pinnHamBound_iff {n : ℕ} (H : Euc n → Euc n → ℝ) (M₁ M₂ : ℝ) :
    NewtonViscousHJ.PinnHamBound H M₁ M₂ ↔
      Papers.newton_viscous_hj_short.PinnHamBound H M₁ M₂ := by
  have hg_fun : Function.uncurry (NewtonViscousHJ.gradP H) =
      fun q ↦ Papers.newton_viscous_hj_short.gradP H q.1 q.2 :=
    funext fun q ↦ gradP_eq H q.1 q.2
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, h4, by rwa [← hg_fun],
      fun x p ↦ by rw [← gradP_eq]; exact h6 x p, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, h4, by rwa [hg_fun],
      fun x p ↦ by rw [gradP_eq]; exact h6 x p, h7⟩

lemma pinnEnergyConst_eq (T B : ℝ) :
    NewtonViscousHJ.pinnEnergyConst T B = Papers.newton_viscous_hj_short.pinnEnergyConst T B := rfl

lemma slabL2Norm_eq (n : ℕ) (T : ℝ) (F : Euc n → ℝ → ℝ) :
    NewtonViscousHJ.slabL2Norm n T F = Papers.newton_viscous_hj_short.slabL2Norm n T F := rfl

lemma energyNorm_eq (n : ℕ) (T : ℝ) (z : Euc n → ℝ → ℝ) :
    NewtonViscousHJ.energyNorm n T z = Papers.newton_viscous_hj_short.energyNorm n T z := rfl

/-! The internal energy estimate uses functions defined smoothly for all times.
Only their values and derivatives on the closed slab enter the certificate. -/

section Slab
variable {n : ℕ} {T : ℝ} {u u' v v' : Euc n → ℝ → ℝ}

lemma slabL2Norm_congr (hT : 0 ≤ T) (heq : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, u' x t = u x t) :
    Papers.newton_viscous_hj_short.slabL2Norm n T u' = slabL2Norm n T u := by
  rw [← slabL2Norm_eq]
  unfold slabL2Norm
  apply congrArg Real.sqrt
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hT]
  exact fun t ht ↦ congrArg (torusL2Sq n) (funext (heq t ht))

lemma energyNorm_congr (hT : 0 ≤ T) (heq : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, u' x t = u x t) :
    Papers.newton_viscous_hj_short.energyNorm n T u' = energyNorm n T u := by
  rw [← energyNorm_eq]
  unfold energyNorm
  apply congrArg Real.sqrt
  congr 1
  · apply congrArg sSup
    exact Set.EqOn.image_eq fun t ht ↦ congrArg (torusL2Sq n) (funext (heq t ht))
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT]
    exact fun t ht ↦ congrArg (torusGradL2Sq n) (funext (heq t ht))

namespace PeriodicExtension

lemma init (hu : PeriodicExtension T u u') (hT : 0 ≤ T) {g : Euc n → ℝ}
    (hi : ∀ x, u x 0 = g x) (x : Euc n) : u' x 0 = g x :=
  (hu.value 0 ⟨le_rfl, hT⟩ x).trans (hi x)

lemma grad (hu : PeriodicExtension T u u') {t : ℝ} (ht : t ∈ Icc 0 T) (x : Euc n) :
    Papers.newton_viscous_hj_short.spatialGrad u' x t = spatialGradVec u x t := by
  change spatialGradVec u' x t = _
  unfold spatialGradVec
  rw [show (fun y ↦ u' y t) = (fun y ↦ u y t) from funext (hu.value t ht)]

lemma lapl (hu : PeriodicExtension T u u') {t : ℝ} (ht : t ∈ Icc 0 T) (x : Euc n) :
    Papers.newton_viscous_hj_short.spatialLapl u' x t = spatialLaplAt (fun y ↦ u y t) x :=
  congrArg (fun f ↦ spatialLaplAt f x) (funext (hu.value t ht))

lemma add (hu : PeriodicExtension T u u') (hv : PeriodicExtension T v v')
    (su : SmoothPeriodic n T u) (sv : SmoothPeriodic n T v) :
    PeriodicExtension T (fun x t ↦ u x t + v x t) (fun x t ↦ u' x t + v' x t) where
  smooth := hu.smooth.add hv.smooth
  value t ht x := congrArg₂ (· + ·) (hu.value t ht x) (hv.value t ht x)
  time t ht x := by
    rw [Papers.newton_viscous_hj_short.timeDerivAt_add hu.smooth hv.smooth,
      hu.time t ht, hv.time t ht]
    exact (derivWithin_fun_add (su.hasDerivWithinAt_time x t ht).differentiableWithinAt
      (sv.hasDerivWithinAt_time x t ht).differentiableWithinAt).symm

lemma residual (hu : PeriodicExtension T u u') (H : Euc n → Euc n → ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Euc n) :
    Papers.newton_viscous_hj_short.pinnResidual H u' x t = pinnResidual T H u x t := by
  rw [Papers.newton_viscous_hj_short.pinnResidual, hu.time t ht, hu.grad ht, hu.lapl ht]
  rfl

lemma linearResidual (hu : PeriodicExtension T u u') (hv : PeriodicExtension T v v')
    (H : Euc n → Euc n → ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Euc n) :
    Papers.newton_viscous_hj_short.pinnLinearResidual H u' v' x t =
      pinnLinearResidual T H u v x t := by
  rw [Papers.newton_viscous_hj_short.pinnLinearResidual, hv.time t ht, hu.grad ht,
    hv.grad ht, hv.lapl ht, hu.residual H ht, ← gradP_eq]
  rfl

lemma remainder (hu : PeriodicExtension T u u') (hv : PeriodicExtension T v v')
    (H : Euc n → Euc n → ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Euc n) :
    Papers.newton_viscous_hj_short.pinnQuadRemainder H u' v' x t =
      pinnQuadRemainder H u v x t := by
  simp only [Papers.newton_viscous_hj_short.pinnQuadRemainder, hu.grad ht, hv.grad ht,
    ← gradP_eq, pinnQuadRemainder]

lemma gradSq (hu : PeriodicExtension T u u') (hT : 0 ≤ T) :
    Papers.newton_viscous_hj_short.slabL2Norm n T
        (fun x t ↦ ‖Papers.newton_viscous_hj_short.spatialGrad u' x t‖ ^ 2) =
      slabL2Norm n T (fun x t ↦ ‖spatialGradVec u x t‖ ^ 2) :=
  slabL2Norm_congr hT fun _ ht x ↦ by rw [hu.grad ht]

lemma certificate (hu : PeriodicExtension T u u') (hv : PeriodicExtension T v v')
    (hT : 0 ≤ T) (H : Euc n → Euc n → ℝ) (M₂ : ℝ) :
    Papers.newton_viscous_hj_short.pinnCertificate H M₂ T u' v' =
      pinnCertificate H M₂ T u v := by
  unfold Papers.newton_viscous_hj_short.pinnCertificate pinnCertificate
  rw [hv.gradSq hT, slabL2Norm_congr hT (fun t ht ↦ hu.linearResidual hv H ht)]

end PeriodicExtension
end Slab

end NewtonViscousHJ.Bridge
