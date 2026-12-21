/-
Copyright (c) 2026 Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Extension of functions defined on a finite time interval

Reflect the values about each endpoint, compressing the exterior time distance
`s ≥ 0` to `s T / (T + s)`. This maps the exterior back into the slab with
unit speed at the endpoints, so the two one-sided derivatives agree there.
-/

@[expose] public section

noncomputable section

namespace NewtonViscousHJ.TimeExtension

open Set

/-- Nearest point of the time interval. -/
def clip (T t : ℝ) : ℝ := max 0 (min t T)

/-- Reflected time inside the slab, equal to the original time on the slab. -/
def reflect (T t : ℝ) : ℝ :=
  clip T t - (t - clip T t) * T / (T + |t - clip T t|)

/-- Derivative of the distance compression, evaluated at the distance to the slab. -/
def weight (T t : ℝ) : ℝ := (T / (T + |t - clip T t|)) ^ 2

lemma continuous_clip (T : ℝ) : Continuous (clip T) :=
  continuous_const.max (continuous_id.min continuous_const)

variable {T : ℝ}

lemma continuous_reflect (hT : 0 < T) : Continuous (reflect T) :=
  (continuous_clip T).sub (((continuous_id.sub (continuous_clip T)).mul continuous_const).div
    (continuous_const.add (continuous_id.sub (continuous_clip T)).abs)
    (fun _ ↦ (add_pos_of_pos_of_nonneg hT (abs_nonneg _)).ne'))

lemma continuous_weight (hT : 0 < T) : Continuous (weight T) :=
  (continuous_const.div (continuous_const.add (continuous_id.sub (continuous_clip T)).abs)
    (fun _ ↦ (add_pos_of_pos_of_nonneg hT (abs_nonneg _)).ne')).pow 2

lemma clip_mem (hT : 0 < T) (t : ℝ) : clip T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩

lemma clip_eq (_hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) : clip T t = t := by
  rw [clip, min_eq_left ht.2, max_eq_right ht.1]

lemma reflect_eq (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) : reflect T t = t := by
  simp [reflect, clip_eq hT ht]

lemma weight_eq (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) : weight T t = 1 := by
  simp [weight, clip_eq hT ht, hT.ne']

private def compress (T s : ℝ) : ℝ := s * T / (T + s)

private lemma compress_mem (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s) : compress T s ∈ Icc 0 T := by
  unfold compress
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg T])⟩

private lemma clip_left {t : ℝ} (ht : t ≤ 0) : clip T t = 0 :=
  max_eq_left ((min_le_left _ _).trans ht)

private lemma clip_right (hT : 0 < T) {t : ℝ} (ht : T ≤ t) : clip T t = T := by
  rw [clip, min_eq_right ht, max_eq_right hT.le]

private lemma reflect_left {t : ℝ} (ht : t ≤ 0) : reflect T t = compress T (-t) := by
  simp [reflect, clip_left ht, compress, abs_of_nonpos ht, neg_div]

private lemma reflect_right (hT : 0 < T) {t : ℝ} (ht : T ≤ t) :
    reflect T t = T - compress T (t - T) := by
  simp [reflect, clip_right hT ht, compress, abs_of_nonneg (sub_nonneg.mpr ht)]

lemma reflect_mem (hT : 0 < T) (t : ℝ) : reflect T t ∈ Icc 0 T := by
  rcases le_total t 0 with ht | ht
  · rw [reflect_left ht]
    exact compress_mem hT (neg_nonneg.mpr ht)
  rcases le_total t T with ht' | ht'
  · rw [reflect_eq hT ⟨ht, ht'⟩]
    exact ⟨ht, ht'⟩
  rw [reflect_right hT ht']
  have hs := compress_mem hT (sub_nonneg.mpr ht')
  exact ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩

private lemma hasDerivAt_compress (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (compress T) ((T / (T + s)) ^ 2) s := by
  have hd := ((hasDerivAt_id' s).mul_const T).fun_div ((hasDerivAt_id' s).const_add T)
    (show T + s ≠ 0 by positivity)
  exact hd.congr_deriv (by rw [div_pow]; ring)

private lemma within_closed {f : ℝ → ℝ} {a t : ℝ} {s : Set ℝ} (hs : IsClosed s)
    (h : t ∈ s → HasDerivWithinAt f a s t) : HasDerivWithinAt f a s t := by
  by_cases ht : t ∈ s
  · exact h ht
  exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
    (HasFDerivWithinAt.of_notMem_closure (by rwa [hs.closure_eq]))

/-- The extension is differentiable on the whole line, with the original derivative
on the slab and a weighted reflected derivative elsewhere. -/
lemma hasDerivAt_extend (hT : 0 < T) {f d : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (d t) (Icc 0 T) t) (t : ℝ) :
    HasDerivAt (fun s ↦ f (clip T s) + f (clip T s) - f (reflect T s))
      (d (reflect T t) * weight T t) t := by
  have hout (s : Set ℝ) (c : ℝ) (hc : ∀ y ∈ s, clip T y = c) (ht : t ∈ s)
      (hd : HasDerivWithinAt (reflect T) (-weight T t) s t) :
      HasDerivWithinAt (fun y ↦ f (clip T y) + f (clip T y) - f (reflect T y))
        (d (reflect T t) * weight T t) s t := by
    have hr := (hf _ (reflect_mem hT t)).comp t hd (fun y _ ↦ reflect_mem hT y)
    have h := hr.const_sub (f c + f c)
    rw [mul_neg, neg_neg] at h
    exact h.congr_of_mem (fun y hy ↦ by simp only [hc y hy, Function.comp_apply]) ht
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ)),
    ← Icc_union_Ici_eq_Ici hT.le]
  refine HasDerivWithinAt.union ?_ (HasDerivWithinAt.union ?_ ?_)
  · apply within_closed isClosed_Iic
    intro ht
    apply hout _ 0 (fun _ hy ↦ clip_left hy) ht
    have hd := (hasDerivAt_compress hT (neg_nonneg.mpr ht)).comp t (hasDerivAt_id' t).neg
    rw [weight, clip_left ht, sub_zero, abs_of_nonpos ht]
    simpa only [mul_neg, mul_one] using
      (hd.hasDerivWithinAt.congr_of_mem (fun y hy ↦ reflect_left hy) ht)
  · apply within_closed isClosed_Icc
    intro ht
    rw [reflect_eq hT ht, weight_eq hT ht, mul_one]
    exact (hf t ht).congr_of_mem (fun y hy ↦ by
      simp [clip_eq hT hy, reflect_eq hT hy]) ht
  · apply within_closed isClosed_Ici
    intro ht
    apply hout _ T (fun _ hy ↦ clip_right hT hy) ht
    have hd := ((hasDerivAt_compress hT (sub_nonneg.mpr ht)).comp t
      ((hasDerivAt_id' t).sub_const T)).const_sub T
    rw [weight, clip_right hT ht, abs_of_nonneg (sub_nonneg.mpr ht)]
    simpa only [mul_one] using
      (hd.hasDerivWithinAt.congr_of_mem (fun y hy ↦ reflect_right hT hy) ht)

end NewtonViscousHJ.TimeExtension
