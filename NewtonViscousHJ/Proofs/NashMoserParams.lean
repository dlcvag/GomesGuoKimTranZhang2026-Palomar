/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang
-/
module

public import NewtonViscousHJ.Proofs.NashMoserStep

/-!
# Nash--Moser Parameter Selection, Exponents, and Finite Scale Sums (`Section 6`)

This module implements the parameter choices and superexponential growth/decay bounds for
Steps 1–4 of Theorem 6.1 (`main_short.tex:1545-1866`):
- Closed-form exponent parameters `nmExpA`, `nmSigma`, `nmExpP`, `nmExpChi`, `nmGap1`, `nmGap2`,
  `nmOmega` depending solely on `μ ∈ [0, 1)`;
- Exact condition `μ / (2 - μ) < σ < 1` (`nmSigma_gt_mu_div`), cancellation identity
  `nmSigma μ - nmExpP μ * μ = (1 - μ) / 2`, and the two Step 3 exponent bounds
  `nm_exp_smooth_le`, `nm_exp_quad_le` (`main_short.tex:1811-1825`);
- Damped Step 2 contraction `damped_contraction_le` (`main_short.tex:1780-1792`);
- Elementary finite-sum bounds `nm_superexp_tail_sum` and `nm_high_sum_le`.
-/

namespace Papers.newton_viscous_hj_short

open Filter Finset
open scoped Topology

public section

noncomputable section

/-! ### Closed-Form Section 6 Parameters -/

/-- Residual decay exponent `a = 3 / 2`. -/
@[expose] def nmExpA : ℝ := 3 / 2

/-- Spatial Hölder exponent `σ(μ) = 1 / (2 - μ) ∈ [1 / 2, 1)`. -/
@[expose] def nmSigma (μ : ℝ) : ℝ := 1 / (2 - μ)

/-- Viscosity loss exponent `p(μ) = (1 + σ(μ)) / 2`. -/
@[expose] def nmExpP (μ : ℝ) : ℝ := (1 + nmSigma μ) / 2

/-- Superexponential scale base `χ(μ) = 1 + (1 - μ) / 12 ∈ (1, 4 / 3)`. -/
@[expose] def nmExpChi (μ : ℝ) : ℝ := 1 + (1 - μ) / 12

/-- First gap in `eq:param-choice-corrected-2` in `main_short.tex`.
`3 + σ - p μ - (3 - a) / χ - a χ`. -/
@[expose] def nmGap1 (μ : ℝ) : ℝ :=
  3 + nmSigma μ - nmExpP μ * μ - (3 - nmExpA) / nmExpChi μ - nmExpA * nmExpChi μ

/-- Second gap in `eq:param-choice-corrected-2` in `main_short.tex`.
`2 a - 1 - a χ`. -/
@[expose] def nmGap2 (μ : ℝ) : ℝ :=
  2 * nmExpA - 1 - nmExpA * nmExpChi μ

/-- Gap `ω = min(gap₁, gap₂)` following `eq:param-choice-corrected-2` in `main_short.tex`. -/
@[expose] def nmOmega (μ : ℝ) : ℝ := min (nmGap1 μ) (nmGap2 μ)

/-- Superexponential smoothing parameter sequence `θ_k = θ₀ ^ (χ ^ k)`. -/
@[expose] def nmScale (θ₀ χ : ℝ) (k : ℕ) : ℝ := θ₀ ^ (χ ^ k)

theorem nmExpA_gt_one : 1 < nmExpA := by rw [nmExpA]; norm_num

theorem nmExpA_lt_two : nmExpA < 2 := by rw [nmExpA]; norm_num

theorem nmSigma_pos {μ : ℝ} (_hμ0 : 0 ≤ μ) (hμ1 : μ < 1) : 0 < nmSigma μ := by
  rw [nmSigma]; exact div_pos zero_lt_one (by linarith)

theorem nmSigma_lt_one {μ : ℝ} (_hμ0 : 0 ≤ μ) (hμ1 : μ < 1) : nmSigma μ < 1 := by
  rw [nmSigma, div_lt_one (by linarith)]; linarith

theorem nmSigma_ge_half {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) : 1 / 2 ≤ nmSigma μ := by
  rw [nmSigma, one_div, one_div]
  exact (inv_le_inv₀ zero_lt_two (by linarith)).mpr (by linarith)

theorem nmExpP_pos {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) : 0 < nmExpP μ := by
  rw [nmExpP]; linarith [nmSigma_pos hμ0 hμ1]

theorem nmExpP_lt_one {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) : nmExpP μ < 1 := by
  rw [nmExpP]; linarith [nmSigma_lt_one hμ0 hμ1]

theorem nmExpChi_gt_one {μ : ℝ} (hμ1 : μ < 1) : 1 < nmExpChi μ := by
  rw [nmExpChi]; linarith

theorem nmExpChi_lt_four_thirds {μ : ℝ} (hμ0 : 0 ≤ μ) : nmExpChi μ < 4 / 3 := by
  rw [nmExpChi]; linarith

theorem nmSigma_gt_mu_div {μ : ℝ} (_hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    μ / (2 - μ) < nmSigma μ := by
  rw [nmSigma]
  exact div_lt_div_of_pos_right hμ1 (by linarith)

/-- Exact viscosity cancellation identity `σ - p * μ = (1 - μ) / 2`. -/
theorem nmSigma_sub_p_mul_mu {μ : ℝ} (hμ1 : μ < 1) :
    nmSigma μ - nmExpP μ * μ = (1 - μ) / 2 := by
  rw [nmExpP, nmSigma]
  have h2 : (2 : ℝ) - μ ≠ 0 := by linarith
  field_simp
  ring

theorem nmGap1_pos {μ : ℝ} (_hμ0 : 0 ≤ μ) (hμ1 : μ < 1) : 0 < nmGap1 μ := by
  have hχ : 0 < nmExpChi μ := by linarith [nmExpChi_gt_one hμ1]
  have hcancel := nmSigma_sub_p_mul_mu hμ1
  dsimp only [nmGap1]
  have hkey : (3 - nmExpA) < nmExpChi μ *
      (3 + nmSigma μ - nmExpP μ * μ - nmExpA * nmExpChi μ) := by
    rw [add_sub_assoc, hcancel, nmExpA, nmExpChi]
    have hδ0 : 0 < 1 - μ := by linarith
    nlinarith
  have hkey' : (3 - nmExpA) / nmExpChi μ <
      3 + nmSigma μ - nmExpP μ * μ - nmExpA * nmExpChi μ :=
    (div_lt_iff₀ hχ).mpr (by linarith)
  linarith

theorem nmGap2_pos {μ : ℝ} (hμ0 : 0 ≤ μ) (_hμ1 : μ < 1) : 0 < nmGap2 μ := by
  dsimp only [nmGap2]
  rw [nmExpA, nmExpChi]
  linarith

theorem nmOmega_pos {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) : 0 < nmOmega μ :=
  lt_min (nmGap1_pos hμ0 hμ1) (nmGap2_pos hμ0 hμ1)

/-! ### Step 3 Exponent Inequalities (`main_short.tex:1807-1825`) -/

/-- Step 3 exponent bound for the two smoothing terms:
`-3 - σ + p * μ + (3 - a) / χ ≤ -a * χ - ω`. -/
theorem nm_exp_smooth_le (μ : ℝ) :
    -3 - nmSigma μ + nmExpP μ * μ + (3 - nmExpA) / nmExpChi μ ≤
      -nmExpA * nmExpChi μ - nmOmega μ := by
  have hmin : nmOmega μ ≤ nmGap1 μ := min_le_left _ _
  dsimp only [nmGap1] at hmin
  linarith

/-- Step 3 exponent bound for the quadratic term:
`1 - 2 * a ≤ -a * χ - ω`. -/
theorem nm_exp_quad_le (μ : ℝ) :
    1 - 2 * nmExpA ≤ -nmExpA * nmExpChi μ - nmOmega μ := by
  have hmin : nmOmega μ ≤ nmGap2 μ := min_le_right _ _
  dsimp only [nmGap2] at hmin
  linarith

/-- Elementary Step 2 damped contraction (`main_short.tex:1780-1792`):
if `Y 0 ≤ M₀` and `Y (i + 1) ≤ (1 / 2) * Y i + C` for all `i < k`, then
`Y i ≤ max M₀ (2 * C)` for all `i ≤ k`. -/
theorem damped_contraction_le {Y : ℕ → ℝ} {C M₀ : ℝ} (_hC : 0 ≤ C) (_hM₀ : 0 ≤ M₀)
    (h0 : Y 0 ≤ M₀) {k : ℕ} (hstep : ∀ i < k, Y (i + 1) ≤ (1 / 2 : ℝ) * Y i + C) :
    ∀ i ≤ k, Y i ≤ max M₀ (2 * C) := by
  intro i hi
  induction i with
  | zero => exact h0.trans (le_max_left _ _)
  | succ i ih =>
    have hprev := ih (Nat.le_of_succ_le hi)
    have hs := hstep i hi
    have h2C : 2 * C ≤ max M₀ (2 * C) := le_max_right _ _
    linarith

/-! ### Basic Properties of `nmScale` and Elementary Growth Bounds -/

@[simp]
theorem nmScale_zero (θ₀ χ : ℝ) : nmScale θ₀ χ 0 = θ₀ := by
  simp [nmScale]

theorem nmScale_succ {θ₀ : ℝ} (hθ0 : 0 ≤ θ₀) (χ : ℝ) (k : ℕ) :
    nmScale θ₀ χ (k + 1) = (nmScale θ₀ χ k) ^ χ := by
  unfold nmScale
  rw [pow_succ, Real.rpow_mul hθ0]

theorem nmScale_ge_theta0 {θ₀ χ : ℝ} (hθ : 1 ≤ θ₀) (hχ : 1 ≤ χ) (k : ℕ) :
    θ₀ ≤ nmScale θ₀ χ k := by
  unfold nmScale
  conv_lhs => rw [← Real.rpow_one θ₀]
  exact Real.rpow_le_rpow_of_exponent_le hθ (one_le_pow₀ hχ)

theorem nmScale_ge_two {θ₀ χ : ℝ} (hθ : 2 ≤ θ₀) (hχ : 1 < χ) (k : ℕ) :
    2 ≤ nmScale θ₀ χ k :=
  hθ.trans (nmScale_ge_theta0 (by linarith) hχ.le k)

theorem nmScale_pos {θ₀ χ : ℝ} (hθ : 2 ≤ θ₀) (hχ : 1 < χ) (k : ℕ) :
    0 < nmScale θ₀ χ k := by
  linarith [nmScale_ge_two hθ hχ k]

theorem nmScale_mono {θ₀ χ : ℝ} (hθ : 2 ≤ θ₀) (hχ : 1 < χ) {j k : ℕ} (hjk : j ≤ k) :
    nmScale θ₀ χ j ≤ nmScale θ₀ χ k := by
  unfold nmScale
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (pow_le_pow_right₀ hχ.le hjk)

/-- Bernoulli linear lower bound `1 + j * (χ - 1) ≤ χ ^ j` for `1 < χ`. -/
theorem chi_pow_ge_linear {χ : ℝ} (hχ : 1 < χ) (j : ℕ) :
    1 + (j : ℝ) * (χ - 1) ≤ χ ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow_ge : (1 : ℝ) ≤ χ ^ j := one_le_pow₀ hχ.le
    rw [Nat.cast_succ, pow_succ]
    nlinarith [sub_nonneg.mpr hχ.le]

/-- Closed-form finite geometric sum identity `(1 - q ^ N) / (1 - q)`. -/
private lemma geom_finset_sum_eq {q : ℝ} (hq1 : q ≠ 1) (N : ℕ) :
    ∑ r ∈ Finset.range N, q ^ r = (1 - q ^ N) / (1 - q) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    field_simp
    ring

/-- Finite geometric sum upper bound `∑_{r < N} q ^ r ≤ (1 - q)⁻¹` for `0 ≤ q < 1`. -/
theorem geom_finset_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ r ∈ Finset.range N, q ^ r ≤ (1 - q)⁻¹ := by
  rw [geom_finset_sum_eq hq1.ne N, div_eq_mul_inv]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (sub_le_self 1 (pow_nonneg hq0 N)) (inv_nonneg.mpr (by linarith [hq1]))

private lemma sum_range_reverse_eq {f : ℕ → ℝ} (N : ℕ) :
    ∑ i ∈ Finset.range N, f (N - 1 - i) = ∑ j ∈ Finset.range N, f j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ, Nat.sub_zero]
    have hcongr : ∑ x ∈ Finset.range N, f (N + 1 - 1 - (x + 1)) =
        ∑ x ∈ Finset.range N, f (N - 1 - x) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_lt : x < N := Finset.mem_range.mp hx
      congr 1
      omega
    rw [hcongr, ih, Nat.add_sub_cancel, add_comm]

/-! ### Elementary Finite Scale Sums and Decay Lemmas -/

/-- **Sum 1 (Superexponential tail)**: for `1 < a` and `1 < χ`, there exists `C > 0`
(depending only on `a, χ`) such that for every `θ₀ ≥ 2` and `k, j : ℕ`,
`∑_{r < j} θ_{k + r} ^ (1 - a) ≤ C * θ_k ^ (1 - a)`. -/
theorem nm_superexp_tail_sum {a χ : ℝ} (ha : 1 < a) (hχ : 1 < χ) :
    ∃ C > 0, ∀ {θ₀ : ℝ}, 2 ≤ θ₀ → ∀ k j : ℕ,
      ∑ r ∈ Finset.range j, (nmScale θ₀ χ (k + r)) ^ (1 - a) ≤
        C * (nmScale θ₀ χ k) ^ (1 - a) := by
  let d : ℝ := (1 - a) * (χ - 1)
  have hd_neg : d < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  let q : ℝ := (2 : ℝ) ^ d
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) d
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hd_neg
  refine ⟨(1 - q)⁻¹, inv_pos.mpr (by linarith), fun {θ₀} hθ k j ↦ ?_⟩
  have hθ1 : 1 ≤ θ₀ := by linarith
  have hterm : ∀ r : ℕ, (nmScale θ₀ χ (k + r)) ^ (1 - a) ≤
      (nmScale θ₀ χ k) ^ (1 - a) * q ^ r := fun r ↦ by
    unfold nmScale
    rw [← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith)]
    have hpow_ge : (1 : ℝ) ≤ χ ^ k := one_le_pow₀ hχ.le
    have hr_nonneg : 0 ≤ (r : ℝ) * (χ - 1) := mul_nonneg (Nat.cast_nonneg r) (by linarith)
    have hexp_ge : χ ^ k + (r : ℝ) * (χ - 1) ≤ χ ^ (k + r) := by
      rw [pow_add]
      nlinarith [chi_pow_ge_linear hχ r]
    have hexp_le : χ ^ (k + r) * (1 - a) ≤ χ ^ k * (1 - a) + (r : ℝ) * d := by
      have hm := mul_le_mul_of_nonpos_right hexp_ge (by linarith : 1 - a ≤ 0)
      dsimp only [d]
      linarith
    have hrpow1 : θ₀ ^ (χ ^ (k + r) * (1 - a)) ≤ θ₀ ^ (χ ^ k * (1 - a) + (r : ℝ) * d) :=
      Real.rpow_le_rpow_of_exponent_le hθ1 hexp_le
    rw [Real.rpow_add (by linarith)] at hrpow1
    have hbase_le : θ₀ ^ d ≤ q :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hθ hd_neg.le
    have hpow_le : θ₀ ^ ((r : ℝ) * d) ≤ q ^ r := by
      rw [mul_comm, Real.rpow_mul (by linarith : 0 ≤ θ₀), Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) d) hbase_le r
    exact hrpow1.trans (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (by linarith) _))
  calc ∑ r ∈ Finset.range j, (nmScale θ₀ χ (k + r)) ^ (1 - a)
      ≤ ∑ r ∈ Finset.range j, (nmScale θ₀ χ k) ^ (1 - a) * q ^ r :=
        Finset.sum_le_sum fun r _ ↦ hterm r
    _ = (nmScale θ₀ χ k) ^ (1 - a) * ∑ r ∈ Finset.range j, q ^ r := by
        rw [Finset.mul_sum]
    _ ≤ (nmScale θ₀ χ k) ^ (1 - a) * (1 - q)⁻¹ :=
        mul_le_mul_of_nonneg_left (geom_finset_sum_le hq0 hq1 j)
          (Real.rpow_nonneg (nmScale_pos hθ hχ k).le _)
    _ = (1 - q)⁻¹ * (nmScale θ₀ χ k) ^ (1 - a) := mul_comm _ _

/-- Superexponential decay `nmScale θ₀ χ k ^ (-α) → 0` as `k → ∞` for `α > 0`, `χ > 1`,
`θ₀ ≥ 2`. -/
theorem nmScale_rpow_neg_tendsto_zero {α χ θ₀ : ℝ} (hα : 0 < α) (hχ : 1 < χ) (hθ : 2 ≤ θ₀) :
    Tendsto (fun k : ℕ ↦ (nmScale θ₀ χ k) ^ (-α)) atTop (𝓝 0) := by
  let q : ℝ := (2 : ℝ) ^ (-α * (χ - 1))
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (mul_neg_of_neg_of_pos (by linarith) (by linarith))
  have hqt : Tendsto (fun k : ℕ ↦ q ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  refine squeeze_zero (fun k ↦ Real.rpow_nonneg (nmScale_pos hθ hχ k).le _) (fun k ↦ ?_) hqt
  unfold nmScale
  rw [← Real.rpow_mul (by linarith)]
  have hexp : 1 + (k : ℝ) * (χ - 1) ≤ χ ^ k := chi_pow_ge_linear hχ k
  have hpow : θ₀ ^ (χ ^ k * (-α)) ≤ θ₀ ^ ((k : ℝ) * (-α * (χ - 1))) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  have hpow' : θ₀ ^ ((k : ℝ) * (-α * (χ - 1))) ≤ q ^ k := by
    have hbase : θ₀ ^ (-α * (χ - 1)) ≤ q := Real.rpow_le_rpow_of_nonpos (by norm_num) hθ
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    rw [mul_comm (k : ℝ) (-α * (χ - 1)), Real.rpow_mul (by linarith : 0 ≤ θ₀), Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hbase k
  exact hpow.trans hpow'

/-- **Sum 2 (High-norm sum)**: for `γ > 0` and `1 < χ`, there exists `C > 0`
(depending only on `γ, χ`) such that `∑_{i < k} θ_i ^ γ ≤ C * θ_k ^ (γ / χ)`. -/
theorem nm_high_sum_le {γ χ : ℝ} (hγ : 0 < γ) (hχ : 1 < χ) :
    ∃ C > 0, ∀ {θ₀ : ℝ}, 2 ≤ θ₀ → ∀ k : ℕ,
      ∑ i ∈ Finset.range k, (nmScale θ₀ χ i) ^ γ ≤
        C * (nmScale θ₀ χ k) ^ (γ / χ) := by
  let d : ℝ := -γ * (χ - 1)
  have hd_neg : d < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  let q : ℝ := (2 : ℝ) ^ d
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) d
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hd_neg
  refine ⟨(1 - q)⁻¹, inv_pos.mpr (by linarith), fun {θ₀} hθ k ↦ ?_⟩
  cases k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg (nmScale_pos hθ hχ 0).le _)
  | succ k' =>
    have hscale_div : (nmScale θ₀ χ (k' + 1)) ^ (γ / χ) = (nmScale θ₀ χ k') ^ γ := by
      rw [nmScale_succ (by linarith) χ k', ← Real.rpow_mul (nmScale_pos hθ hχ k').le,
        mul_div_cancel₀ γ (by linarith : χ ≠ 0)]
    rw [hscale_div]
    have hterm : ∀ i ∈ Finset.range (k' + 1), (nmScale θ₀ χ i) ^ γ ≤
        (nmScale θ₀ χ k') ^ γ * q ^ (k' - i) := fun i hi ↦ by
      have hi_le : i ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      unfold nmScale
      rw [← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith)]
      have hpow_ge : (1 : ℝ) ≤ χ ^ i := one_le_pow₀ hχ.le
      have hsub_ge : ((k' - i : ℕ) : ℝ) * (χ - 1) ≤ χ ^ k' - χ ^ i := by
        have hsum : χ ^ k' = χ ^ i * χ ^ (k' - i) := by
          rw [← pow_add, Nat.add_sub_cancel' hi_le]
        rw [hsum]
        have hlin := chi_pow_ge_linear hχ (k' - i)
        nlinarith [mul_nonneg (Nat.cast_nonneg (k' - i)) (by linarith : 0 ≤ χ - 1)]
      have hexp_le : χ ^ i * γ ≤ χ ^ k' * γ + ((k' - i : ℕ) : ℝ) * d := by
        dsimp only [d]; nlinarith
      have hrpow1 : θ₀ ^ (χ ^ i * γ) ≤ θ₀ ^ (χ ^ k' * γ + ((k' - i : ℕ) : ℝ) * d) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
      rw [Real.rpow_add (by linarith)] at hrpow1
      have hbase_le : θ₀ ^ d ≤ q := Real.rpow_le_rpow_of_nonpos (by norm_num) hθ hd_neg.le
      have hpow_le : θ₀ ^ (((k' - i : ℕ) : ℝ) * d) ≤ q ^ (k' - i) := by
        rw [mul_comm, Real.rpow_mul (by linarith : 0 ≤ θ₀), Real.rpow_natCast]
        exact pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) d) hbase_le (k' - i)
      exact hrpow1.trans (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (by linarith) _))
    calc ∑ i ∈ Finset.range (k' + 1), (nmScale θ₀ χ i) ^ γ
        ≤ ∑ i ∈ Finset.range (k' + 1), (nmScale θ₀ χ k') ^ γ * q ^ (k' - i) :=
          Finset.sum_le_sum hterm
      _ = (nmScale θ₀ χ k') ^ γ * ∑ i ∈ Finset.range (k' + 1), q ^ (k' - i) := by
          rw [Finset.mul_sum]
      _ = (nmScale θ₀ χ k') ^ γ * ∑ j ∈ Finset.range (k' + 1), q ^ j := by
          congr 1
          exact sum_range_reverse_eq (f := fun j ↦ q ^ j) (k' + 1)
      _ ≤ (nmScale θ₀ χ k') ^ γ * (1 - q)⁻¹ :=
          mul_le_mul_of_nonneg_left (geom_finset_sum_le hq0 hq1 (k' + 1))
            (Real.rpow_nonneg (nmScale_pos hθ hχ k').le _)
      _ = (1 - q)⁻¹ * (nmScale θ₀ χ k') ^ γ := mul_comm _ _

end

end

end Papers.newton_viscous_hj_short
