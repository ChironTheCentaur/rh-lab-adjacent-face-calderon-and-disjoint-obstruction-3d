/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Propagation of smallness along shrinking balls, towards a flat boundary (SS1)

Rung SS1 of the separate-patch adjacent-face stability plan
(`ah106a-adjface/sep-stab/LEAN_PLAN.md`). Continuing a harmonic function from a fixed ball to a
point at depth `a` below a plane where it stops being harmonic needs balls whose radius shrinks
with the depth. The three-ball inequality with radii `r, 2r, 3r` is scale free, so every ball of
the chain costs the same factor `θ = chainExponent = log (3/2) / log 3` in the exponent, and the
number of balls is `≈ log_{4/3} (D/a)`. The result is the exponent `(a/D)^μ`,
`μ = log (1/θ) / log (4/3)`: smallness `δ` on balls at depth `≈ D` gives
`M (δ/M)^{(a/D)^μ}` on the ball of radius `a/5` at depth `a`.

## Main results

* `harmonic_chain_var`: `harmonic_chain` with a radius `r i` per ball; step condition
  `dist (x (i+1)) (x i) + r (i+1) ≤ 2 r i`.
* `harmonic_normal_chain`: the chain `x j = p + (d₀ (3/4)^j) • n`, radii `d₀ (3/4)^j / 5`, for a
  unit vector `n`, if `u` is harmonic on every ball `B(p + s • n, 4s/5)`, `0 < s ≤ d₀`.
* `chainExponent_pow_ge`: `θ^J ≥ (a/D)^μ` for `J = ⌊log_{4/3} (D/a)⌋₊`.
* `harmonic_depth_bound`: the assembled statement at depth `a ∈ (0, D]`:
  `∫_{B̄(p + a • n, a/5)} u² ≤ M (δ/M)^{(a/D)^μ}` from `∫_{B̄(p + s • n, s/5)} u² ≤ δ` for
  `s ∈ [3D/4, D]` and `∫_{B̄(p + s • n, 3s/5)} u² ≤ M` for `s ∈ (0, D]`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.ShrinkingBallChain3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

open Laplacian in
/-- **Propagation of smallness along a chain of balls of varying radius.** Let `Δ u = 0` on each
`B(x_i, 4 r_i)`, `r_i > 0`, `dist (x_{i+1}) (x_i) + r_{i+1} ≤ 2 r_i`,
`∫_{B̄(x_i, 3 r_i)} u² ≤ M` for `i < k`, and `∫_{B̄(x_0, r_0)} u² ≤ δ₀`. Then
`∫_{B̄(x_k, r_k)} u² ≤ δ₀^{θ^k} M^{1-θ^k}`, `θ = chainExponent`. -/
theorem harmonic_chain_var {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {M δ₀ : ℝ} (hM : 0 ≤ M)
    (hδ₀ : 0 ≤ δ₀) (x : ℕ → E) (r : ℕ → ℝ) :
    ∀ k : ℕ, (∀ i < k, 0 < r i) → (∀ i < k, ∀ y ∈ ball (x i) (4 * r i), Δ u y = 0) →
      (∀ i < k, dist (x (i + 1)) (x i) + r (i + 1) ≤ 2 * r i) →
      (∀ i < k, ∫ y in closedBall (x i) (3 * r i), u y ^ 2 ≤ M) →
      (∫ y in closedBall (x 0) (r 0), u y ^ 2 ≤ δ₀) →
      ∫ y in closedBall (x k) (r k), u y ^ 2 ≤
        δ₀ ^ (chainExponent ^ k) * M ^ (1 - chainExponent ^ k) := by
  obtain ⟨hθ0, hθ1⟩ := chainExponent_mem
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ h0
    simpa using h0
  | succ k ih =>
    intro hr hΔ hstep hbig h0
    have hD := ih (fun i hi ↦ hr i (by omega)) (fun i hi ↦ hΔ i (by omega))
      (fun i hi ↦ hstep i (by omega)) (fun i hi ↦ hbig i (by omega)) h0
    have hrk := hr k (by omega)
    have hsub : closedBall (x (k + 1)) (r (k + 1)) ⊆ closedBall (x k) (2 * r k) := by
      intro y hy
      rw [mem_closedBall] at hy ⊢
      linarith [dist_triangle y (x (k + 1)) (x k), hstep k (by omega)]
    have hmono : ∫ y in closedBall (x (k + 1)) (r (k + 1)), u y ^ 2 ≤
        ∫ y in closedBall (x k) (2 * r k), u y ^ 2 :=
      setIntegral_mono_set (integrableOn_sq_closedBall hu.continuous _ _)
        (ae_of_all _ fun _ ↦ sq_nonneg _) (ae_of_all _ hsub)
    have hprop := harmonic_propagation_of_smallness hu (R := 4 * r k) (r₁ := r k)
      (r₂ := 2 * r k) (r₃ := 3 * r k) (hΔ k (by omega)) hrk (by linarith) (by linarith)
      (by linarith) hD (hbig k (by omega))
    rw [threeBallExponent_scale hrk] at hprop
    refine hmono.trans (hprop.trans (le_of_eq ?_))
    rw [rpow_chain_step hδ₀ hM (pow_le_one₀ hθ0.le hθ1.le) hθ0.le hθ1, pow_succ]

/-- Depth of the `j`-th centre of the normal chain. -/
def depth (d₀ : ℝ) (j : ℕ) : ℝ := d₀ * (3 / 4 : ℝ) ^ j

theorem depth_pos {d₀ : ℝ} (hd : 0 < d₀) (j : ℕ) : 0 < depth d₀ j := by
  unfold depth; positivity

theorem depth_le {d₀ : ℝ} (hd : 0 < d₀) (j : ℕ) : depth d₀ j ≤ d₀ := by
  unfold depth
  have : (3 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

theorem depth_succ (d₀ : ℝ) (j : ℕ) : depth d₀ (j + 1) = 3 / 4 * depth d₀ j := by
  unfold depth; rw [pow_succ]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem normal_chain_step {p n : E} (hn : ‖n‖ = 1) {d₀ : ℝ} (hd : 0 < d₀) (j : ℕ) :
    dist (p + depth d₀ (j + 1) • n) (p + depth d₀ j • n) + depth d₀ (j + 1) / 5 ≤
      2 * (depth d₀ j / 5) := by
  have hj := depth_pos hd j
  rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hn, mul_one, depth_succ,
    Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

open Laplacian in
/-- **The normal chain.** For a unit vector `n`, if `Δ u = 0` on `B(p + s • n, 4s/5)` and
`∫_{B̄(p + s • n, 3s/5)} u² ≤ M` for every `0 < s ≤ d₀`, and `∫_{B̄(p + d₀ • n, d₀/5)} u² ≤ δ₀`,
then at depth `d₀ (3/4)^J`: `∫_{B̄(p + d • n, d/5)} u² ≤ δ₀^{θ^J} M^{1-θ^J}`. -/
theorem harmonic_normal_chain {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {M δ₀ d₀ : ℝ} (hM : 0 ≤ M)
    (hδ₀ : 0 ≤ δ₀) (hd : 0 < d₀) {p n : E} (hn : ‖n‖ = 1)
    (hΔ : ∀ s, 0 < s → s ≤ d₀ → ∀ y ∈ ball (p + s • n) (4 / 5 * s), Δ u y = 0)
    (hbig : ∀ s, 0 < s → s ≤ d₀ → ∫ y in closedBall (p + s • n) (3 / 5 * s), u y ^ 2 ≤ M)
    (h0 : ∫ y in closedBall (p + d₀ • n) (d₀ / 5), u y ^ 2 ≤ δ₀) (J : ℕ) :
    ∫ y in closedBall (p + depth d₀ J • n) (depth d₀ J / 5), u y ^ 2 ≤
      δ₀ ^ (chainExponent ^ J) * M ^ (1 - chainExponent ^ J) := by
  have key := harmonic_chain_var hu hM hδ₀ (fun j ↦ p + depth d₀ j • n)
    (fun j ↦ depth d₀ j / 5) J (fun i _ ↦ by have := depth_pos hd i; positivity)
    (fun i _ y hy ↦ hΔ (depth d₀ i) (depth_pos hd i) (depth_le hd i) y
      (by rwa [show 4 * (depth d₀ i / 5) = 4 / 5 * depth d₀ i by ring] at hy))
    (fun i _ ↦ normal_chain_step hn hd i)
    (fun i _ ↦ by
      rw [show 3 * (depth d₀ i / 5) = 3 / 5 * depth d₀ i by ring]
      exact hbig (depth d₀ i) (depth_pos hd i) (depth_le hd i))
    (by simpa [depth] using h0)
  simpa using key

/-- The depth exponent `μ = log (1/θ) / log (4/3)`. -/
def depthExponent : ℝ := Real.log (1 / chainExponent) / Real.log (4 / 3)

theorem depthExponent_pos : 0 < depthExponent := by
  obtain ⟨hθ0, hθ1⟩ := chainExponent_mem
  unfold depthExponent
  apply div_pos
  · exact Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hθ0, hθ1⟩)
  · exact Real.log_pos (by norm_num)

/-- Number of chain steps from depth `≈ D` to depth `a`. -/
def depthSteps (D a : ℝ) : ℕ := ⌊Real.logb (4 / 3) (D / a)⌋₊

/-- `θ^J ≥ (a/D)^μ` for `J = ⌊log_{4/3} (D/a)⌋₊`, `0 < a ≤ D`. -/
theorem chainExponent_pow_ge {D a : ℝ} (ha : 0 < a) (haD : a ≤ D) :
    (a / D) ^ depthExponent ≤ chainExponent ^ depthSteps D a := by
  obtain ⟨hθ0, hθ1⟩ := chainExponent_mem
  have hD : 0 < D := ha.trans_le haD
  set y := Real.logb (4 / 3) (D / a)
  have hy0 : 0 ≤ y := Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ ha]; linarith)
  have hfl : (depthSteps D a : ℝ) ≤ y := Nat.floor_le hy0
  have h1 : chainExponent ^ y ≤ chainExponent ^ (depthSteps D a : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1.le hfl
  rw [Real.rpow_natCast] at h1
  refine le_trans (le_of_eq ?_) h1
  have hl43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (div_pos ha hD), Real.rpow_def_of_pos hθ0]
  congr 1
  simp only [y, depthExponent, Real.logb, one_div, Real.log_inv, Real.log_div ha.ne' hD.ne',
    Real.log_div hD.ne' ha.ne']
  field_simp
  ring

theorem depth_depthSteps (D a : ℝ) :
    a ≤ depth (a * (4 / 3) ^ depthSteps D a) (depthSteps D a) ∧
      depth (a * (4 / 3) ^ depthSteps D a) (depthSteps D a) = a := by
  have : (4 / 3 : ℝ) ^ depthSteps D a * (3 / 4) ^ depthSteps D a = 1 := by
    rw [← mul_pow]; norm_num
  refine ⟨le_of_eq ?_, ?_⟩ <;> · unfold depth; rw [mul_assoc, this, mul_one]

/-- The starting depth `a (4/3)^J` lies in `(3D/4, D]`. -/
theorem start_depth_mem {D a : ℝ} (ha : 0 < a) (haD : a ≤ D) :
    3 / 4 * D < a * (4 / 3) ^ depthSteps D a ∧ a * (4 / 3) ^ depthSteps D a ≤ D := by
  have hD : 0 < D := ha.trans_le haD
  set y := Real.logb (4 / 3) (D / a)
  have hy0 : 0 ≤ y := Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ ha]; linarith)
  have hpow : (4 / 3 : ℝ) ^ y = D / a := Real.rpow_logb (by norm_num) (by norm_num)
    (div_pos hD ha)
  have hfl := Nat.floor_le hy0
  have hlt := Nat.lt_floor_add_one y
  constructor
  · have h1 : (4 / 3 : ℝ) ^ y < (4 / 3 : ℝ) ^ ((depthSteps D a : ℝ) + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast, hpow] at h1
    rw [div_lt_iff₀ ha] at h1
    nlinarith
  · have h1 : (4 / 3 : ℝ) ^ (depthSteps D a : ℝ) ≤ (4 / 3 : ℝ) ^ y :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
    rw [Real.rpow_natCast, hpow, le_div_iff₀ ha] at h1
    linarith

theorem rpow_mono_exponent_of_le {δ M s s' : ℝ} (hδ : 0 ≤ δ) (hM : 0 < M) (hδM : δ ≤ M)
    (hs' : 0 ≤ s') (hs : s' ≤ s) : δ ^ s * M ^ (1 - s) ≤ M * (δ / M) ^ s' := by
  have hq0 : 0 ≤ δ / M := div_nonneg hδ hM.le
  have hq1 : δ / M ≤ 1 := (div_le_one hM).2 hδM
  have he : δ ^ s * M ^ (1 - s) = M * (δ / M) ^ s := by
    rw [Real.div_rpow hδ hM.le, Real.rpow_sub hM, Real.rpow_one]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' hq0 hq1 hs' hs) hM.le

open Laplacian in
/-- **Smallness at depth `a`.** Let `n` be a unit vector, `0 < a ≤ D`, `0 ≤ δ ≤ M`, `0 < M`.
If `Δ u = 0` on `B(p + s • n, 4s/5)` and `∫_{B̄(p + s • n, 3s/5)} u² ≤ M` for `0 < s ≤ D`, and
`∫_{B̄(p + s • n, s/5)} u² ≤ δ` for `3D/4 < s ≤ D`, then
`∫_{B̄(p + a • n, a/5)} u² ≤ M (δ/M)^{(a/D)^μ}`, `μ = depthExponent`. -/
theorem harmonic_depth_bound {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {M δ D a : ℝ} (hM : 0 < M)
    (hδ : 0 ≤ δ) (hδM : δ ≤ M) (ha : 0 < a) (haD : a ≤ D) {p n : E} (hn : ‖n‖ = 1)
    (hΔ : ∀ s, 0 < s → s ≤ D → ∀ y ∈ ball (p + s • n) (4 / 5 * s), Δ u y = 0)
    (hbig : ∀ s, 0 < s → s ≤ D → ∫ y in closedBall (p + s • n) (3 / 5 * s), u y ^ 2 ≤ M)
    (h0 : ∀ s, 3 / 4 * D < s → s ≤ D → ∫ y in closedBall (p + s • n) (s / 5), u y ^ 2 ≤ δ) :
    ∫ y in closedBall (p + a • n) (a / 5), u y ^ 2 ≤ M * (δ / M) ^ ((a / D) ^ depthExponent) := by
  set J := depthSteps D a
  set d₀ := a * (4 / 3) ^ J
  obtain ⟨hlo, hhi⟩ := start_depth_mem ha haD
  have hd₀ : 0 < d₀ := by positivity
  have hch := harmonic_normal_chain hu hM.le hδ hd₀ hn
    (fun s hs hsd ↦ hΔ s hs (hsd.trans hhi)) (fun s hs hsd ↦ hbig s hs (hsd.trans hhi))
    (h0 d₀ hlo hhi) J
  rw [(depth_depthSteps D a).2] at hch
  exact hch.trans (rpow_mono_exponent_of_le hδ hM hδM
    (Real.rpow_nonneg (div_pos ha (ha.trans_le haD)).le _) (chainExponent_pow_ge ha haD))

end MathlibExt.Analysis.Scattering.ShrinkingBallChain3D
