/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D
public import MathlibExt.Analysis.Scattering.ShrinkingBallChain3D

/-!
# From a small ball to a point near the edge: fixed chain, then a cone (SS4e, part 1)

Rung SS4e of the separate-patch stability plan (`ah106a-adjface/sep-stab/ss4/S4E_PLAN.md`).
A harmonic function `D`, bounded by `K` on an open set `V`, with `∫ D² ≤ δ` on a ball
`B̄(a₀, Dc/5)`, is carried to the start balls of a cone of depth `Dc` by straight chains of `N`
balls of radius `s/5` (`segment_chain`), and then down the cone to depth `a`
(`harmonic_depth_bound`). The mean value inequality turns the `L²` bound at depth `a` into a
pointwise bound:

`|D (p + a n)| ≤ ((a/5)³ radInt)⁻¹ √((a/5)³ unitVol · M (δ/M)^{θ^N (a/Dc)^μ})`,
`M = coneM K Dc = K² (3Dc/5)³ unitVol`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
open _root_.InnerProductSpace Laplacian
open MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D
open MathlibExt.Analysis.Scattering.ShrinkingBallChain3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem unitVol_pos : 0 < unitVol := by
  unfold unitVol
  rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

/-- The a priori bound of the chain: `K² · vol B̄(3Dc/5)`. -/
def coneM (K Dc : ℝ) : ℝ := K ^ 2 * ((3 / 5 * Dc) ^ 3 * unitVol)

theorem coneM_pos {K Dc : ℝ} (hK : 0 < K) (hDc : 0 < Dc) : 0 < coneM K Dc := by
  unfold coneM; have := unitVol_pos; positivity

/-- `∫_{B̄(x,r)} D² ≤ coneM K Dc` when `|D| ≤ K` on `B̄(x,r) ⊆ V`, `r ≤ 3Dc/5`. -/
theorem sq_integral_le_coneM {D : R3 → ℝ} (hD : Continuous D) {V : Set R3} {K Dc : ℝ}
    (hbd : ∀ x ∈ V, |D x| ≤ K) {x : R3} {r : ℝ} (hr : 0 ≤ r)
    (hrD : r ≤ 3 / 5 * Dc) (hsub : closedBall x r ⊆ V) :
    ∫ y in closedBall x r, D y ^ 2 ≤ coneM K Dc := by
  have hfin : volume (closedBall x r) < ⊤ := measure_closedBall_lt_top
  have h1 : ∫ y in closedBall x r, D y ^ 2 ≤ ∫ _y in closedBall x r, K ^ 2 := by
    refine setIntegral_mono_on ((hD.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall x r)) (integrableOn_const hfin.ne) measurableSet_closedBall
      fun y hy => ?_
    have := hbd y (hsub hy)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [setIntegral_const, smul_eq_mul, volume_real_closedBall x hr] at h1
  refine h1.trans ?_
  unfold coneM
  have := unitVol_pos
  have h3 : r ^ 3 ≤ (3 / 5 * Dc) ^ 3 := pow_le_pow_left₀ hr hrD 3
  nlinarith [sq_nonneg K, mul_le_mul_of_nonneg_right h3 this.le]

/-- **Fixed chain, then cone, then the mean value inequality.** -/
theorem abs_le_of_cone_chain {D : R3 → ℝ} (hD : ContDiff ℝ ∞ D) {V : Set R3} (hV : IsOpen V)
    (hΔ : ∀ x ∈ V, Δ D x = 0) {K : ℝ} (hK : 0 < K) (hbd : ∀ x ∈ V, |D x| ≤ K)
    {p n a₀ : R3} (hn : ‖n‖ = 1) {Dc a δ : ℝ} {N : ℕ} (hN : 0 < N) (hDc : 0 < Dc)
    (ha : 0 < a) (haD : a ≤ Dc)
    (hseg : ∀ s, 3 / 4 * Dc < s → s ≤ Dc → ∀ x ∈ segment ℝ a₀ (p + s • n),
      closedBall x (4 * (s / 5)) ⊆ V)
    (hlen : ∀ s, 3 / 4 * Dc < s → s ≤ Dc → ‖(p + s • n) - a₀‖ ≤ N * (s / 5))
    (hcone : ∀ s, 0 < s → s ≤ Dc → closedBall (p + s • n) (4 / 5 * s) ⊆ V)
    (hδ : 0 ≤ δ) (hδM : δ ≤ coneM K Dc)
    (h0 : ∫ y in closedBall a₀ (Dc / 5), D y ^ 2 ≤ δ) :
    |D (p + a • n)| ≤ ((a / 5) ^ 3 * radInt)⁻¹ * Real.sqrt ((a / 5) ^ 3 * unitVol *
      (coneM K Dc * (δ / coneM K Dc) ^ (chainExponent ^ N * (a / Dc) ^ depthExponent))) := by
  set M := coneM K Dc with hMdef
  have hM : 0 < M := coneM_pos hK hDc
  obtain ⟨hθ0, hθ1⟩ := chainExponent_mem
  set θN : ℝ := chainExponent ^ N with hθN
  have hθN0 : 0 ≤ θN := pow_nonneg hθ0.le _
  have hθN1 : θN ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
  set δ' : ℝ := δ ^ θN * M ^ (1 - θN) with hδ'
  have hδ'0 : 0 ≤ δ' := mul_nonneg (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hM.le _)
  have hδ'M : δ' ≤ M := by
    calc δ' ≤ M ^ θN * M ^ (1 - θN) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hδ hδM hθN0) (Real.rpow_nonneg hM.le _)
      _ = M := by rw [← Real.rpow_add hM]; simp
  have hδ'eq : δ' / M = (δ / M) ^ θN := by
    rw [hδ', Real.div_rpow hδ hM.le, Real.rpow_sub hM, Real.rpow_one]
    field_simp
  -- the start balls of the cone
  have hstart : ∀ s, 3 / 4 * Dc < s → s ≤ Dc →
      ∫ y in closedBall (p + s • n) (s / 5), D y ^ 2 ≤ δ' := by
    intro s hs1 hs2
    have hs : 0 < s := by linarith
    have hρ : 0 < s / 5 := by positivity
    have h0' : ∫ y in closedBall a₀ (s / 5), D y ^ 2 ≤ δ := by
      refine le_trans (setIntegral_mono_set ((hD.continuous.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall a₀ (Dc / 5))) (ae_of_all _ fun _ => sq_nonneg _)
        (ae_of_all _ (closedBall_subset_closedBall (by linarith)))) h0
    exact segment_chain (w := D) (F := segment ℝ a₀ (p + s • n)) hN hρ hM.le hδ
      (fun x hx => ⟨D, hD, fun y hy => hΔ y (hseg s hs1 hs2 x hx (ball_subset_closedBall hy)),
        ae_of_all _ fun _ => rfl⟩)
      (fun x hx => sq_integral_le_coneM hD.continuous hbd (by positivity) (by linarith)
        ((closedBall_subset_closedBall (by linarith)).trans (hseg s hs1 hs2 x hx)))
      subset_rfl (hlen s hs1 hs2) h0'
  have hdep := harmonic_depth_bound hD hM hδ'0 hδ'M ha haD hn
    (fun s hs hsD y hy => hΔ y (hcone s hs hsD (ball_subset_closedBall hy)))
    (fun s hs hsD => sq_integral_le_coneM hD.continuous hbd (by positivity)
      (by nlinarith) ((closedBall_subset_closedBall (by linarith)).trans (hcone s hs hsD)))
    hstart
  rw [hδ'eq, ← Real.rpow_mul (div_nonneg hδ hM.le)] at hdep
  -- the mean value inequality
  have ha5 : 0 < a / 5 := by positivity
  have hball : closedBall (p + a • n) (a / 5) ⊆ V :=
    (closedBall_subset_closedBall (by linarith)).trans (hcone a ha haD)
  have hmv := abs_le_of_harmonic hD hV hΔ ha5 hball
  have hcs := integral_abs_le_sqrt hD.continuous (p + a • n) (a / 5)
  rw [volume_real_closedBall _ ha5.le] at hcs
  have hc : 0 ≤ ((a / 5) ^ 3 * radInt)⁻¹ := by have := radInt_pos; positivity
  refine hmv.trans (mul_le_mul_of_nonneg_left (hcs.trans (Real.sqrt_le_sqrt ?_)) hc)
  have := unitVol_pos
  exact mul_le_mul_of_nonneg_left hdep (by positivity)

end MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D
