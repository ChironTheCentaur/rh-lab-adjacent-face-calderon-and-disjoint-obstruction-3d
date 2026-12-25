/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AdjacentFaceEdgeGap3D
public import MathlibExt.Analysis.Scattering.AdjacentFaceLogStability3D
public import MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D

/-!
# Adjacent-face Calderón with separate patches: log-log stability (SS5)

Rung SS5 of the separate-patch stability plan (`ah106a-adjface/sep-stab/LEAN_PLAN.md`).

* `EdgeGapDecay`: the conclusion of rung SS4 as a closed statement. For the separate-patch
  geometry of Theorem B there are a layer level `σ`, an edge point, a scale `ρ` and constants
  (all before the conductivities) such that `ε`-close data on the patches make the scale-`t` edge
  gaps at most `C t^{-P} ε^{κ t^μ}`.
* `abs_gap_le_of_scale`, `eventually_loglog`: the choice `τ = (log 1/ε)^{-1/(2μ)}/3`.
* **`loglog_stability_of_edgeGapDecay`**: from `EdgeGapDecay`, Theorem B's hypotheses and
  `LocalDtNClose … V_D V_N ε`, `|γ₁ - γ₂| ≤ K (log log 1/ε)^{-(2/5)·2α/(2α+3)}` on the closed box.
  Route: SS2 (`exists_layersClose_of_edgeGap`) at scales `[τ, 3τ]` gives layers
  `K₁ (log 1/ε)^{-1/(2μ)}`-close; rung 7 (`full_data_of_patches`) at that level gives full data
  within `K (log 1/ε)^{-τ_F/(2μ)}`; rung 8 (`affine_layer_log_stability_3D`) closes, losing one log.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SeparatePatchLogLogStability3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff RealInnerProductSpace
open _root_.InnerProductSpace Laplacian
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceShellDtN3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceFrontStart3D
open MathlibExt.Analysis.Scattering.SlabFaceAssembly3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceWeylBall3D hiding contDiff_one_of_top
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.SlabFacePairing3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
open MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D
open MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D
open MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D
open MathlibExt.Analysis.PDE.WeylLemmaBall
open MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D hiding b3
open MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D
open MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D
open MathlibExt.Analysis.Scattering.AffineLayerFullData3D
open MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D
open MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D
open MathlibExt.Analysis.Scattering.AffineLayerLogStability3D
open MathlibExt.Analysis.Scattering.EdgePoissonIntegral3D
open MathlibExt.Analysis.Scattering.EdgeDipoleImages3D hiding R3
open MathlibExt.Analysis.Scattering.EdgeDtNKernel3D
open MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D
open MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D
open MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D
open MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D
open MathlibExt.Analysis.Scattering.CoreEnergyDuality3D
open MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D
open MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D
open MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D
open MathlibExt.Analysis.Scattering.AdjacentFaceCurrent3D
open MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D
open MathlibExt.Analysis.Scattering.AdjacentFaceCurrentContinuation3D
open MathlibExt.Analysis.Scattering.AdjacentFaceSwap3D
open MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D (swap01_apply swap01_swap01)

open MathlibExt.Analysis.Scattering.AdjacentFaceStability3D
open MathlibExt.Analysis.Scattering.AdjacentFaceEdgeGap3D
open MathlibExt.Analysis.Scattering.AdjacentFaceFullDataBridge3D
open MathlibExt.Analysis.Scattering.AdjacentFaceLogStability3D
open MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D

/-! ## Small facts -/

theorem edgeGapLe_mono {L c C : ℝ} {γ₁ γ₂ : R3 → ℝ} {hL : 0 < L} {hc : 0 < c}
    {hγ₁ : Continuous γ₁} {hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C} {hγ₂ : Continuous γ₂}
    {hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C} {z ρ σ t : ℝ} {p : (ℝ × ℝ) × (ℝ × ℝ)} {G G' : ℝ}
    (h : EdgeGapLe hL hc hγ₁ hb₁ hγ₂ hb₂ z ρ σ t p G) (hG : G ≤ G') :
    EdgeGapLe hL hc hγ₁ hb₁ hγ₂ hb₂ z ρ σ t p G' :=
  fun hθ hη => (h hθ hη).trans hG

theorem tendsto_log_one_div : Filter.Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop := by
  exact (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).congr fun ε => by
    simp only [Function.comp_apply, one_div]

/-- `ℓ^a e^{-b √ℓ} → 0`. -/
theorem tendsto_rpow_mul_exp_neg_sqrt (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Filter.Tendsto (fun ℓ : ℝ => ℓ ^ a * Real.exp (-b * ℓ ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * a) b hb).comp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with ℓ hℓ
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul hℓ]
  congr 2
  ring

/-- **The gap at a scale in `[τ, 3τ]`.** With `τ = ℓ^{-1/(2μ)}/3`, `ε = e^{-ℓ}`, `ε ≤ 1` and
`τ ≤ t`: `C t^{-P} ε^{κ t^μ} ≤ C 3^P ℓ^{P/(2μ)} e^{-κ 3^{-μ} √ℓ}`. -/
theorem abs_gap_le_of_scale {ℓ ε t Cg P κ μ : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hεℓ : ε = Real.exp (-ℓ)) (hCg : 0 ≤ Cg) (hP : 0 ≤ P) (hκ : 0 < κ) (hμ : 0 < μ)
    (ht : ℓ ^ (-(1 / (2 * μ))) / 3 ≤ t) :
    Cg * t ^ (-P) * ε ^ (κ * t ^ μ) ≤
      Cg * 3 ^ P * (ℓ ^ (P * (1 / (2 * μ))) * Real.exp (-(κ * 3 ^ (-μ)) * ℓ ^ (1 / 2 : ℝ))) := by
  set ν := 1 / (2 * μ) with hν
  set τ := ℓ ^ (-ν) / 3 with hτ
  have hτ0 : 0 < τ := by positivity
  have h1 : t ^ (-P) ≤ τ ^ (-P) := Real.rpow_le_rpow_of_nonpos hτ0 ht (by linarith)
  have h2 : ε ^ (κ * t ^ μ) ≤ ε ^ (κ * τ ^ μ) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hτ0.le ht hμ.le) hκ.le)
  have e1 : τ ^ (-P) = 3 ^ P * ℓ ^ (P * ν) := by
    rw [hτ, Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hℓ.le, Real.rpow_neg
      (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul]
    rw [show -ν * -P = P * ν by ring, mul_comm]
  have e2 : ε ^ (κ * τ ^ μ) = Real.exp (-(κ * 3 ^ (-μ)) * ℓ ^ (1 / 2 : ℝ)) := by
    have hτμ : τ ^ μ = 3 ^ (-μ) * ℓ ^ (-(1 / 2 : ℝ)) := by
      rw [hτ, Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hℓ.le,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_eq_mul_inv, mul_comm]
      congr 2
      rw [hν]; field_simp
    have hℓℓ : ℓ * ℓ ^ (-(1 / 2 : ℝ)) = ℓ ^ (1 / 2 : ℝ) := by
      have h := Real.rpow_add hℓ 1 (-(1 / 2 : ℝ))
      rw [Real.rpow_one] at h
      rw [← h]; norm_num
    rw [hεℓ, ← Real.exp_mul, hτμ]
    congr 1
    rw [← hℓℓ]; ring
  have hτP : 0 ≤ τ ^ (-P) := Real.rpow_nonneg hτ0.le _
  calc Cg * t ^ (-P) * ε ^ (κ * t ^ μ) ≤ Cg * τ ^ (-P) * ε ^ (κ * τ ^ μ) := by
        gcongr
    _ = _ := by rw [e1, e2]; ring

/-! ## The SS4 interface -/

/-- **The conclusion of rung SS4, as a closed statement.** For every box, class bounds `c ≤ C`,
core radius `2R < L`, and patches as in Theorem B (open, `V_D` meeting `∂Q` only inside the open
face `{x₁ = L/2}`, `V_N` only inside the open face `{x₀ = L/2}`, each containing a boundary
point), there are a layer level `R < σ < L/2`, an edge point `z`, a scale `ρ` and constants
`t₀, C_g, P, κ, μ`, all chosen before the conductivities, such that for any two conductivities
with affine layers at level `σ` and data `ε`-close on `V_D × V_N` (`0 < ε ≤ 1`), the scale-`t`
edge gaps (`t ≤ t₀`) are at most `C_g t^{-P} ε^{κ t^μ}`. -/
def EdgeGapDecay : Prop :=
  ∀ {L R c C : ℝ} (hL : 0 < L), 2 * R < L → ∀ (hc : 0 < c), c ≤ C →
  ∀ {V_D V_N : Set R3}, IsOpen V_D → IsOpen V_N →
    (∀ x ∈ V_D, IsBoxBdryPoint L x → x 1 = L / 2 ∧ |x 0| < L / 2 ∧ |x 2| < L / 2) →
    (∀ x ∈ V_N, IsBoxBdryPoint L x → x 0 = L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) →
    (∃ q ∈ V_D, IsBoxBdryPoint L q) → (∃ p ∈ V_N, IsBoxBdryPoint L p) →
    ∃ σ z ρ t₀ Cg P κ μ : ℝ, R < σ ∧ 0 < σ ∧ σ < L / 2 ∧ |z| < L / 2 ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      9 * ρ ≤ L / 2 - |z| ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ 0 ≤ Cg ∧ 0 ≤ P ∧ 0 < κ ∧ 0 < μ ∧
      ∀ {γ₁ γ₂ s₁ s₂ : R3 → ℝ} {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
        (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
        (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C),
        AffineLayer L σ (√c) (slopeConst L C) γ₁ s₁ a₁ l₁ →
        AffineLayer L σ (√c) (slopeConst L C) γ₂ s₂ a₂ l₂ → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
          (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N ε →
        ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ p ∈ closedBall (baseCentre ρ) (ρ / 8),
          EdgeGapLe hL hc hγ₁ hb₁ hγ₂ hb₂ z ρ σ t p (Cg * t ^ (-P) * ε ^ (κ * t ^ μ))

/-! ## The headline from the SS4 interface -/

/-- **Log-log stability from decaying edge gaps.** Theorem B's hypotheses (`√γ` affine with
unknown coefficients outside a ball of radius `R`, patches anywhere inside the two open adjacent
faces) and `EdgeGapDecay` give `K, ε₀ > 0` (before the conductivities) such that data `ε`-close on
the patches, `0 < ε < ε₀`, force `|γ₁ - γ₂| ≤ K (log log 1/ε)^{-(2/5)·2α/(2α+3)}` on the closed
box. -/
theorem loglog_stability_of_edgeGapDecay (hSS4 : EdgeGapDecay) {L R c C Λ M β N α S_H : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c) (hcC : c ≤ C) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hN0 : 0 ≤ N) (hα : 0 < α)
    {V_D V_N : Set R3} (hVD : IsOpen V_D) (hVN : IsOpen V_N)
    (hDface : ∀ x ∈ V_D, IsBoxBdryPoint L x → x 1 = L / 2 ∧ |x 0| < L / 2 ∧ |x 2| < L / 2)
    (hNface : ∀ x ∈ V_N, IsBoxBdryPoint L x → x 0 = L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2)
    (hD : ∃ q ∈ V_D, IsBoxBdryPoint L q) (hN : ∃ p ∈ V_N, IsBoxBdryPoint L p) :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ∀ (γ₁ γ₂ : R3 → ℝ)
      (h₁ : AffineAprioriClass L R c C Λ M β N α S_H γ₁)
      (h₂ : AffineAprioriClass L R c C Λ M β N α S_H γ₂) (ε : ℝ), 0 < ε → ε < ε₀ →
      LocalDtNClose hL hc (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N ε →
      ∀ x ∈ closedBox L,
        |γ₁ x - γ₂ x| ≤
          K * Real.log (Real.log (1 / ε)) ^ (-(2 / 5 * (2 * α / (2 * α + 3)))) := by
  obtain ⟨σ, z, ρ, t₀, Cg, P, κ, μ, hσR, hσ0, hσL, hz, hρ, hρ1, hρz, ht₀, ht₀1, hCg, hP, hκ,
    hμ, HG⟩ := hSS4 hL hRL hc hcC hVD hVN hDface hNface hD hN
  have hm : 0 < √c := Real.sqrt_pos.2 hc
  have hmA := sqrt_le_slopeConst hL hcC
  have hA : 0 < slopeConst L C := hm.trans_le hmA
  -- SS2, rung 7 and rung 8: constants before the conductivities
  obtain ⟨K₁, hK₁, H₁⟩ := exists_layersClose_of_edgeGap hL hz hρ hρ1 hρz hσ0 hσL hm hc hmA hcC
  obtain ⟨KF, τF, hKF, hτF, HF⟩ := full_data_of_patches (σ := σ) (m := √c)
    (A := slopeConst L C) hL hc hcC hm hA hσ0 hσL hVD hVN hD hN
  obtain ⟨q, -, hq⟩ := hD
  obtain ⟨K₈, ε₈, hK₈, hε₈, -, H₈⟩ := affine_layer_log_stability_3D (S_H := S_H) hL hRL hc hcC
    hΛ hM hβ hβ1 hN0 hα isOpen_univ isOpen_univ (mem_univ q) (mem_univ q) hq
  set ν := 1 / (2 * μ) with hν_def
  have hν : 0 < ν := by positivity
  set k := ν * τF with hk_def
  have hk : 0 < k := mul_pos hν hτF
  have hk2 : 0 < k / 2 := half_pos hk
  set e := 2 / 5 * (2 * α / (2 * α + 3)) with he_def
  have he : 0 ≤ e := by positivity
  set b := κ * (3 : ℝ) ^ (-μ) with hb_def
  have hb : 0 < b := mul_pos hκ (Real.rpow_pos_of_pos (by norm_num) _)
  set D := 2 * K₁ / 3 with hD_def
  have hD0 : 0 < D := by positivity
  set B := (KF + 1) * D ^ τF with hB_def
  -- the conditions on `ℓ = log (1/ε)`
  have evℓ : ∀ᶠ ℓ : ℝ in atTop, 1 < ℓ ∧ ℓ ^ (-ν) ≤ t₀ ∧
      Cg * 3 ^ P * (ℓ ^ (P * ν) * Real.exp (-b * ℓ ^ (1 / 2 : ℝ))) ≤ 1 ∧
      ℓ ^ ν * Real.exp (-1 * ℓ) ≤ 2 / 3 ∧ D * ℓ ^ (-ν) ≤ 1 ∧ B * ℓ ^ (-(k / 2)) ≤ 1 ∧
      ℓ ^ (-(k / 2)) < ε₈ := by
    have c2 := (tendsto_rpow_neg_atTop hν).eventually (eventually_le_nhds ht₀)
    have c3 : ∀ᶠ ℓ : ℝ in atTop,
        Cg * 3 ^ P * (ℓ ^ (P * ν) * Real.exp (-b * ℓ ^ (1 / 2 : ℝ))) ≤ 1 := by
      have h := (tendsto_rpow_mul_exp_neg_sqrt (P * ν) hb).const_mul (Cg * 3 ^ P)
      rw [mul_zero] at h
      exact h.eventually (eventually_le_nhds one_pos)
    have c4 : ∀ᶠ ℓ : ℝ in atTop, ℓ ^ ν * Real.exp (-1 * ℓ) ≤ 2 / 3 :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ν 1 one_pos).eventually
        (eventually_le_nhds (by norm_num))
    have c5 : ∀ᶠ ℓ : ℝ in atTop, D * ℓ ^ (-ν) ≤ 1 := by
      have h := (tendsto_rpow_neg_atTop hν).const_mul D
      rw [mul_zero] at h
      exact h.eventually (eventually_le_nhds one_pos)
    have c6 : ∀ᶠ ℓ : ℝ in atTop, B * ℓ ^ (-(k / 2)) ≤ 1 := by
      have h := (tendsto_rpow_neg_atTop hk2).const_mul B
      rw [mul_zero] at h
      exact h.eventually (eventually_le_nhds one_pos)
    have c7 := (tendsto_rpow_neg_atTop hk2).eventually (eventually_lt_nhds hε₈)
    filter_upwards [eventually_gt_atTop 1, c2, c3, c4, c5, c6, c7] with ℓ h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (tendsto_log_one_div.eventually evℓ)
  refine ⟨K₈ * (k / 2) ^ (-e), ε₀, by positivity, hε₀,
    fun γ₁ γ₂ h₁ h₂ ε hε hεε₀ hdata x hx => ?_⟩
  obtain ⟨hℓ1, hℓt₀, hℓG, hℓε, hℓη, hℓB, hℓ8⟩ := hsub ⟨hε, hεε₀⟩
  set ℓ := Real.log (1 / ε) with hℓ_def
  have hℓ0 : 0 < ℓ := by linarith
  have hexp : Real.exp ℓ = 1 / ε := Real.exp_log (by positivity)
  have hεℓ : ε = Real.exp (-ℓ) := by
    rw [Real.exp_neg, hexp, one_div, inv_inv]
  have hε1 : ε ≤ 1 := by
    rw [hεℓ]; exact Real.exp_le_one_iff.2 (by linarith)
  -- the scale `τ` and the edge gaps on `[τ, 3τ]`
  set τ := ℓ ^ (-ν) / 3 with hτ_def
  have hτ0 : 0 < τ := by positivity
  have hτ3 : 3 * τ ≤ 1 := by rw [hτ_def]; linarith
  obtain ⟨a₁, l₁, A₁⟩ := h₁.toAffineLayerClass.exists_affineLayer hL hc hσR hσL
  obtain ⟨a₂, l₂, A₂⟩ := h₂.toAffineLayerClass.exists_affineLayer hL hc hσR hσL
  have hgap : ∀ t, τ ≤ t → t ≤ 3 * τ → ∀ p ∈ closedBall (baseCentre ρ) (ρ / 8),
      EdgeGapLe hL hc h₁.contDiff.continuous h₁.bnd h₂.contDiff.continuous h₂.bnd z ρ σ t p 1 := by
    intro t ht1 ht3 p hp
    refine edgeGapLe_mono (HG h₁.contDiff.continuous h₂.contDiff.continuous h₁.bnd h₂.bnd A₁ A₂
      ε hε hε1 hdata t (hτ0.trans_le ht1) (ht3.trans (by rw [hτ_def]; linarith)) p hp) ?_
    exact (abs_gap_le_of_scale hℓ0 hε hε1 hεℓ hCg hP hκ hμ ht1).trans hℓG
  -- SS2: the layers are `η`-close, `η = D ℓ^{-ν}`
  have hcl := H₁ h₁.contDiff.continuous h₂.contDiff.continuous h₁.bnd h₂.bnd A₁ A₂ hτ0 hτ3
    zero_le_one hgap
  set η := K₁ * (1 + 1) * τ with hη_def
  have hηD : η = D * ℓ ^ (-ν) := by rw [hη_def, hτ_def, hD_def]; ring
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by rw [hηD]; exact hℓη
  have hεη : ε ≤ η := by
    have hℓν : ℓ ^ ν * ℓ ^ (-ν) = 1 := by
      rw [← Real.rpow_add hℓ0, add_neg_cancel, Real.rpow_zero]
    have h' : ε * ℓ ^ ν ≤ 2 / 3 := by rw [hεℓ, mul_comm, show -ℓ = -1 * ℓ by ring]; exact hℓε
    have hlν : 0 < ℓ ^ (-ν) := Real.rpow_pos_of_pos hℓ0 _
    rw [hηD]
    calc ε = ε * ℓ ^ ν * ℓ ^ (-ν) := by rw [mul_assoc, hℓν, mul_one]
      _ ≤ 2 / 3 * ℓ ^ (-ν) := mul_le_mul_of_nonneg_right h' hlν.le
      _ ≤ D * ℓ ^ (-ν) := by
        refine mul_le_mul_of_nonneg_right ?_ hlν.le
        rw [hD_def]; linarith
  -- rung 7: full data within `ε'' = (KF + 1) η^τF`
  have hfull := HF γ₁ γ₂ _ _ h₁.contDiff.continuous h₂.contDiff.continuous h₁.bnd h₂.bnd a₁ a₂ l₁
    l₂ A₁ A₂ η hη0 hη1 hcl (localDtNClose_mono hL hc hdata hεη)
  have hητ : 0 ≤ η ^ τF := Real.rpow_nonneg hη0.le _
  have hε'0 : 0 < (KF + 1) * η ^ τF := by
    have : 0 < η ^ τF := Real.rpow_pos_of_pos hη0 _
    positivity
  have hloc : LocalDtNClose hL hc (continuous_isoMat3 h₁.contDiff.continuous)
      (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
      (isAnisoElliptic_isoMat3 h₂.bnd) univ univ ((KF + 1) * η ^ τF) :=
    localDtNClose_univ_of_full hL hc _ _ h₁.bnd h₂.bnd fun g h hg hh =>
      (hfull g h hg hh).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hητ) (by positivity))
  -- `ε'' ≤ ℓ^{-k/2}`
  have hε'eq : (KF + 1) * η ^ τF = B * ℓ ^ (-(k / 2)) * ℓ ^ (-(k / 2)) := by
    rw [mul_assoc B, ← Real.rpow_add hℓ0, show -(k / 2) + -(k / 2) = -ν * τF by rw [hk_def]; ring,
      hηD, Real.mul_rpow hD0.le (Real.rpow_nonneg hℓ0.le _), ← Real.rpow_mul hℓ0.le, hB_def]
    ring
  have hε'le : (KF + 1) * η ^ τF ≤ ℓ ^ (-(k / 2)) := by
    rw [hε'eq]
    calc B * ℓ ^ (-(k / 2)) * ℓ ^ (-(k / 2)) ≤ 1 * ℓ ^ (-(k / 2)) :=
          mul_le_mul_of_nonneg_right hℓB (Real.rpow_nonneg hℓ0.le _)
      _ = ℓ ^ (-(k / 2)) := one_mul _
  -- rung 8 on the whole boundary
  have h8 := H₈ γ₁ γ₂ h₁ h₂ _ hε'0 (hε'le.trans_lt hℓ8) hloc x hx
  -- the logarithms
  have hlogℓ : 0 < Real.log ℓ := Real.log_pos hℓ1
  have hlogpos : 0 < k / 2 * Real.log ℓ := mul_pos hk2 hlogℓ
  have hlog : k / 2 * Real.log ℓ ≤ Real.log (1 / ((KF + 1) * η ^ τF)) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hε'0 hε'le
    rw [Real.log_rpow hℓ0] at this
    linarith
  calc |γ₁ x - γ₂ x| ≤ K₈ * Real.log (1 / ((KF + 1) * η ^ τF)) ^ (-e) := h8
    _ ≤ K₈ * (k / 2 * Real.log ℓ) ^ (-e) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hlogpos hlog (by linarith))
          hK₈.le
    _ = K₈ * (k / 2) ^ (-e) * Real.log ℓ ^ (-e) := by
        rw [Real.mul_rpow hk2.le hlogℓ.le]
        ring

end MathlibExt.Analysis.Scattering.SeparatePatchLogLogStability3D
