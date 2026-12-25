/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AdjacentFaceStability3D
public import MathlibExt.Analysis.Scattering.AdjacentFaceFullDataBridge3D

/-!
# Adjacent-face Calderón: logarithmic stability across an unknown affine layer (PS3)

`adjacent_face_calderon_log_stability`: inputs on a half-disc of the face `x₁ = L/2`, outputs on a
half-disc of the adjacent face `x₀ = L/2`, both at the edge point `(L/2, L/2, z)` (the two patches
may be disjoint); `√γ` affine with unknown coefficients on `{R < ‖x‖} ∩ Q_L`, arbitrary core. Data
that agree up to `ε` on these patches give, on the closed box,

  `|γ₁ x - γ₂ x| ≤ K (log (1/ε))^{-(2/5)·2α/(2α+3)}`,

with `K`, `ε₀` depending only on the class and the geometry: the exponent of the overlapping-patch
rung 8 (`affine_layer_log_stability_3D`). Proof: `exists_layersClose_of_adjacent_data` (PS1, the
two affine layers are `K₁ ε^{1/24}`-close) fed into `log_stability_of_layersClose` (PS2, rung 7 on
two small balls, then rung 8 with the whole boundary).

`adjacent_face_calderon_log_stability_nonvacuous`: every hypothesis is met, for every `ε ≥ 0`, by a
non-constant conductivity of the class with disjoint patches.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.AdjacentFaceLogStability3D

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
open MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D hiding abs_pairing_le
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D hiding b3
open MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D
open MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D
open MathlibExt.Analysis.Scattering.AffineLayerFullData3D
open scoped FourierTransform
open MathlibExt.Analysis.Scattering.AffineLayerLogStability3D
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

open MathlibExt.Analysis.Scattering.AdjacentFaceStability3D
open MathlibExt.Analysis.Scattering.AdjacentFaceFullDataBridge3D

theorem sqrt_le_slopeConst {L c C : ℝ} (hL : 0 < L) (hcC : c ≤ C) : √c ≤ slopeConst L C := by
  unfold slopeConst
  have h1 : 1 ≤ 1 + 1 / L := le_add_of_nonneg_right (by positivity)
  calc √c ≤ √C := Real.sqrt_le_sqrt hcC
    _ = √C * 1 := (mul_one _).symm
    _ ≤ √C * (1 + 1 / L) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)

/-- **Adjacent-face Calderón stability with an affine layer.** Let `γ₁, γ₂` be conductivities of
the a-priori class on the box `Q_L = [-L/2, L/2]³` (`C²`, `c ≤ γ ≤ C`, Hölder gradient, `√γ` affine
on `{R < ‖x‖} ∩ Q_L` with unknown, possibly different coefficients, Liouville potential with an
`H^α` bound on the core ball; the core `‖x‖ ≤ R` is otherwise arbitrary). Fix an edge point
`(L/2, L/2, z)`, `|z| < L/2`, and `r > 0`. Let the open set `V_D` contain the radius-`r` half-disc
of the face `x₁ = L/2` at that edge point and `V_N` the radius-`r` half-disc of the face `x₀ = L/2`
(they may be disjoint). There are `K, ε₀ > 0`, depending only on these constants, such that if the
DtN pairings of `γ₁, γ₂` agree up to `ε ∈ (0, ε₀)` for smooth inputs living on `V_D` and smooth
outputs living on `V_N` (`LocalDtNClose … V_D V_N ε`), then
`|γ₁ x - γ₂ x| ≤ K (log (1/ε))^{-(2/5)·2α/(2α+3)}` on the closed box. -/
theorem adjacent_face_calderon_log_stability {L R c C Λ M β N α S_H z r : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc : 0 < c) (hcC : c ≤ C) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hN0 : 0 ≤ N) (hα : 0 < α) (hz : |z| < L / 2) (hr : 0 < r)
    {V_D V_N : Set R3} (hVD : IsOpen V_D) (hVN : IsOpen V_N)
    (hD : ∀ x, IsBoxBdryPoint L x → x 1 = L / 2 → x 0 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_D)
    (hN : ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → x 1 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_N) :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ∀ (γ₁ γ₂ : R3 → ℝ)
      (h₁ : AffineAprioriClass L R c C Λ M β N α S_H γ₁)
      (h₂ : AffineAprioriClass L R c C Λ M β N α S_H γ₂) (ε : ℝ), 0 < ε → ε < ε₀ →
      LocalDtNClose hL hc (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N ε →
      ∀ x ∈ closedBox L,
        |γ₁ x - γ₂ x| ≤ K * Real.log (1 / ε) ^ (-(2 / 5 * (2 * α / (2 * α + 3)))) := by
  have hR2 : R < L / 2 := by linarith
  set σ := (max R 0 + L / 2) / 2 with hσdef
  have hσR : R < σ := by have := le_max_left R 0; linarith
  have hσ0 : 0 < σ := by have := le_max_right R 0; linarith
  have hσL : σ < L / 2 := by have := max_lt hR2 (half_pos hL); linarith
  have hm : 0 < √c := Real.sqrt_pos.2 hc
  -- PS1: the layers are Hölder-close, constant before the conductivities
  obtain ⟨K₁, hK₁, H₁⟩ := exists_layersClose_of_adjacent_data hL hz hr hσ0 hσL hm hc
    (sqrt_le_slopeConst hL hcC) hcC hD hN
  -- a boundary point in each patch
  set ρ := min (r / 5) ((L / 2 - |z|) / 9) with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) (by linarith)
  have hρz : 9 * ρ ≤ L / 2 - |z| := by
    have := min_le_right (r / 5) ((L / 2 - |z|) / 9); linarith
  have hr5 : 5 * ρ ≤ r := by have := min_le_left (r / 5) ((L / 2 - |z|) / 9); linarith
  have hz0 := abs_nonneg z
  have hb1 : |L / 2 - ρ| ≤ L / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hb2 : |L / 2| = L / 2 := abs_of_pos (half_pos hL)
  have hnear : ∀ x : R3, |x 0 - L / 2| < 2 * ρ → |x 1 - L / 2| < 2 * ρ → x 2 = z →
      (x 0 = L / 2 ∨ x 1 = L / 2) → ‖x - edgePt L z‖ < r := fun x h0 h1 h2 h3 =>
    (norm_sub_edgePt_lt hρ h0 h1 (by rw [h2, sub_self, abs_zero]; linarith) h3).trans_le hr5
  have hρ' : |L / 2 - ρ - L / 2| < 2 * ρ := by
    rw [show L / 2 - ρ - L / 2 = -ρ by ring, abs_neg, abs_of_pos hρ]; linarith
  have h0' : |L / 2 - L / 2| < 2 * ρ := by rw [sub_self, abs_zero]; linarith
  set pD := facePt (L / 2) (L / 2 - ρ, z)
  set pN := xN L (L / 2 - ρ, z)
  have hpD : IsBoxBdryPoint L pD :=
    isBoxBdryPoint_of (by simpa [pD] using hb1) (by simpa [pD] using hb2.le)
      (by simpa [pD] using hz.le) 1 (by simpa [pD] using hb2)
  have hpN : IsBoxBdryPoint L pN :=
    isBoxBdryPoint_of (by simpa [pN] using hb2.le) (by simpa [pN] using hb1)
      (by simpa [pN] using hz.le) 0 (by simpa [pN] using hb2)
  have hpDV : pD ∈ V_D := hD pD hpD (by simp [pD]) (by simp only [pD, facePt_zero]; linarith)
    (hnear pD (by simpa [pD] using hρ') (by simpa [pD] using h0') (by simp [pD])
      (Or.inr (by simp [pD])))
  have hpNV : pN ∈ V_N := hN pN hpN (by simp [pN]) (by simp only [pN, xN_one]; linarith)
    (hnear pN (by simpa [pN] using h0') (by simpa [pN] using hρ') (by simp [pN])
      (Or.inl (by simp [pN])))
  -- PS2: close layers + local data ⇒ log stability
  obtain ⟨K, ε₀, hK, hε₀, H₂⟩ := log_stability_of_layersClose (S_H := S_H) (κ := 1 / 24)
    (K₁ := K₁) hL hRL hc hcC hΛ hM hβ hβ1 hN0 hα hσR hσ0 hσL (by norm_num) (by linarith) hVD hVN
    ⟨pD, hpDV, hpD⟩ ⟨pN, hpNV, hpN⟩
  refine ⟨K, min ε₀ 1, hK, lt_min hε₀ one_pos, fun γ₁ γ₂ h₁ h₂ ε hε hεlt hdata => ?_⟩
  exact H₂ γ₁ γ₂ h₁ h₂ ε hε (hεlt.trans_le (min_le_left _ _))
    (fun a₁ a₂ l₁ l₂ hs₁ hs₂ => H₁ h₁.contDiff.continuous h₂.contDiff.continuous h₁.bnd h₂.bnd
      hs₁ hs₂ hε (hεlt.le.trans (min_le_right _ _)) hdata) hdata

/-- **Non-vacuity.** Every hypothesis of `adjacent_face_calderon_log_stability` is met, with
disjoint patches and for every noise level `ε ≥ 0`, by a conductivity of the class that is not
constant: `√γ = 4L + x₀` on the closed box, `γ₁ = γ₂ = γ`, `V_D = {x₀ < x₁}`, `V_N = {x₁ < x₀}`,
any edge point `z` and any radius `r`. -/
theorem adjacent_face_calderon_log_stability_nonvacuous {L R : ℝ} (hL : 0 < L) (hRL : 2 * R < L) :
    ∃ γ : R3 → ℝ, AffineAprioriClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 0 1 0 γ ∧
      (∃ x ∈ closedBox L, ∃ y ∈ closedBox L, γ x ≠ γ y) ∧
      IsOpen {x : R3 | x 0 < x 1} ∧ IsOpen {x : R3 | x 1 < x 0} ∧
      Disjoint {x : R3 | x 0 < x 1} {x : R3 | x 1 < x 0} ∧
      (∀ z r : ℝ, ∀ x, IsBoxBdryPoint L x → x 1 = L / 2 → x 0 < L / 2 →
        ‖x - edgePt L z‖ < r → x ∈ {x : R3 | x 0 < x 1}) ∧
      (∀ z r : ℝ, ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → x 1 < L / 2 →
        ‖x - edgePt L z‖ < r → x ∈ {x : R3 | x 1 < x 0}) ∧
      ∀ (hc : AffineAprioriClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 0 1 0 γ) (ε : ℝ), 0 ≤ ε →
        LocalDtNClose hL (pow_pos hL 2) (continuous_isoMat3 hc.contDiff.continuous)
          (isAnisoElliptic_isoMat3 hc.bnd) (continuous_isoMat3 hc.contDiff.continuous)
          (isAnisoElliptic_isoMat3 hc.bnd) {x : R3 | x 0 < x 1} {x : R3 | x 1 < x 0} ε := by
  obtain ⟨γ, hγ, hne, ho1, ho2, hdis, hD, hN, -⟩ := adjacent_face_calderon_unique_nonvacuous hL hRL
  refine ⟨γ, hγ, hne, ho1, ho2, hdis, hD, hN, fun hc ε hε g h _ _ _ _ => ?_⟩
  rw [sub_self, abs_zero]
  exact mul_nonneg (mul_nonneg hε (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end MathlibExt.Analysis.Scattering.AdjacentFaceLogStability3D
