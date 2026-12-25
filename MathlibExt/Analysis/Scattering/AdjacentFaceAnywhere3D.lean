/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D

/-!
# Adjacent-face Calderón with patches anywhere on the two faces (AH106a Theorem B)

Rung B0: Theorem A (`AdjacentFaceKernelBound3D.adjacent_face_calderon_unique`) needs exact data
only on the product edge tests of its step A, which are supported off the edge, plus exact data on
some pair of open boundary patches (for the interior step S6). `EdgeTestData` names the first
input; `adjacent_face_calderon_unique_of_edgeData` is Theorem A with the half-disc data
hypothesis replaced by `EdgeTestData` at one edge point and data on arbitrary open patches.
The later rungs (face continuation of the current) produce `EdgeTestData` from data on tiny
patches anywhere on the two faces.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D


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

variable {L z ρ : ℝ}

/-- **Exact data on the step-A edge tests** at the edge point `(L/2, L/2, z)`, scale `ρ`, layer
cut-off `σ`: the input `χ(x₁)η₁(x₀)η₂(x₂)` lives on the face `x₁ = L/2`, the output
`χ(x₀)θ₁(x₁)θ₂(x₂)` on the face `x₀ = L/2`, all four profiles supported in the windows, which stay
off the edge. -/
def EdgeTestData (hL : 0 < L) {c C : ℝ} (hc : 0 < c) {γ₁ γ₂ : R3 → ℝ}
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
    (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) (z ρ σ : ℝ) : Prop :=
  ∀ θ₁ θ₂ η₁ η₂ : ℝ → ℝ, ∀ (hθ : IsPatchTest L z ρ θ₁ θ₂) (hη : IsPatchTest L z ρ η₁ η₂),
    weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
          (contDiff_one_of_top (contDiff_sepIn L σ hη)))
        (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
          (contDiff_one_of_top (contDiff_sepOut L σ hθ))) =
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
        (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
          (contDiff_one_of_top (contDiff_sepIn L σ hη)))
        (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
          (contDiff_one_of_top (contDiff_sepOut L σ hθ)))

/-- Half-disc data imply `EdgeTestData` (so `EdgeTestData` is weaker than the data hypothesis of
Theorem A). -/
theorem edgeTestData_of_localDtNClose (hL : 0 < L) (hρ : 0 < ρ) (hρz : 9 * ρ ≤ L / 2 - |z|)
    {σ c C r : ℝ} (hσ0 : 0 < σ) (hσL : σ < L / 2) (hc : 0 < c) (hr : 5 * ρ ≤ r)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) {V_D V_N : Set R3}
    (hD : ∀ x, IsBoxBdryPoint L x → x 1 = L / 2 → x 0 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_D)
    (hN : ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → x 1 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_N)
    (hdata : LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
      (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N 0) :
    EdgeTestData hL hc hγ₁ hγ₂ hb₁ hb₂ z ρ σ := by
  intro θ₁ θ₂ η₁ η₂ hθ hη
  have hd := hdata _ _ (contDiff_sepIn L σ hη) (contDiff_sepOut L σ hθ)
    (vanishesOffPatch_in_of hL hσL hσ0 hη hρz hρ hr hD)
    (vanishesOffPatch_out_of hL hσL hσ0 hθ hρz hρ hr hN)
  rw [zero_mul, zero_mul] at hd
  exact sub_eq_zero.1 (abs_nonpos_iff.1 hd)

/-- **Step A from `EdgeTestData`.** Same conclusion as `exists_edgeF_product_bound`. -/
theorem exists_edgeF_product_bound_of_edgeData (hL : 0 < L) (hρ : 0 < ρ)
    (hρz : 9 * ρ ≤ L / 2 - |z|)
    {σ m A c C : ℝ} (hσ0 : 0 < σ) (hσL : σ < L / 2) (hm : 0 < m) (hc : 0 < c)
    {γ₁ γ₂ s₁ s₂ : R3 → ℝ} {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
    (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
    (hs₁ : AffineLayer L σ m A γ₁ s₁ a₁ l₁) (hs₂ : AffineLayer L σ m A γ₂ s₂ a₂ l₂)
    (hdata : EdgeTestData hL hc hγ₁ hγ₂ hb₁ hb₂ z ρ σ) :
    ∃ K, ∀ θ₁ θ₂ η₁ η₂ : ℝ → ℝ, IsPatchTest L z ρ θ₁ θ₂ → IsPatchTest L z ρ η₁ η₂ →
      |∫ q, prodTest θ₁ θ₂ η₁ η₂ q * edgeF L a₁ a₂ l₁ l₂ q.1 q.2| ≤
        K * (((∫ t, |θ₁ t|) * ∫ t, |θ₂ t|) * ((∫ t, |η₁ t|) * ∫ t, |η₂ t|)) := by
  obtain ⟨K₁, hK₁⟩ := exists_pairing_edge_formula hL hρ hρz hσ0 hσL hm hc hγ₁ hb₁ hs₁
  obtain ⟨K₂, hK₂⟩ := exists_pairing_edge_formula hL hρ hρz hσ0 hσL hm hc hγ₂ hb₂ hs₂
  refine ⟨K₁ + K₂, fun θ₁ θ₂ η₁ η₂ hθ hη => ?_⟩
  have e1 := hK₁ θ₁ θ₂ η₁ η₂ hθ hη
  have e2 := hK₂ θ₁ θ₂ η₁ η₂ hθ hη
  have hd0 := hdata θ₁ θ₂ η₁ η₂ hθ hη
  have hσ₁ := (contDiff_refSqrt m A hm (le_of_layer hs₁) a₁ l₁).continuous
  have hσ₂ := (contDiff_refSqrt m A hm (le_of_layer hs₂) a₂ l₂).continuous
  rw [← edgeIntegral_sub_eq hL hρz hρ hσ₁ hσ₂ (fun x hx => refSqrt_eq hL hs₁ hσL.le hm hx)
    (fun x hx => refSqrt_eq hL hs₂ hσL.le hm hx) hθ hη]
  set N := ((∫ t, |θ₁ t|) * ∫ t, |θ₂ t|) * ((∫ t, |η₁ t|) * ∫ t, |η₂ t|)
  set P₁ := weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
    (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
      (contDiff_one_of_top (contDiff_sepIn L σ hη)))
    (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
      (contDiff_one_of_top (contDiff_sepOut L σ hθ)))
  set P₂ := weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
    (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
      (contDiff_one_of_top (contDiff_sepIn L σ hη)))
    (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
      (contDiff_one_of_top (contDiff_sepOut L σ hθ)))
  set E₁ := edgeIntegral L (refSqrt m A hm (le_of_layer hs₁) a₁ l₁) θ₁ θ₂ η₁ η₂
  set E₂ := edgeIntegral L (refSqrt m A hm (le_of_layer hs₂) a₂ l₂) θ₁ θ₂ η₁ η₂
  have hP : |P₁ - P₂| ≤ 0 := by rw [hd0, sub_self, abs_zero]
  have h1 : |P₁ - E₁| ≤ K₁ * N := e1
  have h2 : |P₂ - E₂| ≤ K₂ * N := e2
  calc |E₁ - E₂| = |(P₁ - P₂) - (P₁ - E₁) + (P₂ - E₂)| := by ring_nf
    _ ≤ |P₁ - P₂| + |P₁ - E₁| + |P₂ - E₂| := by
        have := abs_sub (P₁ - P₂) (P₁ - E₁)
        have := abs_add_le (P₁ - P₂ - (P₁ - E₁)) (P₂ - E₂)
        linarith
    _ ≤ 0 + K₁ * N + K₂ * N := by gcongr
    _ = (K₁ + K₂) * N := by ring


/-- **Theorem A'.** The conclusion of `adjacent_face_calderon_unique` from exact data on the
step-A edge tests at one edge point (any scale `ρ` admissible for that point, layer cut-off
`σ = (max R 0 + L/2)/2`) and exact data on some pair of open patches, each containing a boundary
point. No half-disc hypothesis. -/
theorem adjacent_face_calderon_unique_of_edgeData {L R c C Λ M β N α S_H z ρ : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc : 0 < c) (hcC : c ≤ C) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hN0 : 0 ≤ N) (hα : 0 < α) (hρ : 0 < ρ) (hρz : 9 * ρ ≤ L / 2 - |z|)
    {V_D V_N : Set R3} (hVD : IsOpen V_D) (hVN : IsOpen V_N)
    (hD : ∃ q ∈ V_D, IsBoxBdryPoint L q) (hN : ∃ p ∈ V_N, IsBoxBdryPoint L p)
    {γ₁ γ₂ : R3 → ℝ}
    (hc₁ : AffineAprioriClass L R c C Λ M β N α S_H γ₁)
    (hc₂ : AffineAprioriClass L R c C Λ M β N α S_H γ₂)
    (hedge : EdgeTestData hL hc hc₁.contDiff.continuous hc₂.contDiff.continuous hc₁.bnd hc₂.bnd
      z ρ ((max R 0 + L / 2) / 2))
    (hdata : LocalDtNClose hL hc (continuous_isoMat3 hc₁.contDiff.continuous)
      (isAnisoElliptic_isoMat3 hc₁.bnd) (continuous_isoMat3 hc₂.contDiff.continuous)
      (isAnisoElliptic_isoMat3 hc₂.bnd) V_D V_N 0) :
    ∀ x ∈ closedBox L, γ₁ x = γ₂ x := by
  have hR2 : R < L / 2 := by linarith
  set σ := (max R 0 + L / 2) / 2 with hσdef
  have hσR : R < σ := by have := le_max_left R 0; linarith
  have hσ0 : 0 < σ := by have := le_max_right R 0; linarith
  have hσL : σ < L / 2 := by have := max_lt hR2 (half_pos hL); linarith
  obtain ⟨a₁, l₁, h₁⟩ := hc₁.toAffineLayerClass.exists_affineLayer hL hc hσR hσL
  obtain ⟨a₂, l₂, h₂⟩ := hc₂.toAffineLayerClass.exists_affineLayer hL hc hσR hσL
  have hm : 0 < √c := Real.sqrt_pos.2 hc
  have hA : 0 < slopeConst L C := by
    unfold slopeConst
    exact mul_pos (Real.sqrt_pos.2 (hc.trans_le hcC)) (by positivity)
  obtain ⟨K, hK⟩ := exists_edgeF_product_bound_of_edgeData hL hρ hρz hσ0 hσL hm hc
    hc₁.contDiff.continuous hc₂.contDiff.continuous hc₁.bnd hc₂.bnd h₁ h₂ hedge
  have hz0 := abs_nonneg z
  obtain ⟨ha, hl⟩ := layers_eq_of_edge_bound hL hm hσL.le h₁ h₂ hρ (by linarith)
    (edge_kernel_bound hρ hK)
  exact eq_of_layers_eq hL hRL hc hcC hΛ hM hβ hβ1 hN0 hα hm hA hσ0 hσL hVD hVN hD hN hc₁ hc₂
    h₁ h₂ ha hl hdata

end MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D
