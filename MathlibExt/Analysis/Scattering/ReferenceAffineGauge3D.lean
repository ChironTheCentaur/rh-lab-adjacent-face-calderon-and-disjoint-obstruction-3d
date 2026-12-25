/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D

/-!
# The gauge of the reference conductivity (AH106a adjacent faces, piece P5)

Let `σ` be affine on the whole closed box, `σ = a + l · x`, and positive. For inputs `g` and outputs
`h` on two **disjoint** boundary patches, the data of the conductivity `σ²` are the data of the
Laplacian with input `σ g` and output `σ h`:

  `⟨Λ_{σ²} g, h⟩ = ⟨Λ_1 (σ g), σ h⟩`.

This is piece P5 of the adjacent-face plan: it turns the reference part `D_{σ_i²}` of the data into
a Laplace pairing, whose kernel near the shared edge is the explicit wedge kernel.

## Results

* `pairing_one_eq_mul_lift`: the `1`-lift of `σ g` is `σ u`, where `u` is the `σ²`-lift of `g`.
* `pairing_eq_reference_gauge`: the identity above, for `H¹` multipliers.
* `pairing_eq_reference_gauge_embH1`: the same with the products `σ g`, `σ h` as smooth functions.

## Route

With `u` the `σ²`-harmonic lift of `g`, `σ u` is harmonic and has trace `σ g` (`bilin_mul_lift`
of the seventh rung with an empty core, `σ = 0` in `AffineLayer`), so it is the `1`-lift of `σ g`.
Testing `σ u` against `σ h` with the same identity gives `⟨Λ_{σ²} g, h⟩` plus boundary terms
`∑ⱼ lⱼ ∫ ∂ⱼ(g σ h)`, which vanish because `g h = 0` on the boundary when the patches are disjoint.

## What is not claimed

Nothing about a conductivity that is affine only in a layer: there the interior difference is the
remainder of piece P4.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D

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

/-- The bounds `1 ≤ 1 ≤ 1` of the Laplacian, as an isotropic conductivity. -/
theorem one_bounds :
    ∀ x : R3, (1 : ℝ) ≤ (fun _ : R3 => (1 : ℝ)) x ∧ (fun _ : R3 => (1 : ℝ)) x ≤ 1 :=
  fun _ => ⟨le_rfl, le_rfl⟩

theorem bilin_isoOne_eq {L : ℝ} (u w : H1Box3 L) :
    h1AnisoBilin L (isoMat3 fun _ => 1) u w = h1AnisoBilin L (fun _ => 1) u w := by
  rw [bilin_iso_eq, h1AnisoBilin_one_eq]
  simp

section Reference

variable {L m A c C : ℝ} (hL : 0 < L) (hc : 0 < c) (hm : 0 < m) {γ s : R3 → ℝ}
  (hγ : Continuous γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) {a : ℝ} {l : Fin 3 → ℝ}
  (hs : AffineLayer L 0 m A γ s a l)

include hm in
/-- `σ u` is the harmonic lift of `σ g`, where `u` is the `σ²`-lift of `g`. -/
theorem pairing_one_eq_mul_lift (G : H1Box3 L) :
    h1MulSmooth L hs.contDiff
        (weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) G) =
      weakAnisoDirichletLift hL one_pos (continuous_isoMat3 continuous_const)
        (isAnisoElliptic_isoMat3 one_bounds) (h1MulSmooth L hs.contDiff G) := by
  refine weakAnisoDirichletLift_unique hL one_pos _ _ ?_ fun f hf => ?_
  · rw [← h1MulSmooth_sub]
    exact h1MulSmooth_mem_H10 hL _
      (weakAnisoDirichletLift_sub_mem hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) G)
  · rw [bilin_isoOne_eq, bilin_mul_lift hL hc hm hs hγ hb G (layerSupported_zero f)]
    unfold weakAnisoDtNPairing
    rw [weakAnisoDirichletLift_harmonic hL hc _ _ G _ (h1MulSmooth_mem_H10 hL _ hf),
      Finset.sum_eq_zero fun j _ => by rw [bdryForm_eq_zero hL j G hf, mul_zero], add_zero]

include hm in
/-- **The reference gauge (P5).** For `σ` affine on the whole box and inputs, outputs on two
disjoint patches, `⟨Λ_{σ²} g, h⟩ = ⟨Λ_1 (σ g), σ h⟩`. -/
theorem pairing_eq_reference_gauge {V_D V_N : Set R3} (hDN : Disjoint V_D V_N)
    {g h : R3 → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (hgD : VanishesOffPatch L V_D g)
    (hhN : VanishesOffPatch L V_N h) :
    weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
        (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL h (contDiff_one_of_top hh)) =
      weakAnisoDtNPairing hL one_pos (continuous_isoMat3 continuous_const)
        (isAnisoElliptic_isoMat3 one_bounds)
        (h1MulSmooth L hs.contDiff (embH1 L hL g (contDiff_one_of_top hg)))
        (h1MulSmooth L hs.contDiff (embH1 L hL h (contDiff_one_of_top hh))) := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by simp)
  have hh2 : ContDiff ℝ 2 h := hh.of_le (by simp)
  have hs₁ := hs.contDiff
  have hi₁ := hs.inv_contDiff hm
  set G := embH1 L hL g (contDiff_one_of_top hg)
  set H := embH1 L hL h (contDiff_one_of_top hh)
  have key := bilin_mul_lift hL hc hm hs hγ hb G (f := h1MulSmooth L hs₁ H)
    (layerSupported_zero _)
  have e₁ : h1MulSmooth L hi₁ (h1MulSmooth L hs₁ H) = H := by
    rw [h1MulSmooth_embH1 hL hs₁, h1MulSmooth_embH1 hL hi₁]
    refine embH1_congr hL (funext fun x => ?_) _ _
    have := hs.ne_zero hm x
    field_simp
  have hbd : ∀ j : Fin 3, bdryForm j G (h1MulSmooth L hs₁ H) = 0 := fun j => by
    rw [h1MulSmooth_embH1 hL hs₁]
    have hψ : ContDiff ℝ 2 fun x => g x * (s x * h x) := hg2.mul (hs₁.mul hh2)
    have hψb : VanishesBoxBdryR L fun x => g x * (s x * h x) :=
      vanishesBoxBdryR_of hL fun x hx => by
        by_cases hxD : x ∈ V_D
        · have hxN : x ∉ V_N := Set.disjoint_left.1 hDN hxD
          simp [vanishesOffPatch_apply hhN hx hxN]
        · simp [vanishesOffPatch_apply hgD hx hxD]
    have h1 : ContDiff ℝ 1 fun _ : R3 => (1 : ℝ) := contDiff_const
    have hI := integral_weakGrad_eq_zero (embH1 L hL (fun _ => (1 : ℝ)) h1) hψ hψb j
    unfold bdryForm
    rw [← hI]
    refine integral_congr_ae ?_
    filter_upwards [h1c_embH1_ae hL (contDiff_one_of_top hg),
      h1c_embH1_ae hL ((hs₁.of_le (by norm_num)).mul (contDiff_one_of_top hh)),
      h1c_embH1_ae hL h1] with x hG hF hO
    have hO0 : ((embH1 L hL (fun _ => (1 : ℝ)) h1).1 x : EuclideanSpace ℝ (Fin 4)) 0 = 1 := hO.1
    have hOj : ((embH1 L hL (fun _ => (1 : ℝ)) h1).1 x : EuclideanSpace ℝ (Fin 4)) j.succ = 0 := by
      have := hO.2 j
      change h1c _ j.succ x = _ at this
      rw [show gradVec (fun _ : R3 => (1 : ℝ)) x j = 0 by simp [gradVec]] at this
      exact this
    rw [hO0, hOj, hG.1, hG.2 j, hF.1, hF.2 j,
      gradVec_mul (hg.differentiable (by simp)) ((hs₁.mul hh2).differentiable (by norm_num))]
    ring
  rw [e₁, Finset.sum_eq_zero fun j _ => by rw [hbd j, mul_zero], add_zero] at key
  unfold weakAnisoDtNPairing
  rw [← pairing_one_eq_mul_lift hL hc hm hγ hb hs G, bilin_isoOne_eq, key]
  rfl

include hm in
/-- The reference gauge with the products as smooth functions. -/
theorem pairing_eq_reference_gauge_embH1 {V_D V_N : Set R3} (hDN : Disjoint V_D V_N)
    {g h : R3 → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (hgD : VanishesOffPatch L V_D g)
    (hhN : VanishesOffPatch L V_N h) :
    weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
        (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL h (contDiff_one_of_top hh)) =
      weakAnisoDtNPairing hL one_pos (continuous_isoMat3 continuous_const)
        (isAnisoElliptic_isoMat3 one_bounds)
        (embH1 L hL (fun x => s x * g x) ((hs.contDiff.of_le (by norm_num)).mul
          (contDiff_one_of_top hg)))
        (embH1 L hL (fun x => s x * h x) ((hs.contDiff.of_le (by norm_num)).mul
          (contDiff_one_of_top hh))) := by
  rw [pairing_eq_reference_gauge hL hc hm hγ hb hs hDN hg hh hgD hhN,
    h1MulSmooth_embH1 hL hs.contDiff, h1MulSmooth_embH1 hL hs.contDiff]

end Reference

end MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D
