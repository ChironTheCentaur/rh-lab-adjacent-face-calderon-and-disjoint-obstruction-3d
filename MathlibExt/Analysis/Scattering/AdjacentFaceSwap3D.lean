/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D

/-!
# Swapping the two adjacent faces (AH106a Theorem B, rung B4)

The swap `x₀ ↔ x₁` (`swap01 = faceIso 1 true`) exchanges the input face `{x₁ = L/2}` and the
output face `{x₀ = L/2}`. It preserves the affine-layer hypothesis (with the slope vector
permuted), the DtN pairing (`⟨Λ_{γ∘T} (f∘T), g∘T⟩ = ⟨Λ_γ f, g⟩`), boundary points, and maps the
step-A input tests to the step-A output tests. Rungs B2/B3 are proved on the output face only;
these lemmas run them on the input face.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.AdjacentFaceSwap3D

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

open MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D
open MathlibExt.Analysis.Scattering.FaceReflectionWeyl3D
open MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D
open MathlibExt.Analysis.PDE.SchrodingerCarleman3D hiding E3
open MathlibExt.Analysis.PDE.CoordReflectWeyl
open MathlibExt.Analysis.Scattering.AdjacentFaceCurrent3D
open MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D

theorem swap01_eq_symm (x : R3) : swap01 x = (faceIso 1 true).symm x := by
  ext k; simp [swap01_apply, faceIso_symm_apply]

theorem supNorm3_swap01 (x : R3) : supNorm3 (swap01 x) = supNorm3 x := by
  rw [swap01_eq_symm, CoreEnergyDuality3D.supNorm3_faceIso_symm]

theorem sum_swap01 (l : Fin 3 → ℝ) (x : R3) :
    ∑ j, l j * swap01 x j = ∑ j, l (Equiv.swap 0 1 j) * x j := by
  simp only [swap01_apply]
  exact (Equiv.sum_comp (Equiv.swap 0 1) (fun j => l j * x (Equiv.swap 0 1 j))).symm.trans
    (Finset.sum_congr rfl fun j _ => by rw [Equiv.swap_apply_self])

section Layer

variable {L σ m A : ℝ} {γ s : R3 → ℝ} {a : ℝ} {l : Fin 3 → ℝ}

/-- The affine layer is preserved by the swap, with the slope vector permuted. -/
theorem affineLayer_swap01 (h : AffineLayer L σ m A γ s a l) :
    AffineLayer L σ m A (γ ∘ swap01) (s ∘ swap01) a (fun k => l (Equiv.swap 0 1 k)) where
  contDiff := contDiff_comp_faceIso 1 true h.contDiff
  sq x := h.sq _
  bnd x := h.bnd _
  eq x h1 h2 := by
    have := h.eq (swap01 x) (by rwa [supNorm3_swap01]) (by rwa [supNorm3_swap01])
    simp only [Function.comp_apply, this, sum_swap01]
  grad x h1 h2 j := by
    rw [gradVec_comp_faceIso 1 true (h.contDiff.of_le (by norm_num)),
      h.grad _ (by rwa [supNorm3_swap01]) (by rwa [supNorm3_swap01])]
    simp [faceSign]
  slope j := h.slope _

end Layer

section Pairing

variable {L c C : ℝ} {γ : R3 → ℝ}

/-- The DtN pairing is invariant under the swap. -/
theorem pairing_swap01 (hL : 0 < L) (hc : 0 < c) (hγ : Continuous γ)
    (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) {f g : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    weakAnisoDtNPairing hL hc (continuous_isoMat3 (hγ.comp (faceIso 1 true).continuous))
        (isAnisoElliptic_isoMat3 (γ := γ ∘ faceIso 1 true) fun x => hb (faceIso 1 true x))
        (embH1 L hL (f ∘ swap01) (contDiff_comp_faceIso 1 true hf))
        (embH1 L hL (g ∘ swap01) (contDiff_comp_faceIso 1 true hg)) =
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
        (embH1 L hL f hf) (embH1 L hL g hg) := by
  have := weakAnisoDtNPairing_pullback hL hc 1 true hγ hb (embH1 L hL f hf) (embH1 L hL g hg)
  rw [pullbackH1Face_embH1, pullbackH1Face_embH1] at this
  exact this

end Pairing

theorem isBoxBdryPoint_swap01 {L : ℝ} {x : R3} (hx : IsBoxBdryPoint L x) :
    IsBoxBdryPoint L (swap01 x) := by
  obtain ⟨h1, k, hk⟩ := hx
  refine ⟨fun i => by rw [swap01_apply]; exact h1 _, Equiv.swap 0 1 k, ?_⟩
  rw [swap01_apply, Equiv.swap_apply_self]; exact hk

/-- The step-A input test, pulled back by the swap, is the output test. -/
theorem sepIn_comp_swap01 (χ η₁ η₂ : ℝ → ℝ) :
    (sepTest χ η₁ η₂ ∘ (faceIso 1 true).symm) ∘ swap01 =
      sepTest χ η₁ η₂ ∘ (faceIso 0 true).symm := by
  funext x
  simp only [Function.comp_apply]
  congr 1
  ext k
  rw [← swap01_eq_symm, swap01_swap01]
  simp [faceIso_symm_apply]

end MathlibExt.Analysis.Scattering.AdjacentFaceSwap3D
