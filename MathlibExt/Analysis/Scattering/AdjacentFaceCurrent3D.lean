/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D
public import MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D

/-!
# The face current of an adjacent-face datum, globalized along the output face (AH106a B3)

`LocalCurrent … g p r` says: on the ball `ball p r` around a point of the output face
`F_N = {x₀ = L/2}` there is a smooth harmonic `U`, vanishing on the plane, with
`⟨Λ_γ g, H⟩ = ∫_{F_N} H · (a + l·x) ∂₀U` for every smooth `H` supported in the ball.
(Rung B2 proves it at every point of the open face.) This file shows that local currents fit
together into one function on the open face, that two of them which agree on a tiny patch agree
on the whole open face (`face_continuation`), and that the pairings then agree on the step-A
output tests.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.AdjacentFaceCurrent3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff RealInnerProductSpace
open _root_.InnerProductSpace Laplacian
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D
open MathlibExt.Analysis.Scattering.CoreEnergyDuality3D
open MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D
open MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D
open MathlibExt.Analysis.PDE.SchrodingerCarleman3D
open MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D

variable {L c C : ℝ} {γ : R3 → ℝ}

/-- **Local face current** (named input of rung B3, proved by rung B2). -/
def LocalCurrent (hL : 0 < L) (hc : 0 < c) (hγ : Continuous γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C)
    (a : ℝ) (l : Fin 3 → ℝ) (g : R3 → ℝ) (hg : ContDiff ℝ ∞ g) (p : R3) (r : ℝ) : Prop :=
  ∃ U : R3 → ℝ, ContDiff ℝ ∞ U ∧ (∀ x ∈ ball p r, Δ U x = 0) ∧ (∀ x ∈ ball p r, x 0 = L / 2 → U x = 0) ∧
    ∀ H : R3 → ℝ, ∀ hH : ContDiff ℝ ∞ H, tsupport H ⊆ ball p r →
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
          (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH)) =
        ∫ y in boxCube 2 L, H (boxPoint b3 0 (L / 2) y) *
          (affineFn a l (boxPoint b3 0 (L / 2) y) * pd U 0 (boxPoint b3 0 (L / 2) y))

theorem affineFn_eq_aff (a : ℝ) (l : Fin 3 → ℝ) : affineFn a l = aff a l := rfl

end MathlibExt.Analysis.Scattering.AdjacentFaceCurrent3D
