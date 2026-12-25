/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D

/-!
# Separate-patch log-log stability: an instance with two different conductivities

`adjacent_face_calderon_loglog_stability_anywhere` applied to `√γ₁ = 4L + x₀` (on the closed box)
and the constant `γ₂ = (4L)²`, both in the class with `c = L²`, `C = (7L)²`, `Λ = 10L`, `M = 2`,
`β = 1`, `N = 0`, `α = 1`, `S_H = 0`, with the Dirichlet patch the ball of radius `L/4` around the
centre of the face `{x₁ = L/2}` and the Neumann patch the same ball on `{x₀ = L/2}` (disjoint, a
distance `L/4` from the common edge). Since `γ₁ ≠ γ₂` in the box, the theorem forces their patch
data apart: they are not `ε`-close for any `ε` below an explicit-in-the-proof `ε₁ > 0`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SeparatePatchLogLogExample3D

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
open scoped FourierTransform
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
open MathlibExt.Analysis.Scattering.FaceReflectionWeyl3D
open MathlibExt.Analysis.PDE.CoordReflectWeyl
open MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D
open MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D

local notation "pdN" => MathlibExt.Analysis.PDE.SchrodingerCarleman3D.pd
open MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D
open MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D
open MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D
open MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D
open MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D
open MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D
open MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D
open MathlibExt.Analysis.Scattering.AdjacentFaceSwap3D
open MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D (swap01_apply swap01_swap01)
open MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D (nearN)
open MathlibExt.Analysis.Scattering.SeparatePatchEdgeTests3D
open MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D
open MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapCore3D
open MathlibExt.Analysis.Scattering.ShrinkingBallChain3D
open MathlibExt.Analysis.Scattering.AdjacentFaceStability3D
open MathlibExt.Analysis.Scattering.AdjacentFaceEdgeGap3D
open MathlibExt.Analysis.Scattering.AdjacentFaceLogStability3D
open MathlibExt.Analysis.Scattering.SeparatePatchLogLogStability3D
open MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D
open MathlibExt.Analysis.Scattering.AffineLayerLogStability3D
open scoped FourierTransform

/-- The constant conductivity `(4L)²` lies in the class. -/
theorem affineAprioriClass_const {L R : ℝ} (hL : 0 < L) :
    AffineAprioriClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 0 1 0 (fun _ => (4 * L) ^ 2) := by
  have hsq : ∀ x : R3, √((fun _ : R3 => (4 * L) ^ 2) x) = 4 * L := fun x =>
    Real.sqrt_sq (by positivity)
  have h0 : ∀ x : R3, liouvillePotentialReal (fun _ : R3 => (4 * L) ^ 2) x = 0 := fun x => by
    have e : realCondSqrt (fun _ : R3 => (4 * L) ^ 2) =
        fun y => (ell ((4 * L, (0 : R3)), y) : ℂ) := by
      funext y
      unfold realCondSqrt
      rw [hsq y]
      simp [ell]
    unfold liouvillePotentialReal liouvillePotential
    rw [e, laplacian_ell, zero_div]
  have hi : (closedBall (0 : R3) R).indicator (liouvillePotentialReal fun _ : R3 => (4 * L) ^ 2) =
      fun _ => 0 := by
    funext x
    by_cases hx : x ∈ closedBall (0 : R3) R
    · rw [indicator_of_mem hx, h0 x]
    · rw [indicator_of_notMem hx]
  have hz : (fun ζ : R3 => ‖ζ‖ ^ (2 * (1 : ℝ)) * ‖𝓕 ((closedBall (0 : R3) R).indicator
      (liouvillePotentialReal fun _ : R3 => (4 * L) ^ 2)) ζ‖ ^ 2) = fun _ => 0 := by
    funext ζ
    rw [hi, Real.fourier_eq]
    simp
  have hL0 : 0 ≤ L := hL.le
  refine
    { contDiff := contDiff_const
      bnd := fun x => ⟨pow_le_pow_left₀ hL0 (by linarith) 2, pow_le_pow_left₀ (by linarith)
        (by linarith) 2⟩
      grad := ⟨contDiff_const, fun x _ => by
        simp only [fderiv_fun_const, Pi.zero_apply, norm_zero]; positivity, fun x _ z _ => by simp⟩
      layer := ⟨4 * L, 0, fun x _ _ => by
        rw [hsq x]; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]⟩
      pot := fun x _ => by rw [h0 x, norm_zero]
      sob_int := by rw [hz]; exact integrable_zero _ _ _
      sob_le := by rw [hz, integral_zero]; positivity }

/-- **Two different conductivities, separate patches.** `√γ₁ = 4L + x₀` and `γ₂ = (4L)²` (so
`γ₁ ≠ γ₂` at the face centre `L/2 · e₀`) satisfy every hypothesis of the separate-patch log-log
estimate on the two centre patches, which are disjoint and a distance `L/4` from the common edge.
The estimate holds for them, and it forces their data apart: below some `ε₁ > 0` the patch data
of `γ₁, γ₂` are not `ε`-close. -/
theorem separate_patch_loglog_two_conductivities {L R : ℝ} (hL : 0 < L) (hRL : 2 * R < L) :
    ∃ γ₁ γ₂ : R3 → ℝ, ∃ h₁ : AffineAprioriClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 0 1 0 γ₁,
      ∃ h₂ : AffineAprioriClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 0 1 0 γ₂,
      (∃ x ∈ closedBox L, γ₁ x ≠ γ₂ x) ∧
      Disjoint (centrePatch L 1) (centrePatch L 0) ∧
      (∀ x ∈ centrePatch L 1, |x 0| < L / 4) ∧ (∀ x ∈ centrePatch L 0, |x 1| < L / 4) ∧
      ∃ K ε₀ ε₁ : ℝ, 0 < K ∧ 0 < ε₀ ∧ 0 < ε₁ ∧
        (∀ ε : ℝ, 0 < ε → ε < ε₀ →
          LocalDtNClose hL (pow_pos hL 2) (continuous_isoMat3 h₁.contDiff.continuous)
            (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
            (isAnisoElliptic_isoMat3 h₂.bnd) (centrePatch L 1) (centrePatch L 0) ε →
          ∀ x ∈ closedBox L,
            |γ₁ x - γ₂ x| ≤
              K * Real.log (Real.log (1 / ε)) ^ (-(2 / 5 * (2 * (1 : ℝ) / (2 * 1 + 3))))) ∧
        ∀ ε : ℝ, 0 < ε → ε < ε₁ →
          ¬ LocalDtNClose hL (pow_pos hL 2) (continuous_isoMat3 h₁.contDiff.continuous)
            (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
            (isAnisoElliptic_isoMat3 h₂.bnd) (centrePatch L 1) (centrePatch L 0) ε := by
  obtain ⟨γ₁, h₁, hsq⟩ := affineAprioriClass_witness (N := 0) (α := 1) (S_H := 0) (R := R) hL hRL
    le_rfl
  have h₂ := affineAprioriClass_const (R := R) hL
  obtain ⟨-, -, -, hVD, hVN, hdisj, hfar1, hfar0, hDface, hNface, hD, hN, -⟩ :=
    adjacent_face_calderon_unique_anywhere_nonvacuous hL hRL
  obtain ⟨K, ε₀, hK, hε₀, H⟩ := adjacent_face_calderon_loglog_stability_anywhere
    (c := L ^ 2) (C := (7 * L) ^ 2) (Λ := 10 * L)
    (M := 2) (β := 1) (N := 0) (α := 1) (S_H := 0) hL hRL (pow_pos hL 2)
    (pow_le_pow_left₀ hL.le (by linarith) 2) (by positivity) (by norm_num) one_pos le_rfl le_rfl
    one_pos hVD hVN hDface hNface hD hN
  -- the two conductivities differ at the face centre
  set e : R3 := EuclideanSpace.single 0 (L / 2) with he
  have heB : e ∈ closedBox L := fun j => by
    fin_cases j <;> simp [e, abs_of_pos (half_pos hL), (half_pos hL).le]
  have hne : γ₁ e ≠ (4 * L) ^ 2 := fun h => by
    have e1 := hsq e heB
    rw [h, Real.sqrt_sq (by positivity)] at e1
    simp [e] at e1
    linarith
  set d := |γ₁ e - (4 * L) ^ 2| with hd
  have hd0 : 0 < d := abs_pos.2 (sub_ne_zero.2 hne)
  -- the rate tends to zero
  have hμ : 0 < 2 / 5 * (2 * (1 : ℝ) / (2 * 1 + 3)) := by norm_num
  have hlim : Tendsto (fun ε : ℝ => K * Real.log (Real.log (1 / ε)) ^
      (-(2 / 5 * (2 * (1 : ℝ) / (2 * 1 + 3))))) (𝓝[>] 0) (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hμ).comp
      (Real.tendsto_log_atTop.comp tendsto_log_inv)).const_mul K
    rwa [mul_zero] at this
  obtain ⟨ε₂, hε₂, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hlim.eventually (gt_mem_nhds hd0))
  refine ⟨γ₁, fun _ => (4 * L) ^ 2, h₁, h₂, ⟨e, heB, hne⟩, hdisj, hfar1, hfar0, K, ε₀,
    min ε₀ ε₂, hK, hε₀, lt_min hε₀ hε₂, fun ε hε hεε₀ hc => H γ₁ _ h₁ h₂ ε hε hεε₀ hc,
    fun ε hε hεε₁ hc => ?_⟩
  have hb := H γ₁ _ h₁ h₂ ε hε (hεε₁.trans_le (min_le_left _ _)) hc e heB
  have hs : ε ∈ Ioo 0 ε₂ := ⟨hε, hεε₁.trans_le (min_le_right _ _)⟩
  have := hsub hs
  simp only [Set.mem_ofPred_eq] at this
  linarith

end MathlibExt.Analysis.Scattering.SeparatePatchLogLogExample3D
