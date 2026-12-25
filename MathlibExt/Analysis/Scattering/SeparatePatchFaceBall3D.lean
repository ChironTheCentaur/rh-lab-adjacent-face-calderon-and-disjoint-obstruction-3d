/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D

/-!
# Separate-patch adjacent-face stability, rung SS4 step d: face data gives a small ball

A local version of the first step of `SeparatePatchFaceContinuation3D`. `D` is smooth, harmonic
and `C²`-bounded by `KD` only on the box `|x₀ - L/2|, |x₁ - q₁|, |x₂ - q₂| < u` around a point
`q` of the face `{x₀ = L/2}`, has `∂₀ D = 0` on the face part of the box, and its face integrals
against the patch tests of radius `r ≤ u/8` centred within `u/2` of `q` are at most
`η · patchTestConst L R₀' r`. Then the `L²` mass of `D` on the ball of radius `u/80` at depth
`u/8` below `q` is at most `s4C · η^{s4θ}`.

## Route

* `abs_face_le_unit`: weak → pointwise through `abs_face_le_of_patch`, with patch radius
  `(u/8) η^{1/4}`, so `|D| ≤ Cf η^{1/4}` on the face square of half-side `3u/8`.
* `front_ball_holder_local`: `front_ball_holder_even` with the Laplace equation asked only on the
  half box of the half-ball estimate (`|x₁|, |x₂| < R`), not on a whole slab.
* `ballL2_small_unit`: both for `KD ≤ 1`, after translating `q` to the axis.
* `ballL2_small_of_face_patch`: the general case by normalising `D / max KD 1`. The half-ball
  constant grows like `exp (poly K)` in the `C²` bound `K`, so the normalisation is what makes
  `s4C = (max KD 1)² · s4C1` polynomial in `KD`; the threshold `s4Small` and the exponent `s4θ`
  do not depend on `KD`.

## Main result

* `ballL2_small_of_face_patch`, consumed by the edge chain (S4e) of the second face continuation.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D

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
open MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D

/-! ## The localized half-ball estimate -/

open MathlibExt.Analysis.Scattering.PartialDataSingleFaceHalfBallThreeBall3D
  MathlibExt.Analysis.Scattering.PartialDataSingleFaceBoundaryGreen3D
  MathlibExt.Analysis.Scattering.PartialDataSingleFaceHalfBallHolder3D in
/-- `front_ball_holder_even` with the Laplace equation asked only on the half box
`L/2 - R < x₀ < L/2`, `|x₁|, |x₂| < R`. -/
theorem front_ball_holder_local {L : ℝ} {U : R3 → ℝ} (hU : ContDiff ℝ ∞ U)
    {R d r₂ r₃ ρ ε K : ℝ}
    (hΔ : ∀ x : R3, L / 2 - R < x 0 → x 0 < L / 2 → |x 1| < R → |x 2| < R → Δ U x = 0)
    (hface : ∀ x : R3, x 0 = L / 2 → |x 1| ≤ r₃ → |x 2| ≤ r₃ →
      |U x| ≤ ε ∧ |fderiv ℝ U x (EuclideanSpace.single 0 1)| ≤ ε)
    (hbd : ∀ x : R3, L / 2 - r₃ ≤ x 0 → x 0 ≤ L / 2 → |x 1| ≤ r₃ → |x 2| ≤ r₃ →
      ∀ k ≤ 2, ‖iteratedFDeriv ℝ k U x‖ ≤ K)
    (hd : 0 < d) (hdr : d + Real.sqrt ε < r₂) (h23 : r₂ < r₃) (h3 : r₃ < R)
    (hρ : 0 ≤ ρ) (hρ2 : ρ < r₂) (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 0 ≤ K)
    (hsmall : (capConst 2 d (K * (r₃ + 1)) (volume.real (closedBall (frontCentre d) r₂)) + 1) *
      Real.sqrt ε ≤ 1)
    {x₀ : R3} {ρf : ℝ}
    (hball : ∀ x ∈ closedBall x₀ ρf,
      x 0 < L / 2 ∧ dist ((slabChart L).symm x) (frontCentre d) ≤ ρ) :
    ∫ x in closedBall x₀ ρf, U x ^ 2 ≤
      faceHolderConst 2 d r₂ r₃ ρ (K * (r₃ + 1))
          ((K * (r₃ + 1)) ^ 2 * volume.real (closedBall (frontCentre d) r₃))
          (volume.real (closedBall (frontCentre d) r₂)) *
        ε ^ (threeBallExponent d r₂ r₃ / 2) := by
  set P := frontCentre d with hP
  set u : R3 → ℝ := fun y => U (slabChart L y) with hu_def
  set K₁ := K * (r₃ + 1)
  have hr₃ : 0 < r₃ := by
    have := Real.sqrt_nonneg ε; linarith
  have hKK₁ : K ≤ K₁ := by unfold K₁; nlinarith
  have hKr₁ : K * r₃ ≤ K₁ := by unfold K₁; nlinarith
  have hu : ContDiff ℝ ∞ u := contDiff_comp_slabChart L hU
  have hUd : Differentiable ℝ U := hU.differentiable (by simp)
  have hP0 : P 0 = 0 := by simp [hP, frontCentre]
  have hP1 : P 1 = 0 := by simp [hP, frontCentre]
  have hP2 : P 2 = -d := by simp [hP, frontCentre]
  have hy2 : ∀ y ∈ closedBall P r₃, y 2 + d ≤ r₃ := fun y hy => by
    have := abs_coord_le_dist y P 2
    rw [hP2, sub_neg_eq_add] at this
    exact (le_abs_self _).trans (this.trans hy)
  have hyc : ∀ y ∈ closedBall P r₃, ∀ i : Fin 3, P i = 0 → |y i| ≤ r₃ := fun y hy i hi => by
    have := abs_coord_le_dist y P i
    rw [hi, sub_zero] at this
    exact this.trans hy
  have hreg : ∀ y ∈ closedBall P r₃, 0 ≤ y 2 → ∀ k ≤ 2, ‖iteratedFDeriv ℝ k u y‖ ≤ K := by
    intro y hy h0 k hk
    rw [hu_def, norm_iteratedFDeriv_comp_slabChart]
    have h1 := hy2 y hy
    exact hbd _ (by rw [slabChart_apply_zero]; linarith) (by rw [slabChart_apply_zero]; linarith)
      (by rw [slabChart_apply_one]; exact hyc y hy 0 hP0)
      (by rw [slabChart_apply_two]; exact hyc y hy 1 hP1) k hk
  have hyP : ∀ y ∈ closedBall P r₃, ‖y - P‖ ≤ r₃ := fun y hy => by
    rw [← dist_eq_norm]; exact hy
  have hb0 : ∀ y ∈ closedBall P r₃, 0 ≤ y 2 → |u y| ≤ K := fun y hy h0 => by
    have := hreg y hy h0 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hb1 : ∀ y ∈ closedBall P r₃, 0 ≤ y 2 → ‖fderiv ℝ u y‖ ≤ K := fun y hy h0 => by
    have := hreg y hy h0 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at this
  have hb2 : ∀ y ∈ closedBall P r₃, 0 ≤ y 2 → ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ K := fun y hy h0 => by
    have := hreg y hy h0 2 (by norm_num)
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
  have heuler : ∀ y ∈ closedBall P r₃, 0 ≤ y 2 → |eulerAt P u y| ≤ K₁ := fun y hy h0 => by
    unfold eulerAt
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc ‖fderiv ℝ u y‖ * ‖y - P‖ ≤ K * r₃ :=
          mul_le_mul (hb1 y hy h0) (hyP y hy) (norm_nonneg _) hK
      _ ≤ K₁ := hKr₁
  have heL : ‖eLast 2‖ = 1 := by simp [eLast]
  have hV : ∀ s ⊆ closedBall P r₃, volume.real s ≤ volume.real (closedBall P r₃) := fun s hs =>
    measureReal_mono hs measure_closedBall_lt_top.ne
  have hsub : upperHalf 2 ∩ closedBall P r₃ ⊆ closedBall P r₃ := inter_subset_right
  have hfin : volume (upperHalf 2 ∩ closedBall P r₃) < ⊤ :=
    (measure_mono hsub).trans_lt measure_closedBall_lt_top
  have hM : ∀ g : R3 → ℝ, (∀ y ∈ upperHalf 2 ∩ closedBall P r₃, |g y| ≤ K₁) →
      ∫ y in upperHalf 2 ∩ closedBall P r₃, g y ^ 2 ≤ K₁ ^ 2 * volume.real (closedBall P r₃) :=
    fun g hg => by
      have h := norm_setIntegral_le_of_norm_le_const (f := fun y => g y ^ 2) (C := K₁ ^ 2) hfin
        fun y hy => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg y hy) 2
      refine (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ h).trans ?_)
      exact mul_le_mul_of_nonneg_left (hV _ hsub) (sq_nonneg _)
  have hA := halfBall_holder_rate (n := 2) (P := P) (u := u) hu (R := R)
    (fun y hy => by
      obtain ⟨hy0, hyR⟩ := hy
      have hy0' : 0 < y 2 := hy0
      have := abs_coord_le_dist y P 2
      rw [hP2, sub_neg_eq_add] at this
      have hlt : y 2 + d < R := (le_abs_self _).trans_lt (this.trans_lt hyR)
      have c0 := abs_coord_le_dist y P 0
      have c1 := abs_coord_le_dist y P 1
      rw [hP0, sub_zero] at c0
      rw [hP1, sub_zero] at c1
      rw [hu_def, laplacian_comp_slabChart]
      exact hΔ _ (by rw [slabChart_apply_zero]; linarith) (by rw [slabChart_apply_zero]; linarith)
        (by rw [slabChart_apply_one]; exact c0.trans_lt hyR)
        (by rw [slabChart_apply_two]; exact c1.trans_lt hyR))
    hd hP2 hdr h23 h3 hρ hρ2 hε hε1 (by unfold K₁; positivity)
    (hM u fun y hy => (hb0 y hy.2 (le_of_lt hy.1)).trans hKK₁)
    (hM (eulerAt P u) fun y hy => heuler y hy.2 (le_of_lt hy.1))
    (fun x' hx' => by
      have hf2 : face x' 2 = 0 := slicePt_apply_self (Fin.last 2) 0 x'
      have hc0 : slabChart L (face x') 0 = L / 2 := by rw [slabChart_apply_zero, hf2]; ring
      have hc1 : |slabChart L (face x') 1| ≤ r₃ := by
        rw [slabChart_apply_one]
        have := abs_coord_le_dist (face x') P 0
        simp only [hP, frontCentre] at this
        simpa using this.trans hx'
      have hc2 : |slabChart L (face x') 2| ≤ r₃ := by
        rw [slabChart_apply_two]
        have := abs_coord_le_dist (face x') P 1
        simp only [hP, frontCentre] at this
        simpa using this.trans hx'
      obtain ⟨hf0, hf1⟩ := hface _ hc0 hc1 hc2
      refine ⟨hf0, ?_⟩
      unfold pd
      rw [hu_def, fderiv_comp_slabChart L hUd]
      have hrot : slabRot (eLast 2) = -EuclideanSpace.single 0 1 := by
        ext i; fin_cases i <;> simp [slabRot_apply, eLast]
      rw [hrot, map_neg, abs_neg]
      exact hf1)
    (fun y hy h0 => by
      refine ⟨heuler y hy h0, ?_, ?_⟩
      · have := abs_fderiv_euler_le hu P y (eLast 2) (hb1 y hy h0) (hb2 y hy h0)
        rw [heL] at this
        unfold pd eulerAt
        refine this.trans ?_
        nlinarith [hyP y hy, norm_nonneg (y - P)]
      · have := abs_fderiv_pd_le hu y (eLast 2) (hb2 y hy h0)
        rw [heL] at this
        unfold pd
        simpa using this.trans (by linarith))
    hsmall
  rw [setIntegral_closedBall_slabChart L]
  refine le_trans ?_ hA
  refine setIntegral_mono_set ?_ (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ ?_)
  · exact ((integrableOn_sq_closedBall hu.continuous P ρ)).mono_set inter_subset_right
  · intro y hy
    have hx : slabChart L y ∈ closedBall x₀ ρf := by
      rw [← (slabChart L).preimage_closedBall] at hy; exact hy
    obtain ⟨h0, hdist⟩ := hball _ hx
    rw [IsometryEquiv.symm_apply_apply] at hdist
    refine ⟨?_, hdist⟩
    change 0 < y 2
    rw [slabChart_apply_zero] at h0; linarith

/-! ## Constants -/

/-- The face-data rate per unit `η^{1/4}` (patch radius `(u/8) η^{1/4}`, slope `1`). -/
def s4Cf (L R₀' u : ℝ) : ℝ := patchBoundConst L R₀' (u / 8) * (u / 8)⁻¹ ^ 3 + 2 * (u / 8) + 1

/-- The three-ball exponent of the half balls `u/16, u/4, 3u/8` (scale-free). -/
def s4Exp (u : ℝ) : ℝ := threeBallExponent (u / 16) (u / 4) (3 * u / 8)

/-- The final exponent `θ₀ / 8`. -/
def s4θ (u : ℝ) : ℝ := s4Exp u / 8

/-- The cap constant of the half balls for a unit `C²` bound. -/
def s4Cap (u : ℝ) : ℝ :=
  capConst 2 (u / 16) (1 * (3 * u / 8 + 1))
    (volume.real (closedBall (frontCentre (u / 16)) (u / 4)))

/-- The smallness threshold for the pointwise face data. -/
def s4Thr (u : ℝ) : ℝ := min 1 (min ((3 * u / 16) / 2) (1 / (s4Cap u + 1)) ^ 2)

/-- The smallness threshold for `η` (independent of the `C²` bound). -/
def s4Small (L R₀' u : ℝ) : ℝ := min 1 ((s4Thr u / s4Cf L R₀' u) ^ 4)

/-- The half-ball constant for a unit `C²` bound, target radius `u/5`. -/
def s4Hc (u : ℝ) : ℝ :=
  max (faceHolderConst 2 (u / 16) (u / 4) (3 * u / 8) (u / 5) (1 * (3 * u / 8 + 1))
    ((1 * (3 * u / 8 + 1)) ^ 2 * volume.real (closedBall (frontCentre (u / 16)) (3 * u / 8)))
    (volume.real (closedBall (frontCentre (u / 16)) (u / 4)))) 0

/-- The constant for a unit `C²` bound. -/
def s4C1 (L R₀' u : ℝ) : ℝ := s4Hc u * s4Cf L R₀' u ^ (s4Exp u / 2)

/-- The constant: `(max KD 1)² · s4C1`. -/
def s4C (L R₀' u KD : ℝ) : ℝ := max KD 1 ^ 2 * s4C1 L R₀' u

theorem s4Exp_pos {u : ℝ} (hu : 0 < u) : 0 < s4Exp u :=
  (threeBallExponent_mem (by positivity) (by linarith) (by linarith)).1

theorem s4θ_pos {u : ℝ} (hu : 0 < u) : 0 < s4θ u := by
  have := s4Exp_pos hu; unfold s4θ; positivity

theorem s4Cap_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ s4Cap u := by
  unfold s4Cap capConst
  have : 0 ≤ volume.real (closedBall (frontCentre (u / 16)) (u / 4)) := measureReal_nonneg
  positivity

theorem s4Cf_pos {L R₀' u : ℝ} (hu : 0 < u) : 0 < s4Cf L R₀' u := by
  have : 0 ≤ patchBoundConst L R₀' (u / 8) := Real.sqrt_nonneg _
  unfold s4Cf; positivity

theorem one_le_s4Cf {L R₀' u : ℝ} (hu : 0 < u) : 1 ≤ s4Cf L R₀' u := by
  have : 0 ≤ patchBoundConst L R₀' (u / 8) := Real.sqrt_nonneg _
  unfold s4Cf
  have : 0 ≤ patchBoundConst L R₀' (u / 8) * (u / 8)⁻¹ ^ 3 := by positivity
  linarith

theorem s4Thr_pos {u : ℝ} (hu : 0 < u) : 0 < s4Thr u := by
  have := s4Cap_nonneg hu
  unfold s4Thr
  exact lt_min one_pos (pow_pos (lt_min (by positivity) (by positivity)) 2)

theorem s4Small_pos {L R₀' u : ℝ} (hu : 0 < u) : 0 < s4Small L R₀' u :=
  lt_min one_pos (pow_pos (div_pos (s4Thr_pos hu) (s4Cf_pos hu)) 4)

theorem s4C1_nonneg {L R₀' u : ℝ} (hu : 0 < u) : 0 ≤ s4C1 L R₀' u := by
  have h1 : 0 ≤ s4Hc u := le_max_right _ _
  have h2 := (s4Cf_pos (L := L) (R₀' := R₀') hu).le
  unfold s4C1; positivity

theorem s4C_nonneg {L R₀' u KD : ℝ} (hu : 0 < u) : 0 ≤ s4C L R₀' u KD := by
  have := s4C1_nonneg (L := L) (R₀' := R₀') hu
  unfold s4C; positivity

/-- `s4C` is polynomial in `KD`: degree `2` for `KD ≥ 1`. -/
theorem s4C_eq_of_one_le {L R₀' u KD : ℝ} (hKD : 1 ≤ KD) :
    s4C L R₀' u KD = s4C1 L R₀' u * KD ^ 2 := by
  unfold s4C; rw [max_eq_left hKD, mul_comm]

/-- The threshold facts used by the half-ball estimate. -/
theorem s4Thr_facts {u ε : ℝ} (hu : 0 < u) (h : ε ≤ s4Thr u) :
    ε ≤ 1 ∧ u / 16 + Real.sqrt ε < u / 4 ∧ (s4Cap u + 1) * Real.sqrt ε ≤ 1 := by
  have hcap := s4Cap_nonneg hu
  set m := min ((3 * u / 16) / 2) (1 / (s4Cap u + 1)) with hm_def
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  have h1 : ε ≤ 1 := h.trans (min_le_left _ _)
  have h2 : ε ≤ m ^ 2 := h.trans (min_le_right _ _)
  have hs : Real.sqrt ε ≤ m := by
    rw [show m = Real.sqrt (m ^ 2) from (Real.sqrt_sq hm0.le).symm]; exact Real.sqrt_le_sqrt h2
  refine ⟨h1, ?_, ?_⟩
  · have := min_le_left ((3 * u / 16) / 2) (1 / (s4Cap u + 1)); linarith
  · have h3 : Real.sqrt ε ≤ 1 / (s4Cap u + 1) := hs.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h3
    linarith

/-- The face-data rate: `η · patchTestConst((u/8) η^{1/4}) + 2 (u/8) η^{1/4} ≤ Cf η^{1/4}`. -/
theorem patch_rate_le_s4Cf {L R₀' u η : ℝ} (hL : 0 < L) (hu : 0 < u) (hη : 0 < η)
    (hη1 : η ≤ 1) :
    η * patchTestConst L R₀' (u / 8 * η ^ (1 / 4 : ℝ)) + 2 * (u / 8 * η ^ (1 / 4 : ℝ)) ≤
      s4Cf L R₀' u * η ^ (1 / 4 : ℝ) := by
  set c := u / 8 with hc
  have hc0 : 0 < c := by positivity
  set t := η ^ (1 / 4 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hη _
  have ht1 : t ≤ 1 := Real.rpow_le_one hη.le hη1 (by norm_num)
  have ht4 : t ^ 4 = η := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hη.le]; norm_num
  have hr : 0 < c * t := mul_pos hc0 ht0
  have hrc : c * t ≤ c := by nlinarith
  have hP := patchTestConst_le (R₀ := R₀') hL hr hrc
  set P := patchBoundConst L R₀' c
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have e : η * (P * (c * t)⁻¹ ^ 3) = P * c⁻¹ ^ 3 * t := by
    rw [← ht4, mul_inv, mul_pow]
    field_simp
  have h1 : η * patchTestConst L R₀' (c * t) ≤ P * c⁻¹ ^ 3 * t := by
    rw [← e]; exact mul_le_mul_of_nonneg_left hP hη.le
  unfold s4Cf
  rw [← hc]
  nlinarith

/-! ## The unit case -/

/-- Weak → pointwise on the face square of half-side `3u/8` for a unit `C²` bound. -/
theorem abs_face_le_unit {D : R3 → ℝ} (hD : ContDiff ℝ ∞ D) {L R₀' u η : ℝ} {q : R3}
    (hL : 0 < L) (hu : 0 < u) (hq1 : |q 1| + 2 * u < L / 2) (hq2 : |q 2| + 2 * u < L / 2)
    (hR₀' : R₀' < L / 2)
    (hbd : ∀ x : R3, |x 0 - L / 2| < u → |x 1 - q 1| < u → |x 2 - q 2| < u →
      ∀ k ≤ 2, ‖iteratedFDeriv ℝ k D x‖ ≤ 1)
    (hweak : ∀ (y₀ : ℝ × ℝ) (r : ℝ), 0 < r → r ≤ u / 8 → |y₀.1 - q 1| ≤ u / 2 →
      |y₀.2 - q 2| ≤ u / 2 →
      |∫ y in boxCube 2 L, patchTest L R₀' y₀ r (boxPoint b3 0 (L / 2) y) *
        D (boxPoint b3 0 (L / 2) y)| ≤ η * patchTestConst L R₀' r)
    (hη : 0 < η) (hη1 : η ≤ 1) (y₀ : ℝ × ℝ) (h1 : |y₀.1 - q 1| ≤ 3 * u / 8)
    (h2 : |y₀.2 - q 2| ≤ 3 * u / 8) :
    |D (faceAt L y₀)| ≤ s4Cf L R₀' u * η ^ (1 / 4 : ℝ) := by
  set t := η ^ (1 / 4 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hη _
  have ht1 : t ≤ 1 := Real.rpow_le_one hη.le hη1 (by norm_num)
  set r := u / 8 * t with hr_def
  have hr : 0 < r := mul_pos (by positivity) ht0
  have hru : r ≤ u / 8 := by rw [hr_def]; nlinarith
  have a1 := abs_sub_abs_le_abs_sub y₀.1 (q 1)
  have a2 := abs_sub_abs_le_abs_sub y₀.2 (q 2)
  have hη' := hweak y₀ r hr hru (by linarith) (by linarith)
  have hball : ∀ x ∈ ball (faceAt L y₀) (3 * r), ‖fderiv ℝ D x‖ ≤ 1 := fun x hx => by
    have d0 := abs_coord_le_dist x (faceAt L y₀) 0
    have d1 := abs_coord_le_dist x (faceAt L y₀) 1
    have d2 := abs_coord_le_dist x (faceAt L y₀) 2
    have f0 : faceAt L y₀ 0 = L / 2 := by simp [faceAt]
    have f1 : faceAt L y₀ 1 = y₀.1 := by simp [faceAt]
    have f2 : faceAt L y₀ 2 = y₀.2 := by simp [faceAt]
    rw [f0] at d0; rw [f1] at d1; rw [f2] at d2
    have hx' := mem_ball.1 hx
    have b1 : |x 1 - q 1| ≤ |x 1 - y₀.1| + |y₀.1 - q 1| := abs_sub_le _ _ _
    have b2 : |x 2 - q 2| ≤ |x 2 - y₀.2| + |y₀.2 - q 2| := abs_sub_le _ _ _
    have := hbd x (by linarith) (by linarith) (by linarith) 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at this
  have hLip : ∀ y : ℝ × ℝ, |y.1 - y₀.1| ≤ r → |y.2 - y₀.2| ≤ r →
      |D (faceAt L y) - D (faceAt L y₀)| ≤ 2 * r := fun y e1 e2 => by
    have hd : ‖faceAt L y₀ - faceAt L y‖ ≤ 2 * r := by
      refine (norm_le_two_supNorm3 _).trans ?_
      have : supNorm3 (faceAt L y₀ - faceAt L y) ≤ r := by
        unfold supNorm3
        simp only [PiLp.sub_apply, faceAt]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, sub_self, abs_zero]
        refine max_le hr.le (max_le ?_ ?_)
        · rw [abs_sub_comm]; simpa using e1
        · rw [abs_sub_comm]; simpa using e2
      linarith
    have hyb : faceAt L y ∈ ball (faceAt L y₀) (3 * r) := by
      rw [mem_ball, dist_comm, dist_eq_norm]; linarith
    have := abs_sub_le_of_fderiv_le hD hball (mem_ball_self (by positivity)) hyb
    rw [abs_sub_comm]
    exact this.trans (by linarith)
  have b1 : |y₀.1| < L / 2 - r := by linarith
  have b2 : |y₀.2| < L / 2 - r := by linarith
  have hf := abs_face_le_of_patch hD.continuous hR₀' hr
    (by have := (abs_lt.1 b1).1; linarith) (by have := (abs_lt.1 b1).2; linarith)
    (by have := (abs_lt.1 b2).1; linarith) (by have := (abs_lt.1 b2).2; linarith) hLip hη'
  have hrate := patch_rate_le_s4Cf (R₀' := R₀') hL hu hη hη1
  rw [← ht, ← hr_def] at hrate
  linarith

/-- **The unit case.** The localized face-to-ball step for a `C²` bound `1`. -/
theorem ballL2_small_unit {D : R3 → ℝ} (hD : ContDiff ℝ ∞ D) {L R₀' u η : ℝ} {q : R3}
    (hL : 0 < L) (hu : 0 < u) (hq0 : q 0 = L / 2) (hq1 : |q 1| + 2 * u < L / 2)
    (hq2 : |q 2| + 2 * u < L / 2) (hR₀' : R₀' < L / 2)
    (hΔ : ∀ x : R3, |x 0 - L / 2| < u → |x 1 - q 1| < u → |x 2 - q 2| < u → Δ D x = 0)
    (hbd : ∀ x : R3, |x 0 - L / 2| < u → |x 1 - q 1| < u → |x 2 - q 2| < u →
      ∀ k ≤ 2, ‖iteratedFDeriv ℝ k D x‖ ≤ 1)
    (hpd : ∀ x : R3, x 0 = L / 2 → |x 1 - q 1| < u → |x 2 - q 2| < u →
      fderiv ℝ D x (EuclideanSpace.single 0 1) = 0)
    (hweak : ∀ (y₀ : ℝ × ℝ) (r : ℝ), 0 < r → r ≤ u / 8 → |y₀.1 - q 1| ≤ u / 2 →
      |y₀.2 - q 2| ≤ u / 2 →
      |∫ y in boxCube 2 L, patchTest L R₀' y₀ r (boxPoint b3 0 (L / 2) y) *
        D (boxPoint b3 0 (L / 2) y)| ≤ η * patchTestConst L R₀' r)
    (hη : 0 < η) (hsm : η ≤ s4Small L R₀' u) :
    ∫ x in closedBall (q - (u / 8) • EuclideanSpace.single 0 1) (u / 80), D x ^ 2 ≤
      s4C1 L R₀' u * η ^ s4θ u := by
  have hη1 : η ≤ 1 := hsm.trans (min_le_left _ _)
  have hCf := s4Cf_pos (L := L) (R₀' := R₀') hu
  have hThr := s4Thr_pos hu
  set t := η ^ (1 / 4 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hη _
  set ε' := s4Cf L R₀' u * t with hε'_def
  have hε'0 : 0 < ε' := mul_pos hCf ht0
  have htle : t ≤ s4Thr u / s4Cf L R₀' u := by
    have h4 : η ≤ (s4Thr u / s4Cf L R₀' u) ^ 4 := hsm.trans (min_le_right _ _)
    have := Real.rpow_le_rpow hη.le h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hThr hCf).le,
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at this
  have hε'thr : ε' ≤ s4Thr u := by
    rw [hε'_def]
    have := mul_le_mul_of_nonneg_left htle hCf.le
    rwa [mul_div_cancel₀ _ hCf.ne'] at this
  obtain ⟨hε'1, hdr, hsmall⟩ := s4Thr_facts hu hε'thr
  set v : R3 := WithLp.toLp 2 ![0, q 1, q 2] with hv
  have hv0 : ∀ x : R3, (v + x) 0 = x 0 := fun x => by simp [hv]
  have hv1 : ∀ x : R3, (v + x) 1 = q 1 + x 1 := fun x => by simp [hv]
  have hv2 : ∀ x : R3, (v + x) 2 = q 2 + x 2 := fun x => by simp [hv]
  set D' : R3 → ℝ := fun x => D (v + x) with hD'
  have hD'c : ContDiff ℝ ∞ D' := hD.comp (contDiff_const.add contDiff_id)
  have hF := front_ball_holder_local (L := L) (U := D') hD'c (R := u / 2) (d := u / 16)
    (r₂ := u / 4) (r₃ := 3 * u / 8) (ρ := u / 5) (ε := ε') (K := 1)
    (fun x h1 h2 h3 h4 => by
      rw [hD', laplacian_comp_add_left]
      exact hΔ _ (by rw [hv0, abs_lt]; constructor <;> linarith)
        (by rw [hv1, add_sub_cancel_left]; linarith)
        (by rw [hv2, add_sub_cancel_left]; linarith))
    (fun x hx0 hx1 hx2 => by
      have hface' : v + x = faceAt L (q 1 + x 1, q 2 + x 2) := by
        ext i; fin_cases i <;> simp [hv, faceAt, hx0]
      refine ⟨?_, ?_⟩
      · change |D (v + x)| ≤ ε'
        rw [hface']
        exact abs_face_le_unit hD hL hu hq1 hq2 hR₀' hbd hweak hη hη1 _
          (by simpa using hx1) (by simpa using hx2)
      · rw [hD', fderiv_comp_add_left, hpd _ (by rw [hv0]; exact hx0)
          (by rw [hv1, add_sub_cancel_left]; linarith)
          (by rw [hv2, add_sub_cancel_left]; linarith), abs_zero]
        exact hε'0.le)
    (fun x h1 h2 h3 h4 k hk => by
      rw [hD', iteratedFDeriv_comp_add_left]
      exact hbd _ (by rw [hv0, abs_lt]; constructor <;> linarith)
        (by rw [hv1, add_sub_cancel_left]; linarith)
        (by rw [hv2, add_sub_cancel_left]; linarith) k hk)
    (by positivity) hdr (by linarith) (by linarith) (by positivity) (by linarith) hε'0 hε'1
    zero_le_one (by unfold s4Cap at hsmall; exact hsmall)
    (x₀ := frontPoint (L / 2 - u / 8)) (ρf := u / 80)
    (fun x hx => by
      have h := abs_coord_le_dist x (frontPoint (L / 2 - u / 8)) 0
      simp only [frontPoint] at h
      have hx' := mem_closedBall.1 hx
      refine ⟨by
        have := (abs_le.1 (h.trans hx')).2
        simp at this; linarith, ?_⟩
      rw [← slabChart_symm_frontPoint L (u / 16), (slabChart L).symm.dist_eq]
      refine (dist_triangle x (frontPoint (L / 2 - u / 8)) _).trans ?_
      rw [dist_frontPoint, abs_of_nonpos (by linarith)]
      linarith)
  -- the rate
  have hHc : faceHolderConst 2 (u / 16) (u / 4) (3 * u / 8) (u / 5) (1 * (3 * u / 8 + 1))
      ((1 * (3 * u / 8 + 1)) ^ 2 * volume.real (closedBall (frontCentre (u / 16)) (3 * u / 8)))
      (volume.real (closedBall (frontCentre (u / 16)) (u / 4))) ≤ s4Hc u := le_max_left _ _
  have hrate : ε' ^ (s4Exp u / 2) = s4Cf L R₀' u ^ (s4Exp u / 2) * η ^ s4θ u := by
    rw [hε'_def, Real.mul_rpow hCf.le ht0.le, ht, ← Real.rpow_mul hη.le, s4θ]
    congr 2; ring
  have hF' : ∫ x in closedBall (frontPoint (L / 2 - u / 8)) (u / 80), D' x ^ 2 ≤
      s4C1 L R₀' u * η ^ s4θ u := by
    refine hF.trans ?_
    rw [show threeBallExponent (u / 16) (u / 4) (3 * u / 8) = s4Exp u from rfl, hrate, s4C1,
      mul_assoc]
    exact mul_le_mul_of_nonneg_right hHc (by positivity)
  set a : R3 := v + frontPoint (L / 2 - u / 8) with ha
  have ha_eq : q - (u / 8) • EuclideanSpace.single 0 1 = a := by
    ext i; fin_cases i <;> simp [ha, hv, frontPoint, hq0]
  rw [ha_eq, setIntegral_closedBall_translate (fun y => D y ^ 2) a]
  rw [setIntegral_closedBall_translate (fun y => D' y ^ 2)] at hF'
  simpa [hD', ha, add_assoc] using hF'

/-! ## The general case -/

/-- **Face data on a patch box gives a small ball (S4d).** `D` is smooth, harmonic and
`C²`-bounded by `KD` on the box `|x₀ - L/2|, |x₁ - q₁|, |x₂ - q₂| < u` at a face point `q`, has
`∂₀ D = 0` on the face part of the box, and its face integrals against the patch tests of radius
`r ≤ u/8` centred within `u/2` of `q` are at most `η · patchTestConst L R₀' r`. For
`0 < η ≤ s4Small L R₀' u`, the `L²` mass of `D` on the ball of radius `u/80` at depth `u/8` below
`q` is at most `s4C L R₀' u KD · η^{s4θ u}`, with `s4C = (max KD 1)² · s4C1 L R₀' u`
(`s4C_eq_of_one_le`); neither `s4Small` nor `s4θ` depends on `KD`. -/
theorem ballL2_small_of_face_patch {D : R3 → ℝ} (hD : ContDiff ℝ ∞ D) {L R₀' u KD η : ℝ}
    {q : R3} (hL : 0 < L) (hu : 0 < u) (hq0 : q 0 = L / 2) (hq1 : |q 1| + 2 * u < L / 2)
    (hq2 : |q 2| + 2 * u < L / 2) (hR₀' : R₀' < L / 2) (hKD : 0 < KD)
    (hΔ : ∀ x : R3, |x 0 - L / 2| < u → |x 1 - q 1| < u → |x 2 - q 2| < u → Δ D x = 0)
    (hbd : ∀ x : R3, |x 0 - L / 2| < u → |x 1 - q 1| < u → |x 2 - q 2| < u →
      ∀ k ≤ 2, ‖iteratedFDeriv ℝ k D x‖ ≤ KD)
    (hpd : ∀ x : R3, x 0 = L / 2 → |x 1 - q 1| < u → |x 2 - q 2| < u →
      fderiv ℝ D x (EuclideanSpace.single 0 1) = 0)
    (hweak : ∀ (y₀ : ℝ × ℝ) (r : ℝ), 0 < r → r ≤ u / 8 → |y₀.1 - q 1| ≤ u / 2 →
      |y₀.2 - q 2| ≤ u / 2 →
      |∫ y in boxCube 2 L, patchTest L R₀' y₀ r (boxPoint b3 0 (L / 2) y) *
        D (boxPoint b3 0 (L / 2) y)| ≤ η * patchTestConst L R₀' r)
    (hη : 0 < η) (hsm : η ≤ s4Small L R₀' u) :
    ∫ x in closedBall (q - (u / 8) • EuclideanSpace.single 0 1) (u / 80), D x ^ 2 ≤
      s4C L R₀' u KD * η ^ s4θ u := by
  set m := max KD 1 with hm
  have hm1 : 1 ≤ m := le_max_right _ _
  have hm0 : 0 < m := by linarith
  have hKm : KD ≤ m := le_max_left _ _
  set Dn : R3 → ℝ := m⁻¹ • D with hDn
  have hDnc : ContDiff ℝ ∞ Dn := hD.const_smul m⁻¹
  have hDd : Differentiable ℝ D := hD.differentiable (by simp)
  have hDnx : ∀ x, Dn x = m⁻¹ * D x := fun x => by simp [hDn]
  have hDnbd : ∀ x : R3, |x 0 - L / 2| < u → |x 1 - q 1| < u → |x 2 - q 2| < u →
      ∀ k ≤ 2, ‖iteratedFDeriv ℝ k Dn x‖ ≤ 1 := fun x h0 h1 h2 k hk => by
    rw [hDn, iteratedFDeriv_const_smul_apply ((hD.of_le (by simp)).contDiffAt), norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hm0, inv_mul_le_iff₀ hm0, mul_one]
    exact (hbd x h0 h1 h2 k hk).trans hKm
  have hDnΔ : ∀ x : R3, |x 0 - L / 2| < u → |x 1 - q 1| < u → |x 2 - q 2| < u →
      Δ Dn x = 0 := fun x h0 h1 h2 => by
    rw [hDn, _root_.InnerProductSpace.laplacian_smul _ ((hD.of_le (by simp)).contDiffAt),
      hΔ x h0 h1 h2, smul_zero]
  have hDnpd : ∀ x : R3, x 0 = L / 2 → |x 1 - q 1| < u → |x 2 - q 2| < u →
      fderiv ℝ Dn x (EuclideanSpace.single 0 1) = 0 := fun x h0 h1 h2 => by
    rw [hDn, fderiv_const_smul (hDd x)]
    simp [hpd x h0 h1 h2]
  set η' := m⁻¹ * η with hη'
  have hη'0 : 0 < η' := by positivity
  have hη'η : η' ≤ η := by
    rw [hη']; exact mul_le_of_le_one_left hη.le (inv_le_one_of_one_le₀ hm1)
  have hDnweak : ∀ (y₀ : ℝ × ℝ) (r : ℝ), 0 < r → r ≤ u / 8 → |y₀.1 - q 1| ≤ u / 2 →
      |y₀.2 - q 2| ≤ u / 2 →
      |∫ y in boxCube 2 L, patchTest L R₀' y₀ r (boxPoint b3 0 (L / 2) y) *
        Dn (boxPoint b3 0 (L / 2) y)| ≤ η' * patchTestConst L R₀' r :=
    fun y₀ r hr hru h1 h2 => by
      have e : (∫ y in boxCube 2 L, patchTest L R₀' y₀ r (boxPoint b3 0 (L / 2) y) *
          Dn (boxPoint b3 0 (L / 2) y)) = m⁻¹ * ∫ y in boxCube 2 L,
            patchTest L R₀' y₀ r (boxPoint b3 0 (L / 2) y) * D (boxPoint b3 0 (L / 2) y) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [hDnx]; ring
      rw [e, abs_mul, abs_inv, abs_of_pos hm0, hη', mul_assoc]
      exact mul_le_mul_of_nonneg_left (hweak y₀ r hr hru h1 h2) (by positivity)
  have hunit := ballL2_small_unit hDnc hL hu hq0 hq1 hq2 hR₀' hDnΔ hDnbd hDnpd hDnweak hη'0
    (hη'η.trans hsm)
  have hsq : ∀ x, D x ^ 2 = m ^ 2 * Dn x ^ 2 := fun x => by
    rw [hDnx]; field_simp
  have hC1 := s4C1_nonneg (L := L) (R₀' := R₀') hu
  have hθ := (s4θ_pos hu).le
  calc ∫ x in closedBall (q - (u / 8) • EuclideanSpace.single 0 1) (u / 80), D x ^ 2
      = m ^ 2 * ∫ x in closedBall (q - (u / 8) • EuclideanSpace.single 0 1) (u / 80),
          Dn x ^ 2 := by
        simp only [hsq]; rw [integral_const_mul]
    _ ≤ m ^ 2 * (s4C1 L R₀' u * η' ^ s4θ u) := mul_le_mul_of_nonneg_left hunit (by positivity)
    _ ≤ m ^ 2 * (s4C1 L R₀' u * η ^ s4θ u) := by
        gcongr
    _ = s4C L R₀' u KD * η ^ s4θ u := by unfold s4C; ring

end MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D

end

end
