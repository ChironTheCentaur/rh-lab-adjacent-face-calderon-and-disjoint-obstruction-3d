/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SlabFacePairing3D

/-!
# A sup bound for the face normal derivative of a harmonic `H¹₀` function (AH106a, piece P4b-1)

For a weakly harmonic `w ∈ H¹₀(Q_L)` near the face `x 0 = L/2`, the front-slab series of
`slab_harmonic_front_series_rep_explicit` (`SlabSeriesSmoothRep3D`) has coefficients
`|A| ≤ C_A e^{-(3/4) μ (L/2 - R₀)}` with
`C_A = slabCoeffConst L R₀ ‖w‖_{L²}`. This file bounds the face normal derivative
`slabFaceNormal L A` uniformly on the face by `C_A` times an explicit constant, and so bounds the
patch pairing of `w` against a separable test by `K ‖w‖_{L²} ∫ |η₁ η₂|`.

## Results

* `abs_slabFaceNormal_le`: `|∂₀ w (L/2, y)| ≤ faceNormalConst L R₀ · C_A` for all `y`.
* `abs_pairing_sep_le`: `|B₁(w, χ η₁ η₂)| ≤ faceNormalConst L R₀ · C_A · ∫ |η₁ η₂|`.
* `abs_pairing_sep_le_norm`: the same with `C_A` replaced by `slabCoeffConst L R₀ ‖w‖_{L²}`, for any
  weakly harmonic `w ∈ H¹₀` near the face.

This is the "duality" input of the L¹ bound of the interior remainder (piece P4b): the face integral
of an input against the normal derivative of a dual solution is at most `‖input‖_{L¹}` times a
multiple of the dual solution's norm.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.FaceNormalBound3D

open MeasureTheory Filter Topology Real
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
open MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D
open MathlibExt.Analysis.Scattering.SlabFacePairing3D

/-- The decay rate of the normal-derivative coefficients. -/
def faceRate (L R₀ : ℝ) : ℝ := (L / 2 - R₀) * Real.pi / (2 * Real.sqrt 2 * L)

/-- `∑ₖ e^{-α (k+1)}`. -/
def expSum (α : ℝ) : ℝ := ∑' k : ℕ, Real.exp (-α * ((k : ℝ) + 1))

/-- The constant of `abs_slabFaceNormal_le`. -/
def faceNormalConst (L R₀ : ℝ) : ℝ :=
  (4 / (L / 2 - R₀)) * (2 / L) * expSum (faceRate L R₀) ^ 2

theorem faceRate_pos {L R₀ : ℝ} (hL : 0 < L) (hR : R₀ < L / 2) : 0 < faceRate L R₀ := by
  unfold faceRate
  have : 0 < L / 2 - R₀ := by linarith
  positivity

theorem expSum_nonneg (α : ℝ) : 0 ≤ expSum α :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

theorem faceNormalConst_nonneg {L R₀ : ℝ} (hL : 0 < L) (hR : R₀ < L / 2) :
    0 ≤ faceNormalConst L R₀ := by
  unfold faceNormalConst
  have : 0 < L / 2 - R₀ := by linarith
  have := expSum_nonneg (faceRate L R₀)
  positivity

/-- A series bounded termwise by a summable series. -/
theorem abs_tsum_le_of_le {a b : ℕ → ℝ} (hb : Summable b) (hab : ∀ n, |a n| ≤ b n) :
    |∑' n, a n| ≤ ∑' n, b n := by
  have ha : Summable fun n => ‖a n‖ := hb.of_nonneg_of_le (fun n => norm_nonneg _) hab
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm ha).trans (ha.tsum_le_tsum hab hb)

/-- Decay of the normal-derivative coefficients `μ A`. -/
theorem abs_eig_mul_coeff_le {L R₀ C_A : ℝ} (hL : 0 < L) (hR : R₀ < L / 2) {A : ℕ → ℕ → ℝ}
    (hA : ∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤
      C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * (L / 2 - R₀))) (n₁ n₂ : ℕ) :
    |-slabModeEig L n₁ n₂ * A n₁ n₂| ≤ C_A * (4 / (L / 2 - R₀)) *
      (Real.exp (-faceRate L R₀ * ((n₁ : ℝ) + 1)) *
        Real.exp (-faceRate L R₀ * ((n₂ : ℝ) + 1))) := by
  set δ := L / 2 - R₀ with hδdef
  have hδ : 0 < δ := by linarith
  set μ := slabModeEig L n₁ n₂
  have hμ_pos : 0 < μ := slabModeEig_pos hL n₁ n₂
  have hCA : 0 ≤ C_A := by
    have h0 := hA 0 0
    have he := Real.exp_pos (-(3 / 4) * slabModeEig L 0 0 * δ)
    nlinarith [abs_nonneg (A 0 0)]
  have hμ_exp : μ ≤ (4 / δ) * Real.exp ((1 / 4) * μ * δ) := by
    have hlin : (1 / 4) * μ * δ ≤ Real.exp ((1 / 4) * μ * δ) := by
      linarith [Real.add_one_le_exp ((1 / 4) * μ * δ)]
    have hmul : (1 / 4) * δ * ((4 / δ) * Real.exp ((1 / 4) * μ * δ)) =
        Real.exp ((1 / 4) * μ * δ) := by field_simp
    nlinarith
  have hexp_ge : (1 / 2) * μ * δ ≥ faceRate L R₀ * ((n₁ : ℝ) + 1) +
      faceRate L R₀ * ((n₂ : ℝ) + 1) := by
    have hge := slabModeEig_ge_sum hL n₁ n₂
    have hid : faceRate L R₀ * ((n₁ : ℝ) + 1) + faceRate L R₀ * ((n₂ : ℝ) + 1) =
        (1 / 2) * ((Real.pi * ((n₁ : ℝ) + 1) / L + Real.pi * ((n₂ : ℝ) + 1) / L) /
          Real.sqrt 2) * δ := by
      unfold faceRate
      rw [← hδdef]
      field_simp
    rw [hid]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hge (by norm_num : (0 : ℝ) ≤ 1 / 2)) hδ.le
  rw [abs_mul, abs_neg, abs_of_pos hμ_pos, ← Real.exp_add]
  calc μ * |A n₁ n₂|
      ≤ ((4 / δ) * Real.exp ((1 / 4) * μ * δ)) * (C_A * Real.exp (-(3 / 4) * μ * δ)) :=
        mul_le_mul hμ_exp (hA n₁ n₂) (abs_nonneg _) (by positivity)
    _ = C_A * (4 / δ) * Real.exp (-(1 / 2) * μ * δ) := by
        rw [show C_A * (4 / δ) * Real.exp (-(1 / 2) * μ * δ) =
          (4 / δ) * C_A * (Real.exp ((1 / 4) * μ * δ) * Real.exp (-(3 / 4) * μ * δ)) by
            rw [← Real.exp_add]; ring_nf]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
        (mul_nonneg hCA (by positivity))

/-- **Sup bound of the face normal derivative.** -/
theorem abs_slabFaceNormal_le {L R₀ C_A : ℝ} (hL : 0 < L) (hR : R₀ < L / 2) {A : ℕ → ℕ → ℝ}
    (hA : ∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤
      C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * (L / 2 - R₀))) (y₁ y₂ : ℝ) :
    |slabFaceNormal L A y₁ y₂| ≤ faceNormalConst L R₀ * C_A := by
  set α := faceRate L R₀
  have hα := faceRate_pos hL hR
  have hS := summable_exp_neg_nat_succ hα
  have hδ : 0 < L / 2 - R₀ := by linarith
  set K := C_A * (4 / (L / 2 - R₀)) with hK
  have hCA : 0 ≤ C_A := by
    have h0 := hA 0 0
    have he := Real.exp_pos (-(3 / 4) * slabModeEig L 0 0 * (L / 2 - R₀))
    nlinarith [abs_nonneg (A 0 0)]
  have hK0 : 0 ≤ K := by positivity
  have hs : 0 ≤ Real.sqrt (2 / L) := Real.sqrt_nonneg _
  -- inner sums
  have hin : ∀ n₁ : ℕ, |∑' n₂ : ℕ, (-slabModeEig L n₁ n₂ * A n₁ n₂) * sineMode1D L n₂ y₂| ≤
      K * Real.sqrt (2 / L) * expSum α * Real.exp (-α * ((n₁ : ℝ) + 1)) := fun n₁ => by
    have hb : Summable fun n₂ : ℕ => K * Real.sqrt (2 / L) *
        Real.exp (-α * ((n₁ : ℝ) + 1)) * Real.exp (-α * ((n₂ : ℝ) + 1)) := hS.mul_left _
    refine (abs_tsum_le_of_le hb fun n₂ => ?_).trans_eq ?_
    · rw [abs_mul]
      calc _ ≤ K * (Real.exp (-α * ((n₁ : ℝ) + 1)) * Real.exp (-α * ((n₂ : ℝ) + 1))) *
            Real.sqrt (2 / L) :=
          mul_le_mul (abs_eig_mul_coeff_le hL hR hA n₁ n₂) (abs_sineMode1D_le n₂ y₂)
            (abs_nonneg _) (mul_nonneg hK0 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
        _ = _ := by ring
    · rw [tsum_mul_left]; unfold expSum; ring
  have hb : Summable fun n₁ : ℕ => K * Real.sqrt (2 / L) * expSum α * Real.sqrt (2 / L) *
      Real.exp (-α * ((n₁ : ℝ) + 1)) := hS.mul_left _
  unfold slabFaceNormal
  refine (abs_tsum_le_of_le hb fun n₁ => ?_).trans_eq ?_
  · rw [abs_mul]
    calc _ ≤ K * Real.sqrt (2 / L) * expSum α * Real.exp (-α * ((n₁ : ℝ) + 1)) *
          Real.sqrt (2 / L) :=
        mul_le_mul (hin n₁) (abs_sineMode1D_le n₁ y₁) (abs_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg hK0 hs) (expSum_nonneg α)) (Real.exp_pos _).le)
      _ = _ := by ring
  · rw [tsum_mul_left]
    have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
      Real.mul_self_sqrt (by positivity)
    unfold faceNormalConst
    change K * √(2 / L) * expSum α * √(2 / L) * expSum α = _
    rw [hK]
    calc _ = C_A * (4 / (L / 2 - R₀)) * (√(2 / L) * √(2 / L)) * expSum α ^ 2 := by ring
      _ = _ := by rw [hsq]; ring

/-- **The patch pairing against a separable test is bounded by the `L¹` norm of the test on the
face.** -/
theorem abs_pairing_sep_le {L R₀ a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L)
    (hR₀_lo : -L / 2 ≤ R₀) (hR₀_hi : R₀ < L / 2)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL) {A : ℕ → ℕ → ℝ} {C_A : ℝ} (hCA_nn : 0 ≤ C_A)
    (hA_decay : ∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤
      C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * (L / 2 - R₀)))
    (hS1_rep : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | (R₀ + L / 2) / 2 < x 0})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = ∑' n₁ : ℕ, (∑' n₂ : ℕ,
          A n₁ n₂ * Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - x 0)) *
            sineMode1D L n₂ (x 2)) * sineMode1D L n₁ (x 1))
    {χ η₁ η₂ : ℝ → ℝ} (hχ_cd : ContDiff ℝ 2 χ) (hη₁ : ContDiff ℝ 2 η₁) (hη₂ : ContDiff ℝ 2 η₂)
    (hχ_zero : ∀ t, t ≤ (R₀ + L / 2) / 2 → χ t = 0) (hχ_one : χ (L / 2) = 1)
    (hη₁_0 : ∀ t, t ≤ a₁ ∨ b₁ ≤ t → η₁ t = 0) (hη₂_0 : ∀ t, t ≤ a₂ ∨ b₂ ≤ t → η₂ t = 0) :
    |h1AnisoBilin L (fun _ => 1) w (embH1 L hL
        (fun x : R3 => χ (x 0) * η₁ (x 1) * η₂ (x 2))
        ((((hχ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
          (hη₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
          (hη₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)).of_le
            (by norm_num)))| ≤
      faceNormalConst L R₀ * C_A *
        ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2), |η₁ y.1 * η₂ y.2| := by
  rw [h1AnisoBilin_patch_eq_face_integral hL hR₀_lo hR₀_hi ha₁ h1 hb₁ ha₂ h2 hb₂ hw hCA_nn
    hA_decay hS1_rep hχ_cd hη₁ hη₂ hχ_zero hχ_one hη₁_0 hη₂_0]
  set S := Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2)
  have hK : 0 ≤ faceNormalConst L R₀ * C_A := mul_nonneg (faceNormalConst_nonneg hL hR₀_hi) hCA_nn
  have hcont : Continuous fun y : ℝ × ℝ => |η₁ y.1 * η₂ y.2| :=
    ((hη₁.continuous.comp continuous_fst).mul (hη₂.continuous.comp continuous_snd)).abs
  have hint : IntegrableOn (fun y : ℝ × ℝ => |η₁ y.1 * η₂ y.2|) S := by
    refine (hcont.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := -L / 2) (b := L / 2)).prod
        (isCompact_Icc (a := -L / 2) (b := L / 2)))).mono_set ?_
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hint.const_mul _)
    (ae_of_all _ fun y => ?_)
  simp only
  rw [mul_assoc, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_slabFaceNormal_le hL hR₀_hi hA_decay y.1 y.2)
    (abs_nonneg _)

/-- **The same with the norm of `w`.** For a weakly harmonic `w ∈ H¹₀` near the face `x 0 = L/2`,
`|B₁(w, χ η₁ η₂)| ≤ faceNormalConst · slabCoeffConst · ‖w‖_{L²} · ∫ |η₁ η₂|`. -/
theorem abs_pairing_sep_le_norm {L R₀ a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L)
    (hR₀_lo : -L / 2 ≤ R₀) (hR₀_hi : R₀ < L / 2)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hharm : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
      (∀ x : R3, x 0 ≤ R₀ → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0)
    {χ η₁ η₂ : ℝ → ℝ} (hχ_cd : ContDiff ℝ 2 χ) (hη₁ : ContDiff ℝ 2 η₁) (hη₂ : ContDiff ℝ 2 η₂)
    (hχ_zero : ∀ t, t ≤ (R₀ + L / 2) / 2 → χ t = 0) (hχ_one : χ (L / 2) = 1)
    (hη₁_0 : ∀ t, t ≤ a₁ ∨ b₁ ≤ t → η₁ t = 0) (hη₂_0 : ∀ t, t ≤ a₂ ∨ b₂ ≤ t → η₂ t = 0) :
    |h1AnisoBilin L (fun _ => 1) w (embH1 L hL
        (fun x : R3 => χ (x 0) * η₁ (x 1) * η₂ (x 2))
        ((((hχ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
          (hη₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
          (hη₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)).of_le
            (by norm_num)))| ≤
      faceNormalConst L R₀ * (slabCoeffConst L R₀ * ‖h1ValLp L w‖) *
        ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2), |η₁ y.1 * η₂ y.2| := by
  obtain ⟨A, hC0, hdec, hser⟩ :=
    slab_harmonic_front_series_rep_explicit hL hR₀_lo hR₀_hi hw hharm
  exact abs_pairing_sep_le hL hR₀_lo hR₀_hi ha₁ h1 hb₁ ha₂ h2 hb₂ hw hC0 hdec hser hχ_cd hη₁ hη₂
    hχ_zero hχ_one hη₁_0 hη₂_0

end MathlibExt.Analysis.Scattering.FaceNormalBound3D
