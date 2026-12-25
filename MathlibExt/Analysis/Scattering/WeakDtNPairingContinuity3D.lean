/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module
public import MathlibExt.Analysis.Scattering.PartialDataSingleFaceShellDtN3D

/-!
# Continuity of the weak DtN pairing in `H¹(Q_L)` (AH106a adjacent-face Calderón, piece P2b, step d')

The weak conormal Dirichlet-to-Neumann pairing `⟨Λ_A g, h⟩ = B_A(u_g, h)` of
`BoxSobolevH1DtN3D` is a bounded bilinear form on `H¹(Q_L)`:

* `weakAnisoDtNPairing_sub_left`, `weakAnisoDtNPairing_sub_right`: linearity;
* `abs_weakAnisoDtNPairing_le`: `|⟨Λ_A g, h⟩| ≤ C_max (C_max / c_min) ‖g‖ ‖h‖`;
* `tendsto_weakAnisoDtNPairing`: `gₙ → g`, `hₙ → h` in `H¹` imply
  `⟨Λ_A gₙ, hₙ⟩ → ⟨Λ_A g, h⟩`.

This is what lets an exact harmonic lift of approximate data (the edge Poisson integral of
`EdgePoissonIntegral3D`) compute the pairing of the limit data.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.WeakDtNPairingContinuity3D

open MeasureTheory Filter Topology
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceShellDtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D

variable {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {A : AnisoMatR 3}
  (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j)) (hE : IsAnisoElliptic c_min C_max A)

theorem sqrt_h1GradNormSq_le_norm (u : H1Box3 L) : Real.sqrt (h1GradNormSq L u) ≤ ‖u‖ := by
  have hsq : h1GradNormSq L u ≤ ‖u‖ ^ 2 := by
    rw [h1_norm_sq_eq]; unfold h1ValNormSq; linarith [sq_nonneg ‖h1ValLp L u‖]
  simpa [Real.sqrt_sq (norm_nonneg u)] using Real.sqrt_le_sqrt hsq

include hc_min hE in
theorem cmax_nonneg : 0 ≤ C_max := by
  have h1 := ((hE 0).2 ![1, 0, 0]).1; have h2 := ((hE 0).2 ![1, 0, 0]).2
  simp [Fin.sum_univ_three] at h1 h2; linarith

theorem weakAnisoDtNPairing_sub_left (g₁ g₂ h : H1Box3 L) :
    weakAnisoDtNPairing hL hc_min hA hE (g₁ - g₂) h =
      weakAnisoDtNPairing hL hc_min hA hE g₁ h - weakAnisoDtNPairing hL hc_min hA hE g₂ h := by
  unfold weakAnisoDtNPairing
  rw [weakAnisoDirichletLift_sub hL hc_min hA hE, h1AnisoBilin_sub_left hc_min hA hE]

theorem weakAnisoDtNPairing_sub_right (g h₁ h₂ : H1Box3 L) :
    weakAnisoDtNPairing hL hc_min hA hE g (h₁ - h₂) =
      weakAnisoDtNPairing hL hc_min hA hE g h₁ - weakAnisoDtNPairing hL hc_min hA hE g h₂ := by
  unfold weakAnisoDtNPairing
  rw [h1AnisoBilin_sub_right hc_min hA hE]

/-- **Boundedness of the weak DtN pairing** on `H¹(Q_L)`. -/
theorem abs_weakAnisoDtNPairing_le (g h : H1Box3 L) :
    |weakAnisoDtNPairing hL hc_min hA hE g h| ≤ C_max * (C_max / c_min) * ‖g‖ * ‖h‖ := by
  have hC := cmax_nonneg hc_min hE
  have hq : 0 ≤ C_max / c_min := div_nonneg hC hc_min.le
  unfold weakAnisoDtNPairing
  refine (abs_h1AnisoBilin_le hc_min hA hE _ _).trans ?_
  have h1 := (weakAnisoDirichletLift_grad_le hL hc_min hA hE g).trans
    (mul_le_mul_of_nonneg_left (sqrt_h1GradNormSq_le_norm g) hq)
  have h2 := sqrt_h1GradNormSq_le_norm h
  calc C_max * Real.sqrt (h1GradNormSq L (weakAnisoDirichletLift hL hc_min hA hE g)) *
        Real.sqrt (h1GradNormSq L h)
      ≤ C_max * (C_max / c_min * ‖g‖) * ‖h‖ := by
        gcongr
    _ = C_max * (C_max / c_min) * ‖g‖ * ‖h‖ := by ring

/-- **Continuity of the weak DtN pairing** in both arguments. -/
theorem tendsto_weakAnisoDtNPairing {ι : Type*} {l : Filter ι} {g : ι → H1Box3 L}
    {h : ι → H1Box3 L} {g₀ h₀ : H1Box3 L} (hg : Tendsto g l (𝓝 g₀))
    (hh : Tendsto h l (𝓝 h₀)) :
    Tendsto (fun i => weakAnisoDtNPairing hL hc_min hA hE (g i) (h i)) l
      (𝓝 (weakAnisoDtNPairing hL hc_min hA hE g₀ h₀)) := by
  set K := C_max * (C_max / c_min)
  have hK : 0 ≤ K := mul_nonneg (cmax_nonneg hc_min hE) (div_nonneg (cmax_nonneg hc_min hE) hc_min.le)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbd : ∀ i, ‖weakAnisoDtNPairing hL hc_min hA hE (g i) (h i) -
      weakAnisoDtNPairing hL hc_min hA hE g₀ h₀‖ ≤
        K * ‖g i - g₀‖ * ‖h i‖ + K * ‖g₀‖ * ‖h i - h₀‖ := by
    intro i
    have e : weakAnisoDtNPairing hL hc_min hA hE (g i) (h i) -
        weakAnisoDtNPairing hL hc_min hA hE g₀ h₀ =
        weakAnisoDtNPairing hL hc_min hA hE (g i - g₀) (h i) +
          weakAnisoDtNPairing hL hc_min hA hE g₀ (h i - h₀) := by
      rw [weakAnisoDtNPairing_sub_left, weakAnisoDtNPairing_sub_right]; ring
    rw [e, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add (abs_weakAnisoDtNPairing_le hL hc_min hA hE _ _)
      (abs_weakAnisoDtNPairing_le hL hc_min hA hE _ _))
  refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
  have hg0 : Tendsto (fun i => ‖g i - g₀‖) l (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hg
  have hh0 : Tendsto (fun i => ‖h i - h₀‖) l (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hh
  have hhn : Tendsto (fun i => ‖h i‖) l (𝓝 ‖h₀‖) := hh.norm
  have := ((hg0.const_mul K).mul hhn).add ((hh0.const_mul (K * ‖g₀‖)))
  simpa [mul_assoc] using this

end MathlibExt.Analysis.Scattering.WeakDtNPairingContinuity3D
