/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D

/-!
# Interior isolation, first half (AH106a adjacent faces, piece P4a)

Let `γ` be a conductivity that agrees with a reference conductivity `γ₀` in the layer
`{R ≤ ‖x‖_∞}` of the box (in the application `γ₀ = σ²` with `σ` the affine extension of `√γ` from
the layer). The difference of the two data is an integral over the **core** `{‖x‖_∞ < R}` only:

  `⟨Λ_γ g, h⟩ - ⟨Λ_{γ₀} g, h⟩ = ∫_{core} (γ - γ₀) ∇u⁰_h · ∇u_g`,

and so it is bounded by the core energies of the two solutions:

  `|⟨Λ_γ g, h⟩ - ⟨Λ_{γ₀} g, h⟩| ≤ (C - c) √E_core(u⁰_h) √E_core(u_g)`.

## Results

* `remainder_eq_core_integral`: the identity (from `weak_aniso_alessandrini_H1`).
* `abs_remainder_le_core_energy`: the bound (Cauchy-Schwarz in `Fin 3`, then Hölder with
  `p = q = 2`).

## What is not claimed

The second half of piece P4, `E_core(u_g) ≤ K ‖g‖²_{L¹}` for inputs `g` on a face patch, is not
here. With it, the remainder is `O(‖g‖_{L¹} ‖h‖_{L¹})`, which is what the edge asymptotics of the
assembly (piece P6) need.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D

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

/-- The core `{‖x‖_∞ < R}` of the box. -/
def core (R : ℝ) : Set R3 := {x | supNorm3 x < R}

theorem measurableSet_core (R : ℝ) : MeasurableSet (core R) :=
  (isOpen_lt continuous_supNorm3 continuous_const).measurableSet

/-- The energy of `u` in the core. -/
def coreEnergy {L : ℝ} (R : ℝ) (u : H1Box3 L) : ℝ :=
  ∫ x, (core R).indicator (fun x => ∑ j : Fin 3, h1c u j.succ x ^ 2) x ∂(μBox3 L)

theorem integrable_coreEnergy {L : ℝ} (R : ℝ) (u : H1Box3 L) :
    Integrable ((core R).indicator (fun x => ∑ j : Fin 3, h1c u j.succ x ^ 2)) (μBox3 L) := by
  refine (Integrable.indicator ?_ (measurableSet_core R))
  simpa [sq] using integrable_gradDot L u u

theorem coreEnergy_nonneg {L : ℝ} (R : ℝ) (u : H1Box3 L) : 0 ≤ coreEnergy R u :=
  integral_nonneg fun x => Set.indicator_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
    sq_nonneg _) x

theorem isoMat3_sub (γ γ₀ : R3 → ℝ) :
    (fun x => isoMat3 γ x - isoMat3 γ₀ x) = isoMat3 fun x => γ x - γ₀ x := by
  funext x
  simp [isoMat3, sub_smul]

section Remainder

variable {L R c C : ℝ} (hL : 0 < L) (hc : 0 < c) {γ γ₀ : R3 → ℝ}
  (hγ : Continuous γ) (hγ₀ : Continuous γ₀) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C)
  (hb₀ : ∀ x, c ≤ γ₀ x ∧ γ₀ x ≤ C)

/-- **The remainder lives in the core.** If `γ = γ₀` in the layer `{R ≤ ‖x‖_∞}`, the difference of
the data is the core integral of `(γ - γ₀) ∇u⁰_h · ∇u_g`. -/
theorem remainder_eq_core_integral (hagree : ∀ x, R ≤ supNorm3 x → supNorm3 x < L / 2 → γ x = γ₀ x)
    (G H : H1Box3 L) :
    weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) G H -
        weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₀) (isAnisoElliptic_isoMat3 hb₀) G H =
      ∫ x, (core R).indicator (fun x => (γ x - γ₀ x) * ∑ j : Fin 3,
          h1c (weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ₀)
            (isAnisoElliptic_isoMat3 hb₀) H) j.succ x *
          h1c (weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ)
            (isAnisoElliptic_isoMat3 hb) G) j.succ x) x ∂(μBox3 L) := by
  rw [weak_aniso_alessandrini_H1, isoMat3_sub, bilin_iso_eq]
  refine integral_congr_ae ?_
  filter_upwards [ae_supNorm3_lt L] with x hxL
  by_cases hx : x ∈ core R
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, hagree x (not_lt.1 hx) hxL, sub_self, zero_mul]

/-- Pointwise Cauchy-Schwarz for the gradient product. -/
theorem abs_sum_mul_le_sqrt (a b : Fin 3 → ℝ) :
    |∑ j, a j * b j| ≤ √(∑ j, a j ^ 2) * √(∑ j, b j ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun j _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- Hölder with `p = q = 2` for the square roots of two core energy densities. -/
theorem integral_sqrt_mul_sqrt_le (u v : H1Box3 L) :
    ∫ x, √((core R).indicator (fun x => ∑ j : Fin 3, h1c u j.succ x ^ 2) x) *
        √((core R).indicator (fun x => ∑ j : Fin 3, h1c v j.succ x ^ 2) x) ∂(μBox3 L) ≤
      √(coreEnergy R u) * √(coreEnergy R v) := by
  set F := (core R).indicator (fun x => ∑ j : Fin 3, h1c u j.succ x ^ 2)
  set G := (core R).indicator (fun x => ∑ j : Fin 3, h1c v j.succ x ^ 2)
  have hF0 : ∀ x, 0 ≤ F x := fun x => Set.indicator_nonneg (fun x _ => Finset.sum_nonneg fun j _ =>
    sq_nonneg _) x
  have hG0 : ∀ x, 0 ≤ G x := fun x => Set.indicator_nonneg (fun x _ => Finset.sum_nonneg fun j _ =>
    sq_nonneg _) x
  have hconj : Real.HolderConjugate 2 2 :=
    (Real.holderConjugate_iff).mpr ⟨by norm_num, by norm_num⟩
  have h2_eq : ENNReal.ofReal 2 = 2 := by norm_num
  have hmem : ∀ {H : R3 → ℝ}, Integrable H (μBox3 L) → (∀ x, 0 ≤ H x) →
      MemLp (fun x => √(H x)) (ENNReal.ofReal 2) (μBox3 L) := fun {H} hH hH0 => by
    rw [h2_eq, memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hH.aestronglyMeasurable)]
    refine hH.congr (ae_of_all _ fun x => ?_)
    simp only
    rw [Real.sq_sqrt (hH0 x)]
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (ae_of_all _ fun x => Real.sqrt_nonneg (F x)) (ae_of_all _ fun x => Real.sqrt_nonneg (G x))
    (hmem (integrable_coreEnergy R u) hF0) (hmem (integrable_coreEnergy R v) hG0)
  have hsq : ∀ {H : R3 → ℝ}, (∀ x, 0 ≤ H x) →
      (∫ x, √(H x) ^ (2 : ℝ) ∂(μBox3 L)) ^ (1 / (2 : ℝ)) = √(∫ x, H x ∂(μBox3 L)) :=
    fun {H} hH0 => by
      rw [← Real.sqrt_eq_rpow]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [Real.rpow_two, Real.sq_sqrt (hH0 x)]
  rw [hsq hF0, hsq hG0] at hcs
  exact hcs

/-- **The remainder is bounded by the core energies.** -/
theorem abs_remainder_le_core_energy
    (hagree : ∀ x, R ≤ supNorm3 x → supNorm3 x < L / 2 → γ x = γ₀ x) (G H : H1Box3 L) :
    |weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) G H -
        weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₀) (isAnisoElliptic_isoMat3 hb₀) G H| ≤
      (C - c) * (√(coreEnergy R (weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ₀)
          (isAnisoElliptic_isoMat3 hb₀) H)) *
        √(coreEnergy R (weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ)
          (isAnisoElliptic_isoMat3 hb) G))) := by
  set u₀ := weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ₀) (isAnisoElliptic_isoMat3 hb₀) H
  set u := weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) G
  have hCc : 0 ≤ C - c := by linarith [(hb 0).1, (hb 0).2]
  rw [remainder_eq_core_integral hL hc hγ hγ₀ hb hb₀ hagree]
  set F := (core R).indicator (fun x => ∑ j : Fin 3, h1c u₀ j.succ x ^ 2)
  set G' := (core R).indicator (fun x => ∑ j : Fin 3, h1c u j.succ x ^ 2)
  have hint : Integrable (fun x => √(F x) * √(G' x)) (μBox3 L) := by
    refine Integrable.mono' ((integrable_coreEnergy R u₀).add (integrable_coreEnergy R u))
      ((Real.continuous_sqrt.comp_aestronglyMeasurable
          (integrable_coreEnergy R u₀).aestronglyMeasurable).mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable
          (integrable_coreEnergy R u).aestronglyMeasurable)) (ae_of_all _ fun x => ?_)
    have hF0 : 0 ≤ F x := Set.indicator_nonneg (fun x _ => Finset.sum_nonneg fun j _ =>
      sq_nonneg _) x
    have hG0 : 0 ≤ G' x := Set.indicator_nonneg (fun x _ => Finset.sum_nonneg fun j _ =>
      sq_nonneg _) x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      Pi.add_apply]
    change √(F x) * √(G' x) ≤ F x + G' x
    nlinarith [Real.sq_sqrt hF0, Real.sq_sqrt hG0, sq_nonneg (√(F x) - √(G' x)),
      Real.sqrt_nonneg (F x), Real.sqrt_nonneg (G' x)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc _ ≤ ∫ x, (C - c) * (√(F x) * √(G' x)) ∂(μBox3 L) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) (hint.const_mul _)
          (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ core R
        · simp only [F, G', Set.indicator_of_mem hx, abs_mul]
          have hd : |γ x - γ₀ x| ≤ C - c := by
            rw [abs_le]; constructor <;> linarith [(hb x).1, (hb x).2, (hb₀ x).1, (hb₀ x).2]
          exact mul_le_mul hd (abs_sum_mul_le_sqrt (fun j => h1c u₀ j.succ x)
            (fun j => h1c u j.succ x)) (abs_nonneg _) hCc
        · simp [F, G', Set.indicator_of_notMem hx]
    _ = (C - c) * ∫ x, √(F x) * √(G' x) ∂(μBox3 L) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_sqrt_mul_sqrt_le u₀ u) hCc

end Remainder

/-! ## The application: the reference conductivity of an affine layer -/

section Layer

variable {L R m A c C : ℝ} {γ s σ : R3 → ℝ} {a : ℝ} {l : Fin 3 → ℝ}

/-- If `√γ = s` is affine in the layer `{R ≤ ‖x‖_∞ ≤ L/2}` and `σ` is affine on the whole box with
the same coefficients, then `γ = σ²` in the layer of the closed box. -/
theorem agree_of_layers (hγ : AffineLayer L R m A γ s a l)
    (hσ : AffineLayer L 0 m A (fun x => σ x ^ 2) σ a l)
    (x : R3) (hR : R ≤ supNorm3 x) (hx : supNorm3 x < L / 2) : γ x = σ x ^ 2 := by
  rw [hγ.sq, hγ.eq x hR hx.le, hσ.eq x (supNorm3_nonneg x) hx.le]

end Layer

end MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D
