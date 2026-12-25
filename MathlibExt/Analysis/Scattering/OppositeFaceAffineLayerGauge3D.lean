/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D

/-!
# Disjoint patches on opposite faces do not determine an affine layer (AH106a, adjacent-face job)

The ninth rung (`SameFaceAffineLayerGauge3D`) showed that two disjoint patches on one face of the
cube do not determine a conductivity whose square root is affine near the boundary. This file does
the same for two patches on **opposite** faces, and records what the same mechanism says about
**adjacent** faces.

## Results

* `pairing_smul`: `⟨Λ_{ργ} g, h⟩ = ρ ⟨Λ_γ g, h⟩` for a constant `ρ`.
* `pairing_eq_of_ratio_gauge`: let `√γ₁ = s₁` and `√γ₂ = s₂` be affine on the whole closed box.
  If `s₁ = s₂` at the boundary points of `V_D` and `s₁ = ρ s₂` at the boundary points of `V_N`,
  and the two sets share no boundary point, then `⟨Λ_{γ₁} g, h⟩ = ρ ⟨Λ_{γ₂} g, h⟩` for inputs on
  `V_D` and outputs on `V_N`.
* `opposite_face_gauge_witness`: `√γ₁ = 4L + x₀` and the constant `γ₂ = 63L²/4`, both in
  `AffineLayerClass`, differ at the centre and have the same data for every pair of sets lying on
  the two faces `x₀ = ± L/2` (either one may carry the input).
* `opposite_face_disjoint_not_unique`: so exact data on two balls centred at `(± L/2, 0, 0)` do not
  determine `γ` in `AffineLayerClass`.
* `adjacent_face_ratio_gauge_trivial`: on two **adjacent** faces the ratio gauge is trivial. If two
  affine functions with `s₂ > 0` at a point of the common edge satisfy `s₁ = κ s₂` on an open piece
  of one face and `s₁ = s₂ / κ` on an open piece of the other, then `κ = 1` and `s₁ = s₂`.

## Route

For `s` affine, `Λ_{s²} = s Λ₀ s − s ∂_ν s`, so off the diagonal the data of `s²` are
`s(x) s(y) K₀(x, y)`. Two affine layers give the same data on `V_D × V_N` as soon as
`s₁(x) s₁(y) = s₂(x) s₂(y)` there. With `s₁ = 4L + x₀` this product is `(9L/2)(7L/2) = 63L²/4` for
`x, y` on the two opposite faces, which is also the value for the constant `s₂ = √63 L/2`. In the
weak `H¹` setting the proof compares `γ₁` with the auxiliary constant `(9L/2)²` through
`pairing_eq_of_ratio_gauge` (ratio `7/9` on the output face) and rescales with `pairing_smul`.

This is the conformal gauge of Daudé, Kamran and Nicoleau (arXiv:1701.09056, Prop. 2.1, `λ = 0`,
with `c = s₂/s₁`) combined with the homogeneity `Λ_{ργ} = ρ Λ_γ`. The mechanism is known; the file
checks it in the weak `H¹` setting of this library, inside the class used by the earlier rungs.

## What is not claimed

* `adjacent_face_ratio_gauge_trivial` only says that this family of gauges gives no counterexample
  on adjacent faces. It is **not** a uniqueness theorem: inside `B̄(0, R)` the conductivity is
  unknown, the off-diagonal kernel is then `s(x) s(y) N_q(x, y)` with an unknown potential `q`, and
  nothing here shows that the data determine `s`.
* Nothing about stability.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D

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

/-! ## Scaling the conductivity by a constant -/

section Scale

variable {L c C c' C' : ℝ} (hL : 0 < L) (hc : 0 < c) (hc' : 0 < c')

theorem bilin_iso_smul {ρ : ℝ} {γ γ' : R3 → ℝ} (he : ∀ x, γ' x = ρ * γ x) (u v : H1Box3 L) :
    h1AnisoBilin L (isoMat3 γ') u v = ρ * h1AnisoBilin L (isoMat3 γ) u v := by
  rw [bilin_iso_eq, bilin_iso_eq, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [he x]
  ring

include hL in
/-- **Homogeneity.** `⟨Λ_{ργ} g, h⟩ = ρ ⟨Λ_γ g, h⟩`: the solution does not change. -/
theorem pairing_smul {ρ : ℝ} {γ γ' : R3 → ℝ} (hγ : Continuous γ)
    (hγ' : Continuous γ') (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) (hb' : ∀ x, c' ≤ γ' x ∧ γ' x ≤ C')
    (he : ∀ x, γ' x = ρ * γ x) (G H : H1Box3 L) :
    weakAnisoDtNPairing hL hc' (continuous_isoMat3 hγ') (isAnisoElliptic_isoMat3 hb') G H =
      ρ * weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) G H := by
  have hlift : weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) G =
      weakAnisoDirichletLift hL hc' (continuous_isoMat3 hγ') (isAnisoElliptic_isoMat3 hb') G := by
    refine weakAnisoDirichletLift_unique hL hc' _ _
      (weakAnisoDirichletLift_sub_mem hL hc _ _ G) fun e he' => ?_
    rw [bilin_iso_smul he, weakAnisoDirichletLift_harmonic hL hc _ _ G e he', mul_zero]
  unfold weakAnisoDtNPairing
  rw [← hlift, bilin_iso_smul he]

end Scale

/-! ## The ratio gauge -/

section Gauge

variable {L m A c C : ℝ} (hL : 0 < L) (hc : 0 < c) (hm : 0 < m) {γ₁ γ₂ s₁ s₂ : R3 → ℝ}
  (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
  (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
  (h₁ : AffineLayer L 0 m A γ₁ s₁ a₁ l₁) (h₂ : AffineLayer L 0 m A γ₂ s₂ a₂ l₂)

include hm h₁ h₂ in
/-- **The ratio gauge.** Two conductivities whose square roots are affine on the whole box, equal
at the boundary points of `V_D` and in the ratio `ρ` at the boundary points of `V_N`, have data in
the ratio `ρ` on these patches. -/
theorem pairing_eq_of_ratio_gauge {V_D V_N : Set R3}
    (hDN : ∀ x, IsBoxBdryPoint L x → x ∈ V_D → x ∉ V_N) (ρ : ℝ)
    (hD : ∀ x ∈ V_D, IsBoxBdryPoint L x → s₁ x = s₂ x)
    (hN : ∀ x ∈ V_N, IsBoxBdryPoint L x → s₁ x = ρ * s₂ x)
    {g h : R3 → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (hgD : VanishesOffPatch L V_D g)
    (hhN : VanishesOffPatch L V_N h) :
    weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL h (contDiff_one_of_top hh)) =
      ρ * weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
        (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL h (contDiff_one_of_top hh)) := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by simp)
  have hh2 : ContDiff ℝ 2 h := hh.of_le (by simp)
  have hs₁ := h₁.contDiff
  have hs₂ := h₂.contDiff
  have hi₂ := h₂.inv_contDiff hm
  have hi₁ := h₁.inv_contDiff hm
  set G := embH1 L hL g (contDiff_one_of_top hg)
  set H := embH1 L hL h (contDiff_one_of_top hh)
  -- the trace of `s₁ u₁ - s₂ u₂` vanishes
  have htr : traceDiff hs₁ hs₂ G ∈ H10Box3 L hL := by
    unfold traceDiff
    rw [h1MulSmooth_embH1 hL hs₁, h1MulSmooth_embH1 hL hs₂, ← embH1_sub]
    refine embH1_mem_H10Box3 hL ((hs₁.mul hg2).sub (hs₂.mul hg2))
      (vanishesBoxBdryR_of hL fun x hx => ?_)
    by_cases hxD : x ∈ V_D
    · simp [hD x hxD hx]
    · simp [vanishesOffPatch_apply hgD hx hxD]
  have hmem : mulDiff hL hc hγ₁ hγ₂ hb₁ hb₂ hs₁ hs₂ G ∈ H10Box3 L hL := by
    have := Submodule.add_mem _ (mulDiff_sub_mem hL hc hγ₁ hγ₂ hb₁ hb₂ hs₁ hs₂ G) htr
    simpa using this
  have hzero : ∀ F : H1Box3 L,
      h1AnisoBilin L (fun _ => 1) (mulDiff hL hc hγ₁ hγ₂ hb₁ hb₂ hs₁ hs₂ G) F = 0 :=
    bilin_one_eq_zero_of_harmonic hL hmem fun f hf =>
      mulDiff_harmonic hL hc hγ₁ hγ₂ hb₁ hb₂ hm h₁ h₂ G hf (layerSupported_zero f)
  -- test with `s₁ h`
  have key := bilin_mulDiff hL hc hγ₁ hγ₂ hb₁ hb₂ hm h₁ h₂ G
    (f := h1MulSmooth L hs₁ H) (layerSupported_zero _)
  rw [hzero] at key
  -- the first pairing is against `h` itself
  have e₁ : h1MulSmooth L hi₁ (h1MulSmooth L hs₁ H) = H := by
    rw [h1MulSmooth_embH1 hL hs₁, h1MulSmooth_embH1 hL hi₁]
    refine embH1_congr hL (funext fun x => ?_) _ _
    have := h₁.ne_zero hm x
    field_simp
  -- the second pairing differs from the one against `ρ h` by a function of zero trace
  have e₂ : h1MulSmooth L hi₂ (h1MulSmooth L hs₁ H) - ρ • H ∈ H10Box3 L hL := by
    rw [h1MulSmooth_embH1 hL hs₁, h1MulSmooth_embH1 hL hi₂, ← embH1_smul, ← embH1_sub]
    refine embH1_mem_H10Box3 hL ((hi₂.mul (hs₁.mul hh2)).sub (hh2.const_smul ρ))
      (vanishesBoxBdryR_of hL fun x hx => ?_)
    have hne := h₂.ne_zero hm x
    by_cases hxN : x ∈ V_N
    · simp only [smul_eq_mul, hN x hxN hx]
      field_simp
      ring
    · simp [vanishesOffPatch_apply hhN hx hxN]
  have p₂ : weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) G
      (h1MulSmooth L hi₂ (h1MulSmooth L hs₁ H)) =
      ρ * weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) G H := by
    unfold weakAnisoDtNPairing
    have := weakAnisoDirichletLift_harmonic hL hc (continuous_isoMat3 hγ₂)
      (isAnisoElliptic_isoMat3 hb₂) G _ e₂
    rw [h1AnisoBilin_sub_right hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂),
      h1AnisoBilin_smul_right hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)] at this
    linarith
  -- the boundary terms vanish: `g s₁ h = 0` on the boundary
  have hbd : ∀ j : Fin 3, bdryForm j G (h1MulSmooth L hs₁ H) = 0 := fun j => by
    rw [h1MulSmooth_embH1 hL hs₁]
    have hψ : ContDiff ℝ 2 fun x => g x * (s₁ x * h x) := hg2.mul (hs₁.mul hh2)
    have hψb : VanishesBoxBdryR L fun x => g x * (s₁ x * h x) :=
      vanishesBoxBdryR_of hL fun x hx => by
        by_cases hxD : x ∈ V_D
        · have hxN : x ∉ V_N := hDN x hx hxD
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
  rw [e₁, p₂, Finset.sum_eq_zero fun j _ => by rw [hbd j, mul_zero]] at key
  linarith

end Gauge

/-! ## Two members of the class with the same data on opposite faces -/

section Witness

variable {L R c C Λ M β : ℝ}

/-- A constant conductivity `k²` with `L ≤ k ≤ 7L` belongs to the class of the seventh rung. -/
theorem constClassOf (hL : 0 < L) {k : ℝ} (hk₁ : L ≤ k) (hk₂ : k ≤ 7 * L) :
    AffineLayerClass L (-1) (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 fun _ => k ^ 2 := by
  refine ⟨contDiff_const, fun _ => ⟨by nlinarith, by nlinarith⟩, ⟨contDiff_const, fun x _ => ?_,
    fun x _ z _ => ?_⟩, k, 0, fun x _ _ => ?_⟩
  · simpa using (by positivity : (0 : ℝ) ≤ 10 * L)
  · simp
  · simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    exact Real.sqrt_sq (by linarith)

theorem sqrt63_bounds : 2 ≤ √(63 : ℝ) ∧ √(63 : ℝ) ≤ 14 := by
  have h0 := Real.sqrt_nonneg (63 : ℝ)
  have h1 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 63)
  constructor <;> nlinarith

/-- The constant `γ₂ = 63L²/4 = (√63 L/2)²`. -/
theorem class63 (hL : 0 < L) :
    AffineLayerClass L (-1) (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 fun _ => (√63 * L / 2) ^ 2 :=
  constClassOf hL (by nlinarith [sqrt63_bounds.1]) (by nlinarith [sqrt63_bounds.2])

theorem sq63 (L : ℝ) : (√63 * L / 2) ^ 2 = 63 * L ^ 2 / 4 := by
  have h1 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 63)
  have : (√63 * L / 2) ^ 2 = √63 ^ 2 * L ^ 2 / 4 := by ring
  rw [this, h1]

/-- Points of two different faces `x₀ = ± L/2` are different. -/
theorem not_mem_of_faces {V_D V_N : Set R3} {t : ℝ} (ht : t ≠ -t)
    (hD : ∀ x ∈ V_D, IsBoxBdryPoint L x → x 0 = t)
    (hN : ∀ x ∈ V_N, IsBoxBdryPoint L x → x 0 = -t) :
    ∀ x, IsBoxBdryPoint L x → x ∈ V_D → x ∉ V_N := fun x hx hxD hxN =>
  ht ((hD x hxD hx).symm.trans (hN x hxN hx))

/-- **Two members of the class with the same data on opposite faces.** In the class of the
seventh and eighth rungs (any `R ≥ -1`), `√γ₁ = 4L + x₀` in the closed box and `γ₂ = 63L²/4`. They
differ at the centre, and their data agree exactly for every pair of sets whose boundary points
lie on the faces `x₀ = L/2` and `x₀ = -L/2`, in either order. -/
theorem opposite_face_gauge_witness (hL : 0 < L) (R : ℝ) (hR : -1 ≤ R) :
    ∃ (γ₁ γ₂ : R3 → ℝ) (h₁ : AffineLayerClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 γ₁)
      (h₂ : AffineLayerClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 γ₂),
      (∀ x ∈ closedBox L, √(γ₁ x) = 4 * L + x 0) ∧ (∀ x, γ₂ x = 63 * L ^ 2 / 4) ∧
      γ₁ 0 ≠ γ₂ 0 ∧
      ∀ V_D V_N : Set R3,
        ((∀ x ∈ V_D, IsBoxBdryPoint L x → x 0 = L / 2) ∧
            (∀ x ∈ V_N, IsBoxBdryPoint L x → x 0 = -(L / 2))) ∨
          ((∀ x ∈ V_D, IsBoxBdryPoint L x → x 0 = -(L / 2)) ∧
            (∀ x ∈ V_N, IsBoxBdryPoint L x → x 0 = L / 2)) →
        LocalDtNClose hL (pow_pos hL 2) (continuous_isoMat3 h₁.contDiff.continuous)
          (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
          (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N 0 := by
  obtain ⟨γ₁, h₁, hs₁⟩ := affineLayerClass_witness (R := -1) hL
  have h₂ := class63 hL
  have hc : (0 : ℝ) < L ^ 2 := pow_pos hL 2
  have hσL : (0 : ℝ) < L / 2 := by linarith
  have hm : (0 : ℝ) < √(L ^ 2) := Real.sqrt_pos.2 hc
  have h0 : (0 : R3) ∈ closedBox L := fun k => by
    simpa using (by positivity : (0 : ℝ) ≤ L / 2)
  have hne : L / 2 ≠ -(L / 2) := by intro h; linarith
  refine ⟨γ₁, _, AffineLayerClass.mono hR h₁, AffineLayerClass.mono hR h₂, hs₁,
    fun x => sq63 L, fun he => ?_, fun V_D V_N hV => ?_⟩
  · have := hs₁ 0 h0
    rw [he] at this
    have hpos : (0 : ℝ) ≤ √63 * L / 2 := by have := Real.sqrt_nonneg (63 : ℝ); positivity
    simp only [Real.sqrt_sq hpos] at this
    have h63 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 63)
    have hz : (0 : R3) 0 = 0 := rfl
    rw [hz, add_zero] at this
    nlinarith
  obtain ⟨a₁, l₁, A₁⟩ := h₁.exists_affineLayer hL hc (by norm_num : (-1 : ℝ) < 0) hσL
  obtain ⟨a₂, l₂, A₂⟩ := h₂.exists_affineLayer hL hc (by norm_num : (-1 : ℝ) < 0) hσL
  intro g h hg hh hgD hhN
  rcases hV with ⟨hD, hN⟩ | ⟨hD, hN⟩
  · -- input on `x₀ = L/2`: compare with the constant `(9L/2)²`, ratio `7/9` on the output face
    have hk := constClass hL
    obtain ⟨a₃, l₃, A₃⟩ := hk.exists_affineLayer hL hc (by norm_num : (-1 : ℝ) < 0) hσL
    have hs₃ : ∀ x, √((fun _ : R3 => (9 * L / 2) ^ 2) x) = 9 * L / 2 := fun x =>
      Real.sqrt_sq (by positivity)
    have hgauge := pairing_eq_of_ratio_gauge hL hc hm h₁.contDiff.continuous
      hk.contDiff.continuous h₁.bnd hk.bnd A₁ A₃ (not_mem_of_faces hne hD hN) (7 / 9)
      (fun x hx hb => by rw [hs₁ x hb.1, hs₃ x, hD x hx hb]; ring)
      (fun x hx hb => by rw [hs₁ x hb.1, hs₃ x, hN x hx hb]; ring) hg hh hgD hhN
    have hscale := pairing_smul (ρ := 7 / 9) hL hc hc hk.contDiff.continuous
      h₂.contDiff.continuous hk.bnd h₂.bnd (fun x => by simp only [sq63]; ring)
      (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL h (contDiff_one_of_top hh))
    rw [hgauge, hscale]
    simp
  · -- input on `x₀ = -L/2`: compare with the constant `(7L/2)²`, ratio `9/7` on the output face
    have hk := constClassOf hL (k := 7 * L / 2) (by linarith) (by linarith)
    obtain ⟨a₃, l₃, A₃⟩ := hk.exists_affineLayer hL hc (by norm_num : (-1 : ℝ) < 0) hσL
    have hs₃ : ∀ x, √((fun _ : R3 => (7 * L / 2) ^ 2) x) = 7 * L / 2 := fun x =>
      Real.sqrt_sq (by positivity)
    have hgauge := pairing_eq_of_ratio_gauge hL hc hm h₁.contDiff.continuous
      hk.contDiff.continuous h₁.bnd hk.bnd A₁ A₃
      (not_mem_of_faces (t := -(L / 2)) (by intro h; linarith) hD (by simpa using hN)) (9 / 7)
      (fun x hx hb => by rw [hs₁ x hb.1, hs₃ x, hD x hx hb]; ring)
      (fun x hx hb => by rw [hs₁ x hb.1, hs₃ x, hN x hx hb]; ring) hg hh hgD hhN
    have hscale := pairing_smul (ρ := 9 / 7) hL hc hc hk.contDiff.continuous
      h₂.contDiff.continuous hk.bnd h₂.bnd (fun x => by simp only [sq63]; ring)
      (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL h (contDiff_one_of_top hh))
    rw [hgauge, hscale]
    simp

/-- The centre of the face `x₀ = L/2`. -/
def qP (L : ℝ) : R3 := !₂[L / 2, 0, 0]

/-- The centre of the face `x₀ = -L/2`. -/
def qM (L : ℝ) : R3 := !₂[-(L / 2), 0, 0]

/-- A boundary point of the box within `L/8` of `(t, 0, 0)`, `|t| = L/2`, has `x₀ = t`. -/
theorem face_of_mem_ball_centre {p x : R3} {t : ℝ} (hp0 : p 0 = t) (ht : |t| = L / 2)
    (hp1 : p 1 = 0) (hp2 : p 2 = 0) (hL : 0 < L) (hx : x ∈ ball p (L / 8))
    (hb : IsBoxBdryPoint L x) : x 0 = t := by
  obtain ⟨hle, k, hk⟩ := hb
  have h0 := abs_lt.1 (abs_sub_lt_of_mem_ball hx 0)
  have h1 := abs_lt.1 (abs_sub_lt_of_mem_ball hx 1)
  have h2 := abs_lt.1 (abs_sub_lt_of_mem_ball hx 2)
  rw [hp0] at h0
  rw [hp1] at h1
  rw [hp2] at h2
  have hx0 : |x 0| = L / 2 := by
    fin_cases k
    · simpa using hk
    · simp only [Fin.mk_one] at hk
      have := abs_lt.2 (⟨by linarith [h1.1], by linarith [h1.2]⟩ : -(L / 2) < x 1 ∧ x 1 < L / 2)
      linarith
    · simp only [Fin.reduceFinMk] at hk
      have := abs_lt.2 (⟨by linarith [h2.1], by linarith [h2.2]⟩ : -(L / 2) < x 2 ∧ x 2 < L / 2)
      linarith
  rcases abs_eq (by linarith : (0 : ℝ) ≤ L / 2) |>.1 hx0 with h | h <;>
    rcases abs_eq (by linarith : (0 : ℝ) ≤ L / 2) |>.1 ht with h' | h' <;>
    linarith [h0.1, h0.2]

theorem qP_face (hL : 0 < L) {x : R3} (hx : x ∈ ball (qP L) (L / 8)) (hb : IsBoxBdryPoint L x) :
    x 0 = L / 2 :=
  face_of_mem_ball_centre (by simp [qP]) (abs_of_pos (by linarith)) (by simp [qP]) (by simp [qP])
    hL hx hb

theorem qM_face (hL : 0 < L) {x : R3} (hx : x ∈ ball (qM L) (L / 8)) (hb : IsBoxBdryPoint L x) :
    x 0 = -(L / 2) :=
  face_of_mem_ball_centre (by simp [qM]) (by rw [abs_neg, abs_of_pos (by linarith)])
    (by simp [qM]) (by simp [qM]) hL hx hb

theorem isBoxBdryPoint_qP (hL : 0 < L) : IsBoxBdryPoint L (qP L) := by
  refine ⟨fun k => ?_, 0, ?_⟩
  · have h2 : (0 : ℝ) < L / 2 := by positivity
    fin_cases k <;> simp [qP, abs_of_pos h2] <;> linarith
  · simp [qP, abs_of_pos (by positivity : (0 : ℝ) < L / 2)]

theorem isBoxBdryPoint_qM (hL : 0 < L) : IsBoxBdryPoint L (qM L) := by
  refine ⟨fun k => ?_, 0, ?_⟩
  · have h2 : (0 : ℝ) < L / 2 := by positivity
    fin_cases k <;> simp [qM, abs_of_pos h2] <;> linarith
  · simp [qM, abs_of_pos (by positivity : (0 : ℝ) < L / 2)]

/-- **Exact data on two balls centred on opposite faces do not determine the conductivity** in
`AffineLayerClass`, for any `R ≥ -1`. The balls of radius `L/8` are centred at `(± L/2, 0, 0)`,
the input may be on either of them. -/
theorem opposite_face_disjoint_not_unique (hL : 0 < L) (R : ℝ) (hR : -1 ≤ R) :
    ¬ ∀ (γ₁ γ₂ : R3 → ℝ) (h₁ : AffineLayerClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 γ₁)
        (h₂ : AffineLayerClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 γ₂),
        LocalDtNClose hL (pow_pos hL 2) (continuous_isoMat3 h₁.contDiff.continuous)
          (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
          (isAnisoElliptic_isoMat3 h₂.bnd) (ball (qP L) (L / 8)) (ball (qM L) (L / 8)) 0 →
        ∀ x ∈ closedBox L, γ₁ x = γ₂ x := by
  intro H
  obtain ⟨γ₁, γ₂, h₁, h₂, -, -, hne, hdata⟩ := opposite_face_gauge_witness hL R hR
  exact hne (H γ₁ γ₂ h₁ h₂ (hdata _ _ (Or.inl ⟨fun x hx hb => qP_face hL hx hb,
    fun x hx hb => qM_face hL hx hb⟩)) 0 fun k => by
      simpa using (by positivity : (0 : ℝ) ≤ L / 2))

end Witness

/-! ## Adjacent faces: the ratio gauge is trivial -/

section Adjacent

/-- The affine function `a + l · x`. -/
def affineFn (a : ℝ) (l : Fin 3 → ℝ) (x : R3) : ℝ := a + ∑ j, l j * x j

theorem affineFn_add_single (a : ℝ) (l : Fin 3 → ℝ) (x : R3) (i : Fin 3) (δ : ℝ) :
    affineFn a l (x + EuclideanSpace.single i δ) = affineFn a l x + l i * δ := by
  have hc : ∀ j, (x + EuclideanSpace.single i δ) j = x j + if j = i then δ else 0 := fun j => by
    simp [PiLp.single_apply]
  simp only [affineFn, hc, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- An open set `V` containing a point `p` of the face `{x i = L/2}` with the other coordinates
strictly inside contains the boundary points `p`, `p + δ eⱼ` for the other two directions `j`,
for some `δ > 0`. -/
theorem exists_face_moves {L : ℝ} {V : Set R3} (hV : IsOpen V) {p : R3} (hpV : p ∈ V) (i : Fin 3)
    (hpi : p i = L / 2) (hp : ∀ j, j ≠ i → |p j| < L / 2) :
    ∃ δ > 0, IsBoxBdryPoint L p ∧ ∀ j, j ≠ i →
      p + EuclideanSpace.single j δ ∈ V ∧ IsBoxBdryPoint L (p + EuclideanSpace.single j δ) := by
  have hL : 0 < L / 2 := by
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := ⟨i + 1, by simp⟩
    exact (abs_nonneg _).trans_lt (hp j hj)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV p hpV
  have hgap : ∀ j, j ≠ i → 0 < L / 2 - |p j| := fun j hj => by linarith [hp j hj]
  set d := min (r / 2) (min (L / 2 - |p (i + 1)|) (L / 2 - |p (i + 2)|)) / 2 with hd
  have hi1 : i + 1 ≠ i := by simp
  have hi2 : i + 2 ≠ i := by
    intro h
    have : (2 : Fin 3) = 0 := by simpa using congrArg (· - i) h
    exact absurd this (by decide)
  have hdpos : 0 < d := by
    have := hgap _ hi1; have := hgap _ hi2
    positivity
  have hdle : ∀ j, j ≠ i → d < L / 2 - |p j| := fun j hj => by
    have hm : min (r / 2) (min (L / 2 - |p (i + 1)|) (L / 2 - |p (i + 2)|)) ≤ L / 2 - |p j| := by
      have : j = i + 1 ∨ j = i + 2 := by
        fin_cases i <;> fin_cases j <;> simp_all
      rcases this with rfl | rfl
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    have := hgap j hj
    have : 0 < min (r / 2) (min (L / 2 - |p (i + 1)|) (L / 2 - |p (i + 2)|)) := by
      have := hgap _ hi1; have := hgap _ hi2; positivity
    linarith
  have hdr : d < r := by
    have : min (r / 2) (min (L / 2 - |p (i + 1)|) (L / 2 - |p (i + 2)|)) ≤ r / 2 := min_le_left _ _
    linarith
  have hpb : IsBoxBdryPoint L p := by
    refine ⟨fun k => ?_, i, by rw [hpi, abs_of_pos hL]⟩
    by_cases hk : k = i
    · rw [hk, hpi, abs_of_pos hL]
    · exact (hp k hk).le
  refine ⟨d, hdpos, hpb, fun j hj => ⟨hball ?_, ⟨fun k => ?_, i, ?_⟩⟩⟩
  · rw [mem_ball_iff_norm, add_sub_cancel_left, PiLp.norm_single,
      Real.norm_eq_abs, abs_of_pos hdpos]
    exact hdr
  · rw [PiLp.add_apply, PiLp.single_apply]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte]
      have := hdle k hj
      exact (abs_add_le _ _).trans (by rw [abs_of_pos hdpos]; linarith)
    · simp only [hkj, ↓reduceIte, add_zero]
      exact hpb.1 k
  · rw [PiLp.add_apply, PiLp.single_apply]
    simp only [Ne.symm hj, ↓reduceIte, add_zero]
    rw [hpi, abs_of_pos hL]

/-- Vanishing at `p` and at `p + δ eⱼ` (`δ ≠ 0`) for the two directions `j ≠ i` kills the
tangential slopes. -/
theorem slopes_zero {a : ℝ} {l : Fin 3 → ℝ} {p : R3} {i : Fin 3} {δ : ℝ} (hδ : δ ≠ 0)
    (h0 : affineFn a l p = 0)
    (hj : ∀ j, j ≠ i → affineFn a l (p + EuclideanSpace.single j δ) = 0) :
    ∀ j, j ≠ i → l j = 0 := fun j hji => by
  have := hj j hji
  rw [affineFn_add_single, h0, zero_add] at this
  exact (mul_eq_zero.1 this).resolve_right hδ

/-- **On adjacent faces the ratio gauge is trivial.** Let `s₁ = a₁ + l₁ · x`, `s₂ = a₂ + l₂ · x`
be affine, with `s₂ > 0` at the point `(L/2, L/2, 0)` of the edge between the faces `x₀ = L/2` and
`x₁ = L/2`. Let `V_D`, `V_N` be open sets meeting the open parts of these two faces. If
`s₁ = κ s₂` at the boundary points of `V_D` and `s₁ = s₂ / κ` at the boundary points of `V_N`, with
`κ > 0`, then `κ = 1` and `s₁ = s₂`. This only excludes the gauges of `pairing_eq_of_ratio_gauge`;
it is not a uniqueness theorem for the inverse problem. -/
theorem adjacent_face_ratio_gauge_trivial {L : ℝ} {a₁ a₂ κ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
    (hκ : 0 < κ) (hpos : 0 < affineFn a₂ l₂ !₂[L / 2, L / 2, 0]) {V_D V_N : Set R3}
    (hVD : IsOpen V_D) (hVN : IsOpen V_N) {p q : R3} (hpD : p ∈ V_D) (hqN : q ∈ V_N)
    (hp0 : p 0 = L / 2) (hp : ∀ j, j ≠ 0 → |p j| < L / 2)
    (hq1 : q 1 = L / 2) (hq : ∀ j, j ≠ 1 → |q j| < L / 2)
    (hD : ∀ x ∈ V_D, IsBoxBdryPoint L x → affineFn a₁ l₁ x = κ * affineFn a₂ l₂ x)
    (hN : ∀ x ∈ V_N, IsBoxBdryPoint L x → affineFn a₁ l₁ x = affineFn a₂ l₂ x / κ) :
    κ = 1 ∧ a₁ = a₂ ∧ l₁ = l₂ := by
  -- `f = s₁ - κ s₂` vanishes on a piece of the face `x₀ = L/2`
  obtain ⟨δ, hδ, hpb, hpm⟩ := exists_face_moves hVD hpD 0 hp0 hp
  obtain ⟨ε, hε, hqb, hqm⟩ := exists_face_moves hVN hqN 1 hq1 hq
  set af := a₁ - κ * a₂
  set lf : Fin 3 → ℝ := fun j => l₁ j - κ * l₂ j
  set ag := a₁ - a₂ / κ
  set lg : Fin 3 → ℝ := fun j => l₁ j - l₂ j / κ
  have ef : ∀ x, affineFn af lf x = affineFn a₁ l₁ x - κ * affineFn a₂ l₂ x := fun x => by
    simp only [affineFn, af, lf, mul_add, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
    ring_nf
  have eg : ∀ x, affineFn ag lg x = affineFn a₁ l₁ x - affineFn a₂ l₂ x / κ := fun x => by
    simp only [affineFn, ag, lg, add_div, Finset.sum_div, sub_mul, Finset.sum_sub_distrib,
      div_mul_eq_mul_div]
    ring_nf
  have fp : affineFn af lf p = 0 := by rw [ef, hD p hpD hpb, sub_self]
  have gq : affineFn ag lg q = 0 := by rw [eg, hN q hqN hqb, sub_self]
  have lf0 := slopes_zero hδ.ne' fp fun j hj => by
    rw [ef, hD _ (hpm j hj).1 (hpm j hj).2, sub_self]
  have lg0 := slopes_zero hε.ne' gq fun j hj => by
    rw [eg, hN _ (hqm j hj).1 (hqm j hj).2, sub_self]
  -- both vanish at the edge point `e = (L/2, L/2, 0)`
  set e : R3 := !₂[L / 2, L / 2, 0]
  have fe : affineFn af lf e = 0 := by
    have h := fp
    simp only [affineFn, Fin.sum_univ_three] at h ⊢
    rw [lf0 1 (by decide), lf0 2 (by decide)] at h ⊢
    simp only [e]
    simp [hp0] at h ⊢
    linarith
  have ge : affineFn ag lg e = 0 := by
    have h := gq
    simp only [affineFn, Fin.sum_univ_three] at h ⊢
    rw [lg0 0 (by decide), lg0 2 (by decide)] at h ⊢
    simp only [e]
    simp [hq1] at h ⊢
    linarith
  -- so `(1/κ - κ) s₂(e) = 0`, hence `κ = 1`
  have hκ1 : κ = 1 := by
    have h1 := ef e
    have h2 := eg e
    rw [fe] at h1
    rw [ge] at h2
    have : (κ - 1 / κ) * affineFn a₂ l₂ e = 0 := by
      field_simp
      field_simp at h2
      nlinarith
    have hk : κ - 1 / κ = 0 := (mul_eq_zero.1 this).resolve_right hpos.ne'
    field_simp at hk
    nlinarith
  subst hκ1
  -- then `f = g`, its slopes vanish in all three directions, and its value at `e` is zero
  have hl : ∀ j, l₁ j = l₂ j := fun j => by
    have hf : ∀ j, j ≠ 0 → l₁ j - 1 * l₂ j = 0 := lf0
    have hg : ∀ j, j ≠ 1 → l₁ j - l₂ j / 1 = 0 := lg0
    by_cases h0 : j = 0
    · have := hg j (by rw [h0]; decide); simpa [sub_eq_zero] using this
    · have := hf j h0; simpa [sub_eq_zero] using this
  have hl' : l₁ = l₂ := funext hl
  have ha : a₁ = a₂ := by
    have h := fe
    simp only [affineFn, lf, hl, one_mul, sub_self, zero_mul, Finset.sum_const_zero, add_zero,
      af] at h
    linarith
  exact ⟨rfl, ha, hl'⟩

end Adjacent

end MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D
