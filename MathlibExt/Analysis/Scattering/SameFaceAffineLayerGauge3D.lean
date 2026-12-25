/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AffineLayerFullData3D

/-!
# Disjoint patches on one face do not see the normal slope of an affine layer (AH106a, L3b-3)

The seventh and eighth rungs recover a conductivity whose square root is affine near the boundary,
`√γ = a + l · x`, from data on two patches that share a boundary point. The planned next rung asked
for the same with two **disjoint** patches, starting with two patches on the same face. This file
shows that this is impossible: the data on two disjoint patches do not see the slope of `√γ`
normal to the face.

## Results

* `pairing_eq_of_gauge`: let `√γ₁ = s₁` and `√γ₂ = s₂` be affine on the whole closed box. If
  `s₁ = s₂` at every boundary point of `V_D` and of `V_N`, and `V_D`, `V_N` are disjoint, then the
  two maps agree exactly for inputs on `V_D` and outputs on `V_N`.
* `same_face_gauge_witness`: two members of `AffineLayerClass` (the class of the seventh and eighth
  rungs), `√γ₁ = 4L + x₀` and `√γ₂ = 9L/2` in the box, which differ inside the box, and whose data
  agree exactly on every pair of disjoint patches lying on the face `x₀ = L/2`.
* `same_face_disjoint_not_unique`: so for two disjoint balls on that face, exact data do not
  determine `γ` in `AffineLayerClass`. The disjoint-patch analogue of
  `full_data_eq_of_overlapping_patches` is false.

## Route

With `w = s u` and `s` affine, `w` is harmonic (`mulDiff_harmonic`, seventh rung). If `s₁ = s₂`
on the boundary part of `V_D`, then `s₁ u₁ - s₂ u₂` has zero trace, so it has zero energy. The
identity `bilin_mulDiff` then gives the difference of the two pairings as a boundary term
`∑ⱼ (l₁ - l₂)ⱼ ∫ ∂ⱼ(g s₁ h)`, which vanishes because `g h = 0` on the boundary, plus a pairing
against `(s₁/s₂ - 1) h`, which has zero trace when `s₁ = s₂` on the boundary part of `V_N`.

This is the affine case of the conformal gauge of Daudé, Kamran and Nicoleau
(arXiv:1701.09056, Prop. 2.1 with `λ = 0`): for the metric `c⁴ δ` with `c` harmonic and `c = 1`
on `Γ_D ∪ Γ_N`, the data on disjoint sets coincide with those of `δ`. For `γ = s²` in dimension 3
the conductivity equation is the Laplace-Beltrami equation of `s⁴ δ`. The mechanism is known; the
file checks it in the weak `H¹` setting of this library, inside the class used by the earlier
rungs.

## What is not claimed

* Nothing about patches on different faces: there `s₁ - s₂` would have to vanish on two
  non-parallel planes, so this gauge does not apply.
* Nothing about which three of the four layer coefficients are determined on one face.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D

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

/-! ## Boundary points of the box -/

theorem boxPoint_b3_coord (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) (k : Fin 3) :
    boxPoint b3 j t y k = Fin.insertNth (α := fun _ => ℝ) j t y k := by
  have h := boxCoordEquiv_inner b3 (j.insertNth (α := fun _ => ℝ) t y) k
  rw [show ⟪b3 k, boxCoordEquiv b3 (j.insertNth (α := fun _ => ℝ) t y)⟫ =
    boxCoordEquiv b3 (j.insertNth (α := fun _ => ℝ) t y) k by
      simp [b3, EuclideanSpace.inner_single_left]] at h
  exact h

theorem isBoxBdryPoint_boxPoint {L : ℝ} (j : Fin 3) {y : Fin 2 → ℝ}
    (hy : y ∈ boxCube 2 L) {t : ℝ} (ht : |t| = L / 2) : IsBoxBdryPoint L (boxPoint b3 j t y) := by
  refine ⟨fun k => ?_, j, by rw [boxPoint_b3_coord, Fin.insertNth_apply_same, ht]⟩
  rw [boxPoint_b3_coord]
  refine Fin.succAboveCases j ?_ (fun r => ?_) k
  · rw [Fin.insertNth_apply_same, ht]
  · rw [Fin.insertNth_apply_succAbove]
    have := hy r (Set.mem_univ r)
    rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-- A function vanishing at every boundary point of the box vanishes on `∂Q_L` in the sense of
`VanishesBoxBdryR`. -/
theorem vanishesBoxBdryR_of {L : ℝ} (hL : 0 < L) {e : R3 → ℝ}
    (he : ∀ x, IsBoxBdryPoint L x → e x = 0) : VanishesBoxBdryR L e := fun j y hy =>
  ⟨he _ (isBoxBdryPoint_boxPoint j hy (by rw [abs_of_pos (by linarith)])),
    he _ (isBoxBdryPoint_boxPoint j hy (by rw [neg_div, abs_neg, abs_of_pos (by linarith)]))⟩

theorem vanishesOffPatch_apply {L : ℝ} {V : Set R3} {g : R3 → ℝ} (hg : VanishesOffPatch L V g)
    {x : R3} (hx : IsBoxBdryPoint L x) (hxV : x ∉ V) : g x = 0 :=
  hg x hx.1 hx.2 hxV

/-! ## Energy zero against everything -/

/-- An `H¹` function of zero trace that is harmonic has zero energy against every `H¹` function. -/
theorem bilin_one_eq_zero_of_harmonic {L : ℝ} (hL : 0 < L) {v : H1Box3 L}
    (hv : v ∈ H10Box3 L hL) (harm : ∀ f ∈ H10Box3 L hL, h1AnisoBilin L (fun _ => 1) v f = 0)
    (F : H1Box3 L) : h1AnisoBilin L (fun _ => 1) v F = 0 := by
  have h0 := harm v hv
  rw [h1AnisoBilin_one_eq] at h0
  have hnn : 0 ≤ᵐ[μBox3 L] fun x => ∑ j : Fin 3, h1c v j.succ x * h1c v j.succ x :=
    ae_of_all _ fun x => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn (integrable_gradDot L v v)).1 h0
  rw [h1AnisoBilin_one_eq]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hz] with x hx
  have hx' : ∑ j : Fin 3, h1c v j.succ x * h1c v j.succ x = 0 := hx
  have hj : ∀ j : Fin 3, h1c v j.succ x = 0 := fun j => by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (h1c v j.succ x))).1
      hx' j (Finset.mem_univ j)
    exact mul_self_eq_zero.1 h
  simp [hj]

/-! ## The gauge -/

section Gauge

variable {L m A c C : ℝ} (hL : 0 < L) (hc : 0 < c) (hm : 0 < m) {γ₁ γ₂ s₁ s₂ : R3 → ℝ}
  (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
  (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
  (h₁ : AffineLayer L 0 m A γ₁ s₁ a₁ l₁) (h₂ : AffineLayer L 0 m A γ₂ s₂ a₂ l₂)

theorem layerSupported_zero (f : H1Box3 L) : LayerSupported 0 f :=
  ae_of_all _ fun x hx => absurd hx (not_lt.2 (supNorm3_nonneg x))

include hm h₁ h₂ in
/-- **The gauge.** Two conductivities whose square roots are affine on the whole box and agree at
the boundary points of two disjoint patches have the same data on these patches. -/
theorem pairing_eq_of_gauge {V_D V_N : Set R3} (hDN : Disjoint V_D V_N)
    (hD : ∀ x ∈ V_D, IsBoxBdryPoint L x → s₁ x = s₂ x)
    (hN : ∀ x ∈ V_N, IsBoxBdryPoint L x → s₁ x = s₂ x)
    {g h : R3 → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (hgD : VanishesOffPatch L V_D g)
    (hhN : VanishesOffPatch L V_N h) :
    weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL h (contDiff_one_of_top hh)) =
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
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
  -- the second pairing differs from the one against `h` by a function of zero trace
  have e₂ : h1MulSmooth L hi₂ (h1MulSmooth L hs₁ H) - H ∈ H10Box3 L hL := by
    rw [h1MulSmooth_embH1 hL hs₁, h1MulSmooth_embH1 hL hi₂, ← embH1_sub]
    refine embH1_mem_H10Box3 hL ((hi₂.mul (hs₁.mul hh2)).sub hh2)
      (vanishesBoxBdryR_of hL fun x hx => ?_)
    have hne := h₂.ne_zero hm x
    by_cases hxN : x ∈ V_N
    · simp only [hN x hxN hx]
      field_simp
      ring
    · simp [vanishesOffPatch_apply hhN hx hxN]
  have p₂ : weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) G
      (h1MulSmooth L hi₂ (h1MulSmooth L hs₁ H)) =
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) G H := by
    unfold weakAnisoDtNPairing
    have := weakAnisoDirichletLift_harmonic hL hc (continuous_isoMat3 hγ₂)
      (isAnisoElliptic_isoMat3 hb₂) G _ e₂
    rw [h1AnisoBilin_sub_right hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)] at this
    linarith
  -- the boundary terms vanish: `g s₁ h = 0` on the boundary
  have hbd : ∀ j : Fin 3, bdryForm j G (h1MulSmooth L hs₁ H) = 0 := fun j => by
    rw [h1MulSmooth_embH1 hL hs₁]
    have hψ : ContDiff ℝ 2 fun x => g x * (s₁ x * h x) := hg2.mul (hs₁.mul hh2)
    have hψb : VanishesBoxBdryR L fun x => g x * (s₁ x * h x) :=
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
  rw [e₁, p₂, Finset.sum_eq_zero fun j _ => by rw [hbd j, mul_zero]] at key
  linarith

include hm h₁ h₂ in
/-- The gauge in the form of the data hypothesis of the earlier rungs: exact agreement. -/
theorem localDtNClose_zero_of_gauge {V_D V_N : Set R3} (hDN : Disjoint V_D V_N)
    (hD : ∀ x ∈ V_D, IsBoxBdryPoint L x → s₁ x = s₂ x)
    (hN : ∀ x ∈ V_N, IsBoxBdryPoint L x → s₁ x = s₂ x) :
    LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
      (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N 0 := by
  intro g h hg hh hgD hhN
  rw [pairing_eq_of_gauge hL hc hm hγ₁ hγ₂ hb₁ hb₂ h₁ h₂ hDN hD hN hg hh hgD hhN]
  simp

end Gauge

/-! ## Two members of the class with the same data on one face -/

section Witness

variable {L R c C Λ M β : ℝ}

/-- A smaller ball `B̄(0, R')` gives a smaller class. -/
theorem AffineLayerClass.mono {R' : ℝ} (hR : R' ≤ R) {γ : R3 → ℝ}
    (h : AffineLayerClass L R' c C Λ M β γ) : AffineLayerClass L R c C Λ M β γ := by
  obtain ⟨a, l, hl⟩ := h.layer
  exact ⟨h.contDiff, h.bnd, h.grad, a, l, fun x hx hxR => hl x hx (hR.trans_lt hxR)⟩

/-- The constant conductivity `(9L/2)²` belongs to the class of the witness of the seventh rung. -/
theorem constClass (hL : 0 < L) :
    AffineLayerClass L (-1) (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 fun _ => (9 * L / 2) ^ 2 := by
  refine ⟨contDiff_const, fun _ => ⟨by nlinarith, by nlinarith⟩, ⟨contDiff_const, fun x _ => ?_,
    fun x _ z _ => ?_⟩, 9 * L / 2, 0, fun x _ _ => ?_⟩
  · simpa using (by positivity : (0 : ℝ) ≤ 10 * L)
  · simp
  · simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    exact Real.sqrt_sq (by positivity)

/-- **Two members of the class with the same data on one face.** In the class of the seventh and
eighth rungs (any `R`), `√γ₁ = 4L + x₀` and `√γ₂ = 9L/2` in the closed box. They differ at the
centre, and their data agree exactly for every pair of disjoint sets whose boundary points lie on
the face `x₀ = L/2`. -/
theorem same_face_gauge_witness (hL : 0 < L) (R : ℝ) (hR : -1 ≤ R) :
    ∃ (γ₁ γ₂ : R3 → ℝ) (h₁ : AffineLayerClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 γ₁)
      (h₂ : AffineLayerClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 γ₂),
      (∀ x ∈ closedBox L, √(γ₁ x) = 4 * L + x 0) ∧ (∀ x, √(γ₂ x) = 9 * L / 2) ∧
      γ₁ 0 ≠ γ₂ 0 ∧
      ∀ V_D V_N : Set R3, Disjoint V_D V_N →
        (∀ x ∈ V_D, IsBoxBdryPoint L x → x 0 = L / 2) →
        (∀ x ∈ V_N, IsBoxBdryPoint L x → x 0 = L / 2) →
        LocalDtNClose hL (pow_pos hL 2) (continuous_isoMat3 h₁.contDiff.continuous)
          (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
          (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N 0 := by
  obtain ⟨γ₁, h₁, hs₁⟩ := affineLayerClass_witness (R := -1) hL
  have h₂ := constClass hL
  have hc : (0 : ℝ) < L ^ 2 := pow_pos hL 2
  have hσL : (0 : ℝ) < L / 2 := by linarith
  obtain ⟨a₁, l₁, A₁⟩ := h₁.exists_affineLayer hL hc (by norm_num : (-1 : ℝ) < 0) hσL
  obtain ⟨a₂, l₂, A₂⟩ := h₂.exists_affineLayer hL hc (by norm_num : (-1 : ℝ) < 0) hσL
  have hs₂ : ∀ x, √((fun _ : R3 => (9 * L / 2) ^ 2) x) = 9 * L / 2 := fun x =>
    Real.sqrt_sq (by positivity)
  have h0 : (0 : R3) ∈ closedBox L := fun k => by
    simpa using (by positivity : (0 : ℝ) ≤ L / 2)
  refine ⟨γ₁, _, AffineLayerClass.mono hR h₁, AffineLayerClass.mono hR h₂, hs₁, hs₂,
    fun he => ?_, fun V_D V_N hDN hD hN => ?_⟩
  · have := hs₁ 0 h0
    rw [he, Real.sqrt_sq (by positivity)] at this
    simp at this
    linarith
  · have hface : ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 →
        √(γ₁ x) = √((fun _ : R3 => (9 * L / 2) ^ 2) x) := fun x hx h0x => by
      rw [hs₁ x hx.1, hs₂ x, h0x]; ring
    exact localDtNClose_zero_of_gauge hL hc (Real.sqrt_pos.2 hc) h₁.contDiff.continuous
      h₂.contDiff.continuous h₁.bnd h₂.bnd A₁ A₂ hDN
      (fun x hx hb => hface x hb (hD x hx hb)) (fun x hx hb => hface x hb (hN x hx hb))

/-- The centre of the source ball: a point of the open face `x₀ = L/2`. -/
def pD (L : ℝ) : R3 := !₂[L / 2, L / 4, 0]

/-- The centre of the receiver ball. -/
def pN (L : ℝ) : R3 := !₂[L / 2, -L / 4, 0]

theorem abs_sub_lt_of_mem_ball {x p : R3} {r : ℝ} (hx : x ∈ ball p r) (k : Fin 3) :
    |x k - p k| < r := by
  have := (PiLp.norm_apply_le (x - p) k).trans_lt (mem_ball_iff_norm.1 hx)
  simpa [Real.norm_eq_abs] using this

/-- A boundary point of the box within `L/8` of `(L/2, ±L/4, 0)` lies on the face `x₀ = L/2`. -/
theorem face_of_mem_ball {p x : R3} (hp0 : p 0 = L / 2) (hp1 : |p 1| = L / 4) (hp2 : p 2 = 0)
    (hL : 0 < L) (hx : x ∈ ball p (L / 8)) (hb : IsBoxBdryPoint L x) : x 0 = L / 2 := by
  obtain ⟨hle, k, hk⟩ := hb
  have h0 := abs_lt.1 (abs_sub_lt_of_mem_ball hx 0)
  have h1 := abs_sub_lt_of_mem_ball hx 1
  have h2 := abs_lt.1 (abs_sub_lt_of_mem_ball hx 2)
  rw [hp0] at h0
  rw [hp2] at h2
  have h1' : |x 1| < 3 * L / 8 := by
    have := abs_sub_abs_le_abs_sub (x 1) (p 1)
    rw [hp1] at this; linarith
  have hx0 := abs_le.1 (hle 0)
  fin_cases k
  · simp only [Fin.zero_eta] at hk
    rcases abs_eq (by linarith : (0 : ℝ) ≤ L / 2) |>.1 hk with h | h
    · exact h
    · linarith [h0.1]
  · simp only [Fin.mk_one] at hk; linarith
  · simp only [Fin.reduceFinMk] at hk
    have := abs_lt.2 (⟨by linarith [h2.1], by linarith [h2.2]⟩ : -(L / 8) < x 2 ∧ x 2 < L / 8)
    linarith

theorem isBoxBdryPoint_pD (hL : 0 < L) : IsBoxBdryPoint L (pD L) := by
  refine ⟨fun k => ?_, 0, ?_⟩
  · have h2 : (0 : ℝ) < L / 2 := by positivity
    have h4 : (0 : ℝ) < L / 4 := by positivity
    fin_cases k <;> simp [pD, abs_of_pos h2, abs_of_pos h4] <;> linarith
  · simp [pD, abs_of_pos (by positivity : (0 : ℝ) < L / 2)]

theorem isBoxBdryPoint_pN (hL : 0 < L) : IsBoxBdryPoint L (pN L) := by
  refine ⟨fun k => ?_, 0, ?_⟩
  · have h2 : (0 : ℝ) < L / 2 := by positivity
    have h4 : (0 : ℝ) < L / 4 := by positivity
    fin_cases k <;> simp [pN, abs_of_pos h2, neg_div, abs_neg, abs_of_pos h4] <;> linarith
  · simp [pN, abs_of_pos (by positivity : (0 : ℝ) < L / 2)]

theorem disjoint_balls (hL : 0 < L) : Disjoint (ball (pD L) (L / 8)) (ball (pN L) (L / 8)) := by
  refine Set.disjoint_left.2 fun x hD hN => ?_
  have h1 := abs_lt.1 (abs_sub_lt_of_mem_ball hD 1)
  have h2 := abs_lt.1 (abs_sub_lt_of_mem_ball hN 1)
  simp [pD, pN] at h1 h2
  linarith [h1.1, h2.2]

/-- **Exact data on two disjoint balls of one face do not determine the conductivity** in
`AffineLayerClass`, for any `R ≥ -1`: the disjoint-patch version of
`full_data_eq_of_overlapping_patches` (eighth rung: `γ₁ = γ₂`) is false. The balls are centred at
the boundary points `(L/2, ±L/4, 0)`. -/
theorem same_face_disjoint_not_unique (hL : 0 < L) (R : ℝ) (hR : -1 ≤ R) :
    ¬ ∀ (γ₁ γ₂ : R3 → ℝ) (h₁ : AffineLayerClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 γ₁)
        (h₂ : AffineLayerClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 γ₂),
        LocalDtNClose hL (pow_pos hL 2) (continuous_isoMat3 h₁.contDiff.continuous)
          (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
          (isAnisoElliptic_isoMat3 h₂.bnd) (ball (pD L) (L / 8)) (ball (pN L) (L / 8)) 0 →
        ∀ x ∈ closedBox L, γ₁ x = γ₂ x := by
  intro H
  obtain ⟨γ₁, γ₂, h₁, h₂, -, -, hne, hdata⟩ := same_face_gauge_witness hL R hR
  refine hne (H γ₁ γ₂ h₁ h₂ (hdata _ _ (disjoint_balls hL) (fun x hx hb => ?_)
    (fun x hx hb => ?_)) 0 fun k => by simpa using (by positivity : (0 : ℝ) ≤ L / 2))
  · have h4 : (0 : ℝ) < L / 4 := by positivity
    exact face_of_mem_ball (by simp [pD]) (by simp [pD, abs_of_pos h4]) (by simp [pD]) hL hx hb
  · have h4 : (0 : ℝ) < L / 4 := by positivity
    exact face_of_mem_ball (by simp [pN]) (by simp [pN, neg_div, abs_neg, abs_of_pos h4])
      (by simp [pN]) hL hx hb

end Witness

end MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D
